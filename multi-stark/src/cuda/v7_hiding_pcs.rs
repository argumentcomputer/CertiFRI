//! CUDA Protocol `v7-zk` (`F9 02`) 2× interleaved odd-coset hiding two-adic FRI
//! PCS and [`ProofConfig`] over `Goldilocks^5 = Fp[X] / (X^5 - 3)` and salted
//! `BLAKE2b-512` (`64 B` digests, `64 B` keyed leaf salts).
//!
//! Mirrors CPU [`crate::p3_adapter::v7_zk::GoldilocksBlake2b512V7ZkConfig`]
//! semantics, transcript seeding, and wire format bit-for-bit while executing
//! coset LDEs, salted `BLAKE2b-512` Merkle trees, `Fp^5` barycentric OOD
//! interpolation, tensor-batched opening reductions, multi-arity `Fp^5` FRI
//! folding, and `Fp^5` quotient evaluation on CUDA under
//! [`super::DeviceMemoryReservation`] & bounded pinned-host-window admission.

use core::iter;
use core::marker::PhantomData;
use std::borrow::Cow;
use std::path::{Path, PathBuf};

use itertools::Itertools;
use p3_challenger::{CanObserve, FieldChallenger, GrindingChallenger};
use p3_commit::{Mmcs, OpenedValues, Pcs, PeriodicLdeTable, PolynomialSpace};
use p3_dft::{Radix2DFTSmallBatch, TwoAdicSubgroupDft};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField, dot_product};
use p3_fri::verifier::FriError;
use p3_fri::{
    BatchMultiOpening, CommitPhaseMultiStep, CommitmentWithOpeningPoints,
    FriParameters as InnerFriParameters, FriProof, ProverDataWithOpeningPoints, TwoAdicFriFolding,
    TwoAdicFriFoldingForMmcs, build_periodic_lde_table_two_adic, compute_log_arity_for_round,
    prover,
};
use p3_matrix::bitrev::{BitReversedMatrixView, BitReversibleMatrix};
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixCow};
use p3_matrix::interpolation::{Interpolate, compute_adjusted_weights};
use p3_matrix::{Dimensions, Matrix};
use p3_maybe_rayon::prelude::*;
use p3_merkle_tree::MerkleTreeError;
use p3_util::linear_map::LinearMap;
use p3_util::{log2_strict_usize, reverse_slice_index_bits};

use super::pcs::bit_reversed_coset;
use super::v7_hiding_mmcs::{
    CudaV7HidingChallengeMmcs, CudaV7HidingFriMmcs, CudaV7HidingMmcs, CudaV7HidingMmcsData,
};
use super::v7_pcs::{
    CudaV7FriWorkspace, CudaV7ReducedOpening, ext5_from_goldilocks, ext5_to_u64,
    v7_accelerated_quotient_values_from_ldes, v7_fri_fold_resident,
};
use super::v7_plan::{
    V7_EXT5_DEGREE, V7CommitPlacement, V7FriWorkspacePlan, V7InterpolationTask, V7MemoryPlan,
    V7ReductionTask,
};
use super::{CudaDft, CudaLde};
use crate::config::{BatchRowBudget, ProofConfig, ProtocolVersion, TranscriptMode};
use crate::p3_adapter::cap::{CapValidatingMmcs, validate_fri_commitment_caps};
use crate::p3_adapter::domain::DomainMappedPcs;
use crate::p3_adapter::domain_blake2b::{
    Blake2b512V7Challenger, Blake2bDomain, Commitment64, V7_EP1_COMMIT_PARAMS, V7_EP1_FRI_PARAMS,
    V7_INNER_COMMIT_PARAMS, V7_INNER_FRI_PARAMS, V7_INNER_LB4_COMMIT_PARAMS,
    V7_INNER_LB4_FRI_PARAMS,
};
use crate::p3_adapter::fri_batching::{
    FriBatching, FriBatchingSchedule, pack_ext_weights, verify_fri_with_batching,
};
use crate::p3_adapter::pcs::{FriPcs, lde_from_shifted_coefficients};
use crate::p3_adapter::spill::{SpilledMatrix, compute_inverse_denominators_from_dims};
use crate::p3_adapter::v7_zk::{
    V7_ZK_FIXED_OUTER_SHAPE, V7_ZK_RANDOMIZER_WIDTH, v7_csprng_field_vec,
    v7_preprocessed_salt_seed,
};
use crate::p3_adapter::zk::{
    interleave_random_rows, min_zk_log_degree, random_seed, shifted_quotient_slices_zk,
};
use crate::traits::{EvaluationDomain, ExtensionModulus, ExtensionOf};
use crate::types::{CommitmentParameters, ExtVal5, FriParameters, Val};

#[allow(clippy::too_many_arguments)]
fn prove_fri_v7_zk_cuda_resident<InputMmcs, FriMmcs, Challenger>(
    params: &InnerFriParameters<FriMmcs>,
    mut inputs: Vec<CudaV7ReducedOpening>,
    challenger: &mut Challenger,
    log_global_max_height: usize,
    prover_data_with_opening_points: &[ProverDataWithOpeningPoints<
        '_,
        ExtVal5,
        InputMmcs::ProverData<RowMajorMatrix<Val>>,
    >],
    input_mmcs: &InputMmcs,
) -> FriProof<ExtVal5, FriMmcs, Challenger::Witness, Vec<BatchMultiOpening<Val, InputMmcs>>>
where
    InputMmcs: Mmcs<Val>,
    FriMmcs: CudaV7HidingFriMmcs<ExtVal5>,
    Challenger: FieldChallenger<Val> + GrindingChallenger + CanObserve<FriMmcs::Commitment>,
{
    assert!(!inputs.is_empty());
    assert!(params.num_queries > 0);
    assert!(params.max_log_arity > 0);
    assert!(
        inputs
            .windows(2)
            .all(|pair| pair[0].height() > pair[1].height())
    );
    assert_eq!(log_global_max_height, log2_strict_usize(inputs[0].height()));

    let mut codeword = inputs.remove(0).into_lde();
    let mut commits = Vec::new();
    let mut rounds = Vec::new();
    let mut log_arities = Vec::new();
    let mut commit_pow_witnesses = Vec::new();
    let final_height = params.blowup() * params.final_poly_len();

    while codeword.height() > final_height {
        let log_height = log2_strict_usize(codeword.height());
        let next_log_height = inputs.first().map(|i| log2_strict_usize(i.height()));
        let log_arity = compute_log_arity_for_round(
            log_height,
            next_log_height,
            params.log_blowup + params.log_final_poly_len,
            params.max_log_arity,
        );
        let (commitment, round) = params.mmcs.commit_cuda_v7_fri_hiding(codeword, log_arity);
        challenger.observe(commitment.clone());
        commits.push(commitment);
        commit_pow_witnesses.push(challenger.grind(params.commit_proof_of_work_bits));

        let beta: ExtVal5 = challenger.sample_algebra_element();
        let mut beta_step = beta;
        let mut betas = Vec::with_capacity(log_arity);
        for _ in 0..log_arity {
            betas.push(beta_step);
            beta_step = beta_step.square();
        }
        let folded_height = round.codeword.height() >> log_arity;
        let add_next = inputs.first().is_some_and(|i| i.height() == folded_height);
        let beta_power = beta.exp_power_of_2(log_arity);
        let g_inv = Val::two_adic_generator(log_height).inverse();
        codeword = v7_fri_fold_resident(
            &round.codeword,
            add_next.then(|| &inputs[0]),
            &betas,
            log_arity,
            beta_power,
            g_inv,
        );
        if add_next {
            inputs.remove(0);
        }
        rounds.push(round);
        log_arities.push(log_arity);
    }
    assert!(inputs.is_empty());

    let final_matrix = codeword.to_row_major_matrix();
    let mut final_values = final_matrix
        .values
        .as_chunks::<V7_EXT5_DEGREE>()
        .0
        .iter()
        .take(params.final_poly_len())
        .map(|chunk| ext5_from_goldilocks(chunk))
        .collect_vec();
    reverse_slice_index_bits(&mut final_values);
    let final_poly = Radix2DFTSmallBatch::<Val>::default().idft_algebra(final_values);
    challenger.observe_algebra_slice(&final_poly);

    for &log_arity in &log_arities {
        challenger.observe(Val::from_usize(log_arity));
    }
    let query_pow_witness = challenger.grind(params.query_proof_of_work_bits);
    let query_indices = iter::repeat_with(|| challenger.sample_bits(log_global_max_height))
        .take(params.num_queries)
        .collect_vec();

    let input_openings = prover_data_with_opening_points
        .iter()
        .map(|(data, _)| {
            let log_height = log2_strict_usize(input_mmcs.get_max_height(data));
            let indices = query_indices
                .iter()
                .map(|&index| index >> (log_global_max_height - log_height))
                .collect_vec();
            let (opened_values, opening_proof) = input_mmcs.open_multi_batch(&indices, data);
            BatchMultiOpening {
                opened_values,
                opening_proof,
            }
        })
        .collect_vec();

    let mut current_indices = query_indices;
    let commit_phase_openings = rounds
        .iter()
        .zip(&log_arities)
        .map(|(round, &log_arity)| {
            let arity = 1usize << log_arity;
            let positions = current_indices
                .iter()
                .map(|&index| index % arity)
                .collect_vec();
            let group_indices = current_indices
                .iter()
                .map(|&index| index >> log_arity)
                .collect_vec();
            let (opened_rows, opening_proof) = params
                .mmcs
                .open_cuda_v7_fri_hiding_batch(round, &group_indices);
            current_indices = group_indices;
            let sibling_values = positions
                .into_iter()
                .zip(opened_rows)
                .map(|(index_in_group, opened)| {
                    assert_eq!(opened.len(), arity, "FRI opening arity mismatch");
                    opened
                        .into_iter()
                        .enumerate()
                        .filter_map(|(col, val)| (col != index_in_group).then_some(val))
                        .collect()
                })
                .collect_vec();
            CommitPhaseMultiStep {
                log_arity: u8::try_from(log_arity).expect("FRI arity exceeds u8"),
                sibling_values,
                opening_proof,
            }
        })
        .collect_vec();

    FriProof {
        commit_phase_commits: commits,
        commit_pow_witnesses,
        input_openings,
        commit_phase_openings,
        final_poly,
        query_pow_witness,
    }
}

/// CUDA Protocol `v7-zk` 2× odd-coset hiding two-adic FRI PCS (`BLAKE2b-512`
/// salted MMCS + `Fp^5` + mandatory `FriBatching::Tensor`).
pub struct CudaV7HidingTensorTwoAdicFriPcs<Dft, FriMmcs> {
    dft: Dft,
    mmcs: CudaV7HidingMmcs,
    fri: InnerFriParameters<FriMmcs>,
    spill_dir: Option<PathBuf>,
}

impl<Dft, FriMmcs> CudaV7HidingTensorTwoAdicFriPcs<Dft, FriMmcs> {
    #[must_use]
    pub const fn new(dft: Dft, mmcs: CudaV7HidingMmcs, fri: InnerFriParameters<FriMmcs>) -> Self {
        Self {
            dft,
            mmcs,
            fri,
            spill_dir: None,
        }
    }

    pub fn set_spill_dir(&mut self, dir: Option<PathBuf>) {
        self.mmcs.set_spill_dir(dir.clone());
        self.spill_dir = dir;
    }

    #[must_use]
    pub fn spill_dir(&self) -> Option<&Path> {
        self.spill_dir.as_deref()
    }

    #[must_use]
    pub(crate) const fn device_id(&self) -> i32 {
        self.mmcs.device_id()
    }

    #[must_use]
    pub(crate) const fn dft(&self) -> &Dft {
        &self.dft
    }
}

impl<FriMmcs> CudaV7HidingTensorTwoAdicFriPcs<CudaDft, FriMmcs> {
    fn commit_prepared_with_seed(
        &self,
        prepared: Vec<(TwoAdicMultiplicativeCoset<Val>, RowMajorMatrix<Val>)>,
        added_bits: usize,
        salt_seed: [u8; 32],
    ) -> (Commitment64, CudaV7HidingMmcsData<RowMajorMatrix<Val>>) {
        let lde_dims: Vec<Dimensions> = prepared
            .iter()
            .map(|(_, m)| Dimensions {
                width: m.width(),
                height: m.height() << added_bits,
            })
            .collect();
        let all_supported = prepared
            .iter()
            .all(|(_, m)| CudaDft::supports_cuda_coset_lde(m.height(), m.width(), added_bits));
        let max_scratch = if all_supported {
            prepared
                .iter()
                .map(|(d, m)| {
                    self.dft
                        .lde_plan(m.height(), m.width(), added_bits, Val::GENERATOR / d.shift())
                        .scratch_bytes()
                })
                .max()
                .unwrap_or(0)
        } else {
            usize::MAX
        };
        let (free_bytes, _) = super::device_memory_info(self.mmcs.device_id());
        let plan = V7MemoryPlan::plan_commit(
            &lde_dims,
            free_bytes,
            0,
            super::minimum_free_bytes(),
            max_scratch,
        );
        match (all_supported, plan.placement) {
            (true, V7CommitPlacement::Resident) => {
                let ldes: Vec<CudaLde> = prepared
                    .iter()
                    .map(|(domain, mat)| {
                        let shift = Val::GENERATOR / domain.shift();
                        let lde = self.dft.coset_lde_batch_resident(mat, added_bits, shift);
                        unsafe { lde.release_trace() };
                        lde
                    })
                    .collect();
                if self.spill_dir.is_some() {
                    self.mmcs.commit_cuda_spillable_with_seed(ldes, salt_seed)
                } else {
                    self.mmcs.commit_cuda_resident_with_seed(ldes, salt_seed)
                }
            }
            (_, V7CommitPlacement::HybridWindowed) => {
                let host_ldes: Vec<Option<RowMajorMatrix<Val>>> = prepared
                    .into_iter()
                    .map(|(domain, mat)| {
                        let shift = Val::GENERATOR / domain.shift();
                        Some(
                            self.dft
                                .coset_lde_batch(mat, added_bits, shift)
                                .bit_reverse_rows()
                                .to_row_major_matrix(),
                        )
                    })
                    .collect();
                let n = host_ldes.len();
                let resident = (0..n).map(|_| None).collect();
                let spilled = (0..n).map(|_| None).collect();
                self.mmcs
                    .commit_cuda_hybrid_with_seed(resident, host_ldes, spilled, salt_seed)
            }
            _ => {
                let host_ldes: Vec<RowMajorMatrix<Val>> = prepared
                    .into_iter()
                    .map(|(domain, mat)| {
                        let shift = Val::GENERATOR / domain.shift();
                        self.dft
                            .coset_lde_batch(mat, added_bits, shift)
                            .bit_reverse_rows()
                            .to_row_major_matrix()
                    })
                    .collect();
                self.mmcs.commit_cpu_with_seed(host_ldes, salt_seed)
            }
        }
    }

    /// Commits shifted-coefficient matrices (`row r = g^r * a_r`, height `2N`)
    /// onto the `2N * B` LDE coset under a fresh CSPRNG `salt_seed`.
    pub(crate) fn commit_shifted_coeffs_v7_zk(
        &self,
        shifted_matrices: Vec<RowMajorMatrix<Val>>,
    ) -> (Commitment64, CudaV7HidingMmcsData<RowMajorMatrix<Val>>) {
        let log_blowup = self.fri.log_blowup;
        let salt_seed = random_seed();
        let dims: Vec<Dimensions> = shifted_matrices
            .iter()
            .map(|m| Dimensions {
                width: m.width(),
                height: m.height() << log_blowup,
            })
            .collect();
        let all_supported = shifted_matrices.iter().all(|m| {
            CudaDft::supports_cuda_shifted_coeffs_lde(m.height(), m.width(), log_blowup)
        });
        let max_scratch = if all_supported {
            shifted_matrices
                .iter()
                .map(|m| {
                    self.dft
                        .forward_plan(m.height() << log_blowup, m.width())
                        .scratch_bytes()
                })
                .max()
                .unwrap_or(0)
        } else {
            usize::MAX
        };
        let (free_bytes, _) = super::device_memory_info(self.mmcs.device_id());
        let plan = V7MemoryPlan::plan_commit(
            &dims,
            free_bytes,
            0,
            super::minimum_free_bytes(),
            max_scratch,
        );
        match (all_supported, plan.placement) {
            (true, V7CommitPlacement::Resident) => {
                let ldes: Vec<CudaLde> = shifted_matrices
                    .iter()
                    .map(|m| self.dft.shifted_coeffs_to_lde_resident(m, log_blowup))
                    .collect();
                if self.spill_dir.is_some() {
                    self.mmcs.commit_cuda_spillable_with_seed(ldes, salt_seed)
                } else {
                    self.mmcs.commit_cuda_resident_with_seed(ldes, salt_seed)
                }
            }
            (_, V7CommitPlacement::HybridWindowed) => {
                let host: Vec<Option<RowMajorMatrix<Val>>> = shifted_matrices
                    .into_iter()
                    .map(|m| Some(lde_from_shifted_coefficients(&self.dft, m, log_blowup)))
                    .collect();
                let n = host.len();
                let resident = (0..n).map(|_| None).collect();
                let spilled = (0..n).map(|_| None).collect();
                self.mmcs
                    .commit_cuda_hybrid_with_seed(resident, host, spilled, salt_seed)
            }
            _ => {
                let host: Vec<RowMajorMatrix<Val>> = shifted_matrices
                    .into_iter()
                    .map(|m| lde_from_shifted_coefficients(&self.dft, m, log_blowup))
                    .collect();
                self.mmcs.commit_cpu_with_seed(host, salt_seed)
            }
        }
    }

    fn re_evaluate_from_lde<'a>(
        &self,
        lde_mat: RowMajorMatrix<Val>,
        poly_height: usize,
        domain: TwoAdicMultiplicativeCoset<Val>,
    ) -> BitReversedMatrixView<RowMajorMatrixCow<'a, Val>> {
        let mut coeffs = self.dft.coset_idft_batch(lde_mat, Val::GENERATOR);
        let width = coeffs.width();
        coeffs.values.truncate(poly_height * width);
        let target_size = PolynomialSpace::size(&domain);
        coeffs.values.resize(target_size * width, Val::ZERO);
        let result = self
            .dft
            .coset_dft_batch(coeffs, domain.shift())
            .bit_reverse_rows()
            .to_row_major_matrix();
        let result_width = result.width();
        RowMajorMatrixCow::new(Cow::Owned(result.values), result_width).bit_reverse_rows()
    }
}

impl<FriMmcs, Challenger> Pcs<ExtVal5, Challenger>
    for CudaV7HidingTensorTwoAdicFriPcs<CudaDft, FriMmcs>
where
    FriMmcs: CapValidatingMmcs<ExtVal5> + CudaV7HidingFriMmcs<ExtVal5>,
    Challenger:
        FieldChallenger<Val> + CanObserve<FriMmcs::Commitment> + GrindingChallenger<Witness = Val>,
{
    type Domain = TwoAdicMultiplicativeCoset<Val>;
    type Commitment = Commitment64;
    type ProverData = CudaV7HidingMmcsData<RowMajorMatrix<Val>>;
    type EvaluationsOnDomain<'a> = BitReversedMatrixView<RowMajorMatrixCow<'a, Val>>;
    type Proof = FriProof<ExtVal5, FriMmcs, Val, Vec<BatchMultiOpening<Val, CudaV7HidingMmcs>>>;
    type Error = FriError<FriMmcs::Error, MerkleTreeError>;
    const ZK: bool = true;

    fn natural_domain_for_degree(&self, degree: usize) -> Self::Domain {
        TwoAdicMultiplicativeCoset::new(Val::ONE, log2_strict_usize(degree)).unwrap()
    }

    fn log_max_lde_height(&self) -> usize {
        Val::TWO_ADICITY
    }

    fn commit(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
    ) -> (Self::Commitment, Self::ProverData) {
        let prepared: Vec<(Self::Domain, RowMajorMatrix<Val>)> = evaluations
            .into_iter()
            .map(|(domain, evals)| (domain, interleave_random_rows(&evals)))
            .collect();
        self.commit_prepared_with_seed(prepared, self.fri.log_blowup, random_seed())
    }

    fn commit_preprocessing(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
    ) -> (Self::Commitment, Self::ProverData) {
        let items: Vec<(Self::Domain, RowMajorMatrix<Val>)> = evaluations.into_iter().collect();
        self.commit_prepared_with_seed(items, self.fri.log_blowup + 1, v7_preprocessed_salt_seed())
    }

    fn get_quotient_ldes(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
        _num_chunks: usize,
    ) -> Vec<RowMajorMatrix<Val>> {
        evaluations
            .into_iter()
            .map(|(domain, evals)| {
                let interleaved = interleave_random_rows(&evals);
                let shift = Val::GENERATOR / domain.shift();
                self.dft
                    .coset_lde_batch(interleaved, self.fri.log_blowup, shift)
                    .bit_reverse_rows()
                    .to_row_major_matrix()
            })
            .collect()
    }

    fn commit_ldes(&self, ldes: Vec<RowMajorMatrix<Val>>) -> (Self::Commitment, Self::ProverData) {
        let salt_seed = random_seed();
        let dims: Vec<Dimensions> = ldes.iter().map(Matrix::dimensions).collect();
        let (free_bytes, _) = super::device_memory_info(self.mmcs.device_id());
        let plan = V7MemoryPlan::plan_commit(&dims, free_bytes, 0, super::minimum_free_bytes(), 0);
        match plan.placement {
            V7CommitPlacement::Resident => {
                let dev_ldes: Vec<CudaLde> = ldes
                    .iter()
                    .map(|m| CudaLde::from_row_major_matrix(self.mmcs.device_id(), m))
                    .collect();
                if self.spill_dir.is_some() {
                    self.mmcs
                        .commit_cuda_spillable_with_seed(dev_ldes, salt_seed)
                } else {
                    self.mmcs
                        .commit_cuda_resident_with_seed(dev_ldes, salt_seed)
                }
            }
            V7CommitPlacement::HybridWindowed => {
                let n = ldes.len();
                let host = ldes.into_iter().map(Some).collect();
                let resident = (0..n).map(|_| None).collect();
                let spilled = (0..n).map(|_| None).collect();
                self.mmcs
                    .commit_cuda_hybrid_with_seed(resident, host, spilled, salt_seed)
            }
            V7CommitPlacement::CpuFallback => self.mmcs.commit_cpu_with_seed(ldes, salt_seed),
        }
    }

    fn get_evaluations_on_domain<'a>(
        &self,
        prover_data: &'a Self::ProverData,
        idx: usize,
        domain: Self::Domain,
    ) -> Self::EvaluationsOnDomain<'a> {
        let lde = self.mmcs.get_matrices(prover_data)[idx];
        let domain_size = PolynomialSpace::size(&domain);
        if domain.shift() == Val::GENERATOR && lde.height() >= domain_size {
            return lde.split_rows(domain_size).0.as_cow().bit_reverse_rows();
        }
        let poly_height = lde.height() >> self.fri.log_blowup;
        let lde_mat = lde.as_view().bit_reverse_rows().to_row_major_matrix();
        self.re_evaluate_from_lde(lde_mat, poly_height, domain)
    }

    fn open(
        &self,
        commitment_data_with_opening_points: Vec<
            ProverDataWithOpeningPoints<'_, ExtVal5, Self::ProverData>,
        >,
        challenger: &mut Challenger,
    ) -> (OpenedValues<ExtVal5>, Self::Proof) {
        let dims_and_points: Vec<(Vec<Dimensions>, &Vec<Vec<ExtVal5>>)> =
            commitment_data_with_opening_points
                .iter()
                .map(|(data, points)| (self.mmcs.dimensions(data), points))
                .collect();

        let global_max_height = dims_and_points
            .iter()
            .flat_map(|(dims, _)| dims.iter().map(|d| d.height))
            .max()
            .expect("No matrices supplied");
        let log_global_max_height = log2_strict_usize(global_max_height);

        let mut opened_max_width = 0usize;
        let mut openings_per_height = [0usize; 33];
        let mut distinct_heights = [false; 33];
        let mut point_max_log: LinearMap<ExtVal5, usize> = LinearMap::new();
        for (dims, points) in &dims_and_points {
            for (dim, pts) in dims.iter().zip(*points) {
                if !pts.is_empty() {
                    opened_max_width = opened_max_width.max(dim.width);
                    let lh = log2_strict_usize(dim.height);
                    openings_per_height[lh] += pts.len();
                    distinct_heights[lh] = true;
                    for &pt in pts {
                        if let Some(cur) = point_max_log.get_mut(&pt) {
                            *cur = (*cur).max(lh);
                        } else {
                            point_max_log.insert(pt, lh);
                        }
                    }
                }
            }
        }
        let max_openings_per_height = openings_per_height.into_iter().max().unwrap_or(0);
        let distinct_reduced_rows: usize = distinct_heights
            .iter()
            .enumerate()
            .filter_map(|(lh, &used)| used.then_some(1usize << lh))
            .sum();
        let total_inv_elems: usize = point_max_log.iter().map(|(_, lh)| 1usize << *lh).sum();
        let final_fri_height = self.fri.blowup() * self.fri.final_poly_len();

        let device_id = self.mmcs.device_id();
        let datas_ref: Vec<&Self::ProverData> = commitment_data_with_opening_points
            .iter()
            .map(|(d, _)| *d)
            .collect();
        let initial_free = super::device_memory_info(device_id).0;
        let fri_plan = V7FriWorkspacePlan::plan(
            global_max_height,
            total_inv_elems,
            distinct_reduced_rows,
            initial_free,
            0,
            super::minimum_free_bytes(),
        );
        let free_after_evict = if fri_plan.fits_resident {
            initial_free
        } else {
            self.mmcs.ensure_device_headroom_batch(
                &datas_ref,
                fri_plan
                    .total_bytes
                    .saturating_add(super::minimum_free_bytes()),
            )
        };
        let use_gpu_fri = global_max_height > final_fri_height
            && total_inv_elems > 0
            && fri_plan
                .total_bytes
                .saturating_add(super::minimum_free_bytes())
                <= free_after_evict;

        if use_gpu_fri {
            let coset = bit_reversed_coset::<Val>(log_global_max_height);
            let mut inv_offsets: LinearMap<ExtVal5, usize> = LinearMap::new();
            let mut ws_points = Vec::new();
            let mut ws_counts = Vec::new();
            let mut offset = 0usize;
            for (pt, lh) in point_max_log.iter() {
                inv_offsets.insert(*pt, offset);
                ws_points.push(*pt);
                let cnt = 1usize << *lh;
                ws_counts.push(cnt);
                offset += cnt;
            }

            let cpu_round_matrices: Vec<Vec<Option<&RowMajorMatrix<Val>>>> =
                commitment_data_with_opening_points
                    .iter()
                    .map(|(data, _)| self.mmcs.cpu_matrices(data))
                    .collect();
            let spilled_round_matrices: Vec<Vec<Option<&SpilledMatrix>>> =
                commitment_data_with_opening_points
                    .iter()
                    .map(|(data, _)| self.mmcs.spilled_matrices(data))
                    .collect();
            let any_cpu = cpu_round_matrices.iter().flatten().any(Option::is_some);
            let cpu_inv_denoms = if any_cpu {
                compute_inverse_denominators_from_dims(&dims_and_points, &coset)
            } else {
                LinearMap::new()
            };
            let cpu_adjusted_weights: LinearMap<ExtVal5, Vec<ExtVal5>> = cpu_inv_denoms
                .iter()
                .map(|(pt, denoms)| (*pt, compute_adjusted_weights(*pt, denoms)))
                .collect();

            let mut workspace = CudaV7FriWorkspace::new(device_id, &ws_points, &ws_counts, &coset);

            let mut all_opened_values: OpenedValues<ExtVal5> =
                Vec::with_capacity(commitment_data_with_opening_points.len());
            for ((((data, points), (dims, _)), cpu_mats), spilled_mats) in
                commitment_data_with_opening_points
                    .iter()
                    .zip(&dims_and_points)
                    .zip(&cpu_round_matrices)
                    .zip(&spilled_round_matrices)
            {
                let mut round_opened = Vec::with_capacity(points.len());
                for (mat_idx, pts) in points.iter().enumerate() {
                    if pts.is_empty() {
                        round_opened.push(Vec::new());
                        continue;
                    }
                    let h = dims[mat_idx].height >> self.fri.log_blowup;
                    let opened_mat: Vec<Vec<ExtVal5>> = if let Some(lde) = data.resident(mat_idx) {
                        let lh = log2_strict_usize(h);
                        let shift_pow = Val::GENERATOR.exp_power_of_2(lh);
                        let mut tasks = Vec::with_capacity(pts.len());
                        for (pt_i, &pt) in pts.iter().enumerate() {
                            let scale = (pt.exp_power_of_2(lh) - shift_pow)
                                * (Val::from_usize(h) * shift_pow).inverse();
                            tasks.push(V7InterpolationTask {
                                lde: lde.raw_handle(),
                                height: h,
                                inv_offset: *inv_offsets.get(&pt).unwrap(),
                                output_offset: pt_i * lde.width(),
                                scale: ext5_to_u64(scale),
                            });
                        }
                        let flat = workspace.interpolate(&tasks, pts.len() * lde.width());
                        flat.chunks_exact(lde.width())
                            .map(<[ExtVal5]>::to_vec)
                            .collect()
                    } else if let Some(sp) = spilled_mats[mat_idx] {
                        let lh = log2_strict_usize(h);
                        let shift_pow = Val::GENERATOR.exp_power_of_2(lh);
                        let mat_inv: Vec<usize> =
                            pts.iter().map(|pt| *inv_offsets.get(pt).unwrap()).collect();
                        let mat_scales: Vec<ExtVal5> = pts
                            .iter()
                            .map(|&pt| {
                                (pt.exp_power_of_2(lh) - shift_pow)
                                    * (Val::from_usize(h) * shift_pow).inverse()
                            })
                            .collect();
                        workspace.interpolate_spilled(sp, h, &mat_inv, &mat_scales)
                    } else {
                        let mat = cpu_mats[mat_idx].expect("v7-zk matrix has no backend");
                        let view = mat.as_view();
                        let (low_coset, _) = view.split_rows(h);
                        pts.iter()
                            .map(|&pt| {
                                let adj = &cpu_adjusted_weights.get(&pt).unwrap()[..h];
                                low_coset.interpolate_coset_with_precomputation(
                                    Val::GENERATOR,
                                    pt,
                                    adj,
                                )
                            })
                            .collect()
                    };
                    for ys in &opened_mat {
                        challenger.observe_algebra_slice(ys);
                    }
                    round_opened.push(opened_mat);
                }
                all_opened_values.push(round_opened);
            }

            let schedule = FriBatchingSchedule::<ExtVal5>::sample(
                FriBatching::Tensor,
                opened_max_width,
                max_openings_per_height,
                challenger,
            );
            let (col_weights, open_weights) = match &schedule {
                FriBatchingSchedule::Tensor {
                    col_weights,
                    open_weights,
                } => (col_weights.as_slice(), open_weights.as_slice()),
                FriBatchingSchedule::Horner { .. } => unreachable!(),
            };
            let packed_col_weights = pack_ext_weights::<Val, ExtVal5>(col_weights);

            let mut opening_idx_by_height = [0usize; 33];
            let mut gpu_reduced: [Option<CudaV7ReducedOpening>; 33] = core::array::from_fn(|_| None);
            let mut cpu_reduced: [Option<Vec<ExtVal5>>; 33] = core::array::from_fn(|_| None);
            let mut gpu_tasks: Vec<V7ReductionTask> = Vec::new();

            for (((((data, points), (dims, _)), openings_round), cpu_mats), spilled_mats) in
                commitment_data_with_opening_points
                    .iter()
                    .zip(&dims_and_points)
                    .zip(&all_opened_values)
                    .zip(&cpu_round_matrices)
                    .zip(&spilled_round_matrices)
            {
                for (mat_idx, (pts, openings)) in points.iter().zip(openings_round).enumerate() {
                    if pts.is_empty() || openings.is_empty() {
                        continue;
                    }
                    let dim = dims[mat_idx];
                    let lh = log2_strict_usize(dim.height);
                    let target = gpu_reduced[lh]
                        .get_or_insert_with(|| CudaV7ReducedOpening::new(device_id, dim.height));

                    let mut point_params = Vec::with_capacity(pts.len());
                    for (&pt, vals) in pts.iter().zip(openings) {
                        let w_open = open_weights[opening_idx_by_height[lh]];
                        opening_idx_by_height[lh] += 1;
                        let rv: ExtVal5 =
                            dot_product(col_weights.iter().copied(), vals.iter().copied());
                        point_params.push((pt, w_open, rv));
                    }

                    if let Some(lde) = data.resident(mat_idx) {
                        for &(pt, w_open, rv) in &point_params {
                            gpu_tasks.push(V7ReductionTask {
                                reduced: target.raw_mut(),
                                lde: lde.raw_handle(),
                                height: dim.height,
                                inv_offset: *inv_offsets.get(&pt).unwrap(),
                                y: ext5_to_u64(rv),
                                offset: ext5_to_u64(w_open),
                                row_start: 0,
                            });
                        }
                    } else if let Some(sp) = spilled_mats[mat_idx] {
                        let inv_offs: Vec<usize> = point_params
                            .iter()
                            .map(|(pt, _, _)| *inv_offsets.get(pt).unwrap())
                            .collect();
                        let rvs: Vec<ExtVal5> = point_params.iter().map(|(_, _, rv)| *rv).collect();
                        let w_offs: Vec<ExtVal5> =
                            point_params.iter().map(|(_, w, _)| *w).collect();
                        workspace.reduce_spilled(
                            target,
                            sp,
                            &inv_offs,
                            &rvs,
                            &w_offs,
                            col_weights,
                        );
                    } else {
                        let mat = cpu_mats[mat_idx].expect("v7-zk CPU matrix missing");
                        let cpu_target = cpu_reduced[lh].get_or_insert_with(|| {
                            crate::hugepage::alloc_hugepage_p3_zero_vec::<ExtVal5>(dim.height)
                        });
                        let compressed: Vec<ExtVal5> = mat
                            .as_view()
                            .rowwise_packed_dot_product::<ExtVal5>(&packed_col_weights)
                            .collect();
                        for &(pt, w_open, rv) in &point_params {
                            let inv_d = cpu_inv_denoms.get(&pt).unwrap().as_slice();
                            compressed
                                .par_iter()
                                .zip(cpu_target.par_iter_mut())
                                .zip(inv_d.par_iter())
                                .for_each(|((&row_c, ro), &inv)| {
                                    *ro += w_open * (rv - row_c) * inv;
                                });
                        }
                    }
                }
            }
            workspace.reduce(&gpu_tasks, col_weights);
            drop(workspace);

            for lh in 0..33 {
                if let Some(cpu_vec) = cpu_reduced[lh].take() {
                    let target = gpu_reduced[lh]
                        .get_or_insert_with(|| CudaV7ReducedOpening::new(device_id, 1usize << lh));
                    target.add_host(&cpu_vec);
                }
            }

            let fri_inputs: Vec<CudaV7ReducedOpening> =
                gpu_reduced.into_iter().rev().flatten().collect();
            let fri_proof = prove_fri_v7_zk_cuda_resident(
                &self.fri,
                fri_inputs,
                challenger,
                log_global_max_height,
                &commitment_data_with_opening_points,
                &self.mmcs,
            );
            return (all_opened_values, fri_proof);
        }

        // Exact CPU fallback.
        let coset = crate::p3_adapter::spill::build_bitrev_coset(log_global_max_height);
        let inv_denoms = compute_inverse_denominators_from_dims(&dims_and_points, &coset);
        drop(coset);
        let adjusted_weights: LinearMap<ExtVal5, Vec<ExtVal5>> = inv_denoms
            .iter()
            .map(|(pt, denoms)| (*pt, compute_adjusted_weights(*pt, denoms)))
            .collect();
        let all_opened_values: OpenedValues<ExtVal5> = commitment_data_with_opening_points
            .iter()
            .zip(&dims_and_points)
            .map(|((data, points), (dims, _))| {
                let mats = self.mmcs.get_matrices(data);
                points
                    .iter()
                    .enumerate()
                    .map(|(mat_idx, pts)| {
                        if pts.is_empty() {
                            return Vec::new();
                        }
                        let h = dims[mat_idx].height >> self.fri.log_blowup;
                        let view = mats[mat_idx].as_view();
                        let (low_coset, _) = view.split_rows(h);
                        pts.iter()
                            .map(|&pt| {
                                let adj = &adjusted_weights.get(&pt).unwrap()[..h];
                                let ys = low_coset.interpolate_coset_with_precomputation(
                                    Val::GENERATOR,
                                    pt,
                                    adj,
                                );
                                challenger.observe_algebra_slice(&ys);
                                ys
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();
        drop(adjusted_weights);

        let schedule = FriBatchingSchedule::<ExtVal5>::sample(
            FriBatching::Tensor,
            opened_max_width,
            max_openings_per_height,
            challenger,
        );
        let (col_weights, open_weights) = match &schedule {
            FriBatchingSchedule::Tensor {
                col_weights,
                open_weights,
            } => (col_weights.as_slice(), open_weights.as_slice()),
            FriBatchingSchedule::Horner { .. } => unreachable!(),
        };
        let packed_col_weights = pack_ext_weights::<Val, ExtVal5>(col_weights);

        let mut opening_idx_by_height = [0usize; 33];
        let mut reduced_openings: [Option<Vec<ExtVal5>>; 33] = core::array::from_fn(|_| None);
        for (((data, points), (dims, _)), openings_round) in commitment_data_with_opening_points
            .iter()
            .zip(&dims_and_points)
            .zip(&all_opened_values)
        {
            let mats = self.mmcs.get_matrices(data);
            for (mat_idx, (pts, openings)) in points.iter().zip(openings_round).enumerate() {
                if pts.is_empty() || openings.is_empty() {
                    continue;
                }
                let dim = dims[mat_idx];
                let lh = log2_strict_usize(dim.height);
                let ro_vec = reduced_openings[lh].get_or_insert_with(|| {
                    crate::hugepage::alloc_hugepage_p3_zero_vec::<ExtVal5>(dim.height)
                });
                let compressed: Vec<ExtVal5> = mats[mat_idx]
                    .as_view()
                    .rowwise_packed_dot_product::<ExtVal5>(&packed_col_weights)
                    .collect();
                for (&pt, vals) in pts.iter().zip(openings) {
                    let w_open = open_weights[opening_idx_by_height[lh]];
                    opening_idx_by_height[lh] += 1;
                    let rv: ExtVal5 =
                        dot_product(col_weights.iter().copied(), vals.iter().copied());
                    let inv_d = inv_denoms.get(&pt).unwrap().as_slice();
                    compressed
                        .par_iter()
                        .zip(ro_vec.par_iter_mut())
                        .zip(inv_d.par_iter())
                        .for_each(|((&row_c, ro), &inv)| {
                            *ro += w_open * (rv - row_c) * inv;
                        });
                }
            }
        }
        let fri_input: Vec<Vec<ExtVal5>> = reduced_openings.into_iter().rev().flatten().collect();
        let folding: TwoAdicFriFoldingForMmcs<Val, CudaV7HidingMmcs> =
            TwoAdicFriFolding(PhantomData);
        let fri_proof = prover::prove_fri(
            &folding,
            &self.fri,
            fri_input,
            challenger,
            log_global_max_height,
            &commitment_data_with_opening_points,
            &self.mmcs,
        );
        (all_opened_values, fri_proof)
    }

    fn verify(
        &self,
        rounds: Vec<CommitmentWithOpeningPoints<ExtVal5, Self::Commitment, Self::Domain>>,
        proof: &Self::Proof,
        challenger: &mut Challenger,
    ) -> Result<(), Self::Error> {
        let mut rounds_doubled = Vec::with_capacity(rounds.len());
        for (comm, mats) in rounds {
            let mut doubled_mats = Vec::with_capacity(mats.len());
            for (domain, pts_and_vals) in mats {
                let ext_log_size = log2_strict_usize(PolynomialSpace::size(&domain)) + 1;
                let ext_domain = TwoAdicMultiplicativeCoset::new(domain.shift(), ext_log_size)
                    .ok_or(FriError::GlobalMaxHeightTooLarge {
                        log_global_max_height: ext_log_size + self.fri.log_blowup,
                        two_adicity: Val::TWO_ADICITY,
                    })?;
                doubled_mats.push((ext_domain, pts_and_vals));
            }
            rounds_doubled.push((comm, doubled_mats));
        }

        validate_fri_commitment_caps(&self.fri, proof, &rounds_doubled, &self.mmcs)?;
        for (_, round) in &rounds_doubled {
            for (_, mat) in round {
                for (_, point) in mat {
                    challenger.observe_algebra_slice(point);
                }
            }
        }
        let folding: TwoAdicFriFoldingForMmcs<Val, CudaV7HidingMmcs> =
            TwoAdicFriFolding(PhantomData);
        verify_fri_with_batching(
            &folding,
            &self.fri,
            proof,
            challenger,
            &rounds_doubled,
            &self.mmcs,
            FriBatching::Tensor,
        )?;
        Ok(())
    }

    fn build_periodic_lde_table(
        &self,
        periodic_cols: &[Vec<Val>],
        trace_domain: Self::Domain,
        quotient_domain: Self::Domain,
    ) -> PeriodicLdeTable<Val> {
        build_periodic_lde_table_two_adic(&self.dft, periodic_cols, &trace_domain, &quotient_domain)
    }
}

/// Domain-mapped inner CUDA Protocol `v7-zk` PCS.
pub type CudaV7ZkInnerPcs = DomainMappedPcs<
    CudaV7HidingTensorTwoAdicFriPcs<CudaDft, CudaV7HidingChallengeMmcs<ExtVal5>>,
>;

/// CUDA Protocol `v7-zk` FRI PCS adapter.
pub type CudaV7ZkPcs = FriPcs<
    Val,
    ExtVal5,
    Blake2b512V7Challenger<ExtVal5>,
    CudaDft,
    CudaV7HidingMmcs,
    CudaV7HidingChallengeMmcs<ExtVal5>,
    CudaV7ZkInnerPcs,
>;

/// CUDA-accelerated Protocol `v7-zk` (`F9 02`) STARK configuration, wire-identical
/// to CPU `GoldilocksBlake2b512V7ZkConfig`.
pub struct CudaGoldilocksV7ZkConfig {
    pcs: CudaV7ZkPcs,
    commitment_params: CommitmentParameters,
    fri_params: FriParameters,
    max_log_degree: usize,
    min_log_degree: usize,
    max_quotient_degree: usize,
    randomizer_width: usize,
    stage_1_pinning: bool,
    batch_row_budget: Option<BatchRowBudget>,
    fixed_outer_shape: bool,
}

impl CudaGoldilocksV7ZkConfig {
    #[must_use]
    pub fn new(commitment_params: CommitmentParameters, fri_params: FriParameters) -> Self {
        Self::on_device_with_randomizer_width(
            commitment_params,
            fri_params,
            V7_ZK_RANDOMIZER_WIDTH,
            super::configured_device(),
        )
    }

    #[must_use]
    pub fn on_device(
        commitment_params: CommitmentParameters,
        fri_params: FriParameters,
        device_id: i32,
    ) -> Self {
        Self::on_device_with_randomizer_width(
            commitment_params,
            fri_params,
            V7_ZK_RANDOMIZER_WIDTH,
            device_id,
        )
    }

    #[must_use]
    pub fn on_device_with_randomizer_width(
        commitment_params: CommitmentParameters,
        fri_params: FriParameters,
        randomizer_width: usize,
        device_id: i32,
    ) -> Self {
        assert!(
            randomizer_width >= V7_ZK_RANDOMIZER_WIDTH,
            "v7-zk randomizer width must be >= {V7_ZK_RANDOMIZER_WIDTH}"
        );
        let dft = CudaDft::new(device_id);
        let val_mmcs = CudaV7HidingMmcs::new(commitment_params.cap_height, device_id);
        let challenge_mmcs = CudaV7HidingChallengeMmcs::new(val_mmcs.clone());
        let inner_fri = InnerFriParameters {
            log_blowup: commitment_params.log_blowup,
            log_final_poly_len: fri_params.log_final_poly_len,
            max_log_arity: fri_params.max_log_arity,
            num_queries: fri_params.num_queries,
            commit_proof_of_work_bits: fri_params.commit_proof_of_work_bits,
            query_proof_of_work_bits: fri_params.query_proof_of_work_bits,
            mmcs: challenge_mmcs,
        };
        let inner_pcs = DomainMappedPcs::new(CudaV7HidingTensorTwoAdicFriPcs::new(
            dft, val_mmcs, inner_fri,
        ));
        let pcs = CudaV7ZkPcs::new(inner_pcs, commitment_params, fri_params);
        let min_log_degree = min_zk_log_degree(
            fri_params.num_queries,
            <ExtVal5 as ExtensionOf<Val>>::D,
            fri_params.max_log_arity,
        );
        Self {
            pcs,
            commitment_params,
            fri_params,
            max_log_degree: Val::TWO_ADICITY - commitment_params.log_blowup - 1,
            min_log_degree,
            max_quotient_degree: 1usize << commitment_params.log_blowup,
            randomizer_width,
            stage_1_pinning: true,
            batch_row_budget: None,
            fixed_outer_shape: V7_ZK_FIXED_OUTER_SHAPE,
        }
    }

    #[must_use]
    pub fn inner_default() -> Self {
        Self::new(V7_INNER_COMMIT_PARAMS, V7_INNER_FRI_PARAMS)
    }

    #[must_use]
    pub fn inner_lb4_default() -> Self {
        Self::new(V7_INNER_LB4_COMMIT_PARAMS, V7_INNER_LB4_FRI_PARAMS)
    }

    #[must_use]
    pub fn ep1_default() -> Self {
        Self::new(V7_EP1_COMMIT_PARAMS, V7_EP1_FRI_PARAMS)
    }

    #[must_use]
    pub const fn fixed_outer_shape(&self) -> bool {
        self.fixed_outer_shape
    }

    #[must_use]
    pub const fn with_fixed_outer_shape(mut self, enabled: bool) -> Self {
        self.fixed_outer_shape = enabled;
        self
    }

    #[must_use]
    pub const fn with_stage_1_pinning(mut self, enabled: bool) -> Self {
        self.stage_1_pinning = enabled;
        self
    }

    #[must_use]
    pub const fn with_batch_row_budget(mut self, budget: BatchRowBudget) -> Self {
        self.batch_row_budget = Some(budget);
        self
    }

    pub fn set_spill_dir(&mut self, dir: Option<PathBuf>) {
        self.pcs.inner_mut().inner_mut().set_spill_dir(dir);
    }

    /// Exact byte-for-byte match with `GoldilocksV7ZkConfig::<ExtVal5>::challenger_seed`.
    fn challenger_seed(&self) -> Vec<u8> {
        let mut seed = Vec::with_capacity(104);
        seed.extend_from_slice(b"multi-stark/v7-zk");
        seed.extend_from_slice(&[1u8]);
        seed.extend_from_slice(
            &u64::try_from(<ExtVal5 as ExtensionOf<Val>>::D)
                .expect("ext degree fits u64")
                .to_le_bytes(),
        );
        let modulus = <ExtVal5 as ExtensionOf<Val>>::MODULUS;
        seed.push(modulus.tag());
        if let ExtensionModulus::Binomial { w } = modulus {
            seed.extend_from_slice(&w.as_canonical_u64().to_le_bytes());
        }
        seed.push(u8::from(self.stage_1_pinning));
        seed.push(u8::from(self.fixed_outer_shape));
        for v in [
            self.commitment_params.log_blowup,
            self.commitment_params.cap_height,
            self.fri_params.log_final_poly_len,
            self.fri_params.max_log_arity,
            self.fri_params.num_queries,
            self.fri_params.commit_proof_of_work_bits,
            self.fri_params.query_proof_of_work_bits,
            self.randomizer_width,
            self.min_log_degree,
        ] {
            seed.extend_from_slice(&u64::try_from(v).expect("param fits u64").to_le_bytes());
        }
        seed
    }
}

impl ProofConfig for CudaGoldilocksV7ZkConfig {
    type Pcs = CudaV7ZkPcs;
    type Challenge = ExtVal5;
    type Challenger = Blake2b512V7Challenger<ExtVal5>;

    fn pcs(&self) -> &Self::Pcs {
        &self.pcs
    }

    fn protocol_version(&self) -> ProtocolVersion {
        ProtocolVersion::V7Zk
    }

    fn min_log_degree(&self) -> usize {
        self.min_log_degree
    }

    fn zk_randomizer_width(&self) -> usize {
        self.randomizer_width
    }

    fn sample_zk_base_randomness(&self, count: usize) -> Vec<Val> {
        v7_csprng_field_vec(count)
    }

    fn commit_preprocessed(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (crate::config::Domain<Self>, RowMajorMatrix<Val>, bool),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let items: Vec<_> = evaluations.map(|(d, m, _)| (d, m)).collect();
        if items.is_empty() {
            return None;
        }
        Some(<CudaV7ZkInnerPcs as Pcs<
            ExtVal5,
            Blake2b512V7Challenger<ExtVal5>,
        >>::commit_preprocessing(self.pcs.inner(), items))
    }

    fn commit_quotient_zk(
        &self,
        quotients: Vec<(crate::config::Domain<Self>, RowMajorMatrix<Val>, usize)>,
    ) -> (crate::config::Com<Self>, crate::config::PcsData<Self>) {
        let dft = self.pcs.inner().inner().dft();
        let mut shifted_matrices = Vec::with_capacity(quotients.len() + 1);
        let mut max_ext_height = 0usize;
        for (quotient_domain, evaluations, quotient_degree) in quotients {
            let sliced = shifted_quotient_slices_zk(
                dft,
                evaluations,
                EvaluationDomain::first_point(&quotient_domain),
                quotient_degree,
            );
            max_ext_height = max_ext_height.max(sliced.height());
            shifted_matrices.push(sliced);
        }
        assert!(
            max_ext_height > 0,
            "commit_quotient_zk requires at least one quotient matrix"
        );
        let r_shifted = RowMajorMatrix::new(
            v7_csprng_field_vec(max_ext_height * self.randomizer_width),
            self.randomizer_width,
        );
        shifted_matrices.push(r_shifted);
        self.pcs
            .inner()
            .inner()
            .commit_shifted_coeffs_v7_zk(shifted_matrices)
    }

    fn initialise_challenger(&self) -> Self::Challenger {
        self.initialise_challenger_for_mode(TranscriptMode::Single)
    }

    fn initialise_challenger_for_mode(&self, mode: TranscriptMode) -> Self::Challenger {
        let (absorb, squeeze) = match mode {
            TranscriptMode::Single => (
                Blake2bDomain::V7ZkTranscriptAbsorbSingle,
                Blake2bDomain::V7ZkTranscriptSqueezeSingle,
            ),
            TranscriptMode::Batch => (
                Blake2bDomain::V7ZkTranscriptAbsorbBatch,
                Blake2bDomain::V7ZkTranscriptSqueezeBatch,
            ),
        };
        Blake2b512V7Challenger::new(&self.challenger_seed(), absorb, squeeze)
    }

    fn max_log_degree(&self) -> usize {
        self.max_log_degree
    }

    fn max_log_quotient_domain(&self) -> usize {
        Val::TWO_ADICITY
    }

    fn max_quotient_degree(&self) -> usize {
        self.max_quotient_degree
    }

    fn log_blowup(&self) -> usize {
        self.commitment_params.log_blowup
    }

    fn stage_1_pinning(&self) -> bool {
        self.stage_1_pinning
    }

    fn batch_row_budget(&self) -> Option<BatchRowBudget> {
        self.batch_row_budget
    }

    fn validate_commitment_cap(
        &self,
        commit: &crate::config::Com<Self>,
        max_log_lde_height: usize,
    ) -> bool {
        crate::p3_adapter::cap::expected_merkle_cap_roots(
            self.commitment_params.cap_height,
            max_log_lde_height,
        ) == Some(commit.num_roots())
    }

    fn device_memory_free_bytes(&self) -> Option<usize> {
        Some(super::device_memory_info(self.pcs.inner().inner().device_id()).0)
    }

    fn accelerated_quotient_values(
        &self,
        circuit: &crate::system::Circuit<Val>,
        lookup_publics: &[Val],
        trace_domain: crate::config::Domain<Self>,
        quotient_domain: crate::config::Domain<Self>,
        preprocessed: Option<(&crate::config::PcsData<Self>, usize)>,
        stage_1: (&crate::config::PcsData<Self>, usize),
        stage_2: (&crate::config::PcsData<Self>, usize),
        alpha: ExtVal5,
        constraint_count: usize,
    ) -> Option<Vec<ExtVal5>> {
        let main = stage_1.0.resident(stage_1.1)?;
        let s2 = stage_2.0.resident(stage_2.1)?;
        let prep = match preprocessed {
            Some((data, idx)) => Some(data.resident(idx)?),
            None => None,
        };
        v7_accelerated_quotient_values_from_ldes(
            circuit,
            lookup_publics,
            trace_domain.into_inner(),
            quotient_domain.into_inner(),
            prep,
            main,
            s2,
            alpha,
            constraint_count,
        )
    }
}

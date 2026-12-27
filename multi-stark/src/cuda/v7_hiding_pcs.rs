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
use p3_dft::{Radix2DFTSmallBatch, Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{
    BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField, dot_product,
};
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
use super::recompute::RecomputeLde;
use super::v7_hiding_mmcs::{
    CudaV7HidingChallengeMmcs, CudaV7HidingFriMmcs, CudaV7HidingMmcs, CudaV7HidingMmcsData,
};
use super::v7_pcs::{
    CudaV7FriWorkspace, CudaV7ReducedOpening, V7RecomputedReduction, ext5_from_goldilocks,
    ext5_to_u64, v7_accelerated_quotient_values_from_ldes, v7_accelerated_stage_1_pins_from_ldes,
    v7_accelerated_stage_1_pins_mixed, v7_accelerated_witness_pins, v7_batch_temp_cap,
    v7_coset_selectors, v7_fri_fold_resident, v7_interpolate_recomputed_batch,
    v7_lookup_scan_circuit_v2, v7_quotient_gather_slices_zk_batch,
    v7_quotient_shifted_coeffs_zk_from_transformed, v7_reduce_recomputed,
    v7_zk_interleave_1x_to_lde, v7_zk_interleave_1x_to_trace, v7_zk_randomizer_lde_prep,
    v7_zk_randomizer_trace_prep,
};
use super::v7_plan::{
    V7_EXT5_DEGREE, V7CommitPlacement, V7FriWorkspacePlan, V7InterpolationTask, V7MemoryPlan,
    V7ReductionTask,
};
use super::{
    CudaCosetSelectors, CudaDft, CudaLde, QuotientBlockSource,
    lookup_graph_lde_memory_upper_bound, quotient_eval_regenerated_zk, quotient_graph_supported,
    quotient_lde_memory_upper_bound, quotient_regenerated_block_bytes_for, raw_u64,
};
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
        let (commitment, round) = tracing::info_span!("stark/fri_round_commit", log_height)
            .in_scope(|| params.mmcs.commit_cuda_v7_fri_hiding(codeword, log_arity));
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
        codeword = tracing::info_span!("stark/fri_fold", log_height).in_scope(|| {
            v7_fri_fold_resident(
                &round.codeword,
                add_next.then(|| &inputs[0]),
                &betas,
                log_arity,
                beta_power,
                g_inv,
            )
        });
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
    let query_pow_witness = tracing::info_span!("stark/fri_query_grind")
        .in_scope(|| challenger.grind(params.query_proof_of_work_bits));
    let query_indices = iter::repeat_with(|| challenger.sample_bits(log_global_max_height))
        .take(params.num_queries)
        .collect_vec();

    let input_openings = tracing::info_span!("stark/fri_input_openings").in_scope(|| {
        prover_data_with_opening_points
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
            .collect_vec()
    });

    let mut current_indices = query_indices;
    let commit_phase_openings = tracing::info_span!("stark/fri_commit_openings").in_scope(|| {
        rounds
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
            .collect_vec()
    });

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

    #[must_use]
    pub(crate) const fn mmcs(&self) -> &CudaV7HidingMmcs {
        &self.mmcs
    }
}

impl<FriMmcs> CudaV7HidingTensorTwoAdicFriPcs<CudaDft, FriMmcs> {
    fn commit_prepared_with_seed(
        &self,
        prepared: Vec<(TwoAdicMultiplicativeCoset<Val>, RowMajorMatrix<Val>)>,
        added_bits: usize,
        salt_seed: [u8; 32],
        keep_traces_if_fits: bool,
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
                let source_bytes: usize = prepared
                    .iter()
                    .map(|(_, m)| {
                        m.height()
                            .saturating_mul(m.width())
                            .saturating_mul(size_of::<Val>())
                    })
                    .sum();
                let keep_traces = keep_traces_if_fits
                    && plan.total_resident_bytes.saturating_add(source_bytes)
                        <= plan.available_after_reserve;
                let batch_temp_cap = v7_batch_temp_cap(
                    self.mmcs.device_id(),
                    plan.total_resident_bytes.saturating_add(if keep_traces {
                        source_bytes
                    } else {
                        0
                    }),
                )
                .max(max_scratch);
                let mut groups: std::collections::BTreeMap<(usize, u64), (Val, Vec<usize>)> =
                    std::collections::BTreeMap::new();
                for (idx, (domain, mat)) in prepared.iter().enumerate() {
                    let shift = Val::GENERATOR / domain.shift();
                    groups
                        .entry((mat.height(), raw_u64(shift)))
                        .or_insert_with(|| (shift, Vec::new()))
                        .1
                        .push(idx);
                }
                let mut slots: Vec<Option<CudaLde>> = (0..prepared.len()).map(|_| None).collect();
                for ((_, _), (shift, indices)) in groups {
                    let mats: Vec<&RowMajorMatrix<Val>> =
                        indices.iter().map(|&idx| &prepared[idx].1).collect();
                    let group_ldes = self.dft.coset_lde_batch_resident_many(
                        &mats,
                        added_bits,
                        shift,
                        !keep_traces,
                        batch_temp_cap,
                    );
                    for (idx, lde) in indices.into_iter().zip(group_ldes) {
                        slots[idx] = Some(lde);
                    }
                }
                let ldes: Vec<CudaLde> = slots.into_iter().map(Option::unwrap).collect();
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
        if target_size >= poly_height {
            coeffs.values.resize(target_size * width, Val::ZERO);
            let result = self
                .dft
                .coset_dft_batch(coeffs, domain.shift())
                .bit_reverse_rows()
                .to_row_major_matrix();
            let result_width = result.width();
            RowMajorMatrixCow::new(Cow::Owned(result.values), result_width).bit_reverse_rows()
        } else {
            let full = self
                .dft
                .coset_dft_batch(coeffs, domain.shift())
                .to_row_major_matrix();
            let step = poly_height / target_size;
            let mut sub = Vec::with_capacity(target_size * width);
            for r in 0..target_size {
                let row = r * step;
                sub.extend_from_slice(&full.values[row * width..(row + 1) * width]);
            }
            let result = RowMajorMatrix::new(sub, width)
                .bit_reverse_rows()
                .to_row_major_matrix();
            RowMajorMatrixCow::new(Cow::Owned(result.values), width).bit_reverse_rows()
        }
    }

    /// [`Pcs::open`], skipping barycentric interpolation for any `(round, mat, point)`
    /// already present in `known` and batching all remaining resident GPU tasks
    /// into a single `workspace.interpolate` call.
    pub(crate) fn open_with_known<Challenger>(
        &self,
        commitment_data_with_opening_points: &[ProverDataWithOpeningPoints<
            '_,
            ExtVal5,
            CudaV7HidingMmcsData<RowMajorMatrix<Val>>,
        >],
        known: &crate::traits::KnownOpenings<ExtVal5>,
        challenger: &mut Challenger,
    ) -> (
        OpenedValues<ExtVal5>,
        FriProof<ExtVal5, FriMmcs, Val, Vec<BatchMultiOpening<Val, CudaV7HidingMmcs>>>,
    )
    where
        FriMmcs: CapValidatingMmcs<ExtVal5> + CudaV7HidingFriMmcs<ExtVal5>,
        Challenger: FieldChallenger<Val>
            + CanObserve<FriMmcs::Commitment>
            + GrindingChallenger<Witness = Val>,
    {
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
        let datas_ref: Vec<&CudaV7HidingMmcsData<RowMajorMatrix<Val>>> =
            commitment_data_with_opening_points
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
        let phase1_needed = fri_plan
            .reduced_bytes
            .saturating_add(fri_plan.inv_denom_bytes)
            .saturating_add(fri_plan.coset_bytes)
            .saturating_add(super::minimum_free_bytes());
        let tree_headroom_target = phase1_needed
            .saturating_add(fri_plan.fold_and_tree_bytes)
            .saturating_add(8usize << 30);
        let initial_free = if initial_free >= tree_headroom_target {
            initial_free
        } else {
            self.mmcs
                .truncate_device_trees_for_headroom(&datas_ref, tree_headroom_target)
        };
        let free_after_evict = if initial_free >= phase1_needed {
            initial_free
        } else {
            self.mmcs
                .ensure_device_headroom_batch(&datas_ref, phase1_needed)
        };
        let use_gpu_fri =
            global_max_height > final_fri_height && total_inv_elems > 0 && phase1_needed <= free_after_evict;

        if use_gpu_fri {
            let (mut workspace, inv_offsets, coset) =
                tracing::info_span!("stark/fri_workspace").in_scope(|| {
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
                    let ws = CudaV7FriWorkspace::new(device_id, &ws_points, &ws_counts, &coset);
                    (ws, inv_offsets, coset)
                });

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
            drop(coset);
            let cpu_adjusted_weights: LinearMap<ExtVal5, Vec<ExtVal5>> = cpu_inv_denoms
                .iter()
                .map(|(pt, denoms)| (*pt, compute_adjusted_weights(*pt, denoms)))
                .collect();

            enum InterpSlot {
                Ready(Vec<ExtVal5>),
                GpuSlice(usize, usize),
                RecompSlot(usize, usize),
            }
            let mut gpu_interp_tasks: Vec<V7InterpolationTask> = Vec::new();
            let mut gpu_output_count = 0usize;
            let mut recomp_reqs: Vec<(&RecomputeLde, Vec<(ExtVal5, usize, ExtVal5)>)> = Vec::new();
            let layouts: Vec<Vec<Vec<InterpSlot>>> =
                tracing::info_span!("stark/fri_interpolate").in_scope(|| {
                    let mut out = Vec::with_capacity(commitment_data_with_opening_points.len());
                    for (round_idx, ((((data, points), (dims, _)), cpu_mats), spilled_mats)) in
                        commitment_data_with_opening_points
                            .iter()
                            .zip(&dims_and_points)
                            .zip(&cpu_round_matrices)
                            .zip(&spilled_round_matrices)
                            .enumerate()
                    {
                        let mut round_slots = Vec::with_capacity(points.len());
                        for (mat_idx, pts) in points.iter().enumerate() {
                            if pts.is_empty() {
                                round_slots.push(Vec::new());
                                continue;
                            }
                            let h = dims[mat_idx].height >> self.fri.log_blowup;
                            let lh = log2_strict_usize(h);
                            let shift_pow = Val::GENERATOR.exp_power_of_2(lh);
                            let inv_h_shift = (Val::from_usize(h) * shift_pow).inverse();
                            if let Some(lde) = data.resident(mat_idx) {
                                let w = lde.width();
                                let mut mat_slots = Vec::with_capacity(pts.len());
                                for (pt_i, &pt) in pts.iter().enumerate() {
                                    if let Some(row) = crate::traits::known_opening(
                                        known, round_idx, mat_idx, pt_i,
                                    ) {
                                        mat_slots.push(InterpSlot::Ready(row.to_vec()));
                                        continue;
                                    }
                                    let scale = (pt.exp_power_of_2(lh) - shift_pow) * inv_h_shift;
                                    let off = gpu_output_count;
                                    gpu_output_count += w;
                                    gpu_interp_tasks.push(V7InterpolationTask {
                                        lde: lde.raw_handle(),
                                        height: h,
                                        inv_offset: *inv_offsets.get(&pt).unwrap(),
                                        output_offset: off,
                                        scale: ext5_to_u64(scale),
                                    });
                                    mat_slots.push(InterpSlot::GpuSlice(off, w));
                                }
                                round_slots.push(mat_slots);
                            } else if let Some(source) = data.recompute_source(mat_idx) {
                                let mut mat_slots = Vec::with_capacity(pts.len());
                                let mut unknown_pts = Vec::new();
                                let req_idx = recomp_reqs.len();
                                for (pt_i, &pt) in pts.iter().enumerate() {
                                    if let Some(row) = crate::traits::known_opening(
                                        known, round_idx, mat_idx, pt_i,
                                    ) {
                                        mat_slots.push(InterpSlot::Ready(row.to_vec()));
                                    } else {
                                        let pos = unknown_pts.len();
                                        let scale =
                                            (pt.exp_power_of_2(lh) - shift_pow) * inv_h_shift;
                                        unknown_pts.push((
                                            pt,
                                            *inv_offsets.get(&pt).unwrap(),
                                            scale,
                                        ));
                                        mat_slots.push(InterpSlot::RecompSlot(req_idx, pos));
                                    }
                                }
                                if !unknown_pts.is_empty() {
                                    recomp_reqs.push((source, unknown_pts));
                                }
                                round_slots.push(mat_slots);
                            } else if let Some(sp) = spilled_mats[mat_idx] {
                                let mut mat_slots: Vec<Option<Vec<ExtVal5>>> =
                                    vec![None; pts.len()];
                                let mut unknown_idx = Vec::new();
                                let mut mat_inv = Vec::new();
                                let mut mat_scales = Vec::new();
                                for (pt_i, &pt) in pts.iter().enumerate() {
                                    if let Some(row) = crate::traits::known_opening(
                                        known, round_idx, mat_idx, pt_i,
                                    ) {
                                        mat_slots[pt_i] = Some(row.to_vec());
                                    } else {
                                        unknown_idx.push(pt_i);
                                        mat_inv.push(*inv_offsets.get(&pt).unwrap());
                                        mat_scales
                                            .push((pt.exp_power_of_2(lh) - shift_pow) * inv_h_shift);
                                    }
                                }
                                if !unknown_idx.is_empty() {
                                    let computed = workspace.interpolate_spilled(
                                        sp,
                                        h,
                                        &mat_inv,
                                        &mat_scales,
                                    );
                                    for (pt_i, row) in unknown_idx.into_iter().zip(computed) {
                                        mat_slots[pt_i] = Some(row);
                                    }
                                }
                                round_slots.push(
                                    mat_slots
                                        .into_iter()
                                        .map(|r| InterpSlot::Ready(r.unwrap()))
                                        .collect(),
                                );
                            } else {
                                let mat = cpu_mats[mat_idx].expect("v7-zk matrix has no backend");
                                let view = mat.as_view();
                                let (low_coset, _) = view.split_rows(h);
                                let mat_slots = pts
                                    .iter()
                                    .enumerate()
                                    .map(|(pt_i, &pt)| {
                                        if let Some(row) = crate::traits::known_opening(
                                            known, round_idx, mat_idx, pt_i,
                                        ) {
                                            return InterpSlot::Ready(row.to_vec());
                                        }
                                        let adj = &cpu_adjusted_weights.get(&pt).unwrap()[..h];
                                        InterpSlot::Ready(
                                            low_coset.interpolate_coset_with_precomputation(
                                                Val::GENERATOR,
                                                pt,
                                                adj,
                                            ),
                                        )
                                    })
                                    .collect();
                                round_slots.push(mat_slots);
                            }
                        }
                        out.push(round_slots);
                    }
                    out
                });

            let gpu_flat = if gpu_output_count == 0 {
                Vec::new()
            } else {
                tracing::info_span!("stark/fri_interpolate_gpu")
                    .in_scope(|| workspace.interpolate(&gpu_interp_tasks, gpu_output_count))
            };
            let mut recomp_results: Vec<Vec<Option<Vec<ExtVal5>>>> = if recomp_reqs.is_empty() {
                Vec::new()
            } else {
                let slices: Vec<(&RecomputeLde, &[(ExtVal5, usize, ExtVal5)])> = recomp_reqs
                    .iter()
                    .map(|(src, pts)| (*src, pts.as_slice()))
                    .collect();
                tracing::info_span!("stark/fri_interpolate_recomputed")
                    .in_scope(|| {
                        v7_interpolate_recomputed_batch(device_id, &mut workspace, &slices)
                    })
                    .into_iter()
                    .map(|rows| rows.into_iter().map(Some).collect())
                    .collect()
            };
            let all_opened_values: OpenedValues<ExtVal5> = layouts
                .into_iter()
                .map(|round| {
                    round
                        .into_iter()
                        .map(|mat| {
                            mat.into_iter()
                                .map(|slot| {
                                    let ys = match slot {
                                        InterpSlot::Ready(row) => row,
                                        InterpSlot::GpuSlice(off, w) => {
                                            gpu_flat[off..off + w].to_vec()
                                        }
                                        InterpSlot::RecompSlot(ri, pi) => recomp_results[ri][pi]
                                            .take()
                                            .expect("recomputed v7-zk opening consumed twice"),
                                    };
                                    challenger.observe_algebra_slice(&ys);
                                    ys
                                })
                                .collect()
                        })
                        .collect()
                })
                .collect();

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
            let mut recomputed_jobs: Vec<V7RecomputedReduction<'_>> = Vec::new();

            tracing::info_span!("stark/fri_reduce").in_scope(|| {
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
                        } else if let Some(source) = data.recompute_source(mat_idx) {
                            let entries: Vec<(usize, ExtVal5, ExtVal5)> = point_params
                                .iter()
                                .map(|&(pt, w_open, rv)| {
                                    (*inv_offsets.get(&pt).unwrap(), rv, w_open)
                                })
                                .collect();
                            recomputed_jobs.push((source, lh, entries));
                        } else if let Some(sp) = spilled_mats[mat_idx] {
                            let inv_offs: Vec<usize> = point_params
                                .iter()
                                .map(|(pt, _, _)| *inv_offsets.get(pt).unwrap())
                                .collect();
                            let rvs: Vec<ExtVal5> =
                                point_params.iter().map(|(_, _, rv)| *rv).collect();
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
                v7_reduce_recomputed(&mut workspace, &mut gpu_reduced, &recomputed_jobs, col_weights);
            });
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
            let fri_phase2_need = fri_plan
                .fold_and_tree_bytes
                .saturating_add(super::minimum_free_bytes());
            if super::device_memory_info(device_id).0 < fri_phase2_need {
                let _ = self
                    .mmcs
                    .ensure_device_headroom_batch(&datas_ref, fri_phase2_need);
            }
            let fri_proof = tracing::info_span!("stark/fri_commit_and_open").in_scope(|| {
                prove_fri_v7_zk_cuda_resident(
                    &self.fri,
                    fri_inputs,
                    challenger,
                    log_global_max_height,
                    commitment_data_with_opening_points,
                    &self.mmcs,
                )
            });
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
            .enumerate()
            .map(|(round_idx, ((data, points), (dims, _)))| {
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
                            .enumerate()
                            .map(|(pt_i, &pt)| {
                                let ys = if let Some(row) = crate::traits::known_opening(
                                    known, round_idx, mat_idx, pt_i,
                                ) {
                                    row.to_vec()
                                } else {
                                    let adj = &adjusted_weights.get(&pt).unwrap()[..h];
                                    low_coset.interpolate_coset_with_precomputation(
                                        Val::GENERATOR,
                                        pt,
                                        adj,
                                    )
                                };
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
            commitment_data_with_opening_points,
            &self.mmcs,
        );
        (all_opened_values, fri_proof)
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
        let evals: Vec<(Self::Domain, RowMajorMatrix<Val>)> = evaluations.into_iter().collect();
        let log_blowup = self.fri.log_blowup;
        let device_id = self.mmcs.device_id();
        let all_supported = !evals.is_empty()
            && evals.iter().all(|(_, m)| {
                let h2 = m.height().checked_shl(1).unwrap_or(0);
                h2 > 0 && CudaDft::supports_cuda_coset_lde(h2, m.width(), log_blowup)
            });
        if all_supported {
            let lde_dims: Vec<Dimensions> = evals
                .iter()
                .map(|(_, m)| Dimensions {
                    width: m.width(),
                    height: (m.height() << 1) << log_blowup,
                })
                .collect();
            let max_scratch = evals
                .iter()
                .map(|(d, m)| {
                    self.dft
                        .lde_plan(
                            m.height() << 1,
                            m.width(),
                            log_blowup,
                            Val::GENERATOR / d.shift(),
                        )
                        .scratch_bytes()
                })
                .max()
                .unwrap_or(0);
            let (free_bytes, _) = super::device_memory_info(device_id);
            let plan = V7MemoryPlan::plan_commit(
                &lde_dims,
                free_bytes,
                0,
                super::minimum_free_bytes(),
                max_scratch,
            );
            if plan.placement == V7CommitPlacement::Resident {
                let source_bytes: usize = evals
                    .iter()
                    .map(|(_, m)| {
                        m.height()
                            .saturating_mul(m.width())
                            .saturating_mul(size_of::<Val>())
                    })
                    .sum();
                let keep_traces =
                    plan.total_resident_bytes.saturating_add(source_bytes)
                        <= plan.available_after_reserve;
                let interleave_seed = random_seed();
                let ldes: Vec<CudaLde> = evals
                    .iter()
                    .enumerate()
                    .map(|(idx, (_, mat))| {
                        v7_zk_interleave_1x_to_lde(
                            device_id,
                            mat,
                            log_blowup,
                            keep_traces,
                            &interleave_seed,
                            0x5354_4731_0000_0000u64 | (idx as u64),
                        )
                    })
                    .collect();
                let batch_temp_cap = v7_batch_temp_cap(device_id, 0).max(max_scratch);
                let mut groups: std::collections::BTreeMap<(usize, u64), (Val, Vec<usize>)> =
                    std::collections::BTreeMap::new();
                for (idx, (domain, mat)) in evals.iter().enumerate() {
                    let shift = Val::GENERATOR / domain.shift();
                    groups
                        .entry((mat.height() << 1, raw_u64(shift)))
                        .or_insert_with(|| (shift, Vec::new()))
                        .1
                        .push(idx);
                }
                for ((base_h, _), (shift, indices)) in groups {
                    let refs: Vec<&CudaLde> = indices.iter().map(|&idx| &ldes[idx]).collect();
                    self.dft.coset_lde_in_place_batch(
                        &refs,
                        base_h,
                        log_blowup,
                        shift,
                        batch_temp_cap,
                    );
                }
                let salt_seed = random_seed();
                return if self.spill_dir.is_some() {
                    self.mmcs.commit_cuda_spillable_with_seed(ldes, salt_seed)
                } else {
                    self.mmcs.commit_cuda_resident_with_seed(ldes, salt_seed)
                };
            }
        }
        let prepared: Vec<(Self::Domain, RowMajorMatrix<Val>)> = evals
            .into_iter()
            .map(|(domain, evals)| (domain, interleave_random_rows(&evals)))
            .collect();
        self.commit_prepared_with_seed(prepared, log_blowup, random_seed(), false)
    }

    fn commit_preprocessing(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
    ) -> (Self::Commitment, Self::ProverData) {
        let items: Vec<(Self::Domain, RowMajorMatrix<Val>)> = evaluations.into_iter().collect();
        self.commit_prepared_with_seed(
            items,
            self.fri.log_blowup + 1,
            v7_preprocessed_salt_seed(),
            true,
        )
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
        let domain_size = PolynomialSpace::size(&domain);
        if let Some(lde) = prover_data.resident(idx) {
            let width = lde.width();
            if domain.shift() == Val::GENERATOR && lde.height() >= domain_size {
                let mut raw = vec![0u64; domain_size * width];
                lde.copy_rows_to_host(0, domain_size, &mut raw);
                let vals: Vec<Val> = raw.into_iter().map(Val::new).collect();
                return RowMajorMatrixCow::new(Cow::Owned(vals), width).bit_reverse_rows();
            }
            let poly_height = lde.height() >> self.fri.log_blowup;
            let mut raw = vec![0u64; poly_height * width];
            lde.copy_rows_to_host(0, poly_height, &mut raw);
            let vals: Vec<Val> = raw.into_iter().map(Val::new).collect();
            let low_coset = RowMajorMatrix::new(vals, width)
                .bit_reverse_rows()
                .to_row_major_matrix();
            return self.re_evaluate_from_lde(low_coset, poly_height, domain);
        }
        if let Some(source) = prover_data.recompute_source(idx) {
            if domain.shift() == Val::GENERATOR && source.height() >= domain_size {
                let prefix = source.prefix_host(domain_size);
                return RowMajorMatrixCow::new(Cow::Owned(prefix.values), source.width())
                    .bit_reverse_rows();
            }
            let poly_height = source.trace_height();
            let low_coset = source
                .prefix_host(poly_height)
                .bit_reverse_rows()
                .to_row_major_matrix();
            return self.re_evaluate_from_lde(low_coset, poly_height, domain);
        }
        let lde = self.mmcs.get_matrices(prover_data)[idx];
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
        self.open_with_known(&commitment_data_with_opening_points, &Vec::new(), challenger)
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
    const NEEDS_CANONICALIZATION: bool = false;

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

    fn commit_main_streaming(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                crate::witness::TraceSource<Val>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let items: Vec<(
            TwoAdicMultiplicativeCoset<Val>,
            crate::witness::TraceSource<Val>,
            bool,
        )> = evaluations
            .map(|(domain, trace, retain_1x)| (domain.into_inner(), trace, retain_1x))
            .collect();
        if items.is_empty() {
            return None;
        }
        Some(v7_zk_commit_main_streaming_inner(
            self.pcs.inner().inner(),
            items,
            false,
        ))
    }

    fn commit_main_streaming_header_only(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                crate::witness::TraceSource<Val>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let items: Vec<(
            TwoAdicMultiplicativeCoset<Val>,
            crate::witness::TraceSource<Val>,
            bool,
        )> = evaluations
            .map(|(domain, trace, retain_1x)| (domain.into_inner(), trace, retain_1x))
            .collect();
        if items.is_empty() {
            return None;
        }
        Some(v7_zk_commit_main_streaming_inner(
            self.pcs.inner().inner(),
            items,
            true,
        ))
    }

    fn device_memory_free_bytes(&self) -> Option<usize> {
        Some(super::device_memory_info(self.pcs.inner().inner().device_id()).0)
    }

    fn open_with_known(
        &self,
        rounds: crate::traits::OpeningRounds<'_, crate::config::PcsData<Self>, ExtVal5>,
        known: &crate::traits::KnownOpenings<ExtVal5>,
        challenger: &mut Self::Challenger,
    ) -> (
        crate::traits::OpenedValues<ExtVal5>,
        crate::config::PcsProof<Self>,
    ) {
        self.pcs
            .inner()
            .inner()
            .open_with_known(&rounds, known, challenger)
    }

    fn accelerated_stage_1_pins(
        &self,
        stage_1_data: &crate::config::PcsData<Self>,
        log_degrees: &[usize],
        fixed: &[Option<Vec<ExtVal5>>],
        point: ExtVal5,
    ) -> Option<crate::pinning::ShardPins<ExtVal5>> {
        let ldes: Vec<Option<&CudaLde>> = (0..log_degrees.len())
            .map(|pos| stage_1_data.resident(pos))
            .collect();
        if !stage_1_data.has_recompute() {
            return v7_accelerated_stage_1_pins_from_ldes(
                self.pcs.inner().inner().device_id(),
                &ldes,
                log_degrees,
                true,
                fixed,
                point,
            );
        }
        let recomps: Vec<Option<&RecomputeLde>> = (0..log_degrees.len())
            .map(|pos| stage_1_data.recompute_source(pos))
            .collect();
        v7_accelerated_stage_1_pins_mixed(
            self.pcs.inner().inner().device_id(),
            &ldes,
            &recomps,
            log_degrees,
            true,
            fixed,
            point,
        )
    }

    fn accelerated_witness_pins(
        &self,
        traces: &[crate::witness::TraceSource<Val>],
        shifts: &[Val],
        fixed: &[Option<Vec<ExtVal5>>],
        point: ExtVal5,
    ) -> Option<crate::pinning::ShardPins<ExtVal5>> {
        v7_accelerated_witness_pins(
            self.pcs.inner().inner().device_id(),
            traces,
            shifts,
            fixed,
            point,
        )
    }

    fn accelerated_lookup_commit(
        &self,
        inputs: &[crate::config::LookupCommitInput<'_, Self>],
        lookup_challenge: ExtVal5,
        fingerprint_challenge: ExtVal5,
        mut accumulator: ExtVal5,
    ) -> Option<crate::config::AcceleratedLookupCommitment<Self>> {
        if inputs.is_empty() {
            return None;
        }
        let inner = self.pcs.inner().inner();
        let device_id = inner.device_id();
        let dft = inner.dft();
        let mmcs = inner.mmcs();
        let log_blowup = self.commitment_params.log_blowup;
        let num_active = inputs.len();
        let use_zk_acc_mask = num_active > 1;
        let min_height = inputs
            .iter()
            .map(|input| input.lookup_values.height())
            .min()?;

        let mut lde_dims = Vec::with_capacity(num_active + usize::from(use_zk_acc_mask));
        let mut max_scratch = 0usize;
        let mut all_resident_supported = true;
        for input in inputs {
            let (height, num_lookups, _, _, arg_offsets) = input.lookup_values.cuda_parts();
            let group_size = input.circuit.lookup_group_size.max(1);
            let groups = num_lookups.div_ceil(group_size).max(1);
            let width = V7_EXT5_DEGREE * groups;
            let base_h = height.checked_shl(1)?;
            if !CudaDft::supports_cuda_recompute_lde(base_h, width, log_blowup) {
                return None;
            }
            if !CudaDft::supports_cuda_coset_lde(base_h, width, log_blowup) {
                all_resident_supported = false;
            }
            let ext_h = base_h.checked_shl(u32::try_from(log_blowup).ok()?)?;
            lde_dims.push(Dimensions {
                width,
                height: ext_h,
            });
            let ntt_scratch = if CudaDft::supports_cuda_coset_lde(base_h, width, log_blowup) {
                dft.lde_plan(base_h, width, log_blowup, Val::GENERATOR)
                    .scratch_bytes()
            } else {
                dft.lde_plan(base_h, width, 0, Val::GENERATOR)
                    .scratch_bytes()
            };
            let scan_tmp = if num_lookups > 0 {
                let main_w = input
                    .stage_1
                    .0
                    .trace_handle_for_lookup(input.stage_1.1)
                    .map_or(0, CudaLde::width);
                let prep_w = input
                    .preprocessed
                    .and_then(|(d, idx)| d.resident(idx))
                    .map_or(0, CudaLde::width);
                let base_scan = lookup_graph_lde_memory_upper_bound(
                    &input.circuit.graph,
                    height,
                    main_w,
                    prep_w,
                    group_size,
                    log_blowup + 1,
                    V7_EXT5_DEGREE,
                )
                .map_or_else(
                    || {
                        let args_w = *arg_offsets.last().unwrap_or(&0);
                        let chunk = height.min(1 << 16);
                        chunk
                            .saturating_mul(num_lookups)
                            .saturating_mul((V7_EXT5_DEGREE + 3) * size_of::<Val>())
                            .saturating_add(
                                chunk
                                    .saturating_mul(args_w)
                                    .saturating_mul(size_of::<Val>()),
                            )
                            .saturating_add(
                                height
                                    .saturating_mul(groups)
                                    .saturating_mul(V7_EXT5_DEGREE * size_of::<Val>()),
                            )
                    },
                    |(_, tmp)| tmp,
                );
                // Account for `o_scan_tmp` when `is_zk == true`.
                base_scan.saturating_add(
                    height
                        .saturating_mul(groups)
                        .saturating_mul(V7_EXT5_DEGREE * size_of::<Val>()),
                )
            } else {
                0
            };
            max_scratch = max_scratch.max(ntt_scratch).max(scan_tmp);
        }
        let mask_ext_h = if use_zk_acc_mask {
            let mask_cols = (num_active - 1) * V7_EXT5_DEGREE;
            let mask_base_h = min_height.checked_shl(1)?;
            if !CudaDft::supports_cuda_recompute_lde(mask_base_h, mask_cols, log_blowup) {
                return None;
            }
            if !CudaDft::supports_cuda_coset_lde(mask_base_h, mask_cols, log_blowup) {
                all_resident_supported = false;
            }
            let h = mask_base_h.checked_shl(u32::try_from(log_blowup).ok()?)?;
            lde_dims.push(Dimensions {
                width: mask_cols,
                height: h,
            });
            let mask_ntt = if CudaDft::supports_cuda_coset_lde(mask_base_h, mask_cols, log_blowup) {
                dft.lde_plan(mask_base_h, mask_cols, log_blowup, Val::GENERATOR)
                    .scratch_bytes()
            } else {
                dft.lde_plan(mask_base_h, mask_cols, 0, Val::GENERATOR)
                    .scratch_bytes()
            };
            max_scratch = max_scratch.max(mask_ntt);
            h
        } else {
            0
        };

        let (free_bytes, _) = super::device_memory_info(device_id);
        let mut mem_plan = V7MemoryPlan::plan_commit(
            &lde_dims,
            free_bytes,
            0,
            super::minimum_free_bytes(),
            max_scratch,
        );
        let proactive_need = mem_plan
            .total_resident_bytes
            .saturating_add(super::minimum_free_bytes())
            .saturating_add(12usize << 30);
        let free_after_trunc = if !all_resident_supported
            || mem_plan.placement != V7CommitPlacement::Resident
            || free_bytes < proactive_need
        {
            let f = mmcs.truncate_device_trees_for_headroom(&[inputs[0].stage_1.0], proactive_need);
            mem_plan = V7MemoryPlan::plan_commit(
                &lde_dims,
                f,
                0,
                super::minimum_free_bytes(),
                max_scratch,
            );
            f
        } else {
            free_bytes
        };

        let force_recomp_min_h: Option<usize> =
            std::env::var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT")
                .ok()
                .and_then(|v| v.trim().parse::<usize>().ok());
        let s2_resident_cap = free_after_trunc.saturating_sub(18usize << 30);
        let needs_s2_recomp = !all_resident_supported
            || force_recomp_min_h.is_some()
            || mem_plan.placement != V7CommitPlacement::Resident
            || mem_plan.lde_bytes > s2_resident_cap;
        let mut recomputed_s2_heights = std::collections::BTreeSet::new();
        if needs_s2_recomp {
            let mut by_height: std::collections::BTreeMap<usize, usize> =
                std::collections::BTreeMap::new();
            for dim in &lde_dims {
                let bytes = dim
                    .height
                    .saturating_mul(dim.width)
                    .saturating_mul(size_of::<Val>());
                *by_height.entry(dim.height).or_default() += bytes;
                if !CudaDft::supports_cuda_coset_lde(dim.height >> log_blowup, dim.width, log_blowup)
                {
                    recomputed_s2_heights.insert(dim.height);
                }
            }
            if let Some(min_h) = force_recomp_min_h {
                for (&h, _) in &by_height {
                    if h >= min_h {
                        recomputed_s2_heights.insert(h);
                    }
                }
            }
            let target_s2_resident = free_after_trunc.saturating_sub(24usize << 30);
            let mut remaining_resident: usize = by_height
                .iter()
                .filter(|(h, _)| !recomputed_s2_heights.contains(h))
                .map(|(_, &b)| b)
                .sum();
            let mut ranked_heights: Vec<(usize, usize)> = by_height
                .iter()
                .filter(|(h, _)| !recomputed_s2_heights.contains(h))
                .map(|(&h, &b)| (h, b))
                .collect();
            ranked_heights.sort_unstable_by_key(|&(_, b)| core::cmp::Reverse(b));
            for (h, bytes) in ranked_heights {
                if remaining_resident <= target_s2_resident
                    && (recomputed_s2_heights.is_empty()
                        || remaining_resident
                            .saturating_add(super::minimum_free_bytes())
                            <= free_after_trunc)
                {
                    break;
                }
                recomputed_s2_heights.insert(h);
                remaining_resident = remaining_resident.saturating_sub(bytes);
            }
            if !recomputed_s2_heights.is_empty() {
                let trace_1x_bytes: usize = lde_dims
                    .iter()
                    .filter(|d| recomputed_s2_heights.contains(&d.height))
                    .map(|d| {
                        (d.height >> log_blowup)
                            .saturating_mul(d.width)
                            .saturating_mul(size_of::<Val>())
                    })
                    .sum();
                let max_h = lde_dims.iter().map(|d| d.height).max().unwrap_or(0);
                let tree_bytes = max_h.saturating_mul(128);
                if remaining_resident
                    .saturating_add(trace_1x_bytes)
                    .saturating_add(tree_bytes)
                    .saturating_add(super::minimum_free_bytes())
                    > free_after_trunc
                {
                    return None;
                }
            }
        }
        if recomputed_s2_heights.is_empty() && mem_plan.placement != V7CommitPlacement::Resident {
            return None;
        }

        let interleave_seed = random_seed();
        const SMALL_PARALLEL_LOOKUP_BYTES: usize = 16usize << 20;
        const PARALLEL_LOOKUP_WORKERS: usize = 4;
        const PARALLEL_LOOKUP_MIN_BATCH: usize = 4;
        const PARALLEL_LOOKUP_MAX_BATCH: usize = 16;

        let mut scan_results: Vec<Option<(CudaLde, ExtVal5, bool)>> =
            (0..num_active).map(|_| None).collect();
        let is_small_parallel = |idx: usize| -> bool {
            let input = &inputs[idx];
            if recomputed_s2_heights.contains(&lde_dims[idx].height) {
                return false;
            }
            let (height, num_lookups, ..) = input.lookup_values.cuda_parts();
            if num_lookups == 0 {
                return false;
            }
            let Some(mlde) = input.stage_1.0.trace_handle_for_lookup(input.stage_1.1) else {
                return false;
            };
            if !mlde.has_device_trace() {
                return false;
            }
            let group_size = input.circuit.lookup_group_size.max(1);
            let prep_w = input
                .preprocessed
                .and_then(|(d, i)| d.resident(i))
                .map_or(0, CudaLde::width);
            let Some((out_bytes, tmp_bytes)) = lookup_graph_lde_memory_upper_bound(
                &input.circuit.graph,
                height,
                mlde.width(),
                prep_w,
                group_size,
                log_blowup + 1,
                V7_EXT5_DEGREE,
            ) else {
                return false;
            };
            out_bytes.saturating_add(tmp_bytes) <= SMALL_PARALLEL_LOOKUP_BYTES
        };

        let mut cursor = 0usize;
        while cursor < num_active {
            let mut batch_end = cursor;
            while batch_end < num_active
                && batch_end - cursor < PARALLEL_LOOKUP_MAX_BATCH
                && is_small_parallel(batch_end)
            {
                batch_end += 1;
            }
            if batch_end - cursor >= PARALLEL_LOOKUP_MIN_BATCH {
                let batch_indices: Vec<usize> = (cursor..batch_end).collect();
                let outputs = super::bounded_parallel_map(
                    &batch_indices,
                    PARALLEL_LOOKUP_WORKERS,
                    |&pos| {
                        let input = &inputs[pos];
                        let main_lde = input.stage_1.0.trace_handle_for_lookup(input.stage_1.1);
                        let main_interleaved =
                            input.stage_1.0.recompute_source(input.stage_1.1).is_some();
                        let prep_lde = input.preprocessed.and_then(|(d, i)| d.resident(i));
                        (
                            pos,
                            v7_lookup_scan_circuit_v2(
                                device_id,
                                input.circuit,
                                input.lookup_values,
                                prep_lde,
                                main_lde,
                                lookup_challenge,
                                fingerprint_challenge,
                                log_blowup,
                                true,
                                use_zk_acc_mask,
                                Some(&interleave_seed),
                                0x5354_4732_0000_0000u64 | (pos as u64),
                                main_interleaved,
                                false,
                            ),
                        )
                    },
                );
                for (pos, res) in outputs {
                    scan_results[pos] = Some(res?);
                }
                cursor = batch_end;
                continue;
            }
            let input = &inputs[cursor];
            let s2_recomp = recomputed_s2_heights.contains(&lde_dims[cursor].height);
            let main_lde = input.stage_1.0.trace_handle_for_lookup(input.stage_1.1);
            let main_interleaved = input.stage_1.0.recompute_source(input.stage_1.1).is_some();
            let prep_lde = input.preprocessed.and_then(|(d, i)| d.resident(i));
            let res = v7_lookup_scan_circuit_v2(
                device_id,
                input.circuit,
                input.lookup_values,
                prep_lde,
                main_lde,
                lookup_challenge,
                fingerprint_challenge,
                log_blowup,
                true,
                use_zk_acc_mask,
                Some(&interleave_seed),
                0x5354_4732_0000_0000u64 | (cursor as u64),
                main_interleaved,
                s2_recomp,
            )?;
            scan_results[cursor] = Some(res);
            cursor += 1;
        }

        let total_mats = num_active + usize::from(use_zk_acc_mask);
        let mut lde_slots: Vec<Option<CudaLde>> = (0..total_mats).map(|_| None).collect();
        let mut recomp_slots: Vec<Option<RecomputeLde>> = (0..total_mats).map(|_| None).collect();
        let mut intermediates = Vec::with_capacity(num_active);
        for (idx, res) in scan_results.into_iter().enumerate() {
            let (lde, delta, _needs_lde) = res?;
            accumulator += delta;
            intermediates.push(accumulator);
            if recomputed_s2_heights.contains(&lde_dims[idx].height) {
                recomp_slots[idx] = Some(RecomputeLde::from_device_trace(
                    dft.clone(),
                    std::sync::Arc::new(lde),
                    Val::GENERATOR,
                    log_blowup,
                ));
            } else {
                lde_slots[idx] = Some(lde);
            }
        }

        if use_zk_acc_mask {
            let mask_cols = (num_active - 1) * V7_EXT5_DEGREE;
            let mu_base = v7_csprng_field_vec(mask_cols);
            for p in 0..(num_active - 1) {
                let mu = ExtVal5::from_basis_coefficients_slice(
                    &mu_base[p * V7_EXT5_DEGREE..(p + 1) * V7_EXT5_DEGREE],
                )
                .expect("v7-zk mask basis slice");
                intermediates[p] += mu;
            }
            let mut mask_values = Vec::with_capacity(min_height * mask_cols);
            mask_values.extend_from_slice(&mu_base);
            if min_height > 1 {
                mask_values.extend(v7_csprng_field_vec((min_height - 1) * mask_cols));
            }
            let mask_mat = RowMajorMatrix::new(mask_values, mask_cols);
            if recomputed_s2_heights.contains(&mask_ext_h) {
                let u_trace = v7_zk_interleave_1x_to_trace(
                    device_id,
                    &mask_mat,
                    &interleave_seed,
                    0x4D41_534B_0000_0000u64,
                );
                recomp_slots[num_active] = Some(RecomputeLde::from_device_trace(
                    dft.clone(),
                    std::sync::Arc::new(u_trace),
                    Val::GENERATOR,
                    log_blowup,
                ));
            } else {
                let u_lde = v7_zk_interleave_1x_to_lde(
                    device_id,
                    &mask_mat,
                    log_blowup,
                    false,
                    &interleave_seed,
                    0x4D41_534B_0000_0000u64,
                );
                lde_slots[num_active] = Some(u_lde);
            }
        }

        // Release 1× stage-1 device traces immediately before batched NTTs + Merkle.
        inputs[0].stage_1.0.release_all_device_traces();

        let mut height_groups: std::collections::BTreeMap<usize, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (idx, lde) in lde_slots.iter().enumerate() {
            if let Some(lde) = lde.as_ref() {
                let base_h = lde.height() >> log_blowup;
                height_groups.entry(base_h).or_default().push(idx);
            }
        }
        let batch_temp_cap = v7_batch_temp_cap(device_id, 0).max(max_scratch);
        for (base_h, indices) in height_groups {
            let refs: Vec<&CudaLde> = indices
                .iter()
                .map(|&idx| lde_slots[idx].as_ref().expect("resident v7-zk s2 LDE missing"))
                .collect();
            dft.coset_lde_in_place_batch(&refs, base_h, log_blowup, Val::GENERATOR, batch_temp_cap);
        }

        let salt_seed = random_seed();
        let s2_recomp_count = recomp_slots.iter().filter(|s| s.is_some()).count();
        let (commit, data) = if s2_recomp_count > 0 {
            let retained = vec![None; total_mats];
            mmcs.commit_cuda_streaming_with_recompute_with_seed(
                lde_slots,
                recomp_slots,
                retained,
                salt_seed,
            )
        } else {
            let ldes: Vec<CudaLde> = lde_slots.into_iter().map(Option::unwrap).collect();
            if inner.spill_dir().is_some() {
                mmcs.commit_cuda_spillable_with_seed(ldes, salt_seed)
            } else {
                mmcs.commit_cuda_resident_with_seed(ldes, salt_seed)
            }
        };
        Some((commit, data, intermediates))
    }

    fn accelerated_quotient_commit(
        &self,
        inputs: &[crate::config::QuotientCommitInput<'_, Self>],
        alpha: ExtVal5,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let log_blowup = self.commitment_params.log_blowup;
        if inputs.is_empty() || log_blowup == 0 {
            return None;
        }
        let inner = self.pcs.inner().inner();
        let device_id = inner.device_id();
        let dft = inner.dft();
        let mmcs = inner.mmcs();

        let use_zk_acc_mask = inputs[0].zk_boundary_mask.is_some();
        let u_res = inputs[0]
            .zk_boundary_mask
            .and_then(|m| m.data.resident(m.matrix_index));
        let u_recomp = inputs[0]
            .zk_boundary_mask
            .and_then(|m| m.data.recompute_source(m.matrix_index));
        if use_zk_acc_mask && u_res.is_none() && u_recomp.is_none() {
            return None;
        }
        let u_poly_h = u_res
            .map(|u| u.height() >> log_blowup)
            .or_else(|| u_recomp.map(RecomputeLde::trace_height));

        let mut lde_dims = Vec::with_capacity(inputs.len() + 1);
        let mut max_ext_height = 0usize;
        let mut max_scratch = 0usize;
        let mut all_resident_supported = true;
        for input in inputs {
            if input.zk_boundary_mask.is_some() != use_zk_acc_mask
                || !quotient_graph_supported(&input.circuit.graph)
            {
                return None;
            }
            let qsize = PolynomialSpace::size(&input.quotient_domain);
            let qdeg = input.circuit.quotient_degree_for(true);
            let num_slices = 2 * qdeg;
            if input.quotient_domain.into_inner().shift() != Val::GENERATOR
                || qsize % num_slices != 0
            {
                return None;
            }
            if let Some(m_h) = u_poly_h
                && (qsize < m_h
                    || !CudaDft::supports_cuda_recompute_lde(
                        m_h,
                        V7_EXT5_DEGREE,
                        log2_strict_usize(qsize) - log2_strict_usize(m_h),
                    ))
            {
                return None;
            }
            let trace_h = qsize / num_slices;
            let coeff_h = trace_h.checked_shl(1)?;
            let main_height = if let Some(m) = input.stage_1.0.resident(input.stage_1.1) {
                m.height()
            } else if let Some(r) = input.stage_1.0.recompute_source(input.stage_1.1) {
                if r.trace_height() != coeff_h {
                    return None;
                }
                r.height()
            } else {
                return None;
            };
            let s2_height = if let Some(s) = input.stage_2.0.resident(input.stage_2.1) {
                s.height()
            } else if let Some(r) = input.stage_2.0.recompute_source(input.stage_2.1) {
                if r.trace_height() != coeff_h {
                    return None;
                }
                r.height()
            } else {
                return None;
            };
            let prep = match input.preprocessed {
                Some((d, idx)) => Some(d.resident(idx)?),
                None => None,
            };
            if main_height < qsize
                || s2_height < qsize
                || prep.is_some_and(|p| p.height() < qsize)
            {
                return None;
            }
            let lde_h = coeff_h.checked_shl(u32::try_from(log_blowup).ok()?)?;
            let width = V7_EXT5_DEGREE * num_slices;
            if !CudaDft::supports_cuda_recompute_lde(coeff_h, width, log_blowup) {
                return None;
            }
            if !CudaDft::supports_cuda_shifted_coeffs_lde(coeff_h, width, log_blowup) {
                all_resident_supported = false;
            }
            max_ext_height = max_ext_height.max(coeff_h);
            lde_dims.push(Dimensions {
                width,
                height: lde_h,
            });
            let (_, eval_scratch) = quotient_lde_memory_upper_bound(
                &input.circuit.graph,
                input.lookup_publics.len(),
                input.constraint_count,
                qsize,
                num_slices,
                log_blowup,
                V7_EXT5_DEGREE,
                input.circuit.lookup_group_size,
            );
            let mut recomp_sources: Vec<QuotientBlockSource<'_>> = Vec::new();
            if let Some(src) = input.stage_1.0.recompute_source(input.stage_1.1) {
                recomp_sources.push(QuotientBlockSource::Regenerated(src));
            }
            if let Some(src) = input.stage_2.0.recompute_source(input.stage_2.1) {
                recomp_sources.push(QuotientBlockSource::Regenerated(src));
            }
            let recomp_block_scratch = if recomp_sources.is_empty() {
                0
            } else {
                quotient_regenerated_block_bytes_for(&recomp_sources, coeff_h)
                    .saturating_add(qsize.saturating_mul(V7_EXT5_DEGREE * size_of::<Val>()))
            };
            let delta_rows_bytes = if use_zk_acc_mask {
                qsize
                    .min(1usize << 24)
                    .saturating_mul(V7_EXT5_DEGREE)
                    .saturating_mul(size_of::<Val>())
            } else {
                0
            };
            let q_ntt = dft.forward_plan(qsize, V7_EXT5_DEGREE).scratch_bytes();
            let lde_ntt = if CudaDft::supports_cuda_shifted_coeffs_lde(coeff_h, width, log_blowup) {
                dft.forward_plan(lde_h, width).scratch_bytes()
            } else {
                dft.forward_plan(coeff_h, width).scratch_bytes()
            };
            max_scratch = max_scratch
                .max(
                    eval_scratch
                        .saturating_add(delta_rows_bytes)
                        .saturating_add(recomp_block_scratch),
                )
                .max(q_ntt)
                .max(lde_ntt);
        }
        // Account for randomizer matrix `R(X)` committed alongside the quotient slices.
        let r_lde_h = max_ext_height.checked_shl(u32::try_from(log_blowup).ok()?)?;
        if !CudaDft::supports_cuda_recompute_lde(max_ext_height, self.randomizer_width, log_blowup)
        {
            return None;
        }
        if !CudaDft::supports_cuda_shifted_coeffs_lde(
            max_ext_height,
            self.randomizer_width,
            log_blowup,
        ) {
            all_resident_supported = false;
        }
        lde_dims.push(Dimensions {
            width: self.randomizer_width,
            height: r_lde_h,
        });
        let r_ntt = if CudaDft::supports_cuda_shifted_coeffs_lde(
            max_ext_height,
            self.randomizer_width,
            log_blowup,
        ) {
            dft.forward_plan(r_lde_h, self.randomizer_width)
                .scratch_bytes()
        } else {
            dft.forward_plan(max_ext_height, self.randomizer_width)
                .scratch_bytes()
        };
        max_scratch = max_scratch.max(r_ntt);

        let (free_bytes, _) = super::device_memory_info(device_id);
        let mut mem_plan = V7MemoryPlan::plan_commit(
            &lde_dims,
            free_bytes,
            0,
            super::minimum_free_bytes(),
            max_scratch,
        );
        let proactive_need = mem_plan
            .total_resident_bytes
            .saturating_add(super::minimum_free_bytes())
            .saturating_add(12usize << 30);
        let free_after_trunc = if !all_resident_supported
            || mem_plan.placement != V7CommitPlacement::Resident
            || free_bytes < proactive_need
        {
            let f = mmcs.truncate_device_trees_for_headroom(
                &[inputs[0].stage_1.0, inputs[0].stage_2.0],
                proactive_need,
            );
            mem_plan = V7MemoryPlan::plan_commit(
                &lde_dims,
                f,
                0,
                super::minimum_free_bytes(),
                max_scratch,
            );
            f
        } else {
            free_bytes
        };

        let force_recomp_min_h: Option<usize> =
            std::env::var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT")
                .ok()
                .and_then(|v| v.trim().parse::<usize>().ok());
        let quot_resident_cap = free_after_trunc.saturating_sub(28usize << 30);
        let needs_quot_recomp = !all_resident_supported
            || force_recomp_min_h.is_some()
            || mem_plan.placement != V7CommitPlacement::Resident
            || mem_plan.lde_bytes > quot_resident_cap;
        let mut recomputed_quot_heights = std::collections::BTreeSet::new();
        if needs_quot_recomp {
            let mut by_height: std::collections::BTreeMap<usize, usize> =
                std::collections::BTreeMap::new();
            for dim in &lde_dims {
                let bytes = dim
                    .height
                    .saturating_mul(dim.width)
                    .saturating_mul(size_of::<Val>());
                *by_height.entry(dim.height).or_default() += bytes;
                if !CudaDft::supports_cuda_shifted_coeffs_lde(
                    dim.height >> log_blowup,
                    dim.width,
                    log_blowup,
                ) {
                    recomputed_quot_heights.insert(dim.height);
                }
            }
            if let Some(min_h) = force_recomp_min_h {
                for (&h, _) in &by_height {
                    if h >= min_h {
                        recomputed_quot_heights.insert(h);
                    }
                }
            }
            let target_quot_resident = free_after_trunc.saturating_sub(36usize << 30);
            let mut remaining_resident: usize = by_height
                .iter()
                .filter(|(h, _)| !recomputed_quot_heights.contains(h))
                .map(|(_, &b)| b)
                .sum();
            let mut ranked_heights: Vec<(usize, usize)> = by_height
                .iter()
                .filter(|(h, _)| !recomputed_quot_heights.contains(h))
                .map(|(&h, &b)| (h, b))
                .collect();
            ranked_heights.sort_unstable_by_key(|&(_, b)| core::cmp::Reverse(b));
            for (h, bytes) in ranked_heights {
                if remaining_resident <= target_quot_resident
                    && (recomputed_quot_heights.is_empty()
                        || remaining_resident
                            .saturating_add(max_scratch)
                            .saturating_add(super::minimum_free_bytes())
                            <= free_after_trunc)
                {
                    break;
                }
                recomputed_quot_heights.insert(h);
                remaining_resident = remaining_resident.saturating_sub(bytes);
            }
            if !recomputed_quot_heights.is_empty() {
                let mut coeff_1x_bytes = 0usize;
                let mut max_recomp_work = 0usize;
                for &h in &recomputed_quot_heights {
                    let coeff_h = h >> log_blowup;
                    let mut group_width = 0usize;
                    let mut max_col_scratch = 0usize;
                    for dim in &lde_dims {
                        if dim.height == h {
                            group_width = group_width.saturating_add(dim.width);
                            let col_s = dft.forward_plan(coeff_h, 1).scratch_bytes();
                            max_col_scratch = max_col_scratch.max(col_s);
                        }
                    }
                    let group_1x = coeff_h
                        .saturating_mul(group_width)
                        .saturating_mul(size_of::<Val>());
                    coeff_1x_bytes = coeff_1x_bytes.saturating_add(group_1x);
                    let work = group_1x
                        .saturating_add(coeff_h.saturating_mul(64))
                        .saturating_add(max_col_scratch);
                    max_recomp_work = max_recomp_work.max(work);
                }
                let avail = free_after_trunc.saturating_sub(super::minimum_free_bytes());
                if remaining_resident
                    .saturating_add(coeff_1x_bytes)
                    .saturating_add(max_recomp_work)
                    > avail
                {
                    return None;
                }
            }
        }
        if recomputed_quot_heights.is_empty() && mem_plan.placement != V7CommitPlacement::Resident {
            return None;
        }

        // For multi-circuit `v7-zk`, recover the shifted coefficients `tilde_U` of the
        // boundary mask matrix `U` (height `M = 2 * min_height`, typically <= 4096 rows)
        // once on host so each circuit's `delta_eff(X)` LDE is built cleanly on GPU.
        let tilde_u: Option<RowMajorMatrix<Val>> = if let Some(u) = u_res {
            let m_h = u_poly_h.unwrap();
            let u_w = u.width();
            let mut raw = vec![0u64; m_h * u_w];
            u.copy_rows_to_host(0, m_h, &mut raw);
            let vals: Vec<Val> = raw.into_iter().map(Val::new).collect();
            let u_nat = RowMajorMatrix::new(vals, u_w)
                .bit_reverse_rows()
                .to_row_major_matrix();
            Some(Radix2DitParallel::<Val>::default().idft_batch(u_nat))
        } else if let Some(u_r) = u_recomp {
            let m_h = u_poly_h.unwrap();
            let u_nat = u_r
                .prefix_host(m_h)
                .bit_reverse_rows()
                .to_row_major_matrix();
            Some(Radix2DitParallel::<Val>::default().idft_batch(u_nat))
        } else {
            None
        };

        // Phase A (batched ZK): resident circuits run in batched
        // `quotient_eval_batch_zk_resident_ext5`; circuits with recomputed
        // Stage-1/Stage-2/Quotient run coset-block `quotient_eval_regenerated_zk`
        // + `v7_quotient_shifted_coeffs_zk_from_transformed`.
        let mut lde_slots: Vec<Option<CudaLde>> = (0..inputs.len() + 1).map(|_| None).collect();
        let mut recomp_slots: Vec<Option<RecomputeLde>> =
            (0..inputs.len() + 1).map(|_| None).collect();
        let mut is_recomputed_slot = vec![false; inputs.len() + 1];
        let mut q_sizes = vec![0usize; inputs.len()];
        let mut q_degs = vec![0usize; inputs.len()];
        type QuotientGroupKey = (usize, usize, u64, u64, u64, u64, u64);
        let mut groups: std::collections::BTreeMap<
            QuotientGroupKey,
            (CudaCosetSelectors, Vec<usize>),
        > = std::collections::BTreeMap::new();
        let mut recomp_indices: Vec<(usize, CudaCosetSelectors, usize, usize, bool)> = Vec::new();
        for (idx, input) in inputs.iter().enumerate() {
            let trace_dom = input.trace_domain.into_inner();
            let quot_dom = input.quotient_domain.into_inner();
            let qsize = quot_dom.size();
            let next_step = qsize / trace_dom.size();
            let qdeg = input.circuit.quotient_degree_for(true);
            q_sizes[idx] = qsize;
            q_degs[idx] = qdeg;
            let selectors = v7_coset_selectors(trace_dom, quot_dom);
            let quot_recomp = recomputed_quot_heights.contains(&lde_dims[idx].height);
            if input.stage_1.0.recompute_source(input.stage_1.1).is_some()
                || input.stage_2.0.recompute_source(input.stage_2.1).is_some()
                || quot_recomp
            {
                is_recomputed_slot[idx] = true;
                recomp_indices.push((idx, selectors, qsize, next_step, quot_recomp));
                continue;
            }
            let key = (
                qsize,
                next_step,
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
            );
            groups
                .entry(key)
                .or_insert_with(|| (selectors, Vec::new()))
                .1
                .push(idx);
        }

        let mut alpha_cache: std::collections::HashMap<usize, Vec<Val>> =
            std::collections::HashMap::new();
        for input in inputs {
            alpha_cache.entry(input.constraint_count).or_insert_with(|| {
                let n = input.constraint_count;
                let mut powers = Vec::with_capacity(n);
                let mut power = <ExtVal5 as PrimeCharacteristicRing>::ONE;
                for _ in 0..n {
                    powers.push(power);
                    power *= alpha;
                }
                powers.reverse();
                let mut flat = Vec::with_capacity(V7_EXT5_DEGREE * n);
                for coord in 0..V7_EXT5_DEGREE {
                    flat.extend(powers.iter().map(|x| {
                        <ExtVal5 as BasedVectorSpace<Val>>::as_basis_coefficients_slice(x)[coord]
                    }));
                }
                flat
            });
        }

        let slice_seed = random_seed();
        for (idx, selectors, qsize, next_step, quot_recomp) in recomp_indices {
            let input = &inputs[idx];
            let trace_dom = input.trace_domain.into_inner();
            let trace_h = trace_dom.size();
            let qdeg = q_degs[idx];
            let mut delta_res_hold: Option<CudaLde> = None;
            let mut delta_recomp_hold: Option<RecomputeLde> = None;
            if let (Some(mask), Some(tu)) = (input.zk_boundary_mask, tilde_u.as_ref()) {
                let m_h = tu.height();
                let u_w = tu.width();
                let pos = mask.active_pos;
                let num_active = mask.num_active;
                let inv_n = Val::from_usize(trace_h).inverse();
                let delta_tilde: [Val; V7_EXT5_DEGREE] = core::array::from_fn(|k| {
                    input.lookup_publics[3 * V7_EXT5_DEGREE + k]
                        - input.lookup_publics[2 * V7_EXT5_DEGREE + k]
                });
                let mut d_eff_vals = vec![Val::ZERO; m_h * V7_EXT5_DEGREE];
                for r in 0..m_h {
                    for k in 0..V7_EXT5_DEGREE {
                        let mut v = if r == 0 { delta_tilde[k] } else { Val::ZERO };
                        if pos + 1 < num_active {
                            v -= tu.values[r * u_w + pos * V7_EXT5_DEGREE + k];
                        }
                        if pos > 0 {
                            v += tu.values[r * u_w + (pos - 1) * V7_EXT5_DEGREE + k];
                        }
                        d_eff_vals[r * V7_EXT5_DEGREE + k] = v * inv_n;
                    }
                }
                let d_eff_shifted = RowMajorMatrix::new(d_eff_vals, V7_EXT5_DEGREE);
                let added_bits = log2_strict_usize(qsize) - log2_strict_usize(m_h);
                if added_bits > 0
                    && (qsize >= (1usize << 23)
                        || !CudaDft::supports_cuda_shifted_coeffs_lde(
                            m_h,
                            V7_EXT5_DEGREE,
                            added_bits,
                        ))
                {
                    delta_recomp_hold = Some(RecomputeLde::from_shifted_coeffs(
                        dft.clone(),
                        std::sync::Arc::new(d_eff_shifted),
                        added_bits,
                    ));
                } else {
                    delta_res_hold =
                        Some(dft.shifted_coeffs_to_lde_resident(&d_eff_shifted, added_bits));
                }
            }
            let delta: [Val; V7_EXT5_DEGREE] = if use_zk_acc_mask {
                [Val::ZERO; V7_EXT5_DEGREE]
            } else {
                let n = Val::from_usize(trace_h);
                let g = Val::two_adic_generator(trace_h.ilog2() as usize);
                let norm = (n * g).inverse();
                core::array::from_fn(|c| {
                    (input.lookup_publics[3 * V7_EXT5_DEGREE + c]
                        - input.lookup_publics[2 * V7_EXT5_DEGREE + c])
                        * norm
                })
            };
            let prep = input
                .preprocessed
                .and_then(|(d, i)| d.resident(i))
                .map(QuotientBlockSource::Resident);
            let main = if let Some(m) = input.stage_1.0.resident(input.stage_1.1) {
                QuotientBlockSource::Resident(m)
            } else {
                QuotientBlockSource::Regenerated(
                    input
                        .stage_1
                        .0
                        .recompute_source(input.stage_1.1)
                        .expect("recomputed v7-zk stage1 matrix missing"),
                )
            };
            let stage2 = if let Some(s2) = input.stage_2.0.resident(input.stage_2.1) {
                QuotientBlockSource::Resident(s2)
            } else {
                QuotientBlockSource::Regenerated(
                    input
                        .stage_2
                        .0
                        .recompute_source(input.stage_2.1)
                        .expect("recomputed v7-zk stage2 matrix missing"),
                )
            };
            let delta_src = if let Some(ref lde) = delta_res_hold {
                Some(QuotientBlockSource::Resident(lde))
            } else {
                delta_recomp_hold
                    .as_ref()
                    .map(QuotientBlockSource::Regenerated)
            };
            let (transformed_opt, _) = quotient_eval_regenerated_zk(
                dft,
                &input.circuit.graph,
                prep,
                main,
                stage2,
                delta_src,
                &input.lookup_publics,
                selectors,
                &alpha_cache[&input.constraint_count],
                &delta,
                Val::ZERO,
                V7_EXT5_DEGREE,
                qsize,
                next_step,
                2 * trace_h,
                use_zk_acc_mask,
                input.circuit.lookup_group_size,
                true,
            );
            drop(delta_res_hold);
            drop(delta_recomp_hold);
            let transformed = transformed_opt.expect("v7-zk regenerated quotient missing transform");
            let coeffs = v7_quotient_shifted_coeffs_zk_from_transformed(
                device_id,
                &transformed,
                qdeg,
                trace_h,
                &slice_seed,
                idx as u64,
            );
            drop(transformed);
            if quot_recomp {
                recomp_slots[idx] = Some(RecomputeLde::from_device_shifted_coeffs(
                    dft.clone(),
                    std::sync::Arc::new(coeffs),
                    log_blowup,
                ));
            } else {
                let panel = dft.shifted_coeffs_from_device_trace(
                    &coeffs,
                    0..coeffs.width(),
                    log_blowup,
                    Val::ONE,
                );
                drop(coeffs);
                lde_slots[idx] = Some(panel);
            }
        }

        for ((qsize, next_step, ..), (selectors, indices)) in groups {
            let delta_rows_ldes: Vec<Option<CudaLde>> = indices
                .iter()
                .map(|&idx| {
                    let input = &inputs[idx];
                    if let (Some(mask), Some(tu)) = (input.zk_boundary_mask, tilde_u.as_ref()) {
                        let m_h = tu.height();
                        let u_w = tu.width();
                        let pos = mask.active_pos;
                        let num_active = mask.num_active;
                        let inv_n =
                            Val::from_usize(PolynomialSpace::size(&input.trace_domain)).inverse();
                        let delta_tilde: [Val; V7_EXT5_DEGREE] = core::array::from_fn(|k| {
                            input.lookup_publics[3 * V7_EXT5_DEGREE + k]
                                - input.lookup_publics[2 * V7_EXT5_DEGREE + k]
                        });
                        let mut d_eff_vals = vec![Val::ZERO; m_h * V7_EXT5_DEGREE];
                        for r in 0..m_h {
                            for k in 0..V7_EXT5_DEGREE {
                                let mut v = if r == 0 { delta_tilde[k] } else { Val::ZERO };
                                if pos + 1 < num_active {
                                    v -= tu.values[r * u_w + pos * V7_EXT5_DEGREE + k];
                                }
                                if pos > 0 {
                                    v += tu.values[r * u_w + (pos - 1) * V7_EXT5_DEGREE + k];
                                }
                                d_eff_vals[r * V7_EXT5_DEGREE + k] = v * inv_n;
                            }
                        }
                        let d_eff_shifted = RowMajorMatrix::new(d_eff_vals, V7_EXT5_DEGREE);
                        let added_bits = log2_strict_usize(qsize) - log2_strict_usize(m_h);
                        Some(dft.shifted_coeffs_to_lde_resident(&d_eff_shifted, added_bits))
                    } else {
                        None
                    }
                })
                .collect();

            let deltas: Vec<[Val; V7_EXT5_DEGREE]> = indices
                .iter()
                .zip(&delta_rows_ldes)
                .map(|(&idx, dr)| {
                    if dr.is_some() {
                        [Val::ZERO; V7_EXT5_DEGREE]
                    } else {
                        let input = &inputs[idx];
                        let trace_dom = input.trace_domain.into_inner();
                        let n = Val::from_usize(trace_dom.size());
                        let g = Val::two_adic_generator(trace_dom.size().ilog2() as usize);
                        let norm = (n * g).inverse();
                        core::array::from_fn(|c| {
                            (input.lookup_publics[3 * V7_EXT5_DEGREE + c]
                                - input.lookup_publics[2 * V7_EXT5_DEGREE + c])
                                * norm
                        })
                    }
                })
                .collect();

            let batch_items: Vec<super::CudaQuotientEvalItem<'_>> = indices
                .iter()
                .zip(&deltas)
                .map(|(&idx, delta)| {
                    let input = &inputs[idx];
                    super::CudaQuotientEvalItem {
                        graph: &input.circuit.graph,
                        preprocessed: input.preprocessed.and_then(|(d, i)| d.resident(i)),
                        main: input
                            .stage_1
                            .0
                            .resident(input.stage_1.1)
                            .expect("resident v7-zk stage1 matrix missing"),
                        stage2: input
                            .stage_2
                            .0
                            .resident(input.stage_2.1)
                            .expect("resident v7-zk stage2 matrix missing"),
                        publics: &input.lookup_publics,
                        alpha: &alpha_cache[&input.constraint_count],
                        delta: delta.as_slice(),
                        group_size: input.circuit.lookup_group_size,
                        quotient_degree: q_degs[idx],
                    }
                })
                .collect();
            let delta_refs: Vec<Option<&CudaLde>> =
                delta_rows_ldes.iter().map(Option::as_ref).collect();
            let batch_ldes = super::quotient_eval_batch_zk_resident_ext5(
                dft,
                &batch_items,
                &delta_refs,
                use_zk_acc_mask,
                selectors,
                qsize,
                next_step,
                log_blowup,
            );
            drop(delta_rows_ldes);
            for (idx, lde) in indices.into_iter().zip(batch_ldes) {
                lde_slots[idx] = Some(lde);
            }
        }

        // Phase B1 (ZK): Batched forward NTT on staged resident quotient evaluations.
        let batch_temp_cap = v7_batch_temp_cap(device_id, 0).max(max_scratch);
        let mut q_groups: std::collections::BTreeMap<usize, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (idx, &qsize) in q_sizes.iter().enumerate() {
            if !is_recomputed_slot[idx] {
                q_groups.entry(qsize).or_default().push(idx);
            }
        }
        for (qsize, indices) in q_groups {
            let refs: Vec<&CudaLde> = indices
                .iter()
                .map(|&idx| lde_slots[idx].as_ref().expect("resident v7-zk quotient LDE missing"))
                .collect();
            dft.quotient_forward_zk_batch(&refs, qsize, V7_EXT5_DEGREE, batch_temp_cap);
        }

        // Phase B2 (ZK): Telescoping blinded half-stride slice gather + tail zeroing on GPU.
        let res_refs: Vec<&CudaLde> = (0..inputs.len())
            .filter_map(|i| (!is_recomputed_slot[i]).then_some(lde_slots[i].as_ref()).flatten())
            .collect();
        if !res_refs.is_empty() {
            let res_q_sizes: Vec<usize> = (0..inputs.len())
                .filter_map(|i| (!is_recomputed_slot[i]).then_some(q_sizes[i]))
                .collect();
            let res_q_degs: Vec<usize> = (0..inputs.len())
                .filter_map(|i| (!is_recomputed_slot[i]).then_some(q_degs[i]))
                .collect();
            v7_quotient_gather_slices_zk_batch(
                device_id,
                &res_refs,
                &res_q_sizes,
                &res_q_degs,
                log_blowup,
                &slice_seed,
            );
        }

        // Append GPU-generated randomizer polynomial `R(X)` at slot `inputs.len()`.
        let rand_seed = random_seed();
        let r_idx = inputs.len();
        if recomputed_quot_heights.contains(&r_lde_h) {
            let r_trace = v7_zk_randomizer_trace_prep(
                device_id,
                max_ext_height,
                self.randomizer_width,
                &rand_seed,
                0x5241_4E44_0000_0000u64,
            );
            recomp_slots[r_idx] = Some(RecomputeLde::from_device_shifted_coeffs(
                dft.clone(),
                std::sync::Arc::new(r_trace),
                log_blowup,
            ));
            is_recomputed_slot[r_idx] = true;
        } else {
            let r_lde = v7_zk_randomizer_lde_prep(
                device_id,
                max_ext_height,
                self.randomizer_width,
                log_blowup,
                &rand_seed,
                0x5241_4E44_0000_0000u64,
            );
            lde_slots[r_idx] = Some(r_lde);
        }

        // Phase B3: Batched forward NTT across resident quotient matrices + `R(X)`.
        let mut lde_groups: std::collections::BTreeMap<usize, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (idx, lde) in lde_slots.iter().enumerate() {
            if !is_recomputed_slot[idx]
                && let Some(lde) = lde.as_ref()
            {
                lde_groups.entry(lde.height()).or_default().push(idx);
            }
        }
        for (lde_h, indices) in lde_groups {
            let refs: Vec<&CudaLde> = indices
                .iter()
                .map(|&idx| lde_slots[idx].as_ref().expect("resident v7-zk LDE missing"))
                .collect();
            dft.forward_in_place_batch(&refs, lde_h, batch_temp_cap);
        }

        let salt_seed = random_seed();
        let quot_recomp_count = recomp_slots.iter().filter(|s| s.is_some()).count();
        let (commit, data) = if quot_recomp_count > 0 {
            let retained = vec![None; inputs.len() + 1];
            mmcs.commit_cuda_streaming_with_recompute_with_seed(
                lde_slots,
                recomp_slots,
                retained,
                salt_seed,
            )
        } else {
            let ldes: Vec<CudaLde> = lde_slots.into_iter().map(Option::unwrap).collect();
            if inner.spill_dir().is_some() {
                mmcs.commit_cuda_spillable_with_seed(ldes, salt_seed)
            } else {
                mmcs.commit_cuda_resident_with_seed(ldes, salt_seed)
            }
        };
        Some((commit, data))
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

/// Streaming Stage-1 commitment for [`CudaGoldilocksV7ZkConfig`] with resident
/// GPU 2× row interleaving AND Lever-3C `RecomputeLde` (`ld = 22..23` in
/// `< 45 GiB` VRAM without OOM or CPU fallback!).
fn v7_zk_commit_main_streaming_inner(
    inner: &CudaV7HidingTensorTwoAdicFriPcs<CudaDft, CudaV7HidingChallengeMmcs<ExtVal5>>,
    items: Vec<(
        TwoAdicMultiplicativeCoset<Val>,
        crate::witness::TraceSource<Val>,
        bool,
    )>,
    header_only: bool,
) -> (Commitment64, CudaV7HidingMmcsData<RowMajorMatrix<Val>>) {
    use std::sync::Arc;

    let log_blowup = inner.fri.log_blowup;
    let device_id = inner.device_id();
    let dft = inner.dft();
    let mmcs = inner.mmcs();

    let all_supported = items.iter().all(|(_, src, _)| {
        let h2 = src.height().checked_shl(1).unwrap_or(0);
        h2 > 0 && CudaDft::supports_cuda_coset_lde(h2, src.width(), log_blowup)
    });
    let all_recompute_supported = items.iter().all(|(_, src, _)| {
        let h2 = src.height().checked_shl(1).unwrap_or(0);
        h2 > 0 && CudaDft::supports_cuda_recompute_lde(h2, src.width(), log_blowup)
    });
    let lde_dims: Vec<Dimensions> = items
        .iter()
        .map(|(_, src, _)| Dimensions {
            width: src.width(),
            height: (src.height() << 1) << log_blowup,
        })
        .collect();
    let max_scratch = if all_supported {
        items
            .iter()
            .map(|(d, src, _)| {
                dft.lde_plan(
                    src.height() << 1,
                    src.width(),
                    log_blowup,
                    Val::GENERATOR / d.shift(),
                )
                .scratch_bytes()
            })
            .max()
            .unwrap_or(0)
    } else {
        usize::MAX
    };
    let (free_bytes, total_vram) = super::device_memory_info(device_id);
    let plan = V7MemoryPlan::plan_commit(
        &lde_dims,
        free_bytes,
        0,
        super::minimum_free_bytes(),
        max_scratch,
    );
    let force_recomp_min_h: Option<usize> = std::env::var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok());
    let s1_resident_cap = if header_only {
        ((total_vram / 100).saturating_mul(80))
            .min(75usize << 30)
            .min(plan.available_after_reserve)
    } else {
        ((total_vram / 100).saturating_mul(32)).min(plan.available_after_reserve)
    };
    let fits_all_resident = all_supported
        && force_recomp_min_h.is_none()
        && plan.lde_bytes <= s1_resident_cap
        && plan.placement == V7CommitPlacement::Resident;

    let mut recomputed_heights = std::collections::BTreeSet::new();
    let mut recompute_host_backed = false;
    if all_recompute_supported && !fits_all_resident && !items.is_empty() {
        let mut by_height: std::collections::BTreeMap<usize, usize> =
            std::collections::BTreeMap::new();
        for (idx, dim) in lde_dims.iter().enumerate() {
            let bytes = dim
                .height
                .saturating_mul(dim.width)
                .saturating_mul(size_of::<Val>());
            *by_height.entry(dim.height).or_default() += bytes;
            let base_h = items[idx].1.height() << 1;
            if !CudaDft::supports_cuda_coset_lde(base_h, dim.width, log_blowup) {
                recomputed_heights.insert(dim.height);
            }
        }
        if let Some(min_h) = force_recomp_min_h {
            for (&h, _) in &by_height {
                if h >= min_h {
                    recomputed_heights.insert(h);
                }
            }
        }
        let target_resident_bytes = if header_only {
            ((total_vram / 100).saturating_mul(50))
                .min(48usize << 30)
                .min(plan.available_after_reserve)
        } else {
            ((total_vram / 100).saturating_mul(18)).min(plan.available_after_reserve)
        };
        let mut remaining_resident: usize = by_height
            .iter()
            .filter(|(h, _)| !recomputed_heights.contains(h))
            .map(|(_, &b)| b)
            .sum();
        let mut ranked_heights: Vec<(usize, usize)> = by_height
            .iter()
            .filter(|(h, _)| !recomputed_heights.contains(h))
            .map(|(&h, &b)| (h, b))
            .collect();
        ranked_heights.sort_unstable_by_key(|&(_, b)| core::cmp::Reverse(b));
        for (h, bytes) in ranked_heights {
            if remaining_resident <= target_resident_bytes {
                break;
            }
            recomputed_heights.insert(h);
            remaining_resident = remaining_resident.saturating_sub(bytes);
        }
        if !recomputed_heights.is_empty() {
            let mut trace_1x_bytes = 0usize;
            let mut max_group_work = 0usize;
            let max_h = lde_dims.iter().map(|d| d.height).max().unwrap_or(0);
            let merkle_tree_bytes = max_h.saturating_mul(128);
            for &h in &recomputed_heights {
                let base_h = h >> log_blowup;
                let mut group_width = 0usize;
                let mut max_col_scratch = 0usize;
                for (idx, dim) in lde_dims.iter().enumerate() {
                    if dim.height == h {
                        group_width = group_width.saturating_add(dim.width);
                        let col_s = dft
                            .lde_plan(base_h, 1, 0, Val::GENERATOR / items[idx].0.shift())
                            .scratch_bytes();
                        max_col_scratch = max_col_scratch.max(col_s);
                    }
                }
                let group_1x = base_h
                    .saturating_mul(group_width)
                    .saturating_mul(size_of::<Val>());
                trace_1x_bytes = trace_1x_bytes.saturating_add(group_1x);
                max_group_work = max_group_work.max(group_1x.saturating_add(max_col_scratch));
            }
            let remaining_res: usize = lde_dims
                .iter()
                .filter(|d| !recomputed_heights.contains(&d.height))
                .map(|d| {
                    d.height
                        .saturating_mul(d.width)
                        .saturating_mul(size_of::<Val>())
                })
                .sum();
            let dev_1x_total_needed = remaining_res
                .saturating_add(trace_1x_bytes)
                .saturating_add(merkle_tree_bytes)
                .saturating_add(max_group_work);
            if dev_1x_total_needed > plan.available_after_reserve {
                let min_panel_bytes = (max_h >> log_blowup)
                    .saturating_mul(16)
                    .saturating_mul(size_of::<Val>());
                if remaining_res
                    .saturating_add(merkle_tree_bytes)
                    .saturating_add(min_panel_bytes)
                    <= plan.available_after_reserve
                {
                    recompute_host_backed = true;
                } else {
                    for (&h, _) in &by_height {
                        recomputed_heights.insert(h);
                    }
                    if merkle_tree_bytes.saturating_add(min_panel_bytes)
                        <= plan.available_after_reserve
                    {
                        recompute_host_backed = true;
                    } else {
                        recomputed_heights.clear();
                    }
                }
            }
        }
    }

    if !fits_all_resident && recomputed_heights.is_empty() {
        let materialized = items
            .into_iter()
            .map(|(domain, src, _)| (domain, src.materialize()));
        return <CudaV7HidingTensorTwoAdicFriPcs<CudaDft, CudaV7HidingChallengeMmcs<ExtVal5>> as Pcs<
            ExtVal5,
            Blake2b512V7Challenger<ExtVal5>,
        >>::commit(inner, materialized);
    }

    let retained_source_bytes: usize = items
        .iter()
        .enumerate()
        .filter(|(i, (_, _, retain))| *retain && !recomputed_heights.contains(&lde_dims[*i].height))
        .map(|(_, (_, src, _))| {
            src.height()
                .saturating_mul(src.width())
                .saturating_mul(size_of::<Val>())
        })
        .sum();
    let allow_retain = plan.total_resident_bytes.saturating_add(retained_source_bytes)
        <= plan.available_after_reserve;
    let interleave_seed = random_seed();
    let mut lde_slots: Vec<Option<CudaLde>> = (0..items.len()).map(|_| None).collect();
    let mut recomp_slots: Vec<Option<RecomputeLde>> = (0..items.len()).map(|_| None).collect();
    let mut groups: std::collections::BTreeMap<(usize, u64), (Val, Vec<usize>)> =
        std::collections::BTreeMap::new();
    let mut recomp_count = 0usize;

    for (idx, (domain, src, retain)) in items.into_iter().enumerate() {
        let mat = src.materialize();
        let shift = Val::GENERATOR / domain.shift();
        let base_h = mat.height() << 1;
        let lde_h = base_h << log_blowup;
        if recomputed_heights.contains(&lde_h) {
            recomp_count += 1;
            if recompute_host_backed {
                let interleaved = interleave_random_rows(&mat);
                recomp_slots[idx] = Some(RecomputeLde::new(
                    dft.clone(),
                    Arc::new(interleaved),
                    shift,
                    log_blowup,
                ));
            } else {
                let dev_trace = Arc::new(v7_zk_interleave_1x_to_trace(
                    device_id,
                    &mat,
                    &interleave_seed,
                    0x5354_4731_0000_0000u64 | (idx as u64),
                ));
                if header_only && !retain {
                    dft.trace_to_shifted_coeffs_in_place(&dev_trace, shift);
                    recomp_slots[idx] = Some(RecomputeLde::from_device_shifted_coeffs(
                        dft.clone(),
                        dev_trace,
                        log_blowup,
                    ));
                } else {
                    recomp_slots[idx] = Some(RecomputeLde::from_device_trace(
                        dft.clone(),
                        dev_trace,
                        shift,
                        log_blowup,
                    ));
                }
            }
            continue;
        }
        groups
            .entry((base_h, raw_u64(shift)))
            .or_insert_with(|| (shift, Vec::new()))
            .1
            .push(idx);
        lde_slots[idx] = Some(v7_zk_interleave_1x_to_lde(
            device_id,
            &mat,
            log_blowup,
            allow_retain && retain,
            &interleave_seed,
            0x5354_4731_0000_0000u64 | (idx as u64),
        ));
    }

    let resident_max_scratch = if recomp_count == 0 { max_scratch } else { 0 };
    let batch_temp_cap = v7_batch_temp_cap(device_id, 0).max(resident_max_scratch);
    for ((base_h, _), (shift, indices)) in groups {
        let refs: Vec<&CudaLde> = indices
            .iter()
            .map(|&idx| lde_slots[idx].as_ref().expect("resident v7-zk s1 LDE missing"))
            .collect();
        dft.coset_lde_in_place_batch(&refs, base_h, log_blowup, shift, batch_temp_cap);
    }

    let salt_seed = random_seed();
    if recomp_count > 0 {
        let retained = vec![None; lde_slots.len()];
        mmcs.commit_cuda_streaming_with_recompute_with_seed(
            lde_slots,
            recomp_slots,
            retained,
            salt_seed,
        )
    } else {
        let ldes: Vec<CudaLde> = lde_slots.into_iter().map(Option::unwrap).collect();
        if inner.spill_dir().is_some() {
            mmcs.commit_cuda_spillable_with_seed(ldes, salt_seed)
        } else {
            mmcs.commit_cuda_resident_with_seed(ldes, salt_seed)
        }
    }
}

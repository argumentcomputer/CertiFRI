//! The FRI PCS protocol over two-adic fields.
//!
//! The following implements a slight variant of the usual FRI protocol. As usual we start
//! with a polynomial `F(x)` of degree `n` given as evaluations over the coset `gH` with `|H| = 2^n`.
//!
//! Now consider the polynomial `G(x) = F(gx)`. Note that `G(x)` has the same degree as `F(x)` and
//! the evaluations of `F(x)` over `gH` are identical to the evaluations of `G(x)` over `H`.
//!
//! Hence we can reinterpret our vector of evaluations as evaluations of `G(x)` over `H` and apply
//! the standard FRI protocol to this evaluation vector. This makes it easier to apply FRI to a collection
//! of polynomials defined over different cosets as we don't need to keep track of the coset shifts. We
//! can just assume that every polynomial is defined over the subgroup of the relevant size.
//!
//! If we changed our domain construction (e.g., using multiple cosets), we would need to carefully reconsider these assumptions.
//!
//! The CPU PCS control flow in this module is derived from Plonky3's
//! `two_adic_pcs.rs` at revision 3152b14a89067c83775a8076cc262ffc48a1fd7c
//! (MIT/Apache-2.0). CUDA-resident commitments, openings, and FRI are maintained
//! here so their transcript order can be reviewed directly against that source.

use core::iter;
use core::marker::PhantomData;
use core::mem::size_of;
use std::borrow::Cow;
use std::path::{Path, PathBuf};
use std::vec;
use std::vec::Vec;

use itertools::Itertools;
use p3_challenger::{CanObserve, FieldChallenger, GrindingChallenger};
use p3_commit::{ExtensionMmcs, Mmcs, OpenedValues, Pcs, PeriodicLdeTable};
#[cfg(test)]
use p3_dft::Radix2DitParallel;
use p3_dft::{Radix2DFTSmallBatch, TwoAdicSubgroupDft};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{
    BasedVectorSpace, ExtensionField, Field, PackedFieldExtension, PrimeCharacteristicRing,
    PrimeField64, TwoAdicField, batch_multiplicative_inverse, dot_product,
};
use p3_matrix::Matrix;
use p3_matrix::bitrev::{BitReversedMatrixView, BitReversibleMatrix};
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixCow};
use p3_matrix::interpolation::{Interpolate, compute_adjusted_weights};
use p3_maybe_rayon::prelude::*;
use p3_util::linear_map::LinearMap;
use p3_util::{log2_strict_usize, reverse_slice_index_bits};

use super::mmcs::{CudaCommitMmcs, CudaMmcs, CudaMmcsData, hash_host_only_height_groups};
use super::{
    CudaDft, CudaFriWorkspace, CudaInterpolationTasks, CudaLde, CudaMixedMerkleTree,
    CudaReducedOpening, CudaReductionTasks,
};
use crate::p3_adapter::cap::{CapValidatingMmcs, validate_fri_commitment_caps};
use crate::p3_adapter::domain_blake3::Blake3Domain;
use crate::p3_adapter::fri_batching::{
    FriBatching, FriBatchingSchedule, pack_ext_weights, verify_fri_with_batching,
};
use crate::p3_adapter::spill::{STREAM_BLOCK_BYTES, SpillPackWriter, SpilledMatrix};
use p3_goldilocks::Goldilocks;
use p3_symmetric::MerkleCap;

fn goldilocks_quadratic_inverse_denominators(
    point: [Goldilocks; 2],
    coset: &[Goldilocks],
    extension_nonresidue: Goldilocks,
) -> Vec<[Goldilocks; 2]> {
    let [point_0, point_1] = point;
    let point_1_norm = extension_nonresidue * point_1 * point_1;
    let norms = coset
        .par_iter()
        .map(|&x| {
            let real = point_0 - x;
            real * real - point_1_norm
        })
        .collect::<Vec<_>>();
    let inverse_norms = batch_multiplicative_inverse(&norms);
    let inverse_point_1 = -point_1;
    coset
        .par_iter()
        .zip(inverse_norms.par_iter())
        .map(|(&x, &inverse_norm)| [(point_0 - x) * inverse_norm, inverse_point_1 * inverse_norm])
        .collect()
}

fn goldilocks_cubic_trinomial_inverse_denominators(
    point: [Goldilocks; 3],
    coset: &[Goldilocks],
) -> Vec<[Goldilocks; 3]> {
    let [z0, z1, z2] = point;
    let z1_sq = z1 * z1;
    let z2_sq = z2 * z2;
    let z1_s12 = z1 * (z1 + z2);
    let norms = coset
        .par_iter()
        .map(|&x| {
            let a0 = z0 - x;
            let s02 = a0 + z2;
            let d0 = s02 * s02 - z1_s12;
            let d1 = z2_sq - a0 * z1;
            let d2 = z1_sq - z2 * s02;
            a0 * d0 + z2 * d1 + z1 * d2
        })
        .collect::<Vec<_>>();
    let inverse_norms = batch_multiplicative_inverse(&norms);
    coset
        .par_iter()
        .zip(inverse_norms.par_iter())
        .map(|(&x, &inv_norm)| {
            let a0 = z0 - x;
            let s02 = a0 + z2;
            let d0 = s02 * s02 - z1_s12;
            let d1 = z2_sq - a0 * z1;
            let d2 = z1_sq - z2 * s02;
            [d0 * inv_norm, d1 * inv_norm, d2 * inv_norm]
        })
        .collect()
}

pub(super) fn cuda_ext_degree_and_w<
    Val: TwoAdicField + PrimeField64,
    Challenge: ExtensionField<Val>,
>() -> (usize, Goldilocks) {
    let d = <Challenge as BasedVectorSpace<Val>>::DIMENSION;
    assert!(
        d == 2 || d == 3,
        "CUDA PCS supports Goldilocks extension degrees 2 and 3, got {d}"
    );
    if d == 2 {
        let ext_x = Challenge::from_basis_coefficients_slice(&[Val::ZERO, Val::ONE])
            .expect("quadratic extension generator");
        let w = Goldilocks::from_u64(
            <Challenge as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&(ext_x * ext_x))[0]
                .as_canonical_u64(),
        );
        assert_eq!(w, Goldilocks::from_u64(7));
        (2, w)
    } else {
        let ext_x = Challenge::from_basis_coefficients_slice(&[Val::ZERO, Val::ONE, Val::ZERO])
            .expect("cubic extension generator");
        let expected_x3 =
            Challenge::from_basis_coefficients_slice(&[Val::ONE, Val::ONE, Val::ZERO])
                .expect("cubic trinomial X + 1");
        assert_eq!(
            ext_x * ext_x * ext_x,
            expected_x3,
            "CUDA degree-3 extension requires X^3 - X - 1"
        );
        (3, Goldilocks::ZERO)
    }
}

#[inline]
pub(super) fn ext_to_goldilocks<Val: PrimeField64, Challenge: ExtensionField<Val>>(
    value: Challenge,
    d: usize,
) -> ([Goldilocks; 3], usize) {
    let coeffs = <Challenge as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&value);
    let mut out = [Goldilocks::ZERO; 3];
    for i in 0..d {
        out[i] = Goldilocks::from_u64(coeffs[i].as_canonical_u64());
    }
    (out, d)
}

#[inline]
pub(super) fn ext_from_goldilocks<Val: PrimeField64, Challenge: ExtensionField<Val>>(
    slice: &[Goldilocks],
) -> Challenge {
    let mut coeffs = [Val::ZERO; 3];
    let d = slice.len();
    for i in 0..d {
        coeffs[i] = Val::from_u64(slice[i].as_canonical_u64());
    }
    Challenge::from_basis_coefficients_slice(&coeffs[..d]).expect("extension element")
}

pub trait CudaPcsDft<T: TwoAdicField>: TwoAdicSubgroupDft<T> + Send + Sync + 'static {
    fn coset_lde_workspace_bytes(
        &self,
        height: usize,
        width: usize,
        added_bits: usize,
        shift: T,
    ) -> usize;

    fn prepare_coset_lde_constants(&self, height: usize, added_bits: usize, shift: T);

    fn coset_lde_batch_resident(
        &self,
        matrix: &RowMajorMatrix<T>,
        added_bits: usize,
        shift: T,
    ) -> CudaLde;

    /// Computes resident bit-reversed coset LDEs for a same-height batch of
    /// host matrices sharing `(added_bits, shift)`.
    fn coset_lde_batch_resident_many(
        &self,
        matrices: &[&RowMajorMatrix<T>],
        added_bits: usize,
        shift: T,
        release_traces: bool,
        _max_batch_temp_bytes: usize,
    ) -> Vec<CudaLde> {
        matrices
            .iter()
            .map(|matrix| {
                let lde = self.coset_lde_batch_resident(matrix, added_bits, shift);
                if release_traces {
                    // SAFETY: `coset_lde_batch_resident` completed synchronously.
                    unsafe { lde.release_trace() };
                }
                lde
            })
            .collect()
    }

    /// Computes canonical, bit-reversed host storage on an auxiliary device.
    /// Returns `None` when no reserved device admits the complete transform;
    /// failures after device admission propagate instead of retrying on CPU.
    fn try_coset_lde_batch_host(
        &self,
        matrix: &RowMajorMatrix<T>,
        added_bits: usize,
        shift: T,
    ) -> Option<RowMajorMatrix<T>>;

    /// Computes a bit-reversed coset LDE using full GPU NTT, GPU column-panel
    /// streaming, or CPU fallback and writes it directly into `pack`.
    fn coset_lde_spilled(
        &self,
        matrix: &RowMajorMatrix<T>,
        added_bits: usize,
        shift: T,
        pack: &mut SpillPackWriter,
        unique_leaf_hash: Option<(Blake3Domain, Option<&[u8; 32]>)>,
    ) -> (SpilledMatrix, Option<Vec<[u8; 32]>>);

    /// Computes a bit-reversed coset LDE on GPU (1-shot or column-panel
    /// streamed) and returns it in host RAM (`Tier 2`).
    fn coset_lde_to_host(
        &self,
        matrix: &RowMajorMatrix<T>,
        added_bits: usize,
        shift: T,
        unique_leaf_hash: Option<(Blake3Domain, Option<&[u8; 32]>)>,
    ) -> (RowMajorMatrix<T>, Option<Vec<[u8; 32]>>);

    /// Copies a resident device LDE directly to host RAM.
    fn lde_to_host(&self, lde: &CudaLde) -> RowMajorMatrix<T>;
}

use p3_fri::{
    BatchMultiOpening, CommitPhaseMultiStep, FriParameters, FriProof, TwoAdicFriFolding,
    TwoAdicFriFoldingForMmcs, build_periodic_lde_table_two_adic, compute_log_arity_for_round,
    prover, verifier::FriError,
};

pub(crate) struct CudaFriRound {
    codeword: CudaLde,
    tree: CudaMixedMerkleTree,
    arity: usize,
}

fn batch_resident_ldes_by_shape_refs<Val, Dft>(
    dft: &Dft,
    evaluations: &[(TwoAdicMultiplicativeCoset<Val>, &RowMajorMatrix<Val>)],
    log_blowup: usize,
    release_traces: bool,
    max_batch_temp_bytes: usize,
    parallel_waves: Option<usize>,
) -> Vec<CudaLde>
where
    Val: TwoAdicField + PrimeField64,
    Dft: CudaPcsDft<Val>,
{
    let mut grouped: std::collections::BTreeMap<(usize, u64), (Val, Vec<usize>)> =
        std::collections::BTreeMap::new();
    for (index, (domain, evals)) in evaluations.iter().enumerate() {
        let shift = Val::GENERATOR / domain.shift();
        grouped
            .entry((evals.height(), shift.as_canonical_u64()))
            .or_insert_with(|| (shift, Vec::new()))
            .1
            .push(index);
    }
    let groups: Vec<(Val, Vec<usize>)> = grouped.into_values().collect();
    let wave_size = parallel_waves
        .map(|w| w.min(4).min(groups.len()))
        .filter(|&w| w > 1);
    let per_group_cap = wave_size.map_or(max_batch_temp_bytes.min(1usize << 30), |w| {
        (max_batch_temp_bytes / w).min(1usize << 30)
    });
    let run_group = |(shift, indices): &(Val, Vec<usize>)| {
        let mats: Vec<&RowMajorMatrix<Val>> =
            indices.iter().map(|&idx| evaluations[idx].1).collect();
        let ldes = dft.coset_lde_batch_resident_many(
            &mats,
            log_blowup,
            *shift,
            release_traces,
            per_group_cap,
        );
        indices.iter().copied().zip(ldes).collect::<Vec<_>>()
    };
    let placed: Vec<Vec<(usize, CudaLde)>> = if let Some(w) = wave_size {
        super::bounded_parallel_map(&groups, w, run_group)
    } else {
        groups.iter().map(run_group).collect()
    };
    let mut slots: Vec<Option<CudaLde>> = (0..evaluations.len()).map(|_| None).collect();
    for group in placed {
        for (index, lde) in group {
            slots[index] = Some(lde);
        }
    }
    slots
        .into_iter()
        .map(|slot| slot.expect("every matrix produced an LDE"))
        .collect()
}

pub(super) fn batch_resident_ldes_by_shape<Val, Dft>(
    dft: &Dft,
    evaluations: &[(TwoAdicMultiplicativeCoset<Val>, RowMajorMatrix<Val>)],
    log_blowup: usize,
    release_traces: bool,
    max_batch_temp_bytes: usize,
    parallel_waves: Option<usize>,
) -> Vec<CudaLde>
where
    Val: TwoAdicField + PrimeField64,
    Dft: CudaPcsDft<Val>,
{
    let refs: Vec<(TwoAdicMultiplicativeCoset<Val>, &RowMajorMatrix<Val>)> = evaluations
        .iter()
        .map(|(domain, evals)| (*domain, evals))
        .collect();
    batch_resident_ldes_by_shape_refs(
        dft,
        &refs,
        log_blowup,
        release_traces,
        max_batch_temp_bytes,
        parallel_waves,
    )
}

fn select_gpu_items(
    items: &[(usize, u128)],
    byte_budget: usize,
    max_item_bytes: usize,
) -> (Vec<bool>, usize, u128) {
    const PLACEMENT_GRANULARITY: usize = 8 << 20;

    #[derive(Clone, Copy)]
    struct Node {
        matrix: usize,
        previous: Option<usize>,
    }

    // Round every matrix up, making the discretized capacity conservative.
    // Eight-MiB units keep placement overhead small even on large GPUs while
    // wasting at most one unit per selected matrix.
    let capacity = byte_budget / PLACEMENT_GRANULARITY;
    let mut states = vec![None::<(u128, Option<usize>)>; capacity + 1];
    let mut nodes = Vec::<Node>::new();
    states[0] = Some((0, None));
    for (item, &(bytes, work)) in items.iter().enumerate() {
        if bytes > max_item_bytes {
            continue;
        }
        let units = bytes.div_ceil(PLACEMENT_GRANULARITY);
        if units > capacity {
            continue;
        }
        for used in (units..=capacity).rev() {
            let Some((previous_work, previous_node)) = states[used - units] else {
                continue;
            };
            let candidate_work = previous_work.saturating_add(work);
            if states[used].is_some_and(|(current_work, _)| current_work >= candidate_work) {
                continue;
            }
            let node = nodes.len();
            nodes.push(Node {
                matrix: item,
                previous: previous_node,
            });
            states[used] = Some((candidate_work, Some(node)));
        }
    }

    let (_, (gpu_work, mut node)) = states
        .into_iter()
        .enumerate()
        .filter_map(|(used, state)| state.map(|state| (used, state)))
        .max_by_key(|&(used, (work, _))| (work, core::cmp::Reverse(used)))
        .unwrap();
    let mut selected = vec![false; items.len()];
    while let Some(index) = node {
        let choice = nodes[index];
        selected[choice.matrix] = true;
        node = choice.previous;
    }
    let gpu_bytes = items
        .iter()
        .zip(&selected)
        .filter_map(|(&(bytes, _), &selected)| selected.then_some(bytes))
        .sum();
    (selected, gpu_bytes, gpu_work)
}

#[cfg(test)]
type CosetLdeJob<F> = (usize, (TwoAdicMultiplicativeCoset<F>, RowMajorMatrix<F>));

#[cfg(test)]
fn host_coset_lde_jobs<F, Dft>(
    dft: &Dft,
    jobs: Vec<CosetLdeJob<F>>,
    log_blowup: usize,
) -> Vec<(usize, RowMajorMatrix<F>)>
where
    F: TwoAdicField + PrimeField64,
    Dft: CudaPcsDft<F>,
    Radix2DitParallel<F>:
        TwoAdicSubgroupDft<F, Evaluations = BitReversedMatrixView<RowMajorMatrix<F>>>,
{
    jobs.into_par_iter()
        .map(|(index, (domain, evaluations))| {
            // At the pinned Plonky3, twiddle initialization schedules Rayon work
            // while holding a spin lock, so sharing one cache across concurrent
            // jobs can deadlock. Plonky3 4148206d computes twiddles outside the
            // lock; share one DFT again once the Plonky3 pin includes it.
            let cpu = Radix2DitParallel::<F>::default();
            let shift = F::GENERATOR / domain.shift();
            if let Some(lde) = dft.try_coset_lde_batch_host(&evaluations, log_blowup, shift) {
                return (index, lde);
            }
            let mut lde = cpu
                .coset_lde_batch(evaluations, log_blowup, shift)
                .bit_reverse_rows();
            lde.values.par_iter_mut().for_each(|value| {
                *value = F::from_u64(value.as_canonical_u64());
            });
            (index, lde)
        })
        .collect()
}

/// Computes host-resident bit-reversed coset LDEs sequentially on the primary
/// GPU (1-shot or column-panel streamed) when the primary GPU is idle.
#[cfg(test)]
fn host_coset_lde_jobs_sequential<F, Dft>(
    dft: &Dft,
    jobs: Vec<(TwoAdicMultiplicativeCoset<F>, RowMajorMatrix<F>)>,
    log_blowup: usize,
) -> Vec<RowMajorMatrix<F>>
where
    F: TwoAdicField + PrimeField64,
    Dft: CudaPcsDft<F>,
{
    jobs.into_iter()
        .map(|(domain, evaluations)| {
            let shift = F::GENERATOR / domain.shift();
            if let Some(lde) = dft.try_coset_lde_batch_host(&evaluations, log_blowup, shift) {
                return lde;
            }
            dft.coset_lde_to_host(&evaluations, log_blowup, shift, None)
                .0
        })
        .collect()
}

fn hash_matrix_canonical_words<F: PrimeField64>(matrix: &RowMajorMatrix<F>) -> [u8; 32] {
    const CHUNK_ELEMS: usize = 1 << 16;
    let chunk_digests: Vec<[u8; 32]> = matrix
        .values
        .par_chunks(CHUNK_ELEMS)
        .map(|chunk| {
            let mut hasher = blake3::Hasher::new();
            for value in chunk {
                hasher.update(&value.as_canonical_u64().to_le_bytes());
            }
            *hasher.finalize().as_bytes()
        })
        .collect();
    let mut hasher = blake3::Hasher::new();
    hasher.update(&(matrix.height() as u64).to_le_bytes());
    hasher.update(&(matrix.width() as u64).to_le_bytes());
    for digest in &chunk_digests {
        hasher.update(digest);
    }
    *hasher.finalize().as_bytes()
}

/// Computes host-resident bit-reversed coset LDEs sequentially on the primary
/// GPU while sharing a single `Arc<RowMajorMatrix<F>>` across identical
/// `(shift, matrix)` inputs.
fn host_coset_lde_jobs_sequential_shared<F, Dft>(
    dft: &Dft,
    jobs: Vec<(TwoAdicMultiplicativeCoset<F>, RowMajorMatrix<F>)>,
    log_blowup: usize,
) -> Vec<std::sync::Arc<RowMajorMatrix<F>>>
where
    F: TwoAdicField + PrimeField64,
    Dft: CudaPcsDft<F>,
{
    let mut shape_counts: std::collections::HashMap<(u64, usize, usize), usize> =
        std::collections::HashMap::new();
    for (domain, evaluations) in &jobs {
        let shift_key = (F::GENERATOR / domain.shift()).as_canonical_u64();
        *shape_counts
            .entry((shift_key, evaluations.height(), evaluations.width()))
            .or_insert(0) += 1;
    }

    type UniqueMatrix<F> = (
        u64,
        [u8; 32],
        RowMajorMatrix<F>,
        std::sync::Arc<RowMajorMatrix<F>>,
    );
    let mut unique: Vec<UniqueMatrix<F>> = Vec::new();
    let mut out = Vec::with_capacity(jobs.len());
    for (domain, evaluations) in jobs {
        let shift = F::GENERATOR / domain.shift();
        let shift_key = shift.as_canonical_u64();
        let shape = (shift_key, evaluations.height(), evaluations.width());
        let may_dup = shape_counts.get(&shape).copied().unwrap_or(0) > 1;
        let digest = may_dup.then(|| hash_matrix_canonical_words(&evaluations));
        if let Some(digest) = digest
            && let Some((_, _, _, shared_lde)) = unique.iter().find(|(s, d, m, _)| {
                *s == shift_key
                    && *d == digest
                    && m.height() == evaluations.height()
                    && m.width() == evaluations.width()
                    && m.values == evaluations.values
            })
        {
            if crate::cuda::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] deduplicated shared host LDE: height={}->{} width={}",
                    evaluations.height(),
                    evaluations.height() << log_blowup,
                    evaluations.width(),
                );
            }
            out.push(std::sync::Arc::clone(shared_lde));
            continue;
        }
        let lde = if let Some(lde) = dft.try_coset_lde_batch_host(&evaluations, log_blowup, shift) {
            lde
        } else {
            dft.coset_lde_to_host(&evaluations, log_blowup, shift, None)
                .0
        };
        let shared = std::sync::Arc::new(lde);
        if let Some(digest) = digest {
            unique.push((
                shift_key,
                digest,
                evaluations,
                std::sync::Arc::clone(&shared),
            ));
        }
        out.push(shared);
    }
    out
}

/// A recomputed matrix's share of the FRI reduction at one height: for each
/// opening, its inverse-denominator offset, reduced opened value and batching
/// offset, flattened to base-field coordinates.
pub(super) type RecomputedReduction<'a> = (
    &'a super::recompute::RecomputeLde,
    usize,
    Vec<(usize, Vec<Goldilocks>, Vec<Goldilocks>)>,
);

/// Evaluates an evaluation-basis recomputed trace directly on the GPU over its
/// trace coset `d_shift * H` without coset NTTs, reusing a held 1× device trace
/// when resident or streaming the host trace in double-buffered chunks.
fn interpolate_recomputed_direct<Val, Challenge>(
    source: &super::recompute::RecomputeLde,
    unknown_points: &[Challenge],
    ext_degree: usize,
    ext_w: Goldilocks,
) -> Option<Vec<Vec<Challenge>>>
where
    Val: TwoAdicField + PrimeField64,
    Challenge: ExtensionField<Val>,
{
    if source.is_shifted_coeffs() || (ext_degree != 2 && ext_degree != 3) {
        return None;
    }
    if unknown_points.is_empty() {
        return Some(Vec::new());
    }
    let n = source.trace_height();
    let width = source.width();
    let log_n = log2_strict_usize(n);
    // `source`'s 1× trace holds evaluations on `d_shift * H` where
    // `source.shift() = GENERATOR / d_shift`. Evaluating at `z` equals
    // evaluating the subgroup trace at `z / d_shift = z * source.shift() / GENERATOR`.
    let rel_scale =
        Val::from_u64((source.shift() * Goldilocks::GENERATOR.inverse()).as_canonical_u64());
    let inv_n = Val::from_usize(n).inverse();
    let mut scales = Vec::with_capacity(unknown_points.len());
    let mut points_flat = Vec::with_capacity(unknown_points.len() * ext_degree);
    for &point in unknown_points {
        let rel = point * rel_scale;
        let vanishing = rel.exp_power_of_2(log_n) - Challenge::ONE;
        if vanishing == Challenge::ZERO {
            return None;
        }
        scales.push(vanishing * inv_n);
        let (buf, d) = ext_to_goldilocks::<Val, Challenge>(rel, ext_degree);
        points_flat.extend_from_slice(&buf[..d]);
    }
    let held_raw = source.raw_device_trace();
    let host_trace = held_raw.is_none().then(|| &**source.trace());
    let sums = super::barycentric_ext_sums(
        source.device_id(),
        ext_degree,
        ext_w,
        held_raw.as_deref(),
        host_trace,
        &points_flat,
    );
    Some(
        sums.chunks_exact(width * ext_degree)
            .zip(scales)
            .map(|(point_vals, scale)| {
                point_vals
                    .chunks_exact(ext_degree)
                    .map(|coords| ext_from_goldilocks::<Val, Challenge>(coords) * scale)
                    .collect()
            })
            .collect(),
    )
}

/// Barycentric evaluations of a recomputed LDE at the points described by
/// `unknown` (inverse-denominator offset and scale per point): one row of
/// opened values per point. The first trace-height rows of the LDE are the
/// trace coset the weights refer to, so only those rows are regenerated, in
/// column panels sized to the free device memory.
pub(super) fn interpolate_recomputed<Val, Challenge>(
    workspace: &mut CudaFriWorkspace,
    source: &super::recompute::RecomputeLde,
    unknown: &[(usize, Vec<Goldilocks>)],
    ext_degree: usize,
    ext_w: Goldilocks,
) -> Vec<Vec<Challenge>>
where
    Val: PrimeField64,
    Challenge: ExtensionField<Val>,
{
    let mut evaluated: Vec<Vec<Challenge>> = unknown
        .iter()
        .map(|_| Vec::with_capacity(source.width()))
        .collect();
    if unknown.is_empty() {
        return evaluated;
    }
    let polynomial_height = source.trace_height();
    source.for_each_panel(0, 0, |_, lde| {
        let mut tasks = CudaInterpolationTasks::new(ext_degree);
        for (position, (inv_offset, scale)) in unknown.iter().enumerate() {
            tasks.push(
                lde,
                polynomial_height,
                *inv_offset,
                position * lde.width(),
                scale,
            );
        }
        let values = workspace.interpolate(&tasks, unknown.len() * lde.width(), ext_w);
        for (row, chunk) in evaluated
            .iter_mut()
            .zip(values.chunks_exact(lde.width() * ext_degree))
        {
            row.extend(
                chunk
                    .chunks_exact(ext_degree)
                    .map(ext_from_goldilocks::<Val, Challenge>),
            );
        }
    });
    evaluated
}

/// Adds the FRI reductions of recomputed LDEs to `reduced`. Each LDE is
/// regenerated in column panels of its largest row blocks. The reduction is
/// linear in the columns: every panel reduces against the column weights
/// from its first column, and only the first panel subtracts the reduced
/// opened values.
/// Matrices regenerated from one shared LDE share its panels.
pub(super) fn reduce_recomputed<Val, Challenge>(
    workspace: &mut CudaFriWorkspace,
    reduced: &mut [Option<CudaReducedOpening>],
    jobs: &[RecomputedReduction<'_>],
    col_weights_flat: &[Goldilocks],
    ext_degree: usize,
    ext_w: Goldilocks,
) where
    Val: PrimeField64,
    Challenge: ExtensionField<Val>,
{
    // Matrices whose LDEs share a height, a trace height, a shift, and a basis
    // (evaluations vs shifted coefficients) reduce together: their LDEs are one
    // linear map of their stored host matrices.
    let mut handled = vec![false; jobs.len()];
    for first in 0..jobs.len() {
        if handled[first] {
            continue;
        }
        let (lead, log_height, _) = &jobs[first];
        let group = (first..jobs.len())
            .filter(|&member| {
                let (source, member_log_height, _) = &jobs[member];
                !handled[member]
                    && member_log_height == log_height
                    && source.trace_height() == lead.trace_height()
                    && source.shift() == lead.shift()
                    && source.is_shifted_coeffs() == lead.is_shifted_coeffs()
            })
            .collect_vec();
        for &member in &group {
            handled[member] = true;
        }
        if !reduce_combined::<Val, Challenge>(
            workspace,
            reduced,
            jobs,
            &group,
            col_weights_flat,
            ext_degree,
            ext_w,
        ) {
            reduce_regenerated(
                workspace,
                reduced,
                jobs,
                &group,
                col_weights_flat,
                ext_degree,
                ext_w,
            );
        }
    }
}

/// Reduces `group` (matrices of one LDE map) through one transform per
/// opening point of the alpha-combined traces rather than one per column:
/// `Σ offset · (y − Σ_c w_c M_c(X))` over the matrices opened at a point is
/// minus the LDE of `Σ offset · (Σ_c w_c T_c − y)`, since the LDE is linear
/// and leaves constants unchanged (for shifted-coefficient matrices, the
/// constant term lives at coefficient row 0 only). Returns false, doing
/// nothing, when the combined columns do not fit on the device.
fn reduce_combined<Val, Challenge>(
    workspace: &mut CudaFriWorkspace,
    reduced: &mut [Option<CudaReducedOpening>],
    jobs: &[RecomputedReduction<'_>],
    group: &[usize],
    col_weights_flat: &[Goldilocks],
    ext_degree: usize,
    ext_w: Goldilocks,
) -> bool
where
    Val: PrimeField64,
    Challenge: ExtensionField<Val>,
{
    #[cfg(test)]
    if super::recompute::FORCE_COLUMN_REDUCTION.load(std::sync::atomic::Ordering::SeqCst) {
        return false;
    }
    let lead = jobs[group[0]].0;
    let log_height = jobs[group[0]].1;
    let is_shifted = lead.is_shifted_coeffs();
    let zero_y = vec![Goldilocks::ZERO; ext_degree];
    let mut slot_offsets: Vec<usize> = Vec::new();
    let mut slot_y_acc: Vec<Challenge> = Vec::new();
    let mut unique: Vec<(&super::recompute::RecomputeLde, Vec<super::CombineTerm<'_>>)> =
        Vec::new();
    for &member in group {
        let (source, _, entries) = &jobs[member];
        let position = unique
            .iter()
            .position(|(candidate, _)| candidate.same_lde(source))
            .unwrap_or_else(|| {
                unique.push((source, Vec::new()));
                unique.len() - 1
            });
        for (inv_offset, y, offset) in entries {
            let slot = slot_offsets
                .iter()
                .position(|candidate| candidate == inv_offset)
                .unwrap_or_else(|| {
                    slot_offsets.push(*inv_offset);
                    if is_shifted {
                        slot_y_acc.push(Challenge::ZERO);
                    }
                    slot_offsets.len() - 1
                });
            if is_shifted {
                let off_ext = ext_from_goldilocks::<Val, Challenge>(offset);
                let y_ext = ext_from_goldilocks::<Val, Challenge>(y);
                slot_y_acc[slot] += off_ext * y_ext;
                unique[position].1.push(super::CombineTerm {
                    slot,
                    offset,
                    y: &zero_y,
                });
            } else {
                unique[position]
                    .1
                    .push(super::CombineTerm { slot, offset, y });
            }
        }
    }
    if slot_offsets.is_empty() {
        return true;
    }
    let trace_height = lead.trace_height();
    let held_raw: Vec<Option<std::sync::Arc<CudaLde>>> = unique
        .iter()
        .map(|(source, _)| source.raw_device_trace())
        .collect();
    let max_unheld_width = unique
        .iter()
        .zip(&held_raw)
        .filter(|((_, terms), held)| !terms.is_empty() && held.is_none())
        .map(|((source, _), _)| source.width())
        .max()
        .unwrap_or(0);
    let staging_bytes = if max_unheld_width == 0 {
        0
    } else {
        (trace_height * max_unheld_width * size_of::<Goldilocks>()).min(256 << 20) * 2
    };
    let combined_bytes = slot_offsets
        .len()
        .saturating_mul(trace_height)
        .saturating_mul(ext_degree * size_of::<Goldilocks>());
    let (free, _) = super::device_memory_info(lead.device_id());
    if combined_bytes
        .saturating_add(staging_bytes)
        .saturating_add(super::minimum_free_bytes())
        > free
    {
        return false;
    }
    if super::memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] FRI reduction from combined traces: matrices={} points={} trace_height={trace_height} lde_height={} shifted_coeffs={is_shifted}",
            unique.len(),
            slot_offsets.len(),
            lead.height(),
        );
    }
    let traces = unique
        .into_iter()
        .zip(&held_raw)
        .map(|((source, terms), held)| {
            let host = held.is_none().then(|| &**source.trace());
            (held.as_deref(), host, terms)
        })
        .collect_vec();
    let mut combined = super::fri_combine_traces(
        lead.device_id(),
        ext_degree,
        ext_w,
        &traces,
        col_weights_flat,
        slot_offsets.len(),
    );
    drop(traces);
    drop(held_raw);
    if is_shifted {
        for (matrix, y_acc) in combined.iter_mut().zip(&slot_y_acc) {
            let (buf, d) = ext_to_goldilocks::<Val, Challenge>(*y_acc, ext_degree);
            for (dst, &src) in matrix.values.iter_mut().zip(&buf[..d]) {
                *dst -= src;
            }
        }
    }
    let mut basis = vec![Goldilocks::ZERO; ext_degree * ext_degree];
    for coordinate in 0..ext_degree {
        basis[coordinate * ext_degree + coordinate] = Goldilocks::ONE;
    }
    let mut one = vec![Goldilocks::ZERO; ext_degree];
    one[0] = Goldilocks::ONE;
    for (matrix, &inv_offset) in combined.into_iter().zip(&slot_offsets) {
        let source = lead.with_trace(matrix);
        let (free, _) = super::device_memory_info(source.device_id());
        let added_bits = source.fit_added_bits(free);
        let block_rows = trace_height << added_bits;
        for block in 0..source.height() / block_rows {
            source.for_each_panel(added_bits, block, |start, lde| {
                let mut tasks = CudaReductionTasks::new(ext_degree);
                let target = reduced[log_height]
                    .as_mut()
                    .expect("reduced opening allocated");
                tasks.push_rows(target, lde, block * block_rows, inv_offset, &zero_y, &one);
                workspace.reduce(&tasks, &basis[start * ext_degree..], ext_w);
            });
        }
    }
    true
}

/// Reduces `group` from regenerated row blocks of every column.
fn reduce_regenerated(
    workspace: &mut CudaFriWorkspace,
    reduced: &mut [Option<CudaReducedOpening>],
    jobs: &[RecomputedReduction<'_>],
    group: &[usize],
    col_weights_flat: &[Goldilocks],
    ext_degree: usize,
    ext_w: Goldilocks,
) {
    let zero_y = vec![Goldilocks::ZERO; ext_degree];
    let mut handled = vec![false; jobs.len()];
    for &first in group {
        if handled[first] {
            continue;
        }
        let source = jobs[first].0;
        let members = group
            .iter()
            .copied()
            .filter(|&member| !handled[member] && jobs[member].0.same_lde(source))
            .collect_vec();
        for &member in &members {
            handled[member] = true;
        }
        let (free, _) = super::device_memory_info(source.device_id());
        let added_bits = source.fit_added_bits(free);
        let block_rows = source.trace_height() << added_bits;
        for block in 0..source.height() / block_rows {
            source.for_each_panel(added_bits, block, |start, lde| {
                let mut tasks = CudaReductionTasks::new(ext_degree);
                for &member in &members {
                    let (_, log_height, entries) = &jobs[member];
                    let target = reduced[*log_height]
                        .as_mut()
                        .expect("reduced opening allocated");
                    for (inv_offset, y, offset) in entries {
                        let y = if start == 0 { y } else { &zero_y };
                        tasks.push_rows(target, lde, block * block_rows, *inv_offset, y, offset);
                    }
                }
                if !tasks.is_empty() {
                    workspace.reduce(&tasks, &col_weights_flat[start * ext_degree..], ext_w);
                }
            });
        }
    }
}

pub(crate) trait CudaFriMmcs<Val, Challenge: Send + Sync + Clone>: Mmcs<Challenge> {
    fn commit_cuda_fri(
        &self,
        codeword: CudaLde,
        log_arity: usize,
        domain_v6: bool,
    ) -> (Self::Commitment, CudaFriRound);
    fn open_cuda_fri_batch(
        &self,
        round: &CudaFriRound,
        rows: &[usize],
    ) -> (Vec<Vec<Challenge>>, Self::MultiProof);
}

impl<Challenge> CudaFriMmcs<Goldilocks, Challenge>
    for ExtensionMmcs<Goldilocks, Challenge, CudaMmcs>
where
    Challenge: ExtensionField<Goldilocks>,
{
    fn commit_cuda_fri(
        &self,
        codeword: CudaLde,
        log_arity: usize,
        domain_v6: bool,
    ) -> (Self::Commitment, CudaFriRound) {
        let arity = 1 << log_arity;
        let tree = CudaMixedMerkleTree::from_fri_codeword_with_domain(&codeword, arity, domain_v6);
        let commitment = MerkleCap::new(vec![tree.root()]);
        (
            commitment,
            CudaFriRound {
                codeword,
                tree,
                arity,
            },
        )
    }

    fn open_cuda_fri_batch(
        &self,
        round: &CudaFriRound,
        rows: &[usize],
    ) -> (Vec<Vec<Challenge>>, Self::MultiProof) {
        let codeword_rows = rows
            .iter()
            .flat_map(|&row| (0..round.arity).map(move |column| row * round.arity + column))
            .collect_vec();
        let opened = round.codeword.rows(&codeword_rows);
        let opened_rows = opened
            .chunks_exact(round.arity)
            .map(|query_rows| {
                query_rows
                    .iter()
                    .map(|row| {
                        Challenge::from_basis_coefficients_slice(row).expect("extension row")
                    })
                    .collect()
            })
            .collect();
        let opening_proof = round.tree.open_pruned_siblings(rows);
        (opened_rows, opening_proof)
    }
}

/// A polynomial commitment scheme using FRI to generate opening proofs.
///
/// We commit to a polynomial `f` via its evaluation vectors over a coset
/// `gH` where `|H| >= 2 * deg(f)`. A value `f(z)` is opened by using a FRI
/// proof to show that the evaluations of `(f(x) - f(z))/(x - z)` over
/// `gH` are low degree.
#[derive(Clone, Debug)]
pub struct CudaTwoAdicFriPcs<Val, Dft, InputMmcs, FriMmcs> {
    pub(crate) dft: Dft,
    pub(crate) mmcs: InputMmcs,
    pub(crate) fri: FriParameters<FriMmcs>,
    pub(crate) batching: FriBatching,
    pub(crate) spill_dir: Option<PathBuf>,
    pub(crate) lde_storage: Option<super::recompute::LdeStorage>,
    _phantom: PhantomData<Val>,
}

/// The coset `GENERATOR * <g>` in bit-reversed order, as the opening's
/// denominators and interpolation index it, with at least `2^log_height`
/// elements. Element `i` of the bit-reversed coset of size `2^k` is the
/// shift times `g_k^{rev_k(i)}`, and `rev_{k+1}(i) = 2 rev_k(i)` for
/// `i < 2^k`, so every smaller coset is a prefix of a larger one: one vector
/// per process serves every height, and grows only when a larger height is
/// opened. Every shard of a proof opens on the same coset.
pub(super) fn bit_reversed_coset<Val: TwoAdicField + PrimeField64>(
    log_height: usize,
) -> std::sync::Arc<Vec<Goldilocks>> {
    static CACHE: std::sync::Mutex<Option<std::sync::Arc<Vec<Goldilocks>>>> =
        std::sync::Mutex::new(None);
    if let Some(coset) = cache_at_least(&CACHE, 1 << log_height) {
        return coset;
    }
    let to_gold = |v: Val| Goldilocks::from_u64(v.as_canonical_u64());
    let generator: Goldilocks = TwoAdicField::two_adic_generator(log_height);
    let shift = <Goldilocks as Field>::GENERATOR;
    assert_eq!(to_gold(Val::two_adic_generator(log_height)), generator);
    assert_eq!(to_gold(Val::GENERATOR), shift);
    let size = 1usize << log_height;
    let mut coset = vec![Goldilocks::ZERO; size];
    const CHUNK: usize = 1 << 14;
    coset
        .par_chunks_mut(CHUNK)
        .enumerate()
        .for_each(|(index, chunk)| {
            let mut x: Goldilocks = shift * generator.exp_u64((index * CHUNK) as u64);
            for value in chunk {
                *value = x;
                x *= generator;
            }
        });
    reverse_slice_index_bits(&mut coset);
    let mut slot = CACHE.lock().unwrap();
    match &*slot {
        Some(cached) if cached.len() >= size => std::sync::Arc::clone(cached),
        _ => std::sync::Arc::clone(slot.insert(std::sync::Arc::new(coset))),
    }
}

fn cache_at_least(
    cache: &std::sync::Mutex<Option<std::sync::Arc<Vec<Goldilocks>>>>,
    size: usize,
) -> Option<std::sync::Arc<Vec<Goldilocks>>> {
    cache
        .lock()
        .unwrap()
        .as_ref()
        .filter(|coset| coset.len() >= size)
        .map(std::sync::Arc::clone)
}

#[allow(clippy::too_many_arguments)]
fn prove_fri_cuda_resident<Val, Challenge, InputMmcs, FriMmcs, Challenger>(
    params: &FriParameters<FriMmcs>,
    mut inputs: Vec<CudaReducedOpening>,
    challenger: &mut Challenger,
    log_global_max_height: usize,
    prover_data_with_opening_points: &[ProverDataWithOpeningPoints<
        '_,
        Challenge,
        InputMmcs::ProverData<RowMajorMatrix<Val>>,
    >],
    input_mmcs: &InputMmcs,
    ext_w: Goldilocks,
    ext_degree: usize,
    domain_v6: bool,
) -> FriProof<Challenge, FriMmcs, Challenger::Witness, Vec<BatchMultiOpening<Val, InputMmcs>>>
where
    Val: TwoAdicField + PrimeField64 + 'static,
    Challenge: ExtensionField<Val>,
    InputMmcs: Mmcs<Val>,
    FriMmcs: CudaFriMmcs<Val, Challenge>,
    Challenger: FieldChallenger<Val> + GrindingChallenger + CanObserve<FriMmcs::Commitment>,
{
    assert!(!inputs.is_empty());
    assert!(ext_degree == 2 || ext_degree == 3);
    assert!(
        params.num_queries > 0,
        "num_queries must be at least 1 for FRI soundness"
    );
    assert!(
        params.max_log_arity > 0,
        "max_log_arity must be at least 1 to guarantee folding progress"
    );
    assert!(
        inputs
            .windows(2)
            .all(|pair| pair[0].height() > pair[1].height()),
        "inputs are not sorted in strictly descending order of height"
    );
    assert_eq!(
        log_global_max_height,
        log2_strict_usize(inputs[0].height()),
        "log_global_max_height must match the largest input height"
    );
    let log_min_height = log2_strict_usize(inputs.last().unwrap().height());
    if params.log_final_poly_len > 0 {
        assert!(log_min_height > params.log_final_poly_len + params.log_blowup);
    }

    let mut codeword = inputs.remove(0).into_lde();
    let mut commits = Vec::new();
    let mut rounds = Vec::new();
    let mut log_arities = Vec::new();
    let mut commit_pow_witnesses = Vec::new();
    let final_height = params.blowup() * params.final_poly_len();

    while codeword.height() > final_height {
        let log_height = log2_strict_usize(codeword.height());
        let next_log_height = inputs
            .first()
            .map(|input| log2_strict_usize(input.height()));
        let log_arity = compute_log_arity_for_round(
            log_height,
            next_log_height,
            params.log_blowup + params.log_final_poly_len,
            params.max_log_arity,
        );
        let arity = 1 << log_arity;
        let (commitment, round) = tracing::info_span!("stark/fri_round_commit")
            .in_scope(|| params.mmcs.commit_cuda_fri(codeword, log_arity, domain_v6));
        challenger.observe(commitment.clone());
        commits.push(commitment);
        commit_pow_witnesses.push(
            tracing::info_span!("stark/fri_commit_grind")
                .in_scope(|| challenger.grind(params.commit_proof_of_work_bits)),
        );
        let beta: Challenge = challenger.sample_algebra_element();
        let mut beta_step = beta;
        let mut betas_flat = Vec::with_capacity(log_arity * ext_degree);
        for _ in 0..log_arity {
            let (buf, d) = ext_to_goldilocks::<Val, Challenge>(beta_step, ext_degree);
            betas_flat.extend_from_slice(&buf[..d]);
            beta_step = beta_step.square();
        }
        let folded_height = round.codeword.height() >> log_arity;
        let add_next = inputs
            .first()
            .is_some_and(|input| input.height() == folded_height);
        let (beta_power_buf, _) =
            ext_to_goldilocks::<Val, Challenge>(beta.exp_power_of_2(log_arity), ext_degree);
        let g_inv = Goldilocks::from_u64(
            Val::two_adic_generator(log_height)
                .inverse()
                .as_canonical_u64(),
        );
        codeword = round.codeword.fri_fold(
            add_next.then(|| &inputs[0]),
            &betas_flat,
            log_arity,
            &beta_power_buf[..ext_degree],
            g_inv,
            ext_w,
            ext_degree,
        );
        if add_next {
            inputs.remove(0);
        }
        rounds.push(round);
        log_arities.push(log_arity);
        debug_assert_eq!(arity, 1 << log_arity);
    }
    assert!(inputs.is_empty());

    let final_matrix = codeword.to_row_major_matrix();
    let mut final_values = final_matrix
        .values
        .chunks_exact(ext_degree)
        .take(params.final_poly_len())
        .map(ext_from_goldilocks::<Val, Challenge>)
        .collect_vec();
    reverse_slice_index_bits(&mut final_values);
    let final_poly = Radix2DFTSmallBatch::default().idft_algebra(final_values);
    challenger.observe_algebra_slice(&final_poly);

    for &log_arity in &log_arities {
        challenger.observe(Val::from_usize(log_arity));
    }
    let _query_span = tracing::info_span!("stark/fri_queries").entered();
    let query_pow_witness = tracing::info_span!("stark/fri_query_grind")
        .in_scope(|| challenger.grind(params.query_proof_of_work_bits));
    let query_indices = iter::repeat_with(|| challenger.sample_bits(log_global_max_height))
        .take(params.num_queries)
        .collect_vec();
    let input_openings_span = tracing::info_span!("stark/fri_input_openings").entered();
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
    drop(input_openings_span);
    let mut current_indices = query_indices;
    let commit_phase_openings = rounds
        .iter()
        .zip(&log_arities)
        .map(|(round, &log_arity)| {
            let arity = 1 << log_arity;
            let positions = current_indices
                .iter()
                .map(|&index| index % arity)
                .collect_vec();
            let group_indices = current_indices
                .iter()
                .map(|&index| index >> log_arity)
                .collect_vec();
            let (opened_rows, opening_proof) =
                tracing::info_span!("stark/fri_commit_phase_opening")
                    .in_scope(|| params.mmcs.open_cuda_fri_batch(round, &group_indices));
            current_indices = group_indices;
            let sibling_values = positions
                .into_iter()
                .zip(opened_rows)
                .map(|(index_in_group, opened)| {
                    assert_eq!(opened.len(), arity, "FRI opening has the wrong arity");
                    opened
                        .into_iter()
                        .enumerate()
                        .filter_map(|(column, value)| (column != index_in_group).then_some(value))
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

impl<Val, Dft, InputMmcs, FriMmcs> CudaTwoAdicFriPcs<Val, Dft, InputMmcs, FriMmcs> {
    /// Where recomputable commitments keep LDEs that do not fit on the
    /// device.
    pub(crate) fn lde_storage(&self) -> super::recompute::LdeStorage {
        super::recompute::lde_storage_override()
            .or(self.lde_storage)
            .unwrap_or_else(super::recompute::lde_storage_from_env)
    }

    pub const fn new(dft: Dft, mmcs: InputMmcs, fri: FriParameters<FriMmcs>) -> Self {
        Self {
            dft,
            mmcs,
            fri,
            batching: FriBatching::Horner,
            spill_dir: None,
            lde_storage: None,
            _phantom: PhantomData,
        }
    }

    /// Configures the FRI opening batching strategy (`Horner` or `Tensor`).
    pub const fn with_batching(mut self, batching: FriBatching) -> Self {
        self.batching = batching;
        self
    }

    /// Returns the configured disk-spill directory, if enabled.
    pub fn spill_dir(&self) -> Option<&Path> {
        self.spill_dir.as_deref()
    }
}

impl<Dft, FriMmcs> CudaTwoAdicFriPcs<Goldilocks, Dft, CudaMmcs, FriMmcs> {
    /// Configures the disk-spill directory on both this PCS and its underlying
    /// [`CudaMmcs`].
    pub fn set_spill_dir(&mut self, spill_dir: Option<PathBuf>) {
        self.mmcs.set_spill_dir(spill_dir.clone());
        self.spill_dir = spill_dir;
    }

    /// Overrides where recomputable commitments keep LDEs that do not fit on
    /// the device; `None` follows `MULTI_STARK_LDE_STORAGE` (default `auto`).
    pub fn set_lde_storage(&mut self, storage: Option<super::recompute::LdeStorage>) {
        self.lde_storage = storage;
    }
}

type CudaCommitOutput = (
    MerkleCap<Goldilocks, [u8; 32]>,
    CudaMmcsData<RowMajorMatrix<Goldilocks>>,
);

impl<FriMmcs> CudaTwoAdicFriPcs<Goldilocks, CudaDft, CudaMmcs, FriMmcs> {
    /// Commits a streaming iterator of `(domain, trace, retain_1x)` items.
    ///
    /// When disk spilling is configured, keeps small batches resident in VRAM
    /// (zero disk I/O) and seamlessly switches to GPU-computed, NVMe-spilled
    /// LDEs (including GPU column-panel streaming when a single matrix's LDE
    /// exceeds VRAM!) whenever cumulative LDE bytes exceed the per-round VRAM
    /// budget or free VRAM headroom.
    pub(crate) fn commit_streaming_with_originals(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                TwoAdicMultiplicativeCoset<Goldilocks>,
                RowMajorMatrix<Goldilocks>,
                bool,
            ),
        >,
    ) -> Option<CudaCommitOutput> {
        self.commit_streaming_with_originals_storage(
            evaluations,
            super::recompute::LdeStorage::Stored,
        )
    }

    /// [`Self::commit_streaming_with_originals`] for commitments whose LDEs
    /// may be regenerated from their traces instead of being stored when
    /// they do not fit on the device and no disk spill is configured (see
    /// [`super::recompute::LDE_STORAGE_ENV`]).
    pub(crate) fn commit_streaming_with_originals_recomputable(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                TwoAdicMultiplicativeCoset<Goldilocks>,
                RowMajorMatrix<Goldilocks>,
                bool,
            ),
        >,
    ) -> Option<CudaCommitOutput> {
        self.commit_streaming_with_originals_storage(evaluations, self.lde_storage())
    }

    /// [`Self::commit_streaming_with_originals_recomputable`] over shared
    /// matrices. Without a spill directory, regenerated LDEs keep the shared
    /// traces themselves, so identical matrices and the circuits holding them
    /// share one copy; a matrix whose LDE is not regenerated is copied.
    pub(crate) fn commit_shared_with_originals(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                TwoAdicMultiplicativeCoset<Goldilocks>,
                std::sync::Arc<RowMajorMatrix<Goldilocks>>,
                bool,
            ),
        >,
    ) -> Option<CudaCommitOutput> {
        let storage = self.lde_storage();
        let owned = |items: Vec<(_, std::sync::Arc<RowMajorMatrix<Goldilocks>>, bool)>| {
            items
                .into_iter()
                .map(|(domain, matrix, retain_1x)| {
                    (domain, std::sync::Arc::unwrap_or_clone(matrix), retain_1x)
                })
                .collect::<Vec<_>>()
        };
        let items: Vec<_> = evaluations.collect();
        if items.is_empty() {
            return None;
        }
        if self.spill_dir.is_some() {
            return self
                .commit_streaming_with_originals_storage(&mut owned(items).into_iter(), storage);
        }
        let retain = items
            .iter()
            .map(|(_, _, retain_1x)| *retain_1x)
            .collect_vec();
        let shared = items
            .iter()
            .map(|(domain, matrix, _)| (*domain, std::sync::Arc::clone(matrix)))
            .collect();
        match try_commit_shared(&self.dft, &self.mmcs, self.fri.log_blowup, storage, shared) {
            Ok((commit, mut data)) => {
                // A regenerated matrix serves its trace from its source; any
                // other matrix whose 1x trace lookups read keeps a copy.
                let keep = (0..items.len())
                    .map(|index| retain[index] && data.recompute_source(index).is_none())
                    .collect_vec();
                if let CudaMmcsData::Hybrid {
                    retained_traces, ..
                } = &mut data
                {
                    for (index, slot) in retained_traces.iter_mut().enumerate() {
                        if keep[index] && slot.is_none() {
                            *slot = Some((*items[index].1).clone());
                        }
                    }
                }
                Some((commit, data))
            }
            Err(shared) => {
                drop(shared);
                self.commit_streaming_with_originals_storage(&mut owned(items).into_iter(), storage)
            }
        }
    }

    pub(crate) fn commit_streaming_with_originals_storage(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                TwoAdicMultiplicativeCoset<Goldilocks>,
                RowMajorMatrix<Goldilocks>,
                bool,
            ),
        >,
        storage: super::recompute::LdeStorage,
    ) -> Option<CudaCommitOutput> {
        let Some(dir) = self.spill_dir.as_deref() else {
            // Without a spill directory, fall back to the standard CUDA commit
            // path (keeping retained 1× traces when requested).
            let mut items = Vec::new();
            let mut any_retained = false;
            let mut originals = Vec::new();
            for (domain, evals, retain_1x) in evaluations {
                if retain_1x {
                    any_retained = true;
                    originals.push(Some(evals.clone()));
                } else {
                    originals.push(None);
                }
                items.push((domain, evals));
            }
            if items.is_empty() {
                return None;
            }
            let (commit, mut data) = self.commit_batch_without_spill(items, storage);
            if any_retained {
                if let CudaMmcsData::Hybrid {
                    retained_traces, ..
                } = &mut data
                {
                    for (slot, orig) in retained_traces.iter_mut().zip(originals) {
                        if slot.is_none() {
                            *slot = orig;
                        }
                    }
                } else if let CudaMmcsData::Cuda {
                    retained_traces, ..
                } = &mut data
                    && originals.iter().all(Option::is_some)
                {
                    let _ = retained_traces.set(
                        originals
                            .into_iter()
                            .map(|o| o.expect("retained trace"))
                            .collect(),
                    );
                }
            }
            return Some((commit, data));
        };

        let started = std::time::Instant::now();
        let log_blowup = self.fri.log_blowup;
        let device_id = self.mmcs.cuda_device_id();
        let leaf_domain = self.mmcs.leaf_domain();
        let (keep_budget, reserve) = super::resident_keep_budget(device_id);

        let mut lde_pack: Option<SpillPackWriter> = None;
        let mut orig_pack: Option<SpillPackWriter> = None;
        let mut resident: Vec<Option<CudaLde>> = Vec::new();
        let mut host_matrices: Vec<Option<RowMajorMatrix<Goldilocks>>> = Vec::new();
        let mut spilled: Vec<Option<SpilledMatrix>> = Vec::new();
        let mut prehashed: Vec<Option<Vec<[u8; 32]>>> = Vec::new();
        let mut spilled_traces: Vec<Option<SpilledMatrix>> = Vec::new();
        let mut retained_traces: Vec<Option<RowMajorMatrix<Goldilocks>>> = Vec::new();
        let mut first_idx_for_height: std::collections::HashMap<usize, Option<usize>> =
            std::collections::HashMap::new();
        let mut seen_dedup: std::collections::HashMap<(usize, usize, u64, [u8; 32]), usize> =
            std::collections::HashMap::new();
        let mut resident_bytes = 0usize;
        let mut tier1_count = 0usize;
        let mut tier2_count = 0usize;
        let mut tier3_count = 0usize;
        let mut pending_resident = super::PendingResidentLdeBatch::new();

        for (domain, evals, retain_1x) in evaluations {
            assert_eq!(domain.size(), evals.height());
            let height = evals.height();
            let width = evals.width();
            let lde_height = height
                .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
                .expect("LDE height overflows usize");
            let shift = Goldilocks::GENERATOR / domain.shift();
            let idx = resident.len();
            let is_unique_so_far = match first_idx_for_height.get_mut(&lde_height) {
                None => {
                    first_idx_for_height.insert(lde_height, Some(idx));
                    true
                }
                Some(prev) => {
                    if let Some(prev_idx) = prev.take() {
                        prehashed[prev_idx] = None;
                    }
                    false
                }
            };

            let dedup_key = super::dedup_matrix_key(shift, &evals);
            if let Some(key) = dedup_key
                && let Some(&first) = seen_dedup.get(&key)
            {
                if resident[first].is_none()
                    && host_matrices[first].is_none()
                    && spilled[first].is_none()
                    && !pending_resident.is_empty()
                {
                    pending_resident.flush_into(&self.dft, log_blowup, &mut resident);
                }
                if retain_1x {
                    if let Some(sp) = spilled_traces[first].as_ref() {
                        spilled_traces.push(Some(sp.clone()));
                        retained_traces.push(None);
                    } else if let Some(rt) = retained_traces[first].as_ref() {
                        spilled_traces.push(None);
                        retained_traces.push(Some(rt.clone()));
                    } else {
                        let trace_bytes = height
                            .saturating_mul(width)
                            .saturating_mul(size_of::<Goldilocks>());
                        if trace_bytes > (64 << 20) || trace_bytes > keep_budget {
                            let writer =
                                orig_pack.get_or_insert_with(|| SpillPackWriter::create(dir));
                            spilled_traces.push(Some(writer.append_matrix(&evals)));
                            retained_traces.push(None);
                        } else {
                            spilled_traces.push(None);
                            retained_traces.push(Some(evals.clone()));
                        }
                    }
                } else {
                    spilled_traces.push(None);
                    retained_traces.push(None);
                }
                if let Some(lde) = resident[first].as_ref() {
                    resident.push(Some(lde.clone()));
                    host_matrices.push(None);
                    spilled.push(None);
                    prehashed.push(None);
                    tier1_count += 1;
                    continue;
                } else if let Some(sp) = spilled[first].as_ref() {
                    resident.push(None);
                    host_matrices.push(None);
                    spilled.push(Some(sp.clone()));
                    prehashed.push(None);
                    tier3_count += 1;
                    continue;
                } else if let Some(hm) = host_matrices[first].as_ref() {
                    resident.push(None);
                    host_matrices.push(Some(hm.clone()));
                    spilled.push(None);
                    prehashed.push(None);
                    tier2_count += 1;
                    continue;
                }
            }
            if let Some(key) = dedup_key {
                seen_dedup.insert(key, idx);
            }

            if retain_1x {
                let trace_bytes = height
                    .saturating_mul(width)
                    .saturating_mul(size_of::<Goldilocks>());
                if trace_bytes > (64 << 20) || trace_bytes > keep_budget {
                    let writer = orig_pack.get_or_insert_with(|| SpillPackWriter::create(dir));
                    spilled_traces.push(Some(writer.append_matrix(&evals)));
                    retained_traces.push(None);
                } else {
                    spilled_traces.push(None);
                    retained_traces.push(Some(evals.clone()));
                }
            } else {
                spilled_traces.push(None);
                retained_traces.push(None);
            }

            let lde_bytes = lde_height
                .saturating_mul(width)
                .saturating_mul(size_of::<Goldilocks>());
            let trace_bytes = height
                .saturating_mul(width)
                .saturating_mul(size_of::<Goldilocks>());
            let can_use_cuda = CudaDft::supports_cuda_coset_lde(height, width, log_blowup);
            let projected_resident = resident_bytes.saturating_add(lde_bytes);

            let mut keep_resident = can_use_cuda && projected_resident <= keep_budget;
            let mut free_bytes = 0usize;
            if keep_resident {
                free_bytes = super::device_memory_info(device_id).0;
                if !pending_resident.is_empty()
                    && !pending_resident.can_defer(trace_bytes, lde_bytes, free_bytes, reserve)
                {
                    pending_resident.flush_into(&self.dft, log_blowup, &mut resident);
                    free_bytes = super::device_memory_info(device_id).0;
                }
                let plan = self.dft.lde_plan(height, width, log_blowup, shift);
                let needed = lde_bytes
                    .saturating_add(trace_bytes)
                    .saturating_add(plan.scratch_bytes())
                    .saturating_add(plan.constant_bytes())
                    .saturating_add(lde_height.saturating_mul(96))
                    .saturating_add(reserve);
                if needed > free_bytes {
                    keep_resident = false;
                }
            }

            if keep_resident {
                if pending_resident.can_defer(trace_bytes, lde_bytes, free_bytes, reserve) {
                    pending_resident.push(idx, shift, evals, trace_bytes, lde_bytes);
                    resident_bytes = projected_resident;
                    resident.push(None);
                } else {
                    let lde = self.dft.coset_lde_batch_resident(&evals, log_blowup, shift);
                    // SAFETY: `coset_lde_batch_resident` completed synchronously.
                    unsafe { lde.release_trace() };
                    resident_bytes = projected_resident;
                    resident.push(Some(lde));
                }
                host_matrices.push(None);
                spilled.push(None);
                prehashed.push(None);
                tier1_count += 1;
            } else {
                if !pending_resident.is_empty() {
                    pending_resident.flush_into(&self.dft, log_blowup, &mut resident);
                }
                if super::host_spill_headroom(device_id, lde_bytes) {
                    let leaf_spec = is_unique_so_far.then_some((leaf_domain, None));
                    let (host_mat, digests) = self
                        .dft
                        .coset_lde_to_host(&evals, log_blowup, shift, leaf_spec);
                    resident.push(None);
                    host_matrices.push(Some(host_mat));
                    spilled.push(None);
                    prehashed.push(digests);
                    tier2_count += 1;
                } else {
                    let writer = lde_pack.get_or_insert_with(|| SpillPackWriter::create(dir));
                    let leaf_spec = is_unique_so_far.then_some((leaf_domain, None));
                    let (sp, digests) = self
                        .dft
                        .coset_lde_spilled(&evals, log_blowup, shift, writer, leaf_spec);
                    resident.push(None);
                    host_matrices.push(None);
                    spilled.push(Some(sp));
                    prehashed.push(digests);
                    tier3_count += 1;
                }
            }
        }

        pending_resident.flush_into(&self.dft, log_blowup, &mut resident);

        if resident.is_empty() {
            return None;
        }
        if let Some(writer) = &mut lde_pack {
            writer.flush();
        }
        if let Some(writer) = &mut orig_pack {
            writer.flush();
        }
        let lde_s = started.elapsed().as_secs_f64();
        let merkle_started = std::time::Instant::now();
        let spilled_traces_arg = if orig_pack.is_some() {
            spilled_traces
        } else {
            Vec::new()
        };
        let out = self.mmcs.commit_cuda_mixed_spilled(
            resident,
            host_matrices,
            spilled,
            prehashed,
            retained_traces,
            spilled_traces_arg,
        );
        if super::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] streaming commit: mats={} tier1_vram={} tier2_host={} tier3_nvme={} lde={:.3}s merkle={:.3}s",
                tier1_count + tier2_count + tier3_count,
                tier1_count,
                tier2_count,
                tier3_count,
                lde_s,
                merkle_started.elapsed().as_secs_f64(),
            );
        }
        Some(out)
    }

    fn commit_batch_without_spill(
        &self,
        evaluations: Vec<(
            TwoAdicMultiplicativeCoset<Goldilocks>,
            RowMajorMatrix<Goldilocks>,
        )>,
        storage: super::recompute::LdeStorage,
    ) -> (
        MerkleCap<Goldilocks, [u8; 32]>,
        CudaMmcsData<RowMajorMatrix<Goldilocks>>,
    ) {
        use super::recompute::LdeStorage;
        let log_blowup = self.fri.log_blowup;
        let device_id = self.mmcs.cuda_device_id();
        let source_cells: usize = evaluations
            .iter()
            .map(|(_, m)| m.height().saturating_mul(m.width()))
            .sum();
        let source_bytes = source_cells.saturating_mul(size_of::<Goldilocks>());
        let lde_bytes = source_bytes
            .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
            .unwrap_or(usize::MAX);
        let max_trace_bytes = evaluations
            .iter()
            .map(|(_, m)| {
                m.height()
                    .saturating_mul(m.width())
                    .saturating_mul(size_of::<Goldilocks>())
            })
            .max()
            .unwrap_or(0);
        let max_workspace = evaluations
            .iter()
            .map(|(d, m)| {
                self.dft.coset_lde_workspace_bytes(
                    m.height(),
                    m.width(),
                    log_blowup,
                    Goldilocks::GENERATOR / d.shift(),
                )
            })
            .max()
            .unwrap_or(0);
        let (initial_free, _) = super::device_memory_info(device_id);
        let min_free = super::minimum_free_bytes();
        let max_lde_height = evaluations
            .iter()
            .map(|(_, m)| m.height() << log_blowup)
            .max()
            .unwrap_or(0);
        let exceeds_domain = evaluations
            .iter()
            .any(|(_, m)| super::recompute::lde_exceeds_ntt_domain(m.height(), log_blowup));
        if storage != LdeStorage::Recompute
            && !exceeds_domain
            && lde_bytes
                .saturating_add(max_trace_bytes)
                .saturating_add(max_workspace)
                .saturating_add(max_lde_height.saturating_mul(96))
                .saturating_add(min_free)
                <= initial_free
        {
            let batch_temp_cap = initial_free
                .saturating_sub(lde_bytes)
                .saturating_sub(max_lde_height.saturating_mul(96))
                .saturating_sub(min_free)
                .min(1usize << 30);
            let ldes = batch_resident_ldes_by_shape(
                &self.dft,
                &evaluations,
                log_blowup,
                true,
                batch_temp_cap,
                None,
            );
            return self.mmcs.commit_cuda_spillable(ldes);
        }
        if super::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] stage commit off the resident path: storage={storage:?} exceeds_domain={exceeds_domain} lde={lde_bytes} trace={max_trace_bytes} workspace={max_workspace} min_free={min_free} free={initial_free} reserved={}",
                super::reserved_device_bytes(device_id),
            );
        }
        let evaluations = match try_commit_recomputable(
            &self.dft,
            &self.mmcs,
            log_blowup,
            storage,
            evaluations,
        ) {
            Ok(committed) => return committed,
            Err(evaluations) => evaluations,
        };
        let ldes = host_coset_lde_jobs_sequential_shared(&self.dft, evaluations, log_blowup);
        self.mmcs.commit_shared_host_storage(ldes)
    }

    /// Commits keeping regenerable LDEs only as their traces, when no disk
    /// spill is configured and the storage policy regenerates at least one
    /// LDE height of the batch, reusing a retained [`super::TruncatedMerkleTree`]
    /// when present so Round 2 skips LDE construction and Merkle hashing after
    /// a fast spot check.
    pub(crate) fn try_commit_recomputable_shared_with_retained(
        &self,
        shared: Vec<SharedEvaluation>,
        retained_tree: Option<super::TruncatedMerkleTree>,
    ) -> Result<CudaCommitOutput, (Vec<SharedEvaluation>, Option<super::TruncatedMerkleTree>)> {
        let storage = self.lde_storage();
        if storage == super::recompute::LdeStorage::Stored || self.mmcs.spill_dir().is_some() {
            return Err((shared, retained_tree));
        }
        let duplicate_of = duplicate_matrices(&shared);
        let recompute_heights = recompute_lde_heights(
            &self.dft,
            self.fri.log_blowup,
            &shared,
            &duplicate_of,
            storage,
        );
        if recompute_heights.is_empty() {
            return Err((shared, retained_tree));
        }
        let started = std::time::Instant::now();
        let (ldes, recomputed) = build_recomputable_ldes(
            &self.dft,
            self.fri.log_blowup,
            shared,
            &duplicate_of,
            &recompute_heights,
        );
        let reused = retained_tree.is_some();
        let out = match retained_tree {
            Some(truncated) => self
                .mmcs
                .commit_recompute_with_retained_tree(ldes, truncated),
            None => self.mmcs.commit_recompute_storage(ldes),
        };
        if super::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] recompute-tier commit: matrices={} distinct_recomputed={recomputed} reused_tree={reused} heights={recompute_heights:?} {:.3}s",
                duplicate_of.len(),
                started.elapsed().as_secs_f64()
            );
        }
        Ok(out)
    }
}

pub(crate) type CommitEvaluation = (
    TwoAdicMultiplicativeCoset<Goldilocks>,
    RowMajorMatrix<Goldilocks>,
);

/// Commits keeping regenerable LDEs only as their traces, when no disk spill
/// is configured and `storage` regenerates at least one LDE height of the
/// batch; otherwise hands the evaluations back.
pub(crate) fn try_commit_recomputable(
    dft: &CudaDft,
    mmcs: &CudaMmcs,
    log_blowup: usize,
    storage: super::recompute::LdeStorage,
    evaluations: Vec<CommitEvaluation>,
) -> Result<CudaCommitOutput, Vec<CommitEvaluation>> {
    if storage == super::recompute::LdeStorage::Stored || mmcs.spill_dir().is_some() {
        return Err(evaluations);
    }
    let shared = evaluations
        .into_iter()
        .map(|(domain, matrix)| (domain, std::sync::Arc::new(matrix)))
        .collect();
    try_commit_shared(dft, mmcs, log_blowup, storage, shared).map_err(|shared| {
        shared
            .into_iter()
            .map(|(domain, matrix)| (domain, std::sync::Arc::unwrap_or_clone(matrix)))
            .collect()
    })
}

/// A matrix to commit that may be shared with other owners, such as the
/// circuits keeping a preprocessed table or identical circuits.
pub(crate) type SharedEvaluation = (
    TwoAdicMultiplicativeCoset<Goldilocks>,
    std::sync::Arc<RowMajorMatrix<Goldilocks>>,
);

/// [`try_commit_recomputable`] over shared matrices: regenerated LDEs keep
/// the shared traces rather than copies of them.
pub(crate) fn try_commit_shared(
    dft: &CudaDft,
    mmcs: &CudaMmcs,
    log_blowup: usize,
    storage: super::recompute::LdeStorage,
    evaluations: Vec<SharedEvaluation>,
) -> Result<CudaCommitOutput, Vec<SharedEvaluation>> {
    if storage == super::recompute::LdeStorage::Stored || mmcs.spill_dir().is_some() {
        return Err(evaluations);
    }
    let duplicate_of = duplicate_matrices(&evaluations);
    let recompute_heights =
        recompute_lde_heights(dft, log_blowup, &evaluations, &duplicate_of, storage);
    if recompute_heights.is_empty() {
        return Err(evaluations);
    }
    Ok(commit_recomputable(
        dft,
        mmcs,
        log_blowup,
        evaluations,
        &duplicate_of,
        &recompute_heights,
    ))
}

/// The LDE heights whose matrices `storage` regenerates instead of storing:
/// every height the device can regenerate under `recompute`, and under
/// `auto` the large ones when the distinct stored LDEs would crowd host
/// memory.
pub(super) fn recompute_lde_heights(
    dft: &CudaDft,
    log_blowup: usize,
    evaluations: &[SharedEvaluation],
    duplicate_of: &[Option<usize>],
    storage: super::recompute::LdeStorage,
) -> std::collections::BTreeSet<usize> {
    use super::recompute::{AUTO_MIN_RECOMPUTE_LDE_HEIGHT, LdeStorage};
    let (_, total_device_bytes) = super::device_memory_info(dft.device_id());
    let mut supported: std::collections::BTreeMap<usize, bool> = std::collections::BTreeMap::new();
    for (domain, matrix) in evaluations {
        let lde_height = matrix.height() << log_blowup;
        let shift = Goldilocks::GENERATOR / domain.shift();
        let regenerable = matrix.width() > 0
            && CudaDft::supports_cuda_coset_lde(
                matrix.height(),
                matrix.width(),
                super::recompute::max_added_bits(matrix.height(), log_blowup),
            )
            && super::recompute::RecomputeLde::panel_fits_device(
                dft,
                matrix.height(),
                log_blowup,
                shift,
                total_device_bytes / 2,
            );
        *supported.entry(lde_height).or_insert(true) &= regenerable;
    }
    // An LDE too tall for one transform exists only in row blocks.
    let exceeds_domain = |lde_height: usize| {
        super::recompute::lde_exceeds_ntt_domain(lde_height >> log_blowup, log_blowup)
    };
    let candidates = supported
        .into_iter()
        .filter(|&(lde_height, regenerable)| {
            regenerable
                && (storage == LdeStorage::Recompute
                    || lde_height >= AUTO_MIN_RECOMPUTE_LDE_HEIGHT
                    || exceeds_domain(lde_height))
        })
        .map(|(lde_height, _)| lde_height)
        .collect::<std::collections::BTreeSet<_>>();
    if storage == LdeStorage::Auto && !candidates.iter().any(|&height| exceeds_domain(height)) {
        let distinct_lde_bytes: usize = evaluations
            .iter()
            .zip(duplicate_of)
            .filter(|(_, duplicate)| duplicate.is_none())
            .map(|((_, matrix), _)| {
                (matrix.height() << log_blowup)
                    .saturating_mul(matrix.width())
                    .saturating_mul(size_of::<Goldilocks>())
            })
            .sum();
        if !super::recompute::auto_prefers_recompute(distinct_lde_bytes) {
            return std::collections::BTreeSet::new();
        }
    }
    candidates
}

/// Builds [`CommittedLde`] entries keeping the LDEs of `recompute_heights` as
/// regenerable traces and every other LDE in host memory, sharing one trace or
/// LDE among identical matrices.
pub(super) fn build_recomputable_ldes(
    dft: &CudaDft,
    log_blowup: usize,
    evaluations: Vec<SharedEvaluation>,
    duplicate_of: &[Option<usize>],
    recompute_heights: &std::collections::BTreeSet<usize>,
) -> (Vec<super::recompute::CommittedLde>, usize) {
    use super::recompute::{CommittedLde, RecomputeLde};
    let mut ldes: Vec<CommittedLde> = Vec::with_capacity(evaluations.len());
    let mut recomputed = 0usize;
    for ((domain, matrix), duplicate) in evaluations.into_iter().zip(duplicate_of) {
        if let Some(first) = *duplicate {
            ldes.push(match &ldes[first] {
                CommittedLde::Stored(lde) => CommittedLde::Stored(std::sync::Arc::clone(lde)),
                CommittedLde::Recompute(source) => CommittedLde::Recompute(source.clone()),
            });
            continue;
        }
        let shift = Goldilocks::GENERATOR / domain.shift();
        if recompute_heights.contains(&(matrix.height() << log_blowup)) {
            recomputed += 1;
            ldes.push(CommittedLde::Recompute(RecomputeLde::new(
                dft.clone(),
                matrix,
                shift,
                log_blowup,
            )));
        } else {
            let lde = dft
                .try_coset_lde_batch_host(&matrix, log_blowup, shift)
                .unwrap_or_else(|| dft.coset_lde_to_host(&matrix, log_blowup, shift, None).0);
            ldes.push(CommittedLde::Stored(std::sync::Arc::new(lde)));
        }
    }
    (ldes, recomputed)
}

/// Commits keeping the LDEs of `recompute_heights` as regenerable traces and
/// every other LDE in host memory, sharing one trace or LDE among identical
/// matrices.
fn commit_recomputable(
    dft: &CudaDft,
    mmcs: &CudaMmcs,
    log_blowup: usize,
    evaluations: Vec<SharedEvaluation>,
    duplicate_of: &[Option<usize>],
    recompute_heights: &std::collections::BTreeSet<usize>,
) -> CudaCommitOutput {
    let started = std::time::Instant::now();
    let (ldes, recomputed) = build_recomputable_ldes(
        dft,
        log_blowup,
        evaluations,
        duplicate_of,
        recompute_heights,
    );
    let out = mmcs.commit_recompute_storage(ldes);
    if super::memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] recompute-tier commit: matrices={} distinct_recomputed={recomputed} heights={recompute_heights:?} {:.3}s",
            duplicate_of.len(),
            started.elapsed().as_secs_f64()
        );
    }
    out
}

/// Fast content sample for [`duplicate_matrices`]: only matrices matching both
/// shape and edge/interior sample words pay for a full BLAKE3 content digest.
fn matrix_sample_key(matrix: &RowMajorMatrix<Goldilocks>) -> [u64; 16] {
    let vals = &matrix.values;
    let n = vals.len();
    let mut key = [0u64; 16];
    if n == 0 {
        return key;
    }
    for (slot, &idx) in key.iter_mut().zip(&[
        0,
        1.min(n - 1),
        2.min(n - 1),
        3.min(n - 1),
        n / 8,
        n / 4,
        (3 * n) / 8,
        n / 2,
        (5 * n) / 8,
        (3 * n) / 4,
        (7 * n) / 8,
        n.saturating_sub(5),
        n.saturating_sub(4),
        n.saturating_sub(3),
        n.saturating_sub(2),
        n - 1,
    ]) {
        *slot = vals[idx].as_canonical_u64();
    }
    key
}

/// For each matrix, the first earlier matrix with identical values and LDE
/// shift, whose LDE it can share.
pub(super) fn duplicate_matrices(evaluations: &[SharedEvaluation]) -> Vec<Option<usize>> {
    let key = |(domain, matrix): &SharedEvaluation| {
        (
            (Goldilocks::GENERATOR / domain.shift()).as_canonical_u64(),
            matrix.height(),
            matrix.width(),
            matrix_sample_key(matrix),
        )
    };
    let mut sample_counts: std::collections::HashMap<(u64, usize, usize, [u64; 16]), usize> =
        std::collections::HashMap::new();
    for item in evaluations {
        *sample_counts.entry(key(item)).or_insert(0) += 1;
    }
    type SampleShape = (u64, usize, usize, [u64; 16]);
    let mut seen: Vec<(SampleShape, [u8; 32], usize)> = Vec::new();
    evaluations
        .iter()
        .enumerate()
        .map(|(index, item)| {
            let shape = key(item);
            if sample_counts[&shape] < 2 {
                return None;
            }
            if let Some(&(_, _, first)) = seen.iter().find(|(candidate, _, first)| {
                *candidate == shape && std::sync::Arc::ptr_eq(&evaluations[*first].1, &item.1)
            }) {
                return Some(first);
            }
            let digest = crate::system::matrix_content_digest(&*item.1);
            if let Some(&(_, _, first)) = seen.iter().find(|(candidate, candidate_digest, _)| {
                *candidate == shape && *candidate_digest == digest
            }) {
                return Some(first);
            }
            seen.push((shape, digest, index));
            None
        })
        .collect()
}

/// The Prover Data associated to a commitment to a collection of matrices
/// and a list of points to open each matrix at.
pub type ProverDataWithOpeningPoints<'a, EF, ProverData> = (
    // The matrices and auxiliary prover data
    &'a ProverData,
    // for each matrix,
    Vec<
        // points to open
        Vec<EF>,
    >,
);

/// A joint commitment to a collection of matrices and their opening at
/// a collection of points.
pub type CommitmentWithOpeningPoints<Challenge, Commitment, Domain> = (
    Commitment,
    // For each matrix in the commitment:
    Vec<(
        // The domain of the matrix
        Domain,
        // A vector of (point, claimed_evaluation) pairs
        Vec<(Challenge, Vec<Challenge>)>,
    )>,
);

impl<Val, Dft, InputMmcs, FriMmcs, Challenge, Challenger> Pcs<Challenge, Challenger>
    for CudaTwoAdicFriPcs<Val, Dft, InputMmcs, FriMmcs>
where
    Val: TwoAdicField + PrimeField64,
    Dft: TwoAdicSubgroupDft<Val> + CudaPcsDft<Val> + Sync,
    InputMmcs: CapValidatingMmcs<Val, MultiProof: Sync, Error: Sync> + CudaCommitMmcs<Val>,
    FriMmcs: CapValidatingMmcs<Challenge> + CudaFriMmcs<Val, Challenge>,
    Challenge: ExtensionField<Val>,
    Challenger:
        FieldChallenger<Val> + CanObserve<FriMmcs::Commitment> + GrindingChallenger<Witness = Val>,
{
    type Domain = TwoAdicMultiplicativeCoset<Val>;
    type Commitment = InputMmcs::Commitment;
    type ProverData = InputMmcs::ProverData<RowMajorMatrix<Val>>;
    type EvaluationsOnDomain<'a> = BitReversedMatrixView<RowMajorMatrixCow<'a, Val>>;
    type Proof = FriProof<Challenge, FriMmcs, Val, Vec<BatchMultiOpening<Val, InputMmcs>>>;
    type Error = FriError<FriMmcs::Error, InputMmcs::Error>;
    const ZK: bool = false;

    /// Get the unique subgroup `H` of size `|H| = degree`.
    ///
    /// # Panics:
    /// This function will panic if `degree` is not a power of 2 or `degree > (1 << Val::TWO_ADICITY)`.
    fn natural_domain_for_degree(&self, degree: usize) -> Self::Domain {
        TwoAdicMultiplicativeCoset::new(Val::ONE, log2_strict_usize(degree)).unwrap()
    }

    fn log_max_lde_height(&self) -> usize {
        Val::TWO_ADICITY
    }

    /// Commit to a collection of evaluation matrices.
    ///
    /// Each element of `evaluations` contains a coset `shift * H` and a matrix `mat` with `mat.height() = |H|`.
    /// Interpreting each column of `mat` as the evaluations of a polynomial `p_i(x)` over `shift * H`,
    /// this computes the evaluations of `p_i` over `gK` where `g` is the chosen generator of the multiplicative group
    /// of `Val` and `K` is the unique subgroup of order `|H| << self.fri.log_blowup`.
    ///
    /// This then outputs a Merkle commitment to these evaluations.
    fn commit(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
    ) -> (Self::Commitment, Self::ProverData) {
        let evaluations: Vec<_> = evaluations.into_iter().collect();
        let mut seen_dedup: std::collections::HashMap<(usize, usize, u64, [u8; 32]), usize> =
            std::collections::HashMap::new();
        let mut canonical: Vec<Option<usize>> = Vec::with_capacity(evaluations.len());
        for (idx, (domain, matrix)) in evaluations.iter().enumerate() {
            let shift = Val::GENERATOR / domain.shift();
            if let Some(key) = super::dedup_matrix_key(shift, matrix) {
                if let Some(&first) = seen_dedup.get(&key) {
                    canonical.push(Some(first));
                } else {
                    seen_dedup.insert(key, idx);
                    canonical.push(None);
                }
            } else {
                canonical.push(None);
            }
        }
        let has_duplicates = canonical.iter().any(Option::is_some);
        let source_cells = evaluations
            .iter()
            .enumerate()
            .filter(|(i, _)| canonical[*i].is_none())
            .map(|(_, (_, matrix))| matrix.height() * matrix.width())
            .sum::<usize>();
        let dft = &self.dft;
        let log_blowup = self.fri.log_blowup;
        let transform_workspaces: Vec<_> = evaluations
            .iter()
            .enumerate()
            .map(|(i, (domain, matrix))| {
                if canonical[i].is_some() {
                    return 0;
                }
                dft.coset_lde_workspace_bytes(
                    matrix.height(),
                    matrix.width(),
                    log_blowup,
                    Val::GENERATOR / domain.shift(),
                )
            })
            .collect();
        let max_transform_workspace = transform_workspaces.iter().copied().max().unwrap_or(0);
        let (initial_free, total_bytes) =
            crate::cuda::device_memory_info(self.mmcs.cuda_device_id());
        let minimum_free = crate::cuda::minimum_free_bytes();
        let source_bytes = source_cells.saturating_mul(size_of::<Val>());
        let lde_bytes = source_bytes
            .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
            .unwrap_or(usize::MAX);
        let release_traces_during_construction = source_bytes
            .saturating_add(lde_bytes)
            .saturating_add(minimum_free)
            .saturating_add(max_transform_workspace)
            > initial_free;
        // An LDE uploads its whole trace beside its values, and a trace
        // released after construction is still resident while its own LDE
        // runs, so the all-device path always needs the largest trace.
        let max_trace_bytes = evaluations
            .iter()
            .map(|(_, matrix)| {
                matrix
                    .height()
                    .saturating_mul(matrix.width())
                    .saturating_mul(size_of::<Val>())
            })
            .max()
            .unwrap_or(0);
        let max_lde_height_all = evaluations
            .iter()
            .map(|(_, matrix)| matrix.height() << log_blowup)
            .max()
            .unwrap_or(0);
        if let Some(dir) = self.mmcs.spill_dir() {
            let reserve = minimum_free.saturating_add(128 << 20);
            let round_resident_budget = initial_free
                .saturating_sub(reserve)
                .checked_div(4)
                .unwrap_or(0)
                .min(total_bytes / 6);
            if lde_bytes
                .saturating_add(max_trace_bytes)
                .saturating_add(max_transform_workspace)
                .saturating_add(max_lde_height_all.saturating_mul(96))
                .saturating_add(reserve)
                > initial_free
                || lde_bytes > round_resident_budget
            {
                let mut pack = SpillPackWriter::create(dir);
                let mut height_counts = std::collections::HashMap::<usize, usize>::new();
                for (_, matrix) in &evaluations {
                    *height_counts
                        .entry(matrix.height() << log_blowup)
                        .or_insert(0) += 1;
                }
                let leaf_domain = self.mmcs.leaf_domain();
                let mut spilled = Vec::with_capacity(evaluations.len());
                let mut prehashed = Vec::with_capacity(evaluations.len());
                for (domain, matrix) in evaluations {
                    assert_eq!(domain.size(), matrix.height());
                    let shift = Val::GENERATOR / domain.shift();
                    let lde_height = matrix.height() << log_blowup;
                    let leaf_spec =
                        (height_counts[&lde_height] == 1).then_some((leaf_domain, None));
                    let (sp, digests) =
                        dft.coset_lde_spilled(&matrix, log_blowup, shift, &mut pack, leaf_spec);
                    spilled.push(Some(sp));
                    prehashed.push(digests);
                }
                pack.flush();
                let count = spilled.len();
                return self.mmcs.commit_cuda_mixed_spilled(
                    (0..count).map(|_| None).collect(),
                    (0..count).map(|_| None).collect(),
                    spilled,
                    prehashed,
                    (0..count).map(|_| None).collect(),
                    Vec::new(),
                );
            }
        }
        let fits_device = lde_bytes
            .saturating_add(max_trace_bytes)
            .saturating_add(minimum_free)
            .saturating_add(max_transform_workspace)
            <= initial_free;
        let exceeds_domain = evaluations.iter().any(|(_, matrix)| {
            super::recompute::lde_exceeds_ntt_domain(matrix.height(), log_blowup)
        });
        let evaluations = match self.lde_storage() {
            super::recompute::LdeStorage::Recompute => {
                match self.mmcs.try_commit_recomputable(
                    &self.dft,
                    log_blowup,
                    super::recompute::LdeStorage::Recompute,
                    evaluations,
                ) {
                    Ok(committed) => return committed,
                    Err(evaluations) => evaluations,
                }
            }
            super::recompute::LdeStorage::Auto if !fits_device || exceeds_domain => {
                match self.mmcs.try_commit_recomputable(
                    &self.dft,
                    log_blowup,
                    super::recompute::LdeStorage::Auto,
                    evaluations,
                ) {
                    Ok(committed) => return committed,
                    Err(evaluations) => evaluations,
                }
            }
            _ => evaluations,
        };
        if !fits_device {
            let max_lde_height = evaluations
                .iter()
                .map(|(_, matrix)| matrix.height() << log_blowup)
                .max()
                .unwrap();
            // A hybrid tree stores all binary digest layers plus one injected
            // digest frontier. Reserve these explicitly before assigning any
            // LDE height group to device memory.
            let tree_workspace_bytes = max_lde_height.saturating_mul(96);
            let gpu_lde_budget = initial_free
                .saturating_sub(minimum_free)
                .saturating_sub(tree_workspace_bytes)
                .saturating_sub(max_transform_workspace);
            let matrix_resources = evaluations
                .iter()
                .map(|(_, matrix)| {
                    let lde_cells = (matrix.height() * matrix.width()) << log_blowup;
                    let bytes = lde_cells.saturating_mul(size_of::<Val>());
                    let work = u128::try_from(lde_cells).expect("LDE cells exceed u128")
                        * (u128::from(matrix.height().trailing_zeros())
                            + u128::try_from(log_blowup).expect("log blowup exceeds u128")
                            + 1);
                    (bytes, work)
                })
                .collect_vec();
            let total_work = matrix_resources.iter().map(|(_, work)| *work).sum::<u128>();
            let mut height_groups = std::collections::BTreeMap::<usize, (usize, u128)>::new();
            let mut height_indices = std::collections::BTreeMap::<usize, Vec<usize>>::new();
            for (index, ((_, matrix), &(bytes, work))) in
                evaluations.iter().zip(&matrix_resources).enumerate()
            {
                let group = height_groups.entry(matrix.height()).or_default();
                group.0 = group.0.saturating_add(bytes);
                group.1 = group.1.saturating_add(work);
                height_indices
                    .entry(matrix.height())
                    .or_default()
                    .push(index);
            }
            // Split allocatable device capacity between persistent LDEs and
            // later phase workspace. This prevents stage one from filling VRAM
            // with values which lookup immediately has to copy back and evict.
            // Height groups wider than the device leaf kernel can hash are
            // neither durable nor transient: their LDEs and digests come
            // from the host, whatever the memory budget says.
            let wide_heights =
                super::mmcs::host_hashed_heights(evaluations.iter().map(|(_, matrix)| {
                    p3_matrix::Dimensions {
                        width: matrix.width(),
                        height: matrix.height(),
                    }
                }));
            for height in &wide_heights {
                height_groups.remove(height);
            }
            let durable_budget = gpu_lde_budget / 2;
            // A Merkle leaf combines every matrix at a given height. Keeping
            // height groups intact avoids streaming the CPU half of a split
            // group across PCIe merely to hash it beside resident matrices.
            // Matrix-level hybrid hashing remains available to later stages,
            // where the output partition is intrinsic rather than introduced
            // by this scheduler.
            let grouped_resources = height_groups.values().copied().collect_vec();
            let (selected_groups, durable_bytes, durable_work) =
                select_gpu_items(&grouped_resources, durable_budget, durable_budget);
            let durable_heights = height_groups
                .keys()
                .zip(selected_groups)
                .filter_map(|(&height, selected)| selected.then_some(height))
                .collect::<std::collections::BTreeSet<_>>();
            let durable_matrices = evaluations
                .iter()
                .map(|(_, matrix)| durable_heights.contains(&matrix.height()))
                .collect_vec();
            // A group too large to retain can still borrow the otherwise-idle
            // GPU lane during commitment. Its selected matrices are transformed
            // temporarily for hashing, then recomputed by the CPU for durable
            // host storage while CUDA moves on to the retained groups.
            let transient_reserve = max_lde_height
                .saturating_mul(32)
                .saturating_add(64 << 20)
                .saturating_add(max_transform_workspace);
            let select_transient_plan = |transient_budget| {
                height_indices
                    .iter()
                    .filter(|(height, _)| {
                        !durable_heights.contains(height) && !wide_heights.contains(height)
                    })
                    .filter_map(|(&height, indices)| {
                        let resources = indices
                            .iter()
                            .map(|&index| {
                                let (lde_bytes, work) = matrix_resources[index];
                                let trace_bytes = lde_bytes >> log_blowup;
                                (lde_bytes.saturating_add(trace_bytes), work)
                            })
                            .collect_vec();
                        let (selected, bytes, work) =
                            select_gpu_items(&resources, transient_budget, transient_budget);
                        let selected = indices
                            .iter()
                            .zip(selected)
                            .filter_map(|(&index, selected)| selected.then_some(index))
                            .collect_vec();
                        (!selected.is_empty()).then_some((height, selected, bytes, work))
                    })
                    .max_by_key(|(_, _, _, work)| *work)
            };

            // The CUDA constant cache is persistent and populated lazily. A
            // free-memory snapshot taken before preparing the selected DFTs
            // therefore overstates the capacity available to their LDEs. Keep
            // replanning until every constant required by the resulting plan
            // is resident and reflected in the memory snapshot. This is most
            // visible on very wide outer proofs, where a stale snapshot can
            // otherwise leave no room for the Merkle digest frontier.
            let mut transient_budget = initial_free.saturating_sub(transient_reserve);
            let mut transient_plan = select_transient_plan(transient_budget);
            let mut prepared_constants = std::collections::BTreeSet::new();
            loop {
                let transient_indices: std::collections::BTreeSet<usize> = transient_plan
                    .as_ref()
                    .map(|(_, indices, _, _)| indices.iter().copied().collect())
                    .unwrap_or_default();
                for (index, (domain, evals)) in evaluations.iter().enumerate() {
                    if !durable_matrices[index] && !transient_indices.contains(&index) {
                        continue;
                    }
                    let shift = Val::GENERATOR / domain.shift();
                    if prepared_constants.insert((evals.height(), shift.as_canonical_u64())) {
                        dft.prepare_coset_lde_constants(evals.height(), log_blowup, shift);
                    }
                }
                let (prepared_free, _) =
                    crate::cuda::device_memory_info(self.mmcs.cuda_device_id());
                transient_budget = prepared_free.saturating_sub(transient_reserve);
                let prepared_plan = select_transient_plan(transient_budget);
                if prepared_plan == transient_plan {
                    break;
                }
                transient_plan = prepared_plan;
            }
            let transient_height = transient_plan.as_ref().map(|(height, _, _, _)| *height);
            let transient_matrices: std::collections::BTreeSet<usize> = transient_plan
                .as_ref()
                .map(|(_, indices, _, _)| indices.iter().copied().collect())
                .unwrap_or_default();
            let durable_count = durable_matrices
                .iter()
                .filter(|&&selected| selected)
                .count();
            if crate::cuda::memory_diagnostics_enabled() {
                let gpu_percent = durable_work
                    .saturating_mul(100)
                    .checked_div(total_work)
                    .unwrap_or(0);
                eprintln!(
                    "[multi-stark/cuda] stage1 placement: durable={durable_count}/{} heights={}/{} gpu_work={durable_work}/{total_work} ({gpu_percent}%) durable_bytes={durable_bytes}/{durable_budget} device_budget={gpu_lde_budget}",
                    evaluations.len(),
                    durable_heights.len(),
                    height_groups.len(),
                );
                if let Some((height, indices, bytes, work)) = &transient_plan {
                    eprintln!(
                        "[multi-stark/cuda] stage1 transient group: height={height} matrices={indices:?} footprint={bytes}/{transient_budget} work={work}"
                    );
                }
                for (index, ((_, matrix), &(bytes, work))) in
                    evaluations.iter().zip(&matrix_resources).enumerate()
                {
                    if !durable_matrices[index] {
                        eprintln!(
                            "[multi-stark/cuda] stage1 host matrix {index}: height={} width={} lde_bytes={bytes} work={work}",
                            matrix.height(),
                            matrix.width(),
                        );
                    }
                }
            }
            if durable_count != 0 {
                let matrix_count = evaluations.len();
                let mut durable_jobs = Vec::with_capacity(durable_count);
                let mut transient_jobs = Vec::new();
                let mut transient_aux_jobs = Vec::new();
                let mut remaining_cpu_jobs = Vec::new();
                for (index, evaluation) in evaluations.into_iter().enumerate() {
                    if durable_matrices[index] {
                        durable_jobs.push((index, evaluation));
                    } else if transient_matrices.contains(&index) {
                        transient_jobs.push((index, evaluation));
                    } else if transient_height == Some(evaluation.1.height()) {
                        transient_aux_jobs.push((index, evaluation));
                    } else {
                        remaining_cpu_jobs.push((index, evaluation));
                    }
                }
                // Compute host-bound LDEs sequentially on GPU (1-shot or
                // column-panel streamed) and copy transient device LDEs back
                // to host directly instead of recomputing them with parallel
                // CPU NTT workers.
                let host_started = std::time::Instant::now();
                let mut host_matrices = (0..matrix_count).map(|_| None).collect_vec();
                for (index, (domain, evals)) in transient_aux_jobs {
                    let shift = Val::GENERATOR / domain.shift();
                    let lde = dft
                        .try_coset_lde_batch_host(&evals, log_blowup, shift)
                        .unwrap_or_else(|| {
                            dft.coset_lde_to_host(&evals, log_blowup, shift, None).0
                        });
                    host_matrices[index] = Some(lde);
                }

                let transient_started = std::time::Instant::now();
                let transient_results = if transient_jobs.is_empty() {
                    Vec::new()
                } else {
                    let transient_output_bytes: usize = transient_jobs
                        .iter()
                        .map(|(_, (_, evals))| {
                            (evals.height() << log_blowup)
                                .saturating_add(evals.height())
                                .saturating_mul(evals.width())
                                .saturating_mul(size_of::<Val>())
                        })
                        .sum();
                    let (free_now, _) = crate::cuda::device_memory_info(self.mmcs.cuda_device_id());
                    let transient_temp_cap = free_now
                        .saturating_sub(transient_output_bytes)
                        .saturating_sub(minimum_free)
                        .min(1usize << 30);
                    let refs: Vec<_> = transient_jobs
                        .iter()
                        .map(|(_, (domain, evals))| (*domain, evals))
                        .collect();
                    let ldes = batch_resident_ldes_by_shape_refs(
                        dft,
                        &refs,
                        log_blowup,
                        true,
                        transient_temp_cap,
                        None,
                    );
                    transient_jobs
                        .into_iter()
                        .zip(ldes)
                        .map(|((index, _), lde)| (index, lde))
                        .collect_vec()
                };
                if crate::cuda::memory_diagnostics_enabled() && !transient_results.is_empty() {
                    eprintln!(
                        "[multi-stark/cuda] stage1 transient GPU LDE: {:.3}s",
                        transient_started.elapsed().as_secs_f64()
                    );
                }

                let mut transient_ldes = (0..matrix_count).map(|_| None).collect_vec();
                for (index, lde) in transient_results {
                    transient_ldes[index] = Some(lde);
                }
                let mut host_digest_groups = Vec::new();
                let mut prehashed_heights = std::collections::BTreeSet::new();
                if let Some(height) = transient_height {
                    let indices = &height_indices[&height];
                    let resident_refs = indices
                        .iter()
                        .map(|&index| transient_ldes[index].as_ref())
                        .collect_vec();
                    let host_refs = indices
                        .iter()
                        .map(|&index| {
                            transient_ldes[index]
                                .is_none()
                                .then(|| host_matrices[index].as_ref().unwrap())
                        })
                        .collect_vec();
                    let hash_started = std::time::Instant::now();
                    let digests = self
                        .mmcs
                        .hash_cuda_hybrid_height_group(&resident_refs, &host_refs);
                    let lde_height = height << log_blowup;
                    prehashed_heights.insert(lde_height);
                    host_digest_groups.push((lde_height, digests));
                    if crate::cuda::memory_diagnostics_enabled() {
                        eprintln!(
                            "[multi-stark/cuda] stage1 transient group hash: {:.3}s",
                            hash_started.elapsed().as_secs_f64()
                        );
                    }
                }
                // Copy each transient device LDE to host and release its VRAM
                // before admitting remaining host-bound and durable matrices.
                let copy_started = std::time::Instant::now();
                let mut copied_transient = 0usize;
                for (index, slot) in transient_ldes.into_iter().enumerate() {
                    if let Some(lde) = slot {
                        host_matrices[index] = Some(dft.lde_to_host(&lde));
                        copied_transient += 1;
                        drop(lde);
                    }
                }
                if crate::cuda::memory_diagnostics_enabled() && copied_transient > 0 {
                    eprintln!(
                        "[multi-stark/cuda] stage1 transient D2H copy: {copied_transient} matrices in {:.3}s",
                        copy_started.elapsed().as_secs_f64()
                    );
                }

                for (index, (domain, evals)) in remaining_cpu_jobs {
                    let shift = Val::GENERATOR / domain.shift();
                    let lde = dft
                        .try_coset_lde_batch_host(&evals, log_blowup, shift)
                        .unwrap_or_else(|| {
                            dft.coset_lde_to_host(&evals, log_blowup, shift, None).0
                        });
                    host_matrices[index] = Some(lde);
                }
                if crate::cuda::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] stage1 host LDE: {:.3}s",
                        host_started.elapsed().as_secs_f64()
                    );
                }

                let durable_started = std::time::Instant::now();
                let durable_results = {
                    let durable_total_bytes: usize = durable_jobs
                        .iter()
                        .map(|(_, (_, evals))| {
                            (evals.height() << log_blowup)
                                .saturating_add(evals.height())
                                .saturating_mul(evals.width())
                                .saturating_mul(size_of::<Val>())
                        })
                        .sum();
                    let (free_now, _) = crate::cuda::device_memory_info(self.mmcs.cuda_device_id());
                    let durable_temp_cap = free_now
                        .saturating_sub(durable_total_bytes)
                        .saturating_sub(minimum_free)
                        .min(1usize << 30);
                    let refs: Vec<_> = durable_jobs
                        .iter()
                        .map(|(_, (domain, evals))| (*domain, evals))
                        .collect();
                    let ldes = batch_resident_ldes_by_shape_refs(
                        dft,
                        &refs,
                        log_blowup,
                        false,
                        durable_temp_cap,
                        None,
                    );
                    durable_jobs
                        .into_iter()
                        .zip(ldes)
                        .map(|((index, (_, evals)), lde)| (index, lde, evals))
                        .collect_vec()
                };
                if crate::cuda::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] stage1 durable GPU LDE: {:.3}s",
                        durable_started.elapsed().as_secs_f64()
                    );
                }
                let deferred_matrices = (0..matrix_count).map(|_| None).collect_vec();

                let mut resident = (0..matrix_count).map(|_| None).collect_vec();
                let mut retained_traces = (0..matrix_count).map(|_| None).collect_vec();
                for (index, lde, trace) in durable_results {
                    resident[index] = Some(lde);
                    retained_traces[index] = Some(trace);
                }
                let digest_started = std::time::Instant::now();
                let deferred_dimensions = deferred_matrices
                    .iter()
                    .map(|matrix| matrix.as_ref().map(|(dimensions, _)| *dimensions))
                    .collect_vec();
                host_digest_groups.extend(hash_host_only_height_groups(
                    &host_matrices,
                    &resident.iter().map(Option::as_ref).collect::<Vec<_>>(),
                    &deferred_dimensions,
                    &prehashed_heights,
                    self.mmcs.leaf_domain(),
                ));
                if crate::cuda::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] stage1 partitioned host digests: {:.3}s",
                        digest_started.elapsed().as_secs_f64()
                    );
                }
                let tree_started = std::time::Instant::now();
                let committed = self.mmcs.commit_cuda_hybrid(
                    resident,
                    host_matrices,
                    deferred_matrices,
                    retained_traces,
                    host_digest_groups,
                );
                if crate::cuda::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] stage1 hybrid tree: {:.3}s",
                        tree_started.elapsed().as_secs_f64()
                    );
                }
                return committed;
            }
            let ldes = tracing::info_span!("cuda/host_lde_fallback")
                .in_scope(|| host_coset_lde_jobs_sequential_shared(dft, evaluations, log_blowup));
            return tracing::info_span!("cuda/cpu_mmcs_fallback")
                .in_scope(|| self.mmcs.commit_shared_host_storage(ldes));
        }
        if source_cells >= 10_000_000 {
            for (domain, evals) in &evaluations {
                dft.prepare_coset_lde_constants(
                    evals.height(),
                    log_blowup,
                    Val::GENERATOR / domain.shift(),
                );
            }
        }
        let workspace_budget = if release_traces_during_construction {
            initial_free
                .saturating_sub(lde_bytes)
                .saturating_sub(minimum_free)
        } else {
            initial_free
                .saturating_sub(source_bytes)
                .saturating_sub(lde_bytes)
                .saturating_sub(minimum_free)
        };
        let wave_size = if release_traces_during_construction {
            1
        } else {
            (workspace_budget / max_transform_workspace.max(1)).clamp(1, super::MAX_CONCURRENT_LDES)
        };
        for (domain, evals) in &evaluations {
            assert_eq!(domain.size(), evals.height());
        }
        // Group same-(height, shift) matrices into batched GPU NTT/LDE calls,
        // avoiding hundreds of serial per-matrix launches and sync barriers.
        // Duplicate identical matrices share a single Arc-backed CudaLde.
        let parallel_waves = (source_cells >= 10_000_000).then_some(wave_size);
        let ldes = if !has_duplicates {
            batch_resident_ldes_by_shape(
                dft,
                &evaluations,
                log_blowup,
                release_traces_during_construction,
                workspace_budget,
                parallel_waves,
            )
        } else {
            let unique_indices: Vec<usize> = (0..evaluations.len())
                .filter(|&i| canonical[i].is_none())
                .collect();
            let unique_refs: Vec<(Self::Domain, &RowMajorMatrix<Val>)> = unique_indices
                .iter()
                .map(|&i| (evaluations[i].0, &evaluations[i].1))
                .collect();
            let unique_ldes = batch_resident_ldes_by_shape_refs(
                dft,
                &unique_refs,
                log_blowup,
                release_traces_during_construction,
                workspace_budget,
                parallel_waves,
            );
            let mut slot_by_orig: Vec<Option<usize>> = vec![None; evaluations.len()];
            for (pos, &orig_idx) in unique_indices.iter().enumerate() {
                slot_by_orig[orig_idx] = Some(pos);
            }
            (0..evaluations.len())
                .map(|i| {
                    let src = canonical[i].unwrap_or(i);
                    unique_ldes[slot_by_orig[src].expect("missing unique LDE slot")].clone()
                })
                .collect()
        };
        // Preserve enough device headroom for lookup, quotient, and FRI
        // allocations. Spill the largest retained traces first, deriving the
        // policy from this device rather than a 96-GiB development machine.
        let (free_bytes, total_bytes) = crate::cuda::device_memory_info(self.mmcs.cuda_device_id());
        // A free-memory snapshot immediately after commitment construction is
        // not enough: lookup construction temporarily needs buffers
        // proportional to the original trace.  Proactively spill large traces
        // only when this commitment is a large fraction of VRAM and remaining
        // free headroom is genuinely tight (< 1/3 of VRAM). The old
        // `total_bytes / 12` (8.55 GB on 96 GiB) threshold tripped at >=1.57B
        // cells with 52–64 GB still free, forcing `lookup_graph_lde_impl` to
        // stream 1× traces over PCIe (a 6.1× lookup regression).
        let proactive_spill = source_bytes >= total_bytes / 4 && free_bytes < total_bytes / 3;
        let large_matrix = total_bytes / 120;
        let mut projected_free = free_bytes;
        let mut by_size = evaluations
            .iter()
            .enumerate()
            .filter(|(index, _)| canonical[*index].is_none())
            .map(|(index, (_, matrix))| {
                (
                    index,
                    matrix
                        .height()
                        .saturating_mul(matrix.width())
                        .saturating_mul(size_of::<Val>()),
                )
            })
            .collect_vec();
        by_size.sort_unstable_by_key(|&(_, bytes)| core::cmp::Reverse(bytes));
        let mut spilled = release_traces_during_construction;
        for (index, bytes) in by_size {
            if release_traces_during_construction {
                continue;
            }
            let needs_headroom = projected_free < minimum_free;
            let crowds_later_stages =
                proactive_spill && projected_free < total_bytes / 3 && bytes >= large_matrix;
            if !needs_headroom && !crowds_later_stages {
                break;
            }
            // SAFETY: construction and commitment are synchronous; no CUDA
            // operation can observe this trace while it is released.
            unsafe { ldes[index].release_trace() };
            projected_free = projected_free.saturating_add(bytes);
            spilled = true;
        }
        // Commit to the bit-reversed LDEs. Once host traces have been retained
        // or disk spilling is enabled, keep the LDEs individually spillable so
        // later quotient and FRI admission can evict resident LDEs to NVMe/host.
        let (commitment, mut data) = if spilled || self.mmcs.spill_dir().is_some() {
            self.mmcs.commit_cuda_spillable(ldes)
        } else {
            self.mmcs.commit_cuda_resident(ldes)
        };
        if spilled {
            self.mmcs.retain_matrices(
                &mut data,
                evaluations.into_iter().map(|(_, matrix)| matrix).collect(),
            );
        }
        (commitment, data)
    }

    fn get_quotient_ldes(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
        _num_chunks: usize,
    ) -> Vec<RowMajorMatrix<Val>> {
        evaluations
            .into_iter()
            .map(|(domain, evals)| {
                assert_eq!(domain.size(), evals.height());
                // coset_lde_batch converts from evaluations over `xH` to evaluations over `shift * x * K`.
                // Hence, letting `shift = g/x` the output will be evaluations over `gK` as desired.
                // When `x = g`, we could just use the standard LDE but currently this doesn't seem
                // to give a meaningful performance boost.
                let shift = Val::GENERATOR / domain.shift();
                // Compute the LDE with blowup factor fri.log_blowup.
                // We bit reverse as this is required by our implementation of the FRI protocol.
                self.dft
                    .coset_lde_batch(evals, self.fri.log_blowup, shift)
                    .bit_reverse_rows()
                    .to_row_major_matrix()
            })
            .collect()
    }

    fn commit_ldes(&self, ldes: Vec<RowMajorMatrix<Val>>) -> (Self::Commitment, Self::ProverData) {
        let min_height = 1 << self.fri.log_blowup;
        for lde in &ldes {
            assert!(
                lde.height() >= min_height,
                "committed LDE height {} is smaller than the blowup factor {min_height}",
                lde.height()
            );
        }
        self.mmcs.commit_cuda_storage(ldes)
    }

    /// Given the evaluations on a domain `gH`, return the evaluations on a different domain `g'K`.
    ///
    /// Arguments:
    /// - `prover_data`: The prover data containing all committed evaluation matrices.
    /// - `idx`: The index of the matrix containing the evaluations we want. These evaluations
    ///   are assumed to be over the coset `gH` where `g = Val::GENERATOR`.
    /// - `domain`: The domain `g'K` on which to get evaluations on.
    ///
    /// When `g' = g` (i.e. `Val::GENERATOR`) and `K` is a subgroup of `H`, this is a simple
    /// truncation of the bit-reversed LDE. Otherwise, we recover the polynomial coefficients
    /// from the committed LDE and re-evaluate on the requested domain.
    fn get_evaluations_on_domain<'a>(
        &self,
        prover_data: &'a Self::ProverData,
        idx: usize,
        domain: Self::Domain,
    ) -> Self::EvaluationsOnDomain<'a> {
        if let Some(spilled) = self.mmcs.spilled_matrices(prover_data)[idx] {
            if domain.shift() == Val::GENERATOR && spilled.height() >= domain.size() {
                let prefix = read_spilled_rows_as::<Val>(spilled, 0, domain.size());
                let width = prefix.width();
                return RowMajorMatrixCow::new(Cow::Owned(prefix.values), width).bit_reverse_rows();
            }
            let poly_height = spilled.height() >> self.fri.log_blowup;
            let lde_mat = read_spilled_rows_as::<Val>(spilled, 0, spilled.height())
                .as_view()
                .bit_reverse_rows()
                .to_row_major_matrix();
            let mut coeffs = self.dft.coset_idft_batch(lde_mat, Val::GENERATOR);
            let width = coeffs.width();
            coeffs.values.truncate(poly_height * width);
            coeffs.values.resize(domain.size() * width, Val::ZERO);
            let result = self
                .dft
                .coset_dft_batch(coeffs, domain.shift())
                .bit_reverse_rows()
                .to_row_major_matrix();
            let result_width = result.width();
            return RowMajorMatrixCow::new(Cow::Owned(result.values), result_width)
                .bit_reverse_rows();
        }
        if let Some((trace, trace_shift)) = self.mmcs.recompute_trace(prover_data, idx) {
            let lde_height = trace.height() << self.fri.log_blowup;
            if domain.shift() == Val::GENERATOR && lde_height >= domain.size() {
                let mut prefix = self
                    .mmcs
                    .recompute_prefix_host(prover_data, idx, domain.size().max(trace.height()))
                    .expect("recomputed matrix has a trace");
                let width = prefix.width();
                prefix.values.truncate(domain.size() * width);
                return RowMajorMatrixCow::new(Cow::Owned(prefix.values), width).bit_reverse_rows();
            }
            let mut coeffs = self.dft.coset_idft_batch(trace.clone(), trace_shift);
            let width = coeffs.width();
            coeffs.values.resize(domain.size() * width, Val::ZERO);
            let result = self
                .dft
                .coset_dft_batch(coeffs, domain.shift())
                .bit_reverse_rows()
                .to_row_major_matrix();
            let result_width = result.width();
            return RowMajorMatrixCow::new(Cow::Owned(result.values), result_width)
                .bit_reverse_rows();
        }
        let lde = self.mmcs.get_matrix(prover_data, idx);
        if domain.shift() == Val::GENERATOR && lde.height() >= domain.size() {
            return lde.split_rows(domain.size()).0.as_cow().bit_reverse_rows();
        }

        // The committed LDE contains bit-reversed evaluations over `gH`.
        // Un-bit-reverse, coset iDFT to recover coefficients, truncate to
        // the original polynomial degree, then coset DFT onto the target domain.
        let poly_height = lde.height() >> self.fri.log_blowup;
        let lde_mat = lde.as_view().bit_reverse_rows().to_row_major_matrix();
        let mut coeffs = self.dft.coset_idft_batch(lde_mat, Val::GENERATOR);
        let width = coeffs.width();
        coeffs.values.truncate(poly_height * width);
        coeffs.values.resize(domain.size() * width, Val::ZERO);
        let result = self
            .dft
            .coset_dft_batch(coeffs, domain.shift())
            .bit_reverse_rows()
            .to_row_major_matrix();
        let result_width = result.width();

        RowMajorMatrixCow::new(Cow::Owned(result.values), result_width).bit_reverse_rows()
    }

    /// Open a batch of matrices at a collection of points.
    ///
    /// Returns the opened values along with a proof.
    ///
    /// This function assumes that all matrices correspond to evaluations over the
    /// coset `gH` where `g = Val::GENERATOR` and `H` is a subgroup of appropriate size depending on the
    /// matrix.
    fn open(
        &self,
        // For each multi-matrix commitment,
        commitment_data_with_opening_points: Vec<(
            // The matrices and auxiliary prover data
            &Self::ProverData,
            // for each matrix,
            Vec<
                // points to open
                Vec<Challenge>,
            >,
        )>,
        challenger: &mut Challenger,
    ) -> (OpenedValues<Challenge>, Self::Proof) {
        self.open_with_known(
            &commitment_data_with_opening_points,
            &Vec::new(),
            challenger,
        )
    }

    fn verify(
        &self,
        // For each commitment:
        commitments_with_opening_points: Vec<
            CommitmentWithOpeningPoints<Challenge, Self::Commitment, Self::Domain>,
        >,
        proof: &Self::Proof,
        challenger: &mut Challenger,
    ) -> Result<(), Self::Error> {
        validate_fri_commitment_caps(
            &self.fri,
            proof,
            &commitments_with_opening_points,
            &self.mmcs,
        )?;
        // Write all evaluations to challenger.
        // Need to ensure to do this in the same order as the prover.
        for (_, round) in &commitments_with_opening_points {
            for (_, mat) in round {
                for (_, point) in mat {
                    challenger.observe_algebra_slice(point);
                }
            }
        }

        let folding: TwoAdicFriFoldingForMmcs<Val, InputMmcs> = TwoAdicFriFolding(PhantomData);

        verify_fri_with_batching(
            &folding,
            &self.fri,
            proof,
            challenger,
            &commitments_with_opening_points,
            &self.mmcs,
            self.batching,
        )?;

        Ok(())
    }

    fn build_periodic_lde_table(
        &self,
        periodic_cols: &[Vec<Val>],
        trace_domain: Self::Domain,
        quotient_domain: Self::Domain,
    ) -> PeriodicLdeTable<Val> {
        build_periodic_lde_table_two_adic::<Val, Dft>(
            &self.dft,
            periodic_cols,
            &trace_domain,
            &quotient_domain,
        )
    }
}

impl<Val, Dft, InputMmcs, FriMmcs> CudaTwoAdicFriPcs<Val, Dft, InputMmcs, FriMmcs> {
    /// [`Pcs::open`], with the rows of `known` taken as the opened values
    /// at their points instead of being evaluated. The proof is that of
    /// [`Pcs::open`] when every known row is the evaluation it stands for.
    pub(crate) fn open_with_known<Challenge, Challenger>(
        &self,
        commitment_data_with_opening_points: &[ProverDataWithOpeningPoints<
            '_,
            Challenge,
            <Self as Pcs<Challenge, Challenger>>::ProverData,
        >],
        known: &crate::traits::KnownOpenings<Challenge>,
        challenger: &mut Challenger,
    ) -> (
        OpenedValues<Challenge>,
        <Self as Pcs<Challenge, Challenger>>::Proof,
    )
    where
        Val: TwoAdicField + PrimeField64,
        Dft: TwoAdicSubgroupDft<Val> + CudaPcsDft<Val> + Sync,
        InputMmcs: CapValidatingMmcs<Val, MultiProof: Sync, Error: Sync> + CudaCommitMmcs<Val>,
        FriMmcs: CapValidatingMmcs<Challenge> + CudaFriMmcs<Val, Challenge>,
        Challenge: ExtensionField<Val>,
        Challenger: FieldChallenger<Val>
            + CanObserve<FriMmcs::Commitment>
            + GrindingChallenger<Witness = Val>,
    {
        /*

        A quick rundown of the optimizations in this function:
        We are trying to compute sum_i alpha^i * (p(X) - y)/(X - z),
        for each z an opening point, y = p(z). Each p(X) is given as evaluations in bit-reversed order
        in the columns of the matrices. y is computed by barycentric interpolation.
        X and p(X) are in the base field; alpha, y and z are in the extension.
        The primary goal is to minimize extension multiplications.

        - Instead of computing all alpha^i, we just compute alpha^i for i up to the largest width
        of a matrix, then multiply by an "alpha offset" when accumulating.
              a^0 x0 + a^1 x1 + a^2 x2 + a^3 x3 + ...
            = ( a^0 x0 + a^1 x1 ) + a^2 ( a^0 x2 + a^1 x3 ) + ...
            (see `alpha_pows`, `alpha_pow_offset`, `num_reduced`)

        - For each unique point z, we precompute 1/(X-z) for the largest subgroup opened at this point.
        Since we compute it in bit-reversed order, smaller subgroups can simply truncate the vector.
            (see `inv_denoms`)

        - Then, for each matrix (with columns p_i) and opening point z, we want:
            for each row (corresponding to subgroup element X):
                reduced[X] += alpha_offset * sum_i [ alpha^i * inv_denom[X] * (p_i[X] - y[i]) ]

            We can factor out inv_denom, and expand what's left:
                reduced[X] += alpha_offset * inv_denom[X] * sum_i [ alpha^i * p_i[X] - alpha^i * y[i] ]

            And separate the sum:
                reduced[X] += alpha_offset * inv_denom[X] * [ sum_i [ alpha^i * p_i[X] ] - sum_i [ alpha^i * y[i] ] ]

            And now the last sum doesn't depend on X, so we can precompute that for the matrix, too.
            So the hot loop (that depends on both X and i) is just:
                sum_i [ alpha^i * p_i[X] ]

            with alpha^i an extension, p_i[X] a base

        */

        // Keep CUDA commitments resident through barycentric interpolation
        // and construction of the reduced FRI codewords. Only the opened
        // values and final extension codewords cross back to the host.
        if commitment_data_with_opening_points
            .iter()
            .all(|(data, _)| self.mmcs.is_cuda_resident(data))
        {
            let resident_rounds = tracing::info_span!("stark/fri_prepare_rounds").in_scope(|| {
                commitment_data_with_opening_points
                    .iter()
                    .map(|(data, points)| (self.mmcs.resident_or_upload(data), points))
                    .collect_vec()
            });
            let resident_max_height = resident_rounds
                .iter()
                .flat_map(|(ldes, _)| ldes.iter())
                .map(CudaLde::height)
                .max()
                .unwrap_or(0);
            let final_fri_height = self.fri.blowup() * self.fri.final_poly_len();
            let device_id = self.mmcs.cuda_device_id();
            let (ext_degree, ext_w) = cuda_ext_degree_and_w::<Val, Challenge>();
            let (free_bytes, total_device_bytes) = crate::cuda::device_memory_info(device_id);
            let resident_fri_budget = resident_max_height
                .saturating_mul(ext_degree * size_of::<Val>() * 4 + 96)
                .saturating_add(total_device_bytes / 64)
                .saturating_add(crate::cuda::minimum_free_bytes());
            if resident_max_height > 1024
                && resident_max_height > final_fri_height
                && resident_fri_budget <= free_bytes
            {
                let _resident_guard = tracing::info_span!("stark/fri_resident").entered();
                let rounds = resident_rounds;
                let domain_v6 = self.mmcs.is_domain_v6();
                let global_max_height = rounds
                    .iter()
                    .flat_map(|(ldes, _)| ldes.iter().map(CudaLde::height))
                    .max()
                    .unwrap();
                let mut opened_max_width = 0usize;
                let mut openings_per_height = [0usize; 33];
                for (ldes, points) in &rounds {
                    for (lde, ps) in ldes.iter().zip(points.iter()) {
                        if !ps.is_empty() {
                            opened_max_width = opened_max_width.max(lde.width());
                            let lh = log2_strict_usize(lde.height());
                            openings_per_height[lh] += ps.len();
                        }
                    }
                }
                let max_openings_per_height = openings_per_height.into_iter().max().unwrap_or(0);
                let log_global_max_height = log2_strict_usize(global_max_height);
                let coset_gold = bit_reversed_coset::<Val>(log_global_max_height);
                let mut max_log: LinearMap<Challenge, usize> = LinearMap::new();
                for (ldes, points) in &rounds {
                    for (lde, ps) in ldes.iter().zip(points.iter()) {
                        for &z in ps {
                            if let Some(h) = max_log.get_mut(&z) {
                                *h = (*h).max(log2_strict_usize(lde.height()))
                            } else {
                                max_log.insert(z, log2_strict_usize(lde.height()));
                            }
                        }
                    }
                }
                let mut inv_offsets = LinearMap::new();
                let mut inverse_points = Vec::new();
                let mut inverse_counts = Vec::new();
                let mut inverse_count = 0usize;
                for (point, lh) in max_log {
                    inv_offsets.insert(point, inverse_count);
                    let (buf, d) = ext_to_goldilocks::<Val, Challenge>(point, ext_degree);
                    inverse_points.extend_from_slice(&buf[..d]);
                    let count = 1usize << lh;
                    inverse_counts.push(count);
                    inverse_count += count;
                }
                let mut workspace = CudaFriWorkspace::new(
                    device_id,
                    &inverse_points,
                    &inverse_counts,
                    &coset_gold,
                    ext_w,
                    ext_degree,
                );
                let mut interpolation_tasks = CudaInterpolationTasks::new(ext_degree);
                let mut output_count = 0usize;
                let layouts = rounds
                    .iter()
                    .enumerate()
                    .map(|(round_idx, (ldes, points))| {
                        ldes.iter()
                            .zip(points.iter())
                            .enumerate()
                            .map(|(mat_idx, (lde, ps))| {
                                let h = lde.height() >> self.fri.log_blowup;
                                let lh = log2_strict_usize(h);
                                ps.iter()
                                    .enumerate()
                                    .map(|(point_idx, &point)| {
                                        if let Some(row) = crate::traits::known_opening(
                                            known, round_idx, mat_idx, point_idx,
                                        ) {
                                            return Err(row.to_vec());
                                        }
                                        let offset = output_count;
                                        output_count += lde.width();
                                        let shift_pow = Val::GENERATOR.exp_power_of_2(lh);
                                        let scale = (point.exp_power_of_2(lh) - shift_pow)
                                            * (Val::from_usize(h) * shift_pow).inverse();
                                        let (scale_buf, d) =
                                            ext_to_goldilocks::<Val, Challenge>(scale, ext_degree);
                                        interpolation_tasks.push(
                                            lde,
                                            h,
                                            *inv_offsets.get(&point).unwrap(),
                                            offset,
                                            &scale_buf[..d],
                                        );
                                        Ok((offset, lde.width()))
                                    })
                                    .collect_vec()
                            })
                            .collect_vec()
                    })
                    .collect_vec();
                let interpolated = if output_count == 0 {
                    Vec::new()
                } else {
                    tracing::info_span!("stark/fri_interpolate").in_scope(|| {
                        workspace.interpolate(&interpolation_tasks, output_count, ext_w)
                    })
                };
                let all_opened_values = layouts
                    .into_iter()
                    .map(|round| {
                        round
                            .into_iter()
                            .map(|matrix| {
                                matrix
                                    .into_iter()
                                    .map(|entry| match entry {
                                        Ok((offset, width)) => interpolated
                                            [offset * ext_degree..(offset + width) * ext_degree]
                                            .chunks_exact(ext_degree)
                                            .map(ext_from_goldilocks::<Val, Challenge>)
                                            .collect_vec(),
                                        Err(row) => row,
                                    })
                                    .collect_vec()
                            })
                            .collect_vec()
                    })
                    .collect_vec();
                for round in &all_opened_values {
                    for matrix in round {
                        for values in matrix {
                            challenger.observe_algebra_slice(values);
                        }
                    }
                }
                let schedule = FriBatchingSchedule::<Challenge>::sample(
                    self.batching,
                    opened_max_width,
                    max_openings_per_height,
                    challenger,
                );
                let col_weights: Vec<Challenge> = match &schedule {
                    FriBatchingSchedule::Horner { alpha } => {
                        alpha.powers().take(opened_max_width).collect()
                    }
                    FriBatchingSchedule::Tensor { col_weights, .. } => col_weights.clone(),
                };
                let mut col_weights_flat = Vec::with_capacity(col_weights.len() * ext_degree);
                for &w in &col_weights {
                    let (buf, d) = ext_to_goldilocks::<Val, Challenge>(w, ext_degree);
                    col_weights_flat.extend_from_slice(&buf[..d]);
                }
                let mut num_reduced = [0usize; 33];
                let mut opening_idx_by_height = [0usize; 33];
                let mut reduced: [Option<CudaReducedOpening>; 33] = core::array::from_fn(|_| None);
                let mut reduction_tasks = CudaReductionTasks::new(ext_degree);
                for ((ldes, points), openings_round) in rounds.iter().zip(all_opened_values.iter())
                {
                    for ((lde, ps), openings) in
                        ldes.iter().zip(points.iter()).zip(openings_round.iter())
                    {
                        if ps.is_empty() {
                            continue;
                        }
                        let lh = log2_strict_usize(lde.height());
                        let target = reduced[lh].get_or_insert_with(|| {
                            CudaReducedOpening::new_with_degree(device_id, lde.height(), ext_degree)
                        });
                        for (&point, ys) in ps.iter().zip(openings.iter()) {
                            let reduced_y: Challenge =
                                dot_product(col_weights.iter().copied(), ys.iter().copied());
                            let offset = match &schedule {
                                FriBatchingSchedule::Horner { alpha } => {
                                    alpha.exp_u64(num_reduced[lh] as u64)
                                }
                                FriBatchingSchedule::Tensor { open_weights, .. } => {
                                    open_weights[opening_idx_by_height[lh]]
                                }
                            };
                            let (y_buf, d) =
                                ext_to_goldilocks::<Val, Challenge>(reduced_y, ext_degree);
                            let (off_buf, _) =
                                ext_to_goldilocks::<Val, Challenge>(offset, ext_degree);
                            reduction_tasks.push(
                                target,
                                lde,
                                *inv_offsets.get(&point).unwrap(),
                                &y_buf[..d],
                                &off_buf[..d],
                            );
                            num_reduced[lh] += lde.width();
                            opening_idx_by_height[lh] += 1;
                        }
                    }
                }
                tracing::info_span!("stark/fri_reduce")
                    .in_scope(|| workspace.reduce(&reduction_tasks, &col_weights_flat, ext_w));
                let fri_input = reduced.into_iter().rev().flatten().collect_vec();
                let fri_proof = tracing::info_span!("stark/fri_prove").in_scope(|| {
                    prove_fri_cuda_resident(
                        &self.fri,
                        fri_input,
                        challenger,
                        log_global_max_height,
                        commitment_data_with_opening_points,
                        &self.mmcs,
                        ext_w,
                        ext_degree,
                        domain_v6,
                    )
                });
                return (all_opened_values, fri_proof);
            }
        }

        // A commitment which did not fit in VRAM is stored by the CPU MMCS,
        // but that does not require the entire opening to fall back to the
        // CPU. Upload one such matrix at a time for interpolation and
        // reduction. Resident commitments stay in place, and temporary
        // uploads are dropped before the next matrix, bounding additional
        // device memory by the largest CPU-backed matrix instead of the sum
        // of all commitments.
        let dimensions = commitment_data_with_opening_points
            .iter()
            .map(|(data, points)| {
                let dimensions = self.mmcs.matrix_dimensions(data);
                assert_eq!(
                    dimensions.len(),
                    points.len(),
                    "each matrix should have a corresponding set of evaluation points"
                );
                dimensions
            })
            .collect_vec();
        let opening_points = commitment_data_with_opening_points
            .iter()
            .map(|(_, points)| points)
            .collect_vec();
        let (cuda_max_height, _) = dimensions
            .iter()
            .flatten()
            .map(|dims| (dims.height, dims.width))
            .reduce(|(hmax, wmax), (height, width)| (hmax.max(height), wmax.max(width)))
            .expect("No Matrices Supplied?");
        let mut opened_max_width = 0usize;
        let mut openings_per_height = [0usize; 33];
        for ((_, points), round_dimensions) in commitment_data_with_opening_points
            .iter()
            .zip(dimensions.iter())
        {
            for (pts, dims) in points.iter().zip(round_dimensions) {
                if !pts.is_empty() {
                    opened_max_width = opened_max_width.max(dims.width);
                    let lh = log2_strict_usize(dims.height);
                    openings_per_height[lh] += pts.len();
                }
            }
        }
        let max_openings_per_height = openings_per_height.into_iter().max().unwrap_or(0);
        let final_fri_height = self.fri.blowup() * self.fri.final_poly_len();
        if cuda_max_height > 1024 && cuda_max_height > final_fri_height {
            let _resident_guard = tracing::info_span!("stark/fri_streamed").entered();
            let prepare_span = tracing::info_span!("stark/fri_prepare").entered();
            let phase_started = std::time::Instant::now();
            let device_id = self.mmcs.cuda_device_id();
            let domain_v6 = self.mmcs.is_domain_v6();
            let (ext_degree, ext_w) = cuda_ext_degree_and_w::<Val, Challenge>();
            let log_global_max_height = log2_strict_usize(cuda_max_height);
            let coset_gold = bit_reversed_coset::<Val>(log_global_max_height);

            let mut max_log: LinearMap<Challenge, usize> = LinearMap::new();
            for ((_, points), round_dimensions) in commitment_data_with_opening_points
                .iter()
                .zip(dimensions.iter())
            {
                for (points, dims) in points.iter().zip(round_dimensions) {
                    for &point in points {
                        let log_height = log2_strict_usize(dims.height);
                        if let Some(maximum) = max_log.get_mut(&point) {
                            *maximum = (*maximum).max(log_height);
                        } else {
                            max_log.insert(point, log_height);
                        }
                    }
                }
            }

            let mut inv_offsets = LinearMap::new();
            let mut inverse_points = Vec::new();
            let mut inverse_counts = Vec::new();
            let mut inverse_count = 0usize;
            let point_logs = max_log.into_iter().collect_vec();
            let (_, total_device_bytes) = crate::cuda::device_memory_info(device_id);
            let inverse_elements = point_logs
                .iter()
                .map(|(_, log_height)| 1usize << log_height)
                .sum::<usize>();
            let max_inverse_elements = point_logs
                .iter()
                .map(|(_, log_height)| 1usize << log_height)
                .max()
                .unwrap_or(0);
            let reduced_elements = dimensions
                .iter()
                .flatten()
                .map(|dims| dims.height)
                .collect::<std::collections::BTreeSet<_>>()
                .into_iter()
                .sum::<usize>();
            // The reduced openings live through both phases of the open. The
            // reduction phase adds the workspace (denominators, coset,
            // interpolation scratch) and one regenerated panel of the largest
            // recomputed LDE; the workspace is dropped before folding, which
            // adds the committed FRI codewords and their trees.
            let reduced_bytes = reduced_elements.saturating_mul(ext_degree * size_of::<Val>());
            let max_recompute_panel = commitment_data_with_opening_points
                .iter()
                .zip(dimensions.iter())
                .flat_map(|((data, _), round_dimensions)| {
                    (0..round_dimensions.len()).filter_map(|index| {
                        self.mmcs
                            .recompute_source(data, index)
                            .map(|source| source.panel_device_bytes(1, source.max_added_bits()))
                    })
                })
                .max()
                .unwrap_or(0);
            let reduction_phase_bytes = inverse_elements
                .saturating_mul(ext_degree * size_of::<Val>())
                .saturating_add(cuda_max_height.saturating_mul(size_of::<Val>()))
                .saturating_add(max_inverse_elements.saturating_mul(ext_degree * size_of::<Val>()))
                .saturating_add(max_recompute_panel)
                .saturating_add(STREAM_BLOCK_BYTES);
            let folding_phase_bytes =
                cuda_max_height.saturating_mul(ext_degree * size_of::<Val>() + 96);
            let fri_workspace_bytes = reduced_bytes
                .saturating_add(reduction_phase_bytes.max(folding_phase_bytes))
                .saturating_add(total_device_bytes / 64);
            let admission_started = std::time::Instant::now();
            let admission_data = commitment_data_with_opening_points
                .iter()
                .map(|entry| entry.0)
                .collect_vec();
            let free_after_admission = self.mmcs.ensure_device_headroom_batch(
                &admission_data,
                fri_workspace_bytes.saturating_add(crate::cuda::minimum_free_bytes()),
                "fri",
            );
            if crate::cuda::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] FRI admission: {:.3}s (free={free_after_admission}, need={})",
                    admission_started.elapsed().as_secs_f64(),
                    fri_workspace_bytes.saturating_add(crate::cuda::minimum_free_bytes()),
                );
            }
            #[cfg(test)]
            let free_after_admission =
                if super::recompute::FAIL_FRI_ADMISSION.load(std::sync::atomic::Ordering::SeqCst) {
                    0
                } else {
                    free_after_admission
                };
            // The host fallback below would materialize every recomputed LDE
            // in full, so recomputed inputs always take the streamed path.
            if free_after_admission
                >= fri_workspace_bytes.saturating_add(crate::cuda::minimum_free_bytes())
                || max_recompute_panel > 0
            {
                // Greedily hold the largest evaluation-basis 1× recompute
                // traces in spare VRAM across FRI interpolation, trace
                // combination, and query openings so each trace crosses PCIe
                // at most once instead of three times.
                let mut _fri_trace_holds: Vec<super::recompute::DeviceTraceHold> = Vec::new();
                if max_recompute_panel > 0 {
                    let min_free = crate::cuda::minimum_free_bytes();
                    let panel_net = max_recompute_panel.saturating_sub(min_free);
                    let reduction_net = reduction_phase_bytes
                        .saturating_sub(max_recompute_panel)
                        .saturating_add(panel_net);
                    let hold_reserve = reduced_bytes
                        .saturating_add(reduction_net.max(folding_phase_bytes))
                        .saturating_add(min_free)
                        .saturating_add(1usize << 30);
                    let mut candidates: Vec<&super::recompute::RecomputeLde> = Vec::new();
                    for (data, round_points) in commitment_data_with_opening_points {
                        for (matrix_index, points) in round_points.iter().enumerate() {
                            if points.is_empty() {
                                continue;
                            }
                            if let Some(source) = self.mmcs.recompute_source(data, matrix_index)
                                && !source.is_shifted_coeffs()
                                && !source.is_device_backed()
                                && source.trace_bytes() >= (64usize << 10)
                                && !candidates.iter().any(|existing| existing.same_lde(source))
                            {
                                candidates.push(source);
                            }
                        }
                    }
                    candidates.sort_unstable_by_key(|s| core::cmp::Reverse(s.trace_bytes()));
                    for source in candidates {
                        let (free_now, _) = crate::cuda::device_memory_info(device_id);
                        let budget = free_now.saturating_sub(hold_reserve);
                        if source.trace_bytes() <= budget
                            && let Some(hold) = source.hold_raw_device_trace(budget)
                        {
                            _fri_trace_holds.push(hold);
                        }
                    }
                }
                for &(point, log_height) in &point_logs {
                    inv_offsets.insert(point, inverse_count);
                    let (buf, d) = ext_to_goldilocks::<Val, Challenge>(point, ext_degree);
                    inverse_points.extend_from_slice(&buf[..d]);
                    let count = 1usize << log_height;
                    inverse_counts.push(count);
                    inverse_count += count;
                }
                let cpu_round_matrices = commitment_data_with_opening_points
                    .iter()
                    .map(|(data, _)| self.mmcs.cpu_matrices(data))
                    .collect_vec();
                let spilled_round_matrices = commitment_data_with_opening_points
                    .iter()
                    .map(|(data, _)| self.mmcs.spilled_matrices(data))
                    .collect_vec();
                let mut cpu_max_log: LinearMap<Challenge, usize> = LinearMap::new();
                for ((matrices, &points), round_dimensions) in cpu_round_matrices
                    .iter()
                    .zip(opening_points.iter())
                    .zip(dimensions.iter())
                {
                    for ((matrix, points), dims) in
                        matrices.iter().zip(points.iter()).zip(round_dimensions)
                    {
                        if matrix.is_none() {
                            continue;
                        }
                        let log_height = log2_strict_usize(dims.height);
                        for &point in points {
                            if let Some(maximum) = cpu_max_log.get_mut(&point) {
                                *maximum = (*maximum).max(log_height);
                            } else {
                                cpu_max_log.insert(point, log_height);
                            }
                        }
                    }
                }
                let cpu_point_logs = cpu_max_log.into_iter().collect_vec();
                let fri_log_blowup = self.fri.log_blowup;
                let denominators_started = std::time::Instant::now();
                let ((inv_denoms, cpu_denominator_seconds), mut workspace, gpu_denominator_seconds) =
                    std::thread::scope(|scope| {
                        let cpu_denominators = scope.spawn(|| {
                            let started = std::time::Instant::now();
                            let denominators: LinearMap<Challenge, Vec<Challenge>> = cpu_point_logs
                                .iter()
                                .map(|&(point, log_height)| {
                                    let count = 1 << log_height;
                                    let coset = coset_gold[..count].as_ref();
                                    let (buf, _) =
                                        ext_to_goldilocks::<Val, Challenge>(point, ext_degree);
                                    let inverses: Vec<Challenge> = match ext_degree {
                                        2 => goldilocks_quadratic_inverse_denominators(
                                            [buf[0], buf[1]],
                                            coset,
                                            ext_w,
                                        )
                                        .into_par_iter()
                                        .map(|pair| ext_from_goldilocks::<Val, Challenge>(&pair))
                                        .collect(),
                                        3 => goldilocks_cubic_trinomial_inverse_denominators(
                                            buf, coset,
                                        )
                                        .into_par_iter()
                                        .map(|triple| {
                                            ext_from_goldilocks::<Val, Challenge>(&triple)
                                        })
                                        .collect(),
                                        _ => unreachable!(),
                                    };
                                    (point, inverses)
                                })
                                .collect();
                            (denominators, started.elapsed().as_secs_f64())
                        });
                        let gpu_started = std::time::Instant::now();
                        let workspace = CudaFriWorkspace::new(
                            device_id,
                            &inverse_points,
                            &inverse_counts,
                            &coset_gold,
                            ext_w,
                            ext_degree,
                        );
                        let gpu_seconds = gpu_started.elapsed().as_secs_f64();
                        let cpu_denominators = cpu_denominators.join().unwrap();
                        (cpu_denominators, workspace, gpu_seconds)
                    });
                let adjusted_weights: LinearMap<Challenge, Vec<Challenge>> = inv_denoms
                    .iter()
                    .map(|(point, denoms)| (*point, compute_adjusted_weights(*point, denoms)))
                    .collect();
                if crate::cuda::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] FRI denominators: {:.3}s (CPU {:.3}s, GPU {:.3}s)",
                        denominators_started.elapsed().as_secs_f64(),
                        cpu_denominator_seconds,
                        gpu_denominator_seconds
                    );
                }

                drop(prepare_span);
                let interpolate_span = tracing::info_span!("stark/fri_interpolate").entered();
                let interpolation_started = std::time::Instant::now();
                let (
                    (cpu_opened, cpu_interpolation_seconds),
                    gpu_opened,
                    gpu_interpolation_seconds,
                ) = std::thread::scope(|scope| {
                    let cpu_opened = scope.spawn(|| {
                        let started = std::time::Instant::now();
                        let opened = cpu_round_matrices
                            .iter()
                            .zip(opening_points.iter())
                            .enumerate()
                            .map(|(round_idx, (matrices, &points))| {
                                matrices
                                    .par_iter()
                                    .copied()
                                    .zip(points.par_iter())
                                    .enumerate()
                                    .map(|(mat_idx, (matrix, points))| {
                                        let matrix = matrix?;
                                        let polynomial_height = matrix.height() >> fri_log_blowup;
                                        assert!(polynomial_height.is_power_of_two());
                                        let (low_coset, _) = matrix.split_rows(polynomial_height);
                                        Some(
                                            points
                                                .iter()
                                                .enumerate()
                                                .map(|(point_idx, &point)| {
                                                    if let Some(row) = crate::traits::known_opening(
                                                        known, round_idx, mat_idx, point_idx,
                                                    ) {
                                                        return row.to_vec();
                                                    }
                                                    low_coset.interpolate_coset_with_precomputation(
                                                        Val::GENERATOR,
                                                        point,
                                                        &adjusted_weights.get(&point).unwrap()
                                                            [..polynomial_height],
                                                    )
                                                })
                                                .collect_vec(),
                                        )
                                    })
                                    .collect::<Vec<_>>()
                            })
                            .collect_vec();
                        (opened, started.elapsed().as_secs_f64())
                    });
                    let gpu_started = std::time::Instant::now();
                    let gpu_opened = commitment_data_with_opening_points
                        .iter()
                        .zip(dimensions.iter())
                        .zip(spilled_round_matrices.iter())
                        .enumerate()
                        .map(
                            |(round_idx, (((data, points), round_dimensions), spilled_mats))| {
                                points
                                    .iter()
                                    .zip(round_dimensions)
                                    .zip(spilled_mats.iter())
                                    .enumerate()
                                    .map(|(matrix_index, ((points, dims), spilled_mat))| {
                                        if let Some(spilled) = spilled_mat {
                                            if points.is_empty() {
                                                return Some(Vec::new());
                                            }
                                            assert_eq!(spilled.height(), dims.height);
                                            assert_eq!(spilled.width(), dims.width);
                                            let polynomial_height =
                                                spilled.height() >> self.fri.log_blowup;
                                            assert!(polynomial_height.is_power_of_two());
                                            let log_polynomial_height =
                                                log2_strict_usize(polynomial_height);
                                            let shift_power = Val::GENERATOR
                                                .exp_power_of_2(log_polynomial_height);
                                            let known_rows: Vec<Option<&[Challenge]>> = (0..points
                                                .len())
                                                .map(|point_idx| {
                                                    crate::traits::known_opening(
                                                        known,
                                                        round_idx,
                                                        matrix_index,
                                                        point_idx,
                                                    )
                                                })
                                                .collect();
                                            let mut mat_inv_offsets =
                                                Vec::with_capacity(points.len());
                                            let mut mat_scales_flat =
                                                Vec::with_capacity(points.len() * ext_degree);
                                            for (point_idx, &point) in points.iter().enumerate() {
                                                if known_rows[point_idx].is_some() {
                                                    continue;
                                                }
                                                let scale = (point
                                                    .exp_power_of_2(log_polynomial_height)
                                                    - shift_power)
                                                    * (Val::from_usize(polynomial_height)
                                                        * shift_power)
                                                        .inverse();
                                                let (scale_buf, d) =
                                                    ext_to_goldilocks::<Val, Challenge>(
                                                        scale, ext_degree,
                                                    );
                                                mat_inv_offsets
                                                    .push(*inv_offsets.get(&point).unwrap());
                                                mat_scales_flat.extend_from_slice(&scale_buf[..d]);
                                            }
                                            let mut evaluated = if mat_inv_offsets.is_empty() {
                                                Vec::new()
                                            } else {
                                                workspace
                                                    .interpolate_spilled(
                                                        spilled,
                                                        polynomial_height,
                                                        &mat_inv_offsets,
                                                        &mat_scales_flat,
                                                        ext_w,
                                                    )
                                                    .chunks_exact(spilled.width() * ext_degree)
                                                    .map(|values| {
                                                        values
                                                        .chunks_exact(ext_degree)
                                                        .map(ext_from_goldilocks::<Val, Challenge>)
                                                        .collect_vec()
                                                    })
                                                    .collect_vec()
                                            }
                                            .into_iter();
                                            return Some(
                                                known_rows
                                                    .into_iter()
                                                    .map(|row| {
                                                        row.map_or_else(
                                                            || {
                                                                evaluated.next().expect(
                                                                "one evaluation per unknown point",
                                                            )
                                                            },
                                                            <[Challenge]>::to_vec,
                                                        )
                                                    })
                                                    .collect_vec(),
                                            );
                                        }
                                        if let Some(source) =
                                            self.mmcs.recompute_source(data, matrix_index)
                                        {
                                            if points.is_empty() {
                                                return Some(Vec::new());
                                            }
                                            assert_eq!(source.height(), dims.height);
                                            assert_eq!(source.width(), dims.width);
                                            let polynomial_height = source.trace_height();
                                            let log_polynomial_height =
                                                log2_strict_usize(polynomial_height);
                                            let shift_power = Val::GENERATOR
                                                .exp_power_of_2(log_polynomial_height);
                                            let known_rows: Vec<Option<&[Challenge]>> = (0..points
                                                .len())
                                                .map(|point_idx| {
                                                    crate::traits::known_opening(
                                                        known,
                                                        round_idx,
                                                        matrix_index,
                                                        point_idx,
                                                    )
                                                })
                                                .collect();
                                            let mut unknown_points: Vec<Challenge> = Vec::new();
                                            let mut unknown: Vec<(usize, Vec<Goldilocks>)> =
                                                Vec::new();
                                            for (point_idx, &point) in points.iter().enumerate() {
                                                if known_rows[point_idx].is_some() {
                                                    continue;
                                                }
                                                unknown_points.push(point);
                                                let scale = (point
                                                    .exp_power_of_2(log_polynomial_height)
                                                    - shift_power)
                                                    * (Val::from_usize(polynomial_height)
                                                        * shift_power)
                                                        .inverse();
                                                let (scale_buf, d) =
                                                    ext_to_goldilocks::<Val, Challenge>(
                                                        scale, ext_degree,
                                                    );
                                                unknown.push((
                                                    *inv_offsets.get(&point).unwrap(),
                                                    scale_buf[..d].to_vec(),
                                                ));
                                            }
                                            let evaluated = interpolate_recomputed_direct::<
                                                Val,
                                                Challenge,
                                            >(
                                                source,
                                                &unknown_points,
                                                ext_degree,
                                                ext_w,
                                            )
                                            .unwrap_or_else(|| {
                                                interpolate_recomputed::<Val, Challenge>(
                                                    &mut workspace,
                                                    source,
                                                    &unknown,
                                                    ext_degree,
                                                    ext_w,
                                                )
                                            });
                                            let mut evaluated = evaluated.into_iter();
                                            return Some(
                                                known_rows
                                                    .into_iter()
                                                    .map(|row| {
                                                        row.map_or_else(
                                                            || {
                                                                evaluated.next().expect(
                                                                "one evaluation per unknown point",
                                                            )
                                                            },
                                                            <[Challenge]>::to_vec,
                                                        )
                                                    })
                                                    .collect_vec(),
                                            );
                                        }
                                        if !self.mmcs.is_matrix_cuda_resident(data, matrix_index) {
                                            return None;
                                        }
                                        if points.is_empty() {
                                            return Some(Vec::new());
                                        }
                                        let known_rows: Vec<Option<&[Challenge]>> = (0..points
                                            .len())
                                            .map(|point_idx| {
                                                crate::traits::known_opening(
                                                    known,
                                                    round_idx,
                                                    matrix_index,
                                                    point_idx,
                                                )
                                            })
                                            .collect();
                                        if known_rows.iter().all(Option::is_some) {
                                            return Some(
                                                known_rows
                                                    .into_iter()
                                                    .map(|row| row.unwrap().to_vec())
                                                    .collect_vec(),
                                            );
                                        }
                                        Some(self.mmcs.with_resident_matrix(
                                            data,
                                            matrix_index,
                                            |lde| {
                                                assert_eq!(lde.height(), dims.height);
                                                assert_eq!(lde.width(), dims.width);
                                                let polynomial_height =
                                                    lde.height() >> self.fri.log_blowup;
                                                assert!(polynomial_height.is_power_of_two());
                                                let log_polynomial_height =
                                                    log2_strict_usize(polynomial_height);
                                                let shift_power = Val::GENERATOR
                                                    .exp_power_of_2(log_polynomial_height);
                                                let mut tasks =
                                                    CudaInterpolationTasks::new(ext_degree);
                                                let mut unknown_count = 0usize;
                                                for (point_idx, &point) in points.iter().enumerate()
                                                {
                                                    if known_rows[point_idx].is_some() {
                                                        continue;
                                                    }
                                                    let scale = (point
                                                        .exp_power_of_2(log_polynomial_height)
                                                        - shift_power)
                                                        * (Val::from_usize(polynomial_height)
                                                            * shift_power)
                                                            .inverse();
                                                    let (scale_buf, d) =
                                                        ext_to_goldilocks::<Val, Challenge>(
                                                            scale, ext_degree,
                                                        );
                                                    tasks.push(
                                                        lde,
                                                        polynomial_height,
                                                        *inv_offsets.get(&point).unwrap(),
                                                        unknown_count * lde.width(),
                                                        &scale_buf[..d],
                                                    );
                                                    unknown_count += 1;
                                                }
                                                let mut evaluated = workspace
                                                    .interpolate(
                                                        &tasks,
                                                        unknown_count * lde.width(),
                                                        ext_w,
                                                    )
                                                    .chunks_exact(lde.width() * ext_degree)
                                                    .map(|values| {
                                                        values
                                                        .chunks_exact(ext_degree)
                                                        .map(ext_from_goldilocks::<Val, Challenge>)
                                                        .collect_vec()
                                                    })
                                                    .collect_vec()
                                                    .into_iter();
                                                known_rows
                                                    .into_iter()
                                                    .map(|row| {
                                                        row.map_or_else(
                                                            || {
                                                                evaluated.next().expect(
                                                                "one evaluation per unknown point",
                                                            )
                                                            },
                                                            <[Challenge]>::to_vec,
                                                        )
                                                    })
                                                    .collect_vec()
                                            },
                                        ))
                                    })
                                    .collect_vec()
                            },
                        )
                        .collect_vec();
                    let gpu_seconds = gpu_started.elapsed().as_secs_f64();
                    let cpu_opened = cpu_opened.join().unwrap();
                    (cpu_opened, gpu_opened, gpu_seconds)
                });
                let all_opened_values = cpu_opened
                    .into_iter()
                    .zip(gpu_opened)
                    .map(|(cpu_round, gpu_round)| {
                        cpu_round
                            .into_iter()
                            .zip(gpu_round)
                            .map(|(cpu, gpu)| cpu.or(gpu).expect("matrix has no opening backend"))
                            .collect_vec()
                    })
                    .collect_vec();
                if crate::cuda::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] FRI interpolation: {:.3}s (CPU {:.3}s, GPU {:.3}s)",
                        interpolation_started.elapsed().as_secs_f64(),
                        cpu_interpolation_seconds,
                        gpu_interpolation_seconds
                    );
                }

                drop(interpolate_span);
                let observe_span = tracing::info_span!("stark/fri_observe_openings").entered();
                for round in &all_opened_values {
                    for matrix in round {
                        for values in matrix {
                            challenger.observe_algebra_slice(values);
                        }
                    }
                }
                let schedule = FriBatchingSchedule::<Challenge>::sample(
                    self.batching,
                    opened_max_width,
                    max_openings_per_height,
                    challenger,
                );
                let col_weights: Vec<Challenge> = match &schedule {
                    FriBatchingSchedule::Horner { alpha } => {
                        alpha.powers().take(opened_max_width).collect()
                    }
                    FriBatchingSchedule::Tensor { col_weights, .. } => col_weights.clone(),
                };
                let mut col_weights_flat = Vec::with_capacity(col_weights.len() * ext_degree);
                for &w in &col_weights {
                    let (buf, d) = ext_to_goldilocks::<Val, Challenge>(w, ext_degree);
                    col_weights_flat.extend_from_slice(&buf[..d]);
                }
                let packed_col_weights: Vec<Challenge::ExtensionPacking> = match &schedule {
                    FriBatchingSchedule::Horner { alpha } => {
                        Challenge::ExtensionPacking::packed_ext_powers_capped(
                            *alpha,
                            opened_max_width,
                        )
                        .collect_vec()
                    }
                    FriBatchingSchedule::Tensor { col_weights, .. } => {
                        pack_ext_weights::<Val, Challenge>(col_weights)
                    }
                };
                let mut num_reduced = [0usize; 33];
                let mut opening_idx_by_height = [0usize; 33];
                let reduction_offsets: Vec<Vec<Vec<Challenge>>> =
                    commitment_data_with_opening_points
                        .iter()
                        .zip(dimensions.iter())
                        .map(|((_, points), round_dimensions)| {
                            points
                                .iter()
                                .zip(round_dimensions)
                                .map(|(points, dims)| {
                                    let log_height = log2_strict_usize(dims.height);
                                    points
                                        .iter()
                                        .map(|_| {
                                            let offset = match &schedule {
                                                FriBatchingSchedule::Horner { alpha } => {
                                                    alpha.exp_u64(num_reduced[log_height] as u64)
                                                }
                                                FriBatchingSchedule::Tensor {
                                                    open_weights,
                                                    ..
                                                } => {
                                                    open_weights[opening_idx_by_height[log_height]]
                                                }
                                            };
                                            num_reduced[log_height] += dims.width;
                                            opening_idx_by_height[log_height] += 1;
                                            offset
                                        })
                                        .collect_vec()
                                })
                                .collect_vec()
                        })
                        .collect_vec();

                drop(observe_span);
                let _reduce_span = tracing::info_span!("stark/fri_reduce").entered();
                let reduction_started = std::time::Instant::now();
                let ((cpu_reduced, cpu_reduction_seconds), mut gpu_reduced, gpu_reduction_seconds) =
                    std::thread::scope(|scope| {
                        let cpu_reduced = scope.spawn(|| {
                            let started = std::time::Instant::now();
                            let mut reduced: [Option<Vec<Challenge>>; 33] =
                                core::array::from_fn(|_| None);
                            for (
                                (((matrices, &points), round_dimensions), openings_round),
                                offsets_round,
                            ) in cpu_round_matrices
                                .iter()
                                .zip(opening_points.iter())
                                .zip(dimensions.iter())
                                .zip(all_opened_values.iter())
                                .zip(reduction_offsets.iter())
                            {
                                for ((((matrix, points), dims), openings), offsets) in matrices
                                    .iter()
                                    .copied()
                                    .zip(points)
                                    .zip(round_dimensions)
                                    .zip(openings_round)
                                    .zip(offsets_round)
                                {
                                    let Some(matrix) = matrix else {
                                        continue;
                                    };
                                    if points.is_empty() {
                                        continue;
                                    }
                                    let log_height = log2_strict_usize(dims.height);
                                    let target = reduced[log_height]
                                        .get_or_insert_with(|| vec![Challenge::ZERO; dims.height]);
                                    let compressed = matrix
                                        .rowwise_packed_dot_product::<Challenge>(
                                            &packed_col_weights,
                                        )
                                        .collect::<Vec<_>>();
                                    for ((&point, values), &alpha_offset) in
                                        points.iter().zip(openings).zip(offsets)
                                    {
                                        let reduced_y: Challenge = dot_product(
                                            col_weights.iter().copied(),
                                            values.iter().copied(),
                                        );
                                        compressed
                                            .par_iter()
                                            .zip(target.par_iter_mut())
                                            .zip(inv_denoms.get(&point).unwrap().par_iter())
                                            .for_each(|((&row, output), &inv_denom)| {
                                                *output +=
                                                    alpha_offset * (reduced_y - row) * inv_denom;
                                            });
                                    }
                                }
                            }
                            (reduced, started.elapsed().as_secs_f64())
                        });
                        let gpu_started = std::time::Instant::now();
                        let mut reduced: [Option<CudaReducedOpening>; 33] =
                            core::array::from_fn(|_| None);
                        let mut reduction_tasks = CudaReductionTasks::new(ext_degree);
                        let mut recomputed_reductions: Vec<RecomputedReduction<'_>> = Vec::new();
                        for (
                            ((((data, points), round_dimensions), openings_round), offsets_round),
                            spilled_mats,
                        ) in commitment_data_with_opening_points
                            .iter()
                            .zip(dimensions.iter())
                            .zip(all_opened_values.iter())
                            .zip(reduction_offsets.iter())
                            .zip(spilled_round_matrices.iter())
                        {
                            for (
                                matrix_index,
                                ((((points, dims), openings), offsets), spilled_mat),
                            ) in points
                                .iter()
                                .zip(round_dimensions)
                                .zip(openings_round)
                                .zip(offsets_round)
                                .zip(spilled_mats.iter())
                                .enumerate()
                            {
                                if points.is_empty() {
                                    continue;
                                }
                                if let Some(spilled) = spilled_mat {
                                    let log_height = log2_strict_usize(dims.height);
                                    let target = reduced[log_height].get_or_insert_with(|| {
                                        CudaReducedOpening::new_with_degree(
                                            device_id,
                                            dims.height,
                                            ext_degree,
                                        )
                                    });
                                    let mut mat_inv_offsets = Vec::with_capacity(points.len());
                                    let mut mat_ys_flat =
                                        Vec::with_capacity(points.len() * ext_degree);
                                    let mut mat_offs_flat =
                                        Vec::with_capacity(points.len() * ext_degree);
                                    for ((&point, values), &offset) in
                                        points.iter().zip(openings).zip(offsets)
                                    {
                                        let reduced_y: Challenge = dot_product(
                                            col_weights.iter().copied(),
                                            values.iter().copied(),
                                        );
                                        let (y_buf, d) = ext_to_goldilocks::<Val, Challenge>(
                                            reduced_y, ext_degree,
                                        );
                                        let (off_buf, _) =
                                            ext_to_goldilocks::<Val, Challenge>(offset, ext_degree);
                                        mat_inv_offsets.push(*inv_offsets.get(&point).unwrap());
                                        mat_ys_flat.extend_from_slice(&y_buf[..d]);
                                        mat_offs_flat.extend_from_slice(&off_buf[..d]);
                                    }
                                    workspace.reduce_spilled(
                                        target,
                                        spilled,
                                        &mat_inv_offsets,
                                        &mat_ys_flat,
                                        &mat_offs_flat,
                                        &col_weights_flat,
                                        ext_w,
                                    );
                                    continue;
                                }
                                if let Some(source) = self.mmcs.recompute_source(data, matrix_index)
                                {
                                    let log_height = log2_strict_usize(dims.height);
                                    reduced[log_height].get_or_insert_with(|| {
                                        CudaReducedOpening::new_with_degree(
                                            device_id,
                                            dims.height,
                                            ext_degree,
                                        )
                                    });
                                    let entries = points
                                        .iter()
                                        .zip(openings)
                                        .zip(offsets)
                                        .map(|((&point, values), &offset)| {
                                            let reduced_y: Challenge = dot_product(
                                                col_weights.iter().copied(),
                                                values.iter().copied(),
                                            );
                                            let (y_buf, d) = ext_to_goldilocks::<Val, Challenge>(
                                                reduced_y, ext_degree,
                                            );
                                            let (off_buf, _) = ext_to_goldilocks::<Val, Challenge>(
                                                offset, ext_degree,
                                            );
                                            (
                                                *inv_offsets.get(&point).unwrap(),
                                                y_buf[..d].to_vec(),
                                                off_buf[..d].to_vec(),
                                            )
                                        })
                                        .collect_vec();
                                    recomputed_reductions.push((source, log_height, entries));
                                    continue;
                                }
                                if !self.mmcs.is_matrix_cuda_resident(data, matrix_index) {
                                    continue;
                                }
                                let log_height = log2_strict_usize(dims.height);
                                let target = reduced[log_height].get_or_insert_with(|| {
                                    CudaReducedOpening::new_with_degree(
                                        device_id,
                                        dims.height,
                                        ext_degree,
                                    )
                                });
                                self.mmcs.with_resident_matrix(data, matrix_index, |lde| {
                                    for ((&point, values), &offset) in
                                        points.iter().zip(openings).zip(offsets)
                                    {
                                        let reduced_y: Challenge = dot_product(
                                            col_weights.iter().copied(),
                                            values.iter().copied(),
                                        );
                                        let (y_buf, d) = ext_to_goldilocks::<Val, Challenge>(
                                            reduced_y, ext_degree,
                                        );
                                        let (off_buf, _) =
                                            ext_to_goldilocks::<Val, Challenge>(offset, ext_degree);
                                        reduction_tasks.push(
                                            target,
                                            lde,
                                            *inv_offsets.get(&point).unwrap(),
                                            &y_buf[..d],
                                            &off_buf[..d],
                                        );
                                    }
                                });
                            }
                        }
                        if !reduction_tasks.is_empty() {
                            workspace.reduce(&reduction_tasks, &col_weights_flat, ext_w);
                        }
                        reduce_recomputed::<Val, Challenge>(
                            &mut workspace,
                            &mut reduced,
                            &recomputed_reductions,
                            &col_weights_flat,
                            ext_degree,
                            ext_w,
                        );
                        let gpu_seconds = gpu_started.elapsed().as_secs_f64();
                        let cpu_reduced = cpu_reduced.join().unwrap();
                        (cpu_reduced, reduced, gpu_seconds)
                    });
                drop(workspace);

                for (log_height, cpu_values) in cpu_reduced.into_iter().enumerate() {
                    if let Some(cpu_values) = cpu_values {
                        let count = cpu_values.len();
                        let mut flat = Vec::with_capacity(count * ext_degree);
                        for value in cpu_values {
                            let (buf, d) = ext_to_goldilocks::<Val, Challenge>(value, ext_degree);
                            flat.extend_from_slice(&buf[..d]);
                        }
                        gpu_reduced[log_height]
                            .get_or_insert_with(|| {
                                CudaReducedOpening::new_with_degree(device_id, count, ext_degree)
                            })
                            .add_host_flat(&flat);
                    }
                }
                if crate::cuda::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] FRI reduction: {:.3}s (CPU {:.3}s, GPU {:.3}s)",
                        reduction_started.elapsed().as_secs_f64(),
                        cpu_reduction_seconds,
                        gpu_reduction_seconds
                    );
                }
                let fri_input = gpu_reduced.into_iter().rev().flatten().collect_vec();
                let folding_started = std::time::Instant::now();
                let fri_proof = tracing::info_span!("stark/fri_prove").in_scope(|| {
                    prove_fri_cuda_resident(
                        &self.fri,
                        fri_input,
                        challenger,
                        log_global_max_height,
                        commitment_data_with_opening_points,
                        &self.mmcs,
                        ext_w,
                        ext_degree,
                        domain_v6,
                    )
                });
                if crate::cuda::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] FRI folding and queries: {:.3}s (streamed total {:.3}s)",
                        folding_started.elapsed().as_secs_f64(),
                        phase_started.elapsed().as_secs_f64()
                    );
                }
                return (all_opened_values, fri_proof);
            }
        }

        // Streaming CPU fallback (small matrices `height <= 1024` or fully
        // reserved VRAM): never calls `get_matrices` on disk-spilled entries.
        let global_max_height = cuda_max_height;
        let log_global_max_height = log2_strict_usize(global_max_height);
        let coset = {
            let coset =
                TwoAdicMultiplicativeCoset::new(Val::GENERATOR, log_global_max_height).unwrap();
            let mut coset_points = coset.iter().collect();
            reverse_slice_index_bits(&mut coset_points);
            coset_points
        };
        let inv_denoms =
            compute_inverse_denominators_for_dims(&dimensions, &opening_points, &coset);
        let adjusted_weights: LinearMap<Challenge, Vec<Challenge>> = inv_denoms
            .iter()
            .map(|(point, denoms)| (*point, compute_adjusted_weights(*point, denoms)))
            .collect();

        let all_opened_values = commitment_data_with_opening_points
            .iter()
            .zip(dimensions.iter())
            .enumerate()
            .map(|(round_idx, ((data, points), round_dims))| {
                let spilled_mats = self.mmcs.spilled_matrices(data);
                points
                    .iter()
                    .zip(round_dims.iter())
                    .zip(spilled_mats.iter())
                    .enumerate()
                    .map(|(mat_idx, ((points_for_mat, dims), spilled_mat))| {
                        if points_for_mat.is_empty() {
                            return Vec::new();
                        }
                        let known_rows: Vec<Option<&[Challenge]>> = (0..points_for_mat.len())
                            .map(|point_idx| {
                                crate::traits::known_opening(known, round_idx, mat_idx, point_idx)
                            })
                            .collect();
                        if known_rows.iter().all(Option::is_some) {
                            return known_rows
                                .into_iter()
                                .map(|row| {
                                    let ys = row.unwrap().to_vec();
                                    challenger.observe_algebra_slice(&ys);
                                    ys
                                })
                                .collect_vec();
                        }
                        let h = dims.height >> self.fri.log_blowup;
                        if let Some(spilled) = spilled_mat {
                            let unknown_points: Vec<Challenge> = points_for_mat
                                .iter()
                                .enumerate()
                                .filter_map(|(point_idx, &point)| {
                                    known_rows[point_idx].is_none().then_some(point)
                                })
                                .collect();
                            let mut evaluated =
                                interpolate_spilled_coset_generic::<Val, Challenge>(
                                    spilled,
                                    h,
                                    &unknown_points,
                                    &adjusted_weights,
                                )
                                .into_iter();
                            return known_rows
                                .into_iter()
                                .map(|row| {
                                    let ys = row.map_or_else(
                                        || {
                                            evaluated
                                                .next()
                                                .expect("one evaluation per unknown point")
                                        },
                                        <[Challenge]>::to_vec,
                                    );
                                    challenger.observe_algebra_slice(&ys);
                                    ys
                                })
                                .collect_vec();
                        }
                        let mat = self.mmcs.get_matrix(data, mat_idx).as_view();
                        let (low_coset, _) = mat.split_rows(h);
                        points_for_mat
                            .iter()
                            .enumerate()
                            .map(|(point_idx, &point)| {
                                let ys = known_rows[point_idx].map_or_else(
                                    || {
                                        let adjusted = &adjusted_weights.get(&point).unwrap()[..h];
                                        low_coset.interpolate_coset_with_precomputation(
                                            Val::GENERATOR,
                                            point,
                                            adjusted,
                                        )
                                    },
                                    <[Challenge]>::to_vec,
                                );
                                challenger.observe_algebra_slice(&ys);
                                ys
                            })
                            .collect_vec()
                    })
                    .collect_vec()
            })
            .collect_vec();

        let schedule = FriBatchingSchedule::<Challenge>::sample(
            self.batching,
            opened_max_width,
            max_openings_per_height,
            challenger,
        );
        let packed_col_weights: Vec<Challenge::ExtensionPacking> = match &schedule {
            FriBatchingSchedule::Horner { alpha } => {
                Challenge::ExtensionPacking::packed_ext_powers_capped(*alpha, opened_max_width)
                    .collect_vec()
            }
            FriBatchingSchedule::Tensor { col_weights, .. } => {
                pack_ext_weights::<Val, Challenge>(col_weights)
            }
        };
        let col_weights: Vec<Challenge> = match &schedule {
            FriBatchingSchedule::Horner { alpha } => {
                alpha.powers().take(opened_max_width).collect()
            }
            FriBatchingSchedule::Tensor { col_weights, .. } => col_weights.clone(),
        };

        let mut num_reduced = [0usize; 33];
        let mut opening_idx_by_height = [0usize; 33];
        let mut reduced_openings: [Option<Vec<Challenge>>; 33] = core::array::from_fn(|_| None);

        for (((data, points), round_dims), openings_for_round) in
            commitment_data_with_opening_points
                .iter()
                .zip(dimensions.iter())
                .zip(all_opened_values.iter())
        {
            let spilled_mats = self.mmcs.spilled_matrices(data);
            for (mat_idx, (((points_for_mat, dims), openings_for_mat), spilled_mat)) in points
                .iter()
                .zip(round_dims.iter())
                .zip(openings_for_round.iter())
                .zip(spilled_mats.iter())
                .enumerate()
            {
                if points_for_mat.is_empty() {
                    continue;
                }
                let log_height = log2_strict_usize(dims.height);
                let reduced_opening_for_log_height = reduced_openings[log_height]
                    .get_or_insert_with(|| vec![Challenge::ZERO; dims.height]);
                let mut point_params = Vec::with_capacity(points_for_mat.len());
                for (&point, openings) in points_for_mat.iter().zip(openings_for_mat) {
                    let alpha_pow_offset = match &schedule {
                        FriBatchingSchedule::Horner { alpha } => {
                            alpha.exp_u64(num_reduced[log_height] as u64)
                        }
                        FriBatchingSchedule::Tensor { open_weights, .. } => {
                            open_weights[opening_idx_by_height[log_height]]
                        }
                    };
                    let reduced_openings: Challenge =
                        dot_product(col_weights.iter().copied(), openings.iter().copied());
                    num_reduced[log_height] += dims.width;
                    opening_idx_by_height[log_height] += 1;
                    point_params.push((
                        alpha_pow_offset,
                        reduced_openings,
                        inv_denoms.get(&point).unwrap().as_slice(),
                    ));
                }
                if let Some(spilled) = spilled_mat {
                    let row_bytes = spilled.row_bytes().max(size_of::<u64>());
                    let chunk_rows = (STREAM_BLOCK_BYTES / row_bytes)
                        .clamp(1, 1 << 14)
                        .min(dims.height);
                    for row_start in (0..dims.height).step_by(chunk_rows) {
                        let n_rows = (dims.height - row_start).min(chunk_rows);
                        let row_end = row_start + n_rows;
                        let chunk = read_spilled_rows_as::<Val>(spilled, row_start, n_rows);
                        let mat_compressed: Vec<Challenge> = chunk
                            .as_view()
                            .rowwise_packed_dot_product::<Challenge>(&packed_col_weights)
                            .collect();
                        for &(alpha_pow_offset, reduced_y, inv_denom) in &point_params {
                            mat_compressed
                                .par_iter()
                                .zip(
                                    reduced_opening_for_log_height[row_start..row_end]
                                        .par_iter_mut(),
                                )
                                .zip(inv_denom[row_start..row_end].par_iter())
                                .for_each(|((&reduced_row, ro), &inv_d)| {
                                    *ro += alpha_pow_offset * (reduced_y - reduced_row) * inv_d;
                                });
                        }
                    }
                } else {
                    let mat = self.mmcs.get_matrix(data, mat_idx).as_view();
                    let mat_compressed = mat
                        .rowwise_packed_dot_product::<Challenge>(&packed_col_weights)
                        .collect::<Vec<_>>();
                    for &(alpha_pow_offset, reduced_y, inv_denom) in &point_params {
                        mat_compressed
                            .par_iter()
                            .zip(reduced_opening_for_log_height.par_iter_mut())
                            .zip(inv_denom.par_iter())
                            .for_each(|((&reduced_row, ro), &inv_d)| {
                                *ro += alpha_pow_offset * (reduced_y - reduced_row) * inv_d;
                            });
                    }
                }
            }
        }

        let fri_input = reduced_openings.into_iter().rev().flatten().collect_vec();
        let folding: TwoAdicFriFoldingForMmcs<Val, InputMmcs> = TwoAdicFriFolding(PhantomData);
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

pub(super) fn read_spilled_rows_as<Val: PrimeField64>(
    spilled: &SpilledMatrix,
    start_row: usize,
    num_rows: usize,
) -> RowMajorMatrix<Val> {
    let width = spilled.width();
    if width == 0 || num_rows == 0 {
        return RowMajorMatrix::new(Vec::new(), width);
    }
    let mut words = vec![0u64; num_rows * width];
    spilled.read_u64_rows_into(start_row, num_rows, &mut words);
    let values = if words.len() >= 4096 {
        words.into_par_iter().map(Val::from_u64).collect()
    } else {
        words.into_iter().map(Val::from_u64).collect()
    };
    RowMajorMatrix::new(values, width)
}

pub(super) fn compute_inverse_denominators_for_dims<
    F: TwoAdicField + PrimeField64,
    EF: ExtensionField<F>,
>(
    dimensions: &[Vec<p3_matrix::Dimensions>],
    opening_points: &[&Vec<Vec<EF>>],
    coset: &[F],
) -> LinearMap<EF, Vec<EF>> {
    let mut max_log_height_for_point: LinearMap<EF, usize> = LinearMap::new();
    for (round_dims, points) in dimensions.iter().zip(opening_points.iter()) {
        for (dims, points_for_mat) in round_dims.iter().zip(points.iter()) {
            let log_height = log2_strict_usize(dims.height);
            for &z in points_for_mat {
                if let Some(lh) = max_log_height_for_point.get_mut(&z) {
                    *lh = (*lh).max(log_height);
                } else {
                    max_log_height_for_point.insert(z, log_height);
                }
            }
        }
    }
    max_log_height_for_point
        .into_iter()
        .map(|(z, log_height)| {
            let count = 1usize << log_height;
            let diffs: Vec<EF> = coset[..count].par_iter().map(|&x| z - x).collect();
            (z, batch_multiplicative_inverse(&diffs))
        })
        .collect()
}

pub(super) fn interpolate_spilled_coset_generic<
    F: TwoAdicField + PrimeField64,
    EF: ExtensionField<F>,
>(
    spilled: &SpilledMatrix,
    h: usize,
    points: &[EF],
    adjusted_weights: &LinearMap<EF, Vec<EF>>,
) -> Vec<Vec<EF>> {
    let width = spilled.width();
    let mut accumulators: Vec<Vec<EF>> = (0..points.len()).map(|_| EF::zero_vec(width)).collect();
    let row_bytes = spilled.row_bytes().max(size_of::<u64>());
    let chunk_rows = (STREAM_BLOCK_BYTES / row_bytes).clamp(1, 1 << 14).min(h);

    for row_start in (0..h).step_by(chunk_rows) {
        let n_rows = (h - row_start).min(chunk_rows);
        let chunk = read_spilled_rows_as::<F>(spilled, row_start, n_rows);
        for (acc, &point) in accumulators.iter_mut().zip(points) {
            let adj_slice = &adjusted_weights.get(&point).unwrap()[row_start..row_start + n_rows];
            let partial = chunk.as_view().columnwise_dot_product(adj_slice);
            for (dst, src) in acc.iter_mut().zip(partial) {
                *dst += src;
            }
        }
    }

    let log_h = log2_strict_usize(h);
    let g_pow_n = F::GENERATOR.exp_power_of_2(log_h);
    let denom_inv = (F::from_usize(h) * g_pow_n).inverse();

    for (evals, &point) in accumulators.iter_mut().zip(points) {
        let z_pow_n = point.exp_power_of_2(log_h);
        let scaling_factor = point * (z_pow_n - g_pow_n) * denom_inv;
        for v in evals.iter_mut() {
            *v *= scaling_factor;
        }
    }

    accumulators
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::ExtVal;
    use p3_field::Field;

    #[test]
    #[ignore = "requires a CUDA device"]
    fn concurrent_host_lde_jobs_match_serial_transforms() {
        let dft = CudaDft::new(0).with_auxiliary_devices(&[]);
        let jobs = (0..32)
            .map(|index| {
                let log_height = 12 + index % 3;
                let width = 1 + index % 4;
                let domain = TwoAdicMultiplicativeCoset::new(
                    Goldilocks::from_usize(1 + index % 5),
                    log_height,
                )
                .unwrap();
                let values = (0..(1 << log_height) * width)
                    .map(|i| Goldilocks::from_usize(i + index))
                    .collect();
                (index, (domain, RowMajorMatrix::new(values, width)))
            })
            .collect_vec();
        let expected = jobs
            .iter()
            .map(|(index, (domain, matrix))| {
                let cpu = Radix2DitParallel::<Goldilocks>::default();
                let output = cpu
                    .coset_lde_batch(matrix.clone(), 2, Goldilocks::GENERATOR / domain.shift())
                    .bit_reverse_rows()
                    .to_row_major_matrix();
                (*index, output)
            })
            .collect_vec();
        assert_eq!(host_coset_lde_jobs(&dft, jobs, 2), expected);
    }

    #[test]
    #[ignore = "requires a CUDA device"]
    fn sequential_host_lde_jobs_match_serial_transforms() {
        let dft = CudaDft::new(0).with_auxiliary_devices(&[]);
        let jobs = (0..16)
            .map(|index| {
                let log_height = 12 + index % 3;
                let width = 1 + index % 4;
                let domain = TwoAdicMultiplicativeCoset::new(
                    Goldilocks::from_usize(1 + index % 5),
                    log_height,
                )
                .unwrap();
                let values = (0..(1 << log_height) * width)
                    .map(|i| Goldilocks::from_usize(i + index))
                    .collect();
                (domain, RowMajorMatrix::new(values, width))
            })
            .collect_vec();
        let expected = jobs
            .iter()
            .map(|(domain, matrix)| {
                let cpu = Radix2DitParallel::<Goldilocks>::default();
                cpu.coset_lde_batch(matrix.clone(), 2, Goldilocks::GENERATOR / domain.shift())
                    .bit_reverse_rows()
                    .to_row_major_matrix()
            })
            .collect_vec();
        let actual = host_coset_lde_jobs_sequential(&dft, jobs.clone(), 2);
        assert_eq!(actual, expected);
        for matrix in &actual {
            assert!(matrix.values.iter().all(|&value| {
                // SAFETY: Goldilocks is transparent over a u64; inspect
                // physical storage without a canonicalizing accessor.
                let raw = unsafe { core::mem::transmute::<Goldilocks, u64>(value) };
                raw < Goldilocks::ORDER_U64
            }));
        }

        // Duplicate inputs must share a single Arc-backed LDE and produce
        // bit-for-bit identical commitments and openings to unshared CPU storage.
        let dup_jobs = vec![jobs[0].clone(), jobs[1].clone(), jobs[0].clone()];
        let shared = host_coset_lde_jobs_sequential_shared(&dft, dup_jobs, 2);
        assert!(std::sync::Arc::ptr_eq(&shared[0], &shared[2]));
        assert!(!std::sync::Arc::ptr_eq(&shared[0], &shared[1]));
        let mmcs = CudaMmcs::new_plain(0, 0);
        let unshared = vec![actual[0].clone(), actual[1].clone(), actual[0].clone()];
        let (exp_cap, exp_data) = mmcs.commit_cpu_storage(unshared);
        let (got_cap, got_data) = mmcs.commit_shared_host_storage(shared);
        assert_eq!(got_cap, exp_cap);
        for idx in [0usize, 3, 17, 128] {
            let exp_open = mmcs.open_batch(idx, &exp_data);
            let got_open = mmcs.open_batch(idx, &got_data);
            assert_eq!(got_open.opened_values, exp_open.opened_values);
            assert_eq!(got_open.opening_proof, exp_open.opening_proof);
        }
    }

    #[test]
    #[ignore = "requires two CUDA devices"]
    fn auxiliary_host_ldes_preserve_matrix_order_cosets_and_canonical_words() {
        let cpu_dft = CudaDft::new(0).with_auxiliary_devices(&[]);
        let gpu_dft = cpu_dft.clone().with_auxiliary_devices(&[1]);
        let representatives = [
            0,
            1,
            Goldilocks::ORDER_U64 - 1,
            Goldilocks::ORDER_U64,
            u64::MAX,
        ];
        let jobs = [
            (7, 10, 33, 5),
            (2, 11, 17, 1),
            (19, 7, 3, 11),
            (5, 12, 9, 7),
            (11, 15, 129, 13),
        ]
        .map(|(index, log_height, width, shift)| {
            let domain =
                TwoAdicMultiplicativeCoset::new(Goldilocks::from_u64(shift), log_height).unwrap();
            let values = (0..(1 << log_height) * width)
                .map(|i| Goldilocks::new(representatives[(i + index) % representatives.len()]))
                .collect();
            (index, (domain, RowMajorMatrix::new(values, width)))
        })
        .to_vec();
        for added_bits in [0, 1, 2] {
            let expected = host_coset_lde_jobs(&cpu_dft, jobs.clone(), added_bits);
            let actual = host_coset_lde_jobs(&gpu_dft, jobs.clone(), added_bits);
            assert_eq!(
                actual.iter().map(|(index, _)| *index).collect_vec(),
                vec![7, 2, 19, 5, 11]
            );
            assert_eq!(actual, expected);
            for (_, matrix) in actual {
                assert!(matrix.values.iter().all(|&value| {
                    // SAFETY: Goldilocks is transparent over a u64; inspect
                    // physical storage without a canonicalizing accessor.
                    let raw = unsafe { core::mem::transmute::<Goldilocks, u64>(value) };
                    raw < Goldilocks::ORDER_U64
                }));
            }
        }
        let (_, (domain, matrix)) = &jobs[0];
        assert!(
            gpu_dft
                .try_coset_lde_batch_host(matrix, 2, Goldilocks::GENERATOR / domain.shift())
                .is_some()
        );
    }

    #[test]
    fn quadratic_norm_inverses_match_extension_inverses() {
        let point_pair = [Goldilocks::from_u64(123), Goldilocks::from_u64(456)];
        let point = ExtVal::from_basis_coefficients_slice(&point_pair).unwrap();
        let coset = Goldilocks::GENERATOR.powers().take(4096).collect_vec();

        for count in [1, 3, 1024, 1025, 4096] {
            let actual = goldilocks_quadratic_inverse_denominators(
                point_pair,
                &coset[..count],
                Goldilocks::from_u64(7),
            );
            let expected = coset[..count].iter().map(|&x| (point - x).inverse());
            for (actual, expected) in actual.iter().zip(expected) {
                assert_eq!(actual, expected.as_basis_coefficients_slice());
            }
        }
    }
}

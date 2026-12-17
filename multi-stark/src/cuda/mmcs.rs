use std::path::{Path, PathBuf};

use p3_commit::{BatchOpening, BatchOpeningRef, Mmcs};
use p3_field::PrimeField64;
use p3_goldilocks::Goldilocks;
use p3_matrix::{Dimensions, Matrix, dense::RowMajorMatrix};
use p3_maybe_rayon::prelude::*;
use p3_merkle_tree::{MerkleTreeError, MerkleTreeMmcs, PrunedMerklePaths};
use p3_symmetric::{CryptographicHasher, MerkleCap};

use super::recompute::{CommittedLde, RecomputeLde, RecomputeTier};
use super::{
    CudaDft, CudaLde, CudaMixedMerkleTree, TruncatedMerkleTree, mixed_lde_open_row,
    mixed_lde_open_row_at_height, mixed_lde_open_rows, mixed_lde_open_rows_at_height,
};
use crate::p3_adapter::blake3_simd;
use crate::p3_adapter::cap::{
    CapValidatingMmcs, verify_merkle_cap_len, verify_merkle_cap_len_for_log_height,
};
use crate::p3_adapter::domain_blake3::{Blake3Domain, DomainBlake3};
use crate::p3_adapter::spill::{
    MerkleDigests, STREAM_BLOCK_BYTES, SpillPackWriter, SpilledMatrix,
    build_merkle_digests_from_height_hashes, build_merkle_digests_from_height_hashes_above,
};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_symmetric::{CompressionFunctionFromHasher, SerializingHasher};

type DomainCompressionFunction = CompressionFunctionFromHasher<DomainBlake3, 2, 32>;
type CpuMmcs = MerkleTreeMmcs<
    Goldilocks,
    u8,
    SerializingHasher<DomainBlake3>,
    DomainCompressionFunction,
    2,
    32,
>;
type CpuData<M> = <CpuMmcs as Mmcs<Goldilocks>>::ProverData<M>;
pub(crate) type DeferredMatrix<M> = Option<(Dimensions, std::thread::JoinHandle<M>)>;
type DeferredWorker<M> = Option<std::sync::Mutex<Option<std::thread::JoinHandle<M>>>>;

#[derive(Clone, Copy)]
pub enum CudaMatrixSource<'a> {
    Resident(&'a CudaLde),
    Host(&'a RowMajorMatrix<Goldilocks>),
    Spilled(&'a SpilledMatrix),
}

#[doc(hidden)]
pub enum HybridMerkleTree {
    Device(CudaMixedMerkleTree),
    Host(MerkleDigests),
    Truncated(TruncatedMerkleTree),
}

impl HybridMerkleTree {
    pub(crate) fn cap(&self, cap_height: usize) -> MerkleCap<Goldilocks, [u8; 32]> {
        match self {
            Self::Device(tree) => {
                assert_eq!(cap_height, 0, "device Merkle tree requires cap_height = 0");
                MerkleCap::new(vec![tree.root()])
            }
            Self::Host(digests) => digests.cap(cap_height),
            Self::Truncated(truncated) => truncated.cap(cap_height),
        }
    }

    pub(crate) fn open_siblings_with(
        &self,
        index: usize,
        cap_height: usize,
        hash_rows: impl FnMut(usize, &[usize]) -> Vec<[u8; 32]>,
    ) -> Vec<[u8; 32]> {
        match self {
            Self::Device(tree) => tree.open_siblings(index),
            Self::Host(digests) => digests.open_single_proof(index, cap_height),
            Self::Truncated(truncated) => truncated.open_single_proof(index, cap_height, hash_rows),
        }
    }

    pub(crate) fn open_pruned_siblings_with(
        &self,
        indices: &[usize],
        cap_height: usize,
        hash_rows: impl FnMut(usize, &[usize]) -> Vec<[u8; 32]>,
    ) -> PrunedMerklePaths<u8, 32> {
        match self {
            Self::Device(tree) => tree.open_pruned_siblings(indices),
            Self::Host(digests) => digests.open_multi_proof(indices, cap_height),
            Self::Truncated(truncated) => {
                truncated.open_multi_proof(indices, cap_height, hash_rows)
            }
        }
    }
}

#[allow(clippy::large_enum_variant)]
pub enum CudaMmcsData<M> {
    Cpu(CpuData<M>),
    Hybrid {
        // Drop resident LDEs before their retained host traces.
        resident: Vec<Option<CudaLde>>,
        resident_active: Vec<std::sync::atomic::AtomicBool>,
        materialize: Box<dyn Fn(&CudaLde) -> M + Send + Sync>,
        materialize_spilled: Box<dyn Fn(&SpilledMatrix) -> M + Send + Sync>,
        committed_matrices: Vec<std::sync::OnceLock<std::sync::Arc<M>>>,
        spilled_matrices: Vec<std::sync::OnceLock<SpilledMatrix>>,
        deferred_matrices: Vec<DeferredWorker<M>>,
        dimensions: Vec<Dimensions>,
        retained_traces: Vec<Option<M>>,
        spilled_traces: std::sync::Mutex<Vec<Option<SpilledMatrix>>>,
        // Matrices with neither a resident, host nor spilled LDE are
        // regenerated from their trace here.
        recompute: RecomputeTier<M>,
        tree: HybridMerkleTree,
    },
    Cuda {
        resident: std::sync::Arc<Vec<CudaLde>>,
        materialize: Option<Box<dyn Fn() -> Vec<M> + Send + Sync>>,
        // `materialize` can own the last Arc to `resident`; drop it before
        // retained host matrices so pinned trace pointers cannot outlive them.
        committed_matrices: std::sync::OnceLock<Vec<M>>,
        retained_traces: std::sync::OnceLock<Vec<M>>,
        tree: CudaMixedMerkleTree,
    },
}

fn hybrid_matrix<'a, M>(
    matrices: &'a [std::sync::OnceLock<std::sync::Arc<M>>],
    deferred: &[DeferredWorker<M>],
    recompute: &RecomputeTier<M>,
    index: usize,
) -> &'a M {
    matrices[index]
        .get_or_init(|| {
            if let Some(matrix) = recompute.materialize(index) {
                return std::sync::Arc::new(matrix);
            }
            let started = std::time::Instant::now();
            let matrix = deferred[index]
                .as_ref()
                .expect("hybrid matrix has neither storage nor deferred computation")
                .lock()
                .expect("deferred matrix lock poisoned")
                .take()
                .expect("deferred matrix worker already consumed")
                .join()
                .expect("deferred matrix worker panicked");
            if super::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] waited for deferred matrix {index}: {:.3}s",
                    started.elapsed().as_secs_f64()
                );
            }
            std::sync::Arc::new(matrix)
        })
        .as_ref()
}

fn hybrid_resident_candidates<M>(
    data: &CudaMmcsData<M>,
    protected_index: Option<usize>,
) -> Vec<(usize, usize, bool)> {
    let CudaMmcsData::Hybrid {
        resident,
        resident_active,
        committed_matrices,
        spilled_matrices,
        ..
    } = data
    else {
        return Vec::new();
    };
    let mut seen_handles = std::collections::HashSet::new();
    resident
        .iter()
        .enumerate()
        .filter_map(|(index, lde)| {
            if protected_index == Some(index) {
                return None;
            }
            let lde = lde.as_ref()?;
            if !resident_active[index].load(std::sync::atomic::Ordering::Acquire) {
                return None;
            }
            // Do not evict a handle shared with the protected index.
            if let Some(p) = protected_index
                && resident[p].as_ref().is_some_and(|pl| pl.ptr_eq(lde))
            {
                return None;
            }
            if !seen_handles.insert(lde.raw_handle()) {
                return None;
            }
            Some((
                index,
                lde.height().saturating_mul(lde.width()),
                committed_matrices[index].get().is_some()
                    || spilled_matrices[index].get().is_some(),
            ))
        })
        .collect()
}

/// Tier-1 headroom reclamation: frees retained 1× device traces on hybrid
/// matrices that keep a host copy or generator fallback, largest first, until
/// `target_free_bytes` is met. Releasing a 1× trace never drops the committed
/// LDE and is cheaper than releasing generator caches or spilling an LDE.
fn release_device_traces<M>(
    device_id: i32,
    data: &CudaMmcsData<M>,
    protected_index: Option<usize>,
    target_free_bytes: usize,
) -> usize {
    let mut free_bytes = super::device_memory_info(device_id).0;
    let CudaMmcsData::Hybrid {
        resident,
        retained_traces,
        ..
    } = data
    else {
        return free_bytes;
    };
    let mut seen_handles = std::collections::HashSet::new();
    let mut candidates: Vec<(usize, usize)> = resident
        .iter()
        .enumerate()
        .filter_map(|(index, lde)| {
            if protected_index == Some(index) {
                return None;
            }
            let lde = lde.as_ref()?;
            if let Some(p) = protected_index
                && resident[p].as_ref().is_some_and(|pl| pl.ptr_eq(lde))
            {
                return None;
            }
            if !lde.has_device_trace() {
                return None;
            }
            if !lde.has_generator() && retained_traces[index].is_none() {
                return None;
            }
            if !seen_handles.insert(lde.raw_handle()) {
                return None;
            }
            Some((index, lde.height().saturating_mul(lde.width())))
        })
        .collect();
    candidates.sort_unstable_by_key(|&(_, cells)| core::cmp::Reverse(cells));
    for (index, _) in candidates {
        if free_bytes >= target_free_bytes {
            break;
        }
        if let Some(lde) = resident[index].as_ref() {
            // SAFETY: admission transitions run between proving stages, and
            // every candidate keeps a host copy or generator fallback.
            unsafe { lde.release_trace() };
            free_bytes = super::device_memory_info(device_id).0;
        }
    }
    free_bytes
}

/// Frees the device caches of generator-backed resident LDEs, one at a time
/// until `target_free_bytes` is met, and returns the free bytes then. A cache
/// is the cheapest headroom there is: the generator rebuilds it from host
/// seeds on demand, whereas an evicted LDE must be materialized and uploaded
/// again.
///
/// Only called when `allow_generator_release` is true (never during pass-1
/// graph-path lookup), so every generator cache in `data` is safe to release,
/// including on a protected LDE whose codeword values remain resident.
fn release_generator_caches<M>(
    device_id: i32,
    data: &CudaMmcsData<M>,
    target_free_bytes: usize,
) -> usize {
    let mut free_bytes = super::device_memory_info(device_id).0;
    let CudaMmcsData::Hybrid { resident, .. } = data else {
        return free_bytes;
    };
    for lde in resident.iter().flatten() {
        if free_bytes >= target_free_bytes {
            break;
        }
        if !lde.has_generator() {
            continue;
        }
        lde.release_generator_device();
        free_bytes = super::device_memory_info(device_id).0;
        // Prefetch-backed generators shed a staged next-shard image before the
        // active shard's resident record; if headroom is still short on a
        // single-generator batch, issue one second release to reclaim the
        // resident record as well.
        if free_bytes < target_free_bytes && lde.has_releasable_resident_generator() {
            lde.release_generator_device();
            free_bytes = super::device_memory_info(device_id).0;
        }
    }
    free_bytes
}

/// Demotes device-backed 1× recompute traces (such as stage-2 lookup traces
/// held via `DeviceTracesRecompute`) to host RAM, largest first, until at
/// least `target_free_bytes` of device memory are free.
fn release_recompute_device_traces<M>(
    device_id: i32,
    data: &CudaMmcsData<M>,
    protected_index: Option<usize>,
    target_free_bytes: usize,
) -> usize {
    let mut free_bytes = super::device_memory_info(device_id).0;
    let CudaMmcsData::Hybrid { recompute, .. } = data else {
        return free_bytes;
    };
    let protected = protected_index.and_then(|idx| recompute.get(idx));
    let mut candidates: Vec<(&RecomputeLde, usize)> = Vec::new();
    for index in 0..recompute.len() {
        if protected_index == Some(index) {
            continue;
        }
        let Some(source) = recompute.get(index) else {
            continue;
        };
        if !source.is_device_backed() {
            continue;
        }
        if protected.is_some_and(|p| p.same_lde(source)) {
            continue;
        }
        if candidates.iter().any(|(existing, _)| existing.same_lde(source)) {
            continue;
        }
        candidates.push((source, source.trace_bytes()));
    }
    candidates.sort_unstable_by_key(|&(_, bytes)| core::cmp::Reverse(bytes));
    for (source, _) in candidates {
        if free_bytes >= target_free_bytes {
            break;
        }
        if source.demote_device_to_host() {
            free_bytes = super::device_memory_info(device_id).0;
        }
    }
    free_bytes
}

fn evict_hybrid_resident<M>(
    data: &CudaMmcsData<M>,
    index: usize,
    spill_dir: Option<&Path>,
    release_generator: bool,
) {
    let CudaMmcsData::Hybrid {
        resident,
        resident_active,
        materialize,
        committed_matrices,
        spilled_matrices,
        retained_traces,
        recompute,
        ..
    } = data
    else {
        panic!("attempted to evict a non-hybrid CUDA commitment");
    };
    let lde = resident[index]
        .as_ref()
        .expect("hybrid resident matrix is missing its LDE");
    // Collect every slot sharing this Arc-backed CudaLde so we materialize or
    // spill once and deactivate all aliases before releasing the device buffer.
    let shared_slots: Vec<usize> = if lde.is_shared() {
        resident
            .iter()
            .enumerate()
            .filter_map(|(j, slot)| slot.as_ref().is_some_and(|o| o.ptr_eq(lde)).then_some(j))
            .collect()
    } else {
        vec![index]
    };
    let needs_backing = shared_slots
        .iter()
        .any(|&j| committed_matrices[j].get().is_none() && spilled_matrices[j].get().is_none());
    let dropped = needs_backing && {
        let trace = shared_slots
            .iter()
            .find_map(|&j| retained_traces[j].as_ref());
        recompute.drop_evicted(&shared_slots, trace, lde)
    };
    if dropped && super::memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] evicted matrix {index} to its trace: height={} width={}",
            lde.height(),
            lde.width()
        );
    }
    if needs_backing && !dropped {
        let matrix_bytes = lde
            .height()
            .saturating_mul(lde.width())
            .saturating_mul(size_of::<Goldilocks>());
        if let Some(dir) = spill_dir
            && !super::host_spill_headroom(lde.device_id, matrix_bytes)
        {
            let mut pack = SpillPackWriter::create(dir);
            let spilled = lde.spill_to_pack(&mut pack);
            pack.flush();
            for &j in &shared_slots {
                let _ = spilled_matrices[j].set(spilled.clone());
            }
        } else {
            let shared = shared_slots
                .iter()
                .find_map(|&j| committed_matrices[j].get().cloned())
                .unwrap_or_else(|| std::sync::Arc::new(materialize(lde)));
            for &j in &shared_slots {
                committed_matrices[j].get_or_init(|| std::sync::Arc::clone(&shared));
            }
        }
    }
    // SAFETY: admission transitions run between proving stages, when no CUDA
    // operation can access this LDE or its trace; all sharing slots are
    // deactivated below before returning.
    unsafe { lde.release_values() };
    if release_generator {
        lde.release_generator_device();
    }
    super::witness::record_lde_spill(
        lde.device_id,
        lde.height() * lde.width() * size_of::<Goldilocks>(),
    );
    for j in shared_slots {
        resident_active[j].store(false, std::sync::atomic::Ordering::Release);
    }
}

impl<M> CudaMmcsData<M> {
    pub(crate) fn resident(&self, index: usize) -> Option<&CudaLde> {
        match self {
            Self::Cuda { resident, .. } => resident.get(index),
            Self::Hybrid {
                resident,
                resident_active,
                ..
            } => {
                if resident_active
                    .get(index)?
                    .load(std::sync::atomic::Ordering::Acquire)
                {
                    resident.get(index)?.as_ref()
                } else {
                    None
                }
            }
            Self::Cpu(_) => None,
        }
    }

    pub(crate) fn spilled_original_trace(&self, index: usize) -> Option<SpilledMatrix> {
        match self {
            Self::Hybrid { spilled_traces, .. } => {
                let guard = spilled_traces.lock().expect("spilled_traces lock poisoned");
                guard.get(index).and_then(Clone::clone)
            }
            Self::Cuda { .. } | Self::Cpu(_) => None,
        }
    }

    pub(crate) fn release_original_traces(&self) {
        if let Self::Hybrid { spilled_traces, .. } = self {
            let mut guard = spilled_traces.lock().expect("spilled_traces lock poisoned");
            guard.clear();
        }
    }

    /// Frees every remaining 1× device trace attached to resident LDEs once
    /// stage-2 lookup construction has finished reading them.
    pub(crate) fn release_all_device_traces(&self) {
        match self {
            Self::Hybrid { resident, .. } => {
                for lde in resident.iter().flatten() {
                    if lde.has_device_trace() {
                        // SAFETY: called after stage-2 lookup construction has
                        // completed synchronously; no CUDA kernel reads 1×
                        // traces in subsequent quotient or FRI phases.
                        unsafe { lde.release_trace() };
                    }
                }
            }
            Self::Cuda { resident, .. } => {
                for lde in resident.iter() {
                    if lde.has_device_trace() {
                        // SAFETY: same as above.
                        unsafe { lde.release_trace() };
                    }
                }
            }
            Self::Cpu(_) => {}
        }
    }
}

impl<M> CudaMmcsData<M> {
    #[cfg(test)]
    pub(crate) const fn has_truncated_tree(&self) -> bool {
        matches!(
            self,
            Self::Hybrid {
                tree: HybridMerkleTree::Truncated(truncated),
                ..
            } if truncated.drop_levels() > 0
        )
    }

    /// The source regenerating matrix `index`, when the commitment keeps no
    /// resident, host or spilled copy of its LDE.
    pub(crate) fn recompute_source(&self, index: usize) -> Option<&RecomputeLde> {
        match self {
            Self::Hybrid {
                recompute,
                committed_matrices,
                ..
            } => recompute
                .get(index)
                .filter(|_| committed_matrices[index].get().is_none()),
            Self::Cpu(_) | Self::Cuda { .. } => None,
        }
    }
}

impl CudaMmcsData<RowMajorMatrix<Goldilocks>> {
    /// Why matrix `index` does or does not serve its trace from the device,
    /// for diagnostics.
    pub(crate) fn resident_trace_diagnostics(&self, index: usize) -> String {
        match self {
            Self::Hybrid {
                resident,
                resident_active,
                retained_traces,
                committed_matrices,
                ..
            } => {
                let lde = resident.get(index).and_then(Option::as_ref);
                format!(
                    "hybrid(resident={} active={:?} device_trace={:?} generator={:?} retained={:?} host_lde={:?} recompute={})",
                    lde.is_some(),
                    resident_active
                        .get(index)
                        .map(|active| active.load(std::sync::atomic::Ordering::Acquire)),
                    lde.map(CudaLde::has_device_trace),
                    lde.map(CudaLde::has_generator),
                    retained_traces.get(index).map(Option::is_some),
                    committed_matrices
                        .get(index)
                        .map(|cell| cell.get().is_some()),
                    self.recompute_source(index).is_some(),
                )
            }
            Self::Cuda { resident, .. } => format!("cuda(resident={})", index < resident.len()),
            Self::Cpu(_) => "cpu".into(),
        }
    }

    /// Whether [`Self::resident_with_trace`] returns an LDE for this matrix,
    /// without attaching anything. A hybrid LDE qualifies while its values are
    /// resident, and after a spill as long as it can regenerate its trace from
    /// a generator or a retained host trace. Admission decisions that size a
    /// budget for the graph kernel must use this predicate, so that the budget
    /// and the kernel that then runs agree.
    pub(crate) fn has_resident_with_trace(&self, index: usize) -> bool {
        match self {
            Self::Cuda {
                resident,
                retained_traces,
                ..
            } => {
                let Some(lde) = resident.get(index) else {
                    return false;
                };
                lde.has_device_trace()
                    || lde.has_generator()
                    || retained_traces
                        .get()
                        .is_some_and(|retained| index < retained.len())
            }
            Self::Hybrid {
                resident,
                resident_active,
                retained_traces,
                ..
            } => {
                if self.recompute_source(index).is_some() {
                    return true;
                }
                let Some(Some(lde)) = resident.get(index) else {
                    return false;
                };
                let (Some(active), Some(retained)) =
                    (resident_active.get(index), retained_traces.get(index))
                else {
                    return false;
                };
                (active.load(std::sync::atomic::Ordering::Acquire) && lde.has_device_trace())
                    || lde.has_generator()
                    || retained.is_some()
            }
            Self::Cpu(_) => false,
        }
    }

    /// Device bytes the graph lookup over matrix `index` may allocate to
    /// regenerate its trace; see [`CudaLde::regeneration_bytes`]. A spilled
    /// hybrid LDE keeps its generator and counts too.
    pub(crate) fn regeneration_bytes(&self, index: usize) -> usize {
        let lde = match self {
            Self::Cuda { resident, .. } => resident.get(index),
            Self::Hybrid { resident, .. } => resident.get(index).and_then(Option::as_ref),
            Self::Cpu(_) => None,
        };
        lde.map_or(0, CudaLde::regeneration_bytes)
    }

    /// The resident LDE together with a retained host copy of its trace, if
    /// any, for readers that take the original trace without attaching it to
    /// the LDE. Unlike [`Self::resident_with_trace`] this never mutates the
    /// LDE, so it is safe on data shared across concurrent proofs, such as a
    /// preprocessed commitment. Returns `None` unless the trace is available
    /// on the device or as that host copy.
    /// [`Self::resident_with_host_trace`], falling back to `trace` as the
    /// host trace of a resident LDE that keeps none of its own, such as a
    /// preprocessed table its circuit holds. `trace` must be the matrix
    /// committed at `index`.
    pub(crate) fn resident_with_trace_or<'a>(
        &'a self,
        index: usize,
        trace: Option<&'a RowMajorMatrix<Goldilocks>>,
    ) -> Option<(&'a CudaLde, Option<&'a RowMajorMatrix<Goldilocks>>)> {
        if let Some(found) = self.resident_with_host_trace(index) {
            return Some(found);
        }
        let trace = trace?;
        let lde = match self {
            Self::Cuda { resident, .. } => resident.get(index)?,
            Self::Hybrid { resident, .. } => resident.get(index)?.as_ref()?,
            Self::Cpu(_) => return None,
        };
        (trace.width() == lde.width && trace.height() > 0 && lde.height() % trace.height() == 0)
            .then_some((lde, Some(trace)))
    }

    pub(crate) fn resident_with_host_trace(
        &self,
        index: usize,
    ) -> Option<(&CudaLde, Option<&RowMajorMatrix<Goldilocks>>)> {
        if let Some(source) = self.recompute_source(index) {
            return Some((source.trace_view(), Some(&**source.trace())));
        }
        let (lde, host) = match self {
            Self::Cuda {
                resident,
                retained_traces,
                ..
            } => (
                resident.get(index)?,
                retained_traces
                    .get()
                    .and_then(|retained| retained.get(index)),
            ),
            Self::Hybrid {
                resident,
                retained_traces,
                ..
            } => (
                resident.get(index)?.as_ref()?,
                retained_traces.get(index)?.as_ref(),
            ),
            Self::Cpu(_) => return None,
        };
        (lde.has_device_trace() || host.is_some()).then_some((lde, host))
    }

    pub(crate) fn resident_with_trace(&self, index: usize) -> Option<&CudaLde> {
        if let Some(source) = self.recompute_source(index) {
            return Some(source.trace_view());
        }
        match self {
            Self::Cuda {
                resident,
                retained_traces,
                ..
            } => {
                let lde = resident.get(index)?;
                if let Some(retained) = retained_traces.get() {
                    // SAFETY: the matrix is retained in this prover data and
                    // drops after every Arc owner of `resident`. This proving
                    // path serializes attachment changes with CUDA use.
                    unsafe { lde.attach_trace(retained.get(index)?) };
                } else if !lde.has_device_trace() && !lde.has_generator() {
                    return None;
                }
                Some(lde)
            }
            Self::Hybrid {
                resident,
                resident_active,
                retained_traces,
                ..
            } => {
                let lde = resident.get(index)?.as_ref()?;
                let has_active_device_trace = resident_active
                    .get(index)?
                    .load(std::sync::atomic::Ordering::Acquire)
                    && lde.has_device_trace();
                if !has_active_device_trace
                    && !lde.has_generator()
                    && retained_traces.get(index)?.is_none()
                {
                    return None;
                }
                if let Some(trace) = retained_traces.get(index)?.as_ref() {
                    // SAFETY: the trace is owned by this prover data and drops
                    // after the resident LDE which holds the registered pointer.
                    unsafe { lde.attach_trace(trace) };
                }
                Some(lde)
            }
            Self::Cpu(_) => None,
        }
    }
}

#[cfg(test)]
pub(crate) fn hash_cpu_height_groups<F: p3_field::Field>(
    matrices: &[Option<RowMajorMatrix<F>>],
) -> Vec<(usize, Vec<[u8; 32]>)> {
    let mut groups = std::collections::BTreeMap::<usize, Vec<&RowMajorMatrix<F>>>::new();
    for matrix in matrices.iter().flatten() {
        groups.entry(matrix.height()).or_default().push(matrix);
    }
    groups
        .into_iter()
        .map(|(height, matrices)| {
            let hasher = SerializingHasher::new(DomainBlake3::new(Blake3Domain::Plain));
            let digests = (0..height)
                .into_par_iter()
                .map(|row| {
                    hasher.hash_iter(matrices.iter().flat_map(|matrix| matrix.row(row).unwrap()))
                })
                .collect();
            (height, digests)
        })
        .collect()
}

/// The CUDA BLAKE3 leaf kernel streams multi-chunk rows through a bounded CV
/// stack up to 1 MiB (`131_072` Goldilocks columns) per row, and a mixed
/// tree's leaf row at a height is every matrix of that height side by side.
/// A height group whose rows are wider than that is hashed on the host and
/// enters the tree as a digest group; the device still builds the rest of the
/// tree.
pub(crate) const MAX_DEVICE_LEAF_ROW_BYTES: usize = 1024 * 1024;

/// The heights whose concatenated leaf row exceeds
/// [`MAX_DEVICE_LEAF_ROW_BYTES`], and so must be hashed on the host.
pub(crate) fn host_hashed_heights(
    dimensions: impl IntoIterator<Item = Dimensions>,
) -> std::collections::BTreeSet<usize> {
    let mut row_bytes = std::collections::BTreeMap::<usize, usize>::new();
    for dimensions in dimensions {
        *row_bytes.entry(dimensions.height).or_default() +=
            dimensions.width * size_of::<Goldilocks>();
    }
    row_bytes
        .into_iter()
        .filter(|(_, bytes)| *bytes > MAX_DEVICE_LEAF_ROW_BYTES)
        .map(|(height, _)| height)
        .collect()
}

pub(crate) fn hash_host_only_height_groups<F: PrimeField64>(
    matrices: &[Option<RowMajorMatrix<F>>],
    resident: &[Option<&CudaLde>],
    deferred_dimensions: &[Option<Dimensions>],
    prehashed_heights: &std::collections::BTreeSet<usize>,
    leaf_domain: Blake3Domain,
) -> Vec<(usize, Vec<[u8; 32]>)> {
    assert_eq!(matrices.len(), resident.len());
    assert_eq!(matrices.len(), deferred_dimensions.len());
    let mut groups = std::collections::BTreeMap::<usize, Vec<usize>>::new();
    for (index, ((matrix, lde), deferred)) in matrices
        .iter()
        .zip(resident)
        .zip(deferred_dimensions)
        .enumerate()
    {
        assert!(
            usize::from(matrix.is_some())
                + usize::from(lde.is_some())
                + usize::from(deferred.is_some())
                == 1,
            "every partitioned matrix must have exactly one storage backend"
        );
        let height = matrix.as_ref().map_or_else(
            || {
                lde.as_ref()
                    .map_or_else(|| deferred.unwrap().height, |lde| lde.height())
            },
            Matrix::height,
        );
        assert!(
            deferred.is_none() || prehashed_heights.contains(&height),
            "a deferred matrix requires a pre-hashed height group"
        );
        groups.entry(height).or_default().push(index);
    }

    let hasher = SerializingHasher::new(DomainBlake3::new(leaf_domain));
    groups
        .into_iter()
        .filter_map(|(height, indices)| {
            if prehashed_heights.contains(&height)
                || indices.iter().any(|&index| resident[index].is_some())
            {
                // CUDA hashes fully resident groups directly and assembles mixed
                // groups from resident and mapped host columns in bounded chunks.
                return None;
            }
            let sources = indices
                .iter()
                .map(|&index| matrices[index].as_ref().unwrap())
                .collect::<Vec<_>>();
            let digests = (0..height)
                .into_par_iter()
                .map(|row| {
                    hasher.hash_iter(sources.iter().flat_map(|matrix| matrix.row(row).unwrap()))
                })
                .collect();
            Some((height, digests))
        })
        .collect()
}

fn hybrid_max_height(dimensions: &[Dimensions]) -> usize {
    dimensions
        .iter()
        .map(|dimensions| dimensions.height)
        .max()
        .unwrap()
}

#[allow(clippy::too_many_arguments)]
fn hybrid_open_row<M: Matrix<Goldilocks>>(
    resident: &[Option<CudaLde>],
    resident_active: &[std::sync::atomic::AtomicBool],
    matrices: &[std::sync::OnceLock<std::sync::Arc<M>>],
    spilled: &[std::sync::OnceLock<SpilledMatrix>],
    deferred: &[DeferredWorker<M>],
    recompute: &RecomputeTier<M>,
    dimensions: &[Dimensions],
    index: usize,
) -> Vec<Vec<Goldilocks>> {
    let max_height = hybrid_max_height(dimensions);
    assert!(index < max_height, "MMCS opening index out of bounds");
    let active_ldes = resident
        .iter()
        .zip(resident_active)
        .filter_map(|(resident, active)| {
            active
                .load(std::sync::atomic::Ordering::Acquire)
                .then_some(resident.as_ref())
                .flatten()
        })
        .collect::<Vec<_>>();
    let mut gpu_rows = if !active_ldes.is_empty() {
        mixed_lde_open_row_at_height(active_ldes, max_height, index).into_iter()
    } else {
        Vec::new().into_iter()
    };
    let mut recomputed = recomputed_rows(
        recompute,
        (0..dimensions.len()).filter(|&matrix_index| matrices[matrix_index].get().is_none()),
        dimensions.len(),
        |source| vec![index >> (max_height.trailing_zeros() - source.height().trailing_zeros())],
    );
    resident
        .iter()
        .zip(resident_active)
        .enumerate()
        .map(|(matrix_index, (resident, active))| {
            if resident.is_some() && active.load(std::sync::atomic::Ordering::Acquire) {
                gpu_rows.next().unwrap()
            } else if let Some(sp) = spilled[matrix_index].get() {
                let row = index >> (max_height.trailing_zeros() - sp.height().trailing_zeros());
                sp.read_row(row)
            } else if let Some(mut rows) = recomputed[matrix_index].take() {
                rows.pop().expect("one recomputed row")
            } else {
                let matrix = hybrid_matrix(matrices, deferred, recompute, matrix_index);
                let row = index >> (max_height.trailing_zeros() - matrix.height().trailing_zeros());
                matrix.row(row).unwrap().into_iter().collect()
            }
        })
        .collect()
}

/// Rows of every recomputed matrix in `selected`, for the row indices
/// `rows_of(source)` gives at its own height. Matrices regenerated from one
/// shared LDE share one regeneration.
pub(super) fn recomputed_rows<M>(
    recompute: &RecomputeTier<M>,
    selected: impl IntoIterator<Item = usize>,
    count: usize,
    rows_of: impl Fn(&RecomputeLde) -> Vec<usize>,
) -> Vec<Option<Vec<Vec<Goldilocks>>>> {
    let mut out: Vec<Option<Vec<Vec<Goldilocks>>>> = (0..count).map(|_| None).collect();
    let selected: Vec<usize> = selected
        .into_iter()
        .filter(|&index| recompute.get(index).is_some())
        .collect();
    let mut done = vec![false; selected.len()];
    for (pos, &index) in selected.iter().enumerate() {
        if done[pos] {
            continue;
        }
        let source = recompute.get(index).expect("selected recomputed matrix");
        let indices = rows_of(source);
        let values = source.rows(&indices);
        for (other_pos, &other) in selected.iter().enumerate().skip(pos + 1) {
            if !done[other_pos]
                && recompute
                    .get(other)
                    .is_some_and(|candidate| candidate.same_lde(source))
            {
                done[other_pos] = true;
                out[other] = Some(values.clone());
            }
        }
        done[pos] = true;
        out[index] = Some(values);
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn hybrid_open_rows<M: Matrix<Goldilocks>>(
    resident: &[Option<CudaLde>],
    resident_active: &[std::sync::atomic::AtomicBool],
    matrices: &[std::sync::OnceLock<std::sync::Arc<M>>],
    spilled: &[std::sync::OnceLock<SpilledMatrix>],
    deferred: &[DeferredWorker<M>],
    recompute: &RecomputeTier<M>,
    dimensions: &[Dimensions],
    indices: &[usize],
) -> Vec<Vec<Vec<Goldilocks>>> {
    if indices.is_empty() {
        return Vec::new();
    }
    let max_height = hybrid_max_height(dimensions);
    assert!(indices.iter().all(|&index| index < max_height));
    let active_ldes = resident
        .iter()
        .zip(resident_active)
        .filter_map(|(resident, active)| {
            active
                .load(std::sync::atomic::Ordering::Acquire)
                .then_some(resident.as_ref())
                .flatten()
        })
        .collect::<Vec<_>>();
    let mut gpu_queries = if !active_ldes.is_empty() {
        mixed_lde_open_rows_at_height(active_ldes, max_height, indices).into_iter()
    } else {
        (0..indices.len())
            .map(|_| Vec::new())
            .collect::<Vec<_>>()
            .into_iter()
    };
    let mut recomputed: Vec<Option<std::vec::IntoIter<Vec<Goldilocks>>>> = recomputed_rows(
        recompute,
        (0..dimensions.len()).filter(|&matrix_index| matrices[matrix_index].get().is_none()),
        dimensions.len(),
        |source| {
            let shift = max_height.trailing_zeros() - source.height().trailing_zeros();
            indices.iter().map(|&index| index >> shift).collect()
        },
    )
    .into_iter()
    .map(|rows| rows.map(IntoIterator::into_iter))
    .collect();
    indices
        .iter()
        .map(|&index| {
            let mut gpu_rows = gpu_queries.next().unwrap().into_iter();
            resident
                .iter()
                .zip(resident_active)
                .enumerate()
                .map(|(matrix_index, (resident, active))| {
                    if resident.is_some() && active.load(std::sync::atomic::Ordering::Acquire) {
                        gpu_rows.next().unwrap()
                    } else if let Some(sp) = spilled[matrix_index].get() {
                        let row =
                            index >> (max_height.trailing_zeros() - sp.height().trailing_zeros());
                        sp.read_row(row)
                    } else if let Some(rows) = recomputed[matrix_index].as_mut() {
                        rows.next().expect("one recomputed row per index")
                    } else {
                        let matrix = hybrid_matrix(matrices, deferred, recompute, matrix_index);
                        let row = index
                            >> (max_height.trailing_zeros() - matrix.height().trailing_zeros());
                        matrix.row(row).unwrap().into_iter().collect()
                    }
                })
                .collect()
        })
        .collect()
}

/// Gathers `rows` across all matrices in a hybrid commitment whose height
/// equals `height` (in ascending matrix index order) and hashes each
/// concatenated row under `leaf_domain`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn hybrid_hash_height_rows<M: Matrix<Goldilocks>>(
    resident: &[Option<CudaLde>],
    resident_active: &[std::sync::atomic::AtomicBool],
    matrices: &[std::sync::OnceLock<std::sync::Arc<M>>],
    spilled: &[std::sync::OnceLock<SpilledMatrix>],
    deferred: &[DeferredWorker<M>],
    recompute: &RecomputeTier<M>,
    dimensions: &[Dimensions],
    leaf_domain: Blake3Domain,
    height: usize,
    rows: &[usize],
) -> Vec<[u8; 32]> {
    if rows.is_empty() {
        return Vec::new();
    }
    let group: Vec<usize> = dimensions
        .iter()
        .enumerate()
        .filter_map(|(idx, dim)| (dim.height == height).then_some(idx))
        .collect();
    assert!(
        !group.is_empty(),
        "no matrices at requested height {height}"
    );
    let total_width: usize = group.iter().map(|&idx| dimensions[idx].width).sum();

    let mut active_ldes = Vec::new();
    let mut gpu_slot: Vec<Option<usize>> = Vec::with_capacity(group.len());
    for &idx in &group {
        if let Some(lde) = resident[idx].as_ref()
            && resident_active[idx].load(std::sync::atomic::Ordering::Acquire)
        {
            gpu_slot.push(Some(active_ldes.len()));
            active_ldes.push(lde);
        } else {
            gpu_slot.push(None);
        }
    }

    let gpu_rows = if active_ldes.is_empty() {
        Vec::new()
    } else {
        mixed_lde_open_rows_at_height(active_ldes, height, rows)
    };

    let recomputed = recomputed_rows(
        recompute,
        group
            .iter()
            .zip(&gpu_slot)
            .filter(|&(&index, slot)| {
                slot.is_none() && spilled[index].get().is_none() && matrices[index].get().is_none()
            })
            .map(|(&index, _)| index),
        dimensions.len(),
        |_| rows.to_vec(),
    );

    let mut per_row_vals: Vec<Vec<Goldilocks>> = Vec::with_capacity(rows.len());
    for (row_pos, &row) in rows.iter().enumerate() {
        let mut concat = Vec::with_capacity(total_width);
        for (&matrix_index, &slot) in group.iter().zip(&gpu_slot) {
            if let Some(slot) = slot {
                concat.extend_from_slice(&gpu_rows[row_pos][slot]);
            } else if let Some(sp) = spilled[matrix_index].get() {
                concat.extend_from_slice(&sp.read_row(row));
            } else if let Some(recomputed) = &recomputed[matrix_index] {
                concat.extend_from_slice(&recomputed[row_pos]);
            } else {
                let matrix = hybrid_matrix(matrices, deferred, recompute, matrix_index);
                concat.extend(matrix.row(row).unwrap());
            }
        }
        per_row_vals.push(concat);
    }

    let hasher = SerializingHasher::new(DomainBlake3::new(leaf_domain));
    per_row_vals
        .into_par_iter()
        .map(|vals| hasher.hash_iter(vals))
        .collect()
}

/// Leaf digests of a height group of `h`-row host matrices, packing each
/// distinct `Arc` once per row block.
fn hash_shared_host_height_group(
    matrices: &[&std::sync::Arc<RowMajorMatrix<Goldilocks>>],
    h: usize,
    leaf_domain: Blake3Domain,
) -> Vec<[u8; 32]> {
    let total_row_bytes: usize = matrices
        .iter()
        .map(|matrix| matrix.width() * size_of::<Goldilocks>())
        .sum();
    let block_rows = (STREAM_BLOCK_BYTES / total_row_bytes.max(size_of::<u64>()))
        .clamp(1, 1 << 14)
        .min(h.max(1));
    // SAFETY: `hash_raw_multi_rows_uninit` initializes every element of `dst`.
    unsafe {
        blake3_simd::alloc_and_fill_digests(h, h, |dst| {
            for start in (0..h).step_by(block_rows) {
                let n_rows = (h - start).min(block_rows);
                let mut packed_cache: Vec<(usize, Vec<u8>)> = Vec::new();
                let blocks: Vec<(Vec<u8>, usize)> = matrices
                    .iter()
                    .map(|matrix| {
                        let row_bytes = matrix.width() * size_of::<Goldilocks>();
                        let ptr = std::sync::Arc::as_ptr(matrix) as usize;
                        let raw = if let Some((_, existing)) =
                            packed_cache.iter().find(|(p, _)| *p == ptr)
                        {
                            existing.clone()
                        } else {
                            let bytes = pack_host_matrix_rows(matrix, start, n_rows);
                            packed_cache.push((ptr, bytes.clone()));
                            bytes
                        };
                        (raw, row_bytes)
                    })
                    .collect();
                blake3_simd::hash_raw_multi_rows_uninit(
                    &blocks,
                    &mut dst[start..start + n_rows],
                    leaf_domain,
                );
            }
        })
    }
}

impl CudaMmcs {
    /// Commits LDEs that are each either kept in host memory or regenerated
    /// from their trace on demand. All matrices of one height must be kept
    /// the same way.
    pub(crate) fn commit_recompute_storage(
        &self,
        ldes: Vec<CommittedLde>,
    ) -> (
        MerkleCap<Goldilocks, [u8; 32]>,
        CudaMmcsData<RowMajorMatrix<Goldilocks>>,
    ) {
        let count = ldes.len();
        let dimensions: Vec<Dimensions> = ldes.iter().map(CommittedLde::dimensions).collect();
        let heights: Vec<usize> = dimensions.iter().map(|d| d.height).collect();
        let leaf_domain = self.leaf_domain;
        let row_count = heights.iter().copied().max().expect("No matrices given?");
        let drop_levels = TruncatedMerkleTree::choose_drop_levels(
            row_count,
            self.cap_height,
            super::recompute::recompute_tree_bytes(),
        );
        let hash_group = |h: usize, group: &[usize]| -> Vec<[u8; 32]> {
            let stored: Vec<&std::sync::Arc<RowMajorMatrix<Goldilocks>>> = group
                .iter()
                .filter_map(|&idx| match &ldes[idx] {
                    CommittedLde::Stored(matrix) => Some(matrix),
                    CommittedLde::Recompute(_) => None,
                })
                .collect();
            if stored.len() == group.len() {
                return hash_shared_host_height_group(&stored, h, leaf_domain);
            }
            assert!(
                stored.is_empty(),
                "a Merkle height group mixes stored and recomputed LDEs"
            );
            let sources: Vec<&RecomputeLde> = group
                .iter()
                .filter_map(|&idx| match &ldes[idx] {
                    CommittedLde::Recompute(source) => Some(source),
                    CommittedLde::Stored(_) => None,
                })
                .collect();
            super::recompute::hash_height_group(&sources, leaf_domain)
        };
        let tree_vram_needed = row_count
            .saturating_mul(64)
            .saturating_add(super::minimum_free_bytes())
            .saturating_add(128 << 20);
        let mut groups_by_height: std::collections::BTreeMap<usize, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (idx, &h) in heights.iter().enumerate() {
            groups_by_height.entry(h).or_default().push(idx);
        }
        let total_digest_bytes: usize = groups_by_height
            .keys()
            .fold(0usize, |acc, &h| acc.saturating_add(h.saturating_mul(32)));
        let can_gpu_tree = heights.iter().all(|h| h.is_power_of_two())
            && row_count <= usize::MAX / 96
            && super::device_memory_info(self.device_id).0
                >= tree_vram_needed.saturating_add(total_digest_bytes);
        let tree = if can_gpu_tree {
            let mut dev_digest_groups: Vec<(usize, super::CudaDigests)> =
                Vec::with_capacity(groups_by_height.len());
            for (h, group) in groups_by_height.into_iter().rev() {
                let all_recompute = group
                    .iter()
                    .all(|&idx| matches!(&ldes[idx], CommittedLde::Recompute(_)));
                let dev_digests = if all_recompute {
                    let sources: Vec<&RecomputeLde> = group
                        .iter()
                        .map(|&idx| match &ldes[idx] {
                            CommittedLde::Recompute(source) => source,
                            CommittedLde::Stored(_) => unreachable!(),
                        })
                        .collect();
                    super::recompute::hash_height_group_device(&sources, leaf_domain)
                } else {
                    None
                };
                let dev_digests = dev_digests.unwrap_or_else(|| {
                    let host_digests = hash_group(h, &group);
                    assert_eq!(host_digests.len(), h);
                    super::CudaDigests::from_host(self.device_id, &host_digests)
                });
                dev_digest_groups.push((h, dev_digests));
            }
            if super::device_memory_info(self.device_id).0 >= tree_vram_needed {
                let dev_tree = CudaMixedMerkleTree::from_device_digests(
                    self.device_id,
                    &dev_digest_groups,
                    self.is_domain_v6(),
                );
                drop(dev_digest_groups);
                if drop_levels == 0
                    && self.cap_height == 0
                    && row_count.saturating_mul(64) <= (4usize << 30)
                {
                    HybridMerkleTree::Device(dev_tree)
                } else {
                    let truncated = dev_tree.extract_truncated(
                        dimensions.clone(),
                        self.cap_height,
                        super::recompute::recompute_tree_bytes(),
                        self.is_domain_v6(),
                    );
                    drop(dev_tree);
                    HybridMerkleTree::Truncated(truncated)
                }
            } else {
                let mut prehashed: std::collections::HashMap<usize, Vec<[u8; 32]>> =
                    dev_digest_groups
                        .into_iter()
                        .map(|(h, d)| (h, d.to_host()))
                        .collect();
                let digests = build_merkle_digests_from_height_hashes_above(
                    &heights,
                    |h, _| {
                        prehashed
                            .remove(&h)
                            .expect("prehashed height group missing")
                    },
                    self.compress_domain(),
                    drop_levels,
                );
                if drop_levels == 0 {
                    HybridMerkleTree::Host(digests)
                } else {
                    HybridMerkleTree::Truncated(TruncatedMerkleTree::from_upper_layers(
                        &digests,
                        row_count,
                        drop_levels,
                        dimensions.clone(),
                        self.is_domain_v6(),
                    ))
                }
            }
        } else {
            let digests = build_merkle_digests_from_height_hashes_above(
                &heights,
                hash_group,
                self.compress_domain(),
                drop_levels,
            );
            // Openings rehash the dropped subtrees from regenerated rows.
            if drop_levels == 0 {
                HybridMerkleTree::Host(digests)
            } else {
                HybridMerkleTree::Truncated(TruncatedMerkleTree::from_upper_layers(
                    &digests,
                    row_count,
                    drop_levels,
                    dimensions.clone(),
                    self.is_domain_v6(),
                ))
            }
        };
        let commitment = tree.cap(self.cap_height);
        let mut committed_matrices = Vec::with_capacity(count);
        let mut sources = Vec::with_capacity(count);
        for lde in ldes {
            let cell = std::sync::OnceLock::new();
            match lde {
                CommittedLde::Stored(matrix) => {
                    cell.set(matrix).expect("fresh shared host matrix cell");
                    sources.push(None);
                }
                CommittedLde::Recompute(source) => sources.push(Some(source)),
            }
            committed_matrices.push(cell);
        }
        (
            commitment,
            CudaMmcsData::Hybrid {
                resident: (0..count).map(|_| None).collect(),
                resident_active: (0..count)
                    .map(|_| std::sync::atomic::AtomicBool::new(false))
                    .collect(),
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices,
                spilled_matrices: (0..count).map(|_| std::sync::OnceLock::new()).collect(),
                recompute: RecomputeTier::new(sources, Box::new(RecomputeLde::materialize)),
                deferred_matrices: (0..count).map(|_| None).collect(),
                dimensions,
                retained_traces: (0..count).map(|_| None).collect(),
                spilled_traces: std::sync::Mutex::new(Vec::new()),
                tree,
            },
        )
    }

    /// Commits recomputable LDEs while reusing a retained [`TruncatedMerkleTree`]
    /// verified by a fast multi-height spot check, falling back to full
    /// [`Self::commit_recompute_storage`] if any checked row disagrees.
    pub(crate) fn commit_recompute_with_retained_tree(
        &self,
        ldes: Vec<CommittedLde>,
        truncated: TruncatedMerkleTree,
    ) -> (
        MerkleCap<Goldilocks, [u8; 32]>,
        CudaMmcsData<RowMajorMatrix<Goldilocks>>,
    ) {
        let count = ldes.len();
        let dimensions: Vec<Dimensions> = ldes.iter().map(CommittedLde::dimensions).collect();
        let fallback_ldes = ldes.clone();
        let resident: Vec<Option<CudaLde>> = (0..count).map(|_| None).collect();
        let resident_active: Vec<std::sync::atomic::AtomicBool> = (0..count)
            .map(|_| std::sync::atomic::AtomicBool::new(false))
            .collect();
        let mut committed_matrices = Vec::with_capacity(count);
        let mut sources = Vec::with_capacity(count);
        for lde in ldes {
            let cell = std::sync::OnceLock::new();
            match lde {
                CommittedLde::Stored(matrix) => {
                    cell.set(matrix).expect("fresh shared host matrix cell");
                    sources.push(None);
                }
                CommittedLde::Recompute(source) => sources.push(Some(source)),
            }
            committed_matrices.push(cell);
        }
        let spilled_matrices: Vec<std::sync::OnceLock<SpilledMatrix>> =
            (0..count).map(|_| std::sync::OnceLock::new()).collect();
        let deferred_matrices: Vec<DeferredWorker<RowMajorMatrix<Goldilocks>>> =
            (0..count).map(|_| None).collect();
        let recompute = RecomputeTier::new(sources, Box::new(RecomputeLde::materialize));
        let spot_ok = truncated.dimensions() == dimensions.as_slice()
            && truncated.domain_v6() == self.is_domain_v6()
            && truncated.drop_levels() <= truncated.levels().saturating_sub(self.cap_height)
            && truncated.verify_spot_check(|height, rows| {
                hybrid_hash_height_rows(
                    &resident,
                    &resident_active,
                    &committed_matrices,
                    &spilled_matrices,
                    &deferred_matrices,
                    &recompute,
                    &dimensions,
                    self.leaf_domain,
                    height,
                    rows,
                )
            });
        if spot_ok {
            if super::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] recompute stage1 reused retained truncated Merkle tree: rows={} drop_levels={}",
                    truncated.row_count(),
                    truncated.drop_levels(),
                );
            }
            let commitment = truncated.cap(self.cap_height);
            return (
                commitment,
                CudaMmcsData::Hybrid {
                    resident,
                    resident_active,
                    materialize: Box::new(CudaLde::to_row_major_matrix),
                    materialize_spilled: Box::new(SpilledMatrix::read_all),
                    committed_matrices,
                    spilled_matrices,
                    recompute,
                    deferred_matrices: (0..count).map(|_| None).collect(),
                    dimensions,
                    retained_traces: (0..count).map(|_| None).collect(),
                    spilled_traces: std::sync::Mutex::new(Vec::new()),
                    tree: HybridMerkleTree::Truncated(truncated),
                },
            );
        }
        self.commit_recompute_storage(fallback_ldes)
    }

    /// Commits round-one header-only stage-1 traces in recompute mode directly
    /// from GPU-generated 1× traces when each height group fits in VRAM,
    /// falling back to host materialization per height group when needed.
    pub(crate) fn commit_recompute_header_only(
        &self,
        dft: &CudaDft,
        evaluations: Vec<(
            TwoAdicMultiplicativeCoset<Goldilocks>,
            crate::witness::TraceSource<Goldilocks>,
        )>,
        log_blowup: usize,
    ) -> (
        MerkleCap<Goldilocks, [u8; 32]>,
        CudaMmcsData<RowMajorMatrix<Goldilocks>>,
    ) {
        use p3_field::Field as _;

        let started = std::time::Instant::now();
        let count = evaluations.len();
        let blowup_u32 = u32::try_from(log_blowup).expect("LDE blowup exceeds u32");
        let dimensions: Vec<Dimensions> = evaluations
            .iter()
            .map(|(_, source)| Dimensions {
                width: source.width(),
                height: source
                    .height()
                    .checked_shl(blowup_u32)
                    .expect("LDE height overflow"),
            })
            .collect();
        let heights: Vec<usize> = dimensions.iter().map(|d| d.height).collect();
        let row_count = heights.iter().copied().max().expect("No matrices given?");
        let drop_levels = TruncatedMerkleTree::choose_drop_levels(
            row_count,
            self.cap_height,
            super::recompute::recompute_tree_bytes(),
        );
        let shifts: Vec<Goldilocks> = evaluations
            .iter()
            .map(|(domain, _)| Goldilocks::GENERATOR / domain.shift())
            .collect();
        let mut groups_by_height: std::collections::BTreeMap<usize, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (idx, &h) in heights.iter().enumerate() {
            groups_by_height.entry(h).or_default().push(idx);
        }
        let total_digest_bytes: usize = groups_by_height
            .keys()
            .fold(0usize, |acc, &h| acc.saturating_add(h.saturating_mul(32)));
        let tree_vram_needed = row_count
            .saturating_mul(64)
            .saturating_add(super::minimum_free_bytes())
            .saturating_add(128 << 20);
        let use_device_digests = heights.iter().all(|h| h.is_power_of_two())
            && row_count <= usize::MAX / 96
            && super::device_memory_info(self.device_id).0
                >= tree_vram_needed.saturating_add(total_digest_bytes);
        let mut slots: Vec<Option<crate::witness::TraceSource<Goldilocks>>> =
            evaluations.into_iter().map(|(_, s)| Some(s)).collect();
        let materialize_and_release =
            |group: &[usize], slots: &mut [Option<crate::witness::TraceSource<Goldilocks>>]| {
                let mut generated_handles = Vec::new();
                let sources: Vec<RecomputeLde> = group
                    .iter()
                    .map(|&idx| {
                        let source = slots[idx].take().expect("source present");
                        if let crate::witness::TraceSource::Generated(ref g) = source
                            && g.device_state_bytes() > 0
                        {
                            generated_handles.push(std::sync::Arc::clone(g));
                        }
                        RecomputeLde::new(
                            dft.clone(),
                            source.materialize_arc(),
                            shifts[idx],
                            log_blowup,
                        )
                    })
                    .collect();
                // Release generator device caches once this height group is in host
                // RAM so the recompute hasher does not fall back to CPU hashing for
                // lack of VRAM. Two passes handle generators that shed a prefetched
                // next-shard image before the active resident image.
                for g in generated_handles
                    .iter()
                    .map(std::sync::Arc::as_ref)
                    .chain(slots.iter().flatten().filter_map(|slot| match slot {
                        crate::witness::TraceSource::Generated(g)
                            if g.device_state_bytes() > 0 =>
                        {
                            Some(g.as_ref())
                        }
                        _ => None,
                    }))
                {
                    for _ in 0..2 {
                        if !g.device_state_resident() {
                            break;
                        }
                        g.release_device(self.device_id);
                    }
                }
                sources
            };
        let tree = if use_device_digests {
            let mut dev_digest_groups: Vec<(usize, super::CudaDigests)> =
                Vec::with_capacity(groups_by_height.len());
            for (h, group) in groups_by_height.into_iter().rev() {
                let group_refs: Vec<(Goldilocks, &crate::witness::TraceSource<Goldilocks>)> = group
                    .iter()
                    .map(|&idx| (shifts[idx], slots[idx].as_ref().expect("source present")))
                    .collect();
                let dev_digests = super::recompute::hash_header_only_height_group_device(
                    dft,
                    &group_refs,
                    log_blowup,
                    self.leaf_domain,
                )
                .unwrap_or_else(|| {
                    let sources = materialize_and_release(&group, &mut slots);
                    let refs: Vec<&RecomputeLde> = sources.iter().collect();
                    super::recompute::hash_height_group_device(&refs, self.leaf_domain)
                        .unwrap_or_else(|| {
                            let host = super::recompute::hash_height_group(&refs, self.leaf_domain);
                            super::CudaDigests::from_host(self.device_id, &host)
                        })
                });
                for &idx in &group {
                    slots[idx] = None;
                }
                dev_digest_groups.push((h, dev_digests));
            }
            if super::device_memory_info(self.device_id).0 >= tree_vram_needed {
                let dev_tree = CudaMixedMerkleTree::from_device_digests(
                    self.device_id,
                    &dev_digest_groups,
                    self.is_domain_v6(),
                );
                drop(dev_digest_groups);
                if drop_levels == 0
                    && self.cap_height == 0
                    && row_count.saturating_mul(64) <= (4usize << 30)
                {
                    HybridMerkleTree::Device(dev_tree)
                } else {
                    let truncated = dev_tree.extract_truncated(
                        dimensions.clone(),
                        self.cap_height,
                        super::recompute::recompute_tree_bytes(),
                        self.is_domain_v6(),
                    );
                    drop(dev_tree);
                    HybridMerkleTree::Truncated(truncated)
                }
            } else {
                let mut prehashed: std::collections::HashMap<usize, Vec<[u8; 32]>> =
                    dev_digest_groups
                        .into_iter()
                        .map(|(h, d)| (h, d.to_host()))
                        .collect();
                let digests = build_merkle_digests_from_height_hashes_above(
                    &heights,
                    |h, _| {
                        prehashed
                            .remove(&h)
                            .expect("prehashed height group missing")
                    },
                    self.compress_domain(),
                    drop_levels,
                );
                if drop_levels == 0 {
                    HybridMerkleTree::Host(digests)
                } else {
                    HybridMerkleTree::Truncated(TruncatedMerkleTree::from_upper_layers(
                        &digests,
                        row_count,
                        drop_levels,
                        dimensions.clone(),
                        self.is_domain_v6(),
                    ))
                }
            }
        } else {
            let mut host_digest_groups: Vec<(usize, Vec<[u8; 32]>)> =
                Vec::with_capacity(groups_by_height.len());
            for (h, group) in groups_by_height.into_iter().rev() {
                let group_refs: Vec<(Goldilocks, &crate::witness::TraceSource<Goldilocks>)> = group
                    .iter()
                    .map(|&idx| (shifts[idx], slots[idx].as_ref().expect("source present")))
                    .collect();
                let digests = super::recompute::hash_header_only_height_group(
                    dft,
                    &group_refs,
                    log_blowup,
                    self.leaf_domain,
                )
                .unwrap_or_else(|| {
                    let sources = materialize_and_release(&group, &mut slots);
                    let refs: Vec<&RecomputeLde> = sources.iter().collect();
                    super::recompute::hash_height_group(&refs, self.leaf_domain)
                });
                for &idx in &group {
                    slots[idx] = None;
                }
                assert_eq!(digests.len(), h);
                host_digest_groups.push((h, digests));
            }
            let mut prehashed: std::collections::HashMap<usize, Vec<[u8; 32]>> =
                host_digest_groups.into_iter().collect();
            let digests = build_merkle_digests_from_height_hashes_above(
                &heights,
                |h, _| {
                    prehashed
                        .remove(&h)
                        .expect("prehashed height group missing")
                },
                self.compress_domain(),
                drop_levels,
            );
            if drop_levels == 0 {
                HybridMerkleTree::Host(digests)
            } else {
                HybridMerkleTree::Truncated(TruncatedMerkleTree::from_upper_layers(
                    &digests,
                    row_count,
                    drop_levels,
                    dimensions.clone(),
                    self.is_domain_v6(),
                ))
            }
        };
        if super::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] header-only recompute commit: matrices={count} {:.3}s",
                started.elapsed().as_secs_f64()
            );
        }
        let commitment = tree.cap(self.cap_height);
        (
            commitment,
            CudaMmcsData::Hybrid {
                resident: (0..count).map(|_| None).collect(),
                resident_active: (0..count)
                    .map(|_| std::sync::atomic::AtomicBool::new(false))
                    .collect(),
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices: (0..count).map(|_| std::sync::OnceLock::new()).collect(),
                spilled_matrices: (0..count).map(|_| std::sync::OnceLock::new()).collect(),
                recompute: RecomputeTier::default(),
                deferred_matrices: (0..count).map(|_| None).collect(),
                dimensions,
                retained_traces: (0..count).map(|_| None).collect(),
                spilled_traces: std::sync::Mutex::new(Vec::new()),
                tree,
            },
        )
    }
}

#[derive(Clone, Debug)]
pub struct CudaMmcs {
    cpu: CpuMmcs,
    cap_height: usize,
    leaf_domain: Blake3Domain,
    device_id: i32,
    spill_dir: Option<PathBuf>,
}

/// The trace a committed LDE extends: the bit-reversed LDE over `gK` starts
/// with the bit-reversed evaluations on `gH`, which interpolate the trace
/// polynomial back onto `H`. Computed on the host, so a device under memory
/// pressure is not asked for transform workspace.
fn trace_from_lde(
    lde: &RowMajorMatrix<Goldilocks>,
    log_blowup: usize,
) -> RowMajorMatrix<Goldilocks> {
    use p3_dft::TwoAdicSubgroupDft;
    use p3_field::Field;
    use p3_matrix::bitrev::BitReversibleMatrix;
    let degree = lde.height() >> log_blowup;
    let evaluations = lde
        .split_rows(degree)
        .0
        .as_cow()
        .bit_reverse_rows()
        .to_row_major_matrix();
    let dft = p3_dft::Radix2DitParallel::<Goldilocks>::default();
    let coefficients = dft.coset_idft_batch(evaluations, Goldilocks::GENERATOR);
    dft.dft_batch(coefficients).to_row_major_matrix()
}

impl CudaMmcs {
    /// Creates a legacy `v5` plain BLAKE3 CUDA MMCS (bit-identical to stock
    /// `p3_blake3::Blake3`).
    pub(crate) fn new_plain(cap_height: usize, device_id: i32) -> Self {
        let field_hash = SerializingHasher::new(DomainBlake3::new(Blake3Domain::Plain));
        let compress = DomainCompressionFunction::new(DomainBlake3::new(Blake3Domain::Plain));
        let cpu = CpuMmcs::new(field_hash, compress, cap_height);
        Self::with_device_and_domain(cpu, cap_height, Blake3Domain::Plain, device_id)
    }

    /// Creates a protocol `v6` domain-separated BLAKE3 CUDA MMCS separating
    /// Merkle leaf row hashes (`MerkleLeaf`) from 2-to-1 internal compressions
    /// (`MerkleCompress`).
    pub(crate) fn new_v6(cap_height: usize, device_id: i32) -> Self {
        let field_hash = SerializingHasher::new(DomainBlake3::new(Blake3Domain::MerkleLeaf));
        let compress =
            DomainCompressionFunction::new(DomainBlake3::new(Blake3Domain::MerkleCompress));
        let cpu = CpuMmcs::new(field_hash, compress, cap_height);
        Self::with_device_and_domain(cpu, cap_height, Blake3Domain::MerkleLeaf, device_id)
    }

    /// Materializes and returns only matrix `index`, leaving sibling spilled
    /// matrices untouched on disk.
    pub(crate) fn get_matrix<'a, M: Matrix<Goldilocks>>(
        &self,
        prover_data: &'a CudaMmcsData<M>,
        index: usize,
    ) -> &'a M {
        match prover_data {
            CudaMmcsData::Cpu(data) => self.cpu.get_matrices(data)[index],
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                materialize,
                materialize_spilled,
                committed_matrices,
                spilled_matrices,
                deferred_matrices,
                recompute,
                ..
            } => {
                if resident[index].is_some()
                    && resident_active[index].load(std::sync::atomic::Ordering::Acquire)
                {
                    committed_matrices[index]
                        .get_or_init(|| {
                            std::sync::Arc::new(materialize(resident[index].as_ref().unwrap()))
                        })
                        .as_ref()
                } else if let Some(sp) = spilled_matrices[index].get() {
                    committed_matrices[index]
                        .get_or_init(|| std::sync::Arc::new(materialize_spilled(sp)))
                        .as_ref()
                } else {
                    hybrid_matrix(committed_matrices, deferred_matrices, recompute, index)
                }
            }
            CudaMmcsData::Cuda {
                committed_matrices,
                materialize,
                ..
            } => &committed_matrices.get_or_init(|| {
                materialize
                    .as_ref()
                    .expect("CUDA matrices have no materializer")()
            })[index],
        }
    }

    /// The stage-one trace of committed matrix `index`, for evaluating the
    /// lookups a shape-only witness omitted: the retained host trace when
    /// the commitment kept one, otherwise rebuilt from the committed LDE,
    /// read back from the device if necessary. Only that matrix is read and
    /// nothing is cached in `data`.
    pub(crate) fn committed_trace(
        &self,
        data: &CudaMmcsData<RowMajorMatrix<Goldilocks>>,
        index: usize,
        log_blowup: usize,
    ) -> RowMajorMatrix<Goldilocks> {
        match data {
            CudaMmcsData::Cpu(data) => {
                trace_from_lde(self.cpu.get_matrices(data)[index], log_blowup)
            }
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                deferred_matrices,
                recompute,
                retained_traces,
                ..
            } => {
                if let Some(spilled_trace) = data.spilled_original_trace(index) {
                    return spilled_trace.read_all();
                }
                if let Some(trace) = &retained_traces[index] {
                    return trace.clone();
                }
                if let Some(source) = recompute.get(index) {
                    assert_eq!(source.log_blowup(), log_blowup);
                    return (**source.trace()).clone();
                }
                if let Some(lde) = committed_matrices[index].get() {
                    return trace_from_lde(lde, log_blowup);
                }
                if let Some(lde) = resident[index].as_ref()
                    && resident_active[index].load(std::sync::atomic::Ordering::Acquire)
                {
                    return trace_from_lde(&lde.to_row_major_matrix(), log_blowup);
                }
                if let Some(spilled_lde) = spilled_matrices[index].get() {
                    let degree = spilled_lde.height() >> log_blowup;
                    let prefix = spilled_lde.read_rows(0, degree);
                    return trace_from_lde(&prefix, 0);
                }
                trace_from_lde(
                    hybrid_matrix(committed_matrices, deferred_matrices, recompute, index),
                    log_blowup,
                )
            }
            CudaMmcsData::Cuda {
                resident,
                committed_matrices,
                retained_traces,
                ..
            } => {
                if let Some(trace) = retained_traces.get().and_then(|traces| traces.get(index)) {
                    return trace.clone();
                }
                if let Some(ldes) = committed_matrices.get() {
                    return trace_from_lde(&ldes[index], log_blowup);
                }
                trace_from_lde(&resident[index].to_row_major_matrix(), log_blowup)
            }
        }
    }

    /// A commitment scheme resident on the given CUDA device. Every kernel
    /// it launches, allocation it makes and buffer it stages through belongs
    /// to that device, so several of these in one process can each own a
    /// device of their own.
    pub(crate) fn with_device_and_domain(
        cpu: CpuMmcs,
        cap_height: usize,
        leaf_domain: Blake3Domain,
        device_id: i32,
    ) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert!(
            matches!(leaf_domain, Blake3Domain::Plain | Blake3Domain::MerkleLeaf),
            "unsupported CUDA Merkle leaf domain: {leaf_domain:?}"
        );
        Self {
            cpu,
            cap_height,
            leaf_domain,
            device_id,
            spill_dir: None,
        }
    }

    pub(crate) fn set_spill_dir(&mut self, spill_dir: Option<PathBuf>) {
        self.spill_dir = spill_dir;
    }

    pub(crate) fn spill_dir(&self) -> Option<&Path> {
        self.spill_dir.as_deref()
    }

    #[inline]
    pub(crate) const fn compress_domain(&self) -> Blake3Domain {
        match self.leaf_domain {
            Blake3Domain::MerkleLeaf => Blake3Domain::MerkleCompress,
            _ => Blake3Domain::Plain,
        }
    }

    #[cfg(test)]
    pub(crate) fn with_device(cpu: CpuMmcs, device_id: i32) -> Self {
        Self::with_device_and_domain(cpu, 0, Blake3Domain::Plain, device_id)
    }

    #[inline]
    pub const fn cap_height(&self) -> usize {
        self.cap_height
    }

    #[inline]
    pub(crate) const fn leaf_domain(&self) -> Blake3Domain {
        self.leaf_domain
    }

    #[inline]
    pub(crate) const fn is_domain_v6(&self) -> bool {
        matches!(self.leaf_domain, Blake3Domain::MerkleLeaf)
    }

    /// Extracts a compact host [`TruncatedMerkleTree`] (bounded by `max_bytes`)
    /// from a committed CUDA/hybrid commitment so Round 2 of a multi-shard
    /// batch can skip re-hashing the stage-1 Merkle tree.
    pub(crate) fn extract_truncated_tree<M>(
        &self,
        data: &CudaMmcsData<M>,
        max_bytes: usize,
    ) -> Option<TruncatedMerkleTree> {
        if max_bytes == 0 {
            return None;
        }
        match data {
            CudaMmcsData::Hybrid {
                dimensions, tree, ..
            } => match tree {
                HybridMerkleTree::Device(dev) => Some(dev.extract_truncated(
                    dimensions.clone(),
                    self.cap_height,
                    max_bytes,
                    self.is_domain_v6(),
                )),
                HybridMerkleTree::Host(digests) => Some(TruncatedMerkleTree::from_merkle_digests(
                    digests,
                    dimensions.clone(),
                    self.cap_height,
                    max_bytes,
                    self.is_domain_v6(),
                )),
                HybridMerkleTree::Truncated(truncated) => {
                    Some(truncated.truncate_to(self.cap_height, max_bytes))
                }
            },
            CudaMmcsData::Cuda { resident, tree, .. } => {
                let dimensions = resident
                    .iter()
                    .map(|lde| Dimensions {
                        width: lde.width(),
                        height: lde.height(),
                    })
                    .collect();
                Some(tree.extract_truncated(
                    dimensions,
                    self.cap_height,
                    max_bytes,
                    self.is_domain_v6(),
                ))
            }
            CudaMmcsData::Cpu(_) => None,
        }
    }
    /// Detaches 1× device traces from a Round-1 commitment before its 4× LDEs
    /// and Merkle tree are dropped. Returns `(batch, total_bytes, count)` when
    /// at least one eligible trace was detached.
    pub(crate) fn take_stage_1_device_traces(
        &self,
        data: &mut CudaMmcsData<RowMajorMatrix<Goldilocks>>,
        log_blowup: usize,
        keep_all: bool,
        keep_host: bool,
    ) -> Option<(super::RetainedDevice1xBatch, usize, usize)> {
        if !keep_all && !keep_host {
            return None;
        }
        let blowup_u32 = u32::try_from(log_blowup).ok()?;
        let mut total_bytes = 0usize;
        let mut count = 0usize;
        let traces: Vec<Option<super::Device1xTrace>> = match data {
            CudaMmcsData::Hybrid {
                resident,
                dimensions,
                retained_traces,
                ..
            } => resident
                .iter()
                .enumerate()
                .map(|(idx, slot)| {
                    let lde = slot.as_ref()?;
                    let is_host = retained_traces[idx].is_some() && !lde.has_generator();
                    if !(keep_all || (keep_host && is_host)) {
                        return None;
                    }
                    let trace_height = dimensions[idx].height >> blowup_u32;
                    // SAFETY: called between batch rounds after Round 1 has
                    // finished synchronously and before `Stage1` is dropped.
                    let detached = unsafe { lde.take_device_trace(trace_height) }?;
                    total_bytes = total_bytes.saturating_add(detached.byte_len());
                    count += 1;
                    Some(detached)
                })
                .collect(),
            CudaMmcsData::Cuda { resident, .. } => resident
                .iter()
                .map(|lde| {
                    let is_host = !lde.has_generator();
                    if !(keep_all || (keep_host && is_host)) {
                        return None;
                    }
                    let trace_height = lde.height() >> blowup_u32;
                    // SAFETY: called between batch rounds after Round 1 has
                    // finished synchronously and before `Stage1` is dropped.
                    let detached = unsafe { lde.take_device_trace(trace_height) }?;
                    total_bytes = total_bytes.saturating_add(detached.byte_len());
                    count += 1;
                    Some(detached)
                })
                .collect(),
            CudaMmcsData::Cpu(_) => return None,
        };
        (count > 0).then_some((
            super::RetainedDevice1xBatch {
                device_id: self.device_id,
                traces,
            },
            total_bytes,
            count,
        ))
    }

    /// Moves any retained host 1× matrices out of `data` (in active order) so
    /// Round 2 can reuse them without re-populating them on CPU.
    pub(crate) fn take_stage_1_host_traces(
        &self,
        data: &mut CudaMmcsData<RowMajorMatrix<Goldilocks>>,
    ) -> Vec<Option<RowMajorMatrix<Goldilocks>>> {
        match data {
            CudaMmcsData::Hybrid {
                retained_traces,
                recompute,
                ..
            } => retained_traces
                .iter_mut()
                .enumerate()
                .map(|(idx, slot)| slot.take().or_else(|| recompute.take_source_trace(idx)))
                .collect(),
            CudaMmcsData::Cuda {
                retained_traces, ..
            } => retained_traces
                .take()
                .map(|v| v.into_iter().map(Some).collect())
                .unwrap_or_default(),
            CudaMmcsData::Cpu(_) => Vec::new(),
        }
    }
}

pub trait CudaCommitMmcs<T: Send + Sync + Clone>: Mmcs<T> {
    fn cuda_device_id(&self) -> i32;

    fn spill_dir(&self) -> Option<&Path>;

    fn leaf_domain(&self) -> Blake3Domain;

    fn is_domain_v6(&self) -> bool {
        matches!(self.leaf_domain(), Blake3Domain::MerkleLeaf)
    }

    fn hash_cuda_hybrid_height_group(
        &self,
        resident: &[Option<&CudaLde>],
        host: &[Option<&RowMajorMatrix<T>>],
    ) -> Vec<[u8; 32]>;

    fn is_cuda_resident<M: Matrix<T>>(&self, data: &Self::ProverData<M>) -> bool;

    fn is_matrix_cuda_resident<M: Matrix<T>>(
        &self,
        data: &Self::ProverData<M>,
        index: usize,
    ) -> bool;

    /// Reports whether a matrix can be accessed without waiting for deferred
    /// host materialization.
    fn is_matrix_source_ready<M: Matrix<T>>(
        &self,
        data: &Self::ProverData<M>,
        index: usize,
    ) -> bool;

    /// Materializes and releases the largest hybrid-resident matrices until
    /// the device has at least `target_free_bytes` available. Returns the
    /// measured free bytes after eviction.
    fn ensure_device_headroom<M: Matrix<T>>(
        &self,
        data: &Self::ProverData<M>,
        target_free_bytes: usize,
        protected_index: Option<usize>,
        phase: &'static str,
    ) -> usize {
        self.ensure_device_headroom_with_policy(
            data,
            target_free_bytes,
            protected_index,
            true,
            phase,
        )
    }

    /// Like [`Self::ensure_device_headroom`], with explicit control over
    /// whether Tier-2/Tier-3 reclamation may invoke
    /// [`CudaLde::release_generator_device`].
    fn ensure_device_headroom_with_policy<M: Matrix<T>>(
        &self,
        data: &Self::ProverData<M>,
        target_free_bytes: usize,
        protected_index: Option<usize>,
        allow_generator_release: bool,
        phase: &'static str,
    ) -> usize;

    /// Selects spill candidates across all supplied commitments instead of
    /// letting iteration order decide which commitment gives up residency.
    fn ensure_device_headroom_batch(
        &self,
        data: &[&Self::ProverData<RowMajorMatrix<T>>],
        target_free_bytes: usize,
        phase: &'static str,
    ) -> usize;

    fn matrix_dimensions(&self, data: &Self::ProverData<RowMajorMatrix<T>>) -> Vec<Dimensions>;

    fn cpu_matrices<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<T>>,
    ) -> Vec<Option<&'a RowMajorMatrix<T>>>;

    fn spilled_matrices<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<T>>,
    ) -> Vec<Option<&'a SpilledMatrix>>;

    fn get_matrix<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<T>>,
        index: usize,
    ) -> &'a RowMajorMatrix<T>;

    fn commit_cuda_mixed_spilled(
        &self,
        resident: Vec<Option<CudaLde>>,
        host_matrices: Vec<Option<RowMajorMatrix<T>>>,
        spilled_matrices: Vec<Option<SpilledMatrix>>,
        prehashed: Vec<Option<Vec<[u8; 32]>>>,
        retained_traces: Vec<Option<RowMajorMatrix<T>>>,
        spilled_traces: Vec<Option<SpilledMatrix>>,
    ) -> (Self::Commitment, Self::ProverData<RowMajorMatrix<T>>);

    fn with_resident_matrix<R>(
        &self,
        data: &Self::ProverData<RowMajorMatrix<T>>,
        index: usize,
        f: impl FnOnce(&CudaLde) -> R,
    ) -> R;

    fn with_matrix_source<R>(
        &self,
        data: &Self::ProverData<RowMajorMatrix<T>>,
        index: usize,
        f: impl FnOnce(CudaMatrixSource<'_>) -> R,
    ) -> R;

    /// The source regenerating matrix `index`, when the commitment keeps its
    /// LDE only as a trace.
    fn recompute_source<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<T>>,
        index: usize,
    ) -> Option<&'a RecomputeLde>;

    /// For a matrix whose LDE is kept only as a trace: that trace, and the
    /// shift of the coset it is evaluated over.
    fn recompute_trace<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<T>>,
        index: usize,
    ) -> Option<(&'a RowMajorMatrix<T>, T)>;

    /// For a matrix whose LDE is kept only as a trace: the first `rows` rows
    /// of its LDE, regenerated into host memory.
    fn recompute_prefix_host(
        &self,
        data: &Self::ProverData<RowMajorMatrix<T>>,
        index: usize,
        rows: usize,
    ) -> Option<RowMajorMatrix<T>>;

    /// [`Self::with_matrix_source`] for readers of only the first `rows`
    /// rows. A recomputed matrix regenerates just those rows: on the device
    /// when they fit in `device_budget` bytes, in host memory otherwise.
    fn with_matrix_source_rows<R>(
        &self,
        data: &Self::ProverData<RowMajorMatrix<T>>,
        index: usize,
        rows: usize,
        device_budget: usize,
        f: impl FnOnce(CudaMatrixSource<'_>) -> R,
    ) -> R;

    /// Returns the active GPU-resident LDE handle for `index`, if resident.
    fn resident_matrix<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<T>>,
        index: usize,
    ) -> Option<&'a CudaLde>;

    fn resident_or_upload<M: Matrix<T>>(
        &self,
        data: &Self::ProverData<M>,
    ) -> std::sync::Arc<Vec<CudaLde>>;
    fn commit_cuda_resident(
        &self,
        ldes: Vec<CudaLde>,
    ) -> (Self::Commitment, Self::ProverData<RowMajorMatrix<T>>);

    fn commit_cuda_spillable(
        &self,
        ldes: Vec<CudaLde>,
    ) -> (Self::Commitment, Self::ProverData<RowMajorMatrix<T>>);

    fn commit_cuda_hybrid(
        &self,
        resident: Vec<Option<CudaLde>>,
        host_matrices: Vec<Option<RowMajorMatrix<T>>>,
        deferred_matrices: Vec<DeferredMatrix<RowMajorMatrix<T>>>,
        retained_traces: Vec<Option<RowMajorMatrix<T>>>,
        host_digest_groups: Vec<(usize, Vec<[u8; 32]>)>,
    ) -> (Self::Commitment, Self::ProverData<RowMajorMatrix<T>>);

    fn retain_matrices(
        &self,
        data: &mut Self::ProverData<RowMajorMatrix<T>>,
        matrices: Vec<RowMajorMatrix<T>>,
    );

    fn commit_cuda_storage(
        &self,
        ldes: Vec<RowMajorMatrix<T>>,
    ) -> (Self::Commitment, Self::ProverData<RowMajorMatrix<T>>);

    fn commit_cpu_storage(
        &self,
        ldes: Vec<RowMajorMatrix<T>>,
    ) -> (Self::Commitment, Self::ProverData<RowMajorMatrix<T>>);

    fn commit_shared_host_storage(
        &self,
        ldes: Vec<std::sync::Arc<RowMajorMatrix<T>>>,
    ) -> (Self::Commitment, Self::ProverData<RowMajorMatrix<T>>);

    /// Commits keeping regenerable LDEs only as their traces when `storage`
    /// regenerates part of the batch and `dft` can regenerate them;
    /// otherwise hands the evaluations back.
    #[allow(clippy::type_complexity)]
    fn try_commit_recomputable(
        &self,
        dft: &dyn std::any::Any,
        log_blowup: usize,
        storage: super::recompute::LdeStorage,
        evaluations: Vec<(TwoAdicMultiplicativeCoset<T>, RowMajorMatrix<T>)>,
    ) -> Result<
        (Self::Commitment, Self::ProverData<RowMajorMatrix<T>>),
        Vec<(TwoAdicMultiplicativeCoset<T>, RowMajorMatrix<T>)>,
    >
    where
        T: p3_field::TwoAdicField,
    {
        let _ = (dft, log_blowup, storage);
        Err(evaluations)
    }
}

impl CudaCommitMmcs<Goldilocks> for CudaMmcs {
    fn cuda_device_id(&self) -> i32 {
        self.device_id
    }

    fn try_commit_recomputable(
        &self,
        dft: &dyn std::any::Any,
        log_blowup: usize,
        storage: super::recompute::LdeStorage,
        evaluations: Vec<(
            TwoAdicMultiplicativeCoset<Goldilocks>,
            RowMajorMatrix<Goldilocks>,
        )>,
    ) -> Result<
        (
            Self::Commitment,
            Self::ProverData<RowMajorMatrix<Goldilocks>>,
        ),
        Vec<(
            TwoAdicMultiplicativeCoset<Goldilocks>,
            RowMajorMatrix<Goldilocks>,
        )>,
    > {
        let Some(dft) = dft.downcast_ref::<CudaDft>() else {
            return Err(evaluations);
        };
        super::pcs::try_commit_recomputable(dft, self, log_blowup, storage, evaluations)
    }

    fn spill_dir(&self) -> Option<&Path> {
        self.spill_dir.as_deref()
    }

    fn leaf_domain(&self) -> Blake3Domain {
        self.leaf_domain
    }

    fn hash_cuda_hybrid_height_group(
        &self,
        resident: &[Option<&CudaLde>],
        host: &[Option<&RowMajorMatrix<Goldilocks>>],
    ) -> Vec<[u8; 32]> {
        CudaMixedMerkleTree::hash_hybrid_height_group_with_domain(
            self.device_id,
            resident,
            host,
            self.is_domain_v6(),
        )
    }

    fn is_cuda_resident<M: Matrix<Goldilocks>>(&self, data: &Self::ProverData<M>) -> bool {
        matches!(data, CudaMmcsData::Cuda { .. })
    }

    fn is_matrix_cuda_resident<M: Matrix<Goldilocks>>(
        &self,
        data: &Self::ProverData<M>,
        index: usize,
    ) -> bool {
        match data {
            CudaMmcsData::Cpu(_) => false,
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                ..
            } => {
                resident
                    .get(index)
                    .expect("hybrid matrix index out of bounds");
                resident_active[index].load(std::sync::atomic::Ordering::Acquire)
            }
            CudaMmcsData::Cuda { resident, .. } => {
                assert!(index < resident.len(), "CUDA matrix index out of bounds");
                true
            }
        }
    }

    fn is_matrix_source_ready<M: Matrix<Goldilocks>>(
        &self,
        data: &Self::ProverData<M>,
        index: usize,
    ) -> bool {
        match data {
            CudaMmcsData::Cpu(data) => {
                assert!(
                    index < self.cpu.get_matrix_heights(data).len(),
                    "CPU matrix index out of bounds"
                );
                true
            }
            CudaMmcsData::Cuda { resident, .. } => {
                assert!(index < resident.len(), "CUDA matrix index out of bounds");
                true
            }
            CudaMmcsData::Hybrid {
                resident_active,
                committed_matrices,
                spilled_matrices,
                deferred_matrices,
                recompute,
                ..
            } => {
                let active = resident_active
                    .get(index)
                    .expect("hybrid matrix index out of bounds")
                    .load(std::sync::atomic::Ordering::Acquire);
                active
                    || committed_matrices[index].get().is_some()
                    || spilled_matrices[index].get().is_some()
                    || recompute.get(index).is_some()
                    || deferred_matrices[index].as_ref().is_some_and(|worker| {
                        worker
                            .lock()
                            .expect("deferred matrix lock poisoned")
                            .as_ref()
                            .is_some_and(std::thread::JoinHandle::is_finished)
                    })
            }
        }
    }

    fn ensure_device_headroom_with_policy<M: Matrix<Goldilocks>>(
        &self,
        data: &Self::ProverData<M>,
        target_free_bytes: usize,
        protected_index: Option<usize>,
        allow_generator_release: bool,
        phase: &'static str,
    ) -> usize {
        let (mut free_bytes, _) = super::device_memory_info(self.device_id);
        if super::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] {phase} admission start: target={target_free_bytes} free={free_bytes} allow_generator_release={allow_generator_release}"
            );
        }
        if free_bytes >= target_free_bytes {
            return free_bytes;
        }
        free_bytes =
            release_device_traces(self.device_id, data, protected_index, target_free_bytes);
        if free_bytes >= target_free_bytes {
            if super::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] {phase} admitted after releasing 1x device traces: free={free_bytes}"
                );
            }
            return free_bytes;
        }
        if allow_generator_release {
            free_bytes = release_generator_caches(self.device_id, data, target_free_bytes);
            if free_bytes >= target_free_bytes {
                if super::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] {phase} admitted after releasing generator caches: free={free_bytes}"
                    );
                }
                return free_bytes;
            }
        }
        free_bytes =
            release_recompute_device_traces(self.device_id, data, protected_index, target_free_bytes);
        if free_bytes >= target_free_bytes {
            if super::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] {phase} admitted after demoting recompute device traces: free={free_bytes}"
                );
            }
            return free_bytes;
        }
        let mut candidates = hybrid_resident_candidates(data, protected_index);
        while free_bytes < target_free_bytes && !candidates.is_empty() {
            let deficit_cells = target_free_bytes
                .saturating_sub(free_bytes)
                .div_ceil(size_of::<Goldilocks>());
            let candidate = candidates
                .iter()
                .enumerate()
                .filter(|(_, (_, cells, _))| *cells >= deficit_cells)
                .min_by_key(|(_, (_, cells, _))| *cells)
                .or_else(|| {
                    candidates
                        .iter()
                        .enumerate()
                        .max_by_key(|(_, (_, cells, _))| *cells)
                })
                .map(|(position, _)| position)
                .unwrap();
            let (index, cells, _) = candidates.swap_remove(candidate);
            evict_hybrid_resident(
                data,
                index,
                self.spill_dir.as_deref(),
                allow_generator_release,
            );
            // Eviction is a synchronous device release. Re-read the allocator
            // instead of inferring availability from logical matrix sizes:
            // CUDA allocation granularity and per-thread memory pools make a
            // byte-sum projection unreliable across Rayon worker streams.
            free_bytes = super::device_memory_info(self.device_id).0;
            if super::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] evicted matrix {index}: cells={cells} free={free_bytes}"
                );
            }
        }
        free_bytes
    }

    fn ensure_device_headroom_batch(
        &self,
        data: &[&Self::ProverData<RowMajorMatrix<Goldilocks>>],
        target_free_bytes: usize,
        phase: &'static str,
    ) -> usize {
        let (mut measured_free_bytes, _) = super::device_memory_info(self.device_id);
        if super::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] {phase} batch admission start: target={} free={}",
                target_free_bytes, measured_free_bytes
            );
        }
        if measured_free_bytes >= target_free_bytes {
            return measured_free_bytes;
        }
        for data in data {
            measured_free_bytes =
                release_device_traces(self.device_id, data, None, target_free_bytes);
            if measured_free_bytes >= target_free_bytes {
                if super::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] {phase} batch admitted after releasing 1x device traces: free={measured_free_bytes}"
                    );
                }
                return measured_free_bytes;
            }
        }
        for data in data {
            measured_free_bytes = release_generator_caches(self.device_id, data, target_free_bytes);
            if measured_free_bytes >= target_free_bytes {
                if super::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] {phase} batch admitted after releasing generator caches: free={measured_free_bytes}"
                    );
                }
                return measured_free_bytes;
            }
        }
        for data in data {
            measured_free_bytes =
                release_recompute_device_traces(self.device_id, data, None, target_free_bytes);
            if measured_free_bytes >= target_free_bytes {
                if super::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] {phase} batch admitted after demoting recompute device traces: free={measured_free_bytes}"
                    );
                }
                return measured_free_bytes;
            }
        }
        let initial_free_bytes = measured_free_bytes;
        let mut released_bytes = 0usize;
        let mut candidates = data
            .iter()
            .enumerate()
            .flat_map(|(data_index, data)| {
                hybrid_resident_candidates(data, None).into_iter().map(
                    move |(matrix_index, cells, host_ready)| {
                        (data_index, matrix_index, cells, host_ready)
                    },
                )
            })
            .collect::<Vec<_>>();
        while initial_free_bytes
            .saturating_add(released_bytes)
            .max(measured_free_bytes)
            < target_free_bytes
            && !candidates.is_empty()
        {
            let available_bytes = initial_free_bytes
                .saturating_add(released_bytes)
                .max(measured_free_bytes);
            let deficit_cells = target_free_bytes
                .saturating_sub(available_bytes)
                .div_ceil(size_of::<Goldilocks>());
            let ready = candidates.iter().any(|candidate| candidate.3);
            let eligible = |candidate: &&(usize, usize, usize, bool)| !ready || candidate.3;
            let candidate = candidates
                .iter()
                .enumerate()
                .filter(|(_, candidate)| eligible(candidate))
                .filter(|(_, (_, _, cells, _))| *cells <= deficit_cells)
                .max_by_key(|(_, (_, _, cells, _))| *cells)
                .or_else(|| {
                    candidates
                        .iter()
                        .enumerate()
                        .filter(|(_, candidate)| eligible(candidate))
                        .min_by_key(|(_, (_, _, cells, _))| *cells)
                })
                .map(|(position, _)| position)
                .unwrap();
            let (data_index, matrix_index, cells, host_ready) = candidates.swap_remove(candidate);
            evict_hybrid_resident(
                data[data_index],
                matrix_index,
                self.spill_dir.as_deref(),
                true,
            );
            // `release_values` synchronously frees this exact payload. CUDA's
            // free-memory counters advance at allocator granularity, however,
            // so requiring `cudaMemGetInfo` to reflect every small release can
            // evict hundreds of matrices to cover a sub-granule reporting gap.
            // The released payload is a conservative lower bound (the LDE may
            // also release interpolation scratch), while the fresh measurement
            // catches unrelated memory becoming available.
            released_bytes =
                released_bytes.saturating_add(cells.saturating_mul(size_of::<Goldilocks>()));
            measured_free_bytes = super::device_memory_info(self.device_id).0;
            if super::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] batch evicted commitment {data_index} matrix {matrix_index}: cells={cells} host_ready={host_ready} measured_free={measured_free_bytes} projected_free={}",
                    initial_free_bytes.saturating_add(released_bytes)
                );
            }
        }
        initial_free_bytes
            .saturating_add(released_bytes)
            .max(measured_free_bytes)
    }

    fn matrix_dimensions(
        &self,
        data: &Self::ProverData<RowMajorMatrix<Goldilocks>>,
    ) -> Vec<Dimensions> {
        match data {
            CudaMmcsData::Cpu(data) => self
                .cpu
                .get_matrices(data)
                .into_iter()
                .map(Matrix::dimensions)
                .collect(),
            CudaMmcsData::Hybrid { dimensions, .. } => dimensions.clone(),
            CudaMmcsData::Cuda { resident, .. } => resident
                .iter()
                .map(|lde| Dimensions {
                    width: lde.width(),
                    height: lde.height(),
                })
                .collect(),
        }
    }

    fn cpu_matrices<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<Goldilocks>>,
    ) -> Vec<Option<&'a RowMajorMatrix<Goldilocks>>> {
        match data {
            CudaMmcsData::Cpu(data) => self.cpu.get_matrices(data).into_iter().map(Some).collect(),
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                deferred_matrices,
                recompute,
                ..
            } => resident
                .iter()
                .zip(resident_active)
                .enumerate()
                .map(|(index, (resident, active))| {
                    let is_res =
                        resident.is_some() && active.load(std::sync::atomic::Ordering::Acquire);
                    if is_res
                        || spilled_matrices[index].get().is_some()
                        || (recompute.get(index).is_some()
                            && committed_matrices[index].get().is_none())
                    {
                        None
                    } else {
                        Some(hybrid_matrix(
                            committed_matrices,
                            deferred_matrices,
                            recompute,
                            index,
                        ))
                    }
                })
                .collect(),
            CudaMmcsData::Cuda { resident, .. } => (0..resident.len()).map(|_| None).collect(),
        }
    }

    fn spilled_matrices<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<Goldilocks>>,
    ) -> Vec<Option<&'a SpilledMatrix>> {
        match data {
            CudaMmcsData::Cpu(data) => vec![None; self.cpu.get_matrix_heights(data).len()],
            CudaMmcsData::Cuda { resident, .. } => vec![None; resident.len()],
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                spilled_matrices,
                ..
            } => resident
                .iter()
                .zip(resident_active)
                .enumerate()
                .map(|(index, (res, active))| {
                    let is_res = res.is_some() && active.load(std::sync::atomic::Ordering::Acquire);
                    if is_res {
                        None
                    } else {
                        spilled_matrices[index].get()
                    }
                })
                .collect(),
        }
    }

    fn get_matrix<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<Goldilocks>>,
        index: usize,
    ) -> &'a RowMajorMatrix<Goldilocks> {
        Self::get_matrix(self, data, index)
    }

    fn with_resident_matrix<R>(
        &self,
        data: &Self::ProverData<RowMajorMatrix<Goldilocks>>,
        index: usize,
        f: impl FnOnce(&CudaLde) -> R,
    ) -> R {
        match data {
            CudaMmcsData::Cuda { resident, .. } => f(resident
                .get(index)
                .expect("CUDA matrix index out of bounds")),
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                deferred_matrices,
                recompute,
                ..
            } => {
                let resident = resident
                    .get(index)
                    .expect("hybrid matrix index out of bounds");
                if resident_active[index].load(std::sync::atomic::Ordering::Acquire) {
                    let lde = resident.as_ref().expect("active hybrid matrix has no LDE");
                    f(lde)
                } else {
                    let matrix =
                        hybrid_matrix(committed_matrices, deferred_matrices, recompute, index);
                    if super::memory_diagnostics_enabled() {
                        let (free_bytes, _) = super::device_memory_info(self.device_id);
                        eprintln!(
                            "[multi-stark/cuda] upload hybrid matrix {index}: bytes={} free={free_bytes}",
                            matrix
                                .height()
                                .saturating_mul(matrix.width())
                                .saturating_mul(size_of::<Goldilocks>())
                        );
                    }
                    let uploaded = CudaLde::from_row_major_matrix(self.device_id, matrix);
                    f(&uploaded)
                }
            }
            CudaMmcsData::Cpu(data) => {
                let matrices = self.cpu.get_matrices(data);
                let matrix = matrices.get(index).expect("CPU matrix index out of bounds");
                if super::memory_diagnostics_enabled() {
                    let (free_bytes, _) = super::device_memory_info(self.device_id);
                    eprintln!(
                        "[multi-stark/cuda] upload CPU matrix {index}: bytes={} free={free_bytes}",
                        matrix
                            .height()
                            .saturating_mul(matrix.width())
                            .saturating_mul(size_of::<Goldilocks>())
                    );
                }
                let uploaded = CudaLde::from_row_major_matrix(self.device_id, matrix);
                f(&uploaded)
            }
        }
    }

    fn recompute_source<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<Goldilocks>>,
        index: usize,
    ) -> Option<&'a RecomputeLde> {
        data.recompute_source(index)
    }

    fn recompute_trace<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<Goldilocks>>,
        index: usize,
    ) -> Option<(&'a RowMajorMatrix<Goldilocks>, Goldilocks)> {
        data.recompute_source(index).map(|source| {
            (
                &**source.trace(),
                <Goldilocks as p3_field::Field>::GENERATOR / source.shift(),
            )
        })
    }

    fn recompute_prefix_host(
        &self,
        data: &Self::ProverData<RowMajorMatrix<Goldilocks>>,
        index: usize,
        rows: usize,
    ) -> Option<RowMajorMatrix<Goldilocks>> {
        data.recompute_source(index)
            .map(|source| source.prefix_host(rows))
    }

    fn with_matrix_source_rows<R>(
        &self,
        data: &Self::ProverData<RowMajorMatrix<Goldilocks>>,
        index: usize,
        rows: usize,
        device_budget: usize,
        f: impl FnOnce(CudaMatrixSource<'_>) -> R,
    ) -> R {
        let Some(source) = data.recompute_source(index) else {
            return self.with_matrix_source(data, index, f);
        };
        let started = std::time::Instant::now();
        if let Some(lde) = source.prefix_resident(rows, device_budget) {
            if super::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] recomputed LDE prefix {index} on device: rows={rows} width={} {:.3}s",
                    source.width(),
                    started.elapsed().as_secs_f64()
                );
            }
            let out = f(CudaMatrixSource::Resident(&lde));
            super::synchronize_calling_stream(self.device_id);
            return out;
        }
        let host = source.prefix_host(rows);
        if super::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] recomputed LDE prefix {index} to host: rows={rows} width={} budget={device_budget} {:.3}s",
                source.width(),
                started.elapsed().as_secs_f64()
            );
        }
        f(CudaMatrixSource::Host(&host))
    }

    fn with_matrix_source<R>(
        &self,
        data: &Self::ProverData<RowMajorMatrix<Goldilocks>>,
        index: usize,
        f: impl FnOnce(CudaMatrixSource<'_>) -> R,
    ) -> R {
        match data {
            CudaMmcsData::Cuda { resident, .. } => f(CudaMatrixSource::Resident(
                resident
                    .get(index)
                    .expect("CUDA matrix index out of bounds"),
            )),
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                deferred_matrices,
                recompute,
                ..
            } => {
                if resident_active
                    .get(index)
                    .expect("hybrid matrix index out of bounds")
                    .load(std::sync::atomic::Ordering::Acquire)
                {
                    f(CudaMatrixSource::Resident(
                        resident[index]
                            .as_ref()
                            .expect("active hybrid matrix has no LDE"),
                    ))
                } else if let Some(spilled) = spilled_matrices[index].get() {
                    f(CudaMatrixSource::Spilled(spilled))
                } else {
                    f(CudaMatrixSource::Host(hybrid_matrix(
                        committed_matrices,
                        deferred_matrices,
                        recompute,
                        index,
                    )))
                }
            }
            CudaMmcsData::Cpu(data) => {
                let matrices = self.cpu.get_matrices(data);
                f(CudaMatrixSource::Host(
                    matrices.get(index).expect("CPU matrix index out of bounds"),
                ))
            }
        }
    }

    fn resident_matrix<'a>(
        &self,
        data: &'a Self::ProverData<RowMajorMatrix<Goldilocks>>,
        index: usize,
    ) -> Option<&'a CudaLde> {
        match data {
            CudaMmcsData::Cuda { resident, .. } => Some(
                resident
                    .get(index)
                    .expect("CUDA matrix index out of bounds"),
            ),
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                ..
            } => {
                let active = resident_active
                    .get(index)
                    .expect("hybrid matrix index out of bounds")
                    .load(std::sync::atomic::Ordering::Acquire);
                active.then(|| {
                    resident[index]
                        .as_ref()
                        .expect("active hybrid matrix has no LDE")
                })
            }
            CudaMmcsData::Cpu(_) => None,
        }
    }

    fn commit_cpu_storage(
        &self,
        ldes: Vec<RowMajorMatrix<Goldilocks>>,
    ) -> (
        Self::Commitment,
        Self::ProverData<RowMajorMatrix<Goldilocks>>,
    ) {
        let (commitment, data) = self.cpu.commit(ldes);
        (commitment, CudaMmcsData::Cpu(data))
    }

    fn commit_shared_host_storage(
        &self,
        ldes: Vec<std::sync::Arc<RowMajorMatrix<Goldilocks>>>,
    ) -> (
        Self::Commitment,
        Self::ProverData<RowMajorMatrix<Goldilocks>>,
    ) {
        let count = ldes.len();
        let dimensions: Vec<Dimensions> = ldes.iter().map(|m| m.dimensions()).collect();
        let heights: Vec<usize> = dimensions.iter().map(|d| d.height).collect();
        let leaf_domain = self.leaf_domain;
        let digests = build_merkle_digests_from_height_hashes(
            &heights,
            |h, group| {
                let matrices: Vec<&std::sync::Arc<RowMajorMatrix<Goldilocks>>> =
                    group.iter().map(|&idx| &ldes[idx]).collect();
                hash_shared_host_height_group(&matrices, h, leaf_domain)
            },
            self.compress_domain(),
        );
        let tree = HybridMerkleTree::Host(digests);
        let commitment = tree.cap(self.cap_height);
        let committed_matrices = ldes
            .into_iter()
            .map(|matrix| {
                let cell = std::sync::OnceLock::new();
                cell.set(matrix).expect("fresh shared host matrix cell");
                cell
            })
            .collect();
        (
            commitment,
            CudaMmcsData::Hybrid {
                resident: (0..count).map(|_| None).collect(),
                resident_active: (0..count)
                    .map(|_| std::sync::atomic::AtomicBool::new(false))
                    .collect(),
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices,
                spilled_matrices: (0..count).map(|_| std::sync::OnceLock::new()).collect(),
                recompute: RecomputeTier::default(),
                deferred_matrices: (0..count).map(|_| None).collect(),
                dimensions,
                retained_traces: (0..count).map(|_| None).collect(),
                spilled_traces: std::sync::Mutex::new(Vec::new()),
                tree,
            },
        )
    }

    fn retain_matrices(
        &self,
        data: &mut Self::ProverData<RowMajorMatrix<Goldilocks>>,
        retained: Vec<RowMajorMatrix<Goldilocks>>,
    ) {
        match data {
            CudaMmcsData::Cuda {
                retained_traces, ..
            } => retained_traces
                .set(retained)
                .expect("fresh CUDA trace matrix cell"),
            CudaMmcsData::Hybrid {
                retained_traces, ..
            } => {
                assert_eq!(retained_traces.len(), retained.len());
                assert!(retained_traces.iter().all(Option::is_none));
                for (slot, matrix) in retained_traces.iter_mut().zip(retained) {
                    *slot = Some(matrix);
                }
            }
            CudaMmcsData::Cpu(_) => {
                panic!("CPU commitment cannot retain CUDA trace matrices")
            }
        }
    }

    fn resident_or_upload<M: Matrix<Goldilocks>>(
        &self,
        data: &Self::ProverData<M>,
    ) -> std::sync::Arc<Vec<CudaLde>> {
        match data {
            CudaMmcsData::Cuda { resident, .. } => std::sync::Arc::clone(resident),
            CudaMmcsData::Hybrid { .. } => {
                panic!("hybrid commitments cannot be converted to all-resident storage")
            }
            CudaMmcsData::Cpu(cpu) => std::sync::Arc::new(
                self.cpu
                    .get_matrices(cpu)
                    .into_iter()
                    .map(|matrix| {
                        let values = (0..matrix.height())
                            .flat_map(|row| matrix.row(row).unwrap())
                            .collect();
                        CudaLde::from_row_major_matrix(
                            self.device_id,
                            &RowMajorMatrix::new(values, matrix.width()),
                        )
                    })
                    .collect(),
            ),
        }
    }
    fn commit_cuda_resident(
        &self,
        ldes: Vec<CudaLde>,
    ) -> (
        Self::Commitment,
        Self::ProverData<RowMajorMatrix<Goldilocks>>,
    ) {
        // A height group whose leaf row is wider than the device kernel
        // hashes cannot be part of an all-resident tree: its LDEs come back
        // to the host, its digests are hashed there, and the commitment is
        // the hybrid one every other stage already handles.
        let wide_heights = host_hashed_heights(ldes.iter().map(|lde| Dimensions {
            width: lde.width(),
            height: lde.height(),
        }));
        if !wide_heights.is_empty() {
            let mut resident: Vec<Option<CudaLde>> = Vec::with_capacity(ldes.len());
            let mut host: Vec<Option<RowMajorMatrix<Goldilocks>>> = Vec::with_capacity(ldes.len());
            for lde in ldes {
                if wide_heights.contains(&lde.height()) {
                    host.push(Some(lde.to_row_major_matrix()));
                    resident.push(None);
                } else {
                    host.push(None);
                    resident.push(Some(lde));
                }
            }
            let deferred: Vec<DeferredMatrix<RowMajorMatrix<Goldilocks>>> =
                (0..resident.len()).map(|_| None).collect();
            let deferred_dimensions = vec![None; resident.len()];
            let digests = hash_host_only_height_groups(
                &host,
                &resident.iter().map(Option::as_ref).collect::<Vec<_>>(),
                &deferred_dimensions,
                &std::collections::BTreeSet::new(),
                self.leaf_domain,
            );
            let retained = (0..resident.len()).map(|_| None).collect();
            return self.commit_cuda_hybrid(resident, host, deferred, retained, digests);
        }
        let ldes = std::sync::Arc::new(ldes);
        let tree =
            CudaMixedMerkleTree::from_ldes_with_domain(self.device_id, &ldes, self.is_domain_v6());
        let commitment = MerkleCap::new(vec![tree.root()]);
        let materialize_ldes = std::sync::Arc::clone(&ldes);
        (
            commitment,
            CudaMmcsData::Cuda {
                resident: ldes,
                materialize: Some(Box::new(move || {
                    materialize_ldes
                        .iter()
                        .map(CudaLde::to_row_major_matrix)
                        .collect()
                })),
                committed_matrices: std::sync::OnceLock::new(),
                retained_traces: std::sync::OnceLock::new(),
                tree,
            },
        )
    }

    fn commit_cuda_spillable(
        &self,
        ldes: Vec<CudaLde>,
    ) -> (
        Self::Commitment,
        Self::ProverData<RowMajorMatrix<Goldilocks>>,
    ) {
        // Mirror `commit_cuda_resident`: height groups exceeding the 4096-column
        // (32 KiB) device BLAKE3 leaf-hash limit must be hashed on the host.
        let wide_heights = host_hashed_heights(ldes.iter().map(|lde| Dimensions {
            width: lde.width(),
            height: lde.height(),
        }));
        if !wide_heights.is_empty() {
            let mut resident: Vec<Option<CudaLde>> = Vec::with_capacity(ldes.len());
            let mut host: Vec<Option<RowMajorMatrix<Goldilocks>>> = Vec::with_capacity(ldes.len());
            for lde in ldes {
                if wide_heights.contains(&lde.height()) {
                    host.push(Some(lde.to_row_major_matrix()));
                    resident.push(None);
                } else {
                    host.push(None);
                    resident.push(Some(lde));
                }
            }
            let deferred: Vec<DeferredMatrix<RowMajorMatrix<Goldilocks>>> =
                (0..resident.len()).map(|_| None).collect();
            let deferred_dimensions = vec![None; resident.len()];
            let digests = hash_host_only_height_groups(
                &host,
                &resident.iter().map(Option::as_ref).collect::<Vec<_>>(),
                &deferred_dimensions,
                &std::collections::BTreeSet::new(),
                self.leaf_domain,
            );
            let retained = (0..resident.len()).map(|_| None).collect();
            return self.commit_cuda_hybrid(resident, host, deferred, retained, digests);
        }
        let matrix_count = ldes.len();
        self.commit_cuda_hybrid(
            ldes.into_iter().map(Some).collect(),
            (0..matrix_count).map(|_| None).collect(),
            (0..matrix_count).map(|_| None).collect(),
            (0..matrix_count).map(|_| None).collect(),
            Vec::new(),
        )
    }

    fn commit_cuda_hybrid(
        &self,
        resident: Vec<Option<CudaLde>>,
        host_matrices: Vec<Option<RowMajorMatrix<Goldilocks>>>,
        deferred_matrices: Vec<DeferredMatrix<RowMajorMatrix<Goldilocks>>>,
        retained_traces: Vec<Option<RowMajorMatrix<Goldilocks>>>,
        host_digest_groups: Vec<(usize, Vec<[u8; 32]>)>,
    ) -> (
        Self::Commitment,
        Self::ProverData<RowMajorMatrix<Goldilocks>>,
    ) {
        assert_eq!(resident.len(), host_matrices.len());
        assert_eq!(resident.len(), deferred_matrices.len());
        assert_eq!(resident.len(), retained_traces.len());
        assert!(
            resident
                .iter()
                .zip(&host_matrices)
                .zip(&deferred_matrices)
                .all(|((gpu, cpu), deferred)| usize::from(gpu.is_some())
                    + usize::from(cpu.is_some())
                    + usize::from(deferred.is_some())
                    == 1),
            "every hybrid matrix must have exactly one storage backend"
        );
        let deferred_dimensions = deferred_matrices
            .iter()
            .map(|deferred| deferred.as_ref().map(|(dimensions, _)| *dimensions))
            .collect::<Vec<_>>();
        let dimensions = resident
            .iter()
            .zip(&host_matrices)
            .zip(&deferred_dimensions)
            .map(|((resident, host), deferred)| {
                resident.as_ref().map_or_else(
                    || {
                        host.as_ref()
                            .map_or_else(|| deferred.unwrap(), Matrix::dimensions)
                    },
                    |lde| Dimensions {
                        width: lde.width(),
                        height: lde.height(),
                    },
                )
            })
            .collect::<Vec<_>>();
        let resident_refs = resident.iter().map(Option::as_ref).collect::<Vec<_>>();
        let host_refs = host_matrices.iter().map(Option::as_ref).collect::<Vec<_>>();
        let tree = CudaMixedMerkleTree::from_hybrid_with_domain(
            self.device_id,
            &resident_refs,
            &host_refs,
            &deferred_dimensions,
            &host_digest_groups,
            self.is_domain_v6(),
        );
        let commitment = MerkleCap::new(vec![tree.root()]);
        let committed_matrices = host_matrices
            .into_iter()
            .map(|matrix| {
                let cell = std::sync::OnceLock::new();
                if let Some(matrix) = matrix {
                    cell.set(std::sync::Arc::new(matrix))
                        .expect("fresh hybrid matrix cell");
                }
                cell
            })
            .collect();
        let deferred_matrices = deferred_matrices
            .into_iter()
            .map(|deferred| deferred.map(|(_, worker)| std::sync::Mutex::new(Some(worker))))
            .collect();
        let resident_active = resident
            .iter()
            .map(|lde| std::sync::atomic::AtomicBool::new(lde.is_some()))
            .collect();
        let count = dimensions.len();
        (
            commitment,
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices,
                spilled_matrices: (0..count).map(|_| std::sync::OnceLock::new()).collect(),
                recompute: RecomputeTier::default(),
                deferred_matrices,
                dimensions,
                retained_traces,
                spilled_traces: std::sync::Mutex::new(Vec::new()),
                tree: HybridMerkleTree::Device(tree),
            },
        )
    }

    fn commit_cuda_mixed_spilled(
        &self,
        resident: Vec<Option<CudaLde>>,
        host_matrices: Vec<Option<RowMajorMatrix<Goldilocks>>>,
        spilled_matrices: Vec<Option<SpilledMatrix>>,
        mut prehashed: Vec<Option<Vec<[u8; 32]>>>,
        retained_traces: Vec<Option<RowMajorMatrix<Goldilocks>>>,
        spilled_traces: Vec<Option<SpilledMatrix>>,
    ) -> (
        Self::Commitment,
        Self::ProverData<RowMajorMatrix<Goldilocks>>,
    ) {
        let count = resident.len();
        assert_eq!(host_matrices.len(), count);
        assert_eq!(spilled_matrices.len(), count);
        assert_eq!(retained_traces.len(), count);
        if prehashed.is_empty() {
            prehashed = vec![None; count];
        }
        assert_eq!(prehashed.len(), count);

        let dimensions: Vec<Dimensions> = (0..count)
            .map(|i| {
                let backends = usize::from(resident[i].is_some())
                    + usize::from(host_matrices[i].is_some())
                    + usize::from(spilled_matrices[i].is_some());
                assert_eq!(
                    backends, 1,
                    "matrix {i} must have exactly one storage backend (resident, host, or spilled)"
                );
                if let Some(lde) = &resident[i] {
                    Dimensions {
                        width: lde.width(),
                        height: lde.height(),
                    }
                } else if let Some(mat) = &host_matrices[i] {
                    mat.dimensions()
                } else {
                    spilled_matrices[i].as_ref().unwrap().dimensions()
                }
            })
            .collect();
        let any_spilled = spilled_matrices.iter().any(Option::is_some);
        let max_height = hybrid_max_height(&dimensions);
        let wide_heights = host_hashed_heights(dimensions.iter().copied());
        let (free_bytes, _) = super::device_memory_info(self.device_id);
        let tree_vram_bytes = max_height.saturating_mul(96);
        let can_use_device_tree = !any_spilled
            && wide_heights.is_empty()
            && self.cap_height == 0
            && tree_vram_bytes.saturating_add(super::minimum_free_bytes()) <= free_bytes;

        let tree = if can_use_device_tree {
            let resident_refs: Vec<Option<&CudaLde>> =
                resident.iter().map(Option::as_ref).collect();
            let host_refs: Vec<Option<&RowMajorMatrix<Goldilocks>>> =
                host_matrices.iter().map(Option::as_ref).collect();
            let deferred_dims = vec![None; count];
            let host_digest_groups = hash_host_only_height_groups(
                &host_matrices,
                &resident_refs,
                &deferred_dims,
                &std::collections::BTreeSet::new(),
                self.leaf_domain,
            );
            HybridMerkleTree::Device(CudaMixedMerkleTree::from_hybrid_with_domain(
                self.device_id,
                &resident_refs,
                &host_refs,
                &deferred_dims,
                &host_digest_groups,
                self.is_domain_v6(),
            ))
        } else {
            let heights: Vec<usize> = dimensions.iter().map(|d| d.height).collect();
            let leaf_domain = self.leaf_domain;
            let device_id = self.device_id;
            let domain_v6 = self.is_domain_v6();
            let digests = build_merkle_digests_from_height_hashes(
                &heights,
                |h, group| {
                    if let &[single_idx] = group
                        && let Some(cached) = prehashed[single_idx].take()
                    {
                        debug_assert_eq!(cached.len(), h);
                        return cached;
                    }
                    let total_row_bytes: usize = group
                        .iter()
                        .map(|&idx| dimensions[idx].width * size_of::<Goldilocks>())
                        .sum();
                    let all_resident = group.iter().all(|&idx| resident[idx].is_some());
                    if all_resident
                        && total_row_bytes <= MAX_DEVICE_LEAF_ROW_BYTES
                        && h.saturating_mul(32)
                            .saturating_add(super::minimum_free_bytes())
                            <= super::device_memory_info(device_id).0
                    {
                        let res_refs: Vec<Option<&CudaLde>> =
                            group.iter().map(|&idx| resident[idx].as_ref()).collect();
                        let host_refs: Vec<Option<&RowMajorMatrix<Goldilocks>>> =
                            vec![None; group.len()];
                        return CudaMixedMerkleTree::hash_hybrid_height_group_with_domain(
                            device_id, &res_refs, &host_refs, domain_v6,
                        );
                    }
                    let block_rows = (STREAM_BLOCK_BYTES / total_row_bytes.max(size_of::<u64>()))
                        .clamp(1, 1 << 14)
                        .min(h.max(1));
                    // SAFETY: `hash_raw_multi_rows_uninit` initializes every element of `dst`.
                    unsafe {
                        blake3_simd::alloc_and_fill_digests(h, h, |dst| {
                            for start in (0..h).step_by(block_rows) {
                                let n_rows = (h - start).min(block_rows);
                                let blocks: Vec<(Vec<u8>, usize)> = group
                                    .iter()
                                    .map(|&idx| {
                                        let row_bytes =
                                            dimensions[idx].width * size_of::<Goldilocks>();
                                        let raw = if let Some(sp) = &spilled_matrices[idx] {
                                            sp.read_raw_rows(start, n_rows)
                                        } else if let Some(mat) = &host_matrices[idx] {
                                            pack_host_matrix_rows(mat, start, n_rows)
                                        } else {
                                            let lde = resident[idx].as_ref().unwrap();
                                            let mut words = vec![0u64; n_rows * lde.width()];
                                            lde.copy_rows_to_host(start, n_rows, &mut words);
                                            pack_u64_words_canonical_le(&words)
                                        };
                                        (raw, row_bytes)
                                    })
                                    .collect();
                                blake3_simd::hash_raw_multi_rows_uninit(
                                    &blocks,
                                    &mut dst[start..start + n_rows],
                                    leaf_domain,
                                );
                            }
                        })
                    }
                },
                self.compress_domain(),
            );
            HybridMerkleTree::Host(digests)
        };

        let commitment = tree.cap(self.cap_height);
        let committed_matrices = host_matrices
            .into_iter()
            .map(|matrix| {
                let cell = std::sync::OnceLock::new();
                if let Some(matrix) = matrix {
                    cell.set(std::sync::Arc::new(matrix))
                        .expect("fresh hybrid matrix cell");
                }
                cell
            })
            .collect();
        let spilled_cells = spilled_matrices
            .into_iter()
            .map(|sp| {
                let cell = std::sync::OnceLock::new();
                if let Some(sp) = sp {
                    cell.set(sp).ok().expect("fresh spilled matrix cell");
                }
                cell
            })
            .collect();
        let resident_active = resident
            .iter()
            .map(|lde| std::sync::atomic::AtomicBool::new(lde.is_some()))
            .collect();
        (
            commitment,
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices,
                spilled_matrices: spilled_cells,
                recompute: RecomputeTier::default(),
                deferred_matrices: (0..count).map(|_| None).collect(),
                dimensions,
                retained_traces,
                spilled_traces: std::sync::Mutex::new(spilled_traces),
                tree,
            },
        )
    }

    fn commit_cuda_storage(
        &self,
        ldes: Vec<RowMajorMatrix<Goldilocks>>,
    ) -> (
        Self::Commitment,
        Self::ProverData<RowMajorMatrix<Goldilocks>>,
    ) {
        let total_bytes: usize = ldes
            .iter()
            .map(|m| {
                m.height()
                    .saturating_mul(m.width())
                    .saturating_mul(size_of::<Goldilocks>())
            })
            .sum();
        let max_height = ldes.iter().map(Matrix::height).max().unwrap_or(0);
        let tree_workspace_bytes = max_height.saturating_mul(96);
        let (free_bytes, total_device_bytes) = super::device_memory_info(self.device_id);
        let min_free = super::minimum_free_bytes();
        let wide_heights = host_hashed_heights(ldes.iter().map(Matrix::dimensions));
        if total_bytes
            .saturating_add(tree_workspace_bytes)
            .saturating_add(min_free)
            > free_bytes
            || !wide_heights.is_empty()
        {
            if let Some(dir) = &self.spill_dir {
                let mut height_counts = std::collections::HashMap::<usize, usize>::new();
                for lde in &ldes {
                    *height_counts.entry(lde.height()).or_insert(0) += 1;
                }
                let mut pack = SpillPackWriter::create(dir);
                let mut spilled = Vec::with_capacity(ldes.len());
                let mut prehashed = Vec::with_capacity(ldes.len());
                for lde in ldes {
                    if height_counts[&lde.height()] == 1 {
                        let (sp, digests) = pack.append_matrix_and_hash(&lde, self.leaf_domain);
                        spilled.push(Some(sp));
                        prehashed.push(Some(digests));
                    } else {
                        spilled.push(Some(pack.append_matrix(&lde)));
                        prehashed.push(None);
                    }
                }
                pack.flush();
                let count = spilled.len();
                return self.commit_cuda_mixed_spilled(
                    (0..count).map(|_| None).collect(),
                    (0..count).map(|_| None).collect(),
                    spilled,
                    prehashed,
                    (0..count).map(|_| None).collect(),
                    Vec::new(),
                );
            }
            return self.commit_cpu_storage(ldes);
        }
        let resident = ldes
            .iter()
            .map(|matrix| CudaLde::from_row_major_matrix(self.device_id, matrix))
            .collect();
        if self.spill_dir.is_some() && total_bytes >= total_device_bytes / 8 {
            return self.commit_cuda_spillable(resident);
        }
        let (commitment, mut data) = self.commit_cuda_resident(resident);
        if let CudaMmcsData::Cuda {
            committed_matrices, ..
        } = &mut data
        {
            let _ = committed_matrices.set(ldes);
        }
        (commitment, data)
    }
}

pub(crate) fn pack_host_matrix_rows(
    mat: &RowMajorMatrix<Goldilocks>,
    start_row: usize,
    num_rows: usize,
) -> Vec<u8> {
    let width = mat.width();
    let elems = &mat.values[start_row * width..(start_row + num_rows) * width];
    let mut out = vec![0u8; elems.len() * size_of::<u64>()];
    if elems.len() >= 4096 {
        out.par_chunks_exact_mut(8)
            .zip(elems.par_iter())
            .for_each(|(dst, elem)| {
                dst.copy_from_slice(&elem.as_canonical_u64().to_le_bytes());
            });
    } else {
        for (dst, elem) in out.as_chunks_mut::<8>().0.iter_mut().zip(elems) {
            *dst = elem.as_canonical_u64().to_le_bytes();
        }
    }
    out
}

pub(crate) fn pack_u64_words_canonical_le(words: &[u64]) -> Vec<u8> {
    let mut out = vec![0u8; size_of_val(words)];
    if words.len() >= 4096 {
        out.par_chunks_exact_mut(8)
            .zip(words.par_iter())
            .for_each(|(dst, &w)| {
                dst.copy_from_slice(&Goldilocks::new(w).as_canonical_u64().to_le_bytes());
            });
    } else {
        for (dst, &w) in out.as_chunks_mut::<8>().0.iter_mut().zip(words) {
            *dst = Goldilocks::new(w).as_canonical_u64().to_le_bytes();
        }
    }
    out
}

impl Mmcs<Goldilocks> for CudaMmcs {
    type ProverData<M> = CudaMmcsData<M>;
    type Commitment = MerkleCap<Goldilocks, [u8; 32]>;
    type Proof = Vec<[u8; 32]>;
    type MultiProof = <CpuMmcs as Mmcs<Goldilocks>>::MultiProof;
    type Error = MerkleTreeError;

    fn commit<M: Matrix<Goldilocks>>(
        &self,
        inputs: Vec<M>,
    ) -> (Self::Commitment, Self::ProverData<M>) {
        // Small commitments stay on the CPU, and so does one with a height
        // group wider than the device leaf kernel hashes (32 KiB per row);
        // the CPU MMCS is the reference the device tree reproduces.
        let device_hashable = host_hashed_heights(inputs.iter().map(|matrix| Dimensions {
            width: matrix.width(),
            height: matrix.height(),
        }))
        .is_empty();
        let total_cells: usize = inputs
            .iter()
            .map(|matrix| matrix.height().saturating_mul(matrix.width()))
            .sum();
        let total_bytes = total_cells.saturating_mul(size_of::<Goldilocks>());
        let max_height = inputs.iter().map(Matrix::height).max().unwrap_or(0);
        let tree_workspace_bytes = max_height.saturating_mul(96);
        let (free_bytes, _) = super::device_memory_info(self.device_id);
        if device_hashable
            && total_cells > 1 << 18
            && total_bytes
                .saturating_add(tree_workspace_bytes)
                .saturating_add(super::minimum_free_bytes())
                <= free_bytes
        {
            let resident: Vec<_> = inputs
                .iter()
                .map(|matrix| {
                    let values = (0..matrix.height())
                        .flat_map(|row| matrix.row(row).unwrap())
                        .collect();
                    CudaLde::from_row_major_matrix(
                        self.device_id,
                        &RowMajorMatrix::new(values, matrix.width()),
                    )
                })
                .collect();
            let resident = std::sync::Arc::new(resident);
            let tree = CudaMixedMerkleTree::from_ldes_with_domain(
                self.device_id,
                &resident,
                self.is_domain_v6(),
            );
            let commitment = MerkleCap::new(vec![tree.root()]);
            let committed_matrices = std::sync::OnceLock::new();
            committed_matrices
                .set(inputs)
                .ok()
                .expect("fresh CUDA matrix cell");
            return (
                commitment,
                CudaMmcsData::Cuda {
                    resident,
                    materialize: None,
                    committed_matrices,
                    retained_traces: std::sync::OnceLock::new(),
                    tree,
                },
            );
        }
        let (commitment, data) = self.cpu.commit(inputs);
        (commitment, CudaMmcsData::Cpu(data))
    }

    fn open_batch<M: Matrix<Goldilocks>>(
        &self,
        index: usize,
        prover_data: &Self::ProverData<M>,
    ) -> BatchOpening<Goldilocks, Self> {
        match prover_data {
            CudaMmcsData::Cpu(data) => {
                let opening = self.cpu.open_batch(index, data);
                BatchOpening::new(opening.opened_values, opening.opening_proof)
            }
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                deferred_matrices,
                recompute,
                dimensions,
                tree,
                ..
            } => BatchOpening::new(
                hybrid_open_row(
                    resident,
                    resident_active,
                    committed_matrices,
                    spilled_matrices,
                    deferred_matrices,
                    recompute,
                    dimensions,
                    index,
                ),
                tree.open_siblings_with(index, self.cap_height, |height, rows| {
                    hybrid_hash_height_rows(
                        resident,
                        resident_active,
                        committed_matrices,
                        spilled_matrices,
                        deferred_matrices,
                        recompute,
                        dimensions,
                        self.leaf_domain,
                        height,
                        rows,
                    )
                }),
            ),
            CudaMmcsData::Cuda { resident, tree, .. } => {
                let opened_values = mixed_lde_open_row(resident, index);
                BatchOpening::new(opened_values, tree.open_siblings(index))
            }
        }
    }

    fn get_matrices<'a, M: Matrix<Goldilocks>>(
        &self,
        prover_data: &'a Self::ProverData<M>,
    ) -> Vec<&'a M> {
        match prover_data {
            CudaMmcsData::Cpu(data) => self.cpu.get_matrices(data),
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                materialize,
                materialize_spilled,
                committed_matrices,
                spilled_matrices,
                deferred_matrices,
                recompute,
                ..
            } => resident
                .iter()
                .enumerate()
                .map(|(index, resident)| {
                    if resident.is_some()
                        && resident_active[index].load(std::sync::atomic::Ordering::Acquire)
                    {
                        committed_matrices[index]
                            .get_or_init(|| {
                                std::sync::Arc::new(materialize(resident.as_ref().unwrap()))
                            })
                            .as_ref()
                    } else if let Some(sp) = spilled_matrices[index].get() {
                        committed_matrices[index]
                            .get_or_init(|| std::sync::Arc::new(materialize_spilled(sp)))
                            .as_ref()
                    } else {
                        hybrid_matrix(committed_matrices, deferred_matrices, recompute, index)
                    }
                })
                .collect(),
            CudaMmcsData::Cuda {
                committed_matrices,
                materialize,
                ..
            } => committed_matrices
                .get_or_init(|| {
                    materialize
                        .as_ref()
                        .expect("CUDA matrices have no materializer")()
                })
                .iter()
                .collect(),
        }
    }

    fn get_matrix_heights<M: Matrix<Goldilocks>>(
        &self,
        prover_data: &Self::ProverData<M>,
    ) -> Vec<usize> {
        match prover_data {
            CudaMmcsData::Cpu(data) => self.cpu.get_matrix_heights(data),
            CudaMmcsData::Hybrid { dimensions, .. } => dimensions
                .iter()
                .map(|dimensions| dimensions.height)
                .collect(),
            CudaMmcsData::Cuda { resident, .. } => resident.iter().map(CudaLde::height).collect(),
        }
    }

    fn get_max_height<M: Matrix<Goldilocks>>(&self, prover_data: &Self::ProverData<M>) -> usize {
        match prover_data {
            CudaMmcsData::Cpu(data) => self.cpu.get_max_height(data),
            CudaMmcsData::Hybrid { dimensions, .. } => hybrid_max_height(dimensions),
            CudaMmcsData::Cuda { resident, .. } => {
                resident.iter().map(CudaLde::height).max().unwrap()
            }
        }
    }

    fn verify_batch(
        &self,
        commit: &Self::Commitment,
        dimensions: &[Dimensions],
        index: usize,
        batch_opening: BatchOpeningRef<'_, Goldilocks, Self>,
    ) -> Result<(), Self::Error> {
        verify_merkle_cap_len(self.cap_height(), commit, dimensions)?;
        self.cpu.verify_batch(
            commit,
            dimensions,
            index,
            BatchOpeningRef::new(batch_opening.opened_values, batch_opening.opening_proof),
        )
    }

    fn open_multi_batch<M: Matrix<Goldilocks>>(
        &self,
        indices: &[usize],
        prover_data: &Self::ProverData<M>,
    ) -> (Vec<Vec<Vec<Goldilocks>>>, Self::MultiProof) {
        match prover_data {
            CudaMmcsData::Cpu(data) => self.cpu.open_multi_batch(indices, data),
            CudaMmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                deferred_matrices,
                recompute,
                dimensions,
                tree,
                ..
            } => {
                // The proof first: regenerated rows rehashed for it include
                // the opened rows, which recomputed LDEs then serve again.
                let opening_proof =
                    tree.open_pruned_siblings_with(indices, self.cap_height, |height, rows| {
                        hybrid_hash_height_rows(
                            resident,
                            resident_active,
                            committed_matrices,
                            spilled_matrices,
                            deferred_matrices,
                            recompute,
                            dimensions,
                            self.leaf_domain,
                            height,
                            rows,
                        )
                    });
                let opened_values = hybrid_open_rows(
                    resident,
                    resident_active,
                    committed_matrices,
                    spilled_matrices,
                    deferred_matrices,
                    recompute,
                    dimensions,
                    indices,
                );
                (opened_values, opening_proof)
            }
            CudaMmcsData::Cuda { resident, tree, .. } => {
                let opened_values = if indices.is_empty() {
                    Vec::new()
                } else {
                    mixed_lde_open_rows(resident, indices)
                };
                let opening_proof = tree.open_pruned_siblings(indices);
                (opened_values, opening_proof)
            }
        }
    }

    fn verify_multi_batch<R: AsRef<[Goldilocks]> + PartialEq>(
        &self,
        commit: &Self::Commitment,
        dimensions: &[Dimensions],
        indices: &[usize],
        opened_values: &[Vec<R>],
        proof: &Self::MultiProof,
    ) -> Result<(), Self::Error> {
        verify_merkle_cap_len(self.cap_height(), commit, dimensions)?;
        self.cpu
            .verify_multi_batch(commit, dimensions, indices, opened_values, proof)
    }
}

impl CapValidatingMmcs<Goldilocks> for CudaMmcs {
    fn validate_commitment_cap_for_log_height(
        &self,
        commit: &Self::Commitment,
        log_max_height: usize,
    ) -> Result<(), Self::Error> {
        verify_merkle_cap_len_for_log_height(self.cap_height(), commit, log_max_height)
    }
    fn empty_multi_proof() -> Self::MultiProof {
        PrunedMerklePaths {
            sibling_hashes: Vec::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use p3_commit::Mmcs;
    use p3_field::PrimeCharacteristicRing;

    use super::*;

    fn matrix(height: usize, width: usize, offset: usize) -> RowMajorMatrix<Goldilocks> {
        RowMajorMatrix::new(
            (0..height * width)
                .map(|index| Goldilocks::from_usize(offset + index))
                .collect(),
            width,
        )
    }

    #[test]
    fn wide_height_groups_are_hashed_on_the_host() {
        let d = |width, height| Dimensions { width, height };
        // 131_072 columns of 8 bytes is exactly the 1 MiB the leaf kernel takes.
        assert!(host_hashed_heights([d(131_072, 8)]).is_empty());
        assert_eq!(
            host_hashed_heights([d(131_073, 8)])
                .into_iter()
                .collect::<Vec<_>>(),
            vec![8]
        );
        // Matrices at one height share a leaf row, so their widths add up;
        // other heights are judged on their own.
        assert_eq!(
            host_hashed_heights([
                d(80_000, 16),
                d(51_073, 16),
                d(131_070, 4),
                d(10, 4),
                d(14, 4096),
            ])
            .into_iter()
            .collect::<Vec<_>>(),
            vec![4, 16]
        );
    }

    /// The dimensions of the Aiur BLAKE3 hashing test's stage-one traces at
    /// size 64: the height-4 group is 9,731 columns wide, 78 KB per leaf row.
    #[test]
    fn resident_commit_with_a_wide_height_group_matches_the_cpu() {
        let dims = [
            (4096, 14),
            (2048, 14),
            (4096, 17),
            (4, 37),
            (4, 35),
            (4, 371),
            (4, 9282),
            (256, 110),
            (4, 6),
            (1024, 3),
            (262144, 10),
        ];
        let matrices: Vec<_> = dims
            .iter()
            .enumerate()
            .map(|(i, &(height, width))| matrix(height, width, 7 * i + 1))
            .collect();
        let cpu = CpuMmcs::new(
            SerializingHasher::new(DomainBlake3::new(Blake3Domain::Plain)),
            DomainCompressionFunction::new(DomainBlake3::new(Blake3Domain::Plain)),
            0,
        );
        let (expected_commitment, expected_data) = cpu.commit(matrices.clone());
        let indices = [0, 3, 1000, 262143];
        let expected_openings: Vec<_> = indices
            .iter()
            .map(|&i| cpu.open_batch(i, &expected_data))
            .collect();
        let mmcs = CudaMmcs::with_device(cpu, 0);
        let ldes = matrices
            .iter()
            .map(|m| CudaLde::from_row_major_matrix(mmcs.device_id, m))
            .collect();
        let (commitment, data) = mmcs.commit_cuda_resident(ldes);
        assert_eq!(commitment, expected_commitment);
        for (&index, expected) in indices.iter().zip(&expected_openings) {
            let opening = mmcs.open_batch(index, &data);
            assert_eq!(opening.opened_values, expected.opened_values);
        }
    }

    #[test]
    fn hybrid_openings_survive_device_spill() {
        let matrices = vec![matrix(16, 2, 3), matrix(8, 3, 71), matrix(16, 1, 109)];
        let cpu = CpuMmcs::new(
            SerializingHasher::new(DomainBlake3::new(Blake3Domain::Plain)),
            DomainCompressionFunction::new(DomainBlake3::new(Blake3Domain::Plain)),
            0,
        );
        let (expected_commitment, expected_data) = cpu.commit(matrices.clone());
        let expected_opening = cpu.open_batch(5, &expected_data);

        let mmcs = CudaMmcs::with_device(cpu, 0);
        let resident = vec![
            Some(CudaLde::from_row_major_matrix(mmcs.device_id, &matrices[0])),
            None,
            None,
        ];
        let host_matrices = vec![None, Some(matrices[1].clone()), Some(matrices[2].clone())];
        let host_digest_groups = hash_host_only_height_groups(
            &host_matrices,
            &resident.iter().map(Option::as_ref).collect::<Vec<_>>(),
            &[None, None, None],
            &std::collections::BTreeSet::new(),
            Blake3Domain::Plain,
        );
        let retained_traces = vec![None, None, None];
        let deferred_matrices = vec![None, None, None];
        let (commitment, data) = mmcs.commit_cuda_hybrid(
            resident,
            host_matrices,
            deferred_matrices,
            retained_traces,
            host_digest_groups,
        );
        assert_eq!(commitment, expected_commitment);

        let resident_opening = mmcs.open_batch(5, &data);
        assert_eq!(
            resident_opening.opened_values,
            expected_opening.opened_values
        );
        assert_eq!(
            resident_opening.opening_proof,
            expected_opening.opening_proof
        );

        mmcs.ensure_device_headroom(&data, usize::MAX, None, "test");
        assert!(!(0..matrices.len()).any(|index| mmcs.is_matrix_cuda_resident(&data, index)));
        let spilled_opening = mmcs.open_batch(5, &data);
        assert_eq!(
            spilled_opening.opened_values,
            expected_opening.opened_values
        );
        assert_eq!(
            spilled_opening.opening_proof,
            expected_opening.opening_proof
        );
    }

    #[test]
    fn truncated_merkle_tree_matches_full_digests_across_mixed_heights_and_catches_tampering() {
        let matrices = vec![
            matrix(64, 5, 11),
            matrix(16, 3, 203),
            matrix(64, 2, 509),
            matrix(4, 7, 911),
            matrix(8, 4, 1301),
        ];
        let dimensions: Vec<Dimensions> = matrices.iter().map(Matrix::dimensions).collect();
        let heights: Vec<usize> = dimensions.iter().map(|d| d.height).collect();

        let hash_from = |mats: &[RowMajorMatrix<Goldilocks>],
                         leaf_domain: Blake3Domain,
                         height: usize,
                         rows: &[usize]|
         -> Vec<[u8; 32]> {
            let group: Vec<usize> = mats
                .iter()
                .enumerate()
                .filter_map(|(i, m)| (m.height() == height).then_some(i))
                .collect();
            let hasher = SerializingHasher::new(DomainBlake3::new(leaf_domain));
            rows.iter()
                .map(|&row| {
                    hasher.hash_iter(group.iter().flat_map(|&idx| mats[idx].row(row).unwrap()))
                })
                .collect()
        };

        for domain_v6 in [false, true] {
            let leaf_domain = if domain_v6 {
                Blake3Domain::MerkleLeaf
            } else {
                Blake3Domain::Plain
            };
            let compress_domain = if domain_v6 {
                Blake3Domain::MerkleCompress
            } else {
                Blake3Domain::Plain
            };
            let full = build_merkle_digests_from_height_hashes(
                &heights,
                |h, group| {
                    let hasher = SerializingHasher::new(DomainBlake3::new(leaf_domain));
                    (0..h)
                        .map(|row| {
                            hasher.hash_iter(
                                group
                                    .iter()
                                    .flat_map(|&idx| matrices[idx].row(row).unwrap()),
                            )
                        })
                        .collect()
                },
                compress_domain,
            );

            for cap_height in [0usize, 1] {
                // Sweep caps that produce drop_levels = 0, 1, 2, 3, 4, 5 (covering
                // matrices injected below, at, and strictly above `drop_levels`).
                for max_bytes in [8192usize, 2048, 1024, 512, 256, 128] {
                    let truncated = TruncatedMerkleTree::from_merkle_digests(
                        &full,
                        dimensions.clone(),
                        cap_height,
                        max_bytes,
                        domain_v6,
                    );
                    assert_eq!(truncated.cap(cap_height), full.cap(cap_height));
                    assert!(
                        truncated.verify_spot_check(|h, rows| hash_from(
                            &matrices,
                            leaf_domain,
                            h,
                            rows
                        )),
                        "spot-check should pass for domain_v6={domain_v6} cap={cap_height} drop={}",
                        truncated.drop_levels()
                    );
                    for idx in 0..64usize {
                        assert_eq!(
                            truncated.open_single_proof(idx, cap_height, |h, rows| {
                                hash_from(&matrices, leaf_domain, h, rows)
                            }),
                            full.open_single_proof(idx, cap_height),
                            "single opening mismatch at idx={idx} domain_v6={domain_v6} drop={}",
                            truncated.drop_levels()
                        );
                    }
                    for queries in [
                        &[0usize][..],
                        &[0, 1],
                        &[3, 7, 15, 16, 31, 63],
                        &[5, 5, 12, 13, 44, 62],
                    ] {
                        assert_eq!(
                            truncated
                                .open_multi_proof(queries, cap_height, |h, rows| {
                                    hash_from(&matrices, leaf_domain, h, rows)
                                })
                                .sibling_hashes,
                            full.open_multi_proof(queries, cap_height).sibling_hashes,
                            "multi opening mismatch for queries={queries:?} domain_v6={domain_v6} drop={}",
                            truncated.drop_levels()
                        );
                    }

                    // Tampering 1 cell at max height (64), mid height (16), and
                    // low height (4, strictly above drop_levels when drop_levels <= 3)
                    // must fail `verify_spot_check`.
                    for tamper_matrix in [0usize, 1, 3] {
                        let mut bad = matrices.clone();
                        bad[tamper_matrix].values[0] += Goldilocks::ONE;
                        assert!(
                            !truncated.verify_spot_check(|h, rows| hash_from(
                                &bad,
                                leaf_domain,
                                h,
                                rows
                            )),
                            "spot-check must reject tampered matrix {tamper_matrix} at drop={}",
                            truncated.drop_levels()
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn cuda_truncated_tree_extraction_and_opening_match_device_tree() {
        let matrices = [
            matrix(256, 5, 17),
            matrix(64, 3, 211),
            matrix(256, 2, 521),
            matrix(16, 4, 919),
        ];
        let dimensions: Vec<Dimensions> = matrices.iter().map(Matrix::dimensions).collect();

        for mmcs in [CudaMmcs::new_plain(0, 0), CudaMmcs::new_v6(0, 0)] {
            let ldes: Vec<CudaLde> = matrices
                .iter()
                .map(|m| CudaLde::from_row_major_matrix(mmcs.device_id, m))
                .collect();
            let (expected_commit, device_data) = mmcs.commit_cuda_resident(ldes);

            // Cap at 2048 bytes (~64 digests) -> drop_levels >= 3 on 256 rows.
            let truncated = mmcs
                .extract_truncated_tree(&device_data, 2048)
                .expect("device tree must produce a truncated tree");
            assert!(truncated.drop_levels() >= 3);
            assert_eq!(truncated.cap(0), expected_commit);

            let rebuilt_ldes: Vec<Option<CudaLde>> = matrices
                .iter()
                .map(|m| Some(CudaLde::from_row_major_matrix(mmcs.device_id, m)))
                .collect();
            let count = matrices.len();
            let active: Vec<std::sync::atomic::AtomicBool> = (0..count)
                .map(|_| std::sync::atomic::AtomicBool::new(true))
                .collect();
            let committed: Vec<std::sync::OnceLock<std::sync::Arc<RowMajorMatrix<Goldilocks>>>> =
                (0..count).map(|_| std::sync::OnceLock::new()).collect();
            let spilled: Vec<std::sync::OnceLock<SpilledMatrix>> =
                (0..count).map(|_| std::sync::OnceLock::new()).collect();
            let deferred: Vec<DeferredWorker<RowMajorMatrix<Goldilocks>>> =
                (0..count).map(|_| None).collect();
            assert!(truncated.verify_spot_check(|h, rows| {
                hybrid_hash_height_rows(
                    &rebuilt_ldes,
                    &active,
                    &committed,
                    &spilled,
                    &deferred,
                    &RecomputeTier::default(),
                    &dimensions,
                    mmcs.leaf_domain(),
                    h,
                    rows,
                )
            }));

            let truncated_data = CudaMmcsData::Hybrid {
                resident: rebuilt_ldes,
                resident_active: active,
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices: committed,
                spilled_matrices: spilled,
                recompute: RecomputeTier::default(),
                deferred_matrices: deferred,
                dimensions: dimensions.clone(),
                retained_traces: (0..count).map(|_| None).collect(),
                spilled_traces: std::sync::Mutex::new(Vec::new()),
                tree: HybridMerkleTree::Truncated(truncated),
            };

            let queries = [0usize, 1, 7, 19, 64, 127, 199, 255];
            for &idx in &queries {
                let expected = mmcs.open_batch(idx, &device_data);
                let actual = mmcs.open_batch(idx, &truncated_data);
                assert_eq!(actual.opened_values, expected.opened_values);
                assert_eq!(actual.opening_proof, expected.opening_proof);
                mmcs.verify_batch(
                    &expected_commit,
                    &dimensions,
                    idx,
                    BatchOpeningRef::new(&actual.opened_values, &actual.opening_proof),
                )
                .unwrap();
            }

            let (exp_vals, exp_proof) = mmcs.open_multi_batch(&queries, &device_data);
            let (act_vals, act_proof) = mmcs.open_multi_batch(&queries, &truncated_data);
            assert_eq!(act_vals, exp_vals);
            assert_eq!(act_proof.sibling_hashes, exp_proof.sibling_hashes);
            mmcs.verify_multi_batch(
                &expected_commit,
                &dimensions,
                &queries,
                &act_vals,
                &act_proof,
            )
            .unwrap();
        }
    }

    #[test]
    fn cuda_retained_1x_and_truncated_tree_match_full_commit() {
        use crate::config::ProofConfig;
        use crate::types::{
            Challenger, CommitmentParameters, ExtVal, FriParameters, GoldilocksBlake3Config,
        };
        use crate::witness::TraceSource;
        use p3_util::log2_strict_usize;

        let config = GoldilocksBlake3Config::with_device(
            CommitmentParameters {
                log_blowup: 2,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries: 8,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 0,
            },
            Some(0),
        );
        let pcs: &crate::types::InnerPcs = config.pcs();
        let shapes = [(128, 7), (64, 5), (128, 13), (32, 4), (128, 2)];
        let matrices: Vec<RowMajorMatrix<Goldilocks>> = shapes
            .iter()
            .enumerate()
            .map(|(seed, &(h, w))| matrix(h, w, (seed + 1) * 131))
            .collect();
        let make_evals = || {
            matrices
                .iter()
                .map(|m| {
                    let domain = TwoAdicMultiplicativeCoset::new(
                        Goldilocks::ONE,
                        log2_strict_usize(m.height()),
                    )
                    .unwrap();
                    (domain, TraceSource::Host(m.clone()))
                })
                .collect::<Vec<_>>()
        };

        let r2_retain = [true, false, true, false, true];
        let (expected_commit, expected_data) = crate::cuda::witness::commit_streaming::<
            ExtVal,
            Challenger,
        >(pcs, make_evals(), &r2_retain);

        // Round 1: retain all 1x device traces, extract compact tree + 1x device + 1x host traces,
        // then drop Round-1 `Stage1` data before Round 2.
        let r1_retain = vec![true; matrices.len()];
        let (r1_commit, mut r1_data) = crate::cuda::witness::commit_streaming::<ExtVal, Challenger>(
            pcs,
            make_evals(),
            &r1_retain,
        );
        assert_eq!(r1_commit, expected_commit);

        let truncated = pcs
            .mmcs
            .extract_truncated_tree(&r1_data, 2048)
            .expect("truncated tree extraction");
        let (dev_1x, dev_bytes, dev_count) = pcs
            .mmcs
            .take_stage_1_device_traces(&mut r1_data, 2, true, true)
            .expect("device 1x trace detachment");
        let expected_bytes: usize = shapes
            .iter()
            .map(|&(h, w)| h * w * size_of::<Goldilocks>())
            .sum();
        assert_eq!(dev_count, matrices.len());
        assert_eq!(dev_bytes, expected_bytes);

        let host_1x = pcs.mmcs.take_stage_1_host_traces(&mut r1_data);
        assert_eq!(host_1x.len(), matrices.len());
        for (recovered, orig) in host_1x.iter().zip(&matrices) {
            assert_eq!(recovered.as_ref().expect("recovered host matrix"), orig);
        }
        // Drop Round-1 4x LDEs and Merkle tree completely before Round 2.
        drop(r1_data);

        // Round 2: commit directly from detached 1x device traces + truncated Merkle tree.
        let (r2_commit, r2_data) =
            crate::cuda::witness::commit_with_retained::<ExtVal, Challenger>(
                pcs,
                make_evals(),
                &r2_retain,
                Some(truncated),
                Some(dev_1x),
            )
            .unwrap_or_else(|_| panic!("retained 1x + truncated tree commit must succeed"));
        assert_eq!(r2_commit, expected_commit);

        for (idx, &expect_kept) in r2_retain.iter().enumerate() {
            let lde = r2_data.resident(idx).expect("resident LDE");
            assert_eq!(
                lde.has_device_trace(),
                expect_kept,
                "matrix {idx} device 1x trace retention mismatch"
            );
        }

        let dims = pcs.mmcs.matrix_dimensions(&expected_data);
        let queries = [0usize, 1, 13, 63, 128, 255, 400, 511];
        for &idx in &queries {
            let exp = pcs.mmcs.open_batch(idx, &expected_data);
            let act = pcs.mmcs.open_batch(idx, &r2_data);
            assert_eq!(act.opened_values, exp.opened_values);
            assert_eq!(act.opening_proof, exp.opening_proof);
            pcs.mmcs
                .verify_batch(
                    &expected_commit,
                    &dims,
                    idx,
                    BatchOpeningRef::new(&act.opened_values, &act.opening_proof),
                )
                .unwrap();
        }
        let (exp_vals, exp_proof) = pcs.mmcs.open_multi_batch(&queries, &expected_data);
        let (act_vals, act_proof) = pcs.mmcs.open_multi_batch(&queries, &r2_data);
        assert_eq!(act_vals, exp_vals);
        assert_eq!(act_proof.sibling_hashes, exp_proof.sibling_hashes);
        pcs.mmcs
            .verify_multi_batch(&expected_commit, &dims, &queries, &act_vals, &act_proof)
            .unwrap();
    }
}

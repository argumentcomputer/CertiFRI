//! CUDA transparent `BLAKE2b-512` MMCS (`v7`, `F9 00`) with 64-byte (`[u64; 8]`)
//! digests, mixed-height binary Merkle trees, and `DeviceMemoryReservation`-aware
//! VRAM eviction.
//!
//! Guarantees 100% bit-identical commitments, single-batch proofs, and pruned
//! multi-batch proofs (`PrunedMerklePaths<u64, 8>`) with CPU [`V7FieldMmcs`].

use core::cmp::Reverse;
use core::ffi::c_void;
use core::mem::size_of;
use core::ptr::NonNull;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, OnceLock};

use itertools::Itertools;
use p3_commit::{BatchOpening, BatchOpeningRef, ExtensionMmcs, Mmcs};
use p3_field::{BasedVectorSpace, ExtensionField, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::{Dimensions, Matrix};
use p3_maybe_rayon::prelude::*;
use p3_merkle_tree::{MerkleTreeError, PrunedMerklePaths};
use p3_symmetric::{MerkleCap, SerializingHasher};
use p3_util::log2_strict_usize;

use super::v7_plan::{V7_DIGEST_BYTES, V7_DIGEST_WORDS, V7CudaDomain};
use super::{
    CudaLde, check_cuda, mixed_lde_open_row, mixed_lde_open_row_at_height, mixed_lde_open_rows,
    mixed_lde_open_rows_at_height,
};
use crate::p3_adapter::cap::{CapValidatingMmcs, verify_merkle_cap_len_for_log_height};
use crate::p3_adapter::domain_blake2b::{
    Blake2b512Compression, Blake2bDomain, Commitment64, Digest64, DomainBlake2b512, V7FieldMmcs,
};
use crate::p3_adapter::spill::{SpillPackWriter, SpilledMatrix};

unsafe extern "C" {
    pub(crate) fn multi_stark_cuda_v7_zk_leaf_salt_bytes() -> usize;

    #[allow(dead_code)]
    pub(crate) fn multi_stark_cuda_v7_hash_hybrid_height_group(
        device_id: i32,
        host_digests: *mut u64,
        lde_handles: *const *const c_void,
        host_values: *const *const u64,
        widths: *const usize,
        heights: *const usize,
        matrix_count: usize,
        height: usize,
        leaf_domain_id: u32,
        salt_seed: *const u8,
        salt_total_height: usize,
        salt_start_row: usize,
    ) -> i32;

    pub(crate) fn multi_stark_cuda_v7_mixed_merkle_create_from_ldes(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u64,
        lde_handles: *const *const c_void,
        lde_count: usize,
        leaf_domain_id: u32,
        compress_domain_id: u32,
        salt_seed: *const u8,
    ) -> i32;

    pub(crate) fn multi_stark_cuda_v7_mixed_merkle_create_hybrid(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u64,
        lde_handles: *const *const c_void,
        host_values: *const *const u64,
        widths: *const usize,
        heights: *const usize,
        matrix_count: usize,
        host_digest_groups: *const *const u64,
        host_digest_heights: *const usize,
        host_digest_group_count: usize,
        leaf_domain_id: u32,
        compress_domain_id: u32,
        salt_seed: *const u8,
    ) -> i32;

    pub(crate) fn multi_stark_cuda_v7_fri_merkle_create(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u64,
        codeword_handle: *const c_void,
        arity: usize,
        leaf_domain_id: u32,
        compress_domain_id: u32,
        salt_seed: *const u8,
    ) -> i32;

    pub(crate) fn multi_stark_cuda_v7_mixed_merkle_open(
        device_id: i32,
        handle: *const c_void,
        index: usize,
        siblings: *mut u64,
    ) -> i32;

    pub(crate) fn multi_stark_cuda_v7_mixed_merkle_open_batch(
        device_id: i32,
        handle: *const c_void,
        indices: *const u64,
        query_count: usize,
        siblings: *mut u64,
    ) -> i32;

    #[allow(dead_code)]
    pub(crate) fn multi_stark_cuda_v7_mixed_merkle_copy_upper(
        device_id: i32,
        handle: *const c_void,
        drop_levels: usize,
        host_digests: *mut u64,
    ) -> i32;

    pub(crate) fn multi_stark_cuda_v7_mixed_merkle_destroy(
        device_id: i32,
        handle: *mut c_void,
    ) -> i32;
}

/// Device-resident binary `BLAKE2b-512` mixed-height Merkle tree (`64 B` digests).
#[doc(hidden)]
pub struct CudaV7MixedMerkleTree {
    device_id: i32,
    handle: NonNull<c_void>,
    root: Digest64,
    row_count: usize,
}

unsafe impl Send for CudaV7MixedMerkleTree {}
unsafe impl Sync for CudaV7MixedMerkleTree {}

impl CudaV7MixedMerkleTree {
    /// Builds a transparent or `v7-zk` salted mixed-height `BLAKE2b-512` tree
    /// directly from resident [`CudaLde`] matrices.
    #[must_use]
    pub(crate) fn from_ldes(
        device_id: i32,
        ldes: &[CudaLde],
        leaf_domain: Blake2bDomain,
        compress_domain: Blake2bDomain,
        salt_seed: Option<&[u8; 32]>,
    ) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert!(!ldes.is_empty(), "v7 mixed Merkle tree has no resident LDEs");
        assert!(
            ldes.iter().all(|lde| lde.device_id() == device_id),
            "v7 resident LDEs belong to different CUDA devices"
        );
        let handles: Vec<*const c_void> = ldes.iter().map(CudaLde::raw_handle).collect();
        let mut handle = core::ptr::null_mut();
        let mut root = [0u64; V7_DIGEST_WORDS];
        let salt_ptr = salt_seed.map_or(core::ptr::null(), |s| s.as_ptr());
        let status = unsafe {
            multi_stark_cuda_v7_mixed_merkle_create_from_ldes(
                device_id,
                &mut handle,
                root.as_mut_ptr(),
                handles.as_ptr(),
                handles.len(),
                V7CudaDomain::from_blake2b(leaf_domain).id(),
                V7CudaDomain::from_blake2b(compress_domain).id(),
                salt_ptr,
            )
        };
        check_cuda(status, "v7 resident LDE BLAKE2b-512 Merkle tree creation");
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null v7 Merkle handle"),
            root,
            row_count: ldes.iter().map(CudaLde::height).max().unwrap(),
        }
    }

    /// Builds a transparent or `v7-zk` salted mixed-height `BLAKE2b-512` tree
    /// from any combination of resident [`CudaLde`]s, host matrices (streamed in
    /// bounded row windows), and pre-hashed height digest groups.
    #[allow(clippy::too_many_arguments)]
    #[must_use]
    pub(crate) fn from_hybrid(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        prehashed_heights: &[Option<Dimensions>],
        host_digest_groups: &[(usize, Vec<Digest64>)],
        leaf_domain: Blake2bDomain,
        compress_domain: Blake2bDomain,
        salt_seed: Option<&[u8; 32]>,
    ) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert_eq!(ldes.len(), host_matrices.len());
        assert_eq!(ldes.len(), prehashed_heights.len());
        assert!(!ldes.is_empty(), "v7 hybrid Merkle tree has no matrices");
        assert!(
            ldes.iter().flatten().all(|lde| lde.device_id() == device_id),
            "v7 hybrid LDEs span CUDA devices"
        );
        for (h, digests) in host_digest_groups {
            assert!(h.is_power_of_two(), "host digest group height not pow2");
            assert_eq!(*h, digests.len(), "host digest group length mismatch");
        }
        let handles: Vec<*const c_void> = ldes
            .iter()
            .map(|lde| lde.map_or(core::ptr::null(), CudaLde::raw_handle))
            .collect();
        let host_ptrs: Vec<*const u64> = host_matrices
            .iter()
            .map(|m| m.map_or(core::ptr::null(), |mat| mat.values.as_ptr().cast()))
            .collect();
        let widths: Vec<usize> = ldes
            .iter()
            .zip(host_matrices)
            .zip(prehashed_heights)
            .map(|((lde, mat), pre)| {
                lde.map_or_else(
                    || mat.map_or_else(|| pre.unwrap().width, Matrix::width),
                    CudaLde::width,
                )
            })
            .collect();
        let heights: Vec<usize> = ldes
            .iter()
            .zip(host_matrices)
            .zip(prehashed_heights)
            .map(|((lde, mat), pre)| {
                lde.map_or_else(
                    || mat.map_or_else(|| pre.unwrap().height, Matrix::height),
                    CudaLde::height,
                )
            })
            .collect();
        let digest_ptrs: Vec<*const u64> = host_digest_groups
            .iter()
            .map(|(_, d)| d.as_ptr().cast())
            .collect();
        let digest_heights: Vec<usize> = host_digest_groups.iter().map(|(h, _)| *h).collect();
        let mut handle = core::ptr::null_mut();
        let mut root = [0u64; V7_DIGEST_WORDS];
        let salt_ptr = salt_seed.map_or(core::ptr::null(), |s| s.as_ptr());
        let status = unsafe {
            multi_stark_cuda_v7_mixed_merkle_create_hybrid(
                device_id,
                &mut handle,
                root.as_mut_ptr(),
                handles.as_ptr(),
                host_ptrs.as_ptr(),
                widths.as_ptr(),
                heights.as_ptr(),
                ldes.len(),
                digest_ptrs.as_ptr(),
                digest_heights.as_ptr(),
                host_digest_groups.len(),
                V7CudaDomain::from_blake2b(leaf_domain).id(),
                V7CudaDomain::from_blake2b(compress_domain).id(),
                salt_ptr,
            )
        };
        check_cuda(status, "v7 hybrid BLAKE2b-512 Merkle tree creation");
        let row_count = heights.into_iter().max().unwrap();
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null v7 Merkle handle"),
            root,
            row_count,
        }
    }

    /// Builds a FRI commit-phase `BLAKE2b-512` tree directly from a resident
    /// `Fp^5` codeword (`width == 5`) folded with `arity = 2^log_arity`.
    #[must_use]
    pub(crate) fn from_fri_codeword(
        codeword: &CudaLde,
        arity: usize,
        leaf_domain: Blake2bDomain,
        compress_domain: Blake2bDomain,
        salt_seed: Option<&[u8; 32]>,
    ) -> Self {
        assert_eq!(codeword.width(), 5, "v7 FRI codeword width must be 5");
        assert!(arity.is_power_of_two(), "FRI arity must be a power of two");
        assert_eq!(codeword.height() % arity, 0);
        let mut handle = core::ptr::null_mut();
        let mut root = [0u64; V7_DIGEST_WORDS];
        let salt_ptr = salt_seed.map_or(core::ptr::null(), |s| s.as_ptr());
        let status = unsafe {
            multi_stark_cuda_v7_fri_merkle_create(
                codeword.device_id(),
                &mut handle,
                root.as_mut_ptr(),
                codeword.raw_handle(),
                arity,
                V7CudaDomain::from_blake2b(leaf_domain).id(),
                V7CudaDomain::from_blake2b(compress_domain).id(),
                salt_ptr,
            )
        };
        check_cuda(status, "v7 resident FRI BLAKE2b-512 Merkle tree creation");
        Self {
            device_id: codeword.device_id(),
            handle: NonNull::new(handle).expect("CUDA returned a null v7 FRI Merkle handle"),
            root,
            row_count: codeword.height() / arity,
        }
    }

    /// Hashes one hybrid height group (resident + host) on the GPU and returns
    /// its `height` 64-byte leaf digests.
    #[allow(dead_code)]
    #[must_use]
    pub(crate) fn hash_hybrid_height_group(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        leaf_domain: Blake2bDomain,
        salt_seed: Option<&[u8; 32]>,
        salt_total_height: usize,
        salt_start_row: usize,
    ) -> Vec<Digest64> {
        assert!(device_id >= 0);
        assert_eq!(ldes.len(), host_matrices.len());
        assert!(!ldes.is_empty());
        let heights: Vec<usize> = ldes
            .iter()
            .zip(host_matrices)
            .map(|(l, m)| l.map_or_else(|| m.unwrap().height(), CudaLde::height))
            .collect();
        let height = heights[0];
        assert!(heights.iter().all(|&h| h == height));
        let widths: Vec<usize> = ldes
            .iter()
            .zip(host_matrices)
            .map(|(l, m)| l.map_or_else(|| m.unwrap().width(), CudaLde::width))
            .collect();
        let handles: Vec<*const c_void> = ldes
            .iter()
            .map(|l| l.map_or(core::ptr::null(), CudaLde::raw_handle))
            .collect();
        let host_ptrs: Vec<*const u64> = host_matrices
            .iter()
            .map(|m| m.map_or(core::ptr::null(), |mat| mat.values.as_ptr().cast()))
            .collect();
        let mut digests = vec![[0u64; V7_DIGEST_WORDS]; height];
        let salt_ptr = salt_seed.map_or(core::ptr::null(), |s| s.as_ptr());
        let status = unsafe {
            multi_stark_cuda_v7_hash_hybrid_height_group(
                device_id,
                digests.as_mut_ptr().cast(),
                handles.as_ptr(),
                host_ptrs.as_ptr(),
                widths.as_ptr(),
                heights.as_ptr(),
                handles.len(),
                height,
                V7CudaDomain::from_blake2b(leaf_domain).id(),
                salt_ptr,
                salt_total_height,
                salt_start_row,
            )
        };
        check_cuda(status, "v7 hybrid height-group BLAKE2b-512 hashing");
        digests
    }

    #[must_use]
    pub(crate) const fn root(&self) -> Digest64 {
        self.root
    }

    #[must_use]
    pub(crate) const fn row_count(&self) -> usize {
        self.row_count
    }

    /// Copies the upper layers (above `drop_levels`) to host RAM.
    #[allow(dead_code)]
    #[must_use]
    pub(crate) fn copy_upper(&self, drop_levels: usize) -> Vec<Digest64> {
        let levels = self.row_count.trailing_zeros() as usize;
        assert!(drop_levels <= levels);
        let start_count = self.row_count >> drop_levels;
        let total = 2 * start_count - 1;
        let mut out = vec![[0u64; V7_DIGEST_WORDS]; total];
        let status = unsafe {
            multi_stark_cuda_v7_mixed_merkle_copy_upper(
                self.device_id,
                self.handle.as_ptr(),
                drop_levels,
                out.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "v7 mixed Merkle upper-layer copy");
        out
    }

    /// Extracts one bottom-up sibling authentication path (`64 B` per level).
    #[must_use]
    pub(crate) fn open_siblings(&self, index: usize) -> Vec<Digest64> {
        assert!(index < self.row_count, "v7 Merkle opening index out of bounds");
        let levels = self.row_count.trailing_zeros() as usize;
        if levels == 0 {
            return Vec::new();
        }
        let mut siblings = vec![[0u64; V7_DIGEST_WORDS]; levels];
        let status = unsafe {
            multi_stark_cuda_v7_mixed_merkle_open(
                self.device_id,
                self.handle.as_ptr(),
                index,
                siblings.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "v7 resident mixed Merkle single opening");
        siblings
    }

    /// Extracts full sibling paths for a batch of leaf indices in one GPU call.
    #[must_use]
    pub(crate) fn open_siblings_batch(&self, indices: &[usize]) -> Vec<Vec<Digest64>> {
        if indices.is_empty() {
            return Vec::new();
        }
        assert!(
            indices.iter().all(|&idx| idx < self.row_count),
            "v7 Merkle batch opening index out of bounds"
        );
        let levels = self.row_count.trailing_zeros() as usize;
        if levels == 0 {
            return vec![Vec::new(); indices.len()];
        }
        let dev_indices: Vec<u64> = indices
            .iter()
            .map(|&idx| u64::try_from(idx).expect("Merkle index fits u64"))
            .collect();
        let mut flat = vec![[0u64; V7_DIGEST_WORDS]; indices.len() * levels];
        let status = unsafe {
            multi_stark_cuda_v7_mixed_merkle_open_batch(
                self.device_id,
                self.handle.as_ptr(),
                dev_indices.as_ptr(),
                dev_indices.len(),
                flat.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "v7 resident mixed Merkle batch opening");
        flat.chunks_exact(levels).map(<[Digest64]>::to_vec).collect()
    }

    /// Extracts pruned binary multi-opening siblings matching Plonky3's
    /// `PrunedMerklePaths<u64, 8>` ordering bit-for-bit.
    #[must_use]
    pub(crate) fn open_pruned_siblings(&self, indices: &[usize]) -> PrunedMerklePaths<u64, 8> {
        if indices.is_empty() {
            return PrunedMerklePaths {
                sibling_hashes: Vec::new(),
            };
        }
        let paths = self.open_siblings_batch(indices);
        let mut frontier: Vec<(usize, usize)> = indices
            .iter()
            .copied()
            .enumerate()
            .map(|(slot, idx)| (idx, slot))
            .collect();
        frontier.sort_unstable_by_key(|&(idx, _)| idx);
        frontier.dedup_by_key(|entry| entry.0);

        let mut parents = Vec::with_capacity(frontier.len());
        let mut sibling_hashes = Vec::new();
        #[allow(clippy::needless_range_loop)]
        for level in 0..paths[0].len() {
            parents.clear();
            let mut at = 0usize;
            while at < frontier.len() {
                let parent = frontier[at].0 >> 1;
                let lead_slot = frontier[at].1;
                let group_start = at;
                at += 1;
                while at < frontier.len() && (frontier[at].0 >> 1) == parent {
                    at += 1;
                }
                if at - group_start == 1 {
                    sibling_hashes.push(paths[lead_slot][level]);
                }
                parents.push((parent, lead_slot));
            }
            core::mem::swap(&mut frontier, &mut parents);
        }
        PrunedMerklePaths { sibling_hashes }
    }
}

impl Drop for CudaV7MixedMerkleTree {
    fn drop(&mut self) {
        unsafe {
            let _ = multi_stark_cuda_v7_mixed_merkle_destroy(self.device_id, self.handle.as_ptr());
        }
    }
}

/// Prover data for [`CudaV7Mmcs`] supporting pure-CPU fallback, pure-GPU
/// resident LDEs, and hybrid resident/host/spilled storage with VRAM eviction.
#[allow(clippy::large_enum_variant)]
pub enum CudaV7MmcsData<M> {
    Cpu(<V7FieldMmcs as Mmcs<Goldilocks>>::ProverData<M>),
    Cuda {
        resident: Arc<Vec<CudaLde>>,
        materialize: Box<dyn Fn() -> Vec<M> + Send + Sync>,
        committed_matrices: OnceLock<Vec<M>>,
        tree: CudaV7MixedMerkleTree,
    },
    Hybrid {
        resident: Vec<Option<CudaLde>>,
        resident_active: Vec<AtomicBool>,
        materialize: Box<dyn Fn(&CudaLde) -> M + Send + Sync>,
        materialize_spilled: Box<dyn Fn(&SpilledMatrix) -> M + Send + Sync>,
        committed_matrices: Vec<OnceLock<Arc<M>>>,
        spilled_matrices: Vec<OnceLock<SpilledMatrix>>,
        dimensions: Vec<Dimensions>,
        tree: CudaV7MixedMerkleTree,
    },
}

impl<M> CudaV7MmcsData<M> {
    /// Returns the resident [`CudaLde`] for matrix `index` if active on GPU.
    #[must_use]
    pub fn resident(&self, index: usize) -> Option<&CudaLde> {
        match self {
            Self::Cuda { resident, .. } => resident.get(index),
            Self::Hybrid {
                resident,
                resident_active,
                ..
            } => resident_active
                .get(index)
                .is_some_and(|a| a.load(Ordering::Acquire))
                .then(|| resident.get(index).and_then(Option::as_ref))
                .flatten(),
            Self::Cpu(_) => None,
        }
    }

    #[allow(dead_code)]
    #[must_use]
    pub(crate) fn is_all_resident(&self) -> bool {
        matches!(self, Self::Cuda { .. })
    }

    pub(crate) fn release_all_device_traces(&self) {
        match self {
            Self::Cuda { resident, .. } => {
                for lde in resident.iter() {
                    // SAFETY: called between prover stages once lookup scans finished.
                    unsafe { lde.release_trace() };
                }
            }
            Self::Hybrid { resident, .. } => {
                for lde in resident.iter().flatten() {
                    // SAFETY: called between prover stages once lookup scans finished.
                    unsafe { lde.release_trace() };
                }
            }
            Self::Cpu(_) => {}
        }
    }
}

/// CUDA transparent `BLAKE2b-512` MMCS for Protocol `v7` (`F9 00`).
#[derive(Clone, Debug)]
pub struct CudaV7Mmcs {
    device_id: i32,
    leaf_domain: Blake2bDomain,
    compress_domain: Blake2bDomain,
    cap_height: usize,
    cpu: V7FieldMmcs,
    spill_dir: Option<PathBuf>,
}

impl CudaV7Mmcs {
    /// Creates a new Protocol `v7` CUDA MMCS on `device_id`.
    /// Native CUDA Merkle trees require `cap_height == 0` (matching Protocol `v7`).
    #[must_use]
    pub fn new(cap_height: usize, device_id: i32) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert_eq!(
            cap_height, 0,
            "CUDA v7 MMCS requires cap_height = 0, got {cap_height}"
        );
        let leaf_domain = Blake2bDomain::V7MerkleLeaf;
        let compress_domain = Blake2bDomain::V7MerkleCompress;
        let cpu = V7FieldMmcs::new(
            SerializingHasher::new(DomainBlake2b512::new(leaf_domain)),
            Blake2b512Compression::new(compress_domain),
            cap_height,
        );
        Self {
            device_id,
            leaf_domain,
            compress_domain,
            cap_height,
            cpu,
            spill_dir: None,
        }
    }

    #[must_use]
    pub const fn device_id(&self) -> i32 {
        self.device_id
    }

    #[must_use]
    pub const fn cap_height(&self) -> usize {
        self.cap_height
    }

    #[must_use]
    pub const fn leaf_domain(&self) -> Blake2bDomain {
        self.leaf_domain
    }

    #[must_use]
    pub const fn compress_domain(&self) -> Blake2bDomain {
        self.compress_domain
    }

    pub fn set_spill_dir(&mut self, dir: Option<PathBuf>) {
        self.spill_dir = dir;
    }

    #[must_use]
    pub fn spill_dir(&self) -> Option<&Path> {
        self.spill_dir.as_deref()
    }

    /// Uploads host row-major matrices to the GPU and commits them resident
    /// into a `64 B`-digest `BLAKE2b-512` Merkle tree.
    #[must_use]
    pub fn commit_host_resident(
        &self,
        matrices: &[RowMajorMatrix<Goldilocks>],
    ) -> (Commitment64, CudaV7MmcsData<RowMajorMatrix<Goldilocks>>) {
        let ldes: Vec<CudaLde> = matrices
            .iter()
            .map(|m| CudaLde::from_row_major_matrix(self.device_id, m))
            .collect();
        self.commit_cuda_resident(ldes)
    }

    /// Commits resident [`CudaLde`] matrices on GPU into a `64 B`-digest Merkle tree.
    #[must_use]
    pub(crate) fn commit_cuda_resident(
        &self,
        ldes: Vec<CudaLde>,
    ) -> (Commitment64, CudaV7MmcsData<RowMajorMatrix<Goldilocks>>) {
        assert!(!ldes.is_empty(), "v7 commit_cuda_resident needs at least one LDE");
        let tree = CudaV7MixedMerkleTree::from_ldes(
            self.device_id,
            &ldes,
            self.leaf_domain,
            self.compress_domain,
            None,
        );
        let commitment = MerkleCap::new(vec![tree.root()]);
        let resident = Arc::new(ldes);
        let for_materialize = Arc::clone(&resident);
        let materialize = Box::new(move || {
            for_materialize
                .iter()
                .map(CudaLde::to_row_major_matrix)
                .collect()
        });
        (
            commitment,
            CudaV7MmcsData::Cuda {
                resident,
                materialize,
                committed_matrices: OnceLock::new(),
                tree,
            },
        )
    }

    /// Commits resident [`CudaLde`]s in spillable `Hybrid` mode so later phases
    /// can evict large LDEs under tight [`super::DeviceMemoryReservation`].
    #[must_use]
    pub(crate) fn commit_cuda_spillable(
        &self,
        ldes: Vec<CudaLde>,
    ) -> (Commitment64, CudaV7MmcsData<RowMajorMatrix<Goldilocks>>) {
        assert!(!ldes.is_empty());
        let dimensions: Vec<Dimensions> = ldes
            .iter()
            .map(|l| Dimensions {
                width: l.width(),
                height: l.height(),
            })
            .collect();
        let tree = CudaV7MixedMerkleTree::from_ldes(
            self.device_id,
            &ldes,
            self.leaf_domain,
            self.compress_domain,
            None,
        );
        let commitment = MerkleCap::new(vec![tree.root()]);
        let n = ldes.len();
        (
            commitment,
            CudaV7MmcsData::Hybrid {
                resident: ldes.into_iter().map(Some).collect(),
                resident_active: (0..n).map(|_| AtomicBool::new(true)).collect(),
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices: (0..n).map(|_| OnceLock::new()).collect(),
                spilled_matrices: (0..n).map(|_| OnceLock::new()).collect(),
                dimensions,
                tree,
            },
        )
    }

    /// Commits mixed resident GPU LDEs and host matrices (streamed in bounded
    /// row windows to the GPU `BLAKE2b-512` kernels).
    #[must_use]
    pub(crate) fn commit_cuda_hybrid(
        &self,
        resident: Vec<Option<CudaLde>>,
        host_matrices: Vec<Option<RowMajorMatrix<Goldilocks>>>,
        spilled: Vec<Option<SpilledMatrix>>,
    ) -> (Commitment64, CudaV7MmcsData<RowMajorMatrix<Goldilocks>>) {
        let count = resident.len();
        assert!(count > 0);
        assert_eq!(host_matrices.len(), count);
        assert_eq!(spilled.len(), count);
        let dimensions: Vec<Dimensions> = (0..count)
            .map(|i| {
                if let Some(l) = resident[i].as_ref() {
                    Dimensions {
                        width: l.width(),
                        height: l.height(),
                    }
                } else if let Some(m) = host_matrices[i].as_ref() {
                    m.dimensions()
                } else if let Some(s) = spilled[i].as_ref() {
                    s.dimensions()
                } else {
                    panic!("v7 hybrid matrix {i} has no storage");
                }
            })
            .collect();

        // Any height group containing a spilled matrix is hashed on CPU in streaming blocks.
        let mut spilled_heights = std::collections::BTreeSet::new();
        for (i, sp) in spilled.iter().enumerate() {
            if sp.is_some() {
                spilled_heights.insert(dimensions[i].height);
            }
        }
        let mut host_digest_groups: Vec<(usize, Vec<Digest64>)> = Vec::new();
        for &h in &spilled_heights {
            let group: Vec<usize> = (0..count).filter(|&i| dimensions[i].height == h).collect();
            let leaf_dom = self.leaf_domain;
            let mat_rows: Vec<Vec<Vec<Goldilocks>>> = group
                .iter()
                .map(|&i| {
                    if let Some(l) = resident[i].as_ref() {
                        let m = l.to_row_major_matrix();
                        (0..h).map(|r| m.row(r).unwrap().into_iter().collect()).collect()
                    } else if let Some(m) = host_matrices[i].as_ref() {
                        (0..h).map(|r| m.row(r).unwrap().into_iter().collect()).collect()
                    } else {
                        let sp = spilled[i].as_ref().unwrap();
                        (0..h).map(|r| sp.read_row(r)).collect()
                    }
                })
                .collect();
            let digests: Vec<Digest64> = (0..h)
                .into_par_iter()
                .map(|row| {
                    let mut st = leaf_dom.state();
                    for rows in &mat_rows {
                        for &elem in &rows[row] {
                            st.update(&elem.as_canonical_u64().to_le_bytes());
                        }
                    }
                    let hash = st.finalize();
                    let mut out = [0u8; V7_DIGEST_BYTES];
                    out.copy_from_slice(hash.as_bytes());
                    crate::p3_adapter::domain_blake2b::bytes_to_digest64(&out)
                })
                .collect();
            host_digest_groups.push((h, digests));
        }

        let lde_refs: Vec<Option<&CudaLde>> = resident
            .iter()
            .enumerate()
            .map(|(i, l)| (!spilled_heights.contains(&dimensions[i].height)).then_some(l.as_ref()).flatten())
            .collect();
        let host_refs: Vec<Option<&RowMajorMatrix<Goldilocks>>> = host_matrices
            .iter()
            .enumerate()
            .map(|(i, m)| (!spilled_heights.contains(&dimensions[i].height)).then_some(m.as_ref()).flatten())
            .collect();
        let prehashed_dims: Vec<Option<Dimensions>> = dimensions
            .iter()
            .map(|&d| spilled_heights.contains(&d.height).then_some(d))
            .collect();

        let tree = CudaV7MixedMerkleTree::from_hybrid(
            self.device_id,
            &lde_refs,
            &host_refs,
            &prehashed_dims,
            &host_digest_groups,
            self.leaf_domain,
            self.compress_domain,
            None,
        );
        let commitment = MerkleCap::new(vec![tree.root()]);
        let resident_active: Vec<AtomicBool> = resident
            .iter()
            .map(|l| AtomicBool::new(l.is_some()))
            .collect();
        let committed_matrices: Vec<OnceLock<Arc<RowMajorMatrix<Goldilocks>>>> = host_matrices
            .into_iter()
            .map(|m| {
                let cell = OnceLock::new();
                if let Some(mat) = m {
                    let _ = cell.set(Arc::new(mat));
                }
                cell
            })
            .collect();
        let spilled_matrices: Vec<OnceLock<SpilledMatrix>> = spilled
            .into_iter()
            .map(|s| {
                let cell = OnceLock::new();
                if let Some(sp) = s {
                    let _ = cell.set(sp);
                }
                cell
            })
            .collect();
        (
            commitment,
            CudaV7MmcsData::Hybrid {
                resident,
                resident_active,
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices,
                spilled_matrices,
                dimensions,
                tree,
            },
        )
    }

    /// Commits host matrices using the CPU `V7FieldMmcs` fallback.
    #[must_use]
    pub(crate) fn commit_cpu<M: Matrix<Goldilocks>>(
        &self,
        inputs: Vec<M>,
    ) -> (Commitment64, CudaV7MmcsData<M>) {
        let (commit, data) = self.cpu.commit(inputs);
        (commit, CudaV7MmcsData::Cpu(data))
    }

    /// Evicts largest hybrid resident LDEs to host RAM (or `spill_dir`) until
    /// `device_memory_info` (which honors [`super::DeviceMemoryReservation`])
    /// reports at least `target_free_bytes`.
    pub(crate) fn ensure_device_headroom_batch<M>(
        &self,
        datas: &[&CudaV7MmcsData<M>],
        target_free_bytes: usize,
    ) -> usize {
        let mut free_bytes = super::device_memory_info(self.device_id).0;
        if free_bytes >= target_free_bytes {
            return free_bytes;
        }
        let mut candidates: Vec<(usize, usize, usize, bool)> = Vec::new();
        for (data_idx, data) in datas.iter().enumerate() {
            if let CudaV7MmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                ..
            } = data
            {
                for (mat_idx, slot) in resident.iter().enumerate() {
                    if let Some(lde) = slot.as_ref()
                        && resident_active[mat_idx].load(Ordering::Acquire)
                    {
                        candidates.push((
                            data_idx,
                            mat_idx,
                            lde.height().saturating_mul(lde.width()),
                            committed_matrices[mat_idx].get().is_some()
                                || spilled_matrices[mat_idx].get().is_some(),
                        ));
                    }
                }
            }
        }
        candidates.sort_unstable_by_key(|&(_, _, cells, has_copy)| {
            (Reverse(has_copy), Reverse(cells))
        });
        for (data_idx, mat_idx, _, _) in candidates {
            if free_bytes >= target_free_bytes {
                break;
            }
            if let CudaV7MmcsData::Hybrid {
                resident,
                resident_active,
                materialize,
                committed_matrices,
                spilled_matrices,
                ..
            } = datas[data_idx]
            {
                let lde = resident[mat_idx].as_ref().expect("hybrid LDE missing");
                if committed_matrices[mat_idx].get().is_none()
                    && spilled_matrices[mat_idx].get().is_none()
                {
                    let bytes = lde
                        .height()
                        .saturating_mul(lde.width())
                        .saturating_mul(size_of::<Goldilocks>());
                    if let Some(dir) = self.spill_dir.as_deref()
                        && !super::host_spill_headroom(self.device_id, bytes)
                    {
                        let mut pack = SpillPackWriter::create(dir);
                        let sp = lde.spill_to_pack(&mut pack);
                        pack.flush();
                        let _ = spilled_matrices[mat_idx].set(sp);
                    } else {
                        committed_matrices[mat_idx].get_or_init(|| Arc::new(materialize(lde)));
                    }
                }
                // SAFETY: admission runs between phases; no kernel reads `lde`.
                unsafe { lde.release_values() };
                resident_active[mat_idx].store(false, Ordering::Release);
                free_bytes = super::device_memory_info(self.device_id).0;
            }
        }
        free_bytes
    }

    pub(crate) fn dimensions<M: Matrix<Goldilocks>>(&self, data: &CudaV7MmcsData<M>) -> Vec<Dimensions> {
        match data {
            CudaV7MmcsData::Cpu(cpu) => self
                .cpu
                .get_matrices(cpu)
                .into_iter()
                .map(Matrix::dimensions)
                .collect(),
            CudaV7MmcsData::Cuda { resident, .. } => resident
                .iter()
                .map(|l| Dimensions {
                    width: l.width(),
                    height: l.height(),
                })
                .collect(),
            CudaV7MmcsData::Hybrid { dimensions, .. } => dimensions.clone(),
        }
    }

    pub(crate) fn cpu_matrices<'a, M: Matrix<Goldilocks>>(
        &self,
        data: &'a CudaV7MmcsData<M>,
    ) -> Vec<Option<&'a M>> {
        match data {
            CudaV7MmcsData::Cpu(cpu) => self.cpu.get_matrices(cpu).into_iter().map(Some).collect(),
            CudaV7MmcsData::Cuda { resident, .. } => vec![None; resident.len()],
            CudaV7MmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                ..
            } => (0..resident.len())
                .map(|i| {
                    let active =
                        resident[i].is_some() && resident_active[i].load(Ordering::Acquire);
                    if active || spilled_matrices[i].get().is_some() {
                        None
                    } else {
                        committed_matrices[i].get().map(Arc::as_ref)
                    }
                })
                .collect(),
        }
    }

    pub(crate) fn spilled_matrices<'a, M: Matrix<Goldilocks>>(
        &self,
        data: &'a CudaV7MmcsData<M>,
    ) -> Vec<Option<&'a SpilledMatrix>> {
        match data {
            CudaV7MmcsData::Cpu(cpu) => vec![None; self.cpu.get_matrices(cpu).len()],
            CudaV7MmcsData::Cuda { resident, .. } => vec![None; resident.len()],
            CudaV7MmcsData::Hybrid {
                spilled_matrices, ..
            } => spilled_matrices.iter().map(OnceLock::get).collect(),
        }
    }
}

impl Mmcs<Goldilocks> for CudaV7Mmcs {
    type ProverData<M> = CudaV7MmcsData<M>;
    type Commitment = Commitment64;
    type Proof = Vec<Digest64>;
    type MultiProof = PrunedMerklePaths<u64, 8>;
    type Error = MerkleTreeError;

    fn commit<M: Matrix<Goldilocks>>(
        &self,
        inputs: Vec<M>,
    ) -> (Self::Commitment, Self::ProverData<M>) {
        self.commit_cpu(inputs)
    }

    fn open_batch<M: Matrix<Goldilocks>>(
        &self,
        index: usize,
        prover_data: &Self::ProverData<M>,
    ) -> BatchOpening<Goldilocks, Self> {
        match prover_data {
            CudaV7MmcsData::Cpu(cpu) => {
                let (vals, proof) = self.cpu.open_batch(index, cpu).unpack();
                BatchOpening::new(vals, proof)
            }
            CudaV7MmcsData::Cuda { resident, tree, .. } => {
                let opened = mixed_lde_open_row(resident, index);
                let proof = tree.open_siblings(index);
                BatchOpening::new(opened, proof)
            }
            CudaV7MmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                dimensions,
                tree,
                ..
            } => {
                let max_height = dimensions.iter().map(|d| d.height).max().unwrap();
                let active_ldes: Vec<&CudaLde> = resident
                    .iter()
                    .zip(resident_active)
                    .filter_map(|(r, a)| a.load(Ordering::Acquire).then_some(r.as_ref()).flatten())
                    .collect();
                let mut gpu_rows = if active_ldes.is_empty() {
                    Vec::new().into_iter()
                } else {
                    mixed_lde_open_row_at_height(active_ldes, max_height, index).into_iter()
                };
                let opened: Vec<Vec<Goldilocks>> = (0..dimensions.len())
                    .map(|i| {
                        if resident[i].is_some() && resident_active[i].load(Ordering::Acquire) {
                            gpu_rows.next().unwrap()
                        } else if let Some(sp) = spilled_matrices[i].get() {
                            let row = index
                                >> (max_height.trailing_zeros() - sp.height().trailing_zeros());
                            sp.read_row(row)
                        } else {
                            let mat = committed_matrices[i]
                                .get()
                                .expect("v7 hybrid host matrix missing");
                            let row = index
                                >> (max_height.trailing_zeros() - mat.height().trailing_zeros());
                            mat.row(row).unwrap().into_iter().collect()
                        }
                    })
                    .collect();
                let proof = tree.open_siblings(index);
                BatchOpening::new(opened, proof)
            }
        }
    }

    fn get_matrices<'a, M: Matrix<Goldilocks>>(
        &self,
        prover_data: &'a Self::ProverData<M>,
    ) -> Vec<&'a M> {
        match prover_data {
            CudaV7MmcsData::Cpu(cpu) => self.cpu.get_matrices(cpu),
            CudaV7MmcsData::Cuda {
                materialize,
                committed_matrices,
                ..
            } => committed_matrices.get_or_init(materialize).iter().collect(),
            CudaV7MmcsData::Hybrid {
                resident,
                resident_active,
                materialize,
                materialize_spilled,
                committed_matrices,
                spilled_matrices,
                ..
            } => (0..committed_matrices.len())
                .map(|i| {
                    committed_matrices[i]
                        .get_or_init(|| {
                            if let Some(sp) = spilled_matrices[i].get() {
                                Arc::new(materialize_spilled(sp))
                            } else {
                                assert!(resident_active[i].load(Ordering::Acquire));
                                Arc::new(materialize(resident[i].as_ref().unwrap()))
                            }
                        })
                        .as_ref()
                })
                .collect(),
        }
    }

    fn get_matrix_heights<M: Matrix<Goldilocks>>(
        &self,
        prover_data: &Self::ProverData<M>,
    ) -> Vec<usize> {
        match prover_data {
            CudaV7MmcsData::Cpu(cpu) => self.cpu.get_matrix_heights(cpu),
            CudaV7MmcsData::Cuda { resident, .. } => resident.iter().map(CudaLde::height).collect(),
            CudaV7MmcsData::Hybrid { dimensions, .. } => {
                dimensions.iter().map(|d| d.height).collect()
            }
        }
    }

    fn get_max_height<M: Matrix<Goldilocks>>(&self, prover_data: &Self::ProverData<M>) -> usize {
        match prover_data {
            CudaV7MmcsData::Cpu(cpu) => self.cpu.get_max_height(cpu),
            CudaV7MmcsData::Cuda { resident, .. } => {
                resident.iter().map(CudaLde::height).max().unwrap_or(0)
            }
            CudaV7MmcsData::Hybrid { dimensions, .. } => {
                dimensions.iter().map(|d| d.height).max().unwrap_or(0)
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
            CudaV7MmcsData::Cpu(cpu) => self.cpu.open_multi_batch(indices, cpu),
            CudaV7MmcsData::Cuda { resident, tree, .. } => {
                let opened = if indices.is_empty() {
                    Vec::new()
                } else {
                    mixed_lde_open_rows(resident, indices)
                };
                let proof = tree.open_pruned_siblings(indices);
                (opened, proof)
            }
            CudaV7MmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                dimensions,
                tree,
                ..
            } => {
                if indices.is_empty() {
                    return (
                        Vec::new(),
                        PrunedMerklePaths {
                            sibling_hashes: Vec::new(),
                        },
                    );
                }
                let max_height = dimensions.iter().map(|d| d.height).max().unwrap();
                let active_ldes: Vec<&CudaLde> = resident
                    .iter()
                    .zip(resident_active)
                    .filter_map(|(r, a)| a.load(Ordering::Acquire).then_some(r.as_ref()).flatten())
                    .collect();
                let mut gpu_queries = if active_ldes.is_empty() {
                    vec![Vec::new(); indices.len()].into_iter()
                } else {
                    mixed_lde_open_rows_at_height(active_ldes, max_height, indices).into_iter()
                };
                let opened = indices
                    .iter()
                    .map(|&index| {
                        let mut gpu_rows = gpu_queries.next().unwrap().into_iter();
                        (0..dimensions.len())
                            .map(|i| {
                                if resident[i].is_some()
                                    && resident_active[i].load(Ordering::Acquire)
                                {
                                    gpu_rows.next().unwrap()
                                } else if let Some(sp) = spilled_matrices[i].get() {
                                    let row = index
                                        >> (max_height.trailing_zeros()
                                            - sp.height().trailing_zeros());
                                    sp.read_row(row)
                                } else {
                                    let mat = committed_matrices[i]
                                        .get()
                                        .expect("v7 hybrid host matrix missing");
                                    let row = index
                                        >> (max_height.trailing_zeros()
                                            - mat.height().trailing_zeros());
                                    mat.row(row).unwrap().into_iter().collect()
                                }
                            })
                            .collect()
                    })
                    .collect();
                let proof = tree.open_pruned_siblings(indices);
                (opened, proof)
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
        self.cpu
            .verify_multi_batch(commit, dimensions, indices, opened_values, proof)
    }
}

impl CapValidatingMmcs<Goldilocks> for CudaV7Mmcs {
    fn validate_commitment_cap_for_log_height(
        &self,
        commit: &Self::Commitment,
        log_max_height: usize,
    ) -> Result<(), Self::Error> {
        verify_merkle_cap_len_for_log_height(self.cap_height, commit, log_max_height)
    }

    fn empty_multi_proof() -> Self::MultiProof {
        PrunedMerklePaths {
            sibling_hashes: Vec::new(),
        }
    }
}

/// Extension-field CUDA `BLAKE2b-512` MMCS for Protocol `v7` FRI rounds.
pub type CudaV7ChallengeMmcs<EF> = ExtensionMmcs<Goldilocks, EF, CudaV7Mmcs>;

/// Device-resident FRI commit-phase round for Protocol `v7`.
#[doc(hidden)]
pub struct CudaV7FriRound {
    pub(crate) codeword: CudaLde,
    pub(crate) tree: CudaV7MixedMerkleTree,
    pub(crate) arity: usize,
}

/// Trait implemented by CUDA `v7` FRI commit-phase MMCS types.
#[doc(hidden)]
pub trait CudaV7FriMmcs<Challenge: Send + Sync + Clone>: Mmcs<Challenge> {
    fn commit_cuda_v7_fri(
        &self,
        codeword: CudaLde,
        log_arity: usize,
    ) -> (Self::Commitment, CudaV7FriRound);

    fn open_cuda_v7_fri_batch(
        &self,
        round: &CudaV7FriRound,
        rows: &[usize],
    ) -> (Vec<Vec<Challenge>>, Self::MultiProof);
}

impl<Challenge> CudaV7FriMmcs<Challenge> for ExtensionMmcs<Goldilocks, Challenge, CudaV7Mmcs>
where
    Challenge: ExtensionField<Goldilocks> + BasedVectorSpace<Goldilocks>,
{
    fn commit_cuda_v7_fri(
        &self,
        codeword: CudaLde,
        log_arity: usize,
    ) -> (Self::Commitment, CudaV7FriRound) {
        assert_eq!(
            <Challenge as BasedVectorSpace<Goldilocks>>::DIMENSION,
            5,
            "CudaV7FriMmcs requires Goldilocks^5"
        );
        let arity = 1usize << log_arity;
        let tree = CudaV7MixedMerkleTree::from_fri_codeword(
            &codeword,
            arity,
            Blake2bDomain::V7MerkleLeaf,
            Blake2bDomain::V7MerkleCompress,
            None,
        );
        let commitment = MerkleCap::new(vec![tree.root()]);
        let _ = log2_strict_usize(tree.row_count());
        (
            commitment,
            CudaV7FriRound {
                codeword,
                tree,
                arity,
            },
        )
    }

    fn open_cuda_v7_fri_batch(
        &self,
        round: &CudaV7FriRound,
        rows: &[usize],
    ) -> (Vec<Vec<Challenge>>, Self::MultiProof) {
        let codeword_rows = rows
            .iter()
            .flat_map(|&row| (0..round.arity).map(move |col| row * round.arity + col))
            .collect_vec();
        let opened = round.codeword.rows(&codeword_rows);
        let opened_rows = opened
            .chunks_exact(round.arity)
            .map(|query_rows| {
                query_rows
                    .iter()
                    .map(|row| {
                        Challenge::from_basis_coefficients_slice(row).expect("Fp^5 extension row")
                    })
                    .collect()
            })
            .collect();
        let pruned = round.tree.open_pruned_siblings(rows);
        (opened_rows, pruned)
    }
}

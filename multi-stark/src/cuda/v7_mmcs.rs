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
use std::sync::{Arc, OnceLock, RwLock};

use itertools::Itertools;
use p3_commit::{BatchOpening, BatchOpeningRef, ExtensionMmcs, Mmcs};
use p3_field::{BasedVectorSpace, ExtensionField, Field, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::{Dimensions, Matrix};
use p3_maybe_rayon::prelude::*;
use p3_merkle_tree::{MerkleTreeError, PrunedMerklePaths};
use p3_symmetric::{MerkleCap, SerializingHasher};
use p3_util::log2_strict_usize;

use super::recompute::{
    RecomputeLde, RecomputeTier, hash_height_group_v7, hash_height_group_v7_device,
};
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

    pub(crate) fn multi_stark_cuda_v7_hash_leaf_rows_subset(
        device_id: i32,
        host_digests: *mut u64,
        lde_handles: *const *const c_void,
        lde_count: usize,
        height: usize,
        row_indices: *const u64,
        num_rows: usize,
        leaf_domain_id: u32,
        salt_seed: *const u8,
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

    pub(crate) fn multi_stark_cuda_v7_mixed_merkle_create_hybrid_v2(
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
        dev_digest_bufs: *const *mut c_void,
        dev_digest_heights: *const usize,
        dev_digest_count: usize,
        dev_digest_consumed: *mut u8,
        leaf_domain_id: u32,
        compress_domain_id: u32,
        salt_seed: *const u8,
    ) -> i32;

    pub(crate) fn multi_stark_cuda_v7_digest_buf_create(
        device_id: i32,
        handle: *mut *mut c_void,
        row_count: usize,
        capacity_rows: usize,
    ) -> i32;

    pub(crate) fn multi_stark_cuda_v7_digest_buf_destroy(
        device_id: i32,
        handle: *mut c_void,
    ) -> i32;

    pub(crate) fn multi_stark_cuda_v7_hash_device_panel(
        device_id: i32,
        digest_buf_handle: *mut c_void,
        row_offset: usize,
        row_count: usize,
        lde_handles: *const *const c_void,
        col_offsets: *const usize,
        col_widths: *const usize,
        matrix_count: usize,
        leaf_domain_id: u32,
        salt_seed: *const u8,
        salt_total_height: usize,
        salt_start_row: usize,
        is_first_panel: bool,
        is_last_panel: bool,
        prev_bytes: u64,
        async_stream: bool,
        out_async_job: *mut *mut c_void,
    ) -> i32;

    pub(crate) fn multi_stark_cuda_v7_hash_async_wait(
        device_id: i32,
        job_handle: *mut c_void,
        sync_host: bool,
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

/// Asynchronous BLAKE2b-512 leaf-hashing job executing on the per-device
/// secondary CUDA stream (`v7_hash_stream`) to overlap Merkle hashing with
/// `sppark` NTT on `cudaStreamPerThread`.
#[doc(hidden)]
pub(crate) struct CudaV7AsyncHashJob {
    device_id: i32,
    handle: Option<NonNull<c_void>>,
}

unsafe impl Send for CudaV7AsyncHashJob {}

impl CudaV7AsyncHashJob {
    /// Enqueues a GPU-side `cudaStreamWaitEvent(cudaStreamPerThread, done_ev)`
    /// (zero CPU stall!) and releases the job metadata.
    pub(crate) fn wait_on_default_stream(mut self) {
        if let Some(ptr) = self.handle.take() {
            let status = unsafe {
                multi_stark_cuda_v7_hash_async_wait(self.device_id, ptr.as_ptr(), false)
            };
            check_cuda(status, "v7 async hash wait on default stream");
        }
    }

    #[allow(dead_code)]
    pub(crate) fn sync_host(mut self) {
        if let Some(ptr) = self.handle.take() {
            let status = unsafe {
                multi_stark_cuda_v7_hash_async_wait(self.device_id, ptr.as_ptr(), true)
            };
            check_cuda(status, "v7 async hash host sync");
        }
    }
}

impl Drop for CudaV7AsyncHashJob {
    fn drop(&mut self) {
        if let Some(ptr) = self.handle.take() {
            unsafe {
                let _ = multi_stark_cuda_v7_hash_async_wait(self.device_id, ptr.as_ptr(), true);
            }
        }
    }
}

/// Device-resident buffer holding `row_count` 64-byte (`[u64; 8]`) BLAKE2b-512
/// leaf digests (optionally pre-allocated with `capacity_rows = 2 * row_count`
/// so [`CudaV7MixedMerkleTree::from_hybrid_device`] can transfer ownership
/// directly into the Merkle tree with zero copy and zero PCIe roundtrip!).
#[doc(hidden)]
pub(crate) struct CudaV7DeviceDigestBuffer {
    device_id: i32,
    handle: NonNull<c_void>,
    row_count: usize,
    capacity_rows: usize,
}

unsafe impl Send for CudaV7DeviceDigestBuffer {}
unsafe impl Sync for CudaV7DeviceDigestBuffer {}

impl CudaV7DeviceDigestBuffer {
    pub(crate) fn try_new(
        device_id: i32,
        row_count: usize,
        capacity_rows: usize,
    ) -> Result<Self, String> {
        if device_id < 0 || !row_count.is_power_of_two() || capacity_rows < row_count {
            return Err(format!(
                "invalid v7 device digest buffer params: dev={device_id} rows={row_count} cap={capacity_rows}"
            ));
        }
        let mut handle = core::ptr::null_mut();
        let status = unsafe {
            multi_stark_cuda_v7_digest_buf_create(device_id, &mut handle, row_count, capacity_rows)
        };
        if status != 0 || handle.is_null() {
            return Err(format!(
                "v7 device digest buffer alloc failed (status={status}, rows={row_count}, cap={capacity_rows})"
            ));
        }
        Ok(Self {
            device_id,
            handle: NonNull::new(handle).expect("non-null checked above"),
            row_count,
            capacity_rows,
        })
    }

    #[allow(dead_code)]
    pub(crate) const fn device_id(&self) -> i32 {
        self.device_id
    }

    #[allow(dead_code)]
    pub(crate) const fn row_count(&self) -> usize {
        self.row_count
    }

    #[allow(dead_code)]
    pub(crate) const fn capacity_rows(&self) -> usize {
        self.capacity_rows
    }

    pub(crate) fn raw_mut(&mut self) -> *mut c_void {
        self.handle.as_ptr()
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn hash_device_panel(
        &mut self,
        row_offset: usize,
        row_count: usize,
        ldes: &[&CudaLde],
        col_slices: Option<(&[usize], &[usize])>,
        leaf_domain: Blake2bDomain,
        salt_seed: Option<&[u8; 32]>,
        salt_total_height: usize,
        salt_start_row: usize,
        is_first_panel: bool,
        is_last_panel: bool,
        prev_bytes: u64,
    ) {
        let handles: Vec<*const c_void> = ldes.iter().map(|l| l.raw_handle()).collect();
        let (off_ptr, w_ptr) = match col_slices {
            Some((offs, ws)) => {
                assert_eq!(offs.len(), handles.len());
                assert_eq!(ws.len(), handles.len());
                (offs.as_ptr(), ws.as_ptr())
            }
            None => (core::ptr::null(), core::ptr::null()),
        };
        let salt_ptr = salt_seed.map_or(core::ptr::null(), |s| s.as_ptr());
        let status = unsafe {
            multi_stark_cuda_v7_hash_device_panel(
                self.device_id,
                self.handle.as_ptr(),
                row_offset,
                row_count,
                handles.as_ptr(),
                off_ptr,
                w_ptr,
                handles.len(),
                V7CudaDomain::from_blake2b(leaf_domain).id(),
                salt_ptr,
                salt_total_height,
                salt_start_row,
                is_first_panel,
                is_last_panel,
                prev_bytes,
                false,
                core::ptr::null_mut(),
            )
        };
        check_cuda(status, "v7 direct device panel BLAKE2b-512 hash");
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn hash_device_panel_async(
        &mut self,
        row_offset: usize,
        row_count: usize,
        ldes: &[&CudaLde],
        col_slices: Option<(&[usize], &[usize])>,
        leaf_domain: Blake2bDomain,
        salt_seed: Option<&[u8; 32]>,
        salt_total_height: usize,
        salt_start_row: usize,
        is_first_panel: bool,
        is_last_panel: bool,
        prev_bytes: u64,
    ) -> CudaV7AsyncHashJob {
        let handles: Vec<*const c_void> = ldes.iter().map(|l| l.raw_handle()).collect();
        let (off_ptr, w_ptr) = match col_slices {
            Some((offs, ws)) => {
                assert_eq!(offs.len(), handles.len());
                assert_eq!(ws.len(), handles.len());
                (offs.as_ptr(), ws.as_ptr())
            }
            None => (core::ptr::null(), core::ptr::null()),
        };
        let salt_ptr = salt_seed.map_or(core::ptr::null(), |s| s.as_ptr());
        let mut job_ptr = core::ptr::null_mut();
        let status = unsafe {
            multi_stark_cuda_v7_hash_device_panel(
                self.device_id,
                self.handle.as_ptr(),
                row_offset,
                row_count,
                handles.as_ptr(),
                off_ptr,
                w_ptr,
                handles.len(),
                V7CudaDomain::from_blake2b(leaf_domain).id(),
                salt_ptr,
                salt_total_height,
                salt_start_row,
                is_first_panel,
                is_last_panel,
                prev_bytes,
                true,
                &mut job_ptr,
            )
        };
        check_cuda(status, "v7 async device panel BLAKE2b-512 hash");
        CudaV7AsyncHashJob {
            device_id: self.device_id,
            handle: Some(NonNull::new(job_ptr).expect("CUDA returned null async hash job")),
        }
    }
}

impl Drop for CudaV7DeviceDigestBuffer {
    fn drop(&mut self) {
        unsafe {
            let _ = multi_stark_cuda_v7_digest_buf_destroy(self.device_id, self.handle.as_ptr());
        }
    }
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

    /// Builds a transparent or `v7-zk` salted mixed-height `BLAKE2b-512` tree
    /// accepting pre-hashed device digest buffers (`dev_digest_groups`) directly
    /// on GPU — zero host digest roundtrip and zero-copy transfer of the
    /// `max_height` buffer when pre-allocated with `2 * max_height` capacity!
    #[allow(clippy::too_many_arguments)]
    #[must_use]
    pub(crate) fn from_hybrid_device(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        prehashed_heights: &[Option<Dimensions>],
        host_digest_groups: &[(usize, Vec<Digest64>)],
        dev_digest_groups: &mut [(usize, CudaV7DeviceDigestBuffer)],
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
        let dev_ptrs: Vec<*mut c_void> = dev_digest_groups
            .iter_mut()
            .map(|(_, buf)| buf.raw_mut())
            .collect();
        let dev_heights: Vec<usize> = dev_digest_groups.iter().map(|(h, _)| *h).collect();
        let mut dev_consumed = vec![0u8; dev_digest_groups.len()];
        let mut handle = core::ptr::null_mut();
        let mut root = [0u64; V7_DIGEST_WORDS];
        let salt_ptr = salt_seed.map_or(core::ptr::null(), |s| s.as_ptr());
        let status = unsafe {
            multi_stark_cuda_v7_mixed_merkle_create_hybrid_v2(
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
                dev_ptrs.as_ptr(),
                dev_heights.as_ptr(),
                dev_digest_groups.len(),
                dev_consumed.as_mut_ptr(),
                V7CudaDomain::from_blake2b(leaf_domain).id(),
                V7CudaDomain::from_blake2b(compress_domain).id(),
                salt_ptr,
            )
        };
        check_cuda(
            status,
            "v7 hybrid device-digest BLAKE2b-512 Merkle tree creation",
        );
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

    /// Hashes one hybrid height group (resident + host) on the GPU directly
    /// into `out` (`out.len() == height`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn hash_hybrid_height_group_into(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        leaf_domain: Blake2bDomain,
        salt_seed: Option<&[u8; 32]>,
        salt_total_height: usize,
        salt_start_row: usize,
        out: &mut [Digest64],
    ) {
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
        assert_eq!(out.len(), height);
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
        let salt_ptr = salt_seed.map_or(core::ptr::null(), |s| s.as_ptr());
        let status = unsafe {
            multi_stark_cuda_v7_hash_hybrid_height_group(
                device_id,
                out.as_mut_ptr().cast(),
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
        let height = ldes[0].map_or_else(|| host_matrices[0].unwrap().height(), CudaLde::height);
        let mut digests = vec![[0u64; V7_DIGEST_WORDS]; height];
        Self::hash_hybrid_height_group_into(
            device_id,
            ldes,
            host_matrices,
            leaf_domain,
            salt_seed,
            salt_total_height,
            salt_start_row,
            &mut digests,
        );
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

/// Default per-shard host RAM cap (`32 MiB`) for Protocol `v7` truncated
/// `BLAKE2b-512` Merkle trees (`64 B` digests, `2^26` LDE -> `drop_levels = 8`,
/// ~7 ms D2H copy vs ~118 ms at `512 MiB`, saving ~10 GiB host RAM across
/// 24 shards while GPU subset leaf hashing rebuilds 187 queries in < 5 ms).
pub(crate) const DEFAULT_V7_STAGE1_TREE_CAP_BYTES: usize = 32usize << 20;

/// Ephemeral headroom-reclamation cap (`16 MiB`, `~3.5 ms` D2H) used when
/// truncating single-use Stage-2 or Quotient Merkle trees to make room for FRI.
const V7_EPHEMERAL_TRUNCATE_CAP_BYTES: usize = 16usize << 20;

/// Per-shard host RAM cap for Protocol `v7` truncated Merkle tree retention.
/// Honors `MULTI_STARK_STAGE1_TREE_CAP_BYTES` when set, else defaults to
/// [`DEFAULT_V7_STAGE1_TREE_CAP_BYTES`] (`32 MiB`).
pub(crate) fn configured_v7_stage1_tree_cap_bytes() -> usize {
    match std::env::var("MULTI_STARK_STAGE1_TREE_CAP_BYTES") {
        Ok(value) => value
            .trim()
            .parse::<usize>()
            .expect("MULTI_STARK_STAGE1_TREE_CAP_BYTES must be a non-negative integer"),
        Err(_) => DEFAULT_V7_STAGE1_TREE_CAP_BYTES,
    }
}

/// Computes the optimal `(max_bytes, min_drop_levels)` for truncating a
/// Protocol `v7` / `v7-zk` Merkle tree that contains `RecomputeLde` matrices.
///
/// Honors `MULTI_STARK_RECOMPUTE_TREE_BYTES` when explicitly set by the caller
/// or tests; otherwise targets `drop_levels = 2` (512 MiB @ `2^24`, 256 MiB @
/// `2^23`) and `drop_levels = 3` (512 MiB @ `2^25`, 1 GiB @ `2^26`, 2 GiB @
/// `2^27`) so opening queries stay well inside `rows_from_trace` while keeping
/// host RAM bounded even across 128 retained Stage-1 shards!
#[must_use]
pub(crate) fn v7_recompute_tree_cap_and_min_drop(row_count: usize) -> (usize, usize) {
    #[cfg(test)]
    if let Some(override_bytes) =
        super::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(std::cell::Cell::get)
    {
        return (override_bytes, 0);
    }
    if let Ok(raw) = std::env::var(super::recompute::RECOMPUTE_TREE_BYTES_ENV) {
        let parsed = raw.trim().parse::<usize>().unwrap_or_else(|_| {
            panic!(
                "{} must be a non-negative integer, got {raw:?}",
                super::recompute::RECOMPUTE_TREE_BYTES_ENV
            )
        });
        return (parsed, 0);
    }
    if row_count >= (1usize << 27) {
        let cap = if row_count >= (1usize << 28)
            && super::host_memory_info().is_some_and(|(avail, _)| avail < (96usize << 30))
        {
            512usize << 20
        } else {
            2usize << 30
        };
        (cap, 3)
    } else if row_count >= (1usize << 26) {
        (1usize << 30, 3)
    } else if row_count >= (1usize << 25) {
        (512usize << 20, 3)
    } else if row_count >= (1usize << 24) {
        (512usize << 20, 2)
    } else if row_count >= (1usize << 23) {
        (256usize << 20, 2)
    } else if row_count >= (1usize << 20) {
        (128usize << 20, 2)
    } else {
        (32usize << 20, 0)
    }
}

/// Compact host representation of the upper layers of a binary `BLAKE2b-512`
/// (`64 B`-digest) mixed-height Merkle tree retained between Round 1 and
/// Round 2 of a multi-shard batch so Round 2 skips rebuilding the Stage-1
/// Merkle tree.
#[doc(hidden)]
#[derive(Clone)]
pub struct V7TruncatedMerkleTree {
    row_count: usize,
    drop_levels: usize,
    upper_digests: Vec<Digest64>,
    dimensions: Vec<Dimensions>,
    compress_domain: Blake2bDomain,
}

impl V7TruncatedMerkleTree {
    #[must_use]
    pub(crate) fn choose_drop_levels_min_drop(
        row_count: usize,
        cap_height: usize,
        max_bytes: usize,
        min_drop: usize,
    ) -> usize {
        assert!(row_count.is_power_of_two(), "row_count must be power of two");
        let levels = row_count.trailing_zeros() as usize;
        let max_drop = levels.saturating_sub(cap_height);
        let start = min_drop.min(max_drop);
        for drop_levels in start..=max_drop {
            let base = row_count >> drop_levels;
            let bytes = (2 * base - 1).saturating_mul(V7_DIGEST_BYTES);
            if bytes <= max_bytes {
                return drop_levels;
            }
        }
        max_drop
    }

    #[must_use]
    pub(crate) fn extract_from_device(
        tree: &CudaV7MixedMerkleTree,
        dimensions: Vec<Dimensions>,
        cap_height: usize,
        max_bytes: usize,
        compress_domain: Blake2bDomain,
    ) -> Self {
        Self::extract_from_device_min_drop(tree, dimensions, cap_height, max_bytes, 0, compress_domain)
    }

    #[must_use]
    pub(crate) fn extract_from_device_min_drop(
        tree: &CudaV7MixedMerkleTree,
        dimensions: Vec<Dimensions>,
        cap_height: usize,
        max_bytes: usize,
        min_drop: usize,
        compress_domain: Blake2bDomain,
    ) -> Self {
        let row_count = tree.row_count();
        let drop_levels =
            Self::choose_drop_levels_min_drop(row_count, cap_height, max_bytes, min_drop);
        let upper_digests = tree.copy_upper(drop_levels);
        Self {
            row_count,
            drop_levels,
            upper_digests,
            dimensions,
            compress_domain,
        }
    }

    #[inline]
    pub(crate) fn byte_len(&self) -> usize {
        self.upper_digests.len().saturating_mul(V7_DIGEST_BYTES)
    }

    #[inline]
    pub(crate) const fn row_count(&self) -> usize {
        self.row_count
    }

    #[inline]
    pub(crate) const fn drop_levels(&self) -> usize {
        self.drop_levels
    }

    #[inline]
    pub(crate) const fn levels(&self) -> usize {
        self.row_count.trailing_zeros() as usize
    }

    #[inline]
    pub(crate) fn dimensions(&self) -> &[Dimensions] {
        &self.dimensions
    }

    #[inline]
    pub(crate) const fn compress_domain(&self) -> Blake2bDomain {
        self.compress_domain
    }

    #[inline]
    fn upper_offset(&self, level: usize) -> usize {
        debug_assert!(level >= self.drop_levels && level <= self.levels());
        let base = self.row_count >> self.drop_levels;
        let level_len = self.row_count >> level;
        2 * base - 2 * level_len
    }

    #[inline]
    pub(crate) fn upper_digest(&self, level: usize, idx: usize) -> Digest64 {
        let offset = self.upper_offset(level);
        self.upper_digests[offset + idx]
    }

    #[must_use]
    pub(crate) fn cap(&self, cap_height: usize) -> Commitment64 {
        let levels = self.levels();
        let eff = cap_height.min(levels);
        let level = levels - eff;
        assert!(
            level >= self.drop_levels,
            "v7 cap level {level} lies below truncated tree drop_levels {}",
            self.drop_levels
        );
        let start = self.upper_offset(level);
        let len = self.row_count >> level;
        MerkleCap::new(self.upper_digests[start..start + len].to_vec())
    }

    #[inline]
    fn compress_pair(&self, left: Digest64, right: Digest64) -> Digest64 {
        self.compress_domain.compress_words(&left, &right)
    }

    fn rebuild_subtrees(
        &self,
        subs: &[usize],
        mut hash_rows: impl FnMut(usize, &[usize]) -> Vec<Digest64>,
    ) -> Result<Vec<Vec<Vec<Digest64>>>, usize> {
        let k = self.drop_levels;
        debug_assert!(k > 0 && !subs.is_empty());
        let span0 = 1usize << k;
        let mut rows0 = Vec::with_capacity(subs.len() * span0);
        for &sub in subs {
            let base = sub << k;
            rows0.extend(base..base + span0);
        }
        let hashes0 = hash_rows(self.row_count, &rows0);
        assert_eq!(hashes0.len(), rows0.len());

        let mut levels_per_sub: Vec<Vec<Vec<Digest64>>> = hashes0
            .chunks_exact(span0)
            .map(|chunk| {
                let mut v = Vec::with_capacity(k);
                v.push(chunk.to_vec());
                v
            })
            .collect();

        for level in 1..=k {
            let h_l = self.row_count >> level;
            let span = 1usize << (k - level);
            let mut next_per_sub: Vec<Vec<Digest64>> = if levels_per_sub.len() >= 16 && span >= 4 {
                levels_per_sub
                    .par_iter()
                    .map(|sub_levels| {
                        sub_levels[level - 1]
                            .as_chunks::<2>()
                            .0
                            .iter()
                            .map(|&[left, right]| self.compress_pair(left, right))
                            .collect()
                    })
                    .collect()
            } else {
                levels_per_sub
                    .iter()
                    .map(|sub_levels| {
                        sub_levels[level - 1]
                            .as_chunks::<2>()
                            .0
                            .iter()
                            .map(|&[left, right]| self.compress_pair(left, right))
                            .collect()
                    })
                    .collect()
            };

            if self.dimensions.iter().any(|d| d.height == h_l) {
                let mut rows_l = Vec::with_capacity(subs.len() * span);
                for &sub in subs {
                    let base = sub << (k - level);
                    rows_l.extend(base..base + span);
                }
                let inj_hashes = hash_rows(h_l, &rows_l);
                assert_eq!(inj_hashes.len(), rows_l.len());
                if next_per_sub.len() >= 16 && span >= 4 {
                    next_per_sub
                        .par_iter_mut()
                        .zip(inj_hashes.par_chunks_exact(span))
                        .for_each(|(sub_next, inj_chunk)| {
                            for (dst, &inj) in sub_next.iter_mut().zip(inj_chunk) {
                                *dst = self.compress_pair(*dst, inj);
                            }
                        });
                } else {
                    for (sub_next, inj_chunk) in
                        next_per_sub.iter_mut().zip(inj_hashes.chunks_exact(span))
                    {
                        for (dst, &inj) in sub_next.iter_mut().zip(inj_chunk) {
                            *dst = self.compress_pair(*dst, inj);
                        }
                    }
                }
            }

            if level < k {
                for (sub_levels, next) in levels_per_sub.iter_mut().zip(next_per_sub) {
                    sub_levels.push(next);
                }
            } else {
                for (pos, &sub) in subs.iter().enumerate() {
                    if next_per_sub[pos][0] != self.upper_digest(k, sub) {
                        return Err(sub);
                    }
                }
            }
        }
        Ok(levels_per_sub)
    }

    pub(crate) fn verify_spot_check(
        &self,
        mut hash_rows: impl FnMut(usize, &[usize]) -> Vec<Digest64>,
    ) -> bool {
        let k = self.drop_levels;
        let base_count = self.row_count >> k;
        let subs: Vec<usize> = if base_count >= 2 {
            vec![0, base_count - 1]
        } else {
            vec![0]
        };
        if k == 0 {
            let hashes = hash_rows(self.row_count, &subs);
            if hashes.len() != subs.len() {
                return false;
            }
            for (&row, &digest) in subs.iter().zip(&hashes) {
                if digest != self.upper_digest(0, row) {
                    return false;
                }
            }
        } else if self.rebuild_subtrees(&subs, &mut hash_rows).is_err() {
            return false;
        }

        let levels = self.levels();
        for level in (k + 1)..=levels {
            let h_l = self.row_count >> level;
            if !self.dimensions.iter().any(|d| d.height == h_l) {
                continue;
            }
            let check_rows: Vec<usize> = if h_l >= 2 { vec![0, h_l - 1] } else { vec![0] };
            let inj = hash_rows(h_l, &check_rows);
            if inj.len() != check_rows.len() {
                return false;
            }
            for (&j, &inj_digest) in check_rows.iter().zip(&inj) {
                let left = self.upper_digest(level - 1, 2 * j);
                let right = self.upper_digest(level - 1, 2 * j + 1);
                let pair = self.compress_pair(left, right);
                if self.compress_pair(pair, inj_digest) != self.upper_digest(level, j) {
                    return false;
                }
            }
        }
        true
    }

    #[must_use]
    pub(crate) fn open_single_proof(
        &self,
        index: usize,
        cap_height: usize,
        hash_rows: impl FnMut(usize, &[usize]) -> Vec<Digest64>,
    ) -> Vec<Digest64> {
        assert!(index < self.row_count, "v7 truncated Merkle index out of bounds");
        let levels = self.levels();
        let eff = cap_height.min(levels);
        let proof_levels = levels - eff;
        assert!(self.drop_levels <= proof_levels);
        let mut proof = Vec::with_capacity(proof_levels);
        if self.drop_levels > 0 {
            let sub = index >> self.drop_levels;
            let rebuilt = self
                .rebuild_subtrees(&[sub], hash_rows)
                .expect("v7 truncated Merkle subtree root mismatch during open_batch");
            let mask = (1usize << self.drop_levels) - 1;
            let local = index & mask;
            for (level, layer) in rebuilt[0].iter().enumerate() {
                proof.push(layer[(local >> level) ^ 1]);
            }
        }
        for level in self.drop_levels..proof_levels {
            proof.push(self.upper_digest(level, (index >> level) ^ 1));
        }
        proof
    }

    #[must_use]
    pub(crate) fn open_multi_proof(
        &self,
        indices: &[usize],
        cap_height: usize,
        hash_rows: impl FnMut(usize, &[usize]) -> Vec<Digest64>,
    ) -> PrunedMerklePaths<u64, 8> {
        if indices.is_empty() {
            return PrunedMerklePaths {
                sibling_hashes: Vec::new(),
            };
        }
        assert!(indices.iter().all(|&idx| idx < self.row_count));
        let levels = self.levels();
        let eff = cap_height.min(levels);
        let proof_levels = levels - eff;
        assert!(self.drop_levels <= proof_levels);

        let mut nodes: Vec<usize> = indices.to_vec();
        nodes.sort_unstable();
        nodes.dedup();

        let (subs, rebuilt) = if self.drop_levels > 0 {
            let mut subs: Vec<usize> = nodes.iter().map(|&idx| idx >> self.drop_levels).collect();
            subs.dedup();
            let rebuilt = self
                .rebuild_subtrees(&subs, hash_rows)
                .expect("v7 truncated Merkle subtree root mismatch during open_multi_batch");
            (subs, rebuilt)
        } else {
            (Vec::new(), Vec::new())
        };

        let mut sibling_hashes = Vec::new();
        let mut parents = Vec::with_capacity(nodes.len());
        for level in 0..proof_levels {
            parents.clear();
            let mut i = 0;
            while i < nodes.len() {
                let group = nodes[i] >> 1;
                let group_start = group << 1;
                let mut member = i;
                for bit in 0..2usize {
                    let child = group_start + bit;
                    if member < nodes.len() && nodes[member] == child {
                        member += 1;
                    } else {
                        let sibling = if level < self.drop_levels {
                            let shift = self.drop_levels - level;
                            let sub = child >> shift;
                            let local = child & ((1usize << shift) - 1);
                            let pos = subs
                                .binary_search(&sub)
                                .expect("v7 sibling subtree must be rebuilt");
                            rebuilt[pos]
                                .get(level)
                                .expect("v7 rebuilt subtree covers drop_levels")[local]
                        } else {
                            self.upper_digest(level, child)
                        };
                        sibling_hashes.push(sibling);
                    }
                }
                parents.push(group);
                i = member;
            }
            core::mem::swap(&mut nodes, &mut parents);
        }

        PrunedMerklePaths { sibling_hashes }
    }
}

/// Merkle tree backing a `CudaV7MmcsData::Hybrid` commitment.
#[doc(hidden)]
pub enum V7HybridMerkleTree {
    Device(CudaV7MixedMerkleTree),
    Truncated(V7TruncatedMerkleTree),
}

/// Hashes `rows` of all matrices at `height` in a `CudaV7MmcsData::Hybrid`
/// or `CudaV7HidingMmcsData::Hybrid` commitment using RFC 7693 `BLAKE2b-512`
/// with `leaf_domain` and optional `v7-zk` 64-byte leaf `salt_seed`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn v7_hybrid_hash_height_rows<M: Matrix<Goldilocks>>(
    resident: &[Option<CudaLde>],
    resident_active: &[AtomicBool],
    committed_matrices: &[OnceLock<Arc<M>>],
    spilled_matrices: &[OnceLock<SpilledMatrix>],
    recompute: &RecomputeTier<M>,
    dimensions: &[Dimensions],
    leaf_domain: Blake2bDomain,
    salt_seed: Option<&[u8; 32]>,
    height: usize,
    rows: &[usize],
) -> Vec<Digest64> {
    if rows.is_empty() {
        return Vec::new();
    }
    let group: Vec<usize> = (0..dimensions.len())
        .filter(|&i| dimensions[i].height == height)
        .collect();
    if group.is_empty() {
        return Vec::new();
    }
    let active_ldes: Vec<&CudaLde> = group
        .iter()
        .filter_map(|&i| {
            resident_active[i]
                .load(Ordering::Acquire)
                .then(|| resident[i].as_ref())
                .flatten()
        })
        .collect();
    if active_ldes.len() == group.len() {
        let device_id = active_ldes[0].device_id();
        if active_ldes.iter().all(|lde| lde.device_id() == device_id) {
            let handles: Vec<*const c_void> =
                active_ldes.iter().map(|lde| lde.raw_handle()).collect();
            let row_indices: Vec<u64> = rows
                .iter()
                .map(|&r| u64::try_from(r).expect("v7 leaf row index fits u64"))
                .collect();
            let mut digests = vec![[0u64; V7_DIGEST_WORDS]; rows.len()];
            let salt_ptr = salt_seed.map_or(core::ptr::null(), |s| s.as_ptr());
            let status = unsafe {
                multi_stark_cuda_v7_hash_leaf_rows_subset(
                    device_id,
                    digests.as_mut_ptr().cast(),
                    handles.as_ptr(),
                    handles.len(),
                    height,
                    row_indices.as_ptr(),
                    row_indices.len(),
                    V7CudaDomain::from_blake2b(leaf_domain).id(),
                    salt_ptr,
                )
            };
            check_cuda(status, "v7 resident leaf subset BLAKE2b-512 hashing");
            return digests;
        }
    }
    let gpu_rows: Vec<Vec<Vec<Goldilocks>>> = if active_ldes.is_empty() {
        vec![Vec::new(); rows.len()]
    } else {
        mixed_lde_open_rows_at_height(active_ldes, height, rows)
    };
    let mut gpu_slot = vec![None; group.len()];
    let mut recomp_rows: Vec<Option<Vec<Vec<Goldilocks>>>> = vec![None; group.len()];
    let mut recomp_positions: Vec<usize> = Vec::new();
    let mut recomp_sources: Vec<&RecomputeLde> = Vec::new();
    let mut gpos = 0usize;
    for (pos, &i) in group.iter().enumerate() {
        if resident[i].is_some() && resident_active[i].load(Ordering::Acquire) {
            gpu_slot[pos] = Some(gpos);
            gpos += 1;
        } else if let Some(source) = recompute.get(i) {
            recomp_positions.push(pos);
            recomp_sources.push(source);
        }
    }
    if !recomp_sources.is_empty() {
        let batched = RecomputeLde::rows_batch(&recomp_sources, rows);
        for (pos, mat_rows) in recomp_positions.into_iter().zip(batched) {
            recomp_rows[pos] = Some(mat_rows);
        }
    }

    let total_words: usize = group.iter().map(|&i| dimensions[i].width).sum();
    rows.par_iter()
        .enumerate()
        .map_init(
            || Vec::<u8>::with_capacity(total_words.saturating_mul(8)),
            |buf, (r_idx, &row)| {
                buf.clear();
                for (pos, &i) in group.iter().enumerate() {
                    if let Some(gs) = gpu_slot[pos] {
                        for &elem in &gpu_rows[r_idx][gs] {
                            buf.extend_from_slice(&elem.as_canonical_u64().to_le_bytes());
                        }
                    } else if let Some(rr) = recomp_rows[pos].as_ref() {
                        for &elem in &rr[r_idx] {
                            buf.extend_from_slice(&elem.as_canonical_u64().to_le_bytes());
                        }
                    } else if let Some(sp) = spilled_matrices[i].get() {
                        for elem in sp.read_row(row) {
                            buf.extend_from_slice(&elem.as_canonical_u64().to_le_bytes());
                        }
                    } else {
                        let mat = committed_matrices[i]
                            .get()
                            .expect("v7 hybrid host matrix missing");
                        for elem in mat.row(row).unwrap() {
                            buf.extend_from_slice(&elem.as_canonical_u64().to_le_bytes());
                        }
                    }
                }
                let mut st = leaf_domain.state();
                st.update(buf);
                if let Some(seed) = salt_seed {
                    let salt = crate::p3_adapter::v7_zk::derive_v7_leaf_salt(seed, height, row);
                    st.update(&salt);
                }
                let hash = st.finalize();
                let mut out = [0u8; V7_DIGEST_BYTES];
                out.copy_from_slice(hash.as_bytes());
                crate::p3_adapter::domain_blake2b::bytes_to_digest64(&out)
            },
        )
        .collect()
}

/// Hashes `rows` of all resident [`CudaLde`] matrices at `height` directly on
/// GPU via `multi_stark_cuda_v7_hash_leaf_rows_subset`.
pub(crate) fn v7_hash_resident_height_rows(
    resident: &[CudaLde],
    leaf_domain: Blake2bDomain,
    salt_seed: Option<&[u8; 32]>,
    height: usize,
    rows: &[usize],
) -> Vec<Digest64> {
    if rows.is_empty() {
        return Vec::new();
    }
    let active_ldes: Vec<&CudaLde> = resident.iter().filter(|l| l.height() == height).collect();
    if active_ldes.is_empty() {
        return Vec::new();
    }
    let device_id = active_ldes[0].device_id();
    let handles: Vec<*const c_void> = active_ldes.iter().map(|l| l.raw_handle()).collect();
    let row_indices: Vec<u64> = rows
        .iter()
        .map(|&r| u64::try_from(r).expect("v7 leaf row index fits u64"))
        .collect();
    let mut digests = vec![[0u64; V7_DIGEST_WORDS]; rows.len()];
    let salt_ptr = salt_seed.map_or(core::ptr::null(), |s| s.as_ptr());
    let status = unsafe {
        multi_stark_cuda_v7_hash_leaf_rows_subset(
            device_id,
            digests.as_mut_ptr().cast(),
            handles.as_ptr(),
            handles.len(),
            height,
            row_indices.as_ptr(),
            row_indices.len(),
            V7CudaDomain::from_blake2b(leaf_domain).id(),
            salt_ptr,
        )
    };
    check_cuda(status, "v7 resident leaf subset BLAKE2b-512 hashing");
    digests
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
        tree: RwLock<V7HybridMerkleTree>,
    },
    Hybrid {
        resident: Vec<Option<CudaLde>>,
        resident_active: Vec<AtomicBool>,
        materialize: Box<dyn Fn(&CudaLde) -> M + Send + Sync>,
        materialize_spilled: Box<dyn Fn(&SpilledMatrix) -> M + Send + Sync>,
        committed_matrices: Vec<OnceLock<Arc<M>>>,
        spilled_matrices: Vec<OnceLock<SpilledMatrix>>,
        recompute: RecomputeTier<M>,
        dimensions: Vec<Dimensions>,
        retained_traces: Vec<Option<M>>,
        tree: RwLock<V7HybridMerkleTree>,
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

    /// Returns the [`RecomputeLde`] backing matrix `index`, if it is placed in
    /// the recompute tier instead of holding a full 8× LDE in VRAM.
    #[must_use]
    pub(crate) fn recompute_source(&self, index: usize) -> Option<&RecomputeLde> {
        match self {
            Self::Hybrid { recompute, .. } => recompute.get(index),
            Self::Cuda { .. } | Self::Cpu(_) => None,
        }
    }

    /// Whether any matrix in this commitment is backed by [`RecomputeLde`].
    #[must_use]
    pub(crate) fn has_recompute(&self) -> bool {
        match self {
            Self::Hybrid {
                dimensions,
                recompute,
                ..
            } => (0..dimensions.len()).any(|i| recompute.get(i).is_some()),
            Self::Cuda { .. } | Self::Cpu(_) => false,
        }
    }

    /// Returns a [`CudaLde`] carrying a 1× device trace (`has_device_trace()`)
    /// for Stage-2 lookup scans, whether `index` is resident or recomputed.
    #[must_use]
    pub(crate) fn trace_handle_for_lookup(&self, index: usize) -> Option<&CudaLde> {
        if let Some(lde) = self.resident(index) {
            return Some(lde);
        }
        self.recompute_source(index)
            .and_then(RecomputeLde::device_trace_handle)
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

    /// Converts all device-backed `1×` evaluation-basis [`RecomputeLde`]s in
    /// this commitment IN PLACE into shifted polynomial coefficients
    /// (`c[r] = IDFT(trace)[r] * g^r`, ZERO extra VRAM) once evaluation-basis
    /// consumers (Stage-2 lookup scans) have finished.
    pub(crate) fn convert_recompute_traces_to_shifted_coeffs(&self) {
        let Self::Hybrid {
            dimensions,
            recompute,
            ..
        } = self
        else {
            return;
        };
        let mut unique: Vec<&RecomputeLde> = Vec::new();
        for i in 0..dimensions.len() {
            if let Some(src) = recompute.get(i)
                && src.is_device_backed()
                && !src.is_shifted_coeffs()
                && src.shift() == Goldilocks::GENERATOR
                && !unique.iter().any(|u| u.same_lde(src))
            {
                unique.push(src);
            }
        }
        if unique.is_empty() {
            return;
        }
        let device_id = unique[0].device_id();
        let (free_now, _) = super::device_memory_info(device_id);
        let avail = free_now.saturating_sub(super::minimum_free_bytes());
        let max_scratch = unique
            .iter()
            .map(|s| s.idft_in_place_scratch_bytes())
            .max()
            .unwrap_or(0);
        let par_streams = if unique.len() >= 2 && max_scratch > 0 {
            (avail / max_scratch).min(4).min(unique.len())
        } else {
            1
        };
        if par_streams >= 2 {
            let mut order: Vec<usize> = (0..unique.len()).collect();
            order.sort_unstable_by_key(|&i| Reverse(unique[i].width()));
            let _ = super::bounded_parallel_map(&order, par_streams, |&u_idx| {
                unique[u_idx].convert_device_trace_to_shifted_coeffs_in_place()
            });
        } else {
            for src in unique {
                let _ = src.convert_device_trace_to_shifted_coeffs_in_place();
            }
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
                tree: RwLock::new(V7HybridMerkleTree::Device(tree)),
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
                recompute: RecomputeTier::default(),
                dimensions,
                retained_traces: (0..n).map(|_| None).collect(),
                tree: RwLock::new(V7HybridMerkleTree::Device(tree)),
            },
        )
    }

    /// Commits resident [`CudaLde`]s from streaming Stage-1 construction with
    /// optional retained host 1× traces and optional Round-1 [`V7TruncatedMerkleTree`].
    ///
    /// When `retained_tree` is provided and passes the `<0.2 ms` spot-check,
    /// skips rebuilding the Stage-1 `BLAKE2b-512` Merkle tree completely. If the
    /// spot-check fails (witness changed between rounds), falls back to building
    /// the real GPU Merkle tree so the caller observes `HeaderMismatch`.
    #[allow(dead_code)]
    #[must_use]
    pub(crate) fn commit_cuda_streaming(
        &self,
        ldes: Vec<CudaLde>,
        retained_traces: Vec<Option<RowMajorMatrix<Goldilocks>>>,
        retained_tree: Option<V7TruncatedMerkleTree>,
    ) -> (Commitment64, CudaV7MmcsData<RowMajorMatrix<Goldilocks>>) {
        let count = ldes.len();
        let resident: Vec<Option<CudaLde>> = ldes.into_iter().map(Some).collect();
        let recompute_sources: Vec<Option<RecomputeLde>> = (0..count).map(|_| None).collect();
        self.commit_cuda_streaming_with_recompute(
            resident,
            recompute_sources,
            retained_traces,
            retained_tree,
        )
    }

    /// Commits mixed resident [`CudaLde`]s and coset-chunked [`RecomputeLde`]s
    /// (placed by whole height group) with optional retained Round-1
    /// [`V7TruncatedMerkleTree`] reuse.
    #[must_use]
    pub(crate) fn commit_cuda_streaming_with_recompute(
        &self,
        resident: Vec<Option<CudaLde>>,
        recompute_sources: Vec<Option<RecomputeLde>>,
        retained_traces: Vec<Option<RowMajorMatrix<Goldilocks>>>,
        retained_tree: Option<V7TruncatedMerkleTree>,
    ) -> (Commitment64, CudaV7MmcsData<RowMajorMatrix<Goldilocks>>) {
        let count = resident.len();
        assert!(count > 0);
        assert_eq!(recompute_sources.len(), count);
        assert_eq!(retained_traces.len(), count);
        let dimensions: Vec<Dimensions> = (0..count)
            .map(|i| {
                if let Some(l) = resident[i].as_ref() {
                    Dimensions {
                        width: l.width(),
                        height: l.height(),
                    }
                } else if let Some(r) = recompute_sources[i].as_ref() {
                    r.dimensions()
                } else {
                    panic!("v7 streaming matrix {i} has neither resident LDE nor recompute source");
                }
            })
            .collect();
        let resident_active: Vec<AtomicBool> = resident
            .iter()
            .map(|l| AtomicBool::new(l.is_some()))
            .collect();
        let committed_matrices: Vec<OnceLock<Arc<RowMajorMatrix<Goldilocks>>>> =
            (0..count).map(|_| OnceLock::new()).collect();
        let spilled_matrices: Vec<OnceLock<SpilledMatrix>> =
            (0..count).map(|_| OnceLock::new()).collect();
        let recompute = RecomputeTier::new(recompute_sources, Box::new(RecomputeLde::materialize));

        if let Some(truncated) = retained_tree {
            let spot_ok = truncated.dimensions() == dimensions.as_slice()
                && truncated.compress_domain() == self.compress_domain
                && truncated.verify_spot_check(|height, rows| {
                    v7_hybrid_hash_height_rows(
                        &resident,
                        &resident_active,
                        &committed_matrices,
                        &spilled_matrices,
                        &recompute,
                        &dimensions,
                        self.leaf_domain,
                        None,
                        height,
                        rows,
                    )
                });
            if spot_ok {
                if super::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] v7 stage1 reused retained truncated Merkle tree: rows={} drop_levels={}",
                        truncated.row_count(),
                        truncated.drop_levels(),
                    );
                }
                let commitment = truncated.cap(self.cap_height);
                return (
                    commitment,
                    CudaV7MmcsData::Hybrid {
                        resident,
                        resident_active,
                        materialize: Box::new(CudaLde::to_row_major_matrix),
                        materialize_spilled: Box::new(SpilledMatrix::read_all),
                        committed_matrices,
                        spilled_matrices,
                        recompute,
                        dimensions,
                        retained_traces,
                        tree: RwLock::new(V7HybridMerkleTree::Truncated(truncated)),
                    },
                );
            }
        }

        // Hash each recomputed height group directly into a GPU digest buffer
        // (eliminating the 1-4 GiB GPU -> pageable host -> GPU digest roundtrip!).
        // For `max_height`, pre-allocate `2 * max_height` capacity so
        // `from_hybrid_device` transfers ownership zero-copy into the Merkle tree!
        let max_height = dimensions.iter().map(|d| d.height).max().unwrap_or(0);
        let mut recomputed_heights = std::collections::BTreeSet::new();
        for (i, d) in dimensions.iter().enumerate() {
            if recompute.get(i).is_some() {
                recomputed_heights.insert(d.height);
            }
        }
        let mut host_digest_groups: Vec<(usize, Vec<Digest64>)> = Vec::new();
        let mut dev_digest_groups: Vec<(usize, CudaV7DeviceDigestBuffer)> = Vec::new();
        // When `max_height` is very large (`>= 2^29`, `32 GiB` leaf digests) and
        // host RAM is tight (`MemAvailable < max_height * 64 + 32 GiB`), hash
        // `max_height` FIRST with full VRAM free so its `2 * max_height * 64 B`
        // zero-copy GPU tree buffer succeeds without a `32 GiB` host fallback,
        // and guard smaller heights so they never squeeze remaining VRAM below
        // `18 GiB` headroom. When plenty of host RAM is free, ascending order
        // keeps `2^23..2^28` fast and avoids Lever-3C slowdown on `Prep`/`S1`.
        let host_avail_bytes: Option<usize> = std::fs::read_to_string("/proc/meminfo")
            .ok()
            .and_then(|s| {
                s.lines().find_map(|line| {
                    let rest = line.strip_prefix("MemAvailable:")?;
                    let kb: usize = rest.split_whitespace().next()?.parse().ok()?;
                    kb.checked_mul(1024)
                })
            });
        let tight_host_for_max = max_height >= (1usize << 29)
            && host_avail_bytes
                .is_some_and(|avail| avail < max_height.saturating_mul(64).saturating_add(32usize << 30));
        if tight_host_for_max && !recomputed_heights.is_empty() {
            super::release_device_memory();
        }
        let ordered_heights: Vec<usize> = if tight_host_for_max {
            recomputed_heights.iter().copied().rev().collect()
        } else {
            recomputed_heights.iter().copied().collect()
        };
        for h in ordered_heights {
            let sources: Vec<&RecomputeLde> = (0..count)
                .filter(|&i| dimensions[i].height == h)
                .map(|i| {
                    recompute.get(i).unwrap_or_else(|| {
                        panic!("v7 recompute height group {h} mixes resident and recomputed matrices")
                    })
                })
                .collect();
            let full_tree_cap = h == max_height;
            let skip_dev_for_headroom = tight_host_for_max && !full_tree_cap && {
                let (free_now, _) = super::device_memory_info(self.device_id);
                free_now < h.saturating_mul(64).saturating_add(18usize << 30)
            };
            if skip_dev_for_headroom {
                let digests = hash_height_group_v7(&sources, self.leaf_domain, None);
                host_digest_groups.push((h, digests));
            } else {
                match hash_height_group_v7_device(&sources, self.leaf_domain, None, full_tree_cap) {
                    Ok(buf) => dev_digest_groups.push((h, buf)),
                    Err(_) => {
                        let digests = hash_height_group_v7(&sources, self.leaf_domain, None);
                        host_digest_groups.push((h, digests));
                    }
                }
            }
        }

        let lde_refs: Vec<Option<&CudaLde>> = resident
            .iter()
            .enumerate()
            .map(|(i, l)| (!recomputed_heights.contains(&dimensions[i].height)).then_some(l.as_ref()).flatten())
            .collect();
        let host_refs: Vec<Option<&RowMajorMatrix<Goldilocks>>> = vec![None; count];
        let prehashed_dims: Vec<Option<Dimensions>> = dimensions
            .iter()
            .map(|&d| recomputed_heights.contains(&d.height).then_some(d))
            .collect();
        let tree = CudaV7MixedMerkleTree::from_hybrid_device(
            self.device_id,
            &lde_refs,
            &host_refs,
            &prehashed_dims,
            &host_digest_groups,
            &mut dev_digest_groups,
            self.leaf_domain,
            self.compress_domain,
            None,
        );
        drop(dev_digest_groups);
        let commitment = MerkleCap::new(vec![tree.root()]);
        (
            commitment,
            CudaV7MmcsData::Hybrid {
                resident,
                resident_active,
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices,
                spilled_matrices,
                recompute,
                dimensions,
                retained_traces,
                tree: RwLock::new(V7HybridMerkleTree::Device(tree)),
            },
        )
    }

    /// Extracts a compact host [`V7TruncatedMerkleTree`] (bounded by `max_bytes`
    /// and enforcing `drop_levels >= min_drop`) from a committed CUDA/hybrid
    /// `v7` Stage-1 commitment.
    pub(crate) fn extract_truncated_tree_min_drop<M>(
        &self,
        data: &CudaV7MmcsData<M>,
        max_bytes: usize,
        min_drop: usize,
    ) -> Option<V7TruncatedMerkleTree> {
        if max_bytes == 0 {
            return None;
        }
        match data {
            CudaV7MmcsData::Hybrid {
                dimensions, tree, ..
            } => match &*tree.read().unwrap_or_else(|e| e.into_inner()) {
                V7HybridMerkleTree::Device(dev) => Some(
                    V7TruncatedMerkleTree::extract_from_device_min_drop(
                        dev,
                        dimensions.clone(),
                        self.cap_height,
                        max_bytes,
                        min_drop,
                        self.compress_domain,
                    ),
                ),
                V7HybridMerkleTree::Truncated(truncated) => Some(truncated.clone()),
            },
            CudaV7MmcsData::Cuda { resident, tree, .. } => {
                match &*tree.read().unwrap_or_else(|e| e.into_inner()) {
                    V7HybridMerkleTree::Device(dev) => {
                        let dimensions = resident
                            .iter()
                            .map(|lde| Dimensions {
                                width: lde.width(),
                                height: lde.height(),
                            })
                            .collect();
                        Some(V7TruncatedMerkleTree::extract_from_device_min_drop(
                            dev,
                            dimensions,
                            self.cap_height,
                            max_bytes,
                            min_drop,
                            self.compress_domain,
                        ))
                    }
                    V7HybridMerkleTree::Truncated(truncated) => Some(truncated.clone()),
                }
            }
            CudaV7MmcsData::Cpu(_) => None,
        }
    }

    #[allow(dead_code)]
    pub(crate) fn extract_truncated_tree<M>(
        &self,
        data: &CudaV7MmcsData<M>,
        max_bytes: usize,
    ) -> Option<V7TruncatedMerkleTree> {
        self.extract_truncated_tree_min_drop(data, max_bytes, 0)
    }

    /// Detaches 1× device traces from a Round-1 `v7` commitment before its LDEs
    /// and Merkle tree are dropped.
    pub(crate) fn take_stage_1_device_traces(
        &self,
        data: &mut CudaV7MmcsData<RowMajorMatrix<Goldilocks>>,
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
            CudaV7MmcsData::Hybrid {
                resident,
                recompute,
                dimensions,
                retained_traces,
                ..
            } => resident
                .iter()
                .enumerate()
                .map(|(idx, slot)| {
                    let lde = slot.as_ref().or_else(|| {
                        recompute.get(idx).and_then(RecomputeLde::device_trace_handle)
                    })?;
                    let is_host = retained_traces[idx].is_some() && !lde.has_generator();
                    if !(keep_all || (keep_host && is_host)) {
                        return None;
                    }
                    let trace_height = dimensions[idx].height >> blowup_u32;
                    // SAFETY: called between batch rounds after Round 1 finished.
                    let detached = unsafe { lde.take_device_trace(trace_height) }?;
                    total_bytes = total_bytes.saturating_add(detached.byte_len());
                    count += 1;
                    Some(detached)
                })
                .collect(),
            CudaV7MmcsData::Cuda { resident, .. } => resident
                .iter()
                .map(|lde| {
                    let is_host = !lde.has_generator();
                    if !(keep_all || (keep_host && is_host)) {
                        return None;
                    }
                    let trace_height = lde.height() >> blowup_u32;
                    // SAFETY: called between batch rounds after Round 1 finished.
                    let detached = unsafe { lde.take_device_trace(trace_height) }?;
                    total_bytes = total_bytes.saturating_add(detached.byte_len());
                    count += 1;
                    Some(detached)
                })
                .collect(),
            CudaV7MmcsData::Cpu(_) => return None,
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

    /// Moves any retained host 1× matrices out of `data` so Round 2 can reuse them.
    pub(crate) fn take_stage_1_host_traces(
        &self,
        data: &mut CudaV7MmcsData<RowMajorMatrix<Goldilocks>>,
    ) -> Vec<Option<RowMajorMatrix<Goldilocks>>> {
        match data {
            CudaV7MmcsData::Hybrid {
                retained_traces, ..
            } => retained_traces.iter_mut().map(Option::take).collect(),
            CudaV7MmcsData::Cuda { .. } | CudaV7MmcsData::Cpu(_) => Vec::new(),
        }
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
                recompute: RecomputeTier::default(),
                dimensions,
                retained_traces: (0..count).map(|_| None).collect(),
                tree: RwLock::new(V7HybridMerkleTree::Device(tree)),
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

    /// Truncates full device-resident `BLAKE2b-512` Merkle trees (4-8 GiB each)
    /// into compact host [`V7TruncatedMerkleTree`]s until at least
    /// `target_free_bytes` are free on GPU, leaving every [`CudaLde`] 100%
    /// resident on device (zero LDE eviction!).
    pub(crate) fn truncate_device_trees_for_headroom<M>(
        &self,
        datas: &[&CudaV7MmcsData<M>],
        target_free_bytes: usize,
    ) -> usize {
        let mut free_bytes = super::device_memory_info(self.device_id).0;
        if free_bytes >= target_free_bytes {
            return free_bytes;
        }
        let cap_bytes = configured_v7_stage1_tree_cap_bytes();
        if cap_bytes == 0 {
            return free_bytes;
        }
        let ephemeral_cap = cap_bytes.min(V7_EPHEMERAL_TRUNCATE_CAP_BYTES);
        let mut tree_candidates: Vec<(usize, usize)> = Vec::new();
        for (data_idx, data) in datas.iter().enumerate() {
            let lock = match data {
                CudaV7MmcsData::Cuda { tree, .. } | CudaV7MmcsData::Hybrid { tree, .. } => tree,
                CudaV7MmcsData::Cpu(_) => continue,
            };
            if let V7HybridMerkleTree::Device(dev) = &*lock.read().unwrap_or_else(|e| e.into_inner())
            {
                tree_candidates.push((data_idx, dev.row_count()));
            }
        }
        tree_candidates.sort_unstable_by_key(|&(_, rows)| Reverse(rows));
        let mut truncated_any = false;
        for (data_idx, _) in tree_candidates {
            if free_bytes >= target_free_bytes {
                break;
            }
            match datas[data_idx] {
                CudaV7MmcsData::Cuda { resident, tree, .. } => {
                    let mut guard = tree.write().unwrap_or_else(|e| e.into_inner());
                    if let V7HybridMerkleTree::Device(dev) = &*guard {
                        let dimensions = resident
                            .iter()
                            .map(|lde| Dimensions {
                                width: lde.width(),
                                height: lde.height(),
                            })
                            .collect();
                        let truncated = V7TruncatedMerkleTree::extract_from_device(
                            dev,
                            dimensions,
                            self.cap_height,
                            ephemeral_cap,
                            self.compress_domain,
                        );
                        *guard = V7HybridMerkleTree::Truncated(truncated);
                        truncated_any = true;
                    }
                    drop(guard);
                    free_bytes = super::device_memory_info(self.device_id).0;
                }
                CudaV7MmcsData::Hybrid {
                    dimensions,
                    recompute,
                    tree,
                    ..
                } => {
                    let has_recomp =
                        (0..dimensions.len()).any(|i| recompute.get(i).is_some());
                    let mut guard = tree.write().unwrap_or_else(|e| e.into_inner());
                    if let V7HybridMerkleTree::Device(dev) = &*guard {
                        let (trunc_cap, min_drop) = if has_recomp {
                            let (rcap, rdrop) =
                                v7_recompute_tree_cap_and_min_drop(dev.row_count());
                            (rcap.max(ephemeral_cap), rdrop)
                        } else {
                            (ephemeral_cap, 0)
                        };
                        let truncated = V7TruncatedMerkleTree::extract_from_device_min_drop(
                            dev,
                            dimensions.clone(),
                            self.cap_height,
                            trunc_cap,
                            min_drop,
                            self.compress_domain,
                        );
                        *guard = V7HybridMerkleTree::Truncated(truncated);
                        truncated_any = true;
                    }
                    drop(guard);
                    free_bytes = super::device_memory_info(self.device_id).0;
                }
                CudaV7MmcsData::Cpu(_) => {}
            }
        }
        if truncated_any {
            super::release_device_memory();
            free_bytes = super::device_memory_info(self.device_id).0;
        }
        free_bytes
    }

    /// Reclaims device VRAM until `device_memory_info` (which honors
    /// [`super::DeviceMemoryReservation`]) reports at least `target_free_bytes`:
    /// first truncates full device Merkle trees (freeing 4-8 GiB each with zero
    /// LDE eviction), and only evicts largest hybrid LDEs if still short.
    pub(crate) fn ensure_device_headroom_batch<M>(
        &self,
        datas: &[&CudaV7MmcsData<M>],
        target_free_bytes: usize,
    ) -> usize {
        let mut free_bytes = self.truncate_device_trees_for_headroom(datas, target_free_bytes);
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
                recompute,
                ..
            } => (0..resident.len())
                .map(|i| {
                    let active =
                        resident[i].is_some() && resident_active[i].load(Ordering::Acquire);
                    if active
                        || spilled_matrices[i].get().is_some()
                        || recompute.get(i).is_some()
                    {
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
                let proof = match &*tree.read().unwrap_or_else(|e| e.into_inner()) {
                    V7HybridMerkleTree::Device(dev) => dev.open_siblings(index),
                    V7HybridMerkleTree::Truncated(truncated) => {
                        truncated.open_single_proof(index, self.cap_height, |height, rows| {
                            v7_hash_resident_height_rows(
                                resident,
                                self.leaf_domain,
                                None,
                                height,
                                rows,
                            )
                        })
                    }
                };
                BatchOpening::new(opened, proof)
            }
            CudaV7MmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                recompute,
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
                        } else if let Some(source) = recompute.get(i) {
                            let row = index
                                >> (max_height.trailing_zeros()
                                    - source.height().trailing_zeros());
                            source.rows(&[row]).pop().unwrap()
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
                let proof = match &*tree.read().unwrap_or_else(|e| e.into_inner()) {
                    V7HybridMerkleTree::Device(dev) => dev.open_siblings(index),
                    V7HybridMerkleTree::Truncated(truncated) => {
                        truncated.open_single_proof(index, self.cap_height, |height, rows| {
                            v7_hybrid_hash_height_rows(
                                resident,
                                resident_active,
                                committed_matrices,
                                spilled_matrices,
                                recompute,
                                dimensions,
                                self.leaf_domain,
                                None,
                                height,
                                rows,
                            )
                        })
                    }
                };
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
                recompute,
                ..
            } => (0..committed_matrices.len())
                .map(|i| {
                    committed_matrices[i]
                        .get_or_init(|| {
                            if let Some(sp) = spilled_matrices[i].get() {
                                Arc::new(materialize_spilled(sp))
                            } else if let Some(mat) = recompute.materialize(i) {
                                Arc::new(mat)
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
                let proof = match &*tree.read().unwrap_or_else(|e| e.into_inner()) {
                    V7HybridMerkleTree::Device(dev) => dev.open_pruned_siblings(indices),
                    V7HybridMerkleTree::Truncated(truncated) => {
                        truncated.open_multi_proof(indices, self.cap_height, |height, rows| {
                            v7_hash_resident_height_rows(
                                resident,
                                self.leaf_domain,
                                None,
                                height,
                                rows,
                            )
                        })
                    }
                };
                (opened, proof)
            }
            CudaV7MmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                recompute,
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
                // Compute truncated Merkle proof BEFORE reading opened recomputed
                // rows so `source.recent_rows` is already populated with the
                // superset of subtree leaf rows (zero duplicate barycentric pass!).
                let proof = match &*tree.read().unwrap_or_else(|e| e.into_inner()) {
                    V7HybridMerkleTree::Device(dev) => dev.open_pruned_siblings(indices),
                    V7HybridMerkleTree::Truncated(truncated) => {
                        truncated.open_multi_proof(indices, self.cap_height, |height, rows| {
                            v7_hybrid_hash_height_rows(
                                resident,
                                resident_active,
                                committed_matrices,
                                spilled_matrices,
                                recompute,
                                dimensions,
                                self.leaf_domain,
                                None,
                                height,
                                rows,
                            )
                        })
                    }
                };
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
                // Batch all query openings across same-height recomputed matrices
                // into ONE shared-weights GPU pass per height group (100% cache hit
                // in `recent_rows` when `tree` was truncated!).
                let mut recomputed_queries: Vec<Option<Vec<Vec<Goldilocks>>>> =
                    (0..dimensions.len()).map(|_| None).collect();
                let mut by_height: std::collections::BTreeMap<usize, Vec<(usize, &RecomputeLde)>> =
                    std::collections::BTreeMap::new();
                for i in 0..dimensions.len() {
                    if let Some(source) = recompute.get(i) {
                        by_height.entry(source.height()).or_default().push((i, source));
                    }
                }
                for (h, entries) in by_height {
                    let shift = max_height.trailing_zeros() - h.trailing_zeros();
                    let local_rows: Vec<usize> =
                        indices.iter().map(|&idx| idx >> shift).collect();
                    let sources: Vec<&RecomputeLde> = entries.iter().map(|&(_, s)| s).collect();
                    let batched = RecomputeLde::rows_batch(&sources, &local_rows);
                    for ((i, _), mat_rows) in entries.into_iter().zip(batched) {
                        recomputed_queries[i] = Some(mat_rows);
                    }
                }
                let opened = indices
                    .iter()
                    .enumerate()
                    .map(|(q_pos, &index)| {
                        let mut gpu_rows = gpu_queries.next().unwrap().into_iter();
                        (0..dimensions.len())
                            .map(|i| {
                                if resident[i].is_some()
                                    && resident_active[i].load(Ordering::Acquire)
                                {
                                    gpu_rows.next().unwrap()
                                } else if let Some(rq) = recomputed_queries[i].as_ref() {
                                    rq[q_pos].clone()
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
                for i in 0..dimensions.len() {
                    if let Some(source) = recompute.get(i) {
                        source.clear_recent_rows();
                    }
                }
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

#[cfg(test)]
mod colmajor_streaming_tests {
    use super::*;
    use p3_field::PrimeCharacteristicRing;
    use rand::rngs::SmallRng;
    use rand::{RngExt, SeedableRng};

    #[test]
    fn cuda_v7_colmajor_streaming_panels_match_single_panel() {
        let device_id = super::super::configured_device();
        let dft = super::super::CudaDft::new(device_id);
        let height = 256usize;
        let blowup = 3usize;
        let mut rng = SmallRng::seed_from_u64(0x77c0_1a57);
        let mk_recomp = |rng: &mut SmallRng, w: usize| {
            let vals: Vec<Goldilocks> = (0..height * w)
                .map(|_| Goldilocks::from_u64(rng.random::<u64>() % Goldilocks::ORDER_U64))
                .collect();
            let host = RowMajorMatrix::new(vals, w);
            let dev = Arc::new(dft.upload_trace(&host));
            dft.trace_to_shifted_coeffs_in_place(&dev, Goldilocks::GENERATOR);
            RecomputeLde::from_device_shifted_coeffs(dft.clone(), dev, blowup)
        };

        let root_of = |buf: CudaV7DeviceDigestBuffer, width: usize, salt_opt: Option<&[u8; 32]>| {
            let mut groups = vec![(height, buf)];
            let tree = CudaV7MixedMerkleTree::from_hybrid_device(
                device_id,
                &[None],
                &[None],
                &[Some(Dimensions { width, height })],
                &[],
                &mut groups,
                Blake2bDomain::V7MerkleLeaf,
                Blake2bDomain::V7MerkleCompress,
                salt_opt,
            );
            tree.root()
        };

        // Test exact 16-word multiple panels (`32`, `20+12`) and both
        // non-multiple (`+21`) & exact-16 (`+16`) final tails in transparent & ZK modes.
        let m0 = mk_recomp(&mut rng, 32);
        let m1 = mk_recomp(&mut rng, 20);
        let m2 = mk_recomp(&mut rng, 12);
        let m3 = mk_recomp(&mut rng, 21);
        let full_panels: Vec<CudaLde> = [&m0, &m1, &m2, &m3]
            .iter()
            .map(|m| m.block_panel_colmajor(0, 0, 0..m.width()))
            .collect();
        let full_refs: Vec<&CudaLde> = full_panels.iter().collect();

        let salt = [0x5Au8; 32];
        for salt_opt in [None, Some(&salt)] {
            let mut ref_buf =
                CudaV7DeviceDigestBuffer::try_new(device_id, height, height * 2).unwrap();
            ref_buf.hash_device_panel(
                0,
                height,
                &full_refs,
                None,
                Blake2bDomain::V7MerkleLeaf,
                salt_opt,
                height << blowup,
                0,
                true,
                true,
                0,
            );
            let expected = root_of(ref_buf, 32 + 20 + 12 + 21, salt_opt);

            // Panel 0: `m0` (32 cols = 2*16, triggers reg32 col-major fast path
            // on the very last 16 words leaving `buf_len == 0` with `!is_last_panel`!).
            // Panel 1: `m1` (20) + `m2` (12) = 32 cols (ends with `buf_len == 16`).
            // Panel 2: `m3` (21 cols, `is_last_panel == true`).
            let mut stream_buf =
                CudaV7DeviceDigestBuffer::try_new(device_id, height, height * 2).unwrap();
            stream_buf.hash_device_panel(
                0,
                height,
                &[&full_panels[0]],
                None,
                Blake2bDomain::V7MerkleLeaf,
                salt_opt,
                height << blowup,
                0,
                true,
                false,
                0,
            );
            stream_buf.hash_device_panel(
                0,
                height,
                &[&full_panels[1], &full_panels[2]],
                None,
                Blake2bDomain::V7MerkleLeaf,
                salt_opt,
                height << blowup,
                0,
                false,
                false,
                32 * 8,
            );
            stream_buf.hash_device_panel(
                0,
                height,
                &[&full_panels[3]],
                None,
                Blake2bDomain::V7MerkleLeaf,
                salt_opt,
                height << blowup,
                0,
                false,
                true,
                64 * 8,
            );
            let actual = root_of(stream_buf, 32 + 20 + 12 + 21, salt_opt);
            assert_eq!(
                actual,
                expected,
                "col-major streaming panel mismatch (zk={})",
                salt_opt.is_some()
            );

            // Also test final panel ending on an exact 16-word multiple (`32` + `16`).
            let sub_m2 = m3.block_panel_colmajor(0, 0, 0..16);
            let mut ref2 =
                CudaV7DeviceDigestBuffer::try_new(device_id, height, height * 2).unwrap();
            ref2.hash_device_panel(
                0,
                height,
                &[&full_panels[0], &sub_m2],
                None,
                Blake2bDomain::V7MerkleLeaf,
                salt_opt,
                height << blowup,
                0,
                true,
                true,
                0,
            );
            let mut st2 =
                CudaV7DeviceDigestBuffer::try_new(device_id, height, height * 2).unwrap();
            st2.hash_device_panel(
                0,
                height,
                &[&full_panels[0]],
                None,
                Blake2bDomain::V7MerkleLeaf,
                salt_opt,
                height << blowup,
                0,
                true,
                false,
                0,
            );
            st2.hash_device_panel(
                0,
                height,
                &[&sub_m2],
                None,
                Blake2bDomain::V7MerkleLeaf,
                salt_opt,
                height << blowup,
                0,
                false,
                true,
                32 * 8,
            );
            assert_eq!(
                root_of(st2, 48, salt_opt),
                root_of(ref2, 48, salt_opt),
                "col-major exact-16 final streaming panel mismatch (zk={})",
                salt_opt.is_some()
            );
        }
    }
}

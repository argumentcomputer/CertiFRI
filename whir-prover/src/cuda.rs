//! NVIDIA CUDA GPU acceleration backend for `whir-prover` (`Cryptix.CertiWHIR`).
//!
//! Compiled only when `--features cuda` is enabled. Dispatches the dominant WHIR
//! and Hop-4 prover stages to `libwhir_prover_cuda.so`:
//! 1. Radix-2/Radix-4 DIF Goldilocks coset LDE NTT (`2^20`..`2^27`+), with
//!    device-resident LDEs when VRAM permits and bounded-VRAM sub-coset streaming
//!    otherwise.
//! 2. Batched `64 B` RFC 7693 `BLAKE2b-512` Merkle leaf hashing (transparent &
//!    ZOOK `64 B` salted `WHIR_ZK_LEAF`) + shared-memory `CutTree` construction.
//! 3. Parallel `Fp^5 = Fp[X]/(X^5 - 3)` sumcheck (`g(0), g(1), g(2)` warp/block
//!    reductions), WHIR multilinear LSB folding, OOD Horner evaluation, glued
//!    power-weight updates, and Hop-4 degree-3 outer AIR & GKR LogUp rounds.
//! 4. Parallel smallest-witness `WHIR_POW` `BLAKE2b-512` PoW grinding.
//!
//! Produces **100% bit-identical proofs** to the CPU prover for identical inputs
//! and randomness while preserving all `P0-1.A` zero-plaintext-witness-leakage
//! invariants and `< 500 KiB` ZK proof format.

use core::ffi::{CStr, c_char, c_int, c_void};
use core::fmt;
use core::marker::PhantomData;
use core::ptr::null_mut;
use std::collections::BTreeMap;

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_matrix::dense::RowMajorMatrix;
use rayon::prelude::*;

use crate::field_ext5::{
    Digest64, EXT5_BYTES, Ext5, GOLDILOCKS_GENERATOR, VAL_BYTES, Val, ext5_from_coeffs,
    inv_pow2_ext5, two_adic_root,
};
use crate::merkle::{MerkleTree, salt_seed_for_round};
use crate::sumcheck::{eval_quad, observe_sumcheck_quad};
use crate::transcript::{WhirChallenger, WhirDomain, build_whir_multi_init_seed};
use crate::whir::{
    WhirParams, WhirProofStats, coset_base_point, decode_and_combine_base_leaf, decode_ext5_leaf,
    fold_coset_ext5,
};
use crate::wire::{HEADER_TRANSPARENT, HEADER_ZK, ProofWriter, ZK_LEAF_SALT_BYTES};
use crate::zook::{
    ExtraMaskOpening, ZOOK_MASK_BASE_COLS, build_zk_ext_cols, decode_and_combine_zk_base_leaf,
};

/// Canonical ABI-safe representation of `Ext5` (`5 x u64`, `40 B`) matching
/// `whir_cuda::Ext5` in `cuda/ext5_whir.cuh`.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct RawExt5 {
    pub c: [u64; 5],
}

/// Canonical ABI-safe representation of `Digest64` (`8 x u64`, `64 B`) matching
/// `whir_cuda::Digest64` in `cuda/blake2b512_whir.cuh`.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
struct RawDigest64 {
    w: [u64; 8],
}

#[inline]
pub(crate) fn ext5_to_raw(x: Ext5) -> RawExt5 {
    let s = BasedVectorSpace::<Val>::as_basis_coefficients_slice(&x);
    RawExt5 {
        c: [
            s[0].as_canonical_u64(),
            s[1].as_canonical_u64(),
            s[2].as_canonical_u64(),
            s[3].as_canonical_u64(),
            s[4].as_canonical_u64(),
        ],
    }
}

#[inline]
pub(crate) fn raw_to_ext5(r: RawExt5) -> Ext5 {
    ext5_from_coeffs([
        Val::new(r.c[0]),
        Val::new(r.c[1]),
        Val::new(r.c[2]),
        Val::new(r.c[3]),
        Val::new(r.c[4]),
    ])
}

#[inline]
fn raw_to_digest64(r: RawDigest64) -> Digest64 {
    r.w
}

/// Minimum pair count above which GPU sumcheck launches beat CPU rayon overhead.
pub(crate) const GPU_SUMCHECK_MIN_PAIRS: usize = 2048;

/// VRAM headroom reserved before pinning a full Round-0 LDE in GPU memory (`2 GiB`).
const RESIDENT_LDE_HEADROOM_BYTES: usize = 2usize << 30;

/// Maximum Round >= 1 `Ext5` LDE byte size pinned resident in VRAM (`8 GiB`); larger
/// rounds automatically stream sub-cosets (`<= 4 GiB` scratch) and recompute touched leaves
/// on demand from `d_cols5` (`5 * 2^log_m * 8 B`), avoiding `80 GiB` OOMs at `log_domain = 31`.
const MAX_RESIDENT_EXT5_LDE_BYTES: usize = 8usize << 30;

unsafe extern "C" {
    fn whir_cuda_available() -> c_int;
    fn whir_cuda_device_count(out_count: *mut c_int) -> c_int;
    fn whir_cuda_error_string(code: c_int) -> *const c_char;
    fn whir_cuda_mem_info(device: c_int, free_bytes: *mut usize, total_bytes: *mut usize) -> c_int;
    fn whir_cuda_malloc(device: c_int, bytes: usize, ptr_out: *mut *mut c_void) -> c_int;
    fn whir_cuda_free(device: c_int, ptr: *mut c_void) -> c_int;
    fn whir_cuda_memcpy_h2d(
        device: c_int,
        dst: *mut c_void,
        src: *const c_void,
        bytes: usize,
    ) -> c_int;
    fn whir_cuda_memcpy_d2h(
        device: c_int,
        dst: *mut c_void,
        src: *const c_void,
        bytes: usize,
    ) -> c_int;

    fn whir_cuda_coset_ntt_batch_host(
        device: c_int,
        h_in_cols_cm: *const u64,
        h_out_row_major: *mut u64,
        num_cols: u32,
        log_n: u32,
        log_inv_rate: u32,
        coset_shift: u64,
        omega_domain: u64,
    ) -> c_int;

    fn whir_cuda_commit_base_oracle(
        device: c_int,
        d_in_cols: *const u64,
        num_cols: u32,
        log_n: u32,
        log_inv_rate: u32,
        k: u32,
        cut: u32,
        coset_shift: u64,
        omega_domain: u64,
        salt_seed_32: *const u8,
        keep_resident: c_int,
        d_lde_resident_out: *mut *mut u64,
        h_nodes_out: *mut RawDigest64,
    ) -> c_int;

    fn whir_cuda_commit_base_oracle_paneled(
        device: c_int,
        d_in_cols: *const u64,
        num_cols: u32,
        panel_cols: u32,
        log_n: u32,
        log_inv_rate: u32,
        k: u32,
        cut: u32,
        coset_shift: u64,
        omega_domain: u64,
        salt_seed_32: *const u8,
        h_nodes_out: *mut RawDigest64,
    ) -> c_int;

    fn whir_cuda_commit_ext5_oracle(
        device: c_int,
        d_poly: *const RawExt5,
        log_m: u32,
        log_inv_rate: u32,
        k: u32,
        cut: u32,
        coset_shift: u64,
        omega_domain: u64,
        salt_seed_32: *const u8,
        keep_resident: c_int,
        d_lde_resident_out: *mut *mut u64,
        d_cols5_out: *mut *mut u64,
        h_nodes_out: *mut RawDigest64,
    ) -> c_int;

    fn whir_cuda_gather_base_leaves(
        device: c_int,
        d_lde: *const u64,
        col_stride: usize,
        num_cols: u32,
        k: u32,
        h_leaf_indices: *const u64,
        num_indices: usize,
        h_out_words: *mut u64,
    ) -> c_int;

    fn whir_cuda_gather_ext5_leaves(
        device: c_int,
        d_lde: *const u64,
        col_stride: usize,
        k: u32,
        h_leaf_indices: *const u64,
        num_indices: usize,
        h_out_words: *mut u64,
    ) -> c_int;

    fn whir_cuda_gather_base_leaves_from_coeffs(
        device: c_int,
        d_in_cols: *const u64,
        num_cols: u32,
        log_n: u32,
        log_inv_rate: u32,
        k: u32,
        coset_shift: u64,
        omega_domain: u64,
        h_leaf_indices: *const u64,
        num_indices: usize,
        h_out_words: *mut u64,
    ) -> c_int;

    fn whir_cuda_gather_ext5_leaves_from_coeffs(
        device: c_int,
        d_cols5: *const u64,
        log_m: u32,
        log_inv_rate: u32,
        k: u32,
        coset_shift: u64,
        omega_domain: u64,
        h_leaf_indices: *const u64,
        num_indices: usize,
        h_out_words: *mut u64,
    ) -> c_int;

    fn whir_cuda_eq_table(
        device: c_int,
        h_point: *const RawExt5,
        num_vars: u32,
        d_out: *mut RawExt5,
    ) -> c_int;

    fn whir_cuda_inner_prod_base_cols(
        device: c_int,
        d_cols: *const u64,
        d_w: *const RawExt5,
        n: usize,
        num_cols: u32,
        has_mask_5cols: c_int,
        h_out: *mut RawExt5,
    ) -> c_int;

    fn whir_cuda_combine_base_cols_ext5(
        device: c_int,
        d_cols: *const u64,
        h_gamma_pows: *const RawExt5,
        n: usize,
        num_cols: u32,
        has_mask_5cols: c_int,
        h_zook_rho: *const RawExt5,
        d_out: *mut RawExt5,
    ) -> c_int;

    fn whir_cuda_horner_eval_batch(
        device: c_int,
        d_f: *const RawExt5,
        n: usize,
        h_points: *const RawExt5,
        num_points: usize,
        h_out: *mut RawExt5,
    ) -> c_int;

    fn whir_cuda_add_pow_weight_batch(
        device: c_int,
        d_w: *mut RawExt5,
        n: usize,
        h_coeffs: *const RawExt5,
        h_points: *const RawExt5,
        count: usize,
    ) -> c_int;

    fn whir_cuda_add_msb_sparse_weight(
        device: c_int,
        d_w: *mut RawExt5,
        n_half: usize,
        h_beta: *const RawExt5,
        h_msb_weights: *const RawExt5,
        weight_len: usize,
    ) -> c_int;

    fn whir_cuda_sumcheck_deg2_round(
        device: c_int,
        d_f: *const RawExt5,
        d_w: *const RawExt5,
        pairs: usize,
        h_q012_out: *mut RawExt5,
    ) -> c_int;

    fn whir_cuda_fold_pair_ext5_lsb(
        device: c_int,
        d_f_src: *const RawExt5,
        d_f_dst: *mut RawExt5,
        d_w_src: *const RawExt5,
        d_w_dst: *mut RawExt5,
        half: usize,
        h_alpha: *const RawExt5,
    ) -> c_int;

    fn whir_cuda_fold_many_ext5_lsb(
        device: c_int,
        d_src: *const RawExt5,
        d_dst: *mut RawExt5,
        half: usize,
        num_vecs: u32,
        h_alpha: *const RawExt5,
    ) -> c_int;

    #[allow(dead_code)]
    fn whir_cuda_expand_base_cols_to_ext5(
        device: c_int,
        d_cols: *const u64,
        d_ext5_cols: *mut RawExt5,
        n: usize,
        num_cols: u32,
    ) -> c_int;

    #[allow(dead_code)]
    fn whir_cuda_air_outer_round(
        device: c_int,
        d_vecs: *const RawExt5,
        pairs: usize,
        h_zeta: *const RawExt5,
        h_alpha_lu: *const RawExt5,
        h_lam_num: *const RawExt5,
        h_lam_den: *const RawExt5,
        h_lu_scale: *const RawExt5,
        h_evals_out: *mut RawExt5,
    ) -> c_int;

    #[allow(dead_code)]
    fn whir_cuda_gkr_layer_round(
        device: c_int,
        d_vecs: *const RawExt5,
        pairs: usize,
        h_lam_l: *const RawExt5,
        h_evals_out: *mut RawExt5,
    ) -> c_int;

    fn whir_cuda_gkr_4ary_round(
        device: c_int,
        d_vecs: *const RawExt5,
        pairs: usize,
        h_lam: *const RawExt5,
        h_evals_out: *mut RawExt5,
    ) -> c_int;

    fn whir_cuda_grind_pow(
        device: c_int,
        h_state_words: *const u64,
        bits: u32,
        h_nonce_out: *mut u64,
    ) -> c_int;
}

/// Error returned by a CUDA driver/runtime call in `whir-prover`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CudaError {
    pub code: i32,
    pub op: &'static str,
    pub message: String,
}

impl fmt::Display for CudaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "whir-prover CUDA error in {} (code {}): {}",
            self.op, self.code, self.message
        )
    }
}

impl std::error::Error for CudaError {}

#[inline]
fn check_cuda(code: c_int, op: &'static str) -> Result<(), CudaError> {
    if code == 0 {
        return Ok(());
    }
    let msg = unsafe {
        let ptr = whir_cuda_error_string(code);
        if ptr.is_null() {
            "unknown CUDA error".to_owned()
        } else {
            CStr::from_ptr(ptr).to_string_lossy().into_owned()
        }
    };
    Err(CudaError {
        code,
        op,
        message: msg,
    })
}

/// Returns `true` if at least one CUDA-capable GPU is available at runtime.
pub fn cuda_available() -> bool {
    unsafe { whir_cuda_available() != 0 }
}

/// Returns the number of visible CUDA devices.
pub fn device_count() -> Result<i32, CudaError> {
    let mut count: c_int = 0;
    check_cuda(
        unsafe { whir_cuda_device_count(&mut count) },
        "whir_cuda_device_count",
    )?;
    Ok(count)
}

/// Selects the CUDA device ordinal from `WHIR_CUDA_DEVICE`, falling back to
/// `MULTI_STARK_CUDA_DEVICE`, else `0`.
pub fn configured_device() -> i32 {
    std::env::var("WHIR_CUDA_DEVICE")
        .or_else(|_| std::env::var("MULTI_STARK_CUDA_DEVICE"))
        .map_or(0, |v| {
            v.trim()
                .parse::<i32>()
                .expect("WHIR_CUDA_DEVICE / MULTI_STARK_CUDA_DEVICE must be a non-negative integer")
        })
}

/// Returns `(free_bytes, total_bytes)` on `device`.
pub fn device_memory_info(device: i32) -> Result<(usize, usize), CudaError> {
    let mut free = 0usize;
    let mut total = 0usize;
    check_cuda(
        unsafe { whir_cuda_mem_info(device, &mut free, &mut total) },
        "whir_cuda_mem_info",
    )?;
    Ok((free, total))
}

/// RAII typed device memory buffer freed automatically on drop.
pub(crate) struct GpuBuf<T> {
    device: i32,
    ptr: *mut T,
    len: usize,
    _marker: PhantomData<T>,
}

impl<T> GpuBuf<T> {
    pub(crate) fn alloc(device: i32, len: usize) -> Result<Self, CudaError> {
        let bytes = len
            .checked_mul(size_of::<T>())
            .expect("GPU allocation size overflow");
        let mut raw: *mut c_void = null_mut();
        check_cuda(
            unsafe { whir_cuda_malloc(device, bytes, &mut raw) },
            "whir_cuda_malloc",
        )?;
        Ok(Self {
            device,
            ptr: raw.cast::<T>(),
            len,
            _marker: PhantomData,
        })
    }

    pub(crate) unsafe fn from_raw(device: i32, ptr: *mut T, len: usize) -> Self {
        Self {
            device,
            ptr,
            len,
            _marker: PhantomData,
        }
    }

    pub(crate) fn from_slice(device: i32, slice: &[T]) -> Result<Self, CudaError> {
        let buf = Self::alloc(device, slice.len())?;
        if !slice.is_empty() {
            let bytes = size_of_val(slice);
            check_cuda(
                unsafe {
                    whir_cuda_memcpy_h2d(device, buf.ptr.cast::<c_void>(), slice.as_ptr().cast(), bytes)
                },
                "whir_cuda_memcpy_h2d",
            )?;
        }
        Ok(buf)
    }

    pub(crate) fn copy_from_slice_at(&mut self, offset: usize, slice: &[T]) -> Result<(), CudaError> {
        let end = offset
            .checked_add(slice.len())
            .expect("GpuBuf::copy_from_slice_at offset + len overflow");
        assert!(end <= self.len);
        if !slice.is_empty() {
            let bytes = size_of_val(slice);
            check_cuda(
                unsafe {
                    whir_cuda_memcpy_h2d(
                        self.device,
                        self.ptr.add(offset).cast::<c_void>(),
                        slice.as_ptr().cast(),
                        bytes,
                    )
                },
                "whir_cuda_memcpy_h2d",
            )?;
        }
        Ok(())
    }

    pub(crate) fn copy_to_vec(&self, count: usize) -> Result<Vec<T>, CudaError>
    where
        T: Default + Clone,
    {
        assert!(count <= self.len);
        let mut out = vec![T::default(); count];
        if count > 0 {
            let bytes = count
                .checked_mul(size_of::<T>())
                .expect("GpuBuf::copy_to_vec byte size overflow");
            check_cuda(
                unsafe {
                    whir_cuda_memcpy_d2h(
                        self.device,
                        out.as_mut_ptr().cast::<c_void>(),
                        self.ptr.cast(),
                        bytes,
                    )
                },
                "whir_cuda_memcpy_d2h",
            )?;
        }
        Ok(out)
    }

    #[inline]
    pub(crate) fn as_ptr(&self) -> *const T {
        self.ptr
    }

    #[inline]
    pub(crate) fn as_mut_ptr(&mut self) -> *mut T {
        self.ptr
    }
}

impl<T> Drop for GpuBuf<T> {
    fn drop(&mut self) {
        if !self.ptr.is_null() {
            let _ = unsafe { whir_cuda_free(self.device, self.ptr.cast::<c_void>()) };
            self.ptr = null_mut();
        }
    }
}

/// Packs column-major canonical `u64` words from `cols[0..num_cols]` (each of length `n`).
fn pack_cols_canonical_cm(cols: &[Vec<Val>]) -> Vec<u64> {
    let num_cols = cols.len();
    let n = cols[0].len();
    let mut out = vec![0u64; num_cols * n];
    out.par_chunks_mut(n)
        .zip(cols.par_iter())
        .for_each(|(dst, col)| {
            for (d, &v) in dst.iter_mut().zip(col.iter()) {
                *d = v.as_canonical_u64();
            }
        });
    out
}

/// Converts gathered `u64` words into canonical LE bytes for a leaf payload.
#[inline]
fn words_to_le_bytes(words: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * VAL_BYTES);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

/// Pre-committed CUDA Round-0 transparent base oracle.
///
/// Keeps the full Round-0 LDE device-resident in VRAM when free memory permits;
/// otherwise retains only the compact coefficient columns on GPU and recomputes
/// only touched sub-cosets during `open_pruned`.
pub struct CudaCommittedBaseOracle {
    pub(crate) d_cols: GpuBuf<u64>,
    pub(crate) d_lde0: Option<GpuBuf<u64>>,
    pub tree0: MerkleTree,
    pub root0: Digest64,
    pub(crate) num_cols: usize,
    pub(crate) log_n: usize,
    pub(crate) log_inv_rate: usize,
}

/// Pre-committed CUDA Round-0 MSB-blinded `C + 5` salted ZK oracle.
///
/// Keeps `ext_cols` (`C + 5` columns of length `2 * N`, e.g., `420 MiB` at `N = 2^20`)
/// for Hop-4 outer AIR mask slot access while keeping the Round-0 LDE (`26.84 GiB` at
/// `m_ext = 21, b0 = 6`) device-resident (or VRAM-streamed) — never allocating a
/// `26.84 GiB` host LDE!
pub struct CudaCommittedZkOracle {
    pub ext_cols: Vec<Vec<Val>>,
    pub(crate) d_ext_cols: GpuBuf<u64>,
    pub(crate) d_lde0: Option<GpuBuf<u64>>,
    pub tree0: MerkleTree,
    pub root0: Digest64,
    pub(crate) log_n_ext: usize,
    pub(crate) log_inv_rate: usize,
    pub(crate) zk_seed: Option<[u8; 32]>,
}

/// Device-side Round >= 1 `Ext5` oracle storage: either full resident `[5][D]` LDE
/// (when `<= MAX_RESIDENT_EXT5_LDE_BYTES` and VRAM headroom permits) or compact
/// deinterleaved `[5][2^log_m]` coefficients for bounded-VRAM on-demand sub-coset openings.
enum CudaExt5OracleData {
    Resident {
        d_lde: GpuBuf<u64>,
        domain_len: usize,
    },
    Streamed {
        d_cols5: GpuBuf<u64>,
        log_m: usize,
        log_inv_rate: usize,
    },
}

/// Handle to a selected CUDA GPU device for executing WHIR & Hop-4 proving.
#[derive(Copy, Clone, Debug)]
pub struct CudaContext {
    device: i32,
}

impl Default for CudaContext {
    fn default() -> Self {
        Self::new(configured_device())
    }
}

impl CudaContext {
    /// Creates a CUDA prover context targeting `device` (default: `configured_device()`).
    #[must_use]
    pub fn new(device: i32) -> Self {
        assert!(device >= 0, "CUDA device ordinal must be non-negative");
        Self { device }
    }

    /// Returns the selected CUDA device ordinal.
    #[inline]
    #[must_use]
    pub const fn device(&self) -> i32 {
        self.device
    }

    /// Runs batched bit-reversed coset LDE on GPU, returning a `RowMajorMatrix<Val>`
    /// bit-identical to [`crate::whir::encode_base_columns`].
    pub fn encode_base_columns(
        &self,
        cols: &[Vec<Val>],
        log_n: usize,
        log_inv_rate: usize,
    ) -> Result<RowMajorMatrix<Val>, CudaError> {
        let num_cols = cols.len();
        let n = 1usize << log_n;
        let log_domain = log_n + log_inv_rate;
        let domain_len = 1usize << log_domain;
        for col in cols {
            assert_eq!(col.len(), n);
        }
        let in_cm = pack_cols_canonical_cm(cols);
        let mut out_rm = vec![0u64; domain_len * num_cols];
        let omega = two_adic_root(log_domain).as_canonical_u64();
        check_cuda(
            unsafe {
                whir_cuda_coset_ntt_batch_host(
                    self.device,
                    in_cm.as_ptr(),
                    out_rm.as_mut_ptr(),
                    num_cols as u32,
                    log_n as u32,
                    log_inv_rate as u32,
                    GOLDILOCKS_GENERATOR,
                    omega,
                )
            },
            "whir_cuda_coset_ntt_batch_host",
        )?;
        let vals: Vec<Val> = out_rm.into_par_iter().map(Val::new).collect();
        Ok(RowMajorMatrix::new(vals, num_cols))
    }

    /// Runs smallest-witness `WHIR_POW` `BLAKE2b-512` grinding on GPU, returning
    /// the exact same smallest canonical `nonce < p` as CPU `WhirChallenger::grind_pow`.
    pub fn grind_pow(&self, state: &[u8; 64], bits: usize) -> Result<u64, CudaError> {
        let state_words: [u64; 8] = core::array::from_fn(|i| {
            let mut b = [0u8; 8];
            b.copy_from_slice(&state[8 * i..8 * (i + 1)]);
            u64::from_le_bytes(b)
        });
        let mut nonce = 0u64;
        check_cuda(
            unsafe {
                whir_cuda_grind_pow(self.device, state_words.as_ptr(), bits as u32, &mut nonce)
            },
            "whir_cuda_grind_pow",
        )?;
        Ok(nonce)
    }

    /// Commits Round-0 transparent base columns on GPU (NTT + `BLAKE2b-512` Merkle tree).
    pub fn commit_base_oracle(
        &self,
        params: &WhirParams,
        cols: &[Vec<Val>],
        use_cut_tree: bool,
    ) -> Result<CudaCommittedBaseOracle, CudaError> {
        params.validate().expect("valid WhirParams");
        assert_eq!(cols.len(), params.num_cols);
        let n = 1usize << params.log_n;
        for col in cols {
            assert_eq!(col.len(), n);
        }
        let log_domain = params.log_domain_at_round(0);
        let domain_len = 1usize << log_domain;
        let log_leaves = params.log_leaves_at_round(0);
        let num_leaves = 1usize << log_leaves;
        let cut = if use_cut_tree {
            MerkleTree::default_cut_for(num_leaves)
        } else {
            0
        };
        let total_nodes = ((2 * num_leaves) >> cut) - 1;

        let cols_cm = pack_cols_canonical_cm(cols);
        let d_cols = GpuBuf::from_slice(self.device, &cols_cm)?;
        drop(cols_cm);

        let lde_bytes = params
            .num_cols
            .saturating_mul(domain_len)
            .saturating_mul(VAL_BYTES);
        let (free_vram, _) = device_memory_info(self.device)?;
        let keep_resident = free_vram >= lde_bytes.saturating_add(RESIDENT_LDE_HEADROOM_BYTES);

        let omega = two_adic_root(log_domain).as_canonical_u64();
        let mut raw_nodes = vec![RawDigest64::default(); total_nodes];
        let mut d_lde_ptr: *mut u64 = null_mut();
        check_cuda(
            unsafe {
                whir_cuda_commit_base_oracle(
                    self.device,
                    d_cols.as_ptr(),
                    params.num_cols as u32,
                    params.log_n as u32,
                    params.initial_log_inv_rate as u32,
                    params.folding_factor as u32,
                    cut as u32,
                    GOLDILOCKS_GENERATOR,
                    omega,
                    core::ptr::null(),
                    c_int::from(keep_resident),
                    &mut d_lde_ptr,
                    raw_nodes.as_mut_ptr(),
                )
            },
            "whir_cuda_commit_base_oracle",
        )?;

        let d_lde0 = if !d_lde_ptr.is_null() {
            let lde_elems = params
                .num_cols
                .checked_mul(domain_len)
                .expect("WHIR base LDE element count overflow");
            Some(unsafe { GpuBuf::from_raw(self.device, d_lde_ptr, lde_elems) })
        } else {
            None
        };
        let nodes: Vec<Digest64> = raw_nodes.into_iter().map(raw_to_digest64).collect();
        let tree0 = MerkleTree::from_raw_nodes(num_leaves, cut, nodes, None);
        let root0 = tree0.root();

        Ok(CudaCommittedBaseOracle {
            d_cols,
            d_lde0,
            tree0,
            root0,
            num_cols: params.num_cols,
            log_n: params.log_n,
            log_inv_rate: params.initial_log_inv_rate,
        })
    }

    /// Commits Round-0 transparent base columns on GPU via bounded-VRAM column-panel +
    /// sub-coset streaming (`<= 16 GiB` VRAM even for 640 GiB LDEs), 100% bit-identical to CPU!
    pub fn commit_base_oracle_paneled(
        &self,
        params: &WhirParams,
        cols: &[Vec<Val>],
        panel_cols: usize,
        use_cut_tree: bool,
    ) -> Result<CudaCommittedBaseOracle, CudaError> {
        params.validate().expect("valid WhirParams");
        assert_eq!(cols.len(), params.num_cols);
        assert!(panel_cols >= 1);
        let n = 1usize << params.log_n;
        for col in cols {
            assert_eq!(col.len(), n);
        }
        let log_domain = params.log_domain_at_round(0);
        let log_leaves = params.log_leaves_at_round(0);
        let num_leaves = 1usize << log_leaves;
        let cut = if use_cut_tree {
            MerkleTree::default_cut_for(num_leaves)
        } else {
            0
        };
        let total_nodes = ((2 * num_leaves) >> cut) - 1;
        let cols_cm = pack_cols_canonical_cm(cols);
        let d_cols = GpuBuf::from_slice(self.device, &cols_cm)?;
        drop(cols_cm);

        let omega = two_adic_root(log_domain).as_canonical_u64();
        let mut raw_nodes = vec![RawDigest64::default(); total_nodes];
        check_cuda(
            unsafe {
                whir_cuda_commit_base_oracle_paneled(
                    self.device,
                    d_cols.as_ptr(),
                    params.num_cols as u32,
                    panel_cols as u32,
                    params.log_n as u32,
                    params.initial_log_inv_rate as u32,
                    params.folding_factor as u32,
                    cut as u32,
                    GOLDILOCKS_GENERATOR,
                    omega,
                    core::ptr::null(),
                    raw_nodes.as_mut_ptr(),
                )
            },
            "whir_cuda_commit_base_oracle_paneled",
        )?;
        let nodes: Vec<Digest64> = raw_nodes.into_iter().map(raw_to_digest64).collect();
        let tree0 = MerkleTree::from_raw_nodes(num_leaves, cut, nodes, None);
        let root0 = tree0.root();
        Ok(CudaCommittedBaseOracle {
            d_cols,
            d_lde0: None,
            tree0,
            root0,
            num_cols: params.num_cols,
            log_n: params.log_n,
            log_inv_rate: params.initial_log_inv_rate,
        })
    }

    /// Commits Round-0 MSB-blinded `C + 5` salted ZK columns on GPU using fresh OS CSPRNG
    /// randomness (`P0-1.2` + `P0-1.A`).
    pub fn commit_zk_oracle(
        &self,
        params: &WhirParams,
        cols: &[Vec<Val>],
        use_cut_tree: bool,
    ) -> Result<CudaCommittedZkOracle, CudaError> {
        self.commit_zk_oracle_seeded(params, cols, use_cut_tree, None)
    }

    /// Commits Round-0 MSB-blinded `C + 5` salted ZK columns on GPU using caller-supplied
    /// deterministic `zk_seed` when `Some(seed)` (closes `audit-w3-helium` P2-1!) or OS CSPRNG
    /// when `None`.
    pub fn commit_zk_oracle_seeded(
        &self,
        params: &WhirParams,
        cols: &[Vec<Val>],
        use_cut_tree: bool,
        zk_seed: Option<&[u8; 32]>,
    ) -> Result<CudaCommittedZkOracle, CudaError> {
        params.validate_zk().expect("valid ZK WhirParams");
        let ext_cols = build_zk_ext_cols(params, cols, zk_seed);
        let salt_seed0 = salt_seed_for_round(zk_seed, 0);
        self.commit_zk_oracle_from_ext_cols(
            params,
            ext_cols,
            salt_seed0,
            use_cut_tree,
            zk_seed.copied(),
        )
    }

    /// Commits Round-0 MSB-blinded `C + 5` salted ZK columns on GPU via column-panel streaming
    /// (`<= 16 GiB` VRAM even for 400 GiB `m = 22` ZK LDEs) with optional `zk_seed`.
    pub fn commit_zk_oracle_paneled_seeded(
        &self,
        params: &WhirParams,
        cols: &[Vec<Val>],
        panel_cols: usize,
        use_cut_tree: bool,
        zk_seed: Option<&[u8; 32]>,
    ) -> Result<CudaCommittedZkOracle, CudaError> {
        params.validate_zk().expect("valid ZK WhirParams");
        assert!(panel_cols >= 1);
        let ext_cols = build_zk_ext_cols(params, cols, zk_seed);
        let salt_seed0 = salt_seed_for_round(zk_seed, 0);
        let p_ext = params.zk_ext_params();
        let total_cols = params.num_cols + ZOOK_MASK_BASE_COLS;
        let log_domain = p_ext.log_domain_at_round(0);
        let log_leaves = p_ext.log_leaves_at_round(0);
        let num_leaves = 1usize << log_leaves;
        let cut = if use_cut_tree {
            MerkleTree::default_cut_for(num_leaves)
        } else {
            0
        };
        let total_nodes = ((2 * num_leaves) >> cut) - 1;
        let cols_cm = pack_cols_canonical_cm(&ext_cols);
        let d_ext_cols = GpuBuf::from_slice(self.device, &cols_cm)?;
        drop(cols_cm);

        let omega = two_adic_root(log_domain).as_canonical_u64();
        let mut raw_nodes = vec![RawDigest64::default(); total_nodes];
        check_cuda(
            unsafe {
                whir_cuda_commit_base_oracle_paneled(
                    self.device,
                    d_ext_cols.as_ptr(),
                    total_cols as u32,
                    panel_cols as u32,
                    p_ext.log_n as u32,
                    p_ext.initial_log_inv_rate as u32,
                    p_ext.folding_factor as u32,
                    cut as u32,
                    GOLDILOCKS_GENERATOR,
                    omega,
                    salt_seed0.as_ptr(),
                    raw_nodes.as_mut_ptr(),
                )
            },
            "whir_cuda_commit_base_oracle_paneled(zk)",
        )?;
        let nodes: Vec<Digest64> = raw_nodes.into_iter().map(raw_to_digest64).collect();
        let tree0 = MerkleTree::from_raw_nodes(num_leaves, cut, nodes, Some(salt_seed0));
        let root0 = tree0.root();
        Ok(CudaCommittedZkOracle {
            ext_cols,
            d_ext_cols,
            d_lde0: None,
            tree0,
            root0,
            log_n_ext: p_ext.log_n,
            log_inv_rate: p_ext.initial_log_inv_rate,
            zk_seed: zk_seed.copied(),
        })
    }

    /// Internal helper: commits pre-blinded `ext_cols` + explicit `salt_seed0` on GPU.
    pub(crate) fn commit_zk_oracle_from_ext_cols(
        &self,
        params: &WhirParams,
        ext_cols: Vec<Vec<Val>>,
        salt_seed0: [u8; 32],
        use_cut_tree: bool,
        zk_seed: Option<[u8; 32]>,
    ) -> Result<CudaCommittedZkOracle, CudaError> {
        params.validate_zk().expect("valid ZK WhirParams");
        let p_ext = params.zk_ext_params();
        let total_cols = params.num_cols + ZOOK_MASK_BASE_COLS;
        assert_eq!(ext_cols.len(), total_cols);
        let log_domain = p_ext.log_domain_at_round(0);
        let domain_len = 1usize << log_domain;
        let log_leaves = p_ext.log_leaves_at_round(0);
        let num_leaves = 1usize << log_leaves;
        let cut = if use_cut_tree {
            MerkleTree::default_cut_for(num_leaves)
        } else {
            0
        };
        let total_nodes = ((2 * num_leaves) >> cut) - 1;

        let cols_cm = pack_cols_canonical_cm(&ext_cols);
        let d_ext_cols = GpuBuf::from_slice(self.device, &cols_cm)?;
        drop(cols_cm);

        let lde_bytes = total_cols
            .saturating_mul(domain_len)
            .saturating_mul(VAL_BYTES);
        let (free_vram, _) = device_memory_info(self.device)?;
        let keep_resident = free_vram >= lde_bytes.saturating_add(RESIDENT_LDE_HEADROOM_BYTES);

        let omega = two_adic_root(log_domain).as_canonical_u64();
        let mut raw_nodes = vec![RawDigest64::default(); total_nodes];
        let mut d_lde_ptr: *mut u64 = null_mut();
        check_cuda(
            unsafe {
                whir_cuda_commit_base_oracle(
                    self.device,
                    d_ext_cols.as_ptr(),
                    total_cols as u32,
                    p_ext.log_n as u32,
                    p_ext.initial_log_inv_rate as u32,
                    p_ext.folding_factor as u32,
                    cut as u32,
                    GOLDILOCKS_GENERATOR,
                    omega,
                    salt_seed0.as_ptr(),
                    c_int::from(keep_resident),
                    &mut d_lde_ptr,
                    raw_nodes.as_mut_ptr(),
                )
            },
            "whir_cuda_commit_base_oracle(zk)",
        )?;

        let d_lde0 = if !d_lde_ptr.is_null() {
            let lde_elems = total_cols
                .checked_mul(domain_len)
                .expect("WHIR ZK base LDE element count overflow");
            Some(unsafe { GpuBuf::from_raw(self.device, d_lde_ptr, lde_elems) })
        } else {
            None
        };
        let nodes: Vec<Digest64> = raw_nodes.into_iter().map(raw_to_digest64).collect();
        let tree0 = MerkleTree::from_raw_nodes(num_leaves, cut, nodes, Some(salt_seed0));
        let root0 = tree0.root();

        Ok(CudaCommittedZkOracle {
            ext_cols,
            d_ext_cols,
            d_lde0,
            tree0,
            root0,
            log_n_ext: p_ext.log_n,
            log_inv_rate: p_ext.initial_log_inv_rate,
            zk_seed,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn gather_base_leaf_map(
        &self,
        d_cols: &GpuBuf<u64>,
        d_lde: Option<&GpuBuf<u64>>,
        num_cols: usize,
        log_n: usize,
        log_inv_rate: usize,
        k: usize,
        leaf_indices: &[usize],
    ) -> Result<BTreeMap<usize, Vec<u8>>, CudaError> {
        let idx_u64: Vec<u64> = leaf_indices.iter().map(|&i| i as u64).collect();
        let words_per_leaf = num_cols * (1usize << k);
        let mut out_words = vec![0u64; idx_u64.len() * words_per_leaf];
        let log_domain = log_n + log_inv_rate;
        if let Some(lde) = d_lde {
            let domain_len = 1usize << log_domain;
            check_cuda(
                unsafe {
                    whir_cuda_gather_base_leaves(
                        self.device,
                        lde.as_ptr(),
                        domain_len,
                        num_cols as u32,
                        k as u32,
                        idx_u64.as_ptr(),
                        idx_u64.len(),
                        out_words.as_mut_ptr(),
                    )
                },
                "whir_cuda_gather_base_leaves",
            )?;
        } else {
            let omega = two_adic_root(log_domain).as_canonical_u64();
            check_cuda(
                unsafe {
                    whir_cuda_gather_base_leaves_from_coeffs(
                        self.device,
                        d_cols.as_ptr(),
                        num_cols as u32,
                        log_n as u32,
                        log_inv_rate as u32,
                        k as u32,
                        GOLDILOCKS_GENERATOR,
                        omega,
                        idx_u64.as_ptr(),
                        idx_u64.len(),
                        out_words.as_mut_ptr(),
                    )
                },
                "whir_cuda_gather_base_leaves_from_coeffs",
            )?;
        }
        let mut map = BTreeMap::new();
        for (pos, &leaf_idx) in leaf_indices.iter().enumerate() {
            let slice = &out_words[pos * words_per_leaf..(pos + 1) * words_per_leaf];
            map.insert(leaf_idx, words_to_le_bytes(slice));
        }
        Ok(map)
    }

    fn gather_ext5_leaf_map(
        &self,
        oracle: &CudaExt5OracleData,
        k: usize,
        leaf_indices: &[usize],
    ) -> Result<BTreeMap<usize, Vec<u8>>, CudaError> {
        let idx_u64: Vec<u64> = leaf_indices.iter().map(|&i| i as u64).collect();
        let words_per_leaf = 5 * (1usize << k);
        let mut out_words = vec![0u64; idx_u64.len() * words_per_leaf];
        match oracle {
            CudaExt5OracleData::Resident { d_lde, domain_len } => {
                check_cuda(
                    unsafe {
                        whir_cuda_gather_ext5_leaves(
                            self.device,
                            d_lde.as_ptr(),
                            *domain_len,
                            k as u32,
                            idx_u64.as_ptr(),
                            idx_u64.len(),
                            out_words.as_mut_ptr(),
                        )
                    },
                    "whir_cuda_gather_ext5_leaves",
                )?;
            }
            CudaExt5OracleData::Streamed {
                d_cols5,
                log_m,
                log_inv_rate,
            } => {
                let log_domain = log_m + log_inv_rate;
                let omega = two_adic_root(log_domain).as_canonical_u64();
                check_cuda(
                    unsafe {
                        whir_cuda_gather_ext5_leaves_from_coeffs(
                            self.device,
                            d_cols5.as_ptr(),
                            *log_m as u32,
                            *log_inv_rate as u32,
                            k as u32,
                            GOLDILOCKS_GENERATOR,
                            omega,
                            idx_u64.as_ptr(),
                            idx_u64.len(),
                            out_words.as_mut_ptr(),
                        )
                    },
                    "whir_cuda_gather_ext5_leaves_from_coeffs",
                )?;
            }
        }
        let mut map = BTreeMap::new();
        for (pos, &leaf_idx) in leaf_indices.iter().enumerate() {
            let slice = &out_words[pos * words_per_leaf..(pos + 1) * words_per_leaf];
            map.insert(leaf_idx, words_to_le_bytes(slice));
        }
        Ok(map)
    }

    /// Runs `rounds` steps of degree-2 inner-product sumcheck on device-resident
    /// `(d_f, d_w)` using ping-pong scratch buffers `(d_f_tmp, d_w_tmp)`.
    #[allow(clippy::too_many_arguments)]
    fn prove_sumcheck_rounds_gpu(
        &self,
        d_f: &mut GpuBuf<RawExt5>,
        d_f_tmp: &mut GpuBuf<RawExt5>,
        d_w: &mut GpuBuf<RawExt5>,
        d_w_tmp: &mut GpuBuf<RawExt5>,
        cur_len: &mut usize,
        claim: &mut Ext5,
        rounds: usize,
        writer: &mut ProofWriter,
        ch: &mut WhirChallenger,
    ) -> Result<Vec<Ext5>, CudaError> {
        let mut alphas = Vec::with_capacity(rounds);
        let inv2 = inv_pow2_ext5(1);
        for _ in 0..rounds {
            let pairs = *cur_len / 2;
            let mut q012 = [RawExt5::default(); 3];
            check_cuda(
                unsafe {
                    whir_cuda_sumcheck_deg2_round(
                        self.device,
                        d_f.as_ptr(),
                        d_w.as_ptr(),
                        pairs,
                        q012.as_mut_ptr(),
                    )
                },
                "whir_cuda_sumcheck_deg2_round",
            )?;
            let q0 = raw_to_ext5(q012[0]);
            let q1 = raw_to_ext5(q012[1]);
            let q2 = raw_to_ext5(q012[2]);
            let c0 = q0;
            let c2 = (q0 + q2) * inv2 - q1;
            let c1 = *claim - (c0 + c0) - c2;
            debug_assert_eq!(c0 + c0 + c1 + c2, *claim, "GPU sumcheck claim invariant violated");

            writer.push_ext5(c0);
            writer.push_ext5(c2);
            observe_sumcheck_quad(ch, c0, c2);
            let alpha = ch.sample_ext5();
            *claim = eval_quad(c0, c1, c2, alpha);

            let raw_alpha = ext5_to_raw(alpha);
            check_cuda(
                unsafe {
                    whir_cuda_fold_pair_ext5_lsb(
                        self.device,
                        d_f.as_ptr(),
                        d_f_tmp.as_mut_ptr(),
                        d_w.as_ptr(),
                        d_w_tmp.as_mut_ptr(),
                        pairs,
                        &raw_alpha,
                    )
                },
                "whir_cuda_fold_pair_ext5_lsb",
            )?;
            core::mem::swap(d_f, d_f_tmp);
            core::mem::swap(d_w, d_w_tmp);
            *cur_len = pairs;
            alphas.push(alpha);
        }
        Ok(alphas)
    }

    fn build_eq_table_gpu(&self, point: &[Ext5]) -> Result<GpuBuf<RawExt5>, CudaError> {
        let raw_pt: Vec<RawExt5> = point.iter().copied().map(ext5_to_raw).collect();
        let n = 1usize << point.len();
        let mut d_w = GpuBuf::<RawExt5>::alloc(self.device, n)?;
        check_cuda(
            unsafe {
                whir_cuda_eq_table(
                    self.device,
                    raw_pt.as_ptr(),
                    point.len() as u32,
                    d_w.as_mut_ptr(),
                )
            },
            "whir_cuda_eq_table",
        )?;
        Ok(d_w)
    }

    fn horner_eval_batch_gpu(
        &self,
        d_f: &GpuBuf<RawExt5>,
        cur_len: usize,
        points: &[Ext5],
    ) -> Result<Vec<Ext5>, CudaError> {
        let raw_pts: Vec<RawExt5> = points.iter().copied().map(ext5_to_raw).collect();
        let mut raw_out = vec![RawExt5::default(); points.len()];
        check_cuda(
            unsafe {
                whir_cuda_horner_eval_batch(
                    self.device,
                    d_f.as_ptr(),
                    cur_len,
                    raw_pts.as_ptr(),
                    raw_pts.len(),
                    raw_out.as_mut_ptr(),
                )
            },
            "whir_cuda_horner_eval_batch",
        )?;
        Ok(raw_out.into_iter().map(raw_to_ext5).collect())
    }

    fn add_pow_weight_batch_gpu(
        &self,
        d_w: &mut GpuBuf<RawExt5>,
        cur_len: usize,
        coeffs: &[Ext5],
        points: &[Ext5],
    ) -> Result<(), CudaError> {
        assert_eq!(coeffs.len(), points.len());
        let raw_c: Vec<RawExt5> = coeffs.iter().copied().map(ext5_to_raw).collect();
        let raw_p: Vec<RawExt5> = points.iter().copied().map(ext5_to_raw).collect();
        check_cuda(
            unsafe {
                whir_cuda_add_pow_weight_batch(
                    self.device,
                    d_w.as_mut_ptr(),
                    cur_len,
                    raw_c.as_ptr(),
                    raw_p.as_ptr(),
                    raw_c.len(),
                )
            },
            "whir_cuda_add_pow_weight_batch",
        )
    }

    fn commit_ext5_oracle_gpu(
        &self,
        d_poly: &GpuBuf<RawExt5>,
        log_m: usize,
        log_inv_rate: usize,
        k: usize,
        use_cut_tree: bool,
        salt_seed: Option<[u8; 32]>,
    ) -> Result<(MerkleTree, CudaExt5OracleData), CudaError> {
        let log_domain = log_m + log_inv_rate;
        let domain_len = 1usize << log_domain;
        let log_leaves = log_domain - k;
        let num_leaves = 1usize << log_leaves;
        let cut = if use_cut_tree {
            MerkleTree::default_cut_for(num_leaves)
        } else {
            0
        };
        let total_nodes = ((2 * num_leaves) >> cut) - 1;
        let omega = two_adic_root(log_domain).as_canonical_u64();
        let mut raw_nodes = vec![RawDigest64::default(); total_nodes];
        let mut d_lde_ptr: *mut u64 = null_mut();
        let mut d_cols5_ptr: *mut u64 = null_mut();
        let salt_ptr = salt_seed.as_ref().map_or(core::ptr::null(), |s| s.as_ptr());

        let lde_bytes = 5usize
            .saturating_mul(domain_len)
            .saturating_mul(VAL_BYTES);
        let force_stream =
            std::env::var("WHIR_CUDA_FORCE_STREAM_EXT5").ok().as_deref() == Some("1");
        let (free_vram, _) = device_memory_info(self.device)?;
        let keep_resident = !force_stream
            && lde_bytes <= MAX_RESIDENT_EXT5_LDE_BYTES
            && free_vram >= lde_bytes.saturating_add(RESIDENT_LDE_HEADROOM_BYTES);

        check_cuda(
            unsafe {
                whir_cuda_commit_ext5_oracle(
                    self.device,
                    d_poly.as_ptr(),
                    log_m as u32,
                    log_inv_rate as u32,
                    k as u32,
                    cut as u32,
                    GOLDILOCKS_GENERATOR,
                    omega,
                    salt_ptr,
                    c_int::from(keep_resident),
                    &mut d_lde_ptr,
                    &mut d_cols5_ptr,
                    raw_nodes.as_mut_ptr(),
                )
            },
            "whir_cuda_commit_ext5_oracle",
        )?;

        let oracle_data = if !d_lde_ptr.is_null() {
            let d_lde = unsafe { GpuBuf::from_raw(self.device, d_lde_ptr, 5 * domain_len) };
            CudaExt5OracleData::Resident { d_lde, domain_len }
        } else {
            debug_assert!(!d_cols5_ptr.is_null());
            let d_cols5 = unsafe { GpuBuf::from_raw(self.device, d_cols5_ptr, 5 * (1usize << log_m)) };
            CudaExt5OracleData::Streamed {
                d_cols5,
                log_m,
                log_inv_rate,
            }
        };
        let nodes: Vec<Digest64> = raw_nodes.into_iter().map(raw_to_digest64).collect();
        let tree = MerkleTree::from_raw_nodes(num_leaves, cut, nodes, salt_seed);
        Ok((tree, oracle_data))
    }

    /// Generates a transparent `v7-whir-128` proof on GPU using a pre-committed
    /// [`CudaCommittedBaseOracle`], producing **100% bit-identical proof bytes**
    /// to [`crate::whir::prove_whir_precommitted`].
    pub fn prove_whir_precommitted(
        &self,
        params: &WhirParams,
        oracle: CudaCommittedBaseOracle,
        eval_point: &[Ext5],
        use_cut_tree: bool,
    ) -> Result<(Vec<u8>, Digest64, Vec<Ext5>, WhirProofStats), CudaError> {
        let t0 = std::time::Instant::now();
        params.validate().expect("valid WhirParams");
        assert_eq!(eval_point.len(), params.log_n);
        let n = 1usize << params.log_n;
        let k = params.folding_factor;
        let num_rounds = params.num_rounds();
        let root0 = oracle.root0;

        let mut d_w = self.build_eq_table_gpu(eval_point)?;
        let mut raw_targets = vec![RawExt5::default(); params.num_cols];
        check_cuda(
            unsafe {
                whir_cuda_inner_prod_base_cols(
                    self.device,
                    oracle.d_cols.as_ptr(),
                    d_w.as_ptr(),
                    n,
                    params.num_cols as u32,
                    0,
                    raw_targets.as_mut_ptr(),
                )
            },
            "whir_cuda_inner_prod_base_cols",
        )?;
        let targets: Vec<Ext5> = raw_targets.into_iter().map(raw_to_ext5).collect();

        let init_seed = build_whir_multi_init_seed(
            HEADER_TRANSPARENT,
            &params.init_seed_scalars(0),
            &params.queries,
            eval_point,
            &targets,
        );
        let mut ch = WhirChallenger::new(&init_seed);
        let mut writer = ProofWriter::new(HEADER_TRANSPARENT);

        writer.push_digest64(&root0);
        ch.observe_digest64(&root0);
        let gamma = ch.sample_ext5();

        let mut gamma_pows = Vec::with_capacity(params.num_cols);
        let mut gp = Ext5::ONE;
        for _ in 0..params.num_cols {
            gamma_pows.push(gp);
            gp *= gamma;
        }
        let mut claim = Ext5::ZERO;
        for (&gc, &tc) in gamma_pows.iter().zip(&targets) {
            claim += gc * tc;
        }

        let raw_gp: Vec<RawExt5> = gamma_pows.iter().copied().map(ext5_to_raw).collect();
        let mut d_f = GpuBuf::<RawExt5>::alloc(self.device, n)?;
        check_cuda(
            unsafe {
                whir_cuda_combine_base_cols_ext5(
                    self.device,
                    oracle.d_cols.as_ptr(),
                    raw_gp.as_ptr(),
                    n,
                    params.num_cols as u32,
                    0,
                    core::ptr::null(),
                    d_f.as_mut_ptr(),
                )
            },
            "whir_cuda_combine_base_cols_ext5",
        )?;

        let mut d_f_tmp = GpuBuf::<RawExt5>::alloc(self.device, n / 2)?;
        let mut d_w_tmp = GpuBuf::<RawExt5>::alloc(self.device, n / 2)?;
        let mut cur_len = n;
        let mut stats = WhirProofStats::default();

        let ood0_pts = ch.sample_ext5_vec(params.ood_samples);
        let ood0_vals = self.horner_eval_batch_gpu(&d_f, cur_len, &ood0_pts)?;
        for &yv in &ood0_vals {
            writer.push_ext5(yv);
            ch.observe_tagged_ext5(WhirDomain::Ood, yv);
        }
        let comb_rand = ch.sample_ext5();
        let mut cr_pow = comb_rand;
        let mut ood0_coeffs = Vec::with_capacity(ood0_pts.len());
        for &yv in &ood0_vals {
            ood0_coeffs.push(cr_pow);
            claim += cr_pow * yv;
            cr_pow *= comb_rand;
        }
        self.add_pow_weight_batch_gpu(&mut d_w, cur_len, &ood0_coeffs, &ood0_pts)?;

        let mut base_oracle = Some(oracle);
        let mut cur_ext_oracle: Option<CudaExt5OracleData> = None;
        let mut cur_tree = base_oracle.as_ref().unwrap().tree0.clone();

        for r in 0..num_rounds {
            let log_leaves = params.log_leaves_at_round(r);
            let log_domain = params.log_domain_at_round(r);

            let alphas = self.prove_sumcheck_rounds_gpu(
                &mut d_f,
                &mut d_f_tmp,
                &mut d_w,
                &mut d_w_tmp,
                &mut cur_len,
                &mut claim,
                k,
                &mut writer,
                &mut ch,
            )?;

            let is_final = r + 1 == num_rounds;
            let next_step = if !is_final {
                let next_m = params.vars_at_round(r + 1);
                let next_b = params.log_inv_rate_at_round(r + 1);
                let (next_tree, next_oracle) =
                    self.commit_ext5_oracle_gpu(&d_f, next_m, next_b, k, use_cut_tree, None)?;
                let next_root = next_tree.root();
                writer.push_digest64(&next_root);
                ch.observe_digest64(&next_root);
                let ood_pts = ch.sample_ext5_vec(params.ood_samples);
                let ood_vals = self.horner_eval_batch_gpu(&d_f, cur_len, &ood_pts)?;
                for &yv in &ood_vals {
                    writer.push_ext5(yv);
                    ch.observe_tagged_ext5(WhirDomain::Ood, yv);
                }
                Some((next_tree, next_oracle, ood_pts, ood_vals))
            } else {
                let raw_res = d_f.copy_to_vec(cur_len)?;
                let f_host: Vec<Ext5> = raw_res.into_iter().map(raw_to_ext5).collect();
                stats.residual_bytes = f_host.len() * EXT5_BYTES;
                writer.push_ext5_slice(&f_host);
                ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &f_host);
                None
            };

            if params.query_pow_bits > 0 {
                let nonce = ch.grind_pow_with(params.query_pow_bits, |st, bits| {
                    self.grind_pow(st, bits).expect("CUDA PoW grinding failed")
                });
                writer.push_val(nonce);
            }
            let queries = ch.sample_indices(log_leaves, params.queries[r]);
            let touched = cur_tree.touched_leaves(&queries);

            let leaf_map = if r == 0 {
                let bo = base_oracle.as_ref().unwrap();
                self.gather_base_leaf_map(
                    &bo.d_cols,
                    bo.d_lde0.as_ref(),
                    bo.num_cols,
                    bo.log_n,
                    bo.log_inv_rate,
                    k,
                    &touched,
                )?
            } else {
                let ext_oracle = cur_ext_oracle.as_ref().unwrap();
                self.gather_ext5_leaf_map(ext_oracle, k, &touched)?
            };

            let (opening_bytes, sib_count) = cur_tree.open_pruned(&queries, |idx, buf| {
                buf.extend_from_slice(&leaf_map[&idx]);
            });
            let leaf_unit = if r == 0 {
                params.num_cols * (1usize << k) * VAL_BYTES
            } else {
                (1usize << k) * EXT5_BYTES
            };
            let mut uniq = queries.clone();
            uniq.sort_unstable();
            uniq.dedup();
            stats.round_leaf_bytes.push(uniq.len() * leaf_unit);
            stats.round_salt_bytes.push(0);
            stats.round_sibling_count.push(sib_count);
            writer.push_opening(opening_bytes);

            let mut ys = Vec::with_capacity(queries.len());
            let mut folded_vals = Vec::with_capacity(queries.len());
            for &q in &queries {
                let x_base = coset_base_point(q, log_leaves, log_domain);
                let payload = &leaf_map[&q];
                let lane_vals = if r == 0 {
                    decode_and_combine_base_leaf(payload, params.num_cols, k, gamma).unwrap()
                } else {
                    decode_ext5_leaf(payload, k).unwrap()
                };
                let (fv, y) = fold_coset_ext5(lane_vals, x_base, &alphas);
                folded_vals.push(fv);
                ys.push(y);
            }

            if let Some((next_tree, next_oracle, ood_pts, ood_vals)) = next_step {
                let shift_rand = ch.sample_ext5();
                let mut sr_pow = shift_rand;
                let mut glue_coeffs = Vec::with_capacity(ood_pts.len() + ys.len());
                let mut glue_pts = Vec::with_capacity(ood_pts.len() + ys.len());
                for (&z, &yv) in ood_pts.iter().zip(&ood_vals) {
                    glue_coeffs.push(sr_pow);
                    glue_pts.push(z);
                    claim += sr_pow * yv;
                    sr_pow *= shift_rand;
                }
                for (&y, &fv) in ys.iter().zip(&folded_vals) {
                    glue_coeffs.push(sr_pow);
                    glue_pts.push(y);
                    claim += sr_pow * fv;
                    sr_pow *= shift_rand;
                }
                self.add_pow_weight_batch_gpu(&mut d_w, cur_len, &glue_coeffs, &glue_pts)?;
                base_oracle = None;
                cur_ext_oracle = Some(next_oracle);
                cur_tree = next_tree;
            } else {
                let check_vals = self.horner_eval_batch_gpu(&d_f, cur_len, &ys)?;
                for (qi, (&eval, &fv)) in check_vals.iter().zip(&folded_vals).enumerate() {
                    assert_eq!(eval, fv, "CUDA prover final query {qi} mismatch");
                }
            }
        }

        let _tail = self.prove_sumcheck_rounds_gpu(
            &mut d_f,
            &mut d_f_tmp,
            &mut d_w,
            &mut d_w_tmp,
            &mut cur_len,
            &mut claim,
            params.final_log_len,
            &mut writer,
            &mut ch,
        )?;

        stats.front_bytes = writer.front_len();
        stats.openings_bytes = writer.openings_bytes();
        let proof = writer.into_proof();
        stats.total_bytes = proof.len();
        stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
        Ok((proof, root0, targets, stats))
    }

    /// Generates a transparent `v7-whir-128` proof on GPU (commit + prove),
    /// bit-identical to [`crate::whir::prove_whir`].
    pub fn prove_whir(
        &self,
        params: &WhirParams,
        cols: &[Vec<Val>],
        eval_point: &[Ext5],
        use_cut_tree: bool,
    ) -> Result<(Vec<u8>, Digest64, Vec<Ext5>, WhirProofStats), CudaError> {
        let t0 = std::time::Instant::now();
        let oracle = self.commit_base_oracle(params, cols, use_cut_tree)?;
        let (proof, root0, targets, mut stats) =
            self.prove_whir_precommitted(params, oracle, eval_point, use_cut_tree)?;
        stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
        Ok((proof, root0, targets, stats))
    }

    /// Generates a hiding MSB-blinded `v7-whir-128-zk` proof on GPU over a pre-committed
    /// [`CudaCommittedZkOracle`], preserving strict ZOOK Fiat-Shamir ordering (`P0-1.1`),
    /// MSB witness blinding (`P0-1.2`), and optional Hop-4 `ExtraMaskOpening` (`P0-1.A`).
    #[allow(clippy::type_complexity)]
    pub fn prove_whir_zk_precommitted(
        &self,
        params: &WhirParams,
        oracle: CudaCommittedZkOracle,
        eval_point: &[Ext5],
        extra_mask: Option<ExtraMaskOpening<'_>>,
        use_cut_tree: bool,
    ) -> Result<(Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats), CudaError> {
        let t0 = std::time::Instant::now();
        params.validate_zk().expect("valid ZK WhirParams");
        assert_eq!(eval_point.len(), params.log_n);

        let p_ext = params.zk_ext_params();
        let n_ext = 1usize << p_ext.log_n;
        let k = p_ext.folding_factor;
        let num_rounds = p_ext.num_rounds();
        let root0 = oracle.root0;

        let msb_coord = match &extra_mask {
            Some(em) => em.msb_coord,
            None => Ext5::ZERO,
        };
        let mut ext_point = Vec::with_capacity(p_ext.log_n);
        ext_point.extend_from_slice(eval_point);
        ext_point.push(msb_coord);

        let mut d_w = self.build_eq_table_gpu(&ext_point)?;

        // Compute `targets[0..C]` and `mask_target` on GPU in one fused reduction.
        let mut raw_dots = vec![RawExt5::default(); params.num_cols + 1];
        check_cuda(
            unsafe {
                whir_cuda_inner_prod_base_cols(
                    self.device,
                    oracle.d_ext_cols.as_ptr(),
                    d_w.as_ptr(),
                    n_ext,
                    params.num_cols as u32,
                    1,
                    raw_dots.as_mut_ptr(),
                )
            },
            "whir_cuda_inner_prod_base_cols(zk)",
        )?;
        let targets: Vec<Ext5> = raw_dots[..params.num_cols]
            .iter()
            .copied()
            .map(raw_to_ext5)
            .collect();
        let mask_target = raw_to_ext5(raw_dots[params.num_cols]);

        let init_seed = build_whir_multi_init_seed(
            HEADER_ZK,
            &params.init_seed_scalars(ZK_LEAF_SALT_BYTES),
            &params.queries,
            eval_point,
            &targets,
        );
        let mut ch = WhirChallenger::new(&init_seed);
        let mut writer = ProofWriter::new(HEADER_ZK);

        // 1. Transmit & observe `root_0`.
        writer.push_digest64(&root0);
        ch.observe_digest64(&root0);

        // 2. STRICT ZOOK FIAT-SHAMIR ORDER (P0-1.1):
        //    Write & observe `mask_target` BEFORE squeezing `zook_rho` and `gamma`!
        writer.push_ext5(mask_target);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_target);

        if let Some(ref em) = extra_mask {
            assert_eq!(em.r_dots.len(), params.num_cols);
            ch.observe_tagged_ext5(WhirDomain::Sumcheck, em.msb_coord);
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, em.r_dots);
            ch.observe_tagged_ext5(WhirDomain::Sumcheck, em.mask_eval);
        }

        let zook_rho = ch.sample_ext5();
        let gamma = ch.sample_ext5();
        let beta_mask = if extra_mask.is_some() {
            ch.sample_ext5()
        } else {
            Ext5::ZERO
        };

        let mut gamma_pows = Vec::with_capacity(params.num_cols);
        let mut gp = Ext5::ONE;
        for _ in 0..params.num_cols {
            gamma_pows.push(gp);
            gp *= gamma;
        }

        let mut claim = zook_rho * mask_target;
        for (&gc, &tc) in gamma_pows.iter().zip(&targets) {
            claim += gc * tc;
        }
        if let Some(ref em) = extra_mask {
            let mut extra_claim = zook_rho * em.mask_eval;
            for (&gc, &rd) in gamma_pows.iter().zip(em.r_dots.iter()) {
                extra_claim += gc * rd;
            }
            claim += beta_mask * extra_claim;
            let raw_beta = ext5_to_raw(beta_mask);
            let raw_wt: Vec<RawExt5> = em.msb_weights.iter().copied().map(ext5_to_raw).collect();
            check_cuda(
                unsafe {
                    whir_cuda_add_msb_sparse_weight(
                        self.device,
                        d_w.as_mut_ptr(),
                        n_ext / 2,
                        &raw_beta,
                        raw_wt.as_ptr(),
                        raw_wt.len(),
                    )
                },
                "whir_cuda_add_msb_sparse_weight",
            )?;
        }

        // Virtual combined polynomial `h_ext = (Σ γ^c P_{c,ext}) + zook_rho * g_ext` on GPU.
        let raw_gp: Vec<RawExt5> = gamma_pows.iter().copied().map(ext5_to_raw).collect();
        let raw_rho = ext5_to_raw(zook_rho);
        let mut d_h = GpuBuf::<RawExt5>::alloc(self.device, n_ext)?;
        check_cuda(
            unsafe {
                whir_cuda_combine_base_cols_ext5(
                    self.device,
                    oracle.d_ext_cols.as_ptr(),
                    raw_gp.as_ptr(),
                    n_ext,
                    params.num_cols as u32,
                    1,
                    &raw_rho,
                    d_h.as_mut_ptr(),
                )
            },
            "whir_cuda_combine_base_cols_ext5(zk)",
        )?;

        // Drop host `ext_cols` early to minimize peak host RSS!
        let CudaCommittedZkOracle {
            ext_cols: _drop_host_ext_cols,
            d_ext_cols,
            d_lde0,
            tree0,
            root0: _,
            log_n_ext,
            log_inv_rate,
            zk_seed,
        } = oracle;
        drop(_drop_host_ext_cols);

        let mut d_h_tmp = GpuBuf::<RawExt5>::alloc(self.device, n_ext / 2)?;
        let mut d_w_tmp = GpuBuf::<RawExt5>::alloc(self.device, n_ext / 2)?;
        let mut cur_len = n_ext;
        let mut stats = WhirProofStats::default();

        // 3. Round-0 OOD samples on `h_ext`.
        let ood0_pts = ch.sample_ext5_vec(p_ext.ood_samples);
        let ood0_vals = self.horner_eval_batch_gpu(&d_h, cur_len, &ood0_pts)?;
        for &yv in &ood0_vals {
            writer.push_ext5(yv);
            ch.observe_tagged_ext5(WhirDomain::Ood, yv);
        }
        let comb_rand = ch.sample_ext5();
        let mut cr_pow = comb_rand;
        let mut ood0_coeffs = Vec::with_capacity(ood0_pts.len());
        for &yv in &ood0_vals {
            ood0_coeffs.push(cr_pow);
            claim += cr_pow * yv;
            cr_pow *= comb_rand;
        }
        self.add_pow_weight_batch_gpu(&mut d_w, cur_len, &ood0_coeffs, &ood0_pts)?;

        let mut r0_state = Some((d_ext_cols, d_lde0));
        let mut cur_ext_oracle: Option<CudaExt5OracleData> = None;
        let mut cur_tree = tree0;

        for r in 0..num_rounds {
            let log_leaves = p_ext.log_leaves_at_round(r);
            let log_domain = p_ext.log_domain_at_round(r);

            let alphas = self.prove_sumcheck_rounds_gpu(
                &mut d_h,
                &mut d_h_tmp,
                &mut d_w,
                &mut d_w_tmp,
                &mut cur_len,
                &mut claim,
                k,
                &mut writer,
                &mut ch,
            )?;

            let is_final = r + 1 == num_rounds;
            let next_step = if !is_final {
                let next_m = p_ext.vars_at_round(r + 1);
                let next_b = p_ext.log_inv_rate_at_round(r + 1);
                let salt_seed_r = salt_seed_for_round(zk_seed.as_ref(), r + 1);
                let (next_tree, next_oracle) = self.commit_ext5_oracle_gpu(
                    &d_h,
                    next_m,
                    next_b,
                    k,
                    use_cut_tree,
                    Some(salt_seed_r),
                )?;
                let next_root = next_tree.root();
                writer.push_digest64(&next_root);
                ch.observe_digest64(&next_root);
                let ood_pts = ch.sample_ext5_vec(p_ext.ood_samples);
                let ood_vals = self.horner_eval_batch_gpu(&d_h, cur_len, &ood_pts)?;
                for &yv in &ood_vals {
                    writer.push_ext5(yv);
                    ch.observe_tagged_ext5(WhirDomain::Ood, yv);
                }
                Some((next_tree, next_oracle, ood_pts, ood_vals))
            } else {
                let raw_res = d_h.copy_to_vec(cur_len)?;
                let h_host: Vec<Ext5> = raw_res.into_iter().map(raw_to_ext5).collect();
                stats.residual_bytes = h_host.len() * EXT5_BYTES;
                writer.push_ext5_slice(&h_host);
                ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &h_host);
                None
            };

            if p_ext.query_pow_bits > 0 {
                let nonce = ch.grind_pow_with(p_ext.query_pow_bits, |st, bits| {
                    self.grind_pow(st, bits).expect("CUDA PoW grinding failed")
                });
                writer.push_val(nonce);
            }
            let queries = ch.sample_indices(log_leaves, p_ext.queries[r]);
            let touched = cur_tree.touched_leaves(&queries);

            let leaf_map = if r == 0 {
                let (d_cols_r0, d_lde_r0) = r0_state.as_ref().unwrap();
                self.gather_base_leaf_map(
                    d_cols_r0,
                    d_lde_r0.as_ref(),
                    p_ext.num_cols + ZOOK_MASK_BASE_COLS,
                    log_n_ext,
                    log_inv_rate,
                    k,
                    &touched,
                )?
            } else {
                let ext_oracle = cur_ext_oracle.as_ref().unwrap();
                self.gather_ext5_leaf_map(ext_oracle, k, &touched)?
            };

            let (opening_bytes, sib_count) = cur_tree.open_pruned(&queries, |idx, buf| {
                buf.extend_from_slice(&leaf_map[&idx]);
            });
            let leaf_unit = if r == 0 {
                (p_ext.num_cols + ZOOK_MASK_BASE_COLS) * (1usize << k) * VAL_BYTES
            } else {
                (1usize << k) * EXT5_BYTES
            };
            let mut uniq = queries.clone();
            uniq.sort_unstable();
            uniq.dedup();
            stats.round_leaf_bytes.push(uniq.len() * leaf_unit);
            stats.round_salt_bytes.push(uniq.len() * ZK_LEAF_SALT_BYTES);
            stats.round_sibling_count.push(sib_count);
            writer.push_opening(opening_bytes);

            let mut ys = Vec::with_capacity(queries.len());
            let mut folded_vals = Vec::with_capacity(queries.len());
            for &q in &queries {
                let x_base = coset_base_point(q, log_leaves, log_domain);
                let payload = &leaf_map[&q];
                let lane_vals = if r == 0 {
                    decode_and_combine_zk_base_leaf(payload, p_ext.num_cols, k, gamma, zook_rho)
                        .unwrap()
                } else {
                    decode_ext5_leaf(payload, k).unwrap()
                };
                let (fv, y) = fold_coset_ext5(lane_vals, x_base, &alphas);
                folded_vals.push(fv);
                ys.push(y);
            }

            if let Some((next_tree, next_oracle, ood_pts, ood_vals)) = next_step {
                let shift_rand = ch.sample_ext5();
                let mut sr_pow = shift_rand;
                let mut glue_coeffs = Vec::with_capacity(ood_pts.len() + ys.len());
                let mut glue_pts = Vec::with_capacity(ood_pts.len() + ys.len());
                for (&z, &yv) in ood_pts.iter().zip(&ood_vals) {
                    glue_coeffs.push(sr_pow);
                    glue_pts.push(z);
                    claim += sr_pow * yv;
                    sr_pow *= shift_rand;
                }
                for (&y, &fv) in ys.iter().zip(&folded_vals) {
                    glue_coeffs.push(sr_pow);
                    glue_pts.push(y);
                    claim += sr_pow * fv;
                    sr_pow *= shift_rand;
                }
                self.add_pow_weight_batch_gpu(&mut d_w, cur_len, &glue_coeffs, &glue_pts)?;
                r0_state = None;
                cur_ext_oracle = Some(next_oracle);
                cur_tree = next_tree;
            } else {
                let check_vals = self.horner_eval_batch_gpu(&d_h, cur_len, &ys)?;
                for (qi, (&eval, &fv)) in check_vals.iter().zip(&folded_vals).enumerate() {
                    assert_eq!(eval, fv, "CUDA ZK prover final query {qi} mismatch");
                }
            }
        }

        let _tail = self.prove_sumcheck_rounds_gpu(
            &mut d_h,
            &mut d_h_tmp,
            &mut d_w,
            &mut d_w_tmp,
            &mut cur_len,
            &mut claim,
            p_ext.final_log_len,
            &mut writer,
            &mut ch,
        )?;

        stats.front_bytes = writer.front_len();
        stats.openings_bytes = writer.openings_bytes();
        let proof = writer.into_proof();
        stats.total_bytes = proof.len();
        stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
        Ok((proof, root0, targets, mask_target, stats))
    }

    /// Generates a hiding MSB-blinded `v7-whir-128-zk` proof on GPU (commit + prove).
    #[allow(clippy::type_complexity)]
    pub fn prove_whir_zk(
        &self,
        params: &WhirParams,
        cols: &[Vec<Val>],
        eval_point: &[Ext5],
        use_cut_tree: bool,
    ) -> Result<(Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats), CudaError> {
        self.prove_whir_zk_seeded(params, cols, eval_point, use_cut_tree, None)
    }

    /// Generates a hiding MSB-blinded `v7-whir-128-zk` proof on GPU using optional deterministic
    /// `zk_seed` (bit-identical to CPU `prove_whir_zk_seeded` for the same `Some(seed)`!).
    #[allow(clippy::type_complexity)]
    pub fn prove_whir_zk_seeded(
        &self,
        params: &WhirParams,
        cols: &[Vec<Val>],
        eval_point: &[Ext5],
        use_cut_tree: bool,
        zk_seed: Option<&[u8; 32]>,
    ) -> Result<(Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats), CudaError> {
        let t0 = std::time::Instant::now();
        let oracle = self.commit_zk_oracle_seeded(params, cols, use_cut_tree, zk_seed)?;
        let (proof, root0, targets, mask_target, mut stats) =
            self.prove_whir_zk_precommitted(params, oracle, eval_point, None, use_cut_tree)?;
        stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
        Ok((proof, root0, targets, mask_target, stats))
    }

    /// GPU-resident Hop-4 outer AIR sumcheck state (`[22][len]`: `eq_tau`, `eq_rlu`, `cols[0..20]`).
    #[allow(dead_code)]
    pub(crate) fn init_hop4_air_state(
        &self,
        tau: &[Ext5],
        r_lu: &[Ext5],
        cols: &[Vec<Val>],
    ) -> Result<CudaHop4AirState, CudaError> {
        assert_eq!(cols.len(), 20);
        let n = 1usize << tau.len();
        let mut d_vecs = GpuBuf::<RawExt5>::alloc(self.device, 22 * n)?;
        let d_vecs_tmp = GpuBuf::<RawExt5>::alloc(self.device, 22 * (n / 2))?;

        let raw_tau: Vec<RawExt5> = tau.iter().copied().map(ext5_to_raw).collect();
        let raw_rlu: Vec<RawExt5> = r_lu.iter().copied().map(ext5_to_raw).collect();
        check_cuda(
            unsafe {
                whir_cuda_eq_table(
                    self.device,
                    raw_tau.as_ptr(),
                    tau.len() as u32,
                    d_vecs.as_mut_ptr(),
                )
            },
            "whir_cuda_eq_table(tau)",
        )?;
        check_cuda(
            unsafe {
                whir_cuda_eq_table(
                    self.device,
                    raw_rlu.as_ptr(),
                    r_lu.len() as u32,
                    d_vecs.as_mut_ptr().add(n),
                )
            },
            "whir_cuda_eq_table(r_lu)",
        )?;

        let cols_cm = pack_cols_canonical_cm(cols);
        let d_base = GpuBuf::from_slice(self.device, &cols_cm)?;
        drop(cols_cm);
        check_cuda(
            unsafe {
                whir_cuda_expand_base_cols_to_ext5(
                    self.device,
                    d_base.as_ptr(),
                    d_vecs.as_mut_ptr().add(2 * n),
                    n,
                    20,
                )
            },
            "whir_cuda_expand_base_cols_to_ext5",
        )?;

        Ok(CudaHop4AirState {
            device: self.device,
            d_vecs,
            d_vecs_tmp,
            cur_len: n,
        })
    }

    /// GPU-resident Hop-4 GKR layer sumcheck state (`[5][len]`: `eq_l, e_num, o_num, e_den, o_den`).
    #[allow(dead_code)]
    pub(crate) fn init_hop4_gkr_state(
        &self,
        r_cur: &[Ext5],
        e_num: &[Ext5],
        o_num: &[Ext5],
        e_den: &[Ext5],
        o_den: &[Ext5],
    ) -> Result<CudaHop4GkrState, CudaError> {
        let len = e_num.len();
        assert_eq!(len, 1usize << r_cur.len());
        let mut d_vecs = GpuBuf::<RawExt5>::alloc(self.device, 5 * len)?;
        let d_vecs_tmp = GpuBuf::<RawExt5>::alloc(self.device, 5 * (len / 2))?;

        let raw_r: Vec<RawExt5> = r_cur.iter().copied().map(ext5_to_raw).collect();
        check_cuda(
            unsafe {
                whir_cuda_eq_table(
                    self.device,
                    raw_r.as_ptr(),
                    r_cur.len() as u32,
                    d_vecs.as_mut_ptr(),
                )
            },
            "whir_cuda_eq_table(gkr)",
        )?;

        let upload_vec = |dst: &mut GpuBuf<RawExt5>, slot: usize, src: &[Ext5]| -> Result<(), CudaError> {
            let raw: Vec<RawExt5> = src.par_iter().copied().map(ext5_to_raw).collect();
            dst.copy_from_slice_at(slot * len, &raw)
        };
        upload_vec(&mut d_vecs, 1, e_num)?;
        upload_vec(&mut d_vecs, 2, o_num)?;
        upload_vec(&mut d_vecs, 3, e_den)?;
        upload_vec(&mut d_vecs, 4, o_den)?;

        Ok(CudaHop4GkrState {
            device: self.device,
            d_vecs,
            d_vecs_tmp,
            cur_len: len,
        })
    }

    /// GPU-resident Option D2 `4`-ary GKR layer sumcheck state (`[9][len]`: `eq_l`, `cn[0..4]`, `cd[0..4]`).
    pub(crate) fn init_gkr_4ary_state(
        &self,
        r_cur: &[Ext5],
        cn: &[Vec<Ext5>; 4],
        cd: &[Vec<Ext5>; 4],
    ) -> Result<CudaGkr4AryState, CudaError> {
        let len = cn[0].len();
        assert_eq!(len, 1usize << r_cur.len());
        let mut d_vecs = GpuBuf::<RawExt5>::alloc(self.device, 9 * len)?;

        let raw_r: Vec<RawExt5> = r_cur.iter().copied().map(ext5_to_raw).collect();
        check_cuda(
            unsafe {
                whir_cuda_eq_table(
                    self.device,
                    raw_r.as_ptr(),
                    r_cur.len() as u32,
                    d_vecs.as_mut_ptr(),
                )
            },
            "whir_cuda_eq_table(gkr_4ary)",
        )?;

        // Allocate `d_vecs_tmp` AFTER `whir_cuda_eq_table` releases its transient
        // device scratch buffer so peak VRAM stays ~5.1 GiB lower on `m = 27`
        // (especially in single-process `Hop 2.5 -> Hop 3` pipelines).
        let d_vecs_tmp = GpuBuf::<RawExt5>::alloc(self.device, 9 * (len / 2))?;

        for (c, (n_col, d_col)) in cn.iter().zip(cd.iter()).enumerate() {
            let raw_n: Vec<RawExt5> = n_col.par_iter().copied().map(ext5_to_raw).collect();
            d_vecs.copy_from_slice_at((1 + c) * len, &raw_n)?;
            let raw_d: Vec<RawExt5> = d_col.par_iter().copied().map(ext5_to_raw).collect();
            d_vecs.copy_from_slice_at((5 + c) * len, &raw_d)?;
        }

        Ok(CudaGkr4AryState {
            device: self.device,
            d_vecs,
            d_vecs_tmp,
            cur_len: len,
        })
    }

    /// Computes `[R̃_0(z_lo), ..., R̃_{C-1}(z_lo)]` on GPU for Hop-4 ZK MSB blinding round `j = m`.
    #[allow(dead_code)]
    pub(crate) fn compute_hop4_zk_rand_evals(
        &self,
        ext_cols: &[Vec<Val>],
        z_lo: &[Ext5],
    ) -> Result<[Ext5; 20], CudaError> {
        let n = 1usize << z_lo.len();
        let d_eq = self.build_eq_table_gpu(z_lo)?;
        let mut hi_cm = vec![0u64; 20 * n];
        hi_cm
            .par_chunks_mut(n)
            .enumerate()
            .for_each(|(c, dst)| {
                for (d, &v) in dst.iter_mut().zip(ext_cols[c][n..2 * n].iter()) {
                    *d = v.as_canonical_u64();
                }
            });
        let d_hi = GpuBuf::from_slice(self.device, &hi_cm)?;
        drop(hi_cm);
        let mut raw_out = [RawExt5::default(); 20];
        check_cuda(
            unsafe {
                whir_cuda_inner_prod_base_cols(
                    self.device,
                    d_hi.as_ptr(),
                    d_eq.as_ptr(),
                    n,
                    20,
                    0,
                    raw_out.as_mut_ptr(),
                )
            },
            "whir_cuda_inner_prod_base_cols(hop4_r_evals)",
        )?;
        Ok(core::array::from_fn(|c| raw_to_ext5(raw_out[c])))
    }
}

/// Device-resident Hop-4 outer AIR sumcheck vectors (`[22][cur_len]`).
#[allow(dead_code)]
pub(crate) struct CudaHop4AirState {
    device: i32,
    d_vecs: GpuBuf<RawExt5>,
    d_vecs_tmp: GpuBuf<RawExt5>,
    cur_len: usize,
}

#[allow(dead_code)]
impl CudaHop4AirState {
    pub(crate) fn eval_round(
        &self,
        zeta: Ext5,
        alpha_lu: Ext5,
        lam_num: Ext5,
        lam_den: Ext5,
        lu_scale: Ext5,
    ) -> Result<[Ext5; 4], CudaError> {
        let pairs = self.cur_len / 2;
        let raw_zeta = ext5_to_raw(zeta);
        let raw_alu = ext5_to_raw(alpha_lu);
        let raw_ln = ext5_to_raw(lam_num);
        let raw_ld = ext5_to_raw(lam_den);
        let raw_sc = ext5_to_raw(lu_scale);
        let mut raw_out = [RawExt5::default(); 4];
        check_cuda(
            unsafe {
                whir_cuda_air_outer_round(
                    self.device,
                    self.d_vecs.as_ptr(),
                    pairs,
                    &raw_zeta,
                    &raw_alu,
                    &raw_ln,
                    &raw_ld,
                    &raw_sc,
                    raw_out.as_mut_ptr(),
                )
            },
            "whir_cuda_air_outer_round",
        )?;
        Ok(core::array::from_fn(|t| raw_to_ext5(raw_out[t])))
    }

    pub(crate) fn fold_lsb(&mut self, alpha: Ext5) -> Result<(), CudaError> {
        let half = self.cur_len / 2;
        let raw_a = ext5_to_raw(alpha);
        check_cuda(
            unsafe {
                whir_cuda_fold_many_ext5_lsb(
                    self.device,
                    self.d_vecs.as_ptr(),
                    self.d_vecs_tmp.as_mut_ptr(),
                    half,
                    22,
                    &raw_a,
                )
            },
            "whir_cuda_fold_many_ext5_lsb(air)",
        )?;
        core::mem::swap(&mut self.d_vecs, &mut self.d_vecs_tmp);
        self.cur_len = half;
        Ok(())
    }

    /// Reads the final folded scalars `(eq_tau, eq_rlu, col_evals[0..20])` once `cur_len == 1`.
    pub(crate) fn finish_scalars(&self) -> Result<(Ext5, Ext5, [Ext5; 20]), CudaError> {
        assert_eq!(self.cur_len, 1);
        let raw = self.d_vecs.copy_to_vec(22)?;
        let eq_tau_z = raw_to_ext5(raw[0]);
        let eq_rlu_z = raw_to_ext5(raw[1]);
        let col_evals = core::array::from_fn(|c| raw_to_ext5(raw[2 + c]));
        Ok((eq_tau_z, eq_rlu_z, col_evals))
    }
}

/// Device-resident Hop-4 GKR layer sumcheck vectors (`[5][cur_len]`).
#[allow(dead_code)]
pub(crate) struct CudaHop4GkrState {
    device: i32,
    d_vecs: GpuBuf<RawExt5>,
    d_vecs_tmp: GpuBuf<RawExt5>,
    cur_len: usize,
}

#[allow(dead_code)]
impl CudaHop4GkrState {
    pub(crate) fn eval_round(&self, lam_l: Ext5) -> Result<[Ext5; 4], CudaError> {
        let pairs = self.cur_len / 2;
        let raw_lam = ext5_to_raw(lam_l);
        let mut raw_out = [RawExt5::default(); 4];
        check_cuda(
            unsafe {
                whir_cuda_gkr_layer_round(
                    self.device,
                    self.d_vecs.as_ptr(),
                    pairs,
                    &raw_lam,
                    raw_out.as_mut_ptr(),
                )
            },
            "whir_cuda_gkr_layer_round",
        )?;
        Ok(core::array::from_fn(|t| raw_to_ext5(raw_out[t])))
    }

    pub(crate) fn fold_lsb(&mut self, alpha: Ext5) -> Result<(), CudaError> {
        let half = self.cur_len / 2;
        let raw_a = ext5_to_raw(alpha);
        check_cuda(
            unsafe {
                whir_cuda_fold_many_ext5_lsb(
                    self.device,
                    self.d_vecs.as_ptr(),
                    self.d_vecs_tmp.as_mut_ptr(),
                    half,
                    5,
                    &raw_a,
                )
            },
            "whir_cuda_fold_many_ext5_lsb(gkr)",
        )?;
        core::mem::swap(&mut self.d_vecs, &mut self.d_vecs_tmp);
        self.cur_len = half;
        Ok(())
    }

    /// Reads the final folded scalars `(eq_val, n0, n1, d0, d1)` once `cur_len == 1`.
    pub(crate) fn finish_scalars(&self) -> Result<(Ext5, Ext5, Ext5, Ext5, Ext5), CudaError> {
        assert_eq!(self.cur_len, 1);
        let raw = self.d_vecs.copy_to_vec(5)?;
        Ok((
            raw_to_ext5(raw[0]),
            raw_to_ext5(raw[1]),
            raw_to_ext5(raw[2]),
            raw_to_ext5(raw[3]),
            raw_to_ext5(raw[4]),
        ))
    }
}

/// Device-resident Option D2 `4`-ary GKR layer sumcheck vectors (`[9][cur_len]`).
pub(crate) struct CudaGkr4AryState {
    device: i32,
    d_vecs: GpuBuf<RawExt5>,
    d_vecs_tmp: GpuBuf<RawExt5>,
    cur_len: usize,
}

impl CudaGkr4AryState {
    pub(crate) fn eval_round(&self, lam: Ext5) -> Result<[Ext5; 6], CudaError> {
        let pairs = self.cur_len / 2;
        let raw_lam = ext5_to_raw(lam);
        let mut raw_out = [RawExt5::default(); 6];
        check_cuda(
            unsafe {
                whir_cuda_gkr_4ary_round(
                    self.device,
                    self.d_vecs.as_ptr(),
                    pairs,
                    &raw_lam,
                    raw_out.as_mut_ptr(),
                )
            },
            "whir_cuda_gkr_4ary_round",
        )?;
        Ok(core::array::from_fn(|t| raw_to_ext5(raw_out[t])))
    }

    pub(crate) fn fold_lsb(&mut self, alpha: Ext5) -> Result<(), CudaError> {
        let half = self.cur_len / 2;
        let raw_a = ext5_to_raw(alpha);
        check_cuda(
            unsafe {
                whir_cuda_fold_many_ext5_lsb(
                    self.device,
                    self.d_vecs.as_ptr(),
                    self.d_vecs_tmp.as_mut_ptr(),
                    half,
                    9,
                    &raw_a,
                )
            },
            "whir_cuda_fold_many_ext5_lsb(gkr_4ary)",
        )?;
        core::mem::swap(&mut self.d_vecs, &mut self.d_vecs_tmp);
        self.cur_len = half;
        Ok(())
    }

    /// Reads the final folded scalars `(eq_val, cn[0..4], cd[0..4])` once `cur_len == 1`.
    pub(crate) fn finish_scalars(&self) -> Result<(Ext5, [Ext5; 4], [Ext5; 4]), CudaError> {
        assert_eq!(self.cur_len, 1);
        let raw = self.d_vecs.copy_to_vec(9)?;
        let eq_v = raw_to_ext5(raw[0]);
        let cn = core::array::from_fn(|c| raw_to_ext5(raw[1 + c]));
        let cd = core::array::from_fn(|c| raw_to_ext5(raw[5 + c]));
        Ok((eq_v, cn, cd))
    }
}

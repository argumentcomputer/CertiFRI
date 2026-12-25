//! CUDA Protocol `v7` (`F9 00`) two-adic FRI PCS and [`ProofConfig`] over
//! `Goldilocks^5 = Fp[X] / (X^5 - 3)` and RFC 7693 `BLAKE2b-512`.
//!
//! Preserves 100% bit-identical proof bytes with CPU
//! [`crate::p3_adapter::domain_blake2b::GoldilocksBlake2b512V7Config`] while
//! executing coset LDEs (`sppark`), `64 B`-digest `BLAKE2b-512` Merkle trees,
//! `Fp^5` barycentric OOD interpolation, tensor-batched opening reductions,
//! multi-arity `Fp^5` FRI folding, and `Fp^5` quotient evaluation on CUDA under
//! [`super::DeviceMemoryReservation`] & bounded pinned-host-window admission.

use core::ffi::c_void;
use core::iter;
use core::marker::PhantomData;
use core::ptr::NonNull;
use std::borrow::Cow;
use std::path::{Path, PathBuf};

use itertools::Itertools;
use p3_challenger::{CanObserve, FieldChallenger, GrindingChallenger};
use p3_commit::{Mmcs, OpenedValues, Pcs, PeriodicLdeTable, PolynomialSpace};
use p3_dft::{Radix2DFTSmallBatch, TwoAdicSubgroupDft};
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
use p3_goldilocks::Goldilocks;
use p3_matrix::bitrev::{BitReversedMatrixView, BitReversibleMatrix};
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixCow};
use p3_matrix::interpolation::{Interpolate, compute_adjusted_weights};
use p3_matrix::{Dimensions, Matrix};
use p3_maybe_rayon::prelude::*;
use p3_merkle_tree::MerkleTreeError;
use p3_util::linear_map::LinearMap;
use p3_util::{log2_strict_usize, reverse_slice_index_bits};

use super::pcs::bit_reversed_coset;
use super::v7_mmcs::{CudaV7ChallengeMmcs, CudaV7FriMmcs, CudaV7Mmcs, CudaV7MmcsData};
use super::v7_plan::{
    BLAKE2B_IV, V7_DEFAULT_HOST_WINDOW_BYTES, V7_DIGEST_WORDS, V7_EXT5_DEGREE, V7CommitPlacement,
    V7CudaDomain, V7FriWorkspacePlan, V7HostWindowPlan, V7InterpolationTask, V7MemoryPlan,
    V7ReductionTask,
};
use super::{
    CudaCosetSelectors, CudaDft, CudaLde, check_cuda, configured_device, encode_quotient_plan,
    quotient_graph_supported, raw_u64,
};
use crate::config::{BatchRowBudget, ProofConfig, ProtocolVersion, TranscriptMode};
use crate::graph::ConstraintGraph;
use crate::p3_adapter::cap::{CapValidatingMmcs, validate_fri_commitment_caps};
use crate::p3_adapter::domain::DomainMappedPcs;
use crate::p3_adapter::domain_blake2b::{
    Blake2b512V7Challenger, Blake2bDomain, Commitment64, Digest64, V7_EP1_COMMIT_PARAMS,
    V7_EP1_FRI_PARAMS, V7_INNER_COMMIT_PARAMS, V7_INNER_FRI_PARAMS, V7_INNER_LB4_COMMIT_PARAMS,
    V7_INNER_LB4_FRI_PARAMS,
};
use crate::p3_adapter::fri_batching::{
    FriBatching, FriBatchingSchedule, pack_ext_weights, verify_fri_with_batching,
};
use crate::p3_adapter::pcs::FriPcs;
use crate::p3_adapter::spill::{SpilledMatrix, compute_inverse_denominators_from_dims};
use crate::traits::{ExtensionModulus, ExtensionOf};
use crate::types::{CommitmentParameters, ExtVal5, FriParameters, Val};

unsafe extern "C" {
    fn multi_stark_cuda_v7_ext5_ops(
        device_id: i32,
        sums: *mut u64,
        diffs: *mut u64,
        prods: *mut u64,
        squares: *mut u64,
        invs: *mut u64,
        left: *const u64,
        right: *const u64,
        len: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_blake2b512_hash_rows(
        device_id: i32,
        digests: *mut u64,
        messages: *const u8,
        message_bytes: usize,
        message_count: usize,
        domain_id: u32,
    ) -> i32;

    fn multi_stark_cuda_v7_derive_zk_salts(
        device_id: i32,
        out_salts: *mut u64,
        salt_seed: *const u8,
        height: u64,
        start_row: u64,
        count: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_reduced_create(
        device_id: i32,
        handle: *mut *mut c_void,
        height: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_reduced_add_host(
        device_id: i32,
        handle: *mut c_void,
        values: *const u64,
        height: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_reduced_copy(
        device_id: i32,
        handle: *const c_void,
        output: *mut u64,
    ) -> i32;

    fn multi_stark_cuda_v7_reduced_into_lde(
        device_id: i32,
        output_lde_handle: *mut *mut c_void,
        reduced_handle: *mut c_void,
    ) -> i32;

    fn multi_stark_cuda_v7_reduced_destroy(device_id: i32, handle: *mut c_void) -> i32;

    fn multi_stark_cuda_v7_fri_workspace_create(
        device_id: i32,
        handle: *mut *mut c_void,
        points: *const u64,
        counts: *const usize,
        point_count: usize,
        coset: *const u64,
        coset_count: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_fri_interpolate_batch(
        device_id: i32,
        handle: *mut c_void,
        output: *mut u64,
        output_count: usize,
        tasks: *const V7InterpolationTask,
        task_count: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_fri_reduce_batch(
        device_id: i32,
        handle: *mut c_void,
        tasks: *const V7ReductionTask,
        task_count: usize,
        col_weights: *const u64,
        weight_count: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_fri_chunk_interp_begin(
        device_id: i32,
        handle: *mut c_void,
        output_count: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_fri_chunk_interp_add(
        device_id: i32,
        handle: *mut c_void,
        host_chunk: *const u64,
        width: usize,
        row_start: usize,
        row_count: usize,
        inv_offsets: *const usize,
        num_points: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_fri_chunk_interp_finish(
        device_id: i32,
        handle: *mut c_void,
        host_out: *mut u64,
        width: usize,
        scales: *const u64,
        num_points: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_fri_reduce_chunk(
        device_id: i32,
        handle: *mut c_void,
        reduced_handle: *mut c_void,
        host_chunk: *const u64,
        width: usize,
        row_start: usize,
        row_count: usize,
        inv_offsets: *const usize,
        reduced_ys: *const u64,
        open_weights: *const u64,
        num_points: usize,
        col_weights: *const u64,
        weight_count: usize,
        upload_weights: bool,
    ) -> i32;

    fn multi_stark_cuda_v7_fri_workspace_destroy(device_id: i32, handle: *mut c_void) -> i32;

    fn multi_stark_cuda_v7_fri_fold_resident(
        device_id: i32,
        output_lde_handle: *mut *mut c_void,
        input_lde_handle: *const c_void,
        next_reduced_handle: *const c_void,
        betas: *const u64,
        log_arity: usize,
        beta_power: *const u64,
        g_inv: u64,
    ) -> i32;

    fn multi_stark_cuda_v7_quotient_values(
        device_id: i32,
        output: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        preprocessed_handle: *const c_void,
        main_handle: *const c_void,
        stage2_handle: *const c_void,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        quotient_size: usize,
        next_step: usize,
    ) -> i32;

    fn multi_stark_cuda_has_device(device_id: i32) -> i32;

    fn multi_stark_cuda_v7_blake2b_grind(
        device_id: i32,
        absorb_mid_h: *const u64,
        absorb_tail_words: *const u64,
        absorb_tail_len: u32,
        absorb_t_lo: u64,
        absorb_t_hi: u64,
        squeeze_domain_id: u32,
        next_round_id: u64,
        base: u64,
        count: u64,
        mask: u64,
        found_witness: *mut u64,
    ) -> i32;
}

const BLAKE2B_SIGMA: [[usize; 16]; 12] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
];

#[inline]
fn b2b_g(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
    v[d] = (v[d] ^ v[a]).rotate_right(32);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(24);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(63);
}

fn blake2b512_compress_non_final(h: &mut [u64; 8], block: &[u8; 128], t_lo: u64, t_hi: u64) {
    let m: [u64; 16] = core::array::from_fn(|i| {
        u64::from_le_bytes(block[8 * i..8 * (i + 1)].try_into().unwrap())
    });
    let mut v = [
        h[0],
        h[1],
        h[2],
        h[3],
        h[4],
        h[5],
        h[6],
        h[7],
        BLAKE2B_IV[0],
        BLAKE2B_IV[1],
        BLAKE2B_IV[2],
        BLAKE2B_IV[3],
        BLAKE2B_IV[4] ^ t_lo,
        BLAKE2B_IV[5] ^ t_hi,
        BLAKE2B_IV[6],
        BLAKE2B_IV[7],
    ];
    for s in BLAKE2B_SIGMA {
        b2b_g(&mut v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
        b2b_g(&mut v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
        b2b_g(&mut v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
        b2b_g(&mut v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
        b2b_g(&mut v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
        b2b_g(&mut v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        b2b_g(&mut v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
        b2b_g(&mut v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
    for i in 0..8 {
        h[i] ^= v[i] ^ v[i + 8];
    }
}

/// Searches `[0, order)` on `device_id` for the smallest Protocol `v7`/`v7-zk`
/// `BLAKE2b-512` proof-of-work witness matching `bits` trailing zero bits in
/// the first squeezed `u64` word, returning `None` if no CUDA device is
/// available or the kernel returns an error.
#[must_use]
pub fn v7_blake2b_grind_gpu(
    device_id: i32,
    absorb_domain: Blake2bDomain,
    squeeze_domain: Blake2bDomain,
    next_round_id: u64,
    state: &[u8; 64],
    absorb_buf: &[u8],
    bits: usize,
    order: u64,
) -> Option<u64> {
    if unsafe { multi_stark_cuda_has_device(device_id) } == 0 {
        return None;
    }
    let mut prefix = Vec::with_capacity(8 + 64 + absorb_buf.len());
    prefix.extend_from_slice(&next_round_id.to_le_bytes());
    prefix.extend_from_slice(state);
    prefix.extend_from_slice(absorb_buf);

    let mut mid_h = V7CudaDomain::from_blake2b(absorb_domain).init_state_words();
    let full_blocks = prefix.len() / 128;
    let mut t_lo = 0u64;
    let mut t_hi = 0u64;
    for blk_idx in 0..full_blocks {
        let block: &[u8; 128] = prefix[blk_idx * 128..(blk_idx + 1) * 128]
            .try_into()
            .unwrap();
        let (next_lo, carry) = t_lo.overflowing_add(128);
        t_lo = next_lo;
        if carry {
            t_hi = t_hi.wrapping_add(1);
        }
        blake2b512_compress_non_final(&mut mid_h, block, t_lo, t_hi);
    }
    let tail = &prefix[full_blocks * 128..];
    let mut tail_bytes = [0u8; 128];
    tail_bytes[..tail.len()].copy_from_slice(tail);
    let tail_words: [u64; 16] = core::array::from_fn(|i| {
        u64::from_le_bytes(tail_bytes[8 * i..8 * (i + 1)].try_into().unwrap())
    });
    let tail_len = u32::try_from(tail.len()).ok()?;
    let squeeze_dom_id = V7CudaDomain::from_blake2b(squeeze_domain).id();

    let mask = (1u64 << bits) - 1;
    let window_shift = bits.saturating_add(2).clamp(22, 27);
    let window = 1u64 << window_shift;
    let mut base = 0u64;
    while base < order {
        let count = order.saturating_sub(base).min(window);
        let mut found = u64::MAX;
        // SAFETY: all slices and `found` are live for the synchronous FFI call.
        let status = unsafe {
            multi_stark_cuda_v7_blake2b_grind(
                device_id,
                mid_h.as_ptr(),
                tail_words.as_ptr(),
                tail_len,
                t_lo,
                t_hi,
                squeeze_dom_id,
                next_round_id,
                base,
                count,
                mask,
                &mut found,
            )
        };
        if status != 0 {
            return None;
        }
        if found != u64::MAX {
            return Some(found);
        }
        base = base.saturating_add(count);
    }
    None
}

/// Searches `[0, order)` on the configured CUDA device for the smallest
/// Protocol `v7`/`v7-zk` `BLAKE2b-512` proof-of-work witness.
pub(crate) fn try_v7_blake2b_grind(
    absorb_domain: Blake2bDomain,
    squeeze_domain: Blake2bDomain,
    next_round_id: u64,
    state: &[u8; 64],
    absorb_buf: &[u8],
    bits: usize,
    order: u64,
) -> Option<u64> {
    v7_blake2b_grind_gpu(
        configured_device(),
        absorb_domain,
        squeeze_domain,
        next_round_id,
        state,
        absorb_buf,
        bits,
        order,
    )
}

#[inline]
pub(crate) fn ext5_to_u64(value: ExtVal5) -> [u64; 5] {
    let s = <ExtVal5 as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&value);
    [
        s[0].as_canonical_u64(),
        s[1].as_canonical_u64(),
        s[2].as_canonical_u64(),
        s[3].as_canonical_u64(),
        s[4].as_canonical_u64(),
    ]
}

#[inline]
pub(crate) fn ext5_from_u64(words: &[u64]) -> ExtVal5 {
    assert_eq!(words.len(), 5);
    let vals = [
        Val::new(words[0]),
        Val::new(words[1]),
        Val::new(words[2]),
        Val::new(words[3]),
        Val::new(words[4]),
    ];
    ExtVal5::from_basis_coefficients_slice(&vals).expect("ExtVal5 coordinates")
}

#[inline]
pub(crate) fn ext5_from_goldilocks(vals: &[Goldilocks]) -> ExtVal5 {
    assert_eq!(vals.len(), 5);
    ExtVal5::from_basis_coefficients_slice(vals).expect("ExtVal5 coordinates")
}

/// GPU primitive check for `Fp^5` (`X^5 - 3`) field ops (`add, sub, mul, square, inv`).
#[allow(clippy::type_complexity)]
#[must_use]
pub fn v7_ext5_ops_gpu(
    device_id: i32,
    left: &[ExtVal5],
    right: &[ExtVal5],
) -> (Vec<ExtVal5>, Vec<ExtVal5>, Vec<ExtVal5>, Vec<ExtVal5>, Vec<ExtVal5>) {
    assert_eq!(left.len(), right.len());
    assert!(!left.is_empty());
    let n = left.len();
    let l_raw: Vec<[u64; 5]> = left.iter().copied().map(ext5_to_u64).collect();
    let r_raw: Vec<[u64; 5]> = right.iter().copied().map(ext5_to_u64).collect();
    let mut sums = vec![[0u64; 5]; n];
    let mut diffs = vec![[0u64; 5]; n];
    let mut prods = vec![[0u64; 5]; n];
    let mut squares = vec![[0u64; 5]; n];
    let mut invs = vec![[0u64; 5]; n];
    let status = unsafe {
        multi_stark_cuda_v7_ext5_ops(
            device_id,
            sums.as_mut_ptr().cast(),
            diffs.as_mut_ptr().cast(),
            prods.as_mut_ptr().cast(),
            squares.as_mut_ptr().cast(),
            invs.as_mut_ptr().cast(),
            l_raw.as_ptr().cast(),
            r_raw.as_ptr().cast(),
            n,
        )
    };
    check_cuda(status, "v7 GPU Fp^5 primitive ops");
    let unpack = |v: Vec<[u64; 5]>| v.into_iter().map(|w| ext5_from_u64(&w)).collect();
    (
        unpack(sums),
        unpack(diffs),
        unpack(prods),
        unpack(squares),
        unpack(invs),
    )
}

/// GPU primitive check for RFC 7693 `BLAKE2b-512` row hashing under any [`Blake2bDomain`].
#[must_use]
pub fn v7_blake2b512_hash_rows_gpu(
    device_id: i32,
    messages: &[u8],
    message_bytes: usize,
    domain: Blake2bDomain,
) -> Vec<Digest64> {
    assert!(device_id >= 0);
    let count = if message_bytes == 0 {
        1
    } else {
        assert!(messages.len().is_multiple_of(message_bytes));
        messages.len() / message_bytes
    };
    if count == 0 {
        return Vec::new();
    }
    let mut digests = vec![[0u64; V7_DIGEST_WORDS]; count];
    let status = unsafe {
        multi_stark_cuda_v7_blake2b512_hash_rows(
            device_id,
            digests.as_mut_ptr().cast(),
            messages.as_ptr(),
            message_bytes,
            count,
            V7CudaDomain::from_blake2b(domain).id(),
        )
    };
    check_cuda(status, "v7 GPU BLAKE2b-512 row hashing");
    digests
}

/// GPU primitive check for `v7-zk` 64-byte keyed `BLAKE2b-512` salt derivation.
#[must_use]
pub fn v7_derive_zk_salts_gpu(
    device_id: i32,
    salt_seed: &[u8; 32],
    height: u64,
    start_row: u64,
    count: usize,
) -> Vec<[u8; 64]> {
    if count == 0 {
        return Vec::new();
    }
    let mut words = vec![[0u64; 8]; count];
    let status = unsafe {
        multi_stark_cuda_v7_derive_zk_salts(
            device_id,
            words.as_mut_ptr().cast(),
            salt_seed.as_ptr(),
            height,
            start_row,
            count,
        )
    };
    check_cuda(status, "v7-zk GPU salt derivation");
    words
        .iter()
        .map(crate::p3_adapter::domain_blake2b::digest64_to_bytes)
        .collect()
}

/// Device-resident `Fp^5` reduced-opening accumulator for one LDE height.
pub(crate) struct CudaV7ReducedOpening {
    device_id: i32,
    handle: NonNull<c_void>,
    height: usize,
}

impl CudaV7ReducedOpening {
    pub(crate) fn new(device_id: i32, height: usize) -> Self {
        let mut handle = core::ptr::null_mut();
        let status = unsafe { multi_stark_cuda_v7_reduced_create(device_id, &mut handle, height) };
        check_cuda(status, "v7 reduced opening allocation");
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned null v7 reduced handle"),
            height,
        }
    }

    pub(crate) const fn height(&self) -> usize {
        self.height
    }

    pub(crate) fn raw_mut(&mut self) -> *mut c_void {
        self.handle.as_ptr()
    }

    pub(crate) fn raw_const(&self) -> *const c_void {
        self.handle.as_ptr().cast_const()
    }

    pub(crate) fn add_host(&mut self, values: &[ExtVal5]) {
        assert_eq!(values.len(), self.height);
        let raw: Vec<[u64; 5]> = values.iter().copied().map(ext5_to_u64).collect();
        let status = unsafe {
            multi_stark_cuda_v7_reduced_add_host(
                self.device_id,
                self.handle.as_ptr(),
                raw.as_ptr().cast(),
                self.height,
            )
        };
        check_cuda(status, "v7 host reduced-opening add");
    }

    #[allow(dead_code)]
    pub(crate) fn to_host(&self) -> Vec<ExtVal5> {
        let mut raw = vec![[0u64; 5]; self.height];
        let status = unsafe {
            multi_stark_cuda_v7_reduced_copy(
                self.device_id,
                self.handle.as_ptr(),
                raw.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "v7 reduced-opening copy to host");
        raw.iter().map(|w| ext5_from_u64(w)).collect()
    }

    /// Transfers ownership of the resident `height x 5` `Fp^5` buffer into a [`CudaLde`].
    pub(crate) fn into_lde(self) -> CudaLde {
        let mut handle = core::ptr::null_mut();
        let status = unsafe {
            multi_stark_cuda_v7_reduced_into_lde(
                self.device_id,
                &mut handle,
                self.handle.as_ptr(),
            )
        };
        check_cuda(status, "v7 reduced opening to resident FRI codeword");
        CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned null CudaLde from v7 reduced"),
            self.height,
            V7_EXT5_DEGREE,
        )
    }
}

impl Drop for CudaV7ReducedOpening {
    fn drop(&mut self) {
        unsafe {
            let _ = multi_stark_cuda_v7_reduced_destroy(self.device_id, self.handle.as_ptr());
        }
    }
}

/// Device-resident `Fp^5` FRI workspace holding precomputed inverse denominators
/// `1 / (z - x_i)` and bit-reversed coset points.
pub(crate) struct CudaV7FriWorkspace {
    device_id: i32,
    handle: NonNull<c_void>,
}

impl CudaV7FriWorkspace {
    pub(crate) fn new(
        device_id: i32,
        points: &[ExtVal5],
        counts: &[usize],
        coset: &[Goldilocks],
    ) -> Self {
        assert_eq!(points.len(), counts.len());
        let pts_raw: Vec<[u64; 5]> = points.iter().copied().map(ext5_to_u64).collect();
        let mut handle = core::ptr::null_mut();
        let status = unsafe {
            multi_stark_cuda_v7_fri_workspace_create(
                device_id,
                &mut handle,
                pts_raw.as_ptr().cast(),
                counts.as_ptr(),
                counts.len(),
                coset.as_ptr().cast(),
                coset.len(),
            )
        };
        check_cuda(status, "v7 FRI workspace allocation");
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned null v7 FRI workspace"),
        }
    }

    pub(crate) fn interpolate(
        &mut self,
        tasks: &[V7InterpolationTask],
        output_count: usize,
    ) -> Vec<ExtVal5> {
        let mut raw = vec![[0u64; 5]; output_count];
        let status = unsafe {
            multi_stark_cuda_v7_fri_interpolate_batch(
                self.device_id,
                self.handle.as_ptr(),
                raw.as_mut_ptr().cast(),
                output_count,
                tasks.as_ptr(),
                tasks.len(),
            )
        };
        check_cuda(status, "v7 resident Fp^5 barycentric interpolation");
        raw.iter().map(|w| ext5_from_u64(w)).collect()
    }

    pub(crate) fn reduce(&mut self, tasks: &[V7ReductionTask], col_weights: &[ExtVal5]) {
        if tasks.is_empty() {
            return;
        }
        let weights_raw: Vec<[u64; 5]> = col_weights.iter().copied().map(ext5_to_u64).collect();
        let status = unsafe {
            multi_stark_cuda_v7_fri_reduce_batch(
                self.device_id,
                self.handle.as_ptr(),
                tasks.as_ptr(),
                tasks.len(),
                weights_raw.as_ptr().cast(),
                weights_raw.len(),
            )
        };
        check_cuda(status, "v7 resident Fp^5 opening reduction");
    }

    /// Streams rows `0..h` of a host or spilled matrix through bounded GPU
    /// windows to compute `Fp^5` barycentric OOD evaluations at `inv_offsets`.
    pub(crate) fn interpolate_spilled(
        &mut self,
        spilled: &SpilledMatrix,
        h: usize,
        inv_offsets: &[usize],
        scales: &[ExtVal5],
    ) -> Vec<Vec<ExtVal5>> {
        let width = spilled.width();
        let num_points = inv_offsets.len();
        assert_eq!(scales.len(), num_points);
        let status = unsafe {
            multi_stark_cuda_v7_fri_chunk_interp_begin(
                self.device_id,
                self.handle.as_ptr(),
                num_points * width,
            )
        };
        check_cuda(status, "v7 chunk interp begin");

        let (free_bytes, _) = super::device_memory_info(self.device_id);
        let plan = V7HostWindowPlan::plan(h, width, V7_DEFAULT_HOST_WINDOW_BYTES, free_bytes);
        let mut row_start = 0usize;
        while row_start < h {
            let rows = plan.window_rows.min(h - row_start);
            let chunk = spilled.read_rows(row_start, rows);
            let st = unsafe {
                multi_stark_cuda_v7_fri_chunk_interp_add(
                    self.device_id,
                    self.handle.as_ptr(),
                    chunk.values.as_ptr().cast(),
                    width,
                    row_start,
                    rows,
                    inv_offsets.as_ptr(),
                    num_points,
                )
            };
            check_cuda(st, "v7 chunk interp add");
            row_start += rows;
        }

        let scales_raw: Vec<[u64; 5]> = scales.iter().copied().map(ext5_to_u64).collect();
        let mut out_raw = vec![[0u64; 5]; num_points * width];
        let st = unsafe {
            multi_stark_cuda_v7_fri_chunk_interp_finish(
                self.device_id,
                self.handle.as_ptr(),
                out_raw.as_mut_ptr().cast(),
                width,
                scales_raw.as_ptr().cast(),
                num_points,
            )
        };
        check_cuda(st, "v7 chunk interp finish");
        out_raw
            .chunks_exact(width)
            .map(|row| row.iter().map(|w| ext5_from_u64(w)).collect())
            .collect()
    }

    /// Streams all rows of a spilled matrix through bounded GPU windows to
    /// accumulate its `Fp^5` tensor-batched reduced opening into `target`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn reduce_spilled(
        &mut self,
        target: &mut CudaV7ReducedOpening,
        spilled: &SpilledMatrix,
        inv_offsets: &[usize],
        reduced_ys: &[ExtVal5],
        open_weights: &[ExtVal5],
        col_weights: &[ExtVal5],
    ) {
        let width = spilled.width();
        let height = spilled.height();
        let num_points = inv_offsets.len();
        assert_eq!(reduced_ys.len(), num_points);
        assert_eq!(open_weights.len(), num_points);
        let ys_raw: Vec<[u64; 5]> = reduced_ys.iter().copied().map(ext5_to_u64).collect();
        let offs_raw: Vec<[u64; 5]> = open_weights.iter().copied().map(ext5_to_u64).collect();
        let cw_raw: Vec<[u64; 5]> = col_weights.iter().copied().map(ext5_to_u64).collect();

        let (free_bytes, _) = super::device_memory_info(self.device_id);
        let plan = V7HostWindowPlan::plan(height, width, V7_DEFAULT_HOST_WINDOW_BYTES, free_bytes);
        let mut row_start = 0usize;
        let mut first = true;
        while row_start < height {
            let rows = plan.window_rows.min(height - row_start);
            let chunk = spilled.read_rows(row_start, rows);
            let st = unsafe {
                multi_stark_cuda_v7_fri_reduce_chunk(
                    self.device_id,
                    self.handle.as_ptr(),
                    target.raw_mut(),
                    chunk.values.as_ptr().cast(),
                    width,
                    row_start,
                    rows,
                    inv_offsets.as_ptr(),
                    ys_raw.as_ptr().cast(),
                    offs_raw.as_ptr().cast(),
                    num_points,
                    cw_raw.as_ptr().cast(),
                    cw_raw.len(),
                    first,
                )
            };
            check_cuda(st, "v7 chunk reduce");
            first = false;
            row_start += rows;
        }
    }
}

impl Drop for CudaV7FriWorkspace {
    fn drop(&mut self) {
        unsafe {
            let _ = multi_stark_cuda_v7_fri_workspace_destroy(self.device_id, self.handle.as_ptr());
        }
    }
}

/// Executes multi-arity `Fp^5` FRI folding (`fold_even_odd` over `Fp^5`) on a
/// resident codeword, optionally injecting `beta^(2^log_arity) * next_reduced`.
pub(crate) fn v7_fri_fold_resident(
    input: &CudaLde,
    next_reduced: Option<&CudaV7ReducedOpening>,
    betas: &[ExtVal5],
    log_arity: usize,
    beta_power: ExtVal5,
    g_inv: Goldilocks,
) -> CudaLde {
    assert_eq!(input.width(), V7_EXT5_DEGREE);
    assert_eq!(betas.len(), log_arity);
    let betas_raw: Vec<[u64; 5]> = betas.iter().copied().map(ext5_to_u64).collect();
    let bp_raw = ext5_to_u64(beta_power);
    let next_ptr = next_reduced.map_or(core::ptr::null(), CudaV7ReducedOpening::raw_const);
    let mut out_handle = core::ptr::null_mut();
    let status = unsafe {
        multi_stark_cuda_v7_fri_fold_resident(
            input.device_id(),
            &mut out_handle,
            input.raw_handle(),
            next_ptr,
            betas_raw.as_ptr().cast(),
            log_arity,
            bp_raw.as_ptr(),
            raw_u64(g_inv),
        )
    };
    check_cuda(status, "v7 resident Fp^5 FRI fold");
    CudaLde::from_raw(
        input.device_id(),
        NonNull::new(out_handle).expect("CUDA returned null folded Fp^5 LDE"),
        input.height() >> log_arity,
        V7_EXT5_DEGREE,
    )
}

/// Evaluates an `Fp^5` quotient polynomial over device-resident LDEs.
#[allow(clippy::too_many_arguments)]
pub(crate) fn v7_quotient_values_resident(
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<&CudaLde>,
    main: &CudaLde,
    stage2: &CudaLde,
    publics: &[Goldilocks],
    selectors: CudaCosetSelectors,
    alpha: &[Goldilocks],
    delta: &[Goldilocks],
    quotient_size: usize,
    next_step: usize,
    group_size: usize,
) -> Vec<ExtVal5> {
    assert!(quotient_graph_supported(graph));
    assert!(publics.len() >= 2 * V7_EXT5_DEGREE);
    assert_eq!(delta.len(), V7_EXT5_DEGREE);
    let plan = encode_quotient_plan(graph, group_size, V7_EXT5_DEGREE);
    let constraint_count = alpha.len() / V7_EXT5_DEGREE;
    let mut output_raw = vec![[0u64; 5]; quotient_size];
    let prep_ptr = preprocessed.map_or(core::ptr::null(), CudaLde::raw_handle);
    let status = unsafe {
        multi_stark_cuda_v7_quotient_values(
            main.device_id(),
            output_raw.as_mut_ptr().cast(),
            plan.nodes.as_ptr().cast(),
            plan.nodes.len(),
            plan.slot_count,
            plan.roots.as_ptr().cast(),
            plan.roots.len(),
            plan.lookups.as_ptr().cast(),
            plan.lookups.len(),
            plan.args.as_ptr(),
            plan.args.len(),
            group_size,
            prep_ptr,
            main.raw_handle(),
            stage2.raw_handle(),
            publics.as_ptr().cast(),
            publics.len(),
            raw_u64(selectors.coset_shift),
            raw_u64(selectors.coset_generator),
            raw_u64(selectors.trace_last),
            raw_u64(selectors.vanishing_start),
            raw_u64(selectors.vanishing_step),
            alpha.as_ptr().cast(),
            constraint_count,
            delta.as_ptr().cast(),
            quotient_size,
            next_step,
        )
    };
    check_cuda(status, "v7 resident Fp^5 quotient evaluation");
    output_raw.iter().map(|w| ext5_from_u64(w)).collect()
}

pub(crate) fn v7_coset_selectors(
    trace_domain: TwoAdicMultiplicativeCoset<Val>,
    quotient_domain: TwoAdicMultiplicativeCoset<Val>,
) -> CudaCosetSelectors {
    let rate_bits = quotient_domain.log_size() - trace_domain.log_size();
    CudaCosetSelectors {
        coset_shift: quotient_domain.shift(),
        coset_generator: quotient_domain.subgroup_generator(),
        trace_last: trace_domain.subgroup_generator().inverse(),
        vanishing_start: quotient_domain
            .shift()
            .exp_power_of_2(trace_domain.log_size()),
        vanishing_step: Val::two_adic_generator(rate_bits),
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn v7_accelerated_quotient_values_from_ldes(
    circuit: &crate::system::Circuit<Val>,
    lookup_publics: &[Val],
    trace_domain: TwoAdicMultiplicativeCoset<Val>,
    quotient_domain: TwoAdicMultiplicativeCoset<Val>,
    prep: Option<&CudaLde>,
    main: &CudaLde,
    s2: &CudaLde,
    alpha: ExtVal5,
    constraint_count: usize,
) -> Option<Vec<ExtVal5>> {
    if !quotient_graph_supported(&circuit.graph) {
        return None;
    }
    let qsize = quotient_domain.size();
    if quotient_domain.shift() != Val::GENERATOR
        || main.height() < qsize
        || s2.height() < qsize
        || prep.is_some_and(|p| p.height() < qsize)
    {
        return None;
    }
    let selectors = v7_coset_selectors(trace_domain, quotient_domain);
    let mut powers = Vec::with_capacity(constraint_count);
    let mut power = <ExtVal5 as PrimeCharacteristicRing>::ONE;
    for _ in 0..constraint_count {
        powers.push(power);
        power *= alpha;
    }
    powers.reverse();
    let mut alpha_flat = Vec::with_capacity(V7_EXT5_DEGREE * constraint_count);
    for coord in 0..V7_EXT5_DEGREE {
        alpha_flat.extend(
            powers
                .iter()
                .map(|x| <ExtVal5 as BasedVectorSpace<Val>>::as_basis_coefficients_slice(x)[coord]),
        );
    }
    let n = Val::from_usize(trace_domain.size());
    let g = Val::two_adic_generator(trace_domain.size().ilog2() as usize);
    let norm = (n * g).inverse();
    let delta: Vec<Val> = (0..V7_EXT5_DEGREE)
        .map(|c| {
            (lookup_publics[3 * V7_EXT5_DEGREE + c] - lookup_publics[2 * V7_EXT5_DEGREE + c]) * norm
        })
        .collect();
    let next_step = 1usize << (quotient_domain.size().ilog2() - trace_domain.size().ilog2());
    Some(v7_quotient_values_resident(
        &circuit.graph,
        prep,
        main,
        s2,
        lookup_publics,
        selectors,
        &alpha_flat,
        &delta,
        qsize,
        next_step,
        circuit.lookup_group_size,
    ))
}

#[allow(clippy::too_many_arguments)]
fn prove_fri_v7_cuda_resident<InputMmcs, FriMmcs, Challenger>(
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
    FriMmcs: CudaV7FriMmcs<ExtVal5>,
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
        let (commitment, round) = params.mmcs.commit_cuda_v7_fri(codeword, log_arity);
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
            let (opened_rows, opening_proof) =
                params.mmcs.open_cuda_v7_fri_batch(round, &group_indices);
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

/// CUDA Protocol `v7` two-adic FRI PCS (`BLAKE2b-512` MMCS + `Fp^5` +
/// mandatory `FriBatching::Tensor`).
pub struct CudaV7TensorTwoAdicFriPcs<Dft, FriMmcs> {
    dft: Dft,
    mmcs: CudaV7Mmcs,
    fri: InnerFriParameters<FriMmcs>,
    spill_dir: Option<PathBuf>,
}

impl<Dft, FriMmcs> CudaV7TensorTwoAdicFriPcs<Dft, FriMmcs> {
    #[must_use]
    pub const fn new(dft: Dft, mmcs: CudaV7Mmcs, fri: InnerFriParameters<FriMmcs>) -> Self {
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
}

impl<FriMmcs> CudaV7TensorTwoAdicFriPcs<CudaDft, FriMmcs> {
    fn compute_lde_host(
        &self,
        domain: TwoAdicMultiplicativeCoset<Val>,
        evals: RowMajorMatrix<Val>,
    ) -> RowMajorMatrix<Val> {
        let shift = Val::GENERATOR / domain.shift();
        self.dft
            .coset_lde_batch(evals, self.fri.log_blowup, shift)
            .bit_reverse_rows()
            .to_row_major_matrix()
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
        coeffs.values.resize(domain.size() * width, Val::ZERO);
        let result = self
            .dft
            .coset_dft_batch(coeffs, domain.shift())
            .bit_reverse_rows()
            .to_row_major_matrix();
        let result_width = result.width();
        RowMajorMatrixCow::new(Cow::Owned(result.values), result_width).bit_reverse_rows()
    }
}

impl<FriMmcs, Challenger> Pcs<ExtVal5, Challenger> for CudaV7TensorTwoAdicFriPcs<CudaDft, FriMmcs>
where
    FriMmcs: CapValidatingMmcs<ExtVal5> + CudaV7FriMmcs<ExtVal5>,
    Challenger:
        FieldChallenger<Val> + CanObserve<FriMmcs::Commitment> + GrindingChallenger<Witness = Val>,
{
    type Domain = TwoAdicMultiplicativeCoset<Val>;
    type Commitment = Commitment64;
    type ProverData = CudaV7MmcsData<RowMajorMatrix<Val>>;
    type EvaluationsOnDomain<'a> = BitReversedMatrixView<RowMajorMatrixCow<'a, Val>>;
    type Proof = FriProof<ExtVal5, FriMmcs, Val, Vec<BatchMultiOpening<Val, CudaV7Mmcs>>>;
    type Error = FriError<FriMmcs::Error, MerkleTreeError>;
    const ZK: bool = false;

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
        let lde_dims: Vec<Dimensions> = evals
            .iter()
            .map(|(_, m)| Dimensions {
                width: m.width(),
                height: m.height() << log_blowup,
            })
            .collect();
        let all_supported = evals
            .iter()
            .all(|(_, m)| CudaDft::supports_cuda_coset_lde(m.height(), m.width(), log_blowup));
        let max_scratch = if all_supported {
            evals
                .iter()
                .map(|(d, m)| {
                    self.dft
                        .lde_plan(m.height(), m.width(), log_blowup, Val::GENERATOR / d.shift())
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
            0, // already subtracted inside `device_memory_info`
            super::minimum_free_bytes(),
            max_scratch,
        );
        match (all_supported, plan.placement) {
            (true, V7CommitPlacement::Resident) => {
                let ldes: Vec<CudaLde> = evals
                    .iter()
                    .map(|(domain, mat)| {
                        let shift = Val::GENERATOR / domain.shift();
                        let lde = self.dft.coset_lde_batch_resident(mat, log_blowup, shift);
                        // Release 1x source trace immediately to keep VRAM headroom high.
                        unsafe { lde.release_trace() };
                        lde
                    })
                    .collect();
                if self.spill_dir.is_some() {
                    self.mmcs.commit_cuda_spillable(ldes)
                } else {
                    self.mmcs.commit_cuda_resident(ldes)
                }
            }
            (_, V7CommitPlacement::HybridWindowed) => {
                let host_ldes: Vec<Option<RowMajorMatrix<Val>>> = evals
                    .into_iter()
                    .map(|(domain, mat)| Some(self.compute_lde_host(domain, mat)))
                    .collect();
                let n = host_ldes.len();
                let resident = (0..n).map(|_| None).collect();
                let spilled = (0..n).map(|_| None).collect();
                self.mmcs.commit_cuda_hybrid(resident, host_ldes, spilled)
            }
            _ => {
                let ldes: Vec<RowMajorMatrix<Val>> = evals
                    .into_iter()
                    .map(|(domain, mat)| self.compute_lde_host(domain, mat))
                    .collect();
                self.mmcs.commit_cpu(ldes)
            }
        }
    }

    fn get_quotient_ldes(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
        _num_chunks: usize,
    ) -> Vec<RowMajorMatrix<Val>> {
        evaluations
            .into_iter()
            .map(|(domain, evals)| self.compute_lde_host(domain, evals))
            .collect()
    }

    fn commit_ldes(&self, ldes: Vec<RowMajorMatrix<Val>>) -> (Self::Commitment, Self::ProverData) {
        let dims: Vec<Dimensions> = ldes.iter().map(Matrix::dimensions).collect();
        let (free_bytes, _) = super::device_memory_info(self.mmcs.device_id());
        let plan =
            V7MemoryPlan::plan_commit(&dims, free_bytes, 0, super::minimum_free_bytes(), 0);
        match plan.placement {
            V7CommitPlacement::Resident => {
                let dev_ldes: Vec<CudaLde> = ldes
                    .iter()
                    .map(|m| CudaLde::from_row_major_matrix(self.mmcs.device_id(), m))
                    .collect();
                if self.spill_dir.is_some() {
                    self.mmcs.commit_cuda_spillable(dev_ldes)
                } else {
                    self.mmcs.commit_cuda_resident(dev_ldes)
                }
            }
            V7CommitPlacement::HybridWindowed => {
                let n = ldes.len();
                let host = ldes.into_iter().map(Some).collect();
                let resident = (0..n).map(|_| None).collect();
                let spilled = (0..n).map(|_| None).collect();
                self.mmcs.commit_cuda_hybrid(resident, host, spilled)
            }
            V7CommitPlacement::CpuFallback => self.mmcs.commit_cpu(ldes),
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
        let total_inv_elems: usize = point_max_log
            .iter()
            .map(|(_, lh)| 1usize << *lh)
            .sum();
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

            // Pass 1: Barycentric OOD evaluations across GPU resident, spilled, and CPU matrices.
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
                        let mat = cpu_mats[mat_idx].expect("v7 matrix has no storage backend");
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

            // Sample mandatory `FriBatching::Tensor` challenges.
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

            // Pass 2: Accumulate reduced openings per height into GPU `CudaV7ReducedOpening`s.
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
                        let mat = cpu_mats[mat_idx].expect("v7 CPU matrix missing");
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
            let fri_proof = prove_fri_v7_cuda_resident(
                &self.fri,
                fri_inputs,
                challenger,
                log_global_max_height,
                &commitment_data_with_opening_points,
                &self.mmcs,
            );
            return (all_opened_values, fri_proof);
        }

        // Exact CPU fallback when VRAM budget (after DeviceMemoryReservation) is insufficient
        // or the instance is tiny (`<= final_fri_height`).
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
        let folding: TwoAdicFriFoldingForMmcs<Val, CudaV7Mmcs> = TwoAdicFriFolding(PhantomData);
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
        commitments_with_opening_points: Vec<
            CommitmentWithOpeningPoints<ExtVal5, Self::Commitment, Self::Domain>,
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
        for (_, round) in &commitments_with_opening_points {
            for (_, mat) in round {
                for (_, point) in mat {
                    challenger.observe_algebra_slice(point);
                }
            }
        }
        let folding: TwoAdicFriFoldingForMmcs<Val, CudaV7Mmcs> = TwoAdicFriFolding(PhantomData);
        verify_fri_with_batching(
            &folding,
            &self.fri,
            proof,
            challenger,
            &commitments_with_opening_points,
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

/// Domain-mapped inner CUDA Protocol `v7` PCS.
pub type CudaV7InnerPcs =
    DomainMappedPcs<CudaV7TensorTwoAdicFriPcs<CudaDft, CudaV7ChallengeMmcs<ExtVal5>>>;

/// CUDA Protocol `v7` FRI PCS adapter.
pub type CudaV7Pcs = FriPcs<
    Val,
    ExtVal5,
    Blake2b512V7Challenger<ExtVal5>,
    CudaDft,
    CudaV7Mmcs,
    CudaV7ChallengeMmcs<ExtVal5>,
    CudaV7InnerPcs,
>;

/// CUDA-accelerated Protocol `v7` (`F9 00`) STARK configuration producing
/// 100% bit-identical proof bytes with CPU `GoldilocksBlake2b512V7Config`.
pub struct CudaGoldilocksV7Config {
    pcs: CudaV7Pcs,
    commitment_params: CommitmentParameters,
    fri_params: FriParameters,
    max_log_degree: usize,
    max_quotient_degree: usize,
    stage_1_pinning: bool,
    batch_row_budget: Option<BatchRowBudget>,
}

impl CudaGoldilocksV7Config {
    /// Constructs a CUDA Protocol `v7` configuration on the default configured
    /// device (`MULTI_STARK_CUDA_DEVICE`, defaulting to `0`).
    #[must_use]
    pub fn new(commitment_params: CommitmentParameters, fri_params: FriParameters) -> Self {
        Self::on_device(commitment_params, fri_params, configured_device())
    }

    /// Constructs a CUDA Protocol `v7` configuration pinned to `device_id`.
    #[must_use]
    pub fn on_device(
        commitment_params: CommitmentParameters,
        fri_params: FriParameters,
        device_id: i32,
    ) -> Self {
        let dft = CudaDft::new(device_id);
        let val_mmcs = CudaV7Mmcs::new(commitment_params.cap_height, device_id);
        let challenge_mmcs = CudaV7ChallengeMmcs::new(val_mmcs.clone());
        let inner_fri = InnerFriParameters {
            log_blowup: commitment_params.log_blowup,
            log_final_poly_len: fri_params.log_final_poly_len,
            max_log_arity: fri_params.max_log_arity,
            num_queries: fri_params.num_queries,
            commit_proof_of_work_bits: fri_params.commit_proof_of_work_bits,
            query_proof_of_work_bits: fri_params.query_proof_of_work_bits,
            mmcs: challenge_mmcs,
        };
        let inner_pcs = DomainMappedPcs::new(CudaV7TensorTwoAdicFriPcs::new(
            dft, val_mmcs, inner_fri,
        ));
        let pcs = CudaV7Pcs::new(inner_pcs, commitment_params, fri_params);
        Self {
            pcs,
            commitment_params,
            fri_params,
            max_log_degree: Val::TWO_ADICITY - commitment_params.log_blowup,
            max_quotient_degree: 1usize << commitment_params.log_blowup,
            stage_1_pinning: true,
            batch_row_budget: None,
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

    /// Exact byte-for-byte match with `GoldilocksV7Config::<ExtVal5>::challenger_seed`.
    fn challenger_seed(&self) -> Vec<u8> {
        let mut seed = Vec::with_capacity(96);
        seed.extend_from_slice(b"multi-stark/v7");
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
        for v in [
            self.commitment_params.log_blowup,
            self.commitment_params.cap_height,
            self.fri_params.log_final_poly_len,
            self.fri_params.max_log_arity,
            self.fri_params.num_queries,
            self.fri_params.commit_proof_of_work_bits,
            self.fri_params.query_proof_of_work_bits,
        ] {
            seed.extend_from_slice(&u64::try_from(v).expect("param fits u64").to_le_bytes());
        }
        seed
    }
}

impl ProofConfig for CudaGoldilocksV7Config {
    type Pcs = CudaV7Pcs;
    type Challenge = ExtVal5;
    type Challenger = Blake2b512V7Challenger<ExtVal5>;

    fn pcs(&self) -> &Self::Pcs {
        &self.pcs
    }

    fn protocol_version(&self) -> ProtocolVersion {
        ProtocolVersion::V7
    }

    fn initialise_challenger(&self) -> Self::Challenger {
        self.initialise_challenger_for_mode(TranscriptMode::Single)
    }

    fn initialise_challenger_for_mode(&self, mode: TranscriptMode) -> Self::Challenger {
        let (abs_dom, sqz_dom) = match mode {
            TranscriptMode::Single => (
                Blake2bDomain::V7TranscriptAbsorbSingle,
                Blake2bDomain::V7TranscriptSqueezeSingle,
            ),
            TranscriptMode::Batch => (
                Blake2bDomain::V7TranscriptAbsorbBatch,
                Blake2bDomain::V7TranscriptSqueezeBatch,
            ),
        };
        Blake2b512V7Challenger::new(&self.challenger_seed(), abs_dom, sqz_dom)
    }

    fn max_log_degree(&self) -> usize {
        self.max_log_degree
    }

    fn max_quotient_degree(&self) -> usize {
        self.max_quotient_degree
    }

    fn log_blowup(&self) -> usize {
        self.commitment_params.log_blowup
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

    fn stage_1_pinning(&self) -> bool {
        self.stage_1_pinning
    }

    fn batch_row_budget(&self) -> Option<BatchRowBudget> {
        self.batch_row_budget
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

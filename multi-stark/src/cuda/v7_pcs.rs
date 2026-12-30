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
    BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
    batch_multiplicative_inverse, dot_product,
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
use super::recompute::RecomputeLde;
use super::v7_mmcs::{
    CudaV7ChallengeMmcs, CudaV7FriMmcs, CudaV7Mmcs, CudaV7MmcsData, V7TruncatedMerkleTree,
    v7_recompute_tree_cap_and_min_drop,
};
use super::v7_plan::{
    BLAKE2B_IV, V7_DEFAULT_HOST_WINDOW_BYTES, V7_DIGEST_WORDS, V7_EXT5_DEGREE, V7CommitPlacement,
    V7CudaDomain, V7FriWorkspacePlan, V7HostWindowPlan, V7InterpolationTask, V7MemoryPlan,
    V7ReductionTask,
};
use super::{
    CombineTerm, CudaCosetSelectors, CudaDft, CudaLde, QuotientBlockSource, check_cuda,
    configured_device, encode_lookup_nodes, encode_quotient_plan, fri_combine_device_traces,
    fri_combine_device_traces_resident, fri_combine_traces, lookup_graph_lde_memory_upper_bound,
    quotient_eval_regenerated, quotient_gather_slices_batch, quotient_graph_supported,
    quotient_lde_memory_upper_bound, quotient_regenerated_block_bytes, quotient_slice_panel_lde,
    raw_u64,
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

    fn multi_stark_cuda_v7_fri_interpolate_device_traces_batch(
        device_id: i32,
        handle: *mut c_void,
        output: *mut u64,
        output_count: usize,
        tasks: *const V7InterpolationTask,
        task_count: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_eval_shifted_coeffs_batch(
        device_id: i32,
        output: *mut u64,
        output_count: usize,
        trace_handles: *const *const c_void,
        heights: *const usize,
        u_points: *const u64,
        output_offsets: *const usize,
        task_count: usize,
    ) -> i32;

    fn multi_stark_cuda_v7_fri_interp_chunk_slices_1pt(
        device_id: i32,
        handle: *mut c_void,
        host_out: *mut u64,
        total_width: usize,
        elem_offsets: *const usize,
        widths: *const usize,
        output_offsets: *const usize,
        slice_count: usize,
        height: usize,
        inv_offset: usize,
        scale: *const u64,
    ) -> i32;

    fn multi_stark_cuda_v7_fri_chunk_interp_add_device_at(
        device_id: i32,
        handle: *mut c_void,
        width: usize,
        row_start: usize,
        row_count: usize,
        inv_offset: usize,
        output_offset: usize,
        sync_after: bool,
    ) -> i32;

    fn multi_stark_cuda_v7_fri_chunk_interp_add_at(
        device_id: i32,
        handle: *mut c_void,
        host_chunk: *const u64,
        width: usize,
        row_start: usize,
        row_count: usize,
        inv_offset: usize,
        output_offset: usize,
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

    fn multi_stark_cuda_v7_fri_chunk_buf_prepare(
        device_id: i32,
        handle: *mut c_void,
        elements: usize,
        out_dev_ptr: *mut *mut u64,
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

    #[allow(dead_code)]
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

    fn multi_stark_cuda_v7_zk_interleave_1x_to_lde(
        device_id: i32,
        output_handle: *mut *mut c_void,
        host_1x: *const u64,
        height: usize,
        width: usize,
        log_blowup: usize,
        keep_trace: bool,
        seed: *const u8,
        tag: u64,
    ) -> i32;

    fn multi_stark_cuda_v7_zk_interleave_1x_to_trace(
        device_id: i32,
        output_handle: *mut *mut c_void,
        host_1x: *const u64,
        height: usize,
        width: usize,
        seed: *const u8,
        tag: u64,
    ) -> i32;

    fn multi_stark_cuda_v7_zk_randomizer_lde_prep(
        device_id: i32,
        output_handle: *mut *mut c_void,
        coeff_height: usize,
        width: usize,
        log_blowup: usize,
        seed: *const u8,
        tag: u64,
    ) -> i32;

    fn multi_stark_cuda_v7_zk_randomizer_trace_prep(
        device_id: i32,
        output_handle: *mut *mut c_void,
        coeff_height: usize,
        width: usize,
        seed: *const u8,
        tag: u64,
    ) -> i32;

    fn multi_stark_cuda_v7_quotient_shifted_coeffs_zk_from_transformed(
        device_id: i32,
        output_handle: *mut *mut c_void,
        transformed_handle: *const c_void,
        slice_weights: *const u64,
        quotient_degree: usize,
        trace_height: usize,
        gen_n: u64,
        seed: *const u8,
        circuit_tag: u64,
    ) -> i32;

    fn multi_stark_cuda_v7_lookup_graph_scan_v2(
        device_id: i32,
        output_handle: *mut *mut c_void,
        total_out: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        preprocessed_handle: *const c_void,
        preprocessed_host: *const u64,
        preprocessed_width: usize,
        main_handle: *const c_void,
        height: usize,
        group_size: usize,
        beta: *const u64,
        gamma: *const u64,
        added_bits: usize,
        is_zk: bool,
        apply_first_row_delta_shift: bool,
        zk_seed: *const u8,
        zk_tag: u64,
        main_zk_interleaved: bool,
        return_trace_only: bool,
    ) -> i32;

    fn multi_stark_cuda_v7_lookup_direct_scan_v2(
        device_id: i32,
        output_handle: *mut *mut c_void,
        total_out: *mut u64,
        multiplicities: *const u64,
        args: *const u64,
        arg_offsets: *const usize,
        height: usize,
        num_lookups: usize,
        args_width: usize,
        group_size: usize,
        beta: *const u64,
        gamma: *const u64,
        added_bits: usize,
        is_zk: bool,
        apply_first_row_delta_shift: bool,
        zk_seed: *const u8,
        zk_tag: u64,
        return_trace_only: bool,
    ) -> i32;

    fn multi_stark_cuda_v7_quotient_eval_resident(
        device_id: i32,
        output_handle: *mut *mut c_void,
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
        delta_rows_handle: *const c_void,
        logup_use_first: bool,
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
        quotient_degree: usize,
        log_blowup: usize,
        is_zk: bool,
    ) -> i32;

    fn multi_stark_cuda_v7_quotient_gather_slices_zk_batch(
        device_id: i32,
        handles: *const *mut c_void,
        quotient_sizes: *const usize,
        quotient_degrees: *const usize,
        slice_weights: *const *const u64,
        gen_ns: *const u64,
        count: usize,
        log_blowup: usize,
        seed: *const u8,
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
#[allow(clippy::too_many_arguments)]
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

    if bits == 0 {
        return (order > 0).then_some(0);
    }
    if bits >= 64 {
        return None;
    }
    let mask = (1u64 << bits) - 1;
    // Register-only `v7_blake2b_grind_aligned_kernel<TailWordIdx>` scales to
    // 2^28 windows cleanly (`qpow=28` in ~15-20 ms; `qpow=32` in <150 ms).
    let window_shift = bits.saturating_sub(2).clamp(22, 28);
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

    /// Same as [`Self::interpolate`], reading directly from device-resident
    /// 1× trace buffers (`trace_values`) for zero-NTT OOD barycentric
    /// evaluation of `RecomputeLde` matrices.
    pub(crate) fn interpolate_device_traces(
        &mut self,
        tasks: &[V7InterpolationTask],
        output_count: usize,
    ) -> Vec<ExtVal5> {
        let mut raw = vec![[0u64; 5]; output_count];
        let status = unsafe {
            multi_stark_cuda_v7_fri_interpolate_device_traces_batch(
                self.device_id,
                self.handle.as_ptr(),
                raw.as_mut_ptr().cast(),
                output_count,
                tasks.as_ptr(),
                tasks.len(),
            )
        };
        check_cuda(status, "v7 device-trace Fp^5 barycentric interpolation");
        raw.iter().map(|w| ext5_from_u64(w)).collect()
    }

    /// Batched 1-point GPU evaluation of multiple [`crate::witness::TraceGenerator`]
    /// circuits sharing `(height, shift)` with at most ONE sync per packed wave
    /// instead of one sync per circuit (`~200` syncs -> `1` per `(height, shift)` group!).
    pub(crate) fn interpolate_generated_batch(
        &mut self,
        generators: &[&dyn crate::witness::TraceGenerator<Val>],
        h: usize,
        inv_offset: usize,
        scale: ExtVal5,
    ) -> Vec<Vec<ExtVal5>> {
        if generators.is_empty() {
            return Vec::new();
        }
        const PACK_BUDGET_BYTES: usize = 256 << 20;
        let max_pack_elems = PACK_BUDGET_BYTES / size_of::<u64>();
        let mut results: Vec<Option<Vec<ExtVal5>>> = (0..generators.len()).map(|_| None).collect();
        let mut chunked_indices: Vec<usize> = Vec::new();

        // Partition into circuits small enough to pack into disjoint slices of
        // `w->chunk_buf` (batched into ONE GPU kernel launch + ONE sync per wave!)
        // vs giant circuits streamed in row chunks.
        let mut small_indices: Vec<usize> = Vec::new();
        for (i, g) in generators.iter().enumerate() {
            let w = g.width();
            if w == 0 {
                results[i] = Some(Vec::new());
            } else if h.saturating_mul(w) <= max_pack_elems {
                small_indices.push(i);
            } else {
                chunked_indices.push(i);
            }
        }

        let scale_raw = ext5_to_u64(scale);
        let mut cursor = 0usize;
        while cursor < small_indices.len() {
            let mut wave: Vec<(usize, usize, usize, usize)> = Vec::new();
            let mut elem_cursor = 0usize;
            let mut out_cursor = 0usize;
            while cursor < small_indices.len() {
                let idx = small_indices[cursor];
                let w = generators[idx].width();
                let elems = h * w;
                if !wave.is_empty() && elem_cursor.saturating_add(elems) > max_pack_elems {
                    break;
                }
                wave.push((idx, elem_cursor, w, out_cursor));
                elem_cursor += elems;
                out_cursor += w;
                cursor += 1;
            }
            let mut base_ptr = core::ptr::null_mut();
            let prep = unsafe {
                multi_stark_cuda_v7_fri_chunk_buf_prepare(
                    self.device_id,
                    self.handle.as_ptr(),
                    elem_cursor,
                    &mut base_ptr,
                )
            };
            if prep != 0 || base_ptr.is_null() {
                for &(idx, ..) in &wave {
                    chunked_indices.push(idx);
                }
                continue;
            }
            let mut packed_ok: Vec<(usize, usize, usize, usize)> = Vec::with_capacity(wave.len());
            let mut ok_out_cursor = 0usize;
            for &(idx, elem_off, w, _) in &wave {
                let view = super::DeviceTraceView {
                    device_id: self.device_id,
                    // SAFETY: `elem_off + h * w <= elem_cursor <= chunk_capacity`.
                    output: unsafe { base_ptr.add(elem_off) },
                    first: 0,
                    rows: h,
                    width: w,
                    _borrow: PhantomData,
                };
                if generators[idx].write_device_rows(view).is_ok() {
                    packed_ok.push((idx, elem_off, w, ok_out_cursor));
                    ok_out_cursor += w;
                } else {
                    chunked_indices.push(idx);
                }
            }
            if !packed_ok.is_empty() {
                let elem_offs: Vec<usize> = packed_ok.iter().map(|x| x.1).collect();
                let widths: Vec<usize> = packed_ok.iter().map(|x| x.2).collect();
                let out_offs: Vec<usize> = packed_ok.iter().map(|x| x.3).collect();
                let mut raw_out = vec![[0u64; 5]; ok_out_cursor];
                let status = unsafe {
                    multi_stark_cuda_v7_fri_interp_chunk_slices_1pt(
                        self.device_id,
                        self.handle.as_ptr(),
                        raw_out.as_mut_ptr().cast(),
                        ok_out_cursor,
                        elem_offs.as_ptr(),
                        widths.as_ptr(),
                        out_offs.as_ptr(),
                        packed_ok.len(),
                        h,
                        inv_offset,
                        scale_raw.as_ptr(),
                    )
                };
                check_cuda(status, "v7 batched generated pin slice interp");
                for &(idx, _, w, off) in &packed_ok {
                    results[idx] = Some(
                        raw_out[off..off + w]
                            .iter()
                            .map(|words| ext5_from_u64(words))
                            .collect(),
                    );
                }
            }
        }

        // Stream any giant or host-fallback circuits into one shared `w->output`
        // buffer with a single final `finish` + D2H sync!
        if !chunked_indices.is_empty() {
            let total_chunked_width: usize = chunked_indices
                .iter()
                .map(|&idx| generators[idx].width())
                .sum();
            let status = unsafe {
                multi_stark_cuda_v7_fri_chunk_interp_begin(
                    self.device_id,
                    self.handle.as_ptr(),
                    total_chunked_width,
                )
            };
            check_cuda(status, "v7 chunked batch pin begin");
            let mut out_off = 0usize;
            for &idx in &chunked_indices {
                let g = generators[idx];
                let width = g.width();
                let row_bytes = width.saturating_mul(size_of::<u64>()).max(size_of::<u64>());
                let gpu_chunk_rows = (PACK_BUDGET_BYTES / row_bytes).clamp(1, h);
                let mut row_start = 0usize;
                let mut host_fallback = false;
                while row_start < h {
                    let rows = gpu_chunk_rows.min(h - row_start);
                    let elements = rows * width;
                    let mut dev_ptr = core::ptr::null_mut();
                    let prep = unsafe {
                        multi_stark_cuda_v7_fri_chunk_buf_prepare(
                            self.device_id,
                            self.handle.as_ptr(),
                            elements,
                            &mut dev_ptr,
                        )
                    };
                    if prep != 0 || dev_ptr.is_null() {
                        host_fallback = true;
                        break;
                    }
                    let view = super::DeviceTraceView {
                        device_id: self.device_id,
                        output: dev_ptr,
                        first: row_start,
                        rows,
                        width,
                        _borrow: PhantomData,
                    };
                    if g.write_device_rows(view).is_err() {
                        host_fallback = true;
                        break;
                    }
                    let st = unsafe {
                        multi_stark_cuda_v7_fri_chunk_interp_add_device_at(
                            self.device_id,
                            self.handle.as_ptr(),
                            width,
                            row_start,
                            rows,
                            inv_offset,
                            out_off,
                            false,
                        )
                    };
                    check_cuda(st, "v7 chunked batch device interp add");
                    row_start += rows;
                }
                if host_fallback && row_start < h {
                    let (free_bytes, _) = super::device_memory_info(self.device_id);
                    let plan =
                        V7HostWindowPlan::plan(h, width, V7_DEFAULT_HOST_WINDOW_BYTES, free_bytes);
                    let mut buf = vec![Val::ZERO; plan.window_rows * width];
                    while row_start < h {
                        let rows = plan.window_rows.min(h - row_start);
                        let slice = &mut buf[..rows * width];
                        g.write_rows(row_start, slice);
                        let st = unsafe {
                            multi_stark_cuda_v7_fri_chunk_interp_add_at(
                                self.device_id,
                                self.handle.as_ptr(),
                                slice.as_ptr().cast(),
                                width,
                                row_start,
                                rows,
                                inv_offset,
                                out_off,
                            )
                        };
                        check_cuda(st, "v7 chunked batch host interp add");
                        row_start += rows;
                    }
                }
                out_off += width;
            }
            let scales_raw = [scale_raw];
            let mut raw_out = vec![[0u64; 5]; total_chunked_width];
            let st = unsafe {
                multi_stark_cuda_v7_fri_chunk_interp_finish(
                    self.device_id,
                    self.handle.as_ptr(),
                    raw_out.as_mut_ptr().cast(),
                    total_chunked_width,
                    scales_raw.as_ptr().cast(),
                    1,
                )
            };
            check_cuda(st, "v7 chunked batch pin finish");
            let mut cursor_out = 0usize;
            for &idx in &chunked_indices {
                let w = generators[idx].width();
                results[idx] = Some(
                    raw_out[cursor_out..cursor_out + w]
                        .iter()
                        .map(|words| ext5_from_u64(words))
                        .collect(),
                );
                cursor_out += w;
            }
        }

        results
            .into_iter()
            .map(|r| r.expect("every generated trace evaluated"))
            .collect()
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

    /// Streams rows `0..h` of a host [`RowMajorMatrix`] through bounded GPU
    /// windows to compute `Fp^5` barycentric evaluation at `inv_offset`.
    #[allow(dead_code)]
    pub(crate) fn interpolate_host(
        &mut self,
        mat: &RowMajorMatrix<Val>,
        h: usize,
        inv_offset: usize,
        scale: ExtVal5,
    ) -> Vec<ExtVal5> {
        let width = mat.width();
        if width == 0 {
            return Vec::new();
        }
        let status = unsafe {
            multi_stark_cuda_v7_fri_chunk_interp_begin(self.device_id, self.handle.as_ptr(), width)
        };
        check_cuda(status, "v7 host interp begin");

        let (free_bytes, _) = super::device_memory_info(self.device_id);
        let plan = V7HostWindowPlan::plan(h, width, 64usize << 20, free_bytes);
        let inv_offs = [inv_offset];
        let mut row_start = 0usize;
        while row_start < h {
            let rows = plan.window_rows.min(h - row_start);
            let slice = &mat.values[row_start * width..(row_start + rows) * width];
            let st = unsafe {
                multi_stark_cuda_v7_fri_chunk_interp_add(
                    self.device_id,
                    self.handle.as_ptr(),
                    slice.as_ptr().cast(),
                    width,
                    row_start,
                    rows,
                    inv_offs.as_ptr(),
                    1,
                )
            };
            check_cuda(st, "v7 host interp add");
            row_start += rows;
        }

        let scales_raw = [ext5_to_u64(scale)];
        let mut out_raw = vec![[0u64; 5]; width];
        let st = unsafe {
            multi_stark_cuda_v7_fri_chunk_interp_finish(
                self.device_id,
                self.handle.as_ptr(),
                out_raw.as_mut_ptr().cast(),
                width,
                scales_raw.as_ptr().cast(),
                1,
            )
        };
        check_cuda(st, "v7 host interp finish");
        out_raw.iter().map(|w| ext5_from_u64(w)).collect()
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
        super::multi_stark_cuda_quotient_values_ext5(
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

#[inline]
pub(crate) fn v7_batch_temp_cap(device_id: i32, reserved_extra: usize) -> usize {
    let (free_bytes, _) = super::device_memory_info(device_id);
    free_bytes
        .saturating_sub(super::minimum_free_bytes())
        .saturating_sub(reserved_extra)
        / 2
}

/// Uploads a 1× host matrix to GPU, interleaves uniform odd CSPRNG rows into a
/// `(2 * height) << log_blowup` resident LDE buffer ready for
/// `coset_lde_in_place_batch`, and optionally retains the 1× device trace for
/// Stage-2 graph lookup evaluation.
pub(crate) fn v7_zk_interleave_1x_to_lde(
    device_id: i32,
    mat: &RowMajorMatrix<Val>,
    log_blowup: usize,
    keep_trace: bool,
    seed: &[u8; 32],
    tag: u64,
) -> CudaLde {
    let height = mat.height();
    let width = mat.width();
    let ext_height = (height << 1)
        .checked_shl(u32::try_from(log_blowup).expect("log_blowup exceeds u32"))
        .expect("v7-zk interleaved LDE height overflow");
    let mut handle = core::ptr::null_mut();
    let status = unsafe {
        multi_stark_cuda_v7_zk_interleave_1x_to_lde(
            device_id,
            &mut handle,
            mat.values.as_ptr().cast(),
            height,
            width,
            log_blowup,
            keep_trace,
            seed.as_ptr(),
            tag,
        )
    };
    check_cuda(status, "v7-zk GPU 1x interleave to LDE");
    CudaLde::from_raw(
        device_id,
        NonNull::new(handle).expect("CUDA returned null v7-zk interleaved LDE"),
        ext_height,
        width,
    )
}

/// Allocates a `(coeff_height << log_blowup) × width` resident LDE buffer,
/// fills leading `coeff_height × width` words with uniform `BLAKE2b-512` CSPRNG
/// elements on GPU, and zero-pads the tail for `forward_in_place_batch`.
pub(crate) fn v7_zk_randomizer_lde_prep(
    device_id: i32,
    coeff_height: usize,
    width: usize,
    log_blowup: usize,
    seed: &[u8; 32],
    tag: u64,
) -> CudaLde {
    let lde_height = coeff_height
        .checked_shl(u32::try_from(log_blowup).expect("log_blowup exceeds u32"))
        .expect("v7-zk randomizer LDE height overflow");
    let mut handle = core::ptr::null_mut();
    let status = unsafe {
        multi_stark_cuda_v7_zk_randomizer_lde_prep(
            device_id,
            &mut handle,
            coeff_height,
            width,
            log_blowup,
            seed.as_ptr(),
            tag,
        )
    };
    check_cuda(status, "v7-zk GPU randomizer LDE prep");
    CudaLde::from_raw(
        device_id,
        NonNull::new(handle).expect("CUDA returned null v7-zk randomizer LDE"),
        lde_height,
        width,
    )
}

/// Uploads a 1× host matrix to GPU and interleaves uniform odd CSPRNG rows into
/// a trace-only `2 * height × width` [`CudaLde`] (`trace_values != null`, ZERO
/// `8×` blowup allocation!) for `v7-zk` `RecomputeLde` (`ld = 22..23`).
pub(crate) fn v7_zk_interleave_1x_to_trace(
    device_id: i32,
    mat: &RowMajorMatrix<Val>,
    seed: &[u8; 32],
    tag: u64,
) -> CudaLde {
    let height = mat.height();
    let width = mat.width();
    let base_h = height.checked_shl(1).expect("v7-zk interleaved height overflow");
    let mut handle = core::ptr::null_mut();
    let status = unsafe {
        multi_stark_cuda_v7_zk_interleave_1x_to_trace(
            device_id,
            &mut handle,
            mat.values.as_ptr().cast(),
            height,
            width,
            seed.as_ptr(),
            tag,
        )
    };
    check_cuda(status, "v7-zk GPU 1x interleave to trace");
    CudaLde::from_raw(
        device_id,
        NonNull::new(handle).expect("CUDA returned null v7-zk interleaved trace"),
        base_h,
        width,
    )
}

/// Allocates a `1x` trace-only randomizer `R(X)` (`coeff_height × width`) on GPU
/// for `v7-zk` `RecomputeLde` Quotient commitments (`8×` less VRAM!).
pub(crate) fn v7_zk_randomizer_trace_prep(
    device_id: i32,
    coeff_height: usize,
    width: usize,
    seed: &[u8; 32],
    tag: u64,
) -> CudaLde {
    let mut handle = core::ptr::null_mut();
    let status = unsafe {
        multi_stark_cuda_v7_zk_randomizer_trace_prep(
            device_id,
            &mut handle,
            coeff_height,
            width,
            seed.as_ptr(),
            tag,
        )
    };
    check_cuda(status, "v7-zk GPU randomizer 1x trace prep");
    CudaLde::from_raw(
        device_id,
        NonNull::new(handle).expect("CUDA returned null v7-zk randomizer trace"),
        coeff_height,
        width,
    )
}

/// Extracts `1x` telescoping blinded `v7-zk` shifted quotient slices
/// (`(2 * trace_height) × (5 * 2 * quotient_degree)`) directly from a forward-
/// transformed quotient buffer into a trace-only [`CudaLde`] for `RecomputeLde`!
pub(crate) fn v7_quotient_shifted_coeffs_zk_from_transformed(
    device_id: i32,
    transformed: &CudaLde,
    quotient_degree: usize,
    trace_height: usize,
    seed: &[u8; 32],
    circuit_tag: u64,
) -> CudaLde {
    let num_slices = 2 * quotient_degree;
    let qsize = trace_height * num_slices;
    assert_eq!(transformed.height(), qsize);
    assert_eq!(transformed.width(), V7_EXT5_DEGREE);
    let gen_n = Val::GENERATOR.exp_u64(trace_height as u64);
    let n_inv = Val::ONE.div_2exp_u64(log2_strict_usize(qsize) as u64);
    let weight_step = gen_n.inverse();
    let weights: Vec<Val> = weight_step
        .powers()
        .take(num_slices)
        .map(|w| w * n_inv)
        .collect();
    let mut handle = core::ptr::null_mut();
    let status = unsafe {
        multi_stark_cuda_v7_quotient_shifted_coeffs_zk_from_transformed(
            device_id,
            &mut handle,
            transformed.raw_handle(),
            weights.as_ptr().cast(),
            quotient_degree,
            trace_height,
            raw_u64(gen_n),
            seed.as_ptr(),
            circuit_tag,
        )
    };
    check_cuda(status, "v7-zk quotient 1x shifted coefficients");
    CudaLde::from_raw(
        device_id,
        NonNull::new(handle).expect("CUDA returned null v7-zk quotient 1x shifted coeffs"),
        2 * trace_height,
        V7_EXT5_DEGREE * num_slices,
    )
}

/// Evaluates one circuit's `Fp^5` LogUp stage-2 trace directly into a
/// `(base_h << log_blowup) × (5 * groups)` resident [`CudaLde`] (or a trace-only
/// `base_h × (5 * groups)` handle when `return_trace_only && log_blowup == 0`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn v7_lookup_scan_circuit_v2(
    device_id: i32,
    circuit: &crate::system::Circuit<Val>,
    lookup_values: &crate::lookup::LookupValues<Val>,
    preprocessed_lde: Option<&CudaLde>,
    main_lde: Option<&CudaLde>,
    beta: ExtVal5,
    gamma: ExtVal5,
    log_blowup: usize,
    is_zk: bool,
    apply_first_row_delta_shift: bool,
    zk_seed: Option<&[u8; 32]>,
    zk_tag: u64,
    main_zk_interleaved: bool,
    return_trace_only: bool,
) -> Option<(CudaLde, ExtVal5, bool)> {
    let (height, num_lookups, multiplicities, args, arg_offsets) = lookup_values.cuda_parts();
    let group_size = circuit.lookup_group_size.max(1);
    let groups = num_lookups.div_ceil(group_size).max(1);
    let width = V7_EXT5_DEGREE * groups;
    let base_h = if is_zk { height << 1 } else { height };
    let added_bits = if return_trace_only { 0 } else { log_blowup };
    let extended_height = base_h.checked_shl(u32::try_from(added_bits).ok()?)?;
    let beta_raw = ext5_to_u64(beta);
    let gamma_raw = ext5_to_u64(gamma);
    let zk_seed_ptr = zk_seed.map_or(core::ptr::null(), |s| s.as_ptr());

    let mut handle = core::ptr::null_mut();
    let mut total_raw = [0u64; 5];

    if num_lookups == 0 {
        let status = unsafe {
            multi_stark_cuda_v7_lookup_graph_scan_v2(
                device_id,
                &mut handle,
                total_raw.as_mut_ptr(),
                core::ptr::null(),
                0,
                0,
                core::ptr::null(),
                0,
                core::ptr::null(),
                0,
                core::ptr::null(),
                core::ptr::null(),
                0,
                core::ptr::null(),
                height,
                group_size,
                beta_raw.as_ptr(),
                gamma_raw.as_ptr(),
                added_bits,
                is_zk,
                apply_first_row_delta_shift,
                zk_seed_ptr,
                zk_tag,
                false,
                return_trace_only,
            )
        };
        check_cuda(status, "v7 GPU zero-lookup stage-2 init");
        let lde = CudaLde::from_raw(
            device_id,
            NonNull::new(handle).expect("CUDA returned null v7 lookup LDE"),
            extended_height,
            width,
        );
        return Some((lde, ExtVal5::ZERO, is_zk && !return_trace_only));
    }

    // Prefer graph scan directly from retained 1× device traces (zero LookupValues upload).
    let uses_prep = circuit.graph.lookup_prefix_uses_preprocessed();
    let prep_ready = if !uses_prep {
        Some((core::ptr::null(), core::ptr::null(), 0usize))
    } else if let Some(plde) = preprocessed_lde
        && plde.has_device_trace()
    {
        Some((plde.raw_handle(), core::ptr::null(), plde.width()))
    } else {
        circuit
            .preprocessed
            .as_deref()
            .map(|pp| (core::ptr::null(), pp.values.as_ptr().cast(), pp.width()))
    };

    if let (Some(mlde), Some((prep_handle, prep_host, prep_w))) = (main_lde, prep_ready)
        && mlde.has_device_trace()
        && let Some(encoded) = encode_lookup_nodes(&circuit.graph)
    {
        let status = unsafe {
            multi_stark_cuda_v7_lookup_graph_scan_v2(
                device_id,
                &mut handle,
                total_raw.as_mut_ptr(),
                encoded.nodes.as_ptr().cast(),
                encoded.nodes.len(),
                encoded.slot_count,
                encoded.lookups.as_ptr().cast(),
                encoded.lookups.len(),
                encoded.args.as_ptr(),
                encoded.args.len(),
                prep_handle,
                prep_host,
                prep_w,
                mlde.raw_handle(),
                height,
                group_size,
                beta_raw.as_ptr(),
                gamma_raw.as_ptr(),
                added_bits,
                is_zk,
                apply_first_row_delta_shift,
                zk_seed_ptr,
                zk_tag,
                main_zk_interleaved,
                return_trace_only,
            )
        };
        check_cuda(status, "v7 GPU graph lookup scan");
        let lde = CudaLde::from_raw(
            device_id,
            NonNull::new(handle).expect("CUDA returned null v7 graph lookup LDE"),
            extended_height,
            width,
        );
        return Some((lde, ext5_from_u64(&total_raw), !return_trace_only));
    }

    // Direct fallback from materialized host `LookupValues`.
    if !lookup_values.is_materialized() {
        return None;
    }
    let args_width = *arg_offsets.last()?;
    let status = unsafe {
        multi_stark_cuda_v7_lookup_direct_scan_v2(
            device_id,
            &mut handle,
            total_raw.as_mut_ptr(),
            multiplicities.as_ptr().cast(),
            if args_width == 0 {
                core::ptr::null()
            } else {
                args.as_ptr().cast()
            },
            arg_offsets.as_ptr(),
            height,
            num_lookups,
            args_width,
            group_size,
            beta_raw.as_ptr(),
            gamma_raw.as_ptr(),
            added_bits,
            is_zk,
            apply_first_row_delta_shift,
            zk_seed_ptr,
            zk_tag,
            return_trace_only,
        )
    };
    check_cuda(status, "v7 GPU direct lookup scan");
    let lde = CudaLde::from_raw(
        device_id,
        NonNull::new(handle).expect("CUDA returned null v7 direct lookup LDE"),
        extended_height,
        width,
    );
    Some((lde, ext5_from_u64(&total_raw), !return_trace_only))
}

/// Evaluates one circuit's `Fp^5` quotient directly into the staged region of
/// its output [`CudaLde`] buffer (zero host round-trip).
#[allow(dead_code, clippy::too_many_arguments)]
pub(crate) fn v7_quotient_eval_resident_circuit(
    circuit: &crate::system::Circuit<Val>,
    lookup_publics: &[Val],
    trace_domain: TwoAdicMultiplicativeCoset<Val>,
    quotient_domain: TwoAdicMultiplicativeCoset<Val>,
    prep: Option<&CudaLde>,
    main: &CudaLde,
    s2: &CudaLde,
    delta_rows: Option<&CudaLde>,
    logup_use_first: bool,
    alpha: ExtVal5,
    constraint_count: usize,
    quotient_degree: usize,
    log_blowup: usize,
    is_zk: bool,
) -> CudaLde {
    let qsize = quotient_domain.size();
    let num_slices = if is_zk {
        2 * quotient_degree
    } else {
        quotient_degree
    };
    let trace_height = qsize / num_slices;
    let coeff_height = if is_zk { 2 * trace_height } else { trace_height };
    let lde_height = coeff_height
        .checked_shl(u32::try_from(log_blowup).expect("log_blowup exceeds u32"))
        .expect("v7 quotient LDE height overflow");
    let width = V7_EXT5_DEGREE * num_slices;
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

    let delta: [Val; V7_EXT5_DEGREE] = if delta_rows.is_some() {
        [Val::ZERO; V7_EXT5_DEGREE]
    } else {
        let n = Val::from_usize(trace_domain.size());
        let g = Val::two_adic_generator(trace_domain.size().ilog2() as usize);
        let norm = (n * g).inverse();
        core::array::from_fn(|c| {
            (lookup_publics[3 * V7_EXT5_DEGREE + c] - lookup_publics[2 * V7_EXT5_DEGREE + c]) * norm
        })
    };

    let next_step = qsize / trace_domain.size();
    let plan = encode_quotient_plan(&circuit.graph, circuit.lookup_group_size, V7_EXT5_DEGREE);
    let prep_ptr = prep.map_or(core::ptr::null(), CudaLde::raw_handle);
    let delta_rows_ptr = delta_rows.map_or(core::ptr::null(), CudaLde::raw_handle);
    let mut out_handle = core::ptr::null_mut();
    let status = unsafe {
        multi_stark_cuda_v7_quotient_eval_resident(
            main.device_id(),
            &mut out_handle,
            plan.nodes.as_ptr().cast(),
            plan.nodes.len(),
            plan.slot_count,
            plan.roots.as_ptr().cast(),
            plan.roots.len(),
            plan.lookups.as_ptr().cast(),
            plan.lookups.len(),
            plan.args.as_ptr(),
            plan.args.len(),
            circuit.lookup_group_size,
            prep_ptr,
            main.raw_handle(),
            s2.raw_handle(),
            delta_rows_ptr,
            logup_use_first,
            lookup_publics.as_ptr().cast(),
            lookup_publics.len(),
            raw_u64(selectors.coset_shift),
            raw_u64(selectors.coset_generator),
            raw_u64(selectors.trace_last),
            raw_u64(selectors.vanishing_start),
            raw_u64(selectors.vanishing_step),
            alpha_flat.as_ptr().cast(),
            constraint_count,
            delta.as_ptr().cast(),
            qsize,
            next_step,
            quotient_degree,
            log_blowup,
            is_zk,
        )
    };
    check_cuda(status, "v7 resident Fp^5 quotient eval");
    CudaLde::from_raw(
        main.device_id(),
        NonNull::new(out_handle).expect("CUDA returned null v7 resident quotient LDE"),
        lde_height,
        width,
    )
}

/// Phase B2 (ZK) of deferred `v7-zk` quotient LDE: gathers telescoping blinded
/// shifted slices `[0..2n)` on GPU and zero-pads `[2n..lde_height)` in one batch.
pub(crate) fn v7_quotient_gather_slices_zk_batch(
    device_id: i32,
    ldes: &[&CudaLde],
    quotient_sizes: &[usize],
    quotient_degrees: &[usize],
    log_blowup: usize,
    seed: &[u8; 32],
) {
    if ldes.is_empty() {
        return;
    }
    assert_eq!(ldes.len(), quotient_sizes.len());
    assert_eq!(ldes.len(), quotient_degrees.len());
    let mut weight_cache: std::collections::BTreeMap<(usize, usize), Vec<Val>> =
        std::collections::BTreeMap::new();
    let mut gen_ns = Vec::with_capacity(ldes.len());
    for (&qsize, &qdeg) in quotient_sizes.iter().zip(quotient_degrees.iter()) {
        let num_slices = 2 * qdeg;
        assert_eq!(qsize % num_slices, 0);
        let n = qsize / num_slices;
        let gen_n = Val::GENERATOR.exp_u64(n as u64);
        gen_ns.push(raw_u64(gen_n));
        weight_cache.entry((qsize, qdeg)).or_insert_with(|| {
            let n_inv = Val::ONE.div_2exp_u64(log2_strict_usize(qsize) as u64);
            let weight_step = gen_n.inverse();
            weight_step
                .powers()
                .take(num_slices)
                .map(|w| w * n_inv)
                .collect()
        });
    }
    let handles: Vec<*mut c_void> = ldes
        .iter()
        .map(|lde| {
            assert_eq!(lde.device_id(), device_id);
            lde.raw_handle().cast_mut()
        })
        .collect();
    let weight_ptrs: Vec<*const u64> = quotient_sizes
        .iter()
        .zip(quotient_degrees.iter())
        .map(|(&qsize, &qdeg)| weight_cache[&(qsize, qdeg)].as_ptr().cast())
        .collect();
    let status = unsafe {
        multi_stark_cuda_v7_quotient_gather_slices_zk_batch(
            device_id,
            handles.as_ptr(),
            quotient_sizes.as_ptr(),
            quotient_degrees.as_ptr(),
            weight_ptrs.as_ptr(),
            gen_ns.as_ptr(),
            ldes.len(),
            log_blowup,
            seed.as_ptr(),
        )
    };
    check_cuda(status, "v7-zk batched quotient slice gather");
}

/// Resident GPU barycentric evaluation of committed Stage-1 LDEs at `point`
/// for `stage_1_pinning = true` (zero host LDE materialization or D2H copies!).
pub(crate) fn v7_accelerated_stage_1_pins_from_ldes(
    device_id: i32,
    ldes: &[Option<&CudaLde>],
    log_degrees: &[usize],
    is_zk: bool,
    fixed: &[Option<Vec<ExtVal5>>],
    point: ExtVal5,
) -> Option<crate::pinning::ShardPins<ExtVal5>> {
    if ldes.len() != log_degrees.len() || ldes.len() != fixed.len() || ldes.is_empty() {
        return None;
    }
    let zk_shift = usize::from(is_zk);
    let mut max_log_poly = 0usize;
    let mut total_width = 0usize;
    let mut resident_ldes = Vec::with_capacity(ldes.len());
    for (&maybe_lde, &log_deg) in ldes.iter().zip(log_degrees) {
        let lde = maybe_lde?;
        let log_poly = log_deg + zk_shift;
        let poly_h = 1usize << log_poly;
        if lde.height() < poly_h {
            return None;
        }
        max_log_poly = max_log_poly.max(log_poly);
        total_width = total_width.saturating_add(lde.width());
        resident_ldes.push((lde, log_poly, poly_h));
    }
    let max_poly_h = 1usize << max_log_poly;
    let (free_bytes, _) = super::device_memory_info(device_id);
    let ws_plan = V7FriWorkspacePlan::plan(
        max_poly_h,
        max_poly_h,
        0,
        free_bytes,
        0,
        super::minimum_free_bytes(),
    );
    if !ws_plan.fits_resident {
        return None;
    }
    let _span = tracing::info_span!(
        "stark/v7_stage1_pins_gpu",
        device = device_id,
        matrices = resident_ldes.len(),
        max_poly_h,
        total_width
    )
    .entered();
    let coset = bit_reversed_coset::<Val>(max_log_poly);
    let mut workspace = CudaV7FriWorkspace::new(device_id, &[point], &[max_poly_h], &coset);
    let mut tasks = Vec::with_capacity(resident_ldes.len());
    let mut offset = 0usize;
    for &(lde, log_poly, poly_h) in &resident_ldes {
        let shift_pow = Val::GENERATOR.exp_power_of_2(log_poly);
        let scale = (point.exp_power_of_2(log_poly) - shift_pow)
            * (Val::from_usize(poly_h) * shift_pow).inverse();
        tasks.push(V7InterpolationTask {
            lde: lde.raw_handle(),
            height: poly_h,
            inv_offset: 0,
            output_offset: offset,
            scale: ext5_to_u64(scale),
        });
        offset += lde.width();
    }
    let flat = workspace.interpolate(&tasks, total_width);
    let mut cursor = 0usize;
    let pins = resident_ldes
        .iter()
        .zip(fixed)
        .map(|(&(lde, _, _), fixed_row)| {
            let w = lde.width();
            let mut row = fixed_row.clone().unwrap_or_default();
            row.extend_from_slice(&flat[cursor..cursor + w]);
            cursor += w;
            row
        })
        .collect();
    Some(pins)
}

/// GPU barycentric evaluation of mixed resident + recomputed Stage-1 matrices
/// at `point` for `stage_1_pinning = true` (zero host LDE materialization,
/// direct 1× OOD barycentric for `RecomputeLde` with ZERO NTTs, and non-panicking
/// `None` fallback if VRAM is exhausted).
pub(crate) fn v7_accelerated_stage_1_pins_mixed(
    device_id: i32,
    ldes: &[Option<&CudaLde>],
    recomps: &[Option<&RecomputeLde>],
    log_degrees: &[usize],
    is_zk: bool,
    fixed: &[Option<Vec<ExtVal5>>],
    point: ExtVal5,
) -> Option<crate::pinning::ShardPins<ExtVal5>> {
    if ldes.len() != log_degrees.len()
        || recomps.len() != log_degrees.len()
        || fixed.len() != log_degrees.len()
        || ldes.is_empty()
    {
        return None;
    }
    let zk_shift = usize::from(is_zk);
    let mut max_res_log_poly = 0usize;
    let mut has_resident = false;
    let mut total_res_width = 0usize;
    for pos in 0..log_degrees.len() {
        let log_poly = log_degrees[pos] + zk_shift;
        let poly_h = 1usize << log_poly;
        if let Some(lde) = ldes[pos] {
            if lde.height() < poly_h {
                return None;
            }
            has_resident = true;
            max_res_log_poly = max_res_log_poly.max(log_poly);
            total_res_width = total_res_width.saturating_add(lde.width());
        } else if let Some(src) = recomps[pos] {
            if src.trace_height() != poly_h {
                return None;
            }
        } else {
            return None;
        }
    }

    let mut res_tasks = Vec::new();
    let mut res_offsets: Vec<Option<(usize, usize)>> = vec![None; log_degrees.len()];
    let mut recomp_positions: Vec<usize> = Vec::new();
    let mut recomp_reqs: Vec<(&RecomputeLde, [(ExtVal5, usize, ExtVal5); 1])> = Vec::new();
    let mut offset = 0usize;
    for pos in 0..log_degrees.len() {
        let log_poly = log_degrees[pos] + zk_shift;
        let poly_h = 1usize << log_poly;
        let shift_pow = Val::GENERATOR.exp_power_of_2(log_poly);
        let scale = (point.exp_power_of_2(log_poly) - shift_pow)
            * (Val::from_usize(poly_h) * shift_pow).inverse();
        if let Some(lde) = ldes[pos] {
            res_tasks.push(V7InterpolationTask {
                lde: lde.raw_handle(),
                height: poly_h,
                inv_offset: 0,
                output_offset: offset,
                scale: ext5_to_u64(scale),
            });
            res_offsets[pos] = Some((offset, lde.width()));
            offset += lde.width();
        } else if let Some(src) = recomps[pos] {
            recomp_positions.push(pos);
            recomp_reqs.push((src, [(point, 0, scale)]));
        }
    }

    let mut res_ws = if has_resident {
        let max_poly_h = 1usize << max_res_log_poly;
        let (free_bytes, _) = super::device_memory_info(device_id);
        let ws_plan = V7FriWorkspacePlan::plan(
            max_poly_h,
            max_poly_h,
            0,
            free_bytes,
            0,
            super::minimum_free_bytes(),
        );
        if !ws_plan.fits_resident {
            return None;
        }
        let coset = bit_reversed_coset::<Val>(max_res_log_poly);
        Some(CudaV7FriWorkspace::new(
            device_id,
            &[point],
            &[max_poly_h],
            &coset,
        ))
    } else {
        None
    };

    let flat = if let Some(ws) = res_ws.as_mut() {
        ws.interpolate(&res_tasks, total_res_width)
    } else {
        Vec::new()
    };

    let mut recomp_rows: Vec<Option<Vec<ExtVal5>>> = vec![None; log_degrees.len()];
    if !recomp_reqs.is_empty() {
        let slices: Vec<(&RecomputeLde, &[(ExtVal5, usize, ExtVal5)])> = recomp_reqs
            .iter()
            .map(|(src, arr)| (*src, arr.as_slice()))
            .collect();
        let evaluated =
            try_v7_interpolate_recomputed_batch(device_id, res_ws.as_mut(), &slices)?;
        for (pos, mut rows) in recomp_positions.into_iter().zip(evaluated) {
            recomp_rows[pos] = Some(rows.pop().expect("single point evaluation"));
        }
    }

    let pins = (0..log_degrees.len())
        .map(|pos| {
            let mut row = fixed[pos].clone().unwrap_or_default();
            if let Some((off, w)) = res_offsets[pos] {
                row.extend_from_slice(&flat[off..off + w]);
            } else if let Some(vals) = recomp_rows[pos].as_ref() {
                row.extend_from_slice(vals);
            }
            row
        })
        .collect();
    Some(pins)
}

type V7HostPinWeights = std::sync::Arc<(Vec<[u64; 5]>, ExtVal5)>;

struct V7BatchPinsCache {
    key: (i32, [u64; 5]),
    workspaces: std::collections::HashMap<(usize, u64), (CudaV7FriWorkspace, ExtVal5)>,
    host_weights: std::collections::HashMap<(usize, u64), V7HostPinWeights>,
}

enum V7BatchPinsSlot {
    Inactive,
    Empty,
    Warm(V7BatchPinsCache),
}

std::thread_local! {
    static V7_BATCH_PINS_CACHE: std::cell::RefCell<V7BatchPinsSlot> =
        const { std::cell::RefCell::new(V7BatchPinsSlot::Inactive) };
}

pub(crate) struct V7BatchPinsCacheGuard {
    prev: V7BatchPinsSlot,
}

impl Drop for V7BatchPinsCacheGuard {
    fn drop(&mut self) {
        let prev = core::mem::replace(&mut self.prev, V7BatchPinsSlot::Inactive);
        V7_BATCH_PINS_CACHE.with(|cell| {
            *cell.borrow_mut() = prev;
        });
    }
}

pub(crate) fn enter_v7_batch_pins_cache_scope() -> V7BatchPinsCacheGuard {
    let prev = V7_BATCH_PINS_CACHE.with(|cell| cell.replace(V7BatchPinsSlot::Empty));
    V7BatchPinsCacheGuard { prev }
}

/// Exact 192-bit (`hi * 2^128 + lo`) modular reduction into Goldilocks `Val`
/// (`P = 2^64 - 2^32 + 1`, where `2^64 ≡ 2^32 - 1` and `2^128 ≡ -2^32 mod P`).
#[inline]
fn reduce_u192_goldilocks(lo: u128, hi: u64) -> Val {
    let b = lo.to_le_bytes();
    let a0 = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
    let a1 = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
    Val::new(a0) + Val::new(a1) * Val::new(0xFFFF_FFFF) - Val::new(hi) * Val::new(1u64 << 32)
}

/// Precomputes the `ExtVal5` barycentric weights `x_i / (z - x_i)` as unpacked
/// `[u64; 5]` canonical limbs plus outer normalization factor for
/// `(height, shift, z)` in parallel 4096-row blocks, so every host trace of the
/// same `(height, shift)` across all shards reuses them with zero extra inversions.
fn v7_build_host_barycentric_weights(height: usize, shift: Val, z: ExtVal5) -> V7HostPinWeights {
    let log_n = log2_strict_usize(height);
    let generator = Val::two_adic_generator(log_n);
    const BLOCK_ROWS: usize = 4096;
    let block_rows = BLOCK_ROWS.min(height);
    let mut weights = vec![[0u64; 5]; height];
    weights
        .par_chunks_mut(block_rows)
        .enumerate()
        .for_each(|(block, out_chunk)| {
            let first = block * block_rows;
            let len = out_chunk.len();
            let start = shift * generator.exp_u64(u64::try_from(first).expect("row index fits u64"));
            let mut points = Vec::with_capacity(len);
            let mut diffs = Vec::with_capacity(len);
            let mut cur = start;
            for _ in 0..len {
                points.push(cur);
                diffs.push(z - ExtVal5::from(cur));
                cur *= generator;
            }
            let invs = batch_multiplicative_inverse(&diffs);
            for ((slot, inv), x) in out_chunk.iter_mut().zip(invs).zip(points) {
                *slot = ext5_to_u64(inv * x);
            }
        });
    let shift_pow = shift.exp_power_of_2(log_n);
    let factor = (z.exp_power_of_2(log_n) - ExtVal5::from(shift_pow))
        * ExtVal5::from((Val::from_usize(height) * shift_pow).inverse());
    std::sync::Arc::new((weights, factor))
}

/// Zero-skip 192-bit deferred-accumulation CPU `ExtVal5` barycentric evaluation
/// of a dense host [`RowMajorMatrix<Val>`] using cached unpacked `[u64; 5]`
/// weights: performs ZERO modular reductions inside the inner row loop and skips
/// zero cells immediately, reducing each column's 192-bit limbs only once per
/// Rayon worker thread.
fn v7_evaluate_host_matrix_with_weights(
    mat: &RowMajorMatrix<Val>,
    weights: &[[u64; 5]],
    factor: ExtVal5,
) -> Vec<ExtVal5> {
    let height = mat.height();
    let width = mat.width();
    if width == 0 {
        return Vec::new();
    }
    if height == 0 {
        return vec![<ExtVal5 as PrimeCharacteristicRing>::ZERO; width];
    }
    debug_assert_eq!(weights.len(), height);
    const BLOCK_ROWS: usize = 4096;
    let block_rows = BLOCK_ROWS.min(height);
    let num_blocks = height.div_ceil(block_rows);
    let (sum_lo, sum_hi): (Vec<[u128; 5]>, Vec<[u64; 5]>) = (0..num_blocks)
        .into_par_iter()
        .par_fold_reduce(
            || (vec![[0u128; 5]; width], vec![[0u64; 5]; width]),
            |(mut acc_lo, mut acc_hi), block| {
                let first = block * block_rows;
                let len = block_rows.min(height - first);
                let rows = &mat.values[first * width..(first + len) * width];
                let w_slice = &weights[first..first + len];
                for (row, w) in rows.chunks_exact(width).zip(w_slice) {
                    let w0 = u128::from(w[0]);
                    let w1 = u128::from(w[1]);
                    let w2 = u128::from(w[2]);
                    let w3 = u128::from(w[3]);
                    let w4 = u128::from(w[4]);
                    for (c, &cell) in row.iter().enumerate() {
                        let v = raw_u64(cell);
                        if v == 0 {
                            continue;
                        }
                        let v128 = u128::from(v);
                        let lo = &mut acc_lo[c];
                        let hi = &mut acc_hi[c];
                        let (s0, c0) = lo[0].overflowing_add(v128 * w0);
                        lo[0] = s0;
                        hi[0] += u64::from(c0);
                        let (s1, c1) = lo[1].overflowing_add(v128 * w1);
                        lo[1] = s1;
                        hi[1] += u64::from(c1);
                        let (s2, c2) = lo[2].overflowing_add(v128 * w2);
                        lo[2] = s2;
                        hi[2] += u64::from(c2);
                        let (s3, c3) = lo[3].overflowing_add(v128 * w3);
                        lo[3] = s3;
                        hi[3] += u64::from(c3);
                        let (s4, c4) = lo[4].overflowing_add(v128 * w4);
                        lo[4] = s4;
                        hi[4] += u64::from(c4);
                    }
                }
                (acc_lo, acc_hi)
            },
            |(mut l_lo, mut l_hi), (r_lo, r_hi)| {
                for c in 0..width {
                    for k in 0..5 {
                        let (s, carry) = l_lo[c][k].overflowing_add(r_lo[c][k]);
                        l_lo[c][k] = s;
                        l_hi[c][k] = l_hi[c][k].wrapping_add(r_hi[c][k]).wrapping_add(u64::from(carry));
                    }
                }
                (l_lo, l_hi)
            },
        );
    (0..width)
        .map(|c| {
            let coeffs = [
                reduce_u192_goldilocks(sum_lo[c][0], sum_hi[c][0]),
                reduce_u192_goldilocks(sum_lo[c][1], sum_hi[c][1]),
                reduce_u192_goldilocks(sum_lo[c][2], sum_hi[c][2]),
                reduce_u192_goldilocks(sum_lo[c][3], sum_hi[c][3]),
                reduce_u192_goldilocks(sum_lo[c][4], sum_hi[c][4]),
            ];
            ExtVal5::from_basis_coefficients_slice(&coeffs).expect("ext5 basis") * factor
        })
        .collect()
}

/// GPU-accelerated `ExtVal5` barycentric evaluation of stage-1 witness traces
/// (both [`TraceSource::Host`] and [`TraceSource::Generated`]) at pinning point
/// `point`, overlapping GPU `Generated` evaluation with SIMD CPU `Host`
/// evaluation via `std::thread::scope` and caching one [`CudaV7FriWorkspace`] per
/// `(height, shift)` across all shards inside [`super::enter_batch_pins_cache_scope`].
pub(crate) fn v7_accelerated_witness_pins(
    device_id: i32,
    traces: &[crate::witness::TraceSource<Val>],
    shifts: &[Val],
    fixed: &[Option<Vec<ExtVal5>>],
    point: ExtVal5,
) -> Option<crate::pinning::ShardPins<ExtVal5>> {
    const MIN_GPU_PIN_ROWS: usize = 1 << 10;
    let is_gpu_gen = |t: &crate::witness::TraceSource<Val>| match t {
        crate::witness::TraceSource::Generated(g) => {
            g.as_host_matrix().is_none() && g.height() >= MIN_GPU_PIN_ROWS && g.width() > 0
        }
        crate::witness::TraceSource::Host(_) => false,
    };
    let has_eligible = traces.iter().any(|t| match t {
        crate::witness::TraceSource::Host(mat) => mat.height() >= 1024 && mat.width() > 0,
        crate::witness::TraceSource::Generated(g) => {
            g.height() >= MIN_GPU_PIN_ROWS && g.width() > 0
        }
    });
    if !has_eligible {
        return None;
    }

    let cache_key = (device_id, ext5_to_u64(point));
    fn get_or_build_ws(
        workspaces: &mut std::collections::HashMap<(usize, u64), (CudaV7FriWorkspace, ExtVal5)>,
        device_id: i32,
        point: ExtVal5,
        height: usize,
        shift: Val,
    ) -> &mut (CudaV7FriWorkspace, ExtVal5) {
        let key = (height, raw_u64(shift));
        workspaces.entry(key).or_insert_with(|| {
            let log_n = log2_strict_usize(height);
            let g = Val::two_adic_generator(log_n);
            let mut coset = vec![Val::ZERO; height];
            const COSET_CHUNK: usize = 1 << 14;
            if height >= COSET_CHUNK * 2 {
                coset
                    .par_chunks_mut(COSET_CHUNK)
                    .enumerate()
                    .for_each(|(idx, chunk)| {
                        let mut cur = shift * g.exp_u64((idx * COSET_CHUNK) as u64);
                        for slot in chunk {
                            *slot = cur;
                            cur *= g;
                        }
                    });
            } else {
                let mut cur = shift;
                for slot in &mut coset {
                    *slot = cur;
                    cur *= g;
                }
            }
            let ws = CudaV7FriWorkspace::new(device_id, &[point], &[height], &coset);
            let shift_pow = shift.exp_power_of_2(log_n);
            let scale = (point.exp_power_of_2(log_n) - ExtVal5::from(shift_pow))
                * ExtVal5::from((Val::from_usize(height) * shift_pow).inverse());
            (ws, scale)
        })
    }

    let eval_with = |workspaces: &mut std::collections::HashMap<
        (usize, u64),
        (CudaV7FriWorkspace, ExtVal5),
    >,
                     host_weights: &mut std::collections::HashMap<(usize, u64), V7HostPinWeights>| {
        let mut gpu_indices = Vec::new();
        let mut cpu_items: Vec<(usize, Option<V7HostPinWeights>)> = Vec::new();
        for (idx, trace) in traces.iter().enumerate() {
            if is_gpu_gen(trace) {
                gpu_indices.push(idx);
            } else {
                let host_mat = match trace {
                    crate::witness::TraceSource::Host(mat) => Some(mat),
                    crate::witness::TraceSource::Generated(g) => g.as_host_matrix(),
                };
                let cached_w = host_mat.and_then(|mat| {
                    let h = mat.height();
                    if h == 0 || mat.width() == 0 {
                        return None;
                    }
                    let shift = shifts[idx];
                    let entry = host_weights
                        .entry((h, raw_u64(shift)))
                        .or_insert_with(|| v7_build_host_barycentric_weights(h, shift, point));
                    Some(std::sync::Arc::clone(entry))
                });
                cpu_items.push((idx, cached_w));
            }
        }

        // Overlap GPU device-generated trace evaluation (on the caller thread so
        // `CudaV7FriWorkspace` stays on its owning thread/stream) with 32-core
        // SIMD CPU host-matrix evaluation using cached barycentric weights!
        let diag = super::memory_diagnostics_enabled();
        let (gpu_results, cpu_results) = std::thread::scope(|scope| {
            let cpu_handle = (!cpu_items.is_empty()).then(|| {
                scope.spawn(|| {
                    let t_cpu = std::time::Instant::now();
                    let mut out = Vec::with_capacity(cpu_items.len());
                    for &(idx, ref cached_w) in &cpu_items {
                        let shift = shifts[idx];
                        let vals = match &traces[idx] {
                            crate::witness::TraceSource::Host(mat) => {
                                if let Some(wf) = cached_w.as_ref() {
                                    v7_evaluate_host_matrix_with_weights(mat, &wf.0, wf.1)
                                } else {
                                    vec![<ExtVal5 as PrimeCharacteristicRing>::ZERO; mat.width()]
                                }
                            }
                            crate::witness::TraceSource::Generated(generator) => {
                                if let Some(mat) = generator.as_host_matrix() {
                                    if let Some(wf) = cached_w.as_ref() {
                                        v7_evaluate_host_matrix_with_weights(mat, &wf.0, wf.1)
                                    } else {
                                        vec![
                                            <ExtVal5 as PrimeCharacteristicRing>::ZERO;
                                            mat.width()
                                        ]
                                    }
                                } else {
                                    crate::pinning::evaluate_generated(
                                        generator.as_ref(),
                                        shift,
                                        point,
                                        crate::pinning::PIN_TILE_CELLS,
                                    )
                                }
                            }
                        };
                        out.push((idx, vals));
                    }
                    (out, t_cpu.elapsed().as_secs_f64())
                })
            });
            let t_gpu = std::time::Instant::now();
            let mut gpu_out = Vec::with_capacity(gpu_indices.len());
            // Group GPU-generated traces by `(height, shift)` and evaluate each
            // group in ONE batched kernel launch + ONE sync instead of per-circuit!
            let mut gpu_groups: std::collections::BTreeMap<(usize, u64), (Val, Vec<usize>)> =
                std::collections::BTreeMap::new();
            for &idx in &gpu_indices {
                let shift = shifts[idx];
                let crate::witness::TraceSource::Generated(generator) = &traces[idx] else {
                    unreachable!();
                };
                gpu_groups
                    .entry((generator.height(), raw_u64(shift)))
                    .or_insert_with(|| (shift, Vec::new()))
                    .1
                    .push(idx);
            }
            for ((height, _), (shift, grp_indices)) in gpu_groups {
                let (ws, scale) = get_or_build_ws(workspaces, device_id, point, height, shift);
                let gens: Vec<&dyn crate::witness::TraceGenerator<Val>> = grp_indices
                    .iter()
                    .map(|&idx| match &traces[idx] {
                        crate::witness::TraceSource::Generated(g) => g.as_ref(),
                        crate::witness::TraceSource::Host(_) => unreachable!(),
                    })
                    .collect();
                let batch_vals = ws.interpolate_generated_batch(&gens, height, 0, *scale);
                for (idx, vals) in grp_indices.into_iter().zip(batch_vals) {
                    gpu_out.push((idx, vals));
                }
            }
            let gpu_s = t_gpu.elapsed().as_secs_f64();
            let (cpu_out, cpu_s) = cpu_handle.map_or_else(
                || (Vec::new(), 0.0),
                |h| h.join().expect("v7 host pin evaluation panicked"),
            );
            if diag {
                eprintln!(
                    "[multi-stark/cuda] v7 pins: gpu_mats={} gpu={:.3}s cpu_mats={} cpu={:.3}s",
                    gpu_indices.len(),
                    gpu_s,
                    cpu_items.len(),
                    cpu_s,
                );
            }
            (gpu_out, cpu_out)
        });

        let mut merged: Vec<Option<Vec<ExtVal5>>> = (0..traces.len()).map(|_| None).collect();
        for (idx, vals) in gpu_results {
            merged[idx] = Some(vals);
        }
        for (idx, vals) in cpu_results {
            merged[idx] = Some(vals);
        }
        merged
            .into_iter()
            .zip(fixed)
            .map(|(vals, fixed_row)| {
                let mut row = fixed_row.clone().unwrap_or_default();
                row.extend(vals.expect("every trace pinned"));
                row
            })
            .collect()
    };

    let scoped = V7_BATCH_PINS_CACHE.with(|cell| {
        let mut slot = cell.borrow_mut();
        match &mut *slot {
            V7BatchPinsSlot::Inactive => None,
            V7BatchPinsSlot::Empty => {
                let mut cache = V7BatchPinsCache {
                    key: cache_key,
                    workspaces: std::collections::HashMap::new(),
                    host_weights: std::collections::HashMap::new(),
                };
                let pins = eval_with(&mut cache.workspaces, &mut cache.host_weights);
                *slot = V7BatchPinsSlot::Warm(cache);
                Some(pins)
            }
            V7BatchPinsSlot::Warm(cache) => {
                if cache.key != cache_key {
                    *cache = V7BatchPinsCache {
                        key: cache_key,
                        workspaces: std::collections::HashMap::new(),
                        host_weights: std::collections::HashMap::new(),
                    };
                }
                Some(eval_with(&mut cache.workspaces, &mut cache.host_weights))
            }
        }
    });
    if let Some(pins) = scoped {
        return Some(pins);
    }
    let mut local_workspaces = std::collections::HashMap::new();
    let mut local_weights = std::collections::HashMap::new();
    Some(eval_with(&mut local_workspaces, &mut local_weights))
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
    let device_id = codeword.device_id();
    let mut commits = Vec::new();
    let mut rounds = Vec::new();
    let mut log_arities = Vec::new();
    let mut commit_pow_witnesses = Vec::new();
    let final_height = params.blowup() * params.final_poly_len();

    let diag = super::memory_diagnostics_enabled();
    let t_fri_cf = std::time::Instant::now();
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
            .in_scope(|| params.mmcs.commit_cuda_v7_fri(codeword, log_arity));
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
    let commit_fold_s = t_fri_cf.elapsed().as_secs_f64();
    let t_grind = std::time::Instant::now();
    let query_pow_witness = tracing::info_span!("stark/fri_query_grind")
        .in_scope(|| challenger.grind(params.query_proof_of_work_bits));
    let grind_s = t_grind.elapsed().as_secs_f64();
    let query_indices = iter::repeat_with(|| challenger.sample_bits(log_global_max_height))
        .take(params.num_queries)
        .collect_vec();

    // Open FRI commit rounds FIRST and release their device codewords + Merkle
    // trees before `input_openings` regenerates truncated input Merkle subtrees
    // on GPU — `commit_phase_openings` only depends on `rounds`, `log_arities`,
    // and `query_indices` (already sampled), so this frees ~40 GiB of VRAM at
    // 2^29 scale with bit-for-bit identical proofs.
    let t_cm_open = std::time::Instant::now();
    let mut current_indices = query_indices.clone();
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
            .collect_vec()
    });
    drop(rounds);
    // Only trim CUDA's async mempool and host heaps before `input_openings`
    // at extreme scale (`>= 2^27` rows) or tight VRAM (`< 16 GiB` free), so
    // normal shards avoid a per-shard `cudaDeviceSynchronize()` + `cudaMemPoolTrimTo(0)`
    // + `mi_collect(true)` stall.
    if log_global_max_height >= 27
        || super::device_memory_info(device_id).0 < (16usize << 30)
    {
        super::release_device_memory();
        super::trim_host_heaps();
    }
    let cm_open_s = t_cm_open.elapsed().as_secs_f64();

    let t_in_open = std::time::Instant::now();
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
    let in_open_s = t_in_open.elapsed().as_secs_f64();
    if diag {
        eprintln!(
            "[multi-stark/cuda] v7 FRI commit+open: max_h={} commit_fold={:.3}s grind={:.3}s in_open={:.3}s cm_open={:.3}s",
            1usize << log_global_max_height,
            commit_fold_s,
            grind_s,
            in_open_s,
            cm_open_s,
        );
    }

    FriProof {
        commit_phase_commits: commits,
        commit_pow_witnesses,
        input_openings,
        commit_phase_openings,
        final_poly,
        query_pow_witness,
    }
}

/// Builds a natural-order coset `coset[j] = shift * omega_n^j` (`j = 0..height`)
/// in parallel 16K-row chunks for direct `1×` OOD barycentric evaluation.
fn v7_build_natural_coset(height: usize, shift: Val) -> Vec<Val> {
    let log_n = log2_strict_usize(height);
    let g = Val::two_adic_generator(log_n);
    let mut coset = vec![Val::ZERO; height];
    const CHUNK: usize = 1 << 14;
    if height >= CHUNK * 2 {
        coset
            .par_chunks_mut(CHUNK)
            .enumerate()
            .for_each(|(idx, chunk)| {
                let mut cur = shift * g.exp_u64((idx * CHUNK) as u64);
                for slot in chunk {
                    *slot = cur;
                    cur *= g;
                }
            });
    } else {
        let mut cur = shift;
        for slot in &mut coset {
            *slot = cur;
            cur *= g;
        }
    }
    coset
}

/// Evaluates `P_col(z) = sum_{r=0}^{n-1} c[r, col] * u^r` on a host-resident
/// 1× shifted-coefficient matrix using 192-bit deferred accumulation (ZERO NTTs).
fn v7_eval_host_shifted_coeffs(mat: &RowMajorMatrix<Val>, u: ExtVal5) -> Vec<ExtVal5> {
    let height = mat.height();
    let width = mat.width();
    if width == 0 {
        return Vec::new();
    }
    if height == 0 {
        return vec![<ExtVal5 as PrimeCharacteristicRing>::ZERO; width];
    }
    const BLOCK_ROWS: usize = 4096;
    let block_rows = BLOCK_ROWS.min(height);
    let mut weights = vec![[0u64; 5]; height];
    weights
        .par_chunks_mut(block_rows)
        .enumerate()
        .for_each(|(blk, chunk)| {
            let mut cur = u.exp_u64((blk * block_rows) as u64);
            for slot in chunk {
                *slot = ext5_to_u64(cur);
                cur *= u;
            }
        });
    v7_evaluate_host_matrix_with_weights(mat, &weights, <ExtVal5 as PrimeCharacteristicRing>::ONE)
}

/// Fallback OOD evaluation of a recomputed LDE via block 0 (`trace_height` rows)
/// used only on the negligible degenerate case where an OOD point lies directly
/// on the 1× trace coset `d_s * H_n`.
fn try_v7_interpolate_recomputed_block0(
    workspace: &mut CudaV7FriWorkspace,
    source: &RecomputeLde,
    unknown: &[(usize, ExtVal5)],
) -> Option<Vec<Vec<ExtVal5>>> {
    let mut evaluated: Vec<Vec<ExtVal5>> = unknown
        .iter()
        .map(|_| Vec::with_capacity(source.width()))
        .collect();
    if unknown.is_empty() {
        return Some(evaluated);
    }
    let poly_h = source.trace_height();
    let ok = source.try_for_each_panel(0, 0, |_, lde| {
        let mut tasks = Vec::with_capacity(unknown.len());
        for (pos, &(inv_offset, scale)) in unknown.iter().enumerate() {
            tasks.push(V7InterpolationTask {
                lde: lde.raw_handle(),
                height: poly_h,
                inv_offset,
                output_offset: pos * lde.width(),
                scale: ext5_to_u64(scale),
            });
        }
        let flat = workspace.interpolate(&tasks, unknown.len() * lde.width());
        for (row, chunk) in evaluated.iter_mut().zip(flat.chunks_exact(lde.width())) {
            row.extend_from_slice(chunk);
        }
    });
    ok.then_some(evaluated)
}

/// Direct `1×` OOD `Fp^5` evaluation for a batch of [`RecomputeLde`] matrices
/// with **ZERO NTTs**:
///   - `shifted_coeffs` (Device): batched `multi_stark_cuda_v7_eval_shifted_coeffs_batch`
///     (`P(z) = sum_r c[r] * (z / shift)^r`, pairing `(zeta, zeta*g)` in 1 pass!).
///   - `shifted_coeffs` (Host): 192-bit deferred Vandermonde accumulation on Rayon.
///   - Evaluation-basis (Device): batched `interpolate_device_traces` grouped by
///     `(trace_height, d_s = GENERATOR / shift)` directly on the `1×` trace!
///   - Evaluation-basis (Host): cached host barycentric weights on Rayon.
///   - Degenerate `z^n == d_s^n`: exact fallback to `block_panel(0, 0)`.
fn try_v7_interpolate_recomputed_batch(
    device_id: i32,
    mut fallback_ws: Option<&mut CudaV7FriWorkspace>,
    requests: &[(&RecomputeLde, &[(ExtVal5, usize, ExtVal5)])],
) -> Option<Vec<Vec<Vec<ExtVal5>>>> {
    let mut results: Vec<Vec<Option<Vec<ExtVal5>>>> = requests
        .iter()
        .map(|(_, pts)| vec![None; pts.len()])
        .collect();

    // Bucket A: device-backed `shifted_coeffs` (Quotient / R(X) RecomputeLde).
    let mut shifted_dev_handles: Vec<*const c_void> = Vec::new();
    let mut shifted_dev_heights: Vec<usize> = Vec::new();
    let mut shifted_dev_us: Vec<[u64; 5]> = Vec::new();
    let mut shifted_dev_offsets: Vec<usize> = Vec::new();
    let mut shifted_dev_meta: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut shifted_dev_total_out = 0usize;

    // Bucket B: host-backed `shifted_coeffs`.
    let mut shifted_host: Vec<(usize, usize, &RowMajorMatrix<Val>, ExtVal5)> = Vec::new();

    // Bucket C1: device-backed evaluation-basis, grouped by `(poly_h, raw_u64(d_s))`.
    type DevTraceKey = (usize, u64);
    type DevTraceItem<'a> = (usize, usize, &'a CudaLde, ExtVal5);
    let mut eval_dev_groups: std::collections::BTreeMap<DevTraceKey, (Val, Vec<DevTraceItem<'_>>)> =
        std::collections::BTreeMap::new();

    // Bucket C2: host-backed evaluation-basis, grouped by `(poly_h, raw_u64(d_s), ext5_to_u64(pt))`.
    type HostEvalKey = (usize, u64, [u64; 5]);
    type HostEvalItem<'a> = (usize, usize, &'a RowMajorMatrix<Val>);
    let mut eval_host_groups: std::collections::BTreeMap<
        HostEvalKey,
        (Val, ExtVal5, Vec<HostEvalItem<'_>>),
    > = std::collections::BTreeMap::new();

    // Bucket D: degenerate `z^n == d_s^n` fallback.
    let mut degenerate: Vec<(usize, usize, &RecomputeLde, usize, ExtVal5)> = Vec::new();

    for (req_idx, &(source, pts)) in requests.iter().enumerate() {
        let poly_h = source.trace_height();
        let lh = log2_strict_usize(poly_h);
        if source.is_shifted_coeffs() {
            let shift_inv = source.shift().inverse();
            if let Some(dev) = source.device_trace_handle() {
                let w = dev.width();
                for (pt_pos, &(pt, _, _)) in pts.iter().enumerate() {
                    let u = pt * shift_inv;
                    shifted_dev_handles.push(dev.raw_handle());
                    shifted_dev_heights.push(poly_h);
                    shifted_dev_us.push(ext5_to_u64(u));
                    shifted_dev_offsets.push(shifted_dev_total_out);
                    shifted_dev_meta.push((req_idx, pt_pos, shifted_dev_total_out, w));
                    shifted_dev_total_out += w;
                }
            } else {
                let host = source.trace();
                for (pt_pos, &(pt, _, _)) in pts.iter().enumerate() {
                    shifted_host.push((req_idx, pt_pos, host, pt * shift_inv));
                }
            }
        } else {
            let d_s = Val::GENERATOR / source.shift();
            let d_s_pow = d_s.exp_power_of_2(lh);
            for (pt_pos, &(pt, inv_offset, fallback_scale)) in pts.iter().enumerate() {
                if pt.exp_power_of_2(lh) == ExtVal5::from(d_s_pow) {
                    degenerate.push((req_idx, pt_pos, source, inv_offset, fallback_scale));
                    continue;
                }
                if let Some(dev) = source.device_trace_handle() {
                    eval_dev_groups
                        .entry((poly_h, raw_u64(d_s)))
                        .or_insert_with(|| (d_s, Vec::new()))
                        .1
                        .push((req_idx, pt_pos, dev, pt));
                } else {
                    let host = source.trace();
                    eval_host_groups
                        .entry((poly_h, raw_u64(d_s), ext5_to_u64(pt)))
                        .or_insert_with(|| (d_s, pt, Vec::new()))
                        .2
                        .push((req_idx, pt_pos, host));
                }
            }
        }
    }

    // Execute Bucket A: direct GPU shifted-coeffs evaluation (ZERO NTTs).
    if !shifted_dev_handles.is_empty() {
        let mut raw_out = vec![[0u64; 5]; shifted_dev_total_out];
        let status = unsafe {
            multi_stark_cuda_v7_eval_shifted_coeffs_batch(
                device_id,
                raw_out.as_mut_ptr().cast(),
                shifted_dev_total_out,
                shifted_dev_handles.as_ptr(),
                shifted_dev_heights.as_ptr(),
                shifted_dev_us.as_ptr().cast(),
                shifted_dev_offsets.as_ptr(),
                shifted_dev_handles.len(),
            )
        };
        if status != 0 {
            return None;
        }
        for (req_idx, pt_pos, off, w) in shifted_dev_meta {
            results[req_idx][pt_pos] = Some(
                raw_out[off..off + w]
                    .iter()
                    .map(|words| ext5_from_u64(words))
                    .collect(),
            );
        }
    }

    // Execute Bucket B: host shifted-coeffs Vandermonde evaluation.
    for (req_idx, pt_pos, host, u) in shifted_host {
        results[req_idx][pt_pos] = Some(v7_eval_host_shifted_coeffs(host, u));
    }

    // Execute Bucket C1: direct GPU 1× trace barycentric grouped by `(poly_h, d_s)`.
    for ((poly_h, _), (d_s, items)) in eval_dev_groups {
        let lh = log2_strict_usize(poly_h);
        let d_s_pow = d_s.exp_power_of_2(lh);
        let inv_h_ds = (Val::from_usize(poly_h) * d_s_pow).inverse();
        let mut unique_pts: Vec<ExtVal5> = Vec::new();
        let mut pt_inv_offsets: LinearMap<ExtVal5, usize> = LinearMap::new();
        for &(_, _, _, pt) in &items {
            if pt_inv_offsets.get(&pt).is_none() {
                pt_inv_offsets.insert(pt, unique_pts.len() * poly_h);
                unique_pts.push(pt);
            }
        }
        let counts = vec![poly_h; unique_pts.len()];
        let (free_bytes, _) = super::device_memory_info(device_id);
        let ws_plan = V7FriWorkspacePlan::plan(
            poly_h,
            unique_pts.len().saturating_mul(poly_h),
            0,
            free_bytes,
            0,
            super::minimum_free_bytes(),
        );
        if !ws_plan.fits_resident {
            return None;
        }
        let coset = v7_build_natural_coset(poly_h, d_s);
        let mut trace_ws = CudaV7FriWorkspace::new(device_id, &unique_pts, &counts, &coset);
        let mut tasks = Vec::with_capacity(items.len());
        let mut meta = Vec::with_capacity(items.len());
        let mut out_cursor = 0usize;
        for (req_idx, pt_pos, dev, pt) in items {
            let w = dev.width();
            let scale = (pt.exp_power_of_2(lh) - ExtVal5::from(d_s_pow)) * inv_h_ds;
            tasks.push(V7InterpolationTask {
                lde: dev.raw_handle(),
                height: poly_h,
                inv_offset: *pt_inv_offsets.get(&pt).unwrap(),
                output_offset: out_cursor,
                scale: ext5_to_u64(scale),
            });
            meta.push((req_idx, pt_pos, out_cursor, w));
            out_cursor += w;
        }
        let flat = trace_ws.interpolate_device_traces(&tasks, out_cursor);
        for (req_idx, pt_pos, off, w) in meta {
            results[req_idx][pt_pos] = Some(flat[off..off + w].to_vec());
        }
    }

    // Execute Bucket C2: host 1× trace barycentric grouped by `(poly_h, d_s, pt)`.
    for ((poly_h, _, _), (d_s, pt, items)) in eval_host_groups {
        let wf = v7_build_host_barycentric_weights(poly_h, d_s, pt);
        for (req_idx, pt_pos, host) in items {
            results[req_idx][pt_pos] = Some(v7_evaluate_host_matrix_with_weights(host, &wf.0, wf.1));
        }
    }

    // Execute Bucket D: degenerate `z^n == d_s^n` fallback via block 0.
    for (req_idx, pt_pos, source, inv_offset, fallback_scale) in degenerate {
        let ws = fallback_ws.as_deref_mut()?;
        let mut rows = try_v7_interpolate_recomputed_block0(ws, source, &[(inv_offset, fallback_scale)])?;
        results[req_idx][pt_pos] = Some(rows.pop().unwrap());
    }

    Some(
        results
            .into_iter()
            .map(|r| r.into_iter().map(Option::unwrap).collect())
            .collect(),
    )
}

/// Direct `1×` OOD `Fp^5` evaluation for [`RecomputeLde`] matrices in FRI
/// `open_with_known` (ZERO NTTs; falls back to block 0 if VRAM is tight).
pub(crate) fn v7_interpolate_recomputed_batch(
    device_id: i32,
    fallback_ws: &mut CudaV7FriWorkspace,
    requests: &[(&RecomputeLde, &[(ExtVal5, usize, ExtVal5)])],
) -> Vec<Vec<Vec<ExtVal5>>> {
    if let Some(out) = try_v7_interpolate_recomputed_batch(device_id, Some(fallback_ws), requests) {
        return out;
    }
    requests
        .iter()
        .map(|&(source, pts)| {
            let params: Vec<(usize, ExtVal5)> = pts.iter().map(|&(_, inv, sc)| (inv, sc)).collect();
            try_v7_interpolate_recomputed_block0(fallback_ws, source, &params)
                .expect("recomputed LDE block0 OOD interpolation failed under VRAM pressure")
        })
        .collect()
}

pub(crate) type V7RecomputedReduction<'a> = (&'a RecomputeLde, usize, Vec<(usize, ExtVal5, ExtVal5)>);

/// Reduces recomputed LDEs into `gpu_reduced` over `Fp^5`, combining their 1×
/// traces per opening point into `5` base columns (one NTT per point instead of
/// one per column) whenever VRAM admits the combined buffer, and falling back
/// to per-panel reduction otherwise.
pub(crate) fn v7_reduce_recomputed(
    workspace: &mut CudaV7FriWorkspace,
    gpu_reduced: &mut [Option<CudaV7ReducedOpening>],
    jobs: &[V7RecomputedReduction<'_>],
    col_weights: &[ExtVal5],
) {
    if jobs.is_empty() {
        return;
    }
    let mut handled = vec![false; jobs.len()];
    for first in 0..jobs.len() {
        if handled[first] {
            continue;
        }
        let (lead, log_height, _) = &jobs[first];
        let group: Vec<usize> = (first..jobs.len())
            .filter(|&m| {
                let (src, mlh, _) = &jobs[m];
                !handled[m]
                    && mlh == log_height
                    && src.trace_height() == lead.trace_height()
                    && src.shift() == lead.shift()
                    && src.is_shifted_coeffs() == lead.is_shifted_coeffs()
            })
            .collect();
        for &m in &group {
            handled[m] = true;
        }
        if !v7_reduce_combined(workspace, gpu_reduced, jobs, &group, col_weights) {
            v7_reduce_regenerated(workspace, gpu_reduced, jobs, &group, col_weights);
        }
    }
}

fn v7_reduce_combined(
    workspace: &mut CudaV7FriWorkspace,
    gpu_reduced: &mut [Option<CudaV7ReducedOpening>],
    jobs: &[V7RecomputedReduction<'_>],
    group: &[usize],
    col_weights: &[ExtVal5],
) -> bool {
    let lead = jobs[group[0]].0;
    let log_height = jobs[group[0]].1;
    let is_shifted = lead.is_shifted_coeffs();
    let zero_gl = [Goldilocks::ZERO; V7_EXT5_DEGREE];
    let mut slot_offsets: Vec<usize> = Vec::new();
    let mut slot_y_acc: Vec<ExtVal5> = Vec::new();
    let mut unique: Vec<(&RecomputeLde, Vec<(usize, [Goldilocks; 5], [Goldilocks; 5])>)> =
        Vec::new();
    for &member in group {
        let (source, _, entries) = &jobs[member];
        let pos = unique
            .iter()
            .position(|(cand, _)| cand.same_lde(source))
            .unwrap_or_else(|| {
                unique.push((source, Vec::new()));
                unique.len() - 1
            });
        for &(inv_offset, rv, w_open) in entries {
            let slot = slot_offsets
                .iter()
                .position(|&c| c == inv_offset)
                .unwrap_or_else(|| {
                    slot_offsets.push(inv_offset);
                    if is_shifted {
                        slot_y_acc.push(ExtVal5::ZERO);
                    }
                    slot_offsets.len() - 1
                });
            let off_gl: [Goldilocks; 5] = ext5_to_u64(w_open).map(Goldilocks::new);
            if is_shifted {
                slot_y_acc[slot] += w_open * rv;
                unique[pos].1.push((slot, off_gl, zero_gl));
            } else {
                let rv_gl: [Goldilocks; 5] = ext5_to_u64(rv).map(Goldilocks::new);
                unique[pos].1.push((slot, off_gl, rv_gl));
            }
        }
    }
    if slot_offsets.is_empty() {
        return true;
    }
    let trace_height = lead.trace_height();
    let combined_bytes = slot_offsets
        .len()
        .saturating_mul(trace_height)
        .saturating_mul(V7_EXT5_DEGREE * size_of::<Goldilocks>());
    let max_host_width = unique
        .iter()
        .filter(|(src, _)| !src.is_device_backed())
        .map(|(src, _)| src.width())
        .max()
        .unwrap_or(0);
    let staging_bytes = (trace_height * max_host_width * size_of::<Goldilocks>()).min(512 << 20);
    let (free, _) = super::device_memory_info(lead.device_id());
    if combined_bytes
        .saturating_add(staging_bytes)
        .saturating_add(super::minimum_free_bytes())
        .saturating_add(1usize << 30)
        > free
    {
        return false;
    }
    if super::memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] v7 FRI reduction from combined traces: matrices={} points={} trace_height={trace_height} lde_height={}",
            unique.len(),
            slot_offsets.len(),
            lead.height(),
        );
    }
    let mut col_weights_flat = Vec::with_capacity(col_weights.len() * V7_EXT5_DEGREE);
    for &w in col_weights {
        for word in ext5_to_u64(w) {
            col_weights_flat.push(Goldilocks::new(word));
        }
    }

    let basis: [ExtVal5; V7_EXT5_DEGREE] = core::array::from_fn(|coord| {
        let mut raw = [0u64; 5];
        raw[coord] = 1;
        ext5_from_u64(&raw)
    });
    let zero_y = ext5_to_u64(ExtVal5::ZERO);
    let one_off = ext5_to_u64(<ExtVal5 as PrimeCharacteristicRing>::ONE);

    let dev_items: Vec<(&CudaLde, Vec<CombineTerm<'_>>)> = unique
        .iter()
        .filter_map(|(src, terms)| {
            let dev = src.device_trace_handle()?;
            let ct = terms
                .iter()
                .map(|(slot, off, y)| CombineTerm {
                    slot: *slot,
                    offset: off.as_slice(),
                    y: y.as_slice(),
                })
                .collect();
            Some((dev, ct))
        })
        .collect();
    let host_items: Vec<(&RowMajorMatrix<Goldilocks>, Vec<CombineTerm<'_>>)> = unique
        .iter()
        .filter_map(|(src, terms)| {
            let host = src.as_host_trace()?;
            let ct = terms
                .iter()
                .map(|(slot, off, y)| CombineTerm {
                    slot: *slot,
                    offset: off.as_slice(),
                    y: y.as_slice(),
                })
                .collect();
            Some((&**host, ct))
        })
        .collect();

    // Fast path (`R6`): when every matrix in this height group is device-backed,
    // keep the combined 5-column 1× traces strictly on GPU (ZERO D2H/H2D roundtrip!).
    if !dev_items.is_empty() && host_items.is_empty() {
        let row0_sub: Option<Vec<u64>> = is_shifted.then(|| {
            let mut flat = Vec::with_capacity(slot_y_acc.len() * V7_EXT5_DEGREE);
            for &y_acc in &slot_y_acc {
                flat.extend_from_slice(&ext5_to_u64(y_acc));
            }
            flat
        });
        let combined_dev = fri_combine_device_traces_resident(
            lead.device_id(),
            V7_EXT5_DEGREE,
            Val::ZERO,
            &dev_items,
            &col_weights_flat,
            slot_offsets.len(),
            row0_sub.as_deref(),
        );
        for (dev_mat, &inv_offset) in combined_dev.into_iter().zip(&slot_offsets) {
            let source = lead.with_device_trace(std::sync::Arc::new(dev_mat));
            let (free, _) = super::device_memory_info(source.device_id());
            let added_bits = source.fit_added_bits(free.saturating_mul(2) / 3);
            let block_rows = trace_height << added_bits;
            let _coeff_hold = (source.height() / block_rows > 1)
                .then(|| source.hold_shifted_coeffs(free.saturating_mul(2) / 3))
                .flatten();
            for block in 0..source.height() / block_rows {
                source.for_each_panel(added_bits, block, |start, lde| {
                    let target = gpu_reduced[log_height]
                        .as_mut()
                        .expect("v7 reduced opening allocated");
                    let task = V7ReductionTask {
                        reduced: target.raw_mut(),
                        lde: lde.raw_handle(),
                        height: lde.height(),
                        inv_offset,
                        y: zero_y,
                        offset: one_off,
                        row_start: block * block_rows,
                    };
                    workspace.reduce(&[task], &basis[start..]);
                });
            }
        }
        return true;
    }

    let mut combined: Option<Vec<RowMajorMatrix<Goldilocks>>> = None;
    if !dev_items.is_empty() {
        combined = Some(fri_combine_device_traces(
            lead.device_id(),
            V7_EXT5_DEGREE,
            Val::ZERO,
            &dev_items,
            &col_weights_flat,
            slot_offsets.len(),
        ));
    }
    if !host_items.is_empty() {
        let host_combined = fri_combine_traces(
            lead.device_id(),
            V7_EXT5_DEGREE,
            Val::ZERO,
            &host_items,
            &col_weights_flat,
            slot_offsets.len(),
        );
        match &mut combined {
            None => combined = Some(host_combined),
            Some(acc) => {
                for (dst, src) in acc.iter_mut().zip(&host_combined) {
                    for (d, &s) in dst.values.iter_mut().zip(&src.values) {
                        *d += s;
                    }
                }
            }
        }
    }
    let mut combined = combined.expect("non-empty combined group");
    if is_shifted {
        for (matrix, &y_acc) in combined.iter_mut().zip(&slot_y_acc) {
            let y_words = ext5_to_u64(y_acc);
            for (dst, &word) in matrix.values[..V7_EXT5_DEGREE].iter_mut().zip(&y_words) {
                *dst -= Goldilocks::new(word);
            }
        }
    }

    for (matrix, &inv_offset) in combined.into_iter().zip(&slot_offsets) {
        let source = lead.with_trace(matrix);
        let (free, _) = super::device_memory_info(source.device_id());
        let added_bits = source.fit_added_bits(free.saturating_mul(2) / 3);
        let block_rows = trace_height << added_bits;
        let _coeff_hold = (source.height() / block_rows > 1)
            .then(|| source.hold_shifted_coeffs(free.saturating_mul(2) / 3))
            .flatten();
        for block in 0..source.height() / block_rows {
            source.for_each_panel(added_bits, block, |start, lde| {
                let target = gpu_reduced[log_height]
                    .as_mut()
                    .expect("v7 reduced opening allocated");
                let task = V7ReductionTask {
                    reduced: target.raw_mut(),
                    lde: lde.raw_handle(),
                    height: lde.height(),
                    inv_offset,
                    y: zero_y,
                    offset: one_off,
                    row_start: block * block_rows,
                };
                workspace.reduce(&[task], &basis[start..]);
            });
        }
    }
    true
}

fn v7_reduce_regenerated(
    workspace: &mut CudaV7FriWorkspace,
    gpu_reduced: &mut [Option<CudaV7ReducedOpening>],
    jobs: &[V7RecomputedReduction<'_>],
    group: &[usize],
    col_weights: &[ExtVal5],
) {
    let zero_y = ext5_to_u64(ExtVal5::ZERO);
    let mut handled = vec![false; jobs.len()];
    for &first in group {
        if handled[first] {
            continue;
        }
        let source = jobs[first].0;
        let members: Vec<usize> = group
            .iter()
            .copied()
            .filter(|&m| !handled[m] && jobs[m].0.same_lde(source))
            .collect();
        for &m in &members {
            handled[m] = true;
        }
        let (free, _) = super::device_memory_info(source.device_id());
        let added_bits = source.fit_added_bits(free.saturating_mul(2) / 3);
        let block_rows = source.trace_height() << added_bits;
        for block in 0..source.height() / block_rows {
            source.for_each_panel(added_bits, block, |start, lde| {
                let mut tasks = Vec::new();
                for &member in &members {
                    let (_, log_height, entries) = &jobs[member];
                    let target = gpu_reduced[*log_height]
                        .as_mut()
                        .expect("v7 reduced opening allocated");
                    for &(inv_offset, rv, w_open) in entries {
                        let y = if start == 0 { ext5_to_u64(rv) } else { zero_y };
                        tasks.push(V7ReductionTask {
                            reduced: target.raw_mut(),
                            lde: lde.raw_handle(),
                            height: lde.height(),
                            inv_offset,
                            y,
                            offset: ext5_to_u64(w_open),
                            row_start: block * block_rows,
                        });
                    }
                }
                if !tasks.is_empty() {
                    workspace.reduce(&tasks, &col_weights[start..]);
                }
            });
        }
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

    #[must_use]
    pub(crate) const fn dft(&self) -> &Dft {
        &self.dft
    }

    #[must_use]
    pub(crate) const fn mmcs(&self) -> &CudaV7Mmcs {
        &self.mmcs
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
            CudaV7MmcsData<RowMajorMatrix<Val>>,
        >],
        known: &crate::traits::KnownOpenings<ExtVal5>,
        challenger: &mut Challenger,
    ) -> (
        OpenedValues<ExtVal5>,
        FriProof<ExtVal5, FriMmcs, Val, Vec<BatchMultiOpening<Val, CudaV7Mmcs>>>,
    )
    where
        FriMmcs: CapValidatingMmcs<ExtVal5> + CudaV7FriMmcs<ExtVal5>,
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
        let datas_ref: Vec<&CudaV7MmcsData<RowMajorMatrix<Val>>> =
            commitment_data_with_opening_points
                .iter()
                .map(|(d, _)| *d)
                .collect();
        let diag = super::memory_diagnostics_enabled();
        let t_adm = std::time::Instant::now();
        let initial_free = super::device_memory_info(device_id).0;
        let fri_plan = V7FriWorkspacePlan::plan(
            global_max_height,
            total_inv_elems,
            distinct_reduced_rows,
            initial_free,
            0,
            super::minimum_free_bytes(),
        );
        // Phase 1 (`workspace` + `reduced_openings`) runs before FRI commit trees
        // allocate and needs all input LDEs resident for GPU `workspace.reduce`;
        // proactively truncate large device Merkle trees (`16 MiB` host cap,
        // `~3.5 ms` D2H) whenever free VRAM is tight so FRI workspace + recompute
        // panels + folding keep >= 8 GiB headroom without evicting any LDEs.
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
        let adm_s = t_adm.elapsed().as_secs_f64();
        let max_pt_inv_elems = point_max_log
            .iter()
            .map(|(_, lh)| 1usize << *lh)
            .max()
            .unwrap_or(0);
        let phase1_per_point_needed = fri_plan
            .reduced_bytes
            .saturating_add(
                max_pt_inv_elems
                    .saturating_mul(V7_EXT5_DEGREE)
                    .saturating_mul(size_of::<Val>()),
            )
            .saturating_add(fri_plan.coset_bytes)
            .saturating_add(super::minimum_free_bytes());
        let use_gpu_fri_all_pts = global_max_height > final_fri_height
            && total_inv_elems > 0
            && phase1_needed <= free_after_evict;
        let per_point_ws = !use_gpu_fri_all_pts
            && global_max_height > final_fri_height
            && total_inv_elems > 0
            && phase1_per_point_needed <= free_after_evict;
        let use_gpu_fri = use_gpu_fri_all_pts || per_point_ws;
        if diag {
            eprintln!(
                "[multi-stark/cuda] v7 FRI plan: max_h={global_max_height} use_gpu={use_gpu_fri} per_pt={per_point_ws} phase1={phase1_needed} phase1_pt={phase1_per_point_needed} free={free_after_evict}"
            );
        }

        if use_gpu_fri {
            let t_ws = std::time::Instant::now();
            let (mut workspace_opt, inv_offsets, coset) =
                tracing::info_span!("stark/fri_workspace").in_scope(|| {
                    let coset = bit_reversed_coset::<Val>(log_global_max_height);
                    let mut inv_offsets: LinearMap<ExtVal5, usize> = LinearMap::new();
                    let mut ws_points = Vec::new();
                    let mut ws_counts = Vec::new();
                    let mut offset = 0usize;
                    for (pt, lh) in point_max_log.iter() {
                        inv_offsets.insert(*pt, offset);
                        ws_points.push(*pt);
                        let cnt = if per_point_ws {
                            1usize << lh.saturating_sub(self.fri.log_blowup)
                        } else {
                            1usize << *lh
                        };
                        ws_counts.push(cnt);
                        offset += cnt;
                    }
                    let ws = CudaV7FriWorkspace::new(device_id, &ws_points, &ws_counts, &coset);
                    (Some(ws), inv_offsets, coset)
                });
            let workspace_ref = workspace_opt.as_mut().unwrap();

            let ws_s = t_ws.elapsed().as_secs_f64();
            let t_interp = std::time::Instant::now();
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
            let coset_for_per_pt = if per_point_ws { Some(coset) } else { drop(coset); None };
            let cpu_adjusted_weights: LinearMap<ExtVal5, Vec<ExtVal5>> = cpu_inv_denoms
                .iter()
                .map(|(pt, denoms)| (*pt, compute_adjusted_weights(*pt, denoms)))
                .collect();

            // Pass 1: Collect all unknown resident GPU interpolation tasks and
            // all direct-1× RecomputeLde OOD requests across all rounds, then
            // execute each in ONE batched GPU pass (ZERO NTTs for RecomputeLde!).
            enum InterpSlot {
                Ready(Vec<ExtVal5>),
                GpuSlice(usize, usize),
                RecompSlot(usize, usize),
            }
            let mut gpu_interp_tasks: Vec<V7InterpolationTask> = Vec::new();
            let mut gpu_output_count = 0usize;
            let mut recomp_interp_reqs: Vec<(&RecomputeLde, Vec<(ExtVal5, usize, ExtVal5)>)> =
                Vec::new();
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
                                let mut unknown_params = Vec::new();
                                let req_id = recomp_interp_reqs.len();
                                for (pt_i, &pt) in pts.iter().enumerate() {
                                    if let Some(row) = crate::traits::known_opening(
                                        known, round_idx, mat_idx, pt_i,
                                    ) {
                                        mat_slots.push(InterpSlot::Ready(row.to_vec()));
                                    } else {
                                        let pos = unknown_params.len();
                                        unknown_params.push((
                                            pt,
                                            *inv_offsets.get(&pt).unwrap(),
                                            (pt.exp_power_of_2(lh) - shift_pow) * inv_h_shift,
                                        ));
                                        mat_slots.push(InterpSlot::RecompSlot(req_id, pos));
                                    }
                                }
                                if !unknown_params.is_empty() {
                                    recomp_interp_reqs.push((source, unknown_params));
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
                                    let computed = workspace_ref.interpolate_spilled(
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
                                let mat =
                                    cpu_mats[mat_idx].expect("v7 matrix has no storage backend");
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
                    .in_scope(|| workspace_ref.interpolate(&gpu_interp_tasks, gpu_output_count))
            };
            let recomp_evals: Vec<Vec<Vec<ExtVal5>>> = if recomp_interp_reqs.is_empty() {
                Vec::new()
            } else {
                tracing::info_span!("stark/fri_interpolate_recomp_direct").in_scope(|| {
                    let slices: Vec<(&RecomputeLde, &[(ExtVal5, usize, ExtVal5)])> =
                        recomp_interp_reqs
                            .iter()
                            .map(|(src, pts)| (*src, pts.as_slice()))
                            .collect();
                    v7_interpolate_recomputed_batch(device_id, workspace_ref, &slices)
                })
            };
            let _ = workspace_ref;
            if per_point_ws {
                drop(workspace_opt.take());
            }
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
                                        InterpSlot::RecompSlot(req_id, pos) => {
                                            recomp_evals[req_id][pos].clone()
                                        }
                                    };
                                    challenger.observe_algebra_slice(&ys);
                                    ys
                                })
                                .collect()
                        })
                        .collect()
                })
                .collect();

            let interp_s = t_interp.elapsed().as_secs_f64();
            let t_reduce = std::time::Instant::now();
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

            if per_point_ws {
                // Stream one opening point at a time (`inv_denoms` = 1 × 2^29 = 20 GiB instead of
                // 3 × 2^29 = 60 GiB!) while preserving exact canonical `FriBatching::Tensor`
                // `open_weights` ordering across all rounds and matrices.
                enum PerPtMat<'a> {
                    Resident(&'a CudaLde, usize),
                    Recomputed(&'a RecomputeLde),
                    Spilled(&'a SpilledMatrix),
                    Cpu(&'a RowMajorMatrix<Val>),
                }
                let mut scheduled: Vec<(PerPtMat<'_>, usize, Vec<(ExtVal5, ExtVal5, ExtVal5)>)> =
                    Vec::new();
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
                        let _ = gpu_reduced[lh]
                            .get_or_insert_with(|| CudaV7ReducedOpening::new(device_id, dim.height));
                        let mut point_params = Vec::with_capacity(pts.len());
                        for (&pt, vals) in pts.iter().zip(openings) {
                            let w_open = open_weights[opening_idx_by_height[lh]];
                            opening_idx_by_height[lh] += 1;
                            let rv: ExtVal5 =
                                dot_product(col_weights.iter().copied(), vals.iter().copied());
                            point_params.push((pt, w_open, rv));
                        }
                        let kind = if let Some(lde) = data.resident(mat_idx) {
                            PerPtMat::Resident(lde, dim.height)
                        } else if let Some(source) = data.recompute_source(mat_idx) {
                            PerPtMat::Recomputed(source)
                        } else if let Some(sp) = spilled_mats[mat_idx] {
                            PerPtMat::Spilled(sp)
                        } else {
                            PerPtMat::Cpu(cpu_mats[mat_idx].expect("v7 CPU matrix missing"))
                        };
                        scheduled.push((kind, lh, point_params));
                    }
                }
                let coset_ref = coset_for_per_pt.as_ref().expect("coset kept for per_point_ws");
                tracing::info_span!("stark/fri_reduce").in_scope(|| {
                    for &(pt_cur, pt_lh) in point_max_log.iter() {
                        let mut pt_ws = CudaV7FriWorkspace::new(
                            device_id,
                            &[pt_cur],
                            &[1usize << pt_lh],
                            coset_ref,
                        );
                        let mut pt_gpu_tasks: Vec<V7ReductionTask> = Vec::new();
                        let mut pt_recomp_jobs: Vec<V7RecomputedReduction<'_>> = Vec::new();
                        for (kind, lh, point_params) in &scheduled {
                            let matching: Vec<(ExtVal5, ExtVal5)> = point_params
                                .iter()
                                .filter(|&&(pt, _, _)| pt == pt_cur)
                                .map(|&(_, w_open, rv)| (w_open, rv))
                                .collect();
                            if matching.is_empty() {
                                continue;
                            }
                            match *kind {
                                PerPtMat::Resident(lde, height) => {
                                    let target = gpu_reduced[*lh].as_mut().unwrap();
                                    for &(w_open, rv) in &matching {
                                        pt_gpu_tasks.push(V7ReductionTask {
                                            reduced: target.raw_mut(),
                                            lde: lde.raw_handle(),
                                            height,
                                            inv_offset: 0,
                                            y: ext5_to_u64(rv),
                                            offset: ext5_to_u64(w_open),
                                            row_start: 0,
                                        });
                                    }
                                }
                                PerPtMat::Recomputed(source) => {
                                    let entries = matching
                                        .iter()
                                        .map(|&(w_open, rv)| (0usize, rv, w_open))
                                        .collect();
                                    pt_recomp_jobs.push((source, *lh, entries));
                                }
                                PerPtMat::Spilled(sp) => {
                                    let target = gpu_reduced[*lh].as_mut().unwrap();
                                    let inv_offs = vec![0usize; matching.len()];
                                    let rvs: Vec<ExtVal5> =
                                        matching.iter().map(|&(_, rv)| rv).collect();
                                    let w_offs: Vec<ExtVal5> =
                                        matching.iter().map(|&(w, _)| w).collect();
                                    pt_ws.reduce_spilled(
                                        target,
                                        sp,
                                        &inv_offs,
                                        &rvs,
                                        &w_offs,
                                        col_weights,
                                    );
                                }
                                PerPtMat::Cpu(mat) => {
                                    let cpu_target = cpu_reduced[*lh].get_or_insert_with(|| {
                                        crate::hugepage::alloc_hugepage_p3_zero_vec::<ExtVal5>(
                                            1usize << *lh,
                                        )
                                    });
                                    let compressed: Vec<ExtVal5> = mat
                                        .as_view()
                                        .rowwise_packed_dot_product::<ExtVal5>(&packed_col_weights)
                                        .collect();
                                    let inv_d = cpu_inv_denoms.get(&pt_cur).unwrap().as_slice();
                                    for &(w_open, rv) in &matching {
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
                        pt_ws.reduce(&pt_gpu_tasks, col_weights);
                        v7_reduce_recomputed(
                            &mut pt_ws,
                            &mut gpu_reduced,
                            &pt_recomp_jobs,
                            col_weights,
                        );
                        drop(pt_ws);
                    }
                });
                drop(coset_for_per_pt);
            } else {
                let mut workspace = workspace_opt.take().unwrap();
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
                                let entries = point_params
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
                    v7_reduce_recomputed(&mut workspace, &mut gpu_reduced, &recomputed_jobs, col_weights);
                });
                drop(workspace);
            }

            for lh in 0..33 {
                if let Some(cpu_vec) = cpu_reduced[lh].take() {
                    let target = gpu_reduced[lh]
                        .get_or_insert_with(|| CudaV7ReducedOpening::new(device_id, 1usize << lh));
                    target.add_host(&cpu_vec);
                }
            }

            let reduce_s = t_reduce.elapsed().as_secs_f64();
            if diag {
                eprintln!(
                    "[multi-stark/cuda] v7 FRI pre: max_h={} any_cpu={} adm={:.3}s ws={:.3}s interp={:.3}s reduce={:.3}s",
                    global_max_height,
                    any_cpu,
                    adm_s,
                    ws_s,
                    interp_s,
                    reduce_s,
                );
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
                prove_fri_v7_cuda_resident(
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
        let folding: TwoAdicFriFoldingForMmcs<Val, CudaV7Mmcs> = TwoAdicFriFolding(PhantomData);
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
        let all_recompute_supported = evals
            .iter()
            .all(|(_, m)| CudaDft::supports_cuda_recompute_lde(m.height(), m.width(), log_blowup));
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
        let force_recomp_min_h: Option<usize> =
            std::env::var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT")
                .ok()
                .and_then(|v| v.trim().parse::<usize>().ok());
        let has_forced_recomp = force_recomp_min_h
            .is_some_and(|min_h| lde_dims.iter().any(|d| d.height >= min_h));
        let resident_headroom_ok =
            plan.total_resident_bytes <= plan.available_after_reserve.saturating_sub(12usize << 30);
        if all_supported
            && plan.placement == V7CommitPlacement::Resident
            && resident_headroom_ok
            && !has_forced_recomp
        {
            let source_bytes: usize = evals
                .iter()
                .map(|(_, m)| {
                    m.height()
                        .saturating_mul(m.width())
                        .saturating_mul(size_of::<Val>())
                })
                .sum();
            let keep_traces = plan.total_resident_bytes.saturating_add(source_bytes)
                <= plan.available_after_reserve;
            let batch_temp_cap = v7_batch_temp_cap(
                self.mmcs.device_id(),
                plan.total_resident_bytes
                    .saturating_add(if keep_traces { source_bytes } else { 0 }),
            )
            .max(max_scratch);
            let mut groups: std::collections::BTreeMap<(usize, u64), (Val, Vec<usize>)> =
                std::collections::BTreeMap::new();
            for (idx, (domain, mat)) in evals.iter().enumerate() {
                let shift = Val::GENERATOR / domain.shift();
                groups
                    .entry((mat.height(), raw_u64(shift)))
                    .or_insert_with(|| (shift, Vec::new()))
                    .1
                    .push(idx);
            }
            let mut slots: Vec<Option<CudaLde>> = (0..evals.len()).map(|_| None).collect();
            let mut oom_fallback = false;
            for ((_, _), (shift, indices)) in groups {
                let mats: Vec<&RowMajorMatrix<Val>> =
                    indices.iter().map(|&idx| &evals[idx].1).collect();
                match self.dft.try_coset_lde_batch_resident_many(
                    &mats,
                    log_blowup,
                    shift,
                    !keep_traces,
                    batch_temp_cap,
                ) {
                    Ok(group_ldes) => {
                        for (idx, lde) in indices.into_iter().zip(group_ldes) {
                            slots[idx] = Some(lde);
                        }
                    }
                    Err(_) => {
                        oom_fallback = true;
                        break;
                    }
                }
            }
            if !oom_fallback {
                let ldes: Vec<CudaLde> = slots.into_iter().map(Option::unwrap).collect();
                return if self.spill_dir.is_some() {
                    self.mmcs.commit_cuda_spillable(ldes)
                } else {
                    self.mmcs.commit_cuda_resident(ldes)
                };
            }
            drop(slots);
            super::release_device_memory();
        }
        // OOM-proof `RecomputeLde` fallback (8× smaller 1× GPU traces if VRAM
        // fits, or host-backed column-panel GPU hashing using `< 1 GiB` VRAM):
        // eliminates `CUDA resident coset LDE failed (2): out of memory` panics
        // on outlier shards (including Stage-2 `host_lookup_traces` fallbacks).
        if all_recompute_supported && !evals.is_empty() {
            let max_h = lde_dims.iter().map(|d| d.height).max().unwrap_or(0);
            let max_trace_h = max_h >> log_blowup;
            let (free_now, _) = super::device_memory_info(self.mmcs.device_id());
            if RecomputeLde::panel_fits_device(&self.dft, max_trace_h, 0, Val::GENERATOR, free_now) {
            let tree_bytes = max_h.saturating_mul(128);
            let source_bytes: usize = evals
                .iter()
                .map(|(_, m)| {
                    m.height()
                        .saturating_mul(m.width())
                        .saturating_mul(size_of::<Val>())
                })
                .sum();
            let use_dev_1x = source_bytes
                .saturating_add(tree_bytes)
                .saturating_add(super::minimum_free_bytes())
                .saturating_add(8usize << 30)
                <= free_now;
            let mut lde_slots: Vec<Option<CudaLde>> = Vec::with_capacity(evals.len());
            let mut recomp_slots: Vec<Option<RecomputeLde>> = Vec::with_capacity(evals.len());
            let mut retained_traces: Vec<Option<RowMajorMatrix<Val>>> =
                Vec::with_capacity(evals.len());
            for (domain, mat) in evals {
                let shift = Val::GENERATOR / domain.shift();
                lde_slots.push(None);
                if use_dev_1x {
                    let dev = std::sync::Arc::new(self.dft.upload_trace(&mat));
                    recomp_slots.push(Some(RecomputeLde::from_device_trace(
                        self.dft.clone(),
                        dev,
                        shift,
                        log_blowup,
                    )));
                    retained_traces.push(Some(mat));
                } else {
                    recomp_slots.push(Some(RecomputeLde::new(
                        self.dft.clone(),
                        std::sync::Arc::new(mat),
                        shift,
                        log_blowup,
                    )));
                    retained_traces.push(None);
                }
            }
            return self.mmcs.commit_cuda_streaming_with_recompute(
                lde_slots,
                recomp_slots,
                retained_traces,
                None,
            );
            }
        }
        match plan.placement {
            V7CommitPlacement::HybridWindowed => {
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
    const NEEDS_CANONICALIZATION: bool = false;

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

    fn commit_preprocessed_shared(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                std::sync::Arc<RowMajorMatrix<Val>>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let items: Vec<(
            crate::config::Domain<Self>,
            std::sync::Arc<RowMajorMatrix<Val>>,
            bool,
        )> = evaluations.collect();
        if items.is_empty() {
            return None;
        }
        let inner = self.pcs.inner().inner();
        let log_blowup = inner.fri.log_blowup;
        let all_recompute = items.iter().all(|(_, m, _)| {
            CudaDft::supports_cuda_recompute_lde(m.height(), m.width(), log_blowup)
        });
        let mut seen_ptrs: std::collections::HashSet<usize> = std::collections::HashSet::new();
        let mut distinct_lde_bytes: usize = 0;
        let mut has_shared_arc = false;
        for (_, m, _) in &items {
            let ptr = std::sync::Arc::as_ptr(m) as usize;
            if seen_ptrs.insert(ptr) {
                distinct_lde_bytes = distinct_lde_bytes.saturating_add(
                    (m.height() << log_blowup)
                        .saturating_mul(m.width())
                        .saturating_mul(size_of::<Val>()),
                );
            } else {
                has_shared_arc = true;
            }
        }
        let (free_bytes, _) = super::device_memory_info(inner.mmcs.device_id());
        let max_trace_h = items.iter().map(|(_, m, _)| m.height()).max().unwrap_or(0);
        let fits_resident = !has_shared_arc
            && distinct_lde_bytes.saturating_add(16usize << 30) <= free_bytes;
        if all_recompute
            && !fits_resident
            && RecomputeLde::panel_fits_device(
                &inner.dft,
                max_trace_h,
                0,
                Val::GENERATOR,
                free_bytes,
            )
        {
            let mut lde_slots: Vec<Option<CudaLde>> = Vec::with_capacity(items.len());
            let mut recomp_slots: Vec<Option<RecomputeLde>> = Vec::with_capacity(items.len());
            let mut retained_traces: Vec<Option<RowMajorMatrix<Val>>> =
                Vec::with_capacity(items.len());
            let mut max_lde_h = 0usize;
            for (domain, mat, _retain_1x) in items {
                let shift = Val::GENERATOR / domain.into_inner().shift();
                max_lde_h = max_lde_h.max(mat.height() << log_blowup);
                lde_slots.push(None);
                recomp_slots.push(Some(RecomputeLde::new(
                    inner.dft.clone(),
                    mat,
                    shift,
                    log_blowup,
                )));
                retained_traces.push(None);
            }
            let (commit, data) = inner.mmcs.commit_cuda_streaming_with_recompute(
                lde_slots,
                recomp_slots,
                retained_traces,
                None,
            );
            if max_lde_h >= (1usize << 26) {
                let _ = inner
                    .mmcs
                    .truncate_device_trees_for_headroom(&[&data], usize::MAX);
            }
            return Some((commit, data));
        }
        let mut owned = items.into_iter().map(|(domain, mat, retain_1x)| {
            (domain, std::sync::Arc::unwrap_or_clone(mat), retain_1x)
        });
        self.commit_preprocessed(&mut owned)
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
        let inner = self.pcs.inner().inner();
        if inner.spill_dir().is_some() {
            let evals: Vec<_> = evaluations.map(|(d, t, _)| (d, t)).collect();
            return (!evals.is_empty()).then(|| self.commit_main(evals));
        }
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
        Some(v7_commit_main_streaming_inner(
            inner, items, None, None, false,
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
        let inner = self.pcs.inner().inner();
        if inner.spill_dir().is_some() {
            let evals: Vec<_> = evaluations.map(|(d, t, _)| (d, t)).collect();
            return (!evals.is_empty()).then(|| self.commit_main(evals));
        }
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
        Some(v7_commit_main_streaming_inner(
            inner, items, None, None, true,
        ))
    }

    fn extract_stage_1_tree(
        &self,
        data: &crate::config::PcsData<Self>,
    ) -> Option<crate::config::RetainedStage1Tree> {
        let inner = self.pcs.inner().inner();
        if inner.spill_dir().is_some() {
            return None;
        }
        let base_cap = super::v7_mmcs::configured_v7_stage1_tree_cap_bytes();
        let (cap_bytes, min_drop) = if data.has_recompute() {
            let max_h = inner.mmcs().get_max_height(data);
            let (rcap, rdrop) = v7_recompute_tree_cap_and_min_drop(max_h);
            (rcap.max(base_cap), rdrop)
        } else {
            (base_cap, 0)
        };
        inner
            .mmcs()
            .extract_truncated_tree_min_drop(data, cap_bytes, min_drop)
            .map(|tree| {
                let host_bytes = tree.byte_len();
                crate::config::RetainedStage1Tree::new_with_bytes(tree, host_bytes)
            })
    }

    fn commit_main_with_retained_tree(
        &self,
        evaluations: Vec<crate::config::MainTraceEvaluation<Self>>,
        retained_tree: crate::config::RetainedStage1Tree,
    ) -> crate::config::MainCommitResult<Self> {
        self.commit_main_with_retained(evaluations, Some(retained_tree), None)
    }

    fn take_stage_1_device_traces(
        &self,
        data: &mut crate::config::PcsData<Self>,
        keep_all: bool,
        keep_host: bool,
    ) -> Option<crate::config::RetainedStage1Traces> {
        let inner = self.pcs.inner().inner();
        if inner.spill_dir().is_some() {
            return None;
        }
        inner
            .mmcs()
            .take_stage_1_device_traces(
                data,
                self.commitment_params.log_blowup,
                keep_all,
                keep_host,
            )
            .map(|(batch, bytes, count)| {
                crate::config::RetainedStage1Traces::new(batch, bytes, count)
            })
    }

    fn take_stage_1_host_traces(
        &self,
        data: &mut crate::config::PcsData<Self>,
    ) -> Vec<Option<RowMajorMatrix<Val>>> {
        let inner = self.pcs.inner().inner();
        if inner.spill_dir().is_some() {
            return Vec::new();
        }
        inner.mmcs().take_stage_1_host_traces(data)
    }

    fn commit_main_with_retained(
        &self,
        evaluations: Vec<crate::config::MainTraceEvaluation<Self>>,
        retained_tree: Option<crate::config::RetainedStage1Tree>,
        retained_traces: Option<crate::config::RetainedStage1Traces>,
    ) -> crate::config::MainCommitResult<Self> {
        let inner = self.pcs.inner().inner();
        if inner.spill_dir().is_some() || evaluations.is_empty() {
            return Err(evaluations);
        }
        let tree = match retained_tree {
            Some(tree) => match tree.downcast::<V7TruncatedMerkleTree>() {
                Ok(tree) => Some(tree),
                Err(_) => return Err(evaluations),
            },
            None => None,
        };
        let traces = retained_traces
            .and_then(|traces| traces.downcast::<super::RetainedDevice1xBatch>().ok());
        if tree.is_none() && traces.is_none() {
            return Err(evaluations);
        }
        let blowup = self.commitment_params.log_blowup;
        let blowup_u32 = u32::try_from(blowup).expect("LDE blowup exceeds u32");
        if let Some(t) = tree.as_ref() {
            if t.compress_domain() != inner.mmcs().compress_domain()
                || t.drop_levels() > t.levels().saturating_sub(inner.mmcs().cap_height())
                || evaluations.len() != t.dimensions().len()
            {
                return Err(evaluations);
            }
            let shape_ok = evaluations
                .iter()
                .zip(t.dimensions())
                .all(|((_, source, _), expected)| {
                    source.height().checked_shl(blowup_u32) == Some(expected.height)
                        && source.width() == expected.width
                        && CudaDft::supports_cuda_recompute_lde(
                            source.height(),
                            source.width(),
                            blowup,
                        )
                });
            if !shape_ok {
                return Err(evaluations);
            }
        }
        let device = inner.device_id();
        let validated_1x = traces.filter(|batch| {
            batch.device_id == device
                && batch.traces.len() == evaluations.len()
                && batch.traces.iter().any(Option::is_some)
                && batch
                    .traces
                    .iter()
                    .zip(&evaluations)
                    .all(|(slot, (_, source, _))| match slot {
                        None => true,
                        Some(tr) => {
                            tr.device_id() == device
                                && tr.height() == source.height()
                                && tr.width() == source.width()
                                && CudaDft::supports_cuda_recompute_lde(
                                    tr.height(),
                                    tr.width(),
                                    blowup,
                                )
                        }
                    })
        });
        if tree.is_none() && validated_1x.is_none() {
            return Err(evaluations);
        }
        let mut orig_domains = Vec::with_capacity(evaluations.len());
        let mut items = Vec::with_capacity(evaluations.len());
        for (domain, trace, retain_1x) in evaluations {
            orig_domains.push(domain);
            items.push((domain.into_inner(), trace, retain_1x));
        }
        Ok(v7_commit_main_streaming_inner(
            inner,
            items,
            tree,
            validated_1x,
            false,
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
        if ldes.iter().all(Option::is_some) {
            return v7_accelerated_stage_1_pins_from_ldes(
                self.pcs.inner().inner().device_id(),
                &ldes,
                log_degrees,
                false,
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
            false,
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

        // Pre-validate CUDA LDE support and VRAM headroom before allocating.
        let mut lde_dims = Vec::with_capacity(inputs.len());
        let mut res_scratch_by_height: std::collections::BTreeMap<usize, usize> =
            std::collections::BTreeMap::new();
        let mut recomp_scratch_by_height: std::collections::BTreeMap<usize, usize> =
            std::collections::BTreeMap::new();
        let mut max_scratch = 0usize;
        let mut all_resident_supported = true;
        for input in inputs {
            let (height, num_lookups, _, _, arg_offsets) = input.lookup_values.cuda_parts();
            let group_size = input.circuit.lookup_group_size.max(1);
            let groups = num_lookups.div_ceil(group_size).max(1);
            let width = V7_EXT5_DEGREE * groups;
            if num_lookups > 0 && !CudaDft::supports_cuda_recompute_lde(height, width, log_blowup) {
                return None;
            }
            if num_lookups > 0 && !CudaDft::supports_cuda_coset_lde(height, width, log_blowup) {
                all_resident_supported = false;
            }
            let ext_h = height.checked_shl(u32::try_from(log_blowup).ok()?)?;
            lde_dims.push(Dimensions {
                width,
                height: ext_h,
            });
            if num_lookups > 0 {
                let ntt_1x_scratch = dft
                    .lde_plan(height, width, 0, Val::GENERATOR)
                    .scratch_bytes();
                let ntt_scratch = if CudaDft::supports_cuda_coset_lde(height, width, log_blowup) {
                    dft.lde_plan(height, width, log_blowup, Val::GENERATOR)
                        .scratch_bytes()
                } else {
                    ntt_1x_scratch
                };
                let main_w = input
                    .stage_1
                    .0
                    .trace_handle_for_lookup(input.stage_1.1)
                    .map_or(0, CudaLde::width);
                let prep_w = input
                    .preprocessed
                    .and_then(|(d, idx)| {
                        d.resident(idx)
                            .map(CudaLde::width)
                            .or_else(|| d.recompute_source(idx).map(RecomputeLde::width))
                    })
                    .unwrap_or(0);
                let scan_scratch = lookup_graph_lde_memory_upper_bound(
                    &input.circuit.graph,
                    height,
                    main_w,
                    prep_w,
                    group_size,
                    log_blowup,
                    V7_EXT5_DEGREE,
                )
                .map_or_else(
                    || {
                        let args_w = *arg_offsets.last().unwrap_or(&0);
                        let chunk = height.min(1 << 16);
                        chunk
                            .saturating_mul(num_lookups)
                            .saturating_mul((V7_EXT5_DEGREE + 3) * size_of::<Val>())
                            .saturating_add(chunk.saturating_mul(args_w).saturating_mul(size_of::<Val>()))
                            .saturating_add(
                                height
                                    .saturating_mul(groups)
                                    .saturating_mul(V7_EXT5_DEGREE * size_of::<Val>()),
                            )
                    },
                    |(_, tmp)| tmp,
                );
                let cur_res = ntt_scratch.max(scan_scratch);
                let cur_recomp = ntt_1x_scratch.max(scan_scratch);
                res_scratch_by_height
                    .entry(ext_h)
                    .and_modify(|v| *v = (*v).max(cur_res))
                    .or_insert(cur_res);
                recomp_scratch_by_height
                    .entry(ext_h)
                    .and_modify(|v| *v = (*v).max(cur_recomp))
                    .or_insert(cur_recomp);
                max_scratch = max_scratch.max(cur_res);
            }
        }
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
            let mut f = mmcs.truncate_device_trees_for_headroom(&[inputs[0].stage_1.0], proactive_need);
            mem_plan = V7MemoryPlan::plan_commit(
                &lde_dims,
                f,
                0,
                super::minimum_free_bytes(),
                max_scratch,
            );
            if mem_plan.placement != V7CommitPlacement::Resident {
                super::release_device_memory();
                f = super::device_memory_info(device_id).0;
                mem_plan = V7MemoryPlan::plan_commit(
                    &lde_dims,
                    f,
                    0,
                    super::minimum_free_bytes(),
                    max_scratch,
                );
            }
            f
        } else {
            free_bytes
        };

        let force_recomp_min_h: Option<usize> =
            std::env::var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT")
                .ok()
                .and_then(|v| v.trim().parse::<usize>().ok());
        // Lever 3C (`ld = 22..24`): move largest Stage-2 height groups into
        // `1x` GPU `RecomputeLde` (`return_trace_only = true`, 8× less VRAM!)
        // whenever resident Stage-2 would exceed VRAM or leave < 36 GiB for
        // Quotient (`quotient_regenerated_block_bytes` + Q LDEs) + FRI.
        let s2_resident_cap = free_after_trunc.saturating_sub(36usize << 30);
        let needs_s2_recomp = !all_resident_supported
            || force_recomp_min_h.is_some()
            || mem_plan.placement != V7CommitPlacement::Resident
            || mem_plan.lde_bytes > s2_resident_cap;
        let mut recomputed_s2_heights = std::collections::BTreeSet::new();
        let s2_host_backed = if needs_s2_recomp {
            let mut by_height: std::collections::BTreeMap<usize, usize> =
                std::collections::BTreeMap::new();
            for (idx, dim) in lde_dims.iter().enumerate() {
                let bytes = dim
                    .height
                    .saturating_mul(dim.width)
                    .saturating_mul(size_of::<Val>());
                *by_height.entry(dim.height).or_default() += bytes;
                let (h, nl, ..) = inputs[idx].lookup_values.cuda_parts();
                if nl > 0 && !CudaDft::supports_cuda_coset_lde(h, dim.width, log_blowup) {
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
            let target_s2_resident = free_after_trunc.saturating_sub(42usize << 30);
            let max_h = lde_dims.iter().map(|d| d.height).max().unwrap_or(0);
            let tree_cap = super::v7_mmcs::configured_v7_stage1_tree_cap_bytes();
            let tree_bytes = if tree_cap > 0 {
                max_h.saturating_mul(128).min(tree_cap)
            } else {
                max_h.saturating_mul(128)
            };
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
            ranked_heights.sort_unstable_by_key(|&(h, b)| {
                let sc = res_scratch_by_height.get(&h).copied().unwrap_or(0);
                core::cmp::Reverse(b.saturating_add(sc))
            });
            for (h, bytes) in ranked_heights {
                let cur_recomp_1x: usize = by_height
                    .iter()
                    .filter(|(kh, _)| recomputed_s2_heights.contains(kh))
                    .map(|(_, &b)| b >> log_blowup)
                    .sum();
                let cur_max_scratch = by_height
                    .keys()
                    .map(|kh| {
                        if recomputed_s2_heights.contains(kh) {
                            recomp_scratch_by_height.get(kh).copied().unwrap_or(0)
                        } else {
                            res_scratch_by_height.get(kh).copied().unwrap_or(0)
                        }
                    })
                    .max()
                    .unwrap_or(0);
                let fits_now = remaining_resident
                    .saturating_add(cur_recomp_1x)
                    .saturating_add(cur_max_scratch)
                    .saturating_add(tree_bytes)
                    .saturating_add(super::minimum_free_bytes())
                    <= free_after_trunc;
                if remaining_resident <= target_s2_resident
                    && fits_now
                    && (!recomputed_s2_heights.is_empty()
                        || mem_plan.placement == V7CommitPlacement::Resident)
                {
                    break;
                }
                recomputed_s2_heights.insert(h);
                remaining_resident = remaining_resident.saturating_sub(bytes);
            }
            // Verify 1× Stage-2 traces + Merkle buffer fit free VRAM; if even
            // 1× Stage-2 traces exceed VRAM, spill Stage-2 1× shifted coeffs to
            // host-backed `RecomputeLde` one circuit at a time instead of
            // falling back to CPU Stage-2 + full LDE materialization.
            let mut s2_host_backed_local = false;
            if !recomputed_s2_heights.is_empty() {
                let trace_1x_bytes: usize = lde_dims
                    .iter()
                    .filter(|d| recomputed_s2_heights.contains(&d.height))
                    .map(|d| (d.height >> log_blowup).saturating_mul(d.width).saturating_mul(size_of::<Val>()))
                    .sum();
                let s2_digest_bytes = max_h.saturating_mul(128);
                let s2_need = remaining_resident
                    .saturating_add(trace_1x_bytes)
                    .saturating_add(tree_bytes.max(s2_digest_bytes))
                    .saturating_add(16usize << 30)
                    .saturating_add(super::minimum_free_bytes());
                if s2_need > free_after_trunc {
                    super::release_device_memory();
                    let fresh_free = super::device_memory_info(device_id).0;
                    if s2_need > fresh_free {
                        if RecomputeLde::panel_fits_device(
                            &dft,
                            max_h >> log_blowup,
                            0,
                            Val::GENERATOR,
                            fresh_free,
                        ) {
                            for (&h, _) in &by_height {
                                recomputed_s2_heights.insert(h);
                            }
                            s2_host_backed_local = true;
                        } else {
                            recomputed_s2_heights.clear();
                        }
                    }
                }
            }
            if super::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] v7 s2 plan: host_backed={s2_host_backed_local} recomp_heights={:?} free_after_trunc={free_after_trunc}",
                    recomputed_s2_heights
                );
            }
            s2_host_backed_local
        } else {
            false
        };
        if recomputed_s2_heights.is_empty() && mem_plan.placement != V7CommitPlacement::Resident {
            return None;
        }

        // Run small graph-path lookup circuits in 4-stream parallel waves while
        // preserving exact deterministic `accumulator += delta` folding order.
        const SMALL_PARALLEL_LOOKUP_BYTES: usize = 16usize << 20;
        const PARALLEL_LOOKUP_WORKERS: usize = 4;
        const PARALLEL_LOOKUP_MIN_BATCH: usize = 4;
        const PARALLEL_LOOKUP_MAX_BATCH: usize = 16;

        let mut scan_results: Vec<Option<(Option<CudaLde>, ExtVal5, bool)>> =
            (0..inputs.len()).map(|_| None).collect();
        let mut lde_slots: Vec<Option<CudaLde>> = (0..inputs.len()).map(|_| None).collect();
        let mut recomp_slots: Vec<Option<RecomputeLde>> = (0..inputs.len()).map(|_| None).collect();
        let is_small_parallel = |idx: usize| -> bool {
            let input = &inputs[idx];
            if s2_host_backed || recomputed_s2_heights.contains(&lde_dims[idx].height) {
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
                .and_then(|(d, idx)| {
                    d.resident(idx)
                        .map(CudaLde::width)
                        .or_else(|| d.recompute_source(idx).map(RecomputeLde::width))
                })
                .unwrap_or(0);
            let Some((out_bytes, tmp_bytes)) = lookup_graph_lde_memory_upper_bound(
                &input.circuit.graph,
                height,
                mlde.width(),
                prep_w,
                group_size,
                log_blowup,
                V7_EXT5_DEGREE,
            ) else {
                return false;
            };
            out_bytes.saturating_add(tmp_bytes) <= SMALL_PARALLEL_LOOKUP_BYTES
        };

        let diag = super::memory_diagnostics_enabled();
        let t_s2_scan = std::time::Instant::now();
        let mut cursor = 0usize;
        while cursor < inputs.len() {
            let mut batch_end = cursor;
            while batch_end < inputs.len()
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
                    |&idx| {
                        let input = &inputs[idx];
                        let main_lde = input.stage_1.0.trace_handle_for_lookup(input.stage_1.1);
                        let prep_lde = input.preprocessed.and_then(|(d, i)| d.resident(i));
                        (
                            idx,
                            v7_lookup_scan_circuit_v2(
                                device_id,
                                input.circuit,
                                input.lookup_values,
                                prep_lde,
                                main_lde,
                                lookup_challenge,
                                fingerprint_challenge,
                                log_blowup,
                                false,
                                false,
                                None,
                                0,
                                false,
                                false,
                            ),
                        )
                    },
                );
                for (idx, res) in outputs {
                    let (lde, delta, needs_lde) = res?;
                    scan_results[idx] = Some((Some(lde), delta, needs_lde));
                }
                cursor = batch_end;
                continue;
            }
            let input = &inputs[cursor];
            let s2_recomp = recomputed_s2_heights.contains(&lde_dims[cursor].height);
            let main_lde = input.stage_1.0.trace_handle_for_lookup(input.stage_1.1);
            // When Stage-1 kept this circuit in host-backed `RecomputeLde`,
            // temporarily upload ONLY this single circuit's `1×` trace for the
            // GPU lookup scan and drop it immediately afterwards!
            let temp_main = if main_lde.is_none() {
                input
                    .stage_1
                    .0
                    .recompute_source(input.stage_1.1)
                    .filter(|r| !r.is_shifted_coeffs())
                    .and_then(RecomputeLde::host_trace)
                    .map(|m| dft.upload_trace(m))
            } else {
                None
            };
            let eff_main_lde = main_lde.or(temp_main.as_ref());
            let prep_lde = input.preprocessed.and_then(|(d, i)| d.resident(i));
            let (lde, delta, needs_lde) = v7_lookup_scan_circuit_v2(
                device_id,
                input.circuit,
                input.lookup_values,
                prep_lde,
                eff_main_lde,
                lookup_challenge,
                fingerprint_challenge,
                log_blowup,
                false,
                false,
                None,
                0,
                false,
                s2_recomp,
            )?;
            drop(temp_main);
            if s2_host_backed && s2_recomp {
                let host_trace = lde.to_row_major_matrix();
                drop(lde);
                recomp_slots[cursor] = Some(RecomputeLde::new(
                    dft.clone(),
                    std::sync::Arc::new(host_trace),
                    Val::GENERATOR,
                    log_blowup,
                ));
                scan_results[cursor] = Some((None, delta, false));
            } else {
                scan_results[cursor] = Some((Some(lde), delta, needs_lde));
            }
            cursor += 1;
        }

        let mut s2_recomp_pending: Vec<(usize, std::sync::Arc<CudaLde>)> = Vec::new();
        let mut needs_lde_flags = Vec::with_capacity(inputs.len());
        let mut intermediates = Vec::with_capacity(inputs.len());
        for (idx, res) in scan_results.into_iter().enumerate() {
            let (lde_opt, delta, needs_lde) = res?;
            accumulator += delta;
            intermediates.push(accumulator);
            if let Some(lde) = lde_opt {
                if recomputed_s2_heights.contains(&lde_dims[idx].height) {
                    s2_recomp_pending.push((idx, std::sync::Arc::new(lde)));
                    needs_lde_flags.push(false);
                } else {
                    lde_slots[idx] = Some(lde);
                    needs_lde_flags.push(needs_lde);
                }
            } else {
                needs_lde_flags.push(false);
            }
        }

        // Release resident 1× stage-1 device traces and convert recomputed
        // stage-1 + stage-2 1× device traces IN PLACE to shifted coefficients
        // (`c[r] = IDFT(trace)[r] * g^r`, ZERO extra VRAM!) now that all
        // evaluation-basis lookup scans have finished. Eliminates redundant
        // IDFTs across Stage-2 Merkle, Quotient, FRI reduce, and switches
        // FRI interp + `in_open` from barycentric to zero-inversion Vandermonde.
        inputs[0].stage_1.0.release_all_device_traces();

        let s2_scan_s = t_s2_scan.elapsed().as_secs_f64();
        let t_s2_ntt = std::time::Instant::now();
        if !s2_recomp_pending.is_empty() {
            let (free_now, _) = super::device_memory_info(device_id);
            let avail = free_now.saturating_sub(super::minimum_free_bytes());
            let max_idft_scratch = s2_recomp_pending
                .iter()
                .map(|(_, lde)| {
                    let plan = dft.lde_plan(lde.height(), lde.width(), 0, Val::GENERATOR);
                    let cm_bytes = lde
                        .height()
                        .saturating_mul(lde.width())
                        .saturating_mul(size_of::<Val>());
                    plan.scratch_bytes()
                        .saturating_add(plan.constant_bytes())
                        .saturating_add(cm_bytes)
                })
                .max()
                .unwrap_or(0);
            let par_streams = if s2_recomp_pending.len() >= 2 && max_idft_scratch > 0 {
                (avail / max_idft_scratch)
                    .min(4)
                    .min(s2_recomp_pending.len())
            } else {
                1
            };
            if par_streams >= 2 {
                let mut order: Vec<usize> = (0..s2_recomp_pending.len()).collect();
                order.sort_unstable_by_key(|&i| core::cmp::Reverse(s2_recomp_pending[i].1.width()));
                let _ = super::bounded_parallel_map(&order, par_streams, |&pos| {
                    dft.trace_to_shifted_coeffs_in_place(&s2_recomp_pending[pos].1, Val::GENERATOR);
                });
            } else {
                for (_, lde) in &s2_recomp_pending {
                    dft.trace_to_shifted_coeffs_in_place(lde, Val::GENERATOR);
                }
            }
            for (idx, lde) in s2_recomp_pending {
                recomp_slots[idx] = Some(RecomputeLde::from_device_shifted_coeffs(
                    dft.clone(),
                    lde,
                    log_blowup,
                ));
            }
        }
        inputs[0].stage_1.0.convert_recompute_traces_to_shifted_coeffs();
        // Batch in-place coset LDE per height group across all resident circuits needing NTT.
        let mut height_groups: std::collections::BTreeMap<usize, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (idx, (input, &needs_lde)) in inputs.iter().zip(&needs_lde_flags).enumerate() {
            if needs_lde {
                height_groups
                    .entry(input.lookup_values.height())
                    .or_default()
                    .push(idx);
            }
        }
        let batch_temp_cap = v7_batch_temp_cap(device_id, 0).max(max_scratch);
        for (height, indices) in height_groups {
            let refs: Vec<&CudaLde> = indices
                .iter()
                .map(|&idx| lde_slots[idx].as_ref().expect("resident s2 LDE missing"))
                .collect();
            dft.coset_lde_in_place_batch(&refs, height, log_blowup, Val::GENERATOR, batch_temp_cap);
        }
        let s2_ntt_s = t_s2_ntt.elapsed().as_secs_f64();
        let t_s2_merkle = std::time::Instant::now();
        let s2_recomp_count = recomp_slots.iter().filter(|s| s.is_some()).count();
        let (commit, data) = if s2_recomp_count > 0 {
            let retained = vec![None; inputs.len()];
            mmcs.commit_cuda_streaming_with_recompute(lde_slots, recomp_slots, retained, None)
        } else {
            let ldes: Vec<CudaLde> = lde_slots.into_iter().map(Option::unwrap).collect();
            if inner.spill_dir().is_some() {
                mmcs.commit_cuda_spillable(ldes)
            } else {
                mmcs.commit_cuda_resident(ldes)
            }
        };
        if diag {
            eprintln!(
                "[multi-stark/cuda] v7 s2: circuits={} recomp={} scan={:.3}s ntt={:.3}s merkle={:.3}s",
                inputs.len(),
                s2_recomp_count,
                s2_scan_s,
                s2_ntt_s,
                t_s2_merkle.elapsed().as_secs_f64(),
            );
        }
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

        let mut lde_dims = Vec::with_capacity(inputs.len());
        let mut max_scratch = 0usize;
        let mut has_recomputed_main = false;
        for input in inputs {
            if input.zk_boundary_mask.is_some()
                || !quotient_graph_supported(&input.circuit.graph)
            {
                return None;
            }
            let qsize = PolynomialSpace::size(&input.quotient_domain);
            let qdeg = input.circuit.quotient_degree();
            if input.quotient_domain.into_inner().shift() != Val::GENERATOR
                || qsize % qdeg != 0
            {
                return None;
            }
            let trace_h = qsize / qdeg;
            let main_height = if let Some(main) = input.stage_1.0.resident(input.stage_1.1) {
                main.height()
            } else if let Some(recomp) = input.stage_1.0.recompute_source(input.stage_1.1) {
                if recomp.trace_height() != trace_h {
                    return None;
                }
                has_recomputed_main = true;
                recomp.height()
            } else {
                return None;
            };
            let s2_height = if let Some(s2) = input.stage_2.0.resident(input.stage_2.1) {
                s2.height()
            } else if let Some(recomp) = input.stage_2.0.recompute_source(input.stage_2.1) {
                if recomp.trace_height() != trace_h {
                    return None;
                }
                has_recomputed_main = true;
                recomp.height()
            } else {
                return None;
            };
            let prep_height = match input.preprocessed {
                Some((d, idx)) => {
                    if let Some(p) = d.resident(idx) {
                        Some(p.height())
                    } else if let Some(recomp) = d.recompute_source(idx) {
                        if recomp.trace_height() != trace_h {
                            return None;
                        }
                        has_recomputed_main = true;
                        Some(recomp.height())
                    } else {
                        return None;
                    }
                }
                None => None,
            };
            if main_height < qsize
                || s2_height < qsize
                || prep_height.is_some_and(|h| h < qsize)
            {
                return None;
            }
            let lde_h = trace_h.checked_shl(u32::try_from(log_blowup).ok()?)?;
            let width = V7_EXT5_DEGREE * qdeg;
            if !CudaDft::supports_cuda_recompute_lde(trace_h, width, log_blowup) {
                return None;
            }
            lde_dims.push(Dimensions {
                width,
                height: lde_h,
            });
            let (_, eval_scratch) = quotient_lde_memory_upper_bound(
                &input.circuit.graph,
                input.lookup_publics.len(),
                input.constraint_count,
                qsize,
                qdeg,
                log_blowup,
                V7_EXT5_DEGREE,
                input.circuit.lookup_group_size,
            );
            let mut recomp_sources: Vec<QuotientBlockSource<'_>> = Vec::new();
            if let Some((d, idx)) = input.preprocessed
                && let Some(src) = d.recompute_source(idx)
            {
                recomp_sources.push(QuotientBlockSource::Regenerated(src));
            }
            if let Some(src) = input.stage_1.0.recompute_source(input.stage_1.1) {
                recomp_sources.push(QuotientBlockSource::Regenerated(src));
            }
            if let Some(src) = input.stage_2.0.recompute_source(input.stage_2.1) {
                recomp_sources.push(QuotientBlockSource::Regenerated(src));
            }
            let recomp_block_scratch = if recomp_sources.is_empty() {
                0
            } else {
                quotient_regenerated_block_bytes(&recomp_sources)
                    .saturating_add(qsize.saturating_mul(V7_EXT5_DEGREE * size_of::<Val>()))
            };
            let q_ntt = dft.forward_plan(qsize, V7_EXT5_DEGREE).scratch_bytes();
            let lde_ntt = if CudaDft::supports_cuda_shifted_coeffs_lde(trace_h, width, log_blowup) {
                dft.forward_plan(lde_h, width).scratch_bytes()
            } else {
                dft.forward_plan(trace_h, width).scratch_bytes()
            };
            max_scratch = max_scratch
                .max(eval_scratch.saturating_add(recomp_block_scratch))
                .max(q_ntt)
                .max(lde_ntt);
        }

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
        let free_after_trunc = if mem_plan.placement != V7CommitPlacement::Resident
            || free_bytes < proactive_need
        {
            let mut f = mmcs.truncate_device_trees_for_headroom(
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
            if mem_plan.placement != V7CommitPlacement::Resident {
                super::release_device_memory();
                f = super::device_memory_info(device_id).0;
                mem_plan = V7MemoryPlan::plan_commit(
                    &lde_dims,
                    f,
                    0,
                    super::minimum_free_bytes(),
                    max_scratch,
                );
            }
            f
        } else {
            free_bytes
        };

        let force_recomp_min_h: Option<usize> =
            std::env::var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT")
                .ok()
                .and_then(|v| v.trim().parse::<usize>().ok());
        // Keep >= 28 GiB free VRAM after Quotient commit for FRI workspace +
        // reduced openings + FRI commit trees + recompute panels; move largest
        // Quotient height groups into GPU-1x shifted-coeff `RecomputeLde`
        // (8x smaller!) whenever resident Quotient would squeeze FRI headroom.
        let quot_resident_cap = free_after_trunc.saturating_sub(28usize << 30);
        let needs_quot_recomp = force_recomp_min_h.is_some()
            || mem_plan.placement != V7CommitPlacement::Resident
            || mem_plan.lde_bytes > quot_resident_cap;
        let mut recomputed_quot_heights = std::collections::BTreeSet::new();
        let quot_host_backed = if needs_quot_recomp && !inputs.is_empty() {
            let mut by_height: std::collections::BTreeMap<usize, usize> =
                std::collections::BTreeMap::new();
            for dim in &lde_dims {
                let bytes = dim
                    .height
                    .saturating_mul(dim.width)
                    .saturating_mul(size_of::<Val>());
                *by_height.entry(dim.height).or_default() += bytes;
            }
            if let Some(min_h) = force_recomp_min_h {
                for (&h, _) in &by_height {
                    if h >= min_h {
                        recomputed_quot_heights.insert(h);
                    }
                }
            }
            let target_quot_resident = free_after_trunc.saturating_sub(36usize << 30);
            let avail = free_after_trunc.saturating_sub(super::minimum_free_bytes());
            let compute_recomp_need =
                |recomp_set: &std::collections::BTreeSet<usize>| -> (usize, usize, usize) {
                    let rem_res: usize = by_height
                        .iter()
                        .filter(|(h, _)| !recomp_set.contains(h))
                        .map(|(_, &b)| b)
                        .sum();
                    let mut coeff_1x = 0usize;
                    let mut max_work = 0usize;
                    for &h in recomp_set {
                        let trace_h = h >> log_blowup;
                        let mut group_width = 0usize;
                        let mut max_col_scratch = 0usize;
                        for dim in &lde_dims {
                            if dim.height == h {
                                group_width = group_width.saturating_add(dim.width);
                                let col_s = dft.forward_plan(trace_h, 1).scratch_bytes();
                                max_col_scratch = max_col_scratch.max(col_s);
                            }
                        }
                        let group_1x = trace_h
                            .saturating_mul(group_width)
                            .saturating_mul(size_of::<Val>());
                        coeff_1x = coeff_1x.saturating_add(group_1x);
                        let work = group_1x
                            .saturating_add(trace_h.saturating_mul(64))
                            .saturating_add(max_col_scratch);
                        max_work = max_work.max(work);
                    }
                    (rem_res, coeff_1x, max_work)
                };
            let mut ranked_heights: Vec<(usize, usize)> = by_height
                .iter()
                .filter(|(h, _)| !recomputed_quot_heights.contains(h))
                .map(|(&h, &b)| (h, b))
                .collect();
            ranked_heights.sort_unstable_by_key(|&(_, b)| core::cmp::Reverse(b));
            for (h, _) in ranked_heights {
                let (rem_res, coeff_1x, max_work) =
                    compute_recomp_need(&recomputed_quot_heights);
                let fits_recomp = rem_res
                    .saturating_add(coeff_1x)
                    .saturating_add(max_work)
                    <= avail;
                let fits_scratch = rem_res.saturating_add(max_scratch) <= avail;
                if rem_res <= target_quot_resident
                    && fits_recomp
                    && fits_scratch
                    && (!recomputed_quot_heights.is_empty()
                        || mem_plan.placement == V7CommitPlacement::Resident)
                {
                    break;
                }
                recomputed_quot_heights.insert(h);
            }
            // Verify the 1x shifted-coeff recompute tier + remaining resident
            // quotient LDEs fit in `avail`; if still tight, trim idle mempool
            // once before falling back to CPU.
            let mut quot_host_backed_local = false;
            let quot_max_h = lde_dims.iter().map(|d| d.height).max().unwrap_or(0);
            let quot_digest_buf_bytes = quot_max_h.saturating_mul(128);
            if !recomputed_quot_heights.is_empty() {
                let (rem_res, coeff_1x, max_work) =
                    compute_recomp_need(&recomputed_quot_heights);
                let total_need = rem_res
                    .saturating_add(coeff_1x)
                    .saturating_add(max_work.max(quot_digest_buf_bytes.saturating_add(16usize << 30)));
                if total_need > avail {
                    super::release_device_memory();
                    let fresh_free = super::device_memory_info(device_id).0;
                    let fresh_avail = fresh_free.saturating_sub(super::minimum_free_bytes());
                    if total_need > fresh_avail {
                        if RecomputeLde::panel_fits_device_shifted(
                            &dft,
                            quot_max_h >> log_blowup,
                            0,
                            fresh_free,
                        ) {
                            for (&h, _) in &by_height {
                                recomputed_quot_heights.insert(h);
                            }
                            quot_host_backed_local = true;
                        } else {
                            recomputed_quot_heights.clear();
                        }
                    }
                }
            }
            if super::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] v7 quot plan: host_backed={quot_host_backed_local} recomp_heights={:?} avail={avail}",
                    recomputed_quot_heights
                );
            }
            if quot_host_backed_local {
                super::trim_host_heaps();
            }
            quot_host_backed_local
        } else {
            false
        };
        if recomputed_quot_heights.is_empty() && mem_plan.placement != V7CommitPlacement::Resident {
            return None;
        }

        let diag = super::memory_diagnostics_enabled();
        let t_q_eval = std::time::Instant::now();
        // Phase A: resident circuits run in batched `quotient_eval_batch_resident`
        // + Phase B1/B2/B3; circuits with recomputed Stage-1 OR recomputed
        // Quotient run coset-block `quotient_eval_regenerated` (Ext5 + PTX JIT)
        // followed by either `quotient_shifted_coeffs_from_transformed` (1x GPU
        // `RecomputeLde`) or `quotient_slice_panel_lde` (resident 8x).
        let mut lde_slots: Vec<Option<CudaLde>> = (0..inputs.len()).map(|_| None).collect();
        let mut recomp_slots: Vec<Option<RecomputeLde>> = (0..inputs.len()).map(|_| None).collect();
        let mut is_recomputed_slot = vec![false; inputs.len()];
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
            let qdeg = input.circuit.quotient_degree();
            q_sizes[idx] = qsize;
            q_degs[idx] = qdeg;
            let selectors = v7_coset_selectors(trace_dom, quot_dom);
            let quot_recomp = recomputed_quot_heights.contains(&lde_dims[idx].height);
            if input
                .preprocessed
                .is_some_and(|(d, i)| d.recompute_source(i).is_some())
                || input.stage_1.0.recompute_source(input.stage_1.1).is_some()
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

        // Precompute alpha power tables once per unique `constraint_count`.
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

        // Evaluate recomputed-Stage-1 and recomputed-Quotient circuits first
        // while VRAM has maximum free headroom for one regenerated 1× coset block.
        // Wide/mega circuits (`main.width > 512` or `qsize > 2^23`, e.g.
        // `B2M16::compress_ref`) run serially with full VRAM & SM occupancy;
        // narrow circuits run up to 4-stream parallel when VRAM comfortably
        // accommodates 4 concurrent scratch budgets + all narrow outputs.
        let eval_one_recomp = |&(idx, selectors, qsize, next_step, quot_recomp): &(
            usize,
            CudaCosetSelectors,
            usize,
            usize,
            bool,
        )| {
            let input = &inputs[idx];
            let trace_dom = input.trace_domain.into_inner();
            let trace_h = trace_dom.size();
            let n = Val::from_usize(trace_h);
            let g = Val::two_adic_generator(trace_h.ilog2() as usize);
            let norm = (n * g).inverse();
            let delta: [Val; V7_EXT5_DEGREE] = core::array::from_fn(|c| {
                (input.lookup_publics[3 * V7_EXT5_DEGREE + c]
                    - input.lookup_publics[2 * V7_EXT5_DEGREE + c])
                    * norm
            });
            let prep = input.preprocessed.map(|(d, i)| {
                if let Some(p) = d.resident(i) {
                    QuotientBlockSource::Resident(p)
                } else {
                    QuotientBlockSource::Regenerated(
                        d.recompute_source(i)
                            .expect("recomputed v7 preprocessed matrix missing"),
                    )
                }
            });
            let main = if let Some(m) = input.stage_1.0.resident(input.stage_1.1) {
                QuotientBlockSource::Resident(m)
            } else {
                QuotientBlockSource::Regenerated(
                    input
                        .stage_1
                        .0
                        .recompute_source(input.stage_1.1)
                        .expect("recomputed v7 stage1 matrix missing"),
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
                        .expect("recomputed v7 stage2 matrix missing"),
                )
            };
            let transformed = quotient_eval_regenerated(
                dft,
                &input.circuit.graph,
                prep,
                main,
                stage2,
                &input.lookup_publics,
                selectors,
                &alpha_cache[&input.constraint_count],
                &delta,
                Val::ZERO,
                V7_EXT5_DEGREE,
                qsize,
                next_step,
                input.circuit.lookup_group_size,
            );
            if quot_recomp {
                let coeffs = super::quotient_shifted_coeffs_from_transformed(
                    dft,
                    &transformed,
                    q_degs[idx],
                    trace_h,
                );
                drop(transformed);
                let spill_this_to_host = quot_host_backed;
                let recomp = if spill_this_to_host {
                    let host_coeffs = coeffs.to_row_major_matrix();
                    drop(coeffs);
                    RecomputeLde::from_shifted_coeffs(
                        dft.clone(),
                        std::sync::Arc::new(host_coeffs),
                        log_blowup,
                    )
                } else {
                    RecomputeLde::from_device_shifted_coeffs(
                        dft.clone(),
                        std::sync::Arc::new(coeffs),
                        log_blowup,
                    )
                };
                (idx, None, Some(recomp))
            } else {
                let panel = quotient_slice_panel_lde(
                    dft,
                    &transformed,
                    q_degs[idx],
                    trace_h,
                    0,
                    q_degs[idx],
                    log_blowup,
                );
                drop(transformed);
                (idx, Some(panel), None)
            }
        };

        let mut wide_recomp = Vec::new();
        let mut narrow_recomp = Vec::new();
        for item in recomp_indices {
            let (idx, _, qsize, _, _) = item;
            let input = &inputs[idx];
            let main_w = input
                .stage_1
                .0
                .resident(input.stage_1.1)
                .map(CudaLde::width)
                .or_else(|| {
                    input
                        .stage_1
                        .0
                        .recompute_source(input.stage_1.1)
                        .map(RecomputeLde::width)
                })
                .unwrap_or(0);
            let nodes = input.circuit.graph.nodes.len();
            if quot_host_backed
                || nodes > 8_000
                || main_w > 512
                || qsize > (1usize << 24)
                || (qsize > (1usize << 23) && main_w > 64)
            {
                wide_recomp.push(item);
            } else {
                narrow_recomp.push(item);
            }
        }
        wide_recomp.sort_unstable_by_key(|&(idx, _, _, _, _)| {
            let input = &inputs[idx];
            let trace_h = input.trace_domain.size();
            let main_w = input
                .stage_1
                .0
                .resident(input.stage_1.1)
                .map(CudaLde::width)
                .or_else(|| {
                    input
                        .stage_1
                        .0
                        .recompute_source(input.stage_1.1)
                        .map(RecomputeLde::width)
                })
                .unwrap_or(0);
            let prep_w = input.circuit.preprocessed_width;
            core::cmp::Reverse(trace_h.saturating_mul(main_w.saturating_add(prep_w)))
        });
        for item in &wide_recomp {
            let (idx, lde, recomp) = eval_one_recomp(item);
            lde_slots[idx] = lde;
            recomp_slots[idx] = recomp;
        }
        if !narrow_recomp.is_empty() {
            narrow_recomp.sort_unstable_by_key(|&(idx, _, qsize, _, _)| {
                let input = &inputs[idx];
                let w = input
                    .stage_1
                    .0
                    .resident(input.stage_1.1)
                    .map(CudaLde::width)
                    .or_else(|| {
                        input
                            .stage_1
                            .0
                            .recompute_source(input.stage_1.1)
                            .map(RecomputeLde::width)
                    })
                    .unwrap_or(1);
                core::cmp::Reverse(qsize.saturating_mul(w))
            });
            let mut total_narrow_out = 0usize;
            let mut max_narrow_scratch = 0usize;
            for &(idx, _, qsize, _, quot_recomp) in &narrow_recomp {
                let input = &inputs[idx];
                let qdeg = q_degs[idx];
                let trace_h = qsize / qdeg;
                let width = V7_EXT5_DEGREE * qdeg;
                let out_rows = if quot_recomp {
                    trace_h
                } else {
                    trace_h << log_blowup
                };
                total_narrow_out = total_narrow_out
                    .saturating_add(out_rows.saturating_mul(width).saturating_mul(size_of::<Val>()));
                let (_, eval_scratch) = quotient_lde_memory_upper_bound(
                    &input.circuit.graph,
                    input.lookup_publics.len(),
                    input.constraint_count,
                    qsize,
                    qdeg,
                    log_blowup,
                    V7_EXT5_DEGREE,
                    input.circuit.lookup_group_size,
                );
                let mut recomp_sources: Vec<QuotientBlockSource<'_>> = Vec::new();
                if let Some((d, idx)) = input.preprocessed
                    && let Some(src) = d.recompute_source(idx)
                {
                    recomp_sources.push(QuotientBlockSource::Regenerated(src));
                }
                if let Some(src) = input.stage_1.0.recompute_source(input.stage_1.1) {
                    recomp_sources.push(QuotientBlockSource::Regenerated(src));
                }
                if let Some(src) = input.stage_2.0.recompute_source(input.stage_2.1) {
                    recomp_sources.push(QuotientBlockSource::Regenerated(src));
                }
                let block_scratch = if recomp_sources.is_empty() {
                    0
                } else {
                    quotient_regenerated_block_bytes(&recomp_sources)
                        .saturating_sub(super::minimum_free_bytes())
                        .saturating_add(qsize.saturating_mul(V7_EXT5_DEGREE * size_of::<Val>()))
                };
                let q_ntt = dft.forward_plan(qsize, V7_EXT5_DEGREE).scratch_bytes();
                let need = eval_scratch
                    .saturating_add(block_scratch)
                    .max(q_ntt)
                    .saturating_add(1usize << 30);
                max_narrow_scratch = max_narrow_scratch.max(need);
            }
            let (free_now, _) = super::device_memory_info(device_id);
            let avail_scratch = free_now
                .saturating_sub(total_narrow_out)
                .saturating_sub(super::minimum_free_bytes())
                .saturating_mul(3)
                / 4;
            let max_par = if max_narrow_scratch <= (2usize << 30) {
                8
            } else {
                4
            };
            let par_streams = if narrow_recomp.len() >= 2 && max_narrow_scratch > 0 {
                (avail_scratch / max_narrow_scratch)
                    .min(max_par)
                    .min(narrow_recomp.len())
            } else {
                1
            };
            if diag {
                eprintln!(
                    "[multi-stark/cuda] v7 quot narrow_recomp: count={} par={par_streams} max_need_mib={} free_mib={}",
                    narrow_recomp.len(),
                    max_narrow_scratch >> 20,
                    free_now >> 20,
                );
            }
            let results: Vec<(usize, Option<CudaLde>, Option<RecomputeLde>)> = if par_streams >= 2 {
                super::bounded_parallel_map(&narrow_recomp, par_streams, eval_one_recomp)
            } else {
                narrow_recomp.iter().map(eval_one_recomp).collect()
            };
            for (idx, lde, recomp) in results {
                lde_slots[idx] = lde;
                recomp_slots[idx] = recomp;
            }
        }

        for ((qsize, next_step, ..), (selectors, indices)) in groups {
            let deltas: Vec<[Val; V7_EXT5_DEGREE]> = indices
                .iter()
                .map(|&idx| {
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
                            .expect("resident v7 stage1 matrix missing"),
                        stage2: input
                            .stage_2
                            .0
                            .resident(input.stage_2.1)
                            .expect("resident v7 stage2 matrix missing"),
                        publics: &input.lookup_publics,
                        alpha: &alpha_cache[&input.constraint_count],
                        delta: delta.as_slice(),
                        group_size: input.circuit.lookup_group_size,
                        quotient_degree: q_degs[idx],
                    }
                })
                .collect();
            let batch_ldes = super::quotient_eval_batch_resident(
                dft,
                &batch_items,
                selectors,
                Val::ZERO,
                V7_EXT5_DEGREE,
                qsize,
                next_step,
                log_blowup,
            );
            for (idx, lde) in indices.into_iter().zip(batch_ldes) {
                lde_slots[idx] = Some(lde);
            }
        }

        let q_eval_s = t_q_eval.elapsed().as_secs_f64();
        let t_q_ntt = std::time::Instant::now();
        // Phase B1: Batched forward NTT on staged resident quotient evaluations.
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
                .map(|&idx| lde_slots[idx].as_ref().expect("resident quotient LDE missing"))
                .collect();
            dft.quotient_forward_batch(&refs, qsize, V7_EXT5_DEGREE, batch_temp_cap);
        }
        let q_ntt_s = t_q_ntt.elapsed().as_secs_f64();
        let t_q_gather = std::time::Instant::now();
        // Phase B2: Batched slice gather + tail zeroing across resident circuits.
        let res_refs: Vec<&CudaLde> = lde_slots
            .iter()
            .enumerate()
            .filter_map(|(i, lde)| (!is_recomputed_slot[i]).then_some(lde.as_ref()).flatten())
            .collect();
        if !res_refs.is_empty() {
            let res_q_sizes: Vec<usize> = q_sizes
                .iter()
                .enumerate()
                .filter_map(|(i, &s)| (!is_recomputed_slot[i]).then_some(s))
                .collect();
            let res_q_degs: Vec<usize> = q_degs
                .iter()
                .enumerate()
                .filter_map(|(i, &d)| (!is_recomputed_slot[i]).then_some(d))
                .collect();
            quotient_gather_slices_batch(
                dft,
                &res_refs,
                &res_q_sizes,
                &res_q_degs,
                V7_EXT5_DEGREE,
                log_blowup,
            );
        }
        let q_gather_s = t_q_gather.elapsed().as_secs_f64();
        let t_q_lde_ntt = std::time::Instant::now();
        // Phase B3: Batched forward NTT grouped by `lde_height` for resident circuits.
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
                .map(|&idx| lde_slots[idx].as_ref().expect("resident quotient LDE missing"))
                .collect();
            dft.forward_in_place_batch(&refs, lde_h, batch_temp_cap);
        }
        let q_lde_ntt_s = t_q_lde_ntt.elapsed().as_secs_f64();
        let t_q_merkle = std::time::Instant::now();
        let quot_recomp_count = recomp_slots.iter().filter(|s| s.is_some()).count();
        let (commit, data) = if quot_recomp_count > 0 {
            let retained = vec![None; inputs.len()];
            mmcs.commit_cuda_streaming_with_recompute(lde_slots, recomp_slots, retained, None)
        } else {
            let ldes: Vec<CudaLde> = lde_slots.into_iter().map(Option::unwrap).collect();
            if inner.spill_dir().is_some() {
                mmcs.commit_cuda_spillable(ldes)
            } else {
                mmcs.commit_cuda_resident(ldes)
            }
        };
        if diag {
            eprintln!(
                "[multi-stark/cuda] v7 quot: circuits={} recomp={} quot_recomp={} eval={:.3}s q_ntt={:.3}s gather={:.3}s lde_ntt={:.3}s merkle={:.3}s",
                inputs.len(),
                u8::from(has_recomputed_main),
                quot_recomp_count,
                q_eval_s,
                q_ntt_s,
                q_gather_s,
                q_lde_ntt_s,
                t_q_merkle.elapsed().as_secs_f64(),
            );
        }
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

/// Streaming Stage-1 commitment for [`CudaGoldilocksV7Config`] with concurrent
/// shape-grouped LDE waves, per-matrix `retain_1x` handling, GPU `TraceGenerator`
/// support, optional Round-1 [`V7TruncatedMerkleTree`] spot-check reuse, and
/// optional [`super::RetainedDevice1xBatch`] 1× GPU trace reuse.
fn v7_commit_main_streaming_inner(
    inner: &CudaV7TensorTwoAdicFriPcs<CudaDft, CudaV7ChallengeMmcs<ExtVal5>>,
    items: Vec<(
        TwoAdicMultiplicativeCoset<Val>,
        crate::witness::TraceSource<Val>,
        bool,
    )>,
    retained_tree: Option<V7TruncatedMerkleTree>,
    mut retained_1x: Option<super::RetainedDevice1xBatch>,
    header_only: bool,
) -> (Commitment64, CudaV7MmcsData<RowMajorMatrix<Val>>) {
    use std::sync::Arc;

    let blowup = inner.fri.log_blowup;
    let device = inner.device_id();
    let dft = inner.dft();
    let mmcs = inner.mmcs();

    let all_supported = items
        .iter()
        .all(|(_, src, _)| CudaDft::supports_cuda_coset_lde(src.height(), src.width(), blowup));
    let all_recompute_supported = items.iter().all(|(_, src, _)| {
        CudaDft::supports_cuda_recompute_lde(src.height(), src.width(), blowup)
    });
    let lde_dims: Vec<Dimensions> = items
        .iter()
        .map(|(_, src, _)| Dimensions {
            width: src.width(),
            height: src.height() << blowup,
        })
        .collect();
    let max_scratch = if all_supported {
        items
            .iter()
            .map(|(d, src, _)| {
                dft.lde_plan(src.height(), src.width(), blowup, Val::GENERATOR / d.shift())
                    .scratch_bytes()
            })
            .max()
            .unwrap_or(0)
    } else {
        usize::MAX
    };
    let (free_bytes, total_vram) = super::device_memory_info(device);
    let plan = V7MemoryPlan::plan_commit(
        &lde_dims,
        free_bytes,
        0,
        super::minimum_free_bytes(),
        max_scratch,
    );
    let resident_bytes_needed = if retained_tree.is_some() {
        plan.lde_bytes.saturating_add(max_scratch)
    } else {
        plan.total_resident_bytes
    };
    let force_recomp_min_h: Option<usize> = std::env::var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok());
    // `header_only` (Round 1) drops all Stage-1 LDEs immediately after
    // extracting the commitment + compact truncated Merkle tree, so it can use
    // up to 46% / 44 GiB VRAM while ALWAYS reserving >= 14 GiB of
    // `plan.available_after_reserve` for Merkle tree buffers, `1×` recompute
    // traces, and parallel NTT wave scratch (preventing OOM when a large
    // `DeviceRecord` such as a 44 GiB `k=4` quad-join is co-resident!).
    let r1_headroom = max_scratch.saturating_mul(2).max(14usize << 30);
    let r2_headroom = max_scratch.saturating_mul(2).max(12usize << 30);
    let s1_resident_cap = if header_only {
        ((total_vram / 100).saturating_mul(46))
            .min(44usize << 30)
            .min(plan.available_after_reserve.saturating_sub(r1_headroom))
    } else {
        ((total_vram / 100).saturating_mul(32))
            .min(plan.available_after_reserve.saturating_sub(r2_headroom))
    };
    let fits_all_resident = all_supported
        && force_recomp_min_h.is_none()
        && plan.lde_bytes <= s1_resident_cap
        && (plan.placement == V7CommitPlacement::Resident
            || (retained_tree.is_some()
                && !lde_dims.is_empty()
                && resident_bytes_needed <= plan.available_after_reserve));

    // Decide which height groups (whole height groups) move to `RecomputeLde`.
    // When `1×` device traces fit VRAM, keep them GPU-resident; when even `1×`
    // traces exceed VRAM (Lever 3C ultra-wide `ld = 23..24`), keep them in
    // host-backed `RecomputeLde::new` so column-panel GPU hashing still runs
    // without OOM or CPU fallback!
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
            if !CudaDft::supports_cuda_coset_lde(items[idx].1.height(), dim.width, blowup) {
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
            ((total_vram / 100).saturating_mul(42))
                .min(40usize << 30)
                .min(plan.available_after_reserve.saturating_sub(16usize << 30))
        } else {
            ((total_vram / 100).saturating_mul(18))
                .min(plan.available_after_reserve.saturating_sub(12usize << 30))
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
            let max_h = lde_dims.iter().map(|d| d.height).max().unwrap_or(0);
            let tree_cap = super::v7_mmcs::configured_v7_stage1_tree_cap_bytes();
            let merkle_tree_bytes = if retained_tree.is_some() {
                0
            } else if tree_cap > 0 {
                max_h.saturating_mul(128).min(tree_cap)
            } else {
                max_h.saturating_mul(128)
            };
            let compute_dev_1x_needed =
                |recomp_set: &std::collections::BTreeSet<usize>| -> (usize, usize, usize) {
                let mut trace_1x_bytes = 0usize;
                let mut max_group_work = 0usize;
                for &h in recomp_set {
                    let trace_h = h >> blowup;
                    let mut group_width = 0usize;
                    let mut max_col_scratch = 0usize;
                    for (idx, dim) in lde_dims.iter().enumerate() {
                        if dim.height == h {
                            group_width = group_width.saturating_add(dim.width);
                            let col_s = dft
                                .lde_plan(trace_h, 1, 0, Val::GENERATOR / items[idx].0.shift())
                                .scratch_bytes();
                            max_col_scratch = max_col_scratch.max(col_s);
                        }
                    }
                    let group_1x = trace_h
                        .saturating_mul(group_width)
                        .saturating_mul(size_of::<Val>());
                    trace_1x_bytes = trace_1x_bytes.saturating_add(group_1x);
                    // When `retained_tree.is_some()` (Round 2), Stage-1 skips
                    // Merkle hashing and leaves `1x` device traces in time
                    // domain for Stage-2 lookup scans (zero extra group work
                    // buffer). When Merkle hashing runs (`retained_tree.is_none()`),
                    // Lever-3C column-panel streaming hashes wide groups in
                    // bounded `<= 256`-column panels rather than materializing
                    // the entire `group_1x` at once.
                    let panel_1x = if retained_tree.is_some() {
                        0
                    } else {
                        group_1x.min(
                            trace_h
                                .saturating_mul(256)
                                .saturating_mul(size_of::<Val>()),
                        )
                    };
                    let work = panel_1x.saturating_add(max_col_scratch);
                    max_group_work = max_group_work.max(work);
                }
                let remaining_res: usize = lde_dims
                    .iter()
                    .filter(|d| !recomp_set.contains(&d.height))
                    .map(|d| {
                        d.height
                            .saturating_mul(d.width)
                            .saturating_mul(size_of::<Val>())
                    })
                    .sum();
                let res_scratch: usize = items
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !recomp_set.contains(&lde_dims[*i].height))
                    .map(|(_, (d, src, _))| {
                        let p = dft.lde_plan(
                            src.height(),
                            src.width(),
                            blowup,
                            Val::GENERATOR / d.shift(),
                        );
                        p.scratch_bytes().saturating_add(
                            src.height()
                                .saturating_mul(src.width())
                                .saturating_mul(size_of::<Val>()),
                        )
                    })
                    .max()
                    .unwrap_or(0);
                let needed = remaining_res
                    .saturating_add(trace_1x_bytes)
                    .saturating_add(merkle_tree_bytes)
                    .saturating_add(max_group_work.max(res_scratch));
                (remaining_res, trace_1x_bytes, needed)
            };
            let s1_total_footprint_cap = if header_only {
                ((total_vram / 100).saturating_mul(56))
                    .min(plan.available_after_reserve.saturating_sub(24usize << 30))
            } else {
                ((total_vram / 100).saturating_mul(44))
                    .min(plan.available_after_reserve.saturating_sub(42usize << 30))
            };
            let (mut remaining_res, mut cur_trace_1x, mut dev_1x_total_needed) =
                compute_dev_1x_needed(&recomputed_heights);
            if dev_1x_total_needed > plan.available_after_reserve
                || remaining_res.saturating_add(cur_trace_1x) > s1_total_footprint_cap
            {
                // Demote remaining resident height groups (largest first) into
                // 1x GPU `RecomputeLde` (`8x` smaller!) so Round-1 Merkle
                // hashing keeps >= 40 GiB headroom and Round-2 Stage-2/Quotient
                // keeps >= 52 GiB headroom without CPU fallback or OOM!
                let mut demote: Vec<(usize, usize)> = by_height
                    .iter()
                    .filter(|(h, _)| !recomputed_heights.contains(h))
                    .map(|(&h, &b)| (h, b))
                    .collect();
                demote.sort_unstable_by_key(|&(_, b)| core::cmp::Reverse(b));
                for (h, _) in demote {
                    recomputed_heights.insert(h);
                    let (res, t1x, need) = compute_dev_1x_needed(&recomputed_heights);
                    remaining_res = res;
                    cur_trace_1x = t1x;
                    dev_1x_total_needed = need;
                    if dev_1x_total_needed <= plan.available_after_reserve
                        && remaining_res.saturating_add(cur_trace_1x) <= s1_total_footprint_cap
                    {
                        break;
                    }
                }
            }
            let mut effective_avail = plan.available_after_reserve;
            if dev_1x_total_needed > effective_avail {
                // Trim idle CUDA mempool blocks from the previous shard before
                // falling back to host-backed `RecomputeLde` (which would also
                // push Stage-2 off GPU onto CPU `host_lookup_traces`).
                super::release_device_memory();
                let fresh_free = super::device_memory_info(device).0;
                effective_avail = fresh_free.saturating_sub(super::minimum_free_bytes());
            }
            if dev_1x_total_needed > effective_avail {
                // Lever 3C host-backed RecomputeLde fallback (`ld = 23..24`!):
                // check if remaining resident LDEs + Merkle tree + 16-col panel fit!
                let min_panel_bytes = (max_h >> blowup)
                    .saturating_mul(16)
                    .saturating_mul(size_of::<Val>());
                if remaining_res
                    .saturating_add(merkle_tree_bytes)
                    .saturating_add(min_panel_bytes)
                    <= effective_avail
                {
                    recompute_host_backed = true;
                } else {
                    // Move ALL remaining height groups to host-backed RecomputeLde too.
                    for (&h, _) in &by_height {
                        recomputed_heights.insert(h);
                    }
                    if merkle_tree_bytes.saturating_add(min_panel_bytes)
                        <= effective_avail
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
        drop(retained_tree);
        drop(retained_1x);
        let materialized = items
            .into_iter()
            .map(|(domain, src, _)| (domain, src.materialize()));
        return <CudaV7TensorTwoAdicFriPcs<CudaDft, CudaV7ChallengeMmcs<ExtVal5>> as Pcs<
            ExtVal5,
            Blake2b512V7Challenger<ExtVal5>,
        >>::commit(inner, materialized);
    }

    for (domain, src, _) in &items {
        let lde_h = src.height() << blowup;
        if !recomputed_heights.contains(&lde_h) {
            dft.prepare_coset_lde_constants(src.height(), blowup, Val::GENERATOR / domain.shift());
        }
    }

    let source_bytes: usize = items
        .iter()
        .map(|(_, src, _)| {
            src.height()
                .saturating_mul(src.width())
                .saturating_mul(size_of::<Val>())
        })
        .sum();
    let retain_flags: Vec<bool> = items.iter().map(|(_, _, r)| *r).collect();

    enum V7ShapeGroup {
        Device1x {
            shift: Val,
            indices: Vec<usize>,
            traces: std::sync::Mutex<Vec<super::Device1xTrace>>,
        },
        Host {
            shift: Val,
            indices: Vec<usize>,
        },
        Generated {
            shift: Val,
            indices: Vec<usize>,
        },
    }
    impl V7ShapeGroup {
        fn first_index(&self) -> usize {
            match self {
                Self::Device1x { indices, .. }
                | Self::Host { indices, .. }
                | Self::Generated { indices, .. } => indices[0],
            }
        }
    }

    type Dev1xGroup = (Val, Vec<usize>, Vec<super::Device1xTrace>);
    let mut dev1x_groups: std::collections::BTreeMap<(usize, u64), Dev1xGroup> =
        std::collections::BTreeMap::new();
    let mut host_groups: std::collections::BTreeMap<(usize, u64), (Val, Vec<usize>)> =
        std::collections::BTreeMap::new();
    let mut gen_groups: std::collections::BTreeMap<(usize, u64), (Val, Vec<usize>)> =
        std::collections::BTreeMap::new();

    let mut recompute_slots: Vec<Option<RecomputeLde>> = (0..items.len()).map(|_| None).collect();
    let mut r1_shift_pending: Vec<(usize, Arc<CudaLde>, Val)> = Vec::new();
    let mut recomp_count = 0usize;
    let diag = super::memory_diagnostics_enabled();
    let t_s1_lde = std::time::Instant::now();

    for (idx, (domain, src, _)) in items.iter().enumerate() {
        let shift = Val::GENERATOR / domain.shift();
        let lde_h = src.height() << blowup;
        if recomputed_heights.contains(&lde_h) {
            recomp_count += 1;
            if recompute_host_backed {
                let host_arc = match src {
                    crate::witness::TraceSource::Host(m) => Arc::new(m.clone()),
                    crate::witness::TraceSource::Generated(g) => {
                        if let Some(arc) = g.as_host_matrix_arc() {
                            arc
                        } else if let Some(m) = g.as_host_matrix() {
                            Arc::new(m.clone())
                        } else {
                            let h = g.height();
                            let w = g.width();
                            let mut vals =
                                crate::hugepage::alloc_hugepage_p3_zero_vec::<Val>(h * w);
                            g.write_rows(0, &mut vals);
                            Arc::new(RowMajorMatrix::new(vals, w))
                        }
                    }
                };
                recompute_slots[idx] = Some(RecomputeLde::new(dft.clone(), host_arc, shift, blowup));
            } else {
                let dev_trace =
                    if let Some(tr) = retained_1x.as_mut().and_then(|b| b.traces[idx].take()) {
                        Arc::new(dft.trace_from_device_1x(tr))
                    } else {
                        match src {
                            crate::witness::TraceSource::Generated(g) => {
                                Arc::new(dft.generate_trace(Arc::clone(g)))
                            }
                            crate::witness::TraceSource::Host(m) => Arc::new(dft.upload_trace(m)),
                        }
                    };
                // In Round-1 `header_only` when 1× evaluations are not retained
                // and `shift == Val::GENERATOR`, defer in-place shifted-coeff
                // conversion so all matrices convert in parallel across 4 streams!
                if header_only && !retain_flags[idx] && shift == Val::GENERATOR {
                    r1_shift_pending.push((idx, dev_trace, shift));
                } else {
                    recompute_slots[idx] = Some(RecomputeLde::from_device_trace(
                        dft.clone(),
                        dev_trace,
                        shift,
                        blowup,
                    ));
                }
            }
            continue;
        }
        let key = (src.height(), raw_u64(shift));
        if let Some(tr) = retained_1x.as_mut().and_then(|b| b.traces[idx].take()) {
            let entry = dev1x_groups
                .entry(key)
                .or_insert_with(|| (shift, Vec::new(), Vec::new()));
            entry.1.push(idx);
            entry.2.push(tr);
            continue;
        }
        match src {
            crate::witness::TraceSource::Host(_) => {
                host_groups
                    .entry(key)
                    .or_insert_with(|| (shift, Vec::new()))
                    .1
                    .push(idx);
            }
            crate::witness::TraceSource::Generated(_) => {
                gen_groups
                    .entry(key)
                    .or_insert_with(|| (shift, Vec::new()))
                    .1
                    .push(idx);
            }
        }
    }

    if !r1_shift_pending.is_empty() {
        let (free_now, _) = super::device_memory_info(device);
        let avail = free_now.saturating_sub(super::minimum_free_bytes());
        let max_scratch = r1_shift_pending
            .iter()
            .map(|(_, dev, shift)| {
                let plan = dft.lde_plan(dev.height(), dev.width(), 0, *shift);
                let cm_bytes = dev
                    .height()
                    .saturating_mul(dev.width())
                    .saturating_mul(size_of::<Val>());
                plan.scratch_bytes()
                    .saturating_add(plan.constant_bytes())
                    .saturating_add(cm_bytes)
            })
            .max()
            .unwrap_or(0);
        let par_streams = if r1_shift_pending.len() >= 2 && max_scratch > 0 {
            (avail / max_scratch).min(4).min(r1_shift_pending.len())
        } else {
            1
        };
        if par_streams >= 2 {
            let mut order: Vec<usize> = (0..r1_shift_pending.len()).collect();
            order.sort_unstable_by_key(|&i| core::cmp::Reverse(r1_shift_pending[i].1.width()));
            let _ = super::bounded_parallel_map(&order, par_streams, |&pos| {
                let (_, ref dev, shift) = r1_shift_pending[pos];
                dft.trace_to_shifted_coeffs_in_place(dev, shift);
            });
        } else {
            for (_, dev, shift) in &r1_shift_pending {
                dft.trace_to_shifted_coeffs_in_place(dev, *shift);
            }
        }
        for (idx, dev, _) in r1_shift_pending {
            recompute_slots[idx] = Some(RecomputeLde::from_device_shifted_coeffs(
                dft.clone(),
                dev,
                blowup,
            ));
        }
    }

    let mut groups: Vec<V7ShapeGroup> = dev1x_groups
        .into_values()
        .map(|(shift, indices, traces)| V7ShapeGroup::Device1x {
            shift,
            indices,
            traces: std::sync::Mutex::new(traces),
        })
        .chain(
            host_groups
                .into_values()
                .map(|(shift, indices)| V7ShapeGroup::Host { shift, indices }),
        )
        .chain(
            gen_groups
                .into_values()
                .map(|(shift, indices)| V7ShapeGroup::Generated { shift, indices }),
        )
        .collect();
    groups.sort_unstable_by_key(V7ShapeGroup::first_index);

    let resident_lde_bytes: usize = lde_dims
        .iter()
        .enumerate()
        .filter(|(i, _)| recompute_slots[*i].is_none())
        .map(|(_, d)| d.height.saturating_mul(d.width).saturating_mul(size_of::<Val>()))
        .sum();
    let resident_max_scratch = items
        .iter()
        .enumerate()
        .filter(|(i, _)| recompute_slots[*i].is_none())
        .map(|(_, (d, src, _))| {
            dft.lde_plan(src.height(), src.width(), blowup, Val::GENERATOR / d.shift())
                .scratch_bytes()
        })
        .max()
        .unwrap_or(0);
    let temp_reserve = if retained_tree.is_some() || recomp_count > 0 {
        resident_lde_bytes
    } else {
        plan.total_resident_bytes
    };
    let temp_avail = v7_batch_temp_cap(device, temp_reserve);
    let batch_temp_budget = temp_avail.max(resident_max_scratch);
    let parallel = source_bytes >= 10_000_000 * size_of::<Val>();
    let max_waves_by_vram = if resident_max_scratch > 0 {
        (temp_avail / resident_max_scratch.saturating_mul(2)).min(4)
    } else {
        4
    };
    let effective_waves =
        (parallel && groups.len() > 1 && max_waves_by_vram >= 2).then(|| max_waves_by_vram.min(groups.len()));
    let per_group_cap = effective_waves.map_or(batch_temp_budget.min(4usize << 30), |w| {
        (temp_avail / w).max(resident_max_scratch).min(4usize << 30)
    });

    enum PlacedSlot {
        Resident(CudaLde),
        Recompute(RecomputeLde),
    }

    let run_group = |group: &V7ShapeGroup| match group {
        V7ShapeGroup::Device1x {
            shift,
            indices,
            traces,
        } => {
            let traces = std::mem::take(
                &mut *traces
                    .lock()
                    .expect("v7 device 1x shape group lock poisoned"),
            );
            let sub_keep: Vec<bool> = indices.iter().map(|&i| retain_flags[i]).collect();
            let ldes =
                dft.coset_lde_from_device_1x_many(traces, &sub_keep, blowup, *shift, per_group_cap);
            indices
                .iter()
                .copied()
                .zip(ldes.into_iter().map(PlacedSlot::Resident))
                .collect::<Vec<_>>()
        }
        V7ShapeGroup::Host { shift, indices } => {
            let mats: Vec<&RowMajorMatrix<Val>> = indices
                .iter()
                .map(|&i| match &items[i].1 {
                    crate::witness::TraceSource::Host(m) => m,
                    crate::witness::TraceSource::Generated(_) => unreachable!(),
                })
                .collect();
            let release_all = indices.iter().all(|&i| !retain_flags[i]);
            match dft.try_coset_lde_batch_resident_many(
                &mats,
                blowup,
                *shift,
                release_all,
                per_group_cap,
            ) {
                Ok(ldes) => {
                    if !release_all {
                        for (&i, lde) in indices.iter().zip(&ldes) {
                            if !retain_flags[i] {
                                // SAFETY: shape group LDE finished synchronously.
                                unsafe { lde.release_trace() };
                            }
                        }
                    }
                    indices
                        .iter()
                        .copied()
                        .zip(ldes.into_iter().map(PlacedSlot::Resident))
                        .collect::<Vec<_>>()
                }
                Err(_) => indices
                    .iter()
                    .copied()
                    .zip(mats.into_iter().map(|m| {
                        PlacedSlot::Recompute(RecomputeLde::new(
                            dft.clone(),
                            Arc::new(m.clone()),
                            *shift,
                            blowup,
                        ))
                    }))
                    .collect::<Vec<_>>(),
            }
        }
        V7ShapeGroup::Generated { shift, indices } => {
            let gens: Vec<Arc<dyn crate::witness::TraceGenerator<Val>>> = indices
                .iter()
                .map(|&i| match &items[i].1 {
                    crate::witness::TraceSource::Generated(g) => Arc::clone(g),
                    crate::witness::TraceSource::Host(_) => unreachable!(),
                })
                .collect();
            let ldes = dft.generate_coset_lde_many(&gens, blowup, *shift, per_group_cap);
            for (&i, lde) in indices.iter().zip(&ldes) {
                if !retain_flags[i] {
                    // SAFETY: shape group LDE finished synchronously.
                    unsafe { lde.release_trace() };
                }
            }
            indices
                .iter()
                .copied()
                .zip(ldes.into_iter().map(PlacedSlot::Resident))
                .collect::<Vec<_>>()
        }
    };

    let (mut dev1x_count, mut host_count, mut gen_count) = (0usize, 0usize, 0usize);
    for g in &groups {
        match g {
            V7ShapeGroup::Device1x { indices, .. } => dev1x_count += indices.len(),
            V7ShapeGroup::Host { indices, .. } => host_count += indices.len(),
            V7ShapeGroup::Generated { indices, .. } => gen_count += indices.len(),
        }
    }
    let placed: Vec<Vec<(usize, PlacedSlot)>> = if let Some(w) = effective_waves {
        super::bounded_parallel_map(&groups, w, run_group)
    } else {
        groups.iter().map(run_group).collect()
    };
    let s1_lde_s = t_s1_lde.elapsed().as_secs_f64();
    let mut lde_slots: Vec<Option<CudaLde>> = (0..items.len()).map(|_| None).collect();
    for grp in placed {
        for (idx, slot) in grp {
            match slot {
                PlacedSlot::Resident(lde) => lde_slots[idx] = Some(lde),
                PlacedSlot::Recompute(recomp) => {
                    recompute_slots[idx] = Some(recomp);
                    recomp_count += 1;
                }
            }
        }
    }

    // Trim recoverable 1× device traces on resident LDEs if needed to keep Merkle headroom.
    if retained_tree.is_none() {
        let max_height = lde_dims.iter().map(|d| d.height).max().unwrap_or(0);
        let merkle_bytes = max_height.saturating_mul(192);
        let needed = super::minimum_free_bytes().saturating_add(merkle_bytes);
        let mut free_now = super::device_memory_info(device).0;
        if free_now < needed {
            let mut by_size: Vec<(usize, usize)> = items
                .iter()
                .enumerate()
                .filter_map(|(idx, (_, src, _))| {
                    let lde = lde_slots[idx].as_ref()?;
                    let recoverable = matches!(src, crate::witness::TraceSource::Host(_))
                        || lde.has_generator();
                    (retain_flags[idx] && lde.has_device_trace() && recoverable).then_some((
                        idx,
                        src.height()
                            .saturating_mul(src.width())
                            .saturating_mul(size_of::<Val>()),
                    ))
                })
                .collect();
            by_size.sort_unstable_by_key(|&(_, bytes)| core::cmp::Reverse(bytes));
            for (idx, bytes) in by_size {
                if free_now >= needed {
                    break;
                }
                if let Some(lde) = lde_slots[idx].as_ref() {
                    // SAFETY: LDE construction is complete and matrix has recovery source.
                    unsafe { lde.release_trace() };
                    free_now = free_now.saturating_add(bytes);
                }
            }
        }
    }

    let retained_traces: Vec<Option<RowMajorMatrix<Val>>> = items
        .into_iter()
        .map(|(_, src, _)| match src {
            crate::witness::TraceSource::Host(m) => Some(m),
            crate::witness::TraceSource::Generated(_) => None,
        })
        .collect();

    let t_s1_merkle = std::time::Instant::now();
    let has_ret_tree = retained_tree.is_some();
    let res = mmcs.commit_cuda_streaming_with_recompute(
        lde_slots,
        recompute_slots,
        retained_traces,
        retained_tree,
    );
    if diag {
        eprintln!(
            "[multi-stark/cuda] v7 s1: dev1x={} host={} gen={} recomp={} reused_tree={} lde_mib={} lde={:.3}s merkle={:.3}s",
            dev1x_count,
            host_count,
            gen_count,
            recomp_count,
            u8::from(has_ret_tree),
            plan.lde_bytes >> 20,
            s1_lde_s,
            t_s1_merkle.elapsed().as_secs_f64(),
        );
    }
    res
}

/// Zero-copy `O(1)` conversion of a CUDA Protocol `v7` [`crate::batch::BatchProof`]
/// to its identical portable CPU [`crate::p3_adapter::domain_blake2b::GoldilocksBlake2b512V7Config`]
/// counterpart (eliminating multi-hundred-MB bincode encode/decode roundtrips).
#[must_use]
pub fn cuda_v7_batch_proof_into_cpu(
    proof: crate::batch::BatchProof<CudaGoldilocksV7Config>,
) -> crate::batch::BatchProof<crate::p3_adapter::domain_blake2b::GoldilocksBlake2b512V7Config> {
    use crate::batch::{BatchMessage, BatchPreamble, BatchProof, ShardHeader};
    use crate::p3_adapter::domain_blake2b::GoldilocksBlake2b512V7Config as CpuV7;
    use crate::prover::{Commitments, Proof};

    let headers = proof
        .preamble
        .headers
        .into_iter()
        .map(|h| ShardHeader::<CpuV7> {
            active: h.active,
            stage_1_trace: h.stage_1_trace,
            log_degrees: h.log_degrees,
            claims: h.claims,
        })
        .collect();
    let messages = proof
        .preamble
        .messages
        .into_iter()
        .map(|m| BatchMessage::<CpuV7> {
            args: m.args,
            multiplicity: m.multiplicity,
        })
        .collect();
    let proofs = proof
        .proofs
        .into_iter()
        .map(|p| {
            let fri = p.opening_proof;
            let opening_proof = FriProof {
                commit_phase_commits: fri.commit_phase_commits,
                commit_pow_witnesses: fri.commit_pow_witnesses,
                input_openings: fri
                    .input_openings
                    .into_iter()
                    .map(|io| BatchMultiOpening {
                        opened_values: io.opened_values,
                        opening_proof: io.opening_proof,
                    })
                    .collect(),
                commit_phase_openings: fri
                    .commit_phase_openings
                    .into_iter()
                    .map(|step| CommitPhaseMultiStep {
                        log_arity: step.log_arity,
                        sibling_values: step.sibling_values,
                        opening_proof: step.opening_proof,
                    })
                    .collect(),
                final_poly: fri.final_poly,
                query_pow_witness: fri.query_pow_witness,
            };
            Proof::<CpuV7> {
                active: p.active,
                commitments: Commitments {
                    stage_1_trace: p.commitments.stage_1_trace,
                    stage_2_trace: p.commitments.stage_2_trace,
                    quotient_chunks: p.commitments.quotient_chunks,
                },
                intermediate_accumulators: p.intermediate_accumulators,
                log_degrees: p.log_degrees,
                opening_proof,
                quotient_opened_values: p.quotient_opened_values,
                preprocessed_opened_values: p.preprocessed_opened_values,
                stage_1_opened_values: p.stage_1_opened_values,
                stage_2_opened_values: p.stage_2_opened_values,
            }
        })
        .collect();
    BatchProof::<CpuV7> {
        preamble: BatchPreamble { headers, messages },
        proofs,
        pinned: proof.pinned,
    }
}

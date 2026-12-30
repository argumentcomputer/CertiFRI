// SPDX-License-Identifier: MIT OR Apache-2.0
//
// First-party CUDA backend for `whir-prover` (`Cryptix.CertiWHIR`):
// 1. Radix-2/Radix-4 Gentleman-Sande (DIF) Goldilocks coset LDE NTT (`2^20`..`2^27`+),
//    with fused blowup sub-coset initialization and L2-resident 2-factor twiddles.
// 2. Batched `64 B` RFC 7693 `BLAKE2b-512` Merkle leaf hashing (transparent & ZOOK
//    `64 B` salted `WHIR_ZK_LEAF`) + shared-memory `CutTree` climbing + binary Merkle tree.
// 3. Parallel `Fp^5 = Fp[X]/(X^5 - 3)` sumcheck (`g(0), g(1), g(2)` warp/block reductions),
//    WHIR multilinear LSB folding, OOD Horner evaluation, glued power-weight updates,
//    and Hop-4 degree-3 outer AIR & GKR Rational LogUp sumcheck rounds.
// 4. Parallel smallest-witness `WHIR_POW` `BLAKE2b-512` PoW grinding.
//
// All kernels produce canonical `< p` outputs bit-identical to CPU `whir-prover`.

#include <cuda_runtime.h>
#include <cstddef>
#include <cstdint>
#include <cstring>

#include "whir_ops.cuh"

using namespace whir_cuda;

namespace {

constexpr int WHIR_ERR_INVALID_ARG = -1;

#define WHIR_CUDA_CHECK(expr)                                      \
    do {                                                           \
        const cudaError_t _err = (expr);                           \
        if (_err != cudaSuccess) {                                 \
            return static_cast<int>(_err);                         \
        }                                                          \
    } while (0)

struct DeviceBufGuard {
    void* ptr = nullptr;
    ~DeviceBufGuard() {
        if (ptr != nullptr) {
            cudaFree(ptr);
        }
    }
    void* release() {
        void* p = ptr;
        ptr = nullptr;
        return p;
    }
};

// ============================================================================
// Warp / Block Ext5 Reduction Helpers
// ============================================================================

__device__ __forceinline__ Ext5 warp_reduce_ext5(Ext5 v) {
    #pragma unroll
    for (int offset = 16; offset > 0; offset >>= 1) {
        Ext5 other;
        #pragma unroll
        for (int i = 0; i < 5; ++i) {
            other.c[i] = __shfl_down_sync(0xFFFFFFFFU, v.c[i], offset);
        }
        v = ext5_add(v, other);
    }
    return v;
}

__device__ __forceinline__ Ext5 block_reduce_ext5_256(Ext5 v, Ext5* warp_smem) {
    v = warp_reduce_ext5(v);
    const uint32_t lane = threadIdx.x & 31U;
    const uint32_t warp = threadIdx.x >> 5;
    if (lane == 0U) {
        warp_smem[warp] = v;
    }
    __syncthreads();
    Ext5 acc = (threadIdx.x < 8U) ? warp_smem[threadIdx.x] : ext5_zero();
    if (warp == 0U) {
        acc = warp_reduce_ext5(acc);
    }
    return acc;
}

// ============================================================================
// Stage 1: Radix-2/Radix-4 DIF Goldilocks Coset NTT Kernels
// ============================================================================

__global__ void build_pow_table_kernel(
    uint64_t* out,
    uint64_t base,
    size_t count) {
    const size_t idx = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (idx < count) {
        out[idx] = gl_pow(base, static_cast<uint64_t>(idx));
    }
}

// Fused coset-shift + `log_inv_rate`-stage zero-padded blowup initialization:
// For sub-coset `q = q_start + q_idx`, element `i in 0..N`, column `c in 0..num_cols`:
//   d_out[c * (q_count * N) + q_idx * N + i] =
//       gl_canon(d_in[c * N + i]) * (coset_shift^i) * (omega_domain^{bitrev_b(q) * i})
__global__ void ntt_init_subcosets_kernel(
    const uint64_t* __restrict__ d_in,
    uint64_t* __restrict__ d_out,
    const uint64_t* __restrict__ tw_lo,
    const uint64_t* __restrict__ tw_hi,
    const uint64_t* __restrict__ g_lo,
    const uint64_t* __restrict__ g_hi,
    size_t n,
    uint32_t log_inv_rate,
    uint32_t q_start,
    uint32_t q_count,
    uint32_t num_cols) {
    const size_t chunk_rows = static_cast<size_t>(q_count) * n;
    const size_t gid = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (gid >= chunk_rows) {
        return;
    }
    const size_t q_idx = gid / n;
    const size_t i = gid - q_idx * n;
    const uint32_t q = q_start + static_cast<uint32_t>(q_idx);
    const uint32_t br_q = bit_reverse_u32(q, log_inv_rate);

    const uint64_t g_i = twiddle_at(g_lo, g_hi, static_cast<uint64_t>(i));
    const uint64_t w_i = twiddle_at(
        tw_lo, tw_hi, static_cast<uint64_t>(br_q) * static_cast<uint64_t>(i));
    const uint64_t scale = gl_mul(g_i, w_i);

    const uint32_t col = blockIdx.y;
    if (col < num_cols) {
        const uint64_t val = gl_canon(d_in[static_cast<size_t>(col) * n + i]);
        d_out[static_cast<size_t>(col) * chunk_rows + gid] = gl_mul(val, scale);
    }
}

// Single upper DIF radix-2 stage `s` (`half = 1 << s`) across `num_cols` columns.
__global__ void ntt_dif_radix2_kernel(
    uint64_t* __restrict__ data,
    const uint64_t* __restrict__ tw_lo,
    const uint64_t* __restrict__ tw_hi,
    size_t chunk_rows,
    uint32_t log_domain,
    uint32_t stage_s) {
    const size_t total_pairs = chunk_rows >> 1;
    const size_t gid = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (gid >= total_pairs) {
        return;
    }
    const size_t half = static_cast<size_t>(1U) << stage_s;
    const size_t group = gid >> stage_s;
    const size_t j = gid & (half - 1U);
    const size_t col_off = static_cast<size_t>(blockIdx.y) * chunk_rows;
    const size_t idx0 = col_off + (group << (stage_s + 1U)) + j;
    const size_t idx1 = idx0 + half;

    const uint64_t tw = twiddle_at(
        tw_lo, tw_hi, static_cast<uint64_t>(j) << (log_domain - 1U - stage_s));

    uint64_t u = data[idx0];
    uint64_t v = data[idx1];
    ntt_dif_radix2_butterfly(u, v, tw);
    data[idx0] = u;
    data[idx1] = v;
}

// Fused 2-stage upper DIF radix-4 kernel (stages `stage_s` and `stage_s - 1`).
__global__ void ntt_dif_radix4_kernel(
    uint64_t* __restrict__ data,
    const uint64_t* __restrict__ tw_lo,
    const uint64_t* __restrict__ tw_hi,
    size_t chunk_rows,
    uint32_t log_domain,
    uint32_t stage_s,
    uint64_t omega4) {
    const size_t total_quads = chunk_rows >> 2;
    const size_t gid = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (gid >= total_quads) {
        return;
    }
    const uint32_t q_bits = stage_s - 1U;
    const size_t q = static_cast<size_t>(1U) << q_bits;
    const size_t group = gid >> q_bits;
    const size_t j = gid & (q - 1U);
    const size_t col_off = static_cast<size_t>(blockIdx.y) * chunk_rows;
    const size_t base = col_off + (group << (stage_s + 1U)) + j;

    const uint64_t w1 = twiddle_at(
        tw_lo, tw_hi, static_cast<uint64_t>(j) << (log_domain - 1U - stage_s));
    const uint64_t w2 = gl_mul(w1, w1);

    uint64_t a0 = data[base];
    uint64_t a1 = data[base + q];
    uint64_t a2 = data[base + 2U * q];
    uint64_t a3 = data[base + 3U * q];
    ntt_dif_radix4_butterfly(a0, a1, a2, a3, w1, w2, omega4);
    data[base] = a0;
    data[base + q] = a1;
    data[base + 2U * q] = a2;
    data[base + 3U * q] = a3;
}

// Shared-memory bottom-stages DIF kernel handling stages `(tile_bits - 1)` down to `0`
// (`1 <= tile_bits <= 10`, `tile_len = 1 << tile_bits <= 1024`, `blockDim.x = tile_len / 2`).
__global__ void ntt_dif_shared_kernel(
    uint64_t* __restrict__ data,
    const uint64_t* __restrict__ tw_lo,
    const uint64_t* __restrict__ tw_hi,
    size_t chunk_rows,
    uint32_t log_domain,
    uint32_t tile_bits) {
    __shared__ uint64_t smem[1024];
    const uint32_t tile_len = 1U << tile_bits;
    const uint32_t half_tile = tile_len >> 1;
    const uint32_t tid = threadIdx.x;

    const size_t col_off = static_cast<size_t>(blockIdx.y) * chunk_rows;
    const size_t tile_base = col_off + static_cast<size_t>(blockIdx.x) * tile_len;

    smem[tid] = data[tile_base + tid];
    smem[tid + half_tile] = data[tile_base + tid + half_tile];
    __syncthreads();

    for (int s = static_cast<int>(tile_bits) - 1; s >= 0; --s) {
        const uint32_t half = 1U << static_cast<uint32_t>(s);
        const uint32_t grp = tid >> static_cast<uint32_t>(s);
        const uint32_t j = tid & (half - 1U);
        const uint32_t idx0 = (grp << (static_cast<uint32_t>(s) + 1U)) + j;
        const uint32_t idx1 = idx0 + half;
        const uint64_t tw = twiddle_at(
            tw_lo, tw_hi,
            static_cast<uint64_t>(j) << (log_domain - 1U - static_cast<uint32_t>(s)));
        ntt_dif_radix2_butterfly(smem[idx0], smem[idx1], tw);
        __syncthreads();
    }

    data[tile_base + tid] = smem[tid];
    data[tile_base + tid + half_tile] = smem[tid + half_tile];
}

// De-interleaves device-resident `Ext5[n]` into 5 column-major base columns `[5][n]`.
__global__ void deinterleave_ext5_cols_kernel(
    const Ext5* __restrict__ d_poly,
    uint64_t* __restrict__ d_cols,
    size_t n) {
    const size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i < n) {
        const Ext5 v = d_poly[i];
        #pragma unroll
        for (size_t b = 0; b < 5; ++b) {
            d_cols[b * n + i] = gl_canon(v.c[b]);
        }
    }
}

// Transposes column-major `[num_cols][rows]` to row-major `[rows][num_cols]`.
__global__ void transpose_cm_to_rm_kernel(
    const uint64_t* __restrict__ d_cm,
    uint64_t* __restrict__ d_rm,
    size_t rows,
    uint32_t num_cols) {
    const size_t r = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (r < rows) {
        const size_t row_off = r * static_cast<size_t>(num_cols);
        for (uint32_t c = 0U; c < num_cols; ++c) {
            d_rm[row_off + c] = d_cm[static_cast<size_t>(c) * rows + r];
        }
    }
}

// Gathers `num_indices` base leaf payloads from column-major LDE `d_lde[c * col_stride + r]`
// into contiguous output words matching `write_base_leaf_payload` (`c` outer, `u` inner).
__global__ void gather_base_leaves_kernel(
    const uint64_t* __restrict__ d_lde,
    size_t col_stride,
    uint32_t num_cols,
    uint32_t k,
    const uint64_t* __restrict__ d_leaf_indices,
    size_t num_indices,
    uint64_t* __restrict__ d_out_words) {
    const size_t lane_len = static_cast<size_t>(1U) << k;
    const size_t words_per_leaf = static_cast<size_t>(num_cols) * lane_len;
    const size_t total_words = num_indices * words_per_leaf;
    const size_t gid = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (gid >= total_words) {
        return;
    }
    const size_t idx_pos = gid / words_per_leaf;
    const size_t rem = gid - idx_pos * words_per_leaf;
    const size_t col = rem >> k;
    const size_t lane = rem & (lane_len - 1U);
    const size_t leaf_idx = static_cast<size_t>(d_leaf_indices[idx_pos]);
    const size_t row = leaf_idx * lane_len + lane;
    d_out_words[gid] = gl_canon(d_lde[col * col_stride + row]);
}

// Gathers `num_indices` Round >= 1 `Ext5` leaf payloads from 5-col column-major LDE
// into contiguous output words matching `write_ext5_leaf_payload` (`u` outer, `b` inner).
__global__ void gather_ext5_leaves_kernel(
    const uint64_t* __restrict__ d_lde,
    size_t col_stride,
    uint32_t k,
    const uint64_t* __restrict__ d_leaf_indices,
    size_t num_indices,
    uint64_t* __restrict__ d_out_words) {
    const size_t lane_len = static_cast<size_t>(1U) << k;
    const size_t words_per_leaf = lane_len * 5U;
    const size_t total_words = num_indices * words_per_leaf;
    const size_t gid = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (gid >= total_words) {
        return;
    }
    const size_t idx_pos = gid / words_per_leaf;
    const size_t rem = gid - idx_pos * words_per_leaf;
    const size_t lane = rem / 5U;
    const size_t b = rem - lane * 5U;
    const size_t leaf_idx = static_cast<size_t>(d_leaf_indices[idx_pos]);
    const size_t row = leaf_idx * lane_len + lane;
    d_out_words[gid] = gl_canon(d_lde[b * col_stride + row]);
}

// Internal helper: runs DIF NTT stages in-place on `d_data[num_cols][q_count * N]`.
int launch_dif_ntt_stages(
    uint64_t* d_data,
    const uint64_t* d_tw_lo,
    const uint64_t* d_tw_hi,
    uint32_t log_n,
    uint32_t log_domain,
    uint32_t q_count,
    uint32_t num_cols,
    uint64_t omega4) {
    if (log_n == 0U) {
        return 0;
    }
    const size_t n = static_cast<size_t>(1U) << log_n;
    const size_t chunk_rows = static_cast<size_t>(q_count) * n;
    const uint32_t shared_bits = log_n < 10U ? log_n : 10U;

    // Upper stages `log_n - 1` down to `shared_bits` (fused radix-4 + optional radix-2).
    int s = static_cast<int>(log_n) - 1;
    while (s >= static_cast<int>(shared_bits) + 1) {
        const size_t total_quads = chunk_rows >> 2;
        const dim3 block(256U, 1U, 1U);
        const dim3 grid(
            static_cast<unsigned>((total_quads + 255U) / 256U),
            static_cast<unsigned>(num_cols),
            1U);
        ntt_dif_radix4_kernel<<<grid, block>>>(
            d_data, d_tw_lo, d_tw_hi, chunk_rows, log_domain,
            static_cast<uint32_t>(s), omega4);
        WHIR_CUDA_CHECK(cudaGetLastError());
        s -= 2;
    }
    if (s == static_cast<int>(shared_bits)) {
        const size_t total_pairs = chunk_rows >> 1;
        const dim3 block(256U, 1U, 1U);
        const dim3 grid(
            static_cast<unsigned>((total_pairs + 255U) / 256U),
            static_cast<unsigned>(num_cols),
            1U);
        ntt_dif_radix2_kernel<<<grid, block>>>(
            d_data, d_tw_lo, d_tw_hi, chunk_rows, log_domain,
            static_cast<uint32_t>(s));
        WHIR_CUDA_CHECK(cudaGetLastError());
    }

    // Bottom `shared_bits` stages fused in shared memory (`tile_len <= 1024`).
    const size_t tile_len = static_cast<size_t>(1U) << shared_bits;
    const size_t num_tiles = chunk_rows / tile_len;
    const dim3 block(static_cast<unsigned>(tile_len >> 1), 1U, 1U);
    const dim3 grid(
        static_cast<unsigned>(num_tiles),
        static_cast<unsigned>(num_cols),
        1U);
    ntt_dif_shared_kernel<<<grid, block>>>(
        d_data, d_tw_lo, d_tw_hi, chunk_rows, log_domain, shared_bits);
    WHIR_CUDA_CHECK(cudaGetLastError());
    return 0;
}

int build_ntt_tables(
    uint64_t omega_domain,
    uint64_t coset_shift,
    uint32_t log_n,
    uint32_t log_domain,
    DeviceBufGuard& tw_lo_buf,
    DeviceBufGuard& tw_hi_buf,
    DeviceBufGuard& g_lo_buf,
    DeviceBufGuard& g_hi_buf) {
    const size_t n = static_cast<size_t>(1U) << log_n;
    const size_t d = static_cast<size_t>(1U) << log_domain;

    const size_t tw_lo_len = d < 65536U ? d : 65536U;
    const size_t tw_hi_len = (d + 65535U) >> 16;
    const size_t g_lo_len = n < 65536U ? n : 65536U;
    const size_t g_hi_len = (n + 65535U) >> 16;

    WHIR_CUDA_CHECK(cudaMalloc(&tw_lo_buf.ptr, tw_lo_len * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMalloc(&tw_hi_buf.ptr, tw_hi_len * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMalloc(&g_lo_buf.ptr, g_lo_len * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMalloc(&g_hi_buf.ptr, g_hi_len * sizeof(uint64_t)));

    const uint64_t omega_hi = gl_pow(omega_domain, 65536ULL);
    const uint64_t shift_hi = gl_pow(coset_shift, 65536ULL);

    build_pow_table_kernel<<<static_cast<unsigned>((tw_lo_len + 255U) / 256U), 256U>>>(
        static_cast<uint64_t*>(tw_lo_buf.ptr), omega_domain, tw_lo_len);
    WHIR_CUDA_CHECK(cudaGetLastError());
    build_pow_table_kernel<<<static_cast<unsigned>((tw_hi_len + 255U) / 256U), 256U>>>(
        static_cast<uint64_t*>(tw_hi_buf.ptr), omega_hi, tw_hi_len);
    WHIR_CUDA_CHECK(cudaGetLastError());
    build_pow_table_kernel<<<static_cast<unsigned>((g_lo_len + 255U) / 256U), 256U>>>(
        static_cast<uint64_t*>(g_lo_buf.ptr), coset_shift, g_lo_len);
    WHIR_CUDA_CHECK(cudaGetLastError());
    build_pow_table_kernel<<<static_cast<unsigned>((g_hi_len + 255U) / 256U), 256U>>>(
        static_cast<uint64_t*>(g_hi_buf.ptr), shift_hi, g_hi_len);
    WHIR_CUDA_CHECK(cudaGetLastError());
    return 0;
}

// ============================================================================
// Stage 2: Batched BLAKE2b-512 Merkle Leaf Hashing + CutTree Construction
// ============================================================================

// `blockDim.x` MUST be a power of 2 in `[1 << cut, 256]` and divide `chunk_leaves`.
__global__ void merkle_hash_leaves_base_kernel(
    const uint64_t* __restrict__ d_lde,
    size_t col_stride,
    uint32_t num_cols,
    uint32_t k,
    uint32_t cut,
    bool is_zk,
    const uint64_t* __restrict__ d_h_keyed_salt,
    uint64_t total_leaves,
    uint64_t leaf_base,
    Digest64* __restrict__ d_nodes_level_cut) {
    __shared__ Digest64 smem[256];
    const uint32_t tid = threadIdx.x;
    const size_t local_leaf = static_cast<size_t>(blockIdx.x) * blockDim.x + tid;
    const uint64_t global_leaf = leaf_base + static_cast<uint64_t>(local_leaf);

    smem[tid] = hash_base_leaf_col_major(
        d_lde, col_stride, num_cols, local_leaf, k,
        is_zk, d_h_keyed_salt, total_leaves, global_leaf);
    __syncthreads();

    for (uint32_t lvl = 0U; lvl < cut; ++lvl) {
        const uint32_t active = blockDim.x >> (lvl + 1U);
        Digest64 parent;
        if (tid < active) {
            parent = blake2b512_hash_node(smem[2U * tid], smem[2U * tid + 1U]);
        }
        __syncthreads();
        if (tid < active) {
            smem[tid] = parent;
        }
        __syncthreads();
    }

    const uint32_t out_count = blockDim.x >> cut;
    if (tid < out_count) {
        const size_t dst_base = static_cast<size_t>(leaf_base >> cut)
            + static_cast<size_t>(blockIdx.x) * out_count;
        d_nodes_level_cut[dst_base + tid] = smem[tid];
    }
}

__global__ void merkle_hash_leaves_ext5_kernel(
    const uint64_t* __restrict__ d_lde,
    size_t col_stride,
    uint32_t k,
    uint32_t cut,
    bool is_zk,
    const uint64_t* __restrict__ d_h_keyed_salt,
    uint64_t total_leaves,
    uint64_t leaf_base,
    Digest64* __restrict__ d_nodes_level_cut) {
    __shared__ Digest64 smem[256];
    const uint32_t tid = threadIdx.x;
    const size_t local_leaf = static_cast<size_t>(blockIdx.x) * blockDim.x + tid;
    const uint64_t global_leaf = leaf_base + static_cast<uint64_t>(local_leaf);

    smem[tid] = hash_ext5_leaf_col_major(
        d_lde, col_stride, local_leaf, k,
        is_zk, d_h_keyed_salt, total_leaves, global_leaf);
    __syncthreads();

    for (uint32_t lvl = 0U; lvl < cut; ++lvl) {
        const uint32_t active = blockDim.x >> (lvl + 1U);
        Digest64 parent;
        if (tid < active) {
            parent = blake2b512_hash_node(smem[2U * tid], smem[2U * tid + 1U]);
        }
        __syncthreads();
        if (tid < active) {
            smem[tid] = parent;
        }
        __syncthreads();
    }

    const uint32_t out_count = blockDim.x >> cut;
    if (tid < out_count) {
        const size_t dst_base = static_cast<size_t>(leaf_base >> cut)
            + static_cast<size_t>(blockIdx.x) * out_count;
        d_nodes_level_cut[dst_base + tid] = smem[tid];
    }
}

__global__ void merkle_internal_level_kernel(
    const Digest64* __restrict__ src,
    Digest64* __restrict__ dst,
    size_t parent_len) {
    const size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i < parent_len) {
        dst[i] = blake2b512_hash_node(src[2U * i], src[2U * i + 1U]);
    }
}

int launch_merkle_internal_levels(
    Digest64* d_nodes,
    size_t num_leaves,
    uint32_t depth,
    uint32_t cut) {
    const size_t cut_off = merkle_level_start(num_leaves, cut);
    for (uint32_t level = cut; level < depth; ++level) {
        const size_t src_start = merkle_level_start(num_leaves, level) - cut_off;
        const size_t dst_start = merkle_level_start(num_leaves, level + 1U) - cut_off;
        const size_t parent_len = num_leaves >> (level + 1U);
        const unsigned blocks = static_cast<unsigned>((parent_len + 255U) / 256U);
        merkle_internal_level_kernel<<<blocks, 256U>>>(
            d_nodes + src_start, d_nodes + dst_start, parent_len);
        WHIR_CUDA_CHECK(cudaGetLastError());
    }
    return 0;
}

// ============================================================================
// Stage 3: Parallel Fp^5 Sumcheck, WHIR Folding & Hop-4 AIR/GKR Kernels
// ============================================================================

__global__ void eq_table_expand_kernel(
    const Ext5* __restrict__ src,
    Ext5* __restrict__ dst,
    size_t prev_len,
    Ext5 omr,
    Ext5 r) {
    const size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i < prev_len) {
        const Ext5 v = src[i];
        dst[i] = ext5_mul(v, omr);
        dst[prev_len + i] = ext5_mul(v, r);
    }
}

// Computes partial inner products `sum_i col_c[i] * w[i]` (`blockIdx.y = c`).
// If `has_mask_5cols` is true and `blockIdx.y == num_cols`, computes
// `sum_i Ext5(col_{num_cols..num_cols+5}[i]) * w[i]`.
__global__ void inner_prod_base_cols_stage1_kernel(
    const uint64_t* __restrict__ d_cols,
    const Ext5* __restrict__ d_w,
    size_t n,
    uint32_t num_cols,
    bool has_mask_5cols,
    Ext5* __restrict__ d_partials,
    size_t blocks_per_col) {
    __shared__ Ext5 warp_smem[8];
    const uint32_t col = blockIdx.y;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    Ext5 acc = ext5_zero();

    if (col < num_cols) {
        const uint64_t* col_ptr = d_cols + static_cast<size_t>(col) * n;
        for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
             i < n;
             i += stride) {
            const uint64_t v = gl_canon(col_ptr[i]);
            acc = ext5_add(acc, ext5_mul_base(d_w[i], v));
        }
    } else if (has_mask_5cols && col == num_cols) {
        const uint64_t* c0 = d_cols + static_cast<size_t>(num_cols + 0U) * n;
        const uint64_t* c1 = d_cols + static_cast<size_t>(num_cols + 1U) * n;
        const uint64_t* c2 = d_cols + static_cast<size_t>(num_cols + 2U) * n;
        const uint64_t* c3 = d_cols + static_cast<size_t>(num_cols + 3U) * n;
        const uint64_t* c4 = d_cols + static_cast<size_t>(num_cols + 4U) * n;
        for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
             i < n;
             i += stride) {
            Ext5 g = {{
                gl_canon(c0[i]), gl_canon(c1[i]), gl_canon(c2[i]),
                gl_canon(c3[i]), gl_canon(c4[i]),
            }};
            acc = ext5_add(acc, ext5_mul(g, d_w[i]));
        }
    }

    const Ext5 block_sum = block_reduce_ext5_256(acc, warp_smem);
    if (threadIdx.x == 0U) {
        d_partials[static_cast<size_t>(col) * blocks_per_col + blockIdx.x] = block_sum;
    }
}

// Generic stage-2 finalizer: reduces `count` Ext5 vectors per row (`blockIdx.y = row`),
// each vector having `lanes` elements interleaved (`d_partials[(row * count + i) * lanes + l]`).
__global__ void reduce_ext5_stage2_kernel(
    const Ext5* __restrict__ d_partials,
    size_t count,
    uint32_t lanes,
    Ext5* __restrict__ d_out) {
    __shared__ Ext5 warp_smem[8];
    const size_t row = blockIdx.y;
    const uint32_t lane = blockIdx.x;
    const size_t row_base = row * count * lanes;
    Ext5 acc = ext5_zero();
    for (size_t i = threadIdx.x; i < count; i += blockDim.x) {
        acc = ext5_add(acc, d_partials[row_base + i * lanes + lane]);
    }
    const Ext5 sum = block_reduce_ext5_256(acc, warp_smem);
    if (threadIdx.x == 0U) {
        d_out[row * lanes + lane] = sum;
    }
}

__global__ void combine_base_cols_ext5_kernel(
    const uint64_t* __restrict__ d_cols,
    const Ext5* __restrict__ d_gamma_pows,
    size_t n,
    uint32_t num_cols,
    bool has_mask_5cols,
    Ext5 zook_rho,
    Ext5* __restrict__ d_out) {
    const size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i >= n) {
        return;
    }
    Ext5 acc = ext5_zero();
    for (uint32_t c = 0U; c < num_cols; ++c) {
        const uint64_t v = gl_canon(d_cols[static_cast<size_t>(c) * n + i]);
        acc = ext5_add(acc, ext5_mul_base(d_gamma_pows[c], v));
    }
    if (has_mask_5cols) {
        Ext5 g = {{
            gl_canon(d_cols[static_cast<size_t>(num_cols + 0U) * n + i]),
            gl_canon(d_cols[static_cast<size_t>(num_cols + 1U) * n + i]),
            gl_canon(d_cols[static_cast<size_t>(num_cols + 2U) * n + i]),
            gl_canon(d_cols[static_cast<size_t>(num_cols + 3U) * n + i]),
            gl_canon(d_cols[static_cast<size_t>(num_cols + 4U) * n + i]),
        }};
        acc = ext5_add(acc, ext5_mul(zook_rho, g));
    }
    d_out[i] = acc;
}

// Parallel segmented Horner evaluation of `sum_{i=0}^{n-1} f[i] * z^i`.
__global__ void horner_eval_stage1_kernel(
    const Ext5* __restrict__ d_f,
    size_t n,
    Ext5 z,
    size_t chunk_per_thread,
    Ext5* __restrict__ d_partials) {
    __shared__ Ext5 warp_smem[8];
    const size_t tid = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const size_t start = tid * chunk_per_thread;
    Ext5 local = ext5_zero();
    if (start < n) {
        const size_t end = (start + chunk_per_thread < n) ? (start + chunk_per_thread) : n;
        for (size_t i = end; i > start; --i) {
            local = ext5_add(ext5_mul(local, z), d_f[i - 1U]);
        }
        if (start > 0U) {
            local = ext5_mul(local, ext5_pow(z, static_cast<uint64_t>(start)));
        }
    }
    const Ext5 sum = block_reduce_ext5_256(local, warp_smem);
    if (threadIdx.x == 0U) {
        d_partials[blockIdx.x] = sum;
    }
}

// Adds `coeff * z^i` into `d_w[i]` for `i in 0..n` using contiguous chunks per thread.
__global__ void add_pow_weight_kernel(
    Ext5* __restrict__ d_w,
    size_t n,
    Ext5 coeff,
    Ext5 z,
    size_t chunk_per_thread) {
    const size_t tid = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const size_t start = tid * chunk_per_thread;
    if (start >= n) {
        return;
    }
    const size_t end = (start + chunk_per_thread < n) ? (start + chunk_per_thread) : n;
    Ext5 cur = ext5_mul(coeff, ext5_pow(z, static_cast<uint64_t>(start)));
    for (size_t i = start; i < end; ++i) {
        d_w[i] = ext5_add(d_w[i], cur);
        cur = ext5_mul(cur, z);
    }
}

__global__ void add_msb_sparse_weight_kernel(
    Ext5* __restrict__ d_w,
    size_t n_half,
    Ext5 beta,
    const Ext5* __restrict__ d_msb_weights,
    size_t weight_len) {
    const size_t off = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (off < weight_len) {
        d_w[n_half + off] = ext5_add(d_w[n_half + off], ext5_mul(beta, d_msb_weights[off]));
    }
}

// Stage-1 parallel WHIR degree-2 sumcheck round: computes `(q0, q1, q2)` block partials.
__global__ void sumcheck_deg2_stage1_kernel(
    const Ext5* __restrict__ d_f,
    const Ext5* __restrict__ d_w,
    size_t pairs,
    Ext5* __restrict__ d_partials) {
    __shared__ Ext5 warp_smem[8];
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    Ext5 a0 = ext5_zero();
    Ext5 a1 = ext5_zero();
    Ext5 a2 = ext5_zero();

    for (size_t j = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         j < pairs;
         j += stride) {
        Ext5 q0, q1, q2;
        sumcheck_deg2_pair_eval(
            d_f[2U * j], d_f[2U * j + 1U],
            d_w[2U * j], d_w[2U * j + 1U],
            q0, q1, q2);
        a0 = ext5_add(a0, q0);
        a1 = ext5_add(a1, q1);
        a2 = ext5_add(a2, q2);
    }

    const Ext5 s0 = block_reduce_ext5_256(a0, warp_smem);
    __syncthreads();
    const Ext5 s1 = block_reduce_ext5_256(a1, warp_smem);
    __syncthreads();
    const Ext5 s2 = block_reduce_ext5_256(a2, warp_smem);

    if (threadIdx.x == 0U) {
        d_partials[static_cast<size_t>(blockIdx.x) * 3U + 0U] = s0;
        d_partials[static_cast<size_t>(blockIdx.x) * 3U + 1U] = s1;
        d_partials[static_cast<size_t>(blockIdx.x) * 3U + 2U] = s2;
    }
}

// LSB multilinear fold of one `Ext5` vector: `dst[i] = fold_pair(src[2i], src[2i+1], alpha)`.
__global__ void fold_ext5_lsb_kernel(
    const Ext5* __restrict__ src,
    Ext5* __restrict__ dst,
    size_t half,
    Ext5 alpha) {
    const size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i < half) {
        dst[i] = ext5_fold_pair(src[2U * i], src[2U * i + 1U], alpha);
    }
}

// Fused LSB fold of BOTH `(f, w)` in one kernel launch.
__global__ void fold_pair_ext5_lsb_kernel(
    const Ext5* __restrict__ f_src,
    Ext5* __restrict__ f_dst,
    const Ext5* __restrict__ w_src,
    Ext5* __restrict__ w_dst,
    size_t half,
    Ext5 alpha) {
    const size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i < half) {
        f_dst[i] = ext5_fold_pair(f_src[2U * i], f_src[2U * i + 1U], alpha);
        w_dst[i] = ext5_fold_pair(w_src[2U * i], w_src[2U * i + 1U], alpha);
    }
}

// Fused LSB fold of `num_vecs` equal-length contiguous `Ext5` arrays (`[num_vecs][2*half] -> [num_vecs][half]`).
__global__ void fold_many_ext5_lsb_kernel(
    const Ext5* __restrict__ src,
    Ext5* __restrict__ dst,
    size_t half,
    uint32_t num_vecs,
    Ext5 alpha) {
    const size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const uint32_t v = blockIdx.y;
    if (i < half && v < num_vecs) {
        const size_t src_base = static_cast<size_t>(v) * (2U * half);
        const size_t dst_base = static_cast<size_t>(v) * half;
        dst[dst_base + i] = ext5_fold_pair(
            src[src_base + 2U * i], src[src_base + 2U * i + 1U], alpha);
    }
}

// Expands `num_cols` base-field columns `[num_cols][n]` into `Ext5` `[num_cols][n]`.
__global__ void expand_base_cols_to_ext5_kernel(
    const uint64_t* __restrict__ d_cols,
    Ext5* __restrict__ d_ext5_cols,
    size_t n,
    uint32_t num_cols) {
    const size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const uint32_t c = blockIdx.y;
    if (i < n && c < num_cols) {
        const size_t idx = static_cast<size_t>(c) * n + i;
        d_ext5_cols[idx] = ext5_from_base(d_cols[idx]);
    }
}

// Hop-4 outer AIR degree-3 sumcheck round: evaluates `[evals[0..3]]` over
// device-resident `[22][2*pairs]` (`0: eq_tau`, `1: eq_rlu`, `2..22: cur_cols[0..20]`).
__global__ void hop4_air_outer_round_stage1_kernel(
    const Ext5* __restrict__ d_vecs,
    size_t pairs,
    Ext5 zeta,
    Ext5 alpha_lu,
    Ext5 lam_num,
    Ext5 lam_den,
    Ext5 lu_scale,
    Ext5* __restrict__ d_partials) {
    __shared__ Ext5 warp_smem[8];
    const size_t len = 2U * pairs;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    Ext5 acc[4] = {ext5_zero(), ext5_zero(), ext5_zero(), ext5_zero()};

    for (size_t p = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         p < pairs;
         p += stride) {
        const Ext5 e0 = d_vecs[0U * len + 2U * p];
        const Ext5 e1 = d_vecs[0U * len + 2U * p + 1U];
        const Ext5 l0 = d_vecs[1U * len + 2U * p];
        const Ext5 l1 = d_vecs[1U * len + 2U * p + 1U];
        Ext5 c0[20], c1[20];
        for (int c = 0; c < 20; ++c) {
            const size_t base = static_cast<size_t>(2 + c) * len;
            c0[c] = d_vecs[base + 2U * p];
            c1[c] = d_vecs[base + 2U * p + 1U];
        }
        Ext5 local[4];
        eval_hop4_air_outer_pair(
            e0, e1, l0, l1, c0, c1,
            zeta, alpha_lu, lam_num, lam_den, lu_scale, local);
        #pragma unroll
        for (int t = 0; t < 4; ++t) {
            acc[t] = ext5_add(acc[t], local[t]);
        }
    }

    Ext5 sums[4];
    #pragma unroll
    for (int t = 0; t < 4; ++t) {
        sums[t] = block_reduce_ext5_256(acc[t], warp_smem);
        __syncthreads();
    }
    if (threadIdx.x == 0U) {
        #pragma unroll
        for (int t = 0; t < 4; ++t) {
            d_partials[static_cast<size_t>(blockIdx.x) * 4U + t] = sums[t];
        }
    }
}

// Hop-4 GKR fractional-addition degree-3 sumcheck round over
// device-resident `[5][2*pairs]` (`0: eq_l`, `1: e_num`, `2: o_num`, `3: e_den`, `4: o_den`).
__global__ void hop4_gkr_layer_round_stage1_kernel(
    const Ext5* __restrict__ d_vecs,
    size_t pairs,
    Ext5 lam_l,
    Ext5* __restrict__ d_partials) {
    __shared__ Ext5 warp_smem[8];
    const size_t len = 2U * pairs;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    Ext5 acc[4] = {ext5_zero(), ext5_zero(), ext5_zero(), ext5_zero()};

    for (size_t p = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         p < pairs;
         p += stride) {
        Ext5 local[4];
        eval_hop4_gkr_layer_pair(
            d_vecs[0U * len + 2U * p], d_vecs[0U * len + 2U * p + 1U],
            d_vecs[1U * len + 2U * p], d_vecs[1U * len + 2U * p + 1U],
            d_vecs[2U * len + 2U * p], d_vecs[2U * len + 2U * p + 1U],
            d_vecs[3U * len + 2U * p], d_vecs[3U * len + 2U * p + 1U],
            d_vecs[4U * len + 2U * p], d_vecs[4U * len + 2U * p + 1U],
            lam_l, local);
        #pragma unroll
        for (int t = 0; t < 4; ++t) {
            acc[t] = ext5_add(acc[t], local[t]);
        }
    }

    Ext5 sums[4];
    #pragma unroll
    for (int t = 0; t < 4; ++t) {
        sums[t] = block_reduce_ext5_256(acc[t], warp_smem);
        __syncthreads();
    }
    if (threadIdx.x == 0U) {
        #pragma unroll
        for (int t = 0; t < 4; ++t) {
            d_partials[static_cast<size_t>(blockIdx.x) * 4U + t] = sums[t];
        }
    }
}

// Incremental column-panel BLAKE2b-512 leaf hasher kernels (`whir_cuda_commit_base_oracle_paneled`).
__global__ void merkle_panel_init_hashers_kernel(
    Blake2b512WordHasher* __restrict__ d_hashers,
    size_t chunk_leaves,
    bool is_zk) {
    const size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i < chunk_leaves) {
        d_hashers[i].init(is_zk ? personal_whir_zk_leaf() : personal_whir_leaf());
    }
}

__global__ void merkle_panel_update_base_kernel(
    Blake2b512WordHasher* __restrict__ d_hashers,
    const uint64_t* __restrict__ d_panel_lde,
    size_t col_stride,
    uint32_t panel_cols,
    uint32_t k,
    size_t chunk_leaves) {
    const size_t local_leaf = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (local_leaf >= chunk_leaves) {
        return;
    }
    const size_t lane_len = static_cast<size_t>(1U) << k;
    const size_t base_row = local_leaf * lane_len;
    Blake2b512WordHasher h = d_hashers[local_leaf];
    for (uint32_t c = 0U; c < panel_cols; ++c) {
        const uint64_t* col_ptr = d_panel_lde + static_cast<size_t>(c) * col_stride + base_row;
        for (size_t u = 0; u < lane_len; ++u) {
            h.push_word(gl_canon(col_ptr[u]));
        }
    }
    d_hashers[local_leaf] = h;
}

__global__ void merkle_panel_finalize_cut_kernel(
    Blake2b512WordHasher* __restrict__ d_hashers,
    uint32_t cut,
    bool is_zk,
    const uint64_t* __restrict__ d_h_keyed_salt,
    uint64_t total_leaves,
    uint64_t leaf_base,
    Digest64* __restrict__ d_nodes_level_cut) {
    __shared__ Digest64 smem[256];
    const uint32_t tid = threadIdx.x;
    const size_t local_leaf = static_cast<size_t>(blockIdx.x) * blockDim.x + tid;
    const uint64_t global_leaf = leaf_base + static_cast<uint64_t>(local_leaf);
    Blake2b512WordHasher h = d_hashers[local_leaf];
    if (is_zk) {
        uint64_t salt[8];
        blake2b512_derive_zk_salt_from_key_state(
            d_h_keyed_salt, total_leaves, global_leaf, salt);
        h.push_words8(salt);
    }
    smem[tid] = h.finalize();
    __syncthreads();

    for (uint32_t lvl = 0U; lvl < cut; ++lvl) {
        const uint32_t active = blockDim.x >> (lvl + 1U);
        Digest64 parent;
        if (tid < active) {
            parent = blake2b512_hash_node(smem[2U * tid], smem[2U * tid + 1U]);
        }
        __syncthreads();
        if (tid < active) {
            smem[tid] = parent;
        }
        __syncthreads();
    }

    const uint32_t out_count = blockDim.x >> cut;
    if (tid < out_count) {
        const size_t dst_base = static_cast<size_t>(leaf_base >> cut)
            + static_cast<size_t>(blockIdx.x) * out_count;
        d_nodes_level_cut[dst_base + tid] = smem[tid];
    }
}

// Option D2 degree-5 `4`-ary GKR sumcheck stage-1 kernel over device-resident `[9][2*pairs]`
// (`0: eq_l`, `1..4: n0..n3`, `5..8: d0..d3`).
__global__ void gkr_4ary_round_stage1_kernel(
    const Ext5* __restrict__ d_vecs,
    size_t pairs,
    Ext5 lam,
    Ext5* __restrict__ d_partials) {
    __shared__ Ext5 warp_smem[8];
    const size_t len = 2U * pairs;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    Ext5 acc[6] = {
        ext5_zero(), ext5_zero(), ext5_zero(),
        ext5_zero(), ext5_zero(), ext5_zero(),
    };

    for (size_t p = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         p < pairs;
         p += stride) {
        Ext5 n0[4], n1[4], d0[4], d1[4], local[6];
        #pragma unroll
        for (int c = 0; c < 4; ++c) {
            n0[c] = d_vecs[static_cast<size_t>(1 + c) * len + 2U * p];
            n1[c] = d_vecs[static_cast<size_t>(1 + c) * len + 2U * p + 1U];
            d0[c] = d_vecs[static_cast<size_t>(5 + c) * len + 2U * p];
            d1[c] = d_vecs[static_cast<size_t>(5 + c) * len + 2U * p + 1U];
        }
        eval_gkr_4ary_pair(
            d_vecs[2U * p], d_vecs[2U * p + 1U],
            n0, n1, d0, d1, lam, local);
        #pragma unroll
        for (int t = 0; t < 6; ++t) {
            acc[t] = ext5_add(acc[t], local[t]);
        }
    }

    Ext5 sums[6];
    #pragma unroll
    for (int t = 0; t < 6; ++t) {
        sums[t] = block_reduce_ext5_256(acc[t], warp_smem);
        __syncthreads();
    }
    if (threadIdx.x == 0U) {
        #pragma unroll
        for (int t = 0; t < 6; ++t) {
            d_partials[static_cast<size_t>(blockIdx.x) * 6U + t] = sums[t];
        }
    }
}

// ============================================================================
// Stage 4: Parallel Smallest-Witness BLAKE2b-512 PoW Grinding Kernel
// ============================================================================

__global__ void pow_grind_window_kernel(
    uint64_t s0, uint64_t s1, uint64_t s2, uint64_t s3,
    uint64_t s4, uint64_t s5, uint64_t s6, uint64_t s7,
    uint64_t start_nonce,
    uint64_t end_nonce,
    uint64_t mask,
    unsigned long long* __restrict__ d_best) {
    const uint64_t gid = static_cast<uint64_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const uint64_t nonce = start_nonce + gid;
    if (nonce >= end_nonce) {
        return;
    }
    const uint64_t state_words[8] = {s0, s1, s2, s3, s4, s5, s6, s7};
    const Digest64 h = blake2b512_pow_hash(state_words, nonce);
    if ((h.w[0] & mask) == 0ULL) {
        atomicMin(d_best, static_cast<unsigned long long>(nonce));
    }
}

} // namespace

// ============================================================================
// Exported C ABI (`whir_cuda_*`)
// ============================================================================

extern "C" {

int whir_cuda_available() noexcept {
    int count = 0;
    const cudaError_t err = cudaGetDeviceCount(&count);
    return (err == cudaSuccess && count > 0) ? 1 : 0;
}

int whir_cuda_device_count(int* out_count) noexcept {
    if (out_count == nullptr) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaGetDeviceCount(out_count));
    return 0;
}

const char* whir_cuda_error_string(int code) noexcept {
    if (code == WHIR_ERR_INVALID_ARG) {
        return "invalid argument";
    }
    return cudaGetErrorString(static_cast<cudaError_t>(code));
}

int whir_cuda_mem_info(int device, size_t* free_bytes, size_t* total_bytes) noexcept {
    if (free_bytes == nullptr || total_bytes == nullptr) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));
    WHIR_CUDA_CHECK(cudaMemGetInfo(free_bytes, total_bytes));
    return 0;
}

int whir_cuda_malloc(int device, size_t bytes, void** ptr_out) noexcept {
    if (ptr_out == nullptr) {
        return WHIR_ERR_INVALID_ARG;
    }
    *ptr_out = nullptr;
    if (bytes == 0U) {
        return 0;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));
    WHIR_CUDA_CHECK(cudaMalloc(ptr_out, bytes));
    return 0;
}

int whir_cuda_free(int device, void* ptr) noexcept {
    if (ptr == nullptr) {
        return 0;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));
    WHIR_CUDA_CHECK(cudaFree(ptr));
    return 0;
}

int whir_cuda_memcpy_h2d(int device, void* dst, const void* src, size_t bytes) noexcept {
    if (bytes == 0U) {
        return 0;
    }
    if (dst == nullptr || src == nullptr) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));
    WHIR_CUDA_CHECK(cudaMemcpyAsync(dst, src, bytes, cudaMemcpyHostToDevice));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_memcpy_d2h(int device, void* dst, const void* src, size_t bytes) noexcept {
    if (bytes == 0U) {
        return 0;
    }
    if (dst == nullptr || src == nullptr) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));
    WHIR_CUDA_CHECK(cudaMemcpyAsync(dst, src, bytes, cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_sync(int device) noexcept {
    WHIR_CUDA_CHECK(cudaSetDevice(device));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

// Evaluates `q_count` contiguous sub-cosets `q_start .. q_start + q_count` of `num_cols`
// base-field columns (each of coefficient length `2^log_n`) onto the bit-reversed coset
// LDE `d_out[num_cols][q_count * 2^log_n]` on GPU.
int whir_cuda_coset_ntt_subcosets(
    int device,
    const uint64_t* d_in_cols,
    uint64_t* d_out_lde,
    uint32_t num_cols,
    uint32_t log_n,
    uint32_t log_inv_rate,
    uint32_t q_start,
    uint32_t q_count,
    uint64_t coset_shift,
    uint64_t omega_domain) noexcept {
    if (d_in_cols == nullptr || d_out_lde == nullptr || num_cols == 0U || q_count == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    const uint32_t log_domain = log_n + log_inv_rate;
    if (log_domain > 32U || static_cast<uint64_t>(q_start) + q_count > (1ULL << log_inv_rate)) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    DeviceBufGuard tw_lo, tw_hi, g_lo, g_hi;
    const int tbl_rc = build_ntt_tables(
        omega_domain, coset_shift, log_n, log_domain, tw_lo, tw_hi, g_lo, g_hi);
    if (tbl_rc != 0) {
        return tbl_rc;
    }

    const size_t n = static_cast<size_t>(1U) << log_n;
    const size_t chunk_rows = static_cast<size_t>(q_count) * n;
    const dim3 init_block(256U, 1U, 1U);
    const dim3 init_grid(
        static_cast<unsigned>((chunk_rows + 255U) / 256U),
        static_cast<unsigned>(num_cols),
        1U);
    ntt_init_subcosets_kernel<<<init_grid, init_block>>>(
        d_in_cols, d_out_lde,
        static_cast<const uint64_t*>(tw_lo.ptr),
        static_cast<const uint64_t*>(tw_hi.ptr),
        static_cast<const uint64_t*>(g_lo.ptr),
        static_cast<const uint64_t*>(g_hi.ptr),
        n, log_inv_rate, q_start, q_count, num_cols);
    WHIR_CUDA_CHECK(cudaGetLastError());

    const uint64_t omega4 = (log_domain >= 2U)
        ? gl_pow(omega_domain, 1ULL << (log_domain - 2U))
        : 1ULL;
    const int ntt_rc = launch_dif_ntt_stages(
        d_out_lde,
        static_cast<const uint64_t*>(tw_lo.ptr),
        static_cast<const uint64_t*>(tw_hi.ptr),
        log_n, log_domain, q_count, num_cols, omega4);
    if (ntt_rc != 0) {
        return ntt_rc;
    }
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

// Host-to-host batched coset LDE producing row-major `h_out_row_major[D][num_cols]`,
// bit-identical to `whir::encode_base_columns`.
int whir_cuda_coset_ntt_batch_host(
    int device,
    const uint64_t* h_in_cols_cm,
    uint64_t* h_out_row_major,
    uint32_t num_cols,
    uint32_t log_n,
    uint32_t log_inv_rate,
    uint64_t coset_shift,
    uint64_t omega_domain) noexcept {
    if (h_in_cols_cm == nullptr || h_out_row_major == nullptr || num_cols == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    const uint32_t log_domain = log_n + log_inv_rate;
    if (log_domain > 32U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const size_t n = static_cast<size_t>(1U) << log_n;
    const size_t d = static_cast<size_t>(1U) << log_domain;
    const uint32_t total_q = 1U << log_inv_rate;

    DeviceBufGuard d_in, d_cm, d_rm;
    WHIR_CUDA_CHECK(cudaMalloc(&d_in.ptr, static_cast<size_t>(num_cols) * n * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        d_in.ptr, h_in_cols_cm,
        static_cast<size_t>(num_cols) * n * sizeof(uint64_t),
        cudaMemcpyHostToDevice));

    WHIR_CUDA_CHECK(cudaMalloc(&d_cm.ptr, static_cast<size_t>(num_cols) * d * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_rm.ptr, static_cast<size_t>(num_cols) * d * sizeof(uint64_t)));

    const int ntt_rc = whir_cuda_coset_ntt_subcosets(
        device,
        static_cast<const uint64_t*>(d_in.ptr),
        static_cast<uint64_t*>(d_cm.ptr),
        num_cols, log_n, log_inv_rate, 0U, total_q, coset_shift, omega_domain);
    if (ntt_rc != 0) {
        return ntt_rc;
    }

    const unsigned blocks = static_cast<unsigned>((d + 255U) / 256U);
    transpose_cm_to_rm_kernel<<<blocks, 256U>>>(
        static_cast<const uint64_t*>(d_cm.ptr),
        static_cast<uint64_t*>(d_rm.ptr),
        d, num_cols);
    WHIR_CUDA_CHECK(cudaGetLastError());

    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_out_row_major, d_rm.ptr,
        static_cast<size_t>(num_cols) * d * sizeof(uint64_t),
        cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

// High-level fused Round-0 base-column LDE + BLAKE2b-512 Merkle tree commitment:
// - If `d_lde_resident_out != nullptr` and `keep_resident != 0`, allocates and keeps
//   the full column-major LDE `[num_cols][D]` in VRAM and stores its pointer in
//   `*d_lde_resident_out` (caller frees via `whir_cuda_free`).
// - Otherwise streams `chunk_q` sub-cosets at a time using bounded VRAM (`< 2 GiB`)
//   to compute the exact same Merkle tree `h_nodes_out[total_nodes]`!
// - `salt_seed_32` is `nullptr` for transparent (`WHIR_LEAF`) or 32-byte key for ZK
//   (`WHIR_ZK_LEAF` with `64 B` keyed leaf salts).
int whir_cuda_commit_base_oracle(
    int device,
    const uint64_t* d_in_cols,
    uint32_t num_cols,
    uint32_t log_n,
    uint32_t log_inv_rate,
    uint32_t k,
    uint32_t cut,
    uint64_t coset_shift,
    uint64_t omega_domain,
    const uint8_t* salt_seed_32,
    int keep_resident,
    uint64_t** d_lde_resident_out,
    Digest64* h_nodes_out) noexcept {
    if (device < 0 || d_in_cols == nullptr || h_nodes_out == nullptr || num_cols == 0U ||
        cut > 8U || log_inv_rate >= 32U || log_n > 32U ||
        log_inv_rate > 32U - log_n) {
        return WHIR_ERR_INVALID_ARG;
    }
    const uint32_t log_domain = log_n + log_inv_rate;
    if (log_domain > 32U || k > log_domain) {
        return WHIR_ERR_INVALID_ARG;
    }
    const uint32_t depth = log_domain - k;
    if (cut > depth) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const size_t n = static_cast<size_t>(1U) << log_n;
    const size_t d = static_cast<size_t>(1U) << log_domain;
    if (static_cast<size_t>(num_cols) > (SIZE_MAX / sizeof(uint64_t)) / d) {
        return WHIR_ERR_INVALID_ARG;
    }
    const size_t num_leaves = static_cast<size_t>(1U) << depth;
    const size_t total_nodes = ((2U * num_leaves) >> cut) - 1U;
    const uint32_t total_q = 1U << log_inv_rate;

    DeviceBufGuard tw_lo, tw_hi, g_lo, g_hi;
    const int tbl_rc = build_ntt_tables(
        omega_domain, coset_shift, log_n, log_domain, tw_lo, tw_hi, g_lo, g_hi);
    if (tbl_rc != 0) {
        return tbl_rc;
    }

    DeviceBufGuard d_nodes_buf;
    WHIR_CUDA_CHECK(cudaMalloc(&d_nodes_buf.ptr, total_nodes * sizeof(Digest64)));
    Digest64* d_nodes = static_cast<Digest64*>(d_nodes_buf.ptr);

    DeviceBufGuard d_salt_key_buf;
    const bool is_zk = (salt_seed_32 != nullptr);
    if (is_zk) {
        uint64_t key_words[4];
        std::memcpy(key_words, salt_seed_32, 32);
        uint64_t h_keyed[8];
        blake2b512_prepare_zk_salt_key_state(key_words, h_keyed);
        WHIR_CUDA_CHECK(cudaMalloc(&d_salt_key_buf.ptr, 8U * sizeof(uint64_t)));
        WHIR_CUDA_CHECK(cudaMemcpyAsync(
            d_salt_key_buf.ptr, h_keyed, 8U * sizeof(uint64_t), cudaMemcpyHostToDevice));
    }

    const uint64_t omega4 = (log_domain >= 2U)
        ? gl_pow(omega_domain, 1ULL << (log_domain - 2U))
        : 1ULL;

    if (keep_resident != 0 && d_lde_resident_out != nullptr) {
        DeviceBufGuard d_lde_buf;
        const size_t lde_bytes = static_cast<size_t>(num_cols) * d * sizeof(uint64_t);
        WHIR_CUDA_CHECK(cudaMalloc(&d_lde_buf.ptr, lde_bytes));
        uint64_t* d_lde = static_cast<uint64_t*>(d_lde_buf.ptr);

        const dim3 init_block(256U, 1U, 1U);
        const dim3 init_grid(
            static_cast<unsigned>((d + 255U) / 256U),
            static_cast<unsigned>(num_cols),
            1U);
        ntt_init_subcosets_kernel<<<init_grid, init_block>>>(
            d_in_cols, d_lde,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            static_cast<const uint64_t*>(g_lo.ptr),
            static_cast<const uint64_t*>(g_hi.ptr),
            n, log_inv_rate, 0U, total_q, num_cols);
        WHIR_CUDA_CHECK(cudaGetLastError());

        const int ntt_rc = launch_dif_ntt_stages(
            d_lde,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            log_n, log_domain, total_q, num_cols, omega4);
        if (ntt_rc != 0) {
            return ntt_rc;
        }

        const uint32_t block_threads = (num_leaves < 256U)
            ? static_cast<uint32_t>(num_leaves)
            : 256U;
        const unsigned leaf_blocks = static_cast<unsigned>(num_leaves / block_threads);
        merkle_hash_leaves_base_kernel<<<leaf_blocks, block_threads>>>(
            d_lde, d, num_cols, k, cut, is_zk,
            static_cast<const uint64_t*>(d_salt_key_buf.ptr),
            static_cast<uint64_t>(num_leaves), 0ULL, d_nodes);
        WHIR_CUDA_CHECK(cudaGetLastError());

        const int int_rc = launch_merkle_internal_levels(d_nodes, num_leaves, depth, cut);
        if (int_rc != 0) {
            return int_rc;
        }
        WHIR_CUDA_CHECK(cudaMemcpyAsync(
            h_nodes_out, d_nodes, total_nodes * sizeof(Digest64), cudaMemcpyDeviceToHost));
        WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));

        *d_lde_resident_out = static_cast<uint64_t*>(d_lde_buf.release());
        return 0;
    }

    // Streaming bounded-VRAM path: choose power-of-2 `chunk_q` such that
    // `chunk_q * n >= 2^(k + cut)` and buffer fits comfortably in free VRAM.
    size_t free_vram = 0, total_vram = 0;
    WHIR_CUDA_CHECK(cudaMemGetInfo(&free_vram, &total_vram));
    const size_t target_bytes = (free_vram > (1ULL << 30)) ? (free_vram / 2U) : (256ULL << 20);
    const size_t min_rows = static_cast<size_t>(1U) << (k + cut);
    uint32_t min_q = 1U;
    while (static_cast<size_t>(min_q) * n < min_rows && min_q < total_q) {
        min_q <<= 1;
    }
    uint32_t chunk_q = total_q;
    while (chunk_q > min_q
           && static_cast<size_t>(num_cols) * static_cast<size_t>(chunk_q) * n * sizeof(uint64_t)
                  > target_bytes) {
        chunk_q >>= 1;
    }

    const size_t chunk_rows = static_cast<size_t>(chunk_q) * n;
    const size_t chunk_leaves = chunk_rows >> k;
    DeviceBufGuard d_chunk_buf;
    WHIR_CUDA_CHECK(cudaMalloc(
        &d_chunk_buf.ptr,
        static_cast<size_t>(num_cols) * chunk_rows * sizeof(uint64_t)));
    uint64_t* d_chunk = static_cast<uint64_t*>(d_chunk_buf.ptr);

    const uint32_t block_threads = (chunk_leaves < 256U)
        ? static_cast<uint32_t>(chunk_leaves)
        : 256U;
    const unsigned leaf_blocks = static_cast<unsigned>(chunk_leaves / block_threads);

    for (uint32_t q_start = 0U; q_start < total_q; q_start += chunk_q) {
        const dim3 init_block(256U, 1U, 1U);
        const dim3 init_grid(
            static_cast<unsigned>((chunk_rows + 255U) / 256U),
            static_cast<unsigned>(num_cols),
            1U);
        ntt_init_subcosets_kernel<<<init_grid, init_block>>>(
            d_in_cols, d_chunk,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            static_cast<const uint64_t*>(g_lo.ptr),
            static_cast<const uint64_t*>(g_hi.ptr),
            n, log_inv_rate, q_start, chunk_q, num_cols);
        WHIR_CUDA_CHECK(cudaGetLastError());

        const int ntt_rc = launch_dif_ntt_stages(
            d_chunk,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            log_n, log_domain, chunk_q, num_cols, omega4);
        if (ntt_rc != 0) {
            return ntt_rc;
        }

        const uint64_t leaf_base = (static_cast<uint64_t>(q_start) * n) >> k;
        merkle_hash_leaves_base_kernel<<<leaf_blocks, block_threads>>>(
            d_chunk, chunk_rows, num_cols, k, cut, is_zk,
            static_cast<const uint64_t*>(d_salt_key_buf.ptr),
            static_cast<uint64_t>(num_leaves), leaf_base, d_nodes);
        WHIR_CUDA_CHECK(cudaGetLastError());
    }

    const int int_rc = launch_merkle_internal_levels(d_nodes, num_leaves, depth, cut);
    if (int_rc != 0) {
        return int_rc;
    }
    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_nodes_out, d_nodes, total_nodes * sizeof(Digest64), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    if (d_lde_resident_out != nullptr) {
        *d_lde_resident_out = nullptr;
    }
    return 0;
}

// High-level fused Round >= 1 `Ext5` polynomial LDE + BLAKE2b-512 Merkle tree commitment
// directly from device-resident `d_poly[2^log_m]`.
// - If `keep_resident != 0` (or `log_m < k`), pins the full `[5][D]` LDE in VRAM and stores
//   it in `*d_lde_resident_out` (`*d_cols5_out = nullptr`).
// - Otherwise streams `chunk_q` sub-cosets at a time using bounded VRAM (`<= 4 GiB`), sets
//   `*d_lde_resident_out = nullptr`, and returns the deinterleaved `[5][2^log_m]` coefficients
//   in `*d_cols5_out` for on-demand sub-coset leaf openings (`whir_cuda_gather_ext5_leaves_from_coeffs`).
int whir_cuda_commit_ext5_oracle(
    int device,
    const Ext5* d_poly,
    uint32_t log_m,
    uint32_t log_inv_rate,
    uint32_t k,
    uint32_t cut,
    uint64_t coset_shift,
    uint64_t omega_domain,
    const uint8_t* salt_seed_32,
    int keep_resident,
    uint64_t** d_lde_resident_out,
    uint64_t** d_cols5_out,
    Digest64* h_nodes_out) noexcept {
    if (device < 0 || d_poly == nullptr || d_lde_resident_out == nullptr ||
        d_cols5_out == nullptr || h_nodes_out == nullptr || cut > 8U ||
        log_inv_rate >= 32U || log_m > 32U || log_inv_rate > 32U - log_m) {
        return WHIR_ERR_INVALID_ARG;
    }
    const uint32_t log_domain = log_m + log_inv_rate;
    if (log_domain > 32U || k > log_domain) {
        return WHIR_ERR_INVALID_ARG;
    }
    const uint32_t depth = log_domain - k;
    if (cut > depth) {
        return WHIR_ERR_INVALID_ARG;
    }
    *d_lde_resident_out = nullptr;
    *d_cols5_out = nullptr;
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const size_t n = static_cast<size_t>(1U) << log_m;
    const size_t d = static_cast<size_t>(1U) << log_domain;
    if (static_cast<size_t>(5U) > (SIZE_MAX / sizeof(uint64_t)) / d) {
        return WHIR_ERR_INVALID_ARG;
    }
    const size_t num_leaves = static_cast<size_t>(1U) << depth;
    const size_t total_nodes = ((2U * num_leaves) >> cut) - 1U;
    const uint32_t total_q = 1U << log_inv_rate;

    DeviceBufGuard d_cols_buf, d_nodes_buf, tw_lo, tw_hi, g_lo, g_hi, d_salt_key_buf;
    WHIR_CUDA_CHECK(cudaMalloc(&d_cols_buf.ptr, 5U * n * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_nodes_buf.ptr, total_nodes * sizeof(Digest64)));

    deinterleave_ext5_cols_kernel<<<static_cast<unsigned>((n + 255U) / 256U), 256U>>>(
        d_poly, static_cast<uint64_t*>(d_cols_buf.ptr), n);
    WHIR_CUDA_CHECK(cudaGetLastError());

    const int tbl_rc = build_ntt_tables(
        omega_domain, coset_shift, log_m, log_domain, tw_lo, tw_hi, g_lo, g_hi);
    if (tbl_rc != 0) {
        return tbl_rc;
    }

    const bool is_zk = (salt_seed_32 != nullptr);
    if (is_zk) {
        uint64_t key_words[4];
        std::memcpy(key_words, salt_seed_32, 32);
        uint64_t h_keyed[8];
        blake2b512_prepare_zk_salt_key_state(key_words, h_keyed);
        WHIR_CUDA_CHECK(cudaMalloc(&d_salt_key_buf.ptr, 8U * sizeof(uint64_t)));
        WHIR_CUDA_CHECK(cudaMemcpyAsync(
            d_salt_key_buf.ptr, h_keyed, 8U * sizeof(uint64_t), cudaMemcpyHostToDevice));
    }

    const uint64_t omega4 = (log_domain >= 2U)
        ? gl_pow(omega_domain, 1ULL << (log_domain - 2U))
        : 1ULL;
    Digest64* d_nodes = static_cast<Digest64*>(d_nodes_buf.ptr);

    const bool resident = (keep_resident != 0) || (log_m < k);
    if (resident) {
        DeviceBufGuard d_lde_buf;
        WHIR_CUDA_CHECK(cudaMalloc(&d_lde_buf.ptr, 5U * d * sizeof(uint64_t)));
        uint64_t* d_lde = static_cast<uint64_t*>(d_lde_buf.ptr);

        const dim3 init_block(256U, 1U, 1U);
        const dim3 init_grid(static_cast<unsigned>((d + 255U) / 256U), 5U, 1U);
        ntt_init_subcosets_kernel<<<init_grid, init_block>>>(
            static_cast<const uint64_t*>(d_cols_buf.ptr), d_lde,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            static_cast<const uint64_t*>(g_lo.ptr),
            static_cast<const uint64_t*>(g_hi.ptr),
            n, log_inv_rate, 0U, total_q, 5U);
        WHIR_CUDA_CHECK(cudaGetLastError());

        const int ntt_rc = launch_dif_ntt_stages(
            d_lde,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            log_m, log_domain, total_q, 5U, omega4);
        if (ntt_rc != 0) {
            return ntt_rc;
        }

        const uint32_t block_threads = (num_leaves < 256U)
            ? static_cast<uint32_t>(num_leaves)
            : 256U;
        const unsigned leaf_blocks = static_cast<unsigned>(num_leaves / block_threads);
        merkle_hash_leaves_ext5_kernel<<<leaf_blocks, block_threads>>>(
            d_lde, d, k, cut, is_zk,
            static_cast<const uint64_t*>(d_salt_key_buf.ptr),
            static_cast<uint64_t>(num_leaves), 0ULL, d_nodes);
        WHIR_CUDA_CHECK(cudaGetLastError());

        const int int_rc = launch_merkle_internal_levels(d_nodes, num_leaves, depth, cut);
        if (int_rc != 0) {
            return int_rc;
        }
        WHIR_CUDA_CHECK(cudaMemcpyAsync(
            h_nodes_out, d_nodes, total_nodes * sizeof(Digest64), cudaMemcpyDeviceToHost));
        WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));

        *d_lde_resident_out = static_cast<uint64_t*>(d_lde_buf.release());
        return 0;
    }

    // Streaming bounded-VRAM path: choose power-of-2 `chunk_q` such that
    // `chunk_q * n >= 2^(k + cut)` and buffer fits comfortably in `<= min(free_vram / 2, 4 GiB)`.
    size_t free_vram = 0, total_vram = 0;
    WHIR_CUDA_CHECK(cudaMemGetInfo(&free_vram, &total_vram));
    const size_t half_free = (free_vram > (1ULL << 30)) ? (free_vram / 2U) : (256ULL << 20);
    const size_t max_chunk_bytes = 4ULL << 30;
    const size_t target_bytes = (half_free < max_chunk_bytes) ? half_free : max_chunk_bytes;
    const size_t min_rows = static_cast<size_t>(1U) << (k + cut);
    uint32_t min_q = 1U;
    while (static_cast<size_t>(min_q) * n < min_rows && min_q < total_q) {
        min_q <<= 1;
    }
    uint32_t chunk_q = total_q;
    while (chunk_q > min_q
           && static_cast<size_t>(5U) * static_cast<size_t>(chunk_q) * n * sizeof(uint64_t)
                  > target_bytes) {
        chunk_q >>= 1;
    }

    const size_t chunk_rows = static_cast<size_t>(chunk_q) * n;
    const size_t chunk_leaves = chunk_rows >> k;
    DeviceBufGuard d_chunk_buf;
    WHIR_CUDA_CHECK(cudaMalloc(
        &d_chunk_buf.ptr,
        static_cast<size_t>(5U) * chunk_rows * sizeof(uint64_t)));
    uint64_t* d_chunk = static_cast<uint64_t*>(d_chunk_buf.ptr);

    const uint32_t block_threads = (chunk_leaves < 256U)
        ? static_cast<uint32_t>(chunk_leaves)
        : 256U;
    const unsigned leaf_blocks = static_cast<unsigned>(chunk_leaves / block_threads);

    for (uint32_t q_start = 0U; q_start < total_q; q_start += chunk_q) {
        const dim3 init_block(256U, 1U, 1U);
        const dim3 init_grid(
            static_cast<unsigned>((chunk_rows + 255U) / 256U),
            5U,
            1U);
        ntt_init_subcosets_kernel<<<init_grid, init_block>>>(
            static_cast<const uint64_t*>(d_cols_buf.ptr), d_chunk,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            static_cast<const uint64_t*>(g_lo.ptr),
            static_cast<const uint64_t*>(g_hi.ptr),
            n, log_inv_rate, q_start, chunk_q, 5U);
        WHIR_CUDA_CHECK(cudaGetLastError());

        const int ntt_rc = launch_dif_ntt_stages(
            d_chunk,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            log_m, log_domain, chunk_q, 5U, omega4);
        if (ntt_rc != 0) {
            return ntt_rc;
        }

        const uint64_t leaf_base = (static_cast<uint64_t>(q_start) * n) >> k;
        merkle_hash_leaves_ext5_kernel<<<leaf_blocks, block_threads>>>(
            d_chunk, chunk_rows, k, cut, is_zk,
            static_cast<const uint64_t*>(d_salt_key_buf.ptr),
            static_cast<uint64_t>(num_leaves), leaf_base, d_nodes);
        WHIR_CUDA_CHECK(cudaGetLastError());
    }

    const int int_rc = launch_merkle_internal_levels(d_nodes, num_leaves, depth, cut);
    if (int_rc != 0) {
        return int_rc;
    }
    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_nodes_out, d_nodes, total_nodes * sizeof(Digest64), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));

    *d_cols5_out = static_cast<uint64_t*>(d_cols_buf.release());
    return 0;
}

// Gathers `num_indices` base leaf payloads from resident `d_lde[num_cols][col_stride]`
// (each leaf = `num_cols * 2^k` `u64` words in exact `write_base_leaf_payload` order).
int whir_cuda_gather_base_leaves(
    int device,
    const uint64_t* d_lde,
    size_t col_stride,
    uint32_t num_cols,
    uint32_t k,
    const uint64_t* h_leaf_indices,
    size_t num_indices,
    uint64_t* h_out_words) noexcept {
    if (num_indices == 0U) {
        return 0;
    }
    if (d_lde == nullptr || h_leaf_indices == nullptr || h_out_words == nullptr || num_cols == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const size_t total_words = num_indices * static_cast<size_t>(num_cols) * (static_cast<size_t>(1U) << k);
    DeviceBufGuard d_idx, d_out;
    WHIR_CUDA_CHECK(cudaMalloc(&d_idx.ptr, num_indices * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_out.ptr, total_words * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        d_idx.ptr, h_leaf_indices, num_indices * sizeof(uint64_t), cudaMemcpyHostToDevice));

    gather_base_leaves_kernel<<<static_cast<unsigned>((total_words + 255U) / 256U), 256U>>>(
        d_lde, col_stride, num_cols, k,
        static_cast<const uint64_t*>(d_idx.ptr), num_indices,
        static_cast<uint64_t*>(d_out.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_out_words, d_out.ptr, total_words * sizeof(uint64_t), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

// Gathers `num_indices` Round >= 1 `Ext5` leaf payloads from resident `d_lde[5][col_stride]`
// (each leaf = `5 * 2^k` `u64` words in exact `write_ext5_leaf_payload` order).
int whir_cuda_gather_ext5_leaves(
    int device,
    const uint64_t* d_lde,
    size_t col_stride,
    uint32_t k,
    const uint64_t* h_leaf_indices,
    size_t num_indices,
    uint64_t* h_out_words) noexcept {
    if (num_indices == 0U) {
        return 0;
    }
    if (d_lde == nullptr || h_leaf_indices == nullptr || h_out_words == nullptr) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const size_t total_words = num_indices * 5U * (static_cast<size_t>(1U) << k);
    DeviceBufGuard d_idx, d_out;
    WHIR_CUDA_CHECK(cudaMalloc(&d_idx.ptr, num_indices * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_out.ptr, total_words * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        d_idx.ptr, h_leaf_indices, num_indices * sizeof(uint64_t), cudaMemcpyHostToDevice));

    gather_ext5_leaves_kernel<<<static_cast<unsigned>((total_words + 255U) / 256U), 256U>>>(
        d_lde, col_stride, k,
        static_cast<const uint64_t*>(d_idx.ptr), num_indices,
        static_cast<uint64_t*>(d_out.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_out_words, d_out.ptr, total_words * sizeof(uint64_t), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

// Recomputes ONLY the touched sub-cosets on GPU (bounded VRAM) to gather `num_indices`
// base leaf payloads from `d_in_cols[num_cols][2^log_n]` when the full LDE was streamed.
// Requires `log_n >= k` (always holds in WHIR ladders).
int whir_cuda_gather_base_leaves_from_coeffs(
    int device,
    const uint64_t* d_in_cols,
    uint32_t num_cols,
    uint32_t log_n,
    uint32_t log_inv_rate,
    uint32_t k,
    uint64_t coset_shift,
    uint64_t omega_domain,
    const uint64_t* h_leaf_indices,
    size_t num_indices,
    uint64_t* h_out_words) noexcept {
    if (num_indices == 0U) {
        return 0;
    }
    if (d_in_cols == nullptr || h_leaf_indices == nullptr || h_out_words == nullptr
        || num_cols == 0U || log_n < k) {
        return WHIR_ERR_INVALID_ARG;
    }
    const uint32_t log_domain = log_n + log_inv_rate;
    if (log_domain > 32U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const size_t n = static_cast<size_t>(1U) << log_n;
    const size_t leaves_per_q = n >> k;
    const uint32_t total_q = 1U << log_inv_rate;
    const size_t words_per_leaf = static_cast<size_t>(num_cols) * (static_cast<size_t>(1U) << k);

    DeviceBufGuard tw_lo, tw_hi, g_lo, g_hi, d_sub_lde;
    const int tbl_rc = build_ntt_tables(
        omega_domain, coset_shift, log_n, log_domain, tw_lo, tw_hi, g_lo, g_hi);
    if (tbl_rc != 0) {
        return tbl_rc;
    }
    WHIR_CUDA_CHECK(cudaMalloc(
        &d_sub_lde.ptr, static_cast<size_t>(num_cols) * n * sizeof(uint64_t)));
    uint64_t* d_sub = static_cast<uint64_t*>(d_sub_lde.ptr);

    const uint64_t omega4 = (log_domain >= 2U)
        ? gl_pow(omega_domain, 1ULL << (log_domain - 2U))
        : 1ULL;

    // Group requested indices by sub-coset `q = leaf_idx / leaves_per_q`.
    DeviceBufGuard d_idx_buf, d_out_buf;
    WHIR_CUDA_CHECK(cudaMalloc(&d_idx_buf.ptr, num_indices * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_out_buf.ptr, num_indices * words_per_leaf * sizeof(uint64_t)));

    // Small stack/heap-free per-subcoset pass: iterate over `q in 0..total_q`,
    // only evaluating sub-cosets actually referenced by `h_leaf_indices`.
    uint64_t* h_local_idx = new uint64_t[num_indices];
    size_t* h_orig_pos = new size_t[num_indices];
    uint64_t* h_tmp_words = new uint64_t[num_indices * words_per_leaf];
    int rc = 0;

    for (uint32_t q = 0U; q < total_q; ++q) {
        size_t match_count = 0U;
        for (size_t i = 0; i < num_indices; ++i) {
            const uint64_t leaf_idx = h_leaf_indices[i];
            if (static_cast<uint32_t>(leaf_idx / leaves_per_q) == q) {
                h_local_idx[match_count] = leaf_idx - static_cast<uint64_t>(q) * leaves_per_q;
                h_orig_pos[match_count] = i;
                ++match_count;
            }
        }
        if (match_count == 0U) {
            continue;
        }

        const dim3 init_block(256U, 1U, 1U);
        const dim3 init_grid(
            static_cast<unsigned>((n + 255U) / 256U),
            static_cast<unsigned>(num_cols),
            1U);
        ntt_init_subcosets_kernel<<<init_grid, init_block>>>(
            d_in_cols, d_sub,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            static_cast<const uint64_t*>(g_lo.ptr),
            static_cast<const uint64_t*>(g_hi.ptr),
            n, log_inv_rate, q, 1U, num_cols);
        cudaError_t err = cudaGetLastError();
        if (err != cudaSuccess) {
            rc = static_cast<int>(err);
            break;
        }
        rc = launch_dif_ntt_stages(
            d_sub,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            log_n, log_domain, 1U, num_cols, omega4);
        if (rc != 0) {
            break;
        }

        err = cudaMemcpyAsync(
            d_idx_buf.ptr, h_local_idx, match_count * sizeof(uint64_t), cudaMemcpyHostToDevice);
        if (err != cudaSuccess) {
            rc = static_cast<int>(err);
            break;
        }
        const size_t total_w = match_count * words_per_leaf;
        gather_base_leaves_kernel<<<static_cast<unsigned>((total_w + 255U) / 256U), 256U>>>(
            d_sub, n, num_cols, k,
            static_cast<const uint64_t*>(d_idx_buf.ptr), match_count,
            static_cast<uint64_t*>(d_out_buf.ptr));
        err = cudaGetLastError();
        if (err != cudaSuccess) {
            rc = static_cast<int>(err);
            break;
        }
        err = cudaMemcpyAsync(
            h_tmp_words, d_out_buf.ptr, total_w * sizeof(uint64_t), cudaMemcpyDeviceToHost);
        if (err != cudaSuccess) {
            rc = static_cast<int>(err);
            break;
        }
        err = cudaStreamSynchronize(cudaStreamPerThread);
        if (err != cudaSuccess) {
            rc = static_cast<int>(err);
            break;
        }

        for (size_t j = 0; j < match_count; ++j) {
            std::memcpy(
                h_out_words + h_orig_pos[j] * words_per_leaf,
                h_tmp_words + j * words_per_leaf,
                words_per_leaf * sizeof(uint64_t));
        }
    }

    delete[] h_local_idx;
    delete[] h_orig_pos;
    delete[] h_tmp_words;
    return rc;
}

// Recomputes ONLY the touched sub-cosets on GPU (bounded VRAM) to gather `num_indices`
// Round >= 1 `Ext5` leaf payloads from deinterleaved `d_cols5[5][2^log_m]` when the full
// `[5][D]` LDE was streamed. Requires `log_m >= k` (enforced by `whir_cuda_commit_ext5_oracle`).
int whir_cuda_gather_ext5_leaves_from_coeffs(
    int device,
    const uint64_t* d_cols5,
    uint32_t log_m,
    uint32_t log_inv_rate,
    uint32_t k,
    uint64_t coset_shift,
    uint64_t omega_domain,
    const uint64_t* h_leaf_indices,
    size_t num_indices,
    uint64_t* h_out_words) noexcept {
    if (num_indices == 0U) {
        return 0;
    }
    if (device < 0 || d_cols5 == nullptr || h_leaf_indices == nullptr || h_out_words == nullptr ||
        log_m < k || log_inv_rate >= 32U || log_m > 32U || log_inv_rate > 32U - log_m) {
        return WHIR_ERR_INVALID_ARG;
    }
    const uint32_t log_domain = log_m + log_inv_rate;
    if (log_domain > 32U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const size_t n = static_cast<size_t>(1U) << log_m;
    const size_t leaves_per_q = n >> k;
    const uint32_t total_q = 1U << log_inv_rate;
    const uint64_t total_leaves = static_cast<uint64_t>(total_q) * leaves_per_q;
    for (size_t i = 0; i < num_indices; ++i) {
        if (h_leaf_indices[i] >= total_leaves) {
            return WHIR_ERR_INVALID_ARG;
        }
    }
    const size_t words_per_leaf = static_cast<size_t>(5U) * (static_cast<size_t>(1U) << k);

    DeviceBufGuard tw_lo, tw_hi, g_lo, g_hi, d_sub_lde;
    const int tbl_rc = build_ntt_tables(
        omega_domain, coset_shift, log_m, log_domain, tw_lo, tw_hi, g_lo, g_hi);
    if (tbl_rc != 0) {
        return tbl_rc;
    }
    WHIR_CUDA_CHECK(cudaMalloc(&d_sub_lde.ptr, 5U * n * sizeof(uint64_t)));
    uint64_t* d_sub = static_cast<uint64_t*>(d_sub_lde.ptr);

    const uint64_t omega4 = (log_domain >= 2U)
        ? gl_pow(omega_domain, 1ULL << (log_domain - 2U))
        : 1ULL;

    DeviceBufGuard d_idx_buf, d_out_buf;
    WHIR_CUDA_CHECK(cudaMalloc(&d_idx_buf.ptr, num_indices * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_out_buf.ptr, num_indices * words_per_leaf * sizeof(uint64_t)));

    uint64_t* h_local_idx = new uint64_t[num_indices];
    size_t* h_orig_pos = new size_t[num_indices];
    uint64_t* h_tmp_words = new uint64_t[num_indices * words_per_leaf];
    int rc = 0;

    for (uint32_t q = 0U; q < total_q; ++q) {
        size_t match_count = 0U;
        for (size_t i = 0; i < num_indices; ++i) {
            const uint64_t leaf_idx = h_leaf_indices[i];
            if ((leaf_idx / leaves_per_q) == static_cast<uint64_t>(q)) {
                h_local_idx[match_count] = leaf_idx - static_cast<uint64_t>(q) * leaves_per_q;
                h_orig_pos[match_count] = i;
                ++match_count;
            }
        }
        if (match_count == 0U) {
            continue;
        }

        const dim3 init_block(256U, 1U, 1U);
        const dim3 init_grid(static_cast<unsigned>((n + 255U) / 256U), 5U, 1U);
        ntt_init_subcosets_kernel<<<init_grid, init_block>>>(
            d_cols5, d_sub,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            static_cast<const uint64_t*>(g_lo.ptr),
            static_cast<const uint64_t*>(g_hi.ptr),
            n, log_inv_rate, q, 1U, 5U);
        cudaError_t err = cudaGetLastError();
        if (err != cudaSuccess) {
            rc = static_cast<int>(err);
            break;
        }
        rc = launch_dif_ntt_stages(
            d_sub,
            static_cast<const uint64_t*>(tw_lo.ptr),
            static_cast<const uint64_t*>(tw_hi.ptr),
            log_m, log_domain, 1U, 5U, omega4);
        if (rc != 0) {
            break;
        }

        err = cudaMemcpyAsync(
            d_idx_buf.ptr, h_local_idx, match_count * sizeof(uint64_t), cudaMemcpyHostToDevice);
        if (err != cudaSuccess) {
            rc = static_cast<int>(err);
            break;
        }
        const size_t total_w = match_count * words_per_leaf;
        gather_ext5_leaves_kernel<<<static_cast<unsigned>((total_w + 255U) / 256U), 256U>>>(
            d_sub, n, k,
            static_cast<const uint64_t*>(d_idx_buf.ptr), match_count,
            static_cast<uint64_t*>(d_out_buf.ptr));
        err = cudaGetLastError();
        if (err != cudaSuccess) {
            rc = static_cast<int>(err);
            break;
        }
        err = cudaMemcpyAsync(
            h_tmp_words, d_out_buf.ptr, total_w * sizeof(uint64_t), cudaMemcpyDeviceToHost);
        if (err != cudaSuccess) {
            rc = static_cast<int>(err);
            break;
        }
        err = cudaStreamSynchronize(cudaStreamPerThread);
        if (err != cudaSuccess) {
            rc = static_cast<int>(err);
            break;
        }

        for (size_t j = 0; j < match_count; ++j) {
            std::memcpy(
                h_out_words + h_orig_pos[j] * words_per_leaf,
                h_tmp_words + j * words_per_leaf,
                words_per_leaf * sizeof(uint64_t));
        }
    }

    delete[] h_local_idx;
    delete[] h_orig_pos;
    delete[] h_tmp_words;
    return rc;
}

// Builds `eq(point, ·)` (length `2^num_vars`) directly into device buffer `d_out`.
int whir_cuda_eq_table(
    int device,
    const Ext5* h_point,
    uint32_t num_vars,
    Ext5* d_out) noexcept {
    if (d_out == nullptr || (num_vars > 0U && h_point == nullptr) || num_vars > 30U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    if (num_vars == 0U) {
        const Ext5 one = ext5_one();
        WHIR_CUDA_CHECK(cudaMemcpyAsync(d_out, &one, sizeof(Ext5), cudaMemcpyHostToDevice));
        WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
        return 0;
    }

    // Seed up to first `min(num_vars, 10)` variables on host (<= 1024 Ext5 = 40 KiB),
    // then double on GPU for remaining variables.
    const uint32_t seed_vars = num_vars < 10U ? num_vars : 10U;
    const size_t seed_len = static_cast<size_t>(1U) << seed_vars;
    Ext5 host_buf_a[1024];
    Ext5 host_buf_b[1024];
    host_buf_a[0] = ext5_one();
    Ext5* cur_h = host_buf_a;
    Ext5* nxt_h = host_buf_b;
    for (uint32_t v = 0U; v < seed_vars; ++v) {
        const Ext5 r = ext5_canon(h_point[v]);
        const Ext5 omr = ext5_sub(ext5_one(), r);
        const size_t cur_len = static_cast<size_t>(1U) << v;
        for (size_t i = 0; i < cur_len; ++i) {
            nxt_h[i] = ext5_mul(cur_h[i], omr);
            nxt_h[cur_len + i] = ext5_mul(cur_h[i], r);
        }
        Ext5* tmp = cur_h;
        cur_h = nxt_h;
        nxt_h = tmp;
    }

    if (seed_vars == num_vars) {
        WHIR_CUDA_CHECK(cudaMemcpyAsync(
            d_out, cur_h, seed_len * sizeof(Ext5), cudaMemcpyHostToDevice));
        WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
        return 0;
    }

    const size_t full_len = static_cast<size_t>(1U) << num_vars;
    DeviceBufGuard d_scratch;
    WHIR_CUDA_CHECK(cudaMalloc(&d_scratch.ptr, (full_len >> 1) * sizeof(Ext5)));

    // Choose starting buffer so the final iteration writes directly into `d_out`.
    const uint32_t rem_steps = num_vars - seed_vars;
    Ext5* src = ((rem_steps & 1U) == 1U) ? static_cast<Ext5*>(d_scratch.ptr) : d_out;
    Ext5* dst = ((rem_steps & 1U) == 1U) ? d_out : static_cast<Ext5*>(d_scratch.ptr);
    WHIR_CUDA_CHECK(cudaMemcpyAsync(src, cur_h, seed_len * sizeof(Ext5), cudaMemcpyHostToDevice));

    for (uint32_t v = seed_vars; v < num_vars; ++v) {
        const size_t prev_len = static_cast<size_t>(1U) << v;
        const Ext5 r = ext5_canon(h_point[v]);
        const Ext5 omr = ext5_sub(ext5_one(), r);
        const unsigned blocks = static_cast<unsigned>((prev_len + 255U) / 256U);
        eq_table_expand_kernel<<<blocks, 256U>>>(src, dst, prev_len, omr, r);
        WHIR_CUDA_CHECK(cudaGetLastError());
        Ext5* tmp = src;
        src = dst;
        dst = tmp;
    }
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

// Computes `h_out[c] = sum_i d_cols[c * n + i] * d_w[i]` for `c = 0..num_cols-1`,
// and if `has_mask_5cols != 0`, also `h_out[num_cols] = sum_i g_ext[i] * d_w[i]`.
int whir_cuda_inner_prod_base_cols(
    int device,
    const uint64_t* d_cols,
    const Ext5* d_w,
    size_t n,
    uint32_t num_cols,
    int has_mask_5cols,
    Ext5* h_out) noexcept {
    if (d_cols == nullptr || d_w == nullptr || h_out == nullptr || num_cols == 0U || n == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const uint32_t total_out = num_cols + (has_mask_5cols != 0 ? 1U : 0U);
    size_t blocks = (n + 255U) / 256U;
    if (blocks > 1024U) {
        blocks = 1024U;
    }
    DeviceBufGuard d_partials, d_res;
    WHIR_CUDA_CHECK(cudaMalloc(&d_partials.ptr, static_cast<size_t>(total_out) * blocks * sizeof(Ext5)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_res.ptr, static_cast<size_t>(total_out) * sizeof(Ext5)));

    const dim3 g1(static_cast<unsigned>(blocks), static_cast<unsigned>(total_out), 1U);
    inner_prod_base_cols_stage1_kernel<<<g1, 256U>>>(
        d_cols, d_w, n, num_cols, has_mask_5cols != 0,
        static_cast<Ext5*>(d_partials.ptr), blocks);
    WHIR_CUDA_CHECK(cudaGetLastError());

    const dim3 g2(1U, static_cast<unsigned>(total_out), 1U);
    reduce_ext5_stage2_kernel<<<g2, 256U>>>(
        static_cast<const Ext5*>(d_partials.ptr), blocks, 1U,
        static_cast<Ext5*>(d_res.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_out, d_res.ptr, static_cast<size_t>(total_out) * sizeof(Ext5), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_combine_base_cols_ext5(
    int device,
    const uint64_t* d_cols,
    const Ext5* h_gamma_pows,
    size_t n,
    uint32_t num_cols,
    int has_mask_5cols,
    const Ext5* h_zook_rho,
    Ext5* d_out) noexcept {
    if (d_cols == nullptr || h_gamma_pows == nullptr || d_out == nullptr || num_cols == 0U || n == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    DeviceBufGuard d_gp;
    WHIR_CUDA_CHECK(cudaMalloc(&d_gp.ptr, static_cast<size_t>(num_cols) * sizeof(Ext5)));
    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        d_gp.ptr, h_gamma_pows, static_cast<size_t>(num_cols) * sizeof(Ext5),
        cudaMemcpyHostToDevice));

    const Ext5 rho = (has_mask_5cols != 0 && h_zook_rho != nullptr)
        ? ext5_canon(*h_zook_rho)
        : ext5_zero();
    const unsigned blocks = static_cast<unsigned>((n + 255U) / 256U);
    combine_base_cols_ext5_kernel<<<blocks, 256U>>>(
        d_cols, static_cast<const Ext5*>(d_gp.ptr), n, num_cols,
        has_mask_5cols != 0, rho, d_out);
    WHIR_CUDA_CHECK(cudaGetLastError());
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_horner_eval_batch(
    int device,
    const Ext5* d_f,
    size_t n,
    const Ext5* h_points,
    size_t num_points,
    Ext5* h_out) noexcept {
    if (num_points == 0U) {
        return 0;
    }
    if (d_f == nullptr || h_points == nullptr || h_out == nullptr) {
        return WHIR_ERR_INVALID_ARG;
    }
    if (n == 0U) {
        for (size_t m = 0; m < num_points; ++m) {
            h_out[m] = ext5_zero();
        }
        return 0;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const size_t chunk = (n >= 65536U) ? 64U : 16U;
    const size_t total_threads = (n + chunk - 1U) / chunk;
    const size_t blocks = (total_threads + 255U) / 256U;

    DeviceBufGuard d_partials, d_res;
    WHIR_CUDA_CHECK(cudaMalloc(&d_partials.ptr, blocks * sizeof(Ext5)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_res.ptr, num_points * sizeof(Ext5)));

    for (size_t m = 0; m < num_points; ++m) {
        const Ext5 z = ext5_canon(h_points[m]);
        horner_eval_stage1_kernel<<<static_cast<unsigned>(blocks), 256U>>>(
            d_f, n, z, chunk, static_cast<Ext5*>(d_partials.ptr));
        WHIR_CUDA_CHECK(cudaGetLastError());
        reduce_ext5_stage2_kernel<<<dim3(1U, 1U, 1U), 256U>>>(
            static_cast<const Ext5*>(d_partials.ptr), blocks, 1U,
            static_cast<Ext5*>(d_res.ptr) + m);
        WHIR_CUDA_CHECK(cudaGetLastError());
    }
    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_out, d_res.ptr, num_points * sizeof(Ext5), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_add_pow_weight_batch(
    int device,
    Ext5* d_w,
    size_t n,
    const Ext5* h_coeffs,
    const Ext5* h_points,
    size_t count) noexcept {
    if (count == 0U || n == 0U) {
        return 0;
    }
    if (d_w == nullptr || h_coeffs == nullptr || h_points == nullptr) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const size_t chunk = (n >= 65536U) ? 64U : 16U;
    const size_t total_threads = (n + chunk - 1U) / chunk;
    const unsigned blocks = static_cast<unsigned>((total_threads + 255U) / 256U);

    for (size_t m = 0; m < count; ++m) {
        const Ext5 coeff = ext5_canon(h_coeffs[m]);
        if (ext5_eq(coeff, ext5_zero())) {
            continue;
        }
        const Ext5 z = ext5_canon(h_points[m]);
        add_pow_weight_kernel<<<blocks, 256U>>>(d_w, n, coeff, z, chunk);
        WHIR_CUDA_CHECK(cudaGetLastError());
    }
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_add_msb_sparse_weight(
    int device,
    Ext5* d_w,
    size_t n_half,
    const Ext5* h_beta,
    const Ext5* h_msb_weights,
    size_t weight_len) noexcept {
    if (weight_len == 0U) {
        return 0;
    }
    if (d_w == nullptr || h_beta == nullptr || h_msb_weights == nullptr || weight_len > n_half) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    DeviceBufGuard d_wt;
    WHIR_CUDA_CHECK(cudaMalloc(&d_wt.ptr, weight_len * sizeof(Ext5)));
    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        d_wt.ptr, h_msb_weights, weight_len * sizeof(Ext5), cudaMemcpyHostToDevice));

    const unsigned blocks = static_cast<unsigned>((weight_len + 255U) / 256U);
    add_msb_sparse_weight_kernel<<<blocks, 256U>>>(
        d_w, n_half, ext5_canon(*h_beta),
        static_cast<const Ext5*>(d_wt.ptr), weight_len);
    WHIR_CUDA_CHECK(cudaGetLastError());
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_sumcheck_deg2_round(
    int device,
    const Ext5* d_f,
    const Ext5* d_w,
    size_t pairs,
    Ext5 h_q012_out[3]) noexcept {
    if (d_f == nullptr || d_w == nullptr || h_q012_out == nullptr || pairs == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    size_t blocks = (pairs + 255U) / 256U;
    if (blocks > 4096U) {
        blocks = 4096U;
    }
    DeviceBufGuard d_partials, d_res;
    WHIR_CUDA_CHECK(cudaMalloc(&d_partials.ptr, blocks * 3U * sizeof(Ext5)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_res.ptr, 3U * sizeof(Ext5)));

    sumcheck_deg2_stage1_kernel<<<static_cast<unsigned>(blocks), 256U>>>(
        d_f, d_w, pairs, static_cast<Ext5*>(d_partials.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    reduce_ext5_stage2_kernel<<<dim3(3U, 1U, 1U), 256U>>>(
        static_cast<const Ext5*>(d_partials.ptr), blocks, 3U,
        static_cast<Ext5*>(d_res.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_q012_out, d_res.ptr, 3U * sizeof(Ext5), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_fold_ext5_lsb(
    int device,
    const Ext5* d_src,
    Ext5* d_dst,
    size_t half,
    const Ext5* h_alpha) noexcept {
    if (d_src == nullptr || d_dst == nullptr || h_alpha == nullptr || half == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const unsigned blocks = static_cast<unsigned>((half + 255U) / 256U);
    fold_ext5_lsb_kernel<<<blocks, 256U>>>(d_src, d_dst, half, ext5_canon(*h_alpha));
    WHIR_CUDA_CHECK(cudaGetLastError());
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_fold_pair_ext5_lsb(
    int device,
    const Ext5* d_f_src,
    Ext5* d_f_dst,
    const Ext5* d_w_src,
    Ext5* d_w_dst,
    size_t half,
    const Ext5* h_alpha) noexcept {
    if (d_f_src == nullptr || d_f_dst == nullptr || d_w_src == nullptr || d_w_dst == nullptr
        || h_alpha == nullptr || half == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const unsigned blocks = static_cast<unsigned>((half + 255U) / 256U);
    fold_pair_ext5_lsb_kernel<<<blocks, 256U>>>(
        d_f_src, d_f_dst, d_w_src, d_w_dst, half, ext5_canon(*h_alpha));
    WHIR_CUDA_CHECK(cudaGetLastError());
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_fold_many_ext5_lsb(
    int device,
    const Ext5* d_src,
    Ext5* d_dst,
    size_t half,
    uint32_t num_vecs,
    const Ext5* h_alpha) noexcept {
    if (d_src == nullptr || d_dst == nullptr || h_alpha == nullptr || half == 0U || num_vecs == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const dim3 grid(static_cast<unsigned>((half + 255U) / 256U), static_cast<unsigned>(num_vecs), 1U);
    fold_many_ext5_lsb_kernel<<<grid, 256U>>>(d_src, d_dst, half, num_vecs, ext5_canon(*h_alpha));
    WHIR_CUDA_CHECK(cudaGetLastError());
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_expand_base_cols_to_ext5(
    int device,
    const uint64_t* d_cols,
    Ext5* d_ext5_cols,
    size_t n,
    uint32_t num_cols) noexcept {
    if (d_cols == nullptr || d_ext5_cols == nullptr || n == 0U || num_cols == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const dim3 grid(static_cast<unsigned>((n + 255U) / 256U), static_cast<unsigned>(num_cols), 1U);
    expand_base_cols_to_ext5_kernel<<<grid, 256U>>>(d_cols, d_ext5_cols, n, num_cols);
    WHIR_CUDA_CHECK(cudaGetLastError());
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_air_outer_round(
    int device,
    const Ext5* d_vecs,
    size_t pairs,
    const Ext5* h_zeta,
    const Ext5* h_alpha_lu,
    const Ext5* h_lam_num,
    const Ext5* h_lam_den,
    const Ext5* h_lu_scale,
    Ext5 h_evals_out[4]) noexcept {
    if (d_vecs == nullptr || h_zeta == nullptr || h_alpha_lu == nullptr || h_lam_num == nullptr
        || h_lam_den == nullptr || h_lu_scale == nullptr || h_evals_out == nullptr || pairs == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    size_t blocks = (pairs + 255U) / 256U;
    if (blocks > 4096U) {
        blocks = 4096U;
    }
    DeviceBufGuard d_partials, d_res;
    WHIR_CUDA_CHECK(cudaMalloc(&d_partials.ptr, blocks * 4U * sizeof(Ext5)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_res.ptr, 4U * sizeof(Ext5)));

    hop4_air_outer_round_stage1_kernel<<<static_cast<unsigned>(blocks), 256U>>>(
        d_vecs, pairs,
        ext5_canon(*h_zeta), ext5_canon(*h_alpha_lu),
        ext5_canon(*h_lam_num), ext5_canon(*h_lam_den),
        ext5_canon(*h_lu_scale),
        static_cast<Ext5*>(d_partials.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    reduce_ext5_stage2_kernel<<<dim3(4U, 1U, 1U), 256U>>>(
        static_cast<const Ext5*>(d_partials.ptr), blocks, 4U,
        static_cast<Ext5*>(d_res.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_evals_out, d_res.ptr, 4U * sizeof(Ext5), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_gkr_layer_round(
    int device,
    const Ext5* d_vecs,
    size_t pairs,
    const Ext5* h_lam_l,
    Ext5 h_evals_out[4]) noexcept {
    if (d_vecs == nullptr || h_lam_l == nullptr || h_evals_out == nullptr || pairs == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    size_t blocks = (pairs + 255U) / 256U;
    if (blocks > 4096U) {
        blocks = 4096U;
    }
    DeviceBufGuard d_partials, d_res;
    WHIR_CUDA_CHECK(cudaMalloc(&d_partials.ptr, blocks * 4U * sizeof(Ext5)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_res.ptr, 4U * sizeof(Ext5)));

    hop4_gkr_layer_round_stage1_kernel<<<static_cast<unsigned>(blocks), 256U>>>(
        d_vecs, pairs, ext5_canon(*h_lam_l), static_cast<Ext5*>(d_partials.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    reduce_ext5_stage2_kernel<<<dim3(4U, 1U, 1U), 256U>>>(
        static_cast<const Ext5*>(d_partials.ptr), blocks, 4U,
        static_cast<Ext5*>(d_res.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_evals_out, d_res.ptr, 4U * sizeof(Ext5), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_grind_pow(
    int device,
    const uint64_t h_state_words[8],
    uint32_t bits,
    uint64_t* h_nonce_out) noexcept {
    if (h_state_words == nullptr || h_nonce_out == nullptr || bits >= 64U) {
        return WHIR_ERR_INVALID_ARG;
    }
    if (bits == 0U) {
        *h_nonce_out = 0ULL;
        return 0;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const uint64_t mask = (1ULL << bits) - 1ULL;
    const uint64_t window = (bits <= 16U) ? (1ULL << 18) : (1ULL << 24);
    const unsigned long long sentinel = ~0ULL;

    DeviceBufGuard d_best_buf;
    WHIR_CUDA_CHECK(cudaMalloc(&d_best_buf.ptr, sizeof(unsigned long long)));
    unsigned long long* d_best = static_cast<unsigned long long*>(d_best_buf.ptr);

    uint64_t start = 0ULL;
    while (start < GOLDILOCKS_P) {
        const uint64_t rem = GOLDILOCKS_P - start;
        const uint64_t span = rem < window ? rem : window;
        const uint64_t end = start + span;

        WHIR_CUDA_CHECK(cudaMemcpyAsync(
            d_best, &sentinel, sizeof(unsigned long long), cudaMemcpyHostToDevice));
        const unsigned blocks = static_cast<unsigned>((span + 255ULL) / 256ULL);
        pow_grind_window_kernel<<<blocks, 256U>>>(
            h_state_words[0], h_state_words[1], h_state_words[2], h_state_words[3],
            h_state_words[4], h_state_words[5], h_state_words[6], h_state_words[7],
            start, end, mask, d_best);
        WHIR_CUDA_CHECK(cudaGetLastError());

        unsigned long long hit = sentinel;
        WHIR_CUDA_CHECK(cudaMemcpyAsync(
            &hit, d_best, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
        WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));

        if (hit != sentinel) {
            *h_nonce_out = static_cast<uint64_t>(hit);
            return 0;
        }
        start = end;
    }
    return WHIR_ERR_INVALID_ARG;
}

// Column-panel + sub-coset streamed Round-0 base-column LDE + CutTree commitment:
// streams `panel_cols` columns at a time per sub-coset `q`, keeping peak VRAM <= 16 GiB
// even on 640 GiB `m = 27, b0 = 5, C = 20` and 400 GiB `m_ext = 23, b0 = 8, C = 25` LDEs!
// Produces 100% bit-identical Merkle nodes to `whir_cuda_commit_base_oracle` & CPU!
int whir_cuda_commit_base_oracle_paneled(
    int device,
    const uint64_t* d_in_cols,
    uint32_t num_cols,
    uint32_t panel_cols,
    uint32_t log_n,
    uint32_t log_inv_rate,
    uint32_t k,
    uint32_t cut,
    uint64_t coset_shift,
    uint64_t omega_domain,
    const uint8_t* salt_seed_32,
    Digest64* h_nodes_out) noexcept {
    if (device < 0 || d_in_cols == nullptr || h_nodes_out == nullptr ||
        num_cols == 0U || panel_cols == 0U || cut > 8U ||
        log_inv_rate >= 32U || log_n > 32U || log_inv_rate > 32U - log_n) {
        return WHIR_ERR_INVALID_ARG;
    }
    const uint32_t log_domain = log_n + log_inv_rate;
    if (log_domain > 32U || k > log_domain) {
        return WHIR_ERR_INVALID_ARG;
    }
    const uint32_t depth = log_domain - k;
    if (cut > depth) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    const size_t n = static_cast<size_t>(1U) << log_n;
    const size_t num_leaves = static_cast<size_t>(1U) << depth;
    const size_t total_nodes = ((2U * num_leaves) >> cut) - 1U;
    const uint32_t total_q = 1U << log_inv_rate;
    const uint32_t p_cap = panel_cols < num_cols ? panel_cols : num_cols;

    DeviceBufGuard tw_lo, tw_hi, g_lo, g_hi;
    const int tbl_rc = build_ntt_tables(
        omega_domain, coset_shift, log_n, log_domain, tw_lo, tw_hi, g_lo, g_hi);
    if (tbl_rc != 0) {
        return tbl_rc;
    }

    DeviceBufGuard d_nodes_buf;
    WHIR_CUDA_CHECK(cudaMalloc(&d_nodes_buf.ptr, total_nodes * sizeof(Digest64)));
    Digest64* d_nodes = static_cast<Digest64*>(d_nodes_buf.ptr);

    DeviceBufGuard d_salt_key_buf;
    const bool is_zk = (salt_seed_32 != nullptr);
    if (is_zk) {
        uint64_t key_words[4];
        std::memcpy(key_words, salt_seed_32, 32);
        uint64_t h_keyed[8];
        blake2b512_prepare_zk_salt_key_state(key_words, h_keyed);
        WHIR_CUDA_CHECK(cudaMalloc(&d_salt_key_buf.ptr, 8U * sizeof(uint64_t)));
        WHIR_CUDA_CHECK(cudaMemcpyAsync(
            d_salt_key_buf.ptr, h_keyed, 8U * sizeof(uint64_t), cudaMemcpyHostToDevice));
    }

    const size_t min_rows = static_cast<size_t>(1U) << (k + cut);
    uint32_t chunk_q = 1U;
    while (static_cast<size_t>(chunk_q) * n < min_rows && chunk_q < total_q) {
        chunk_q <<= 1;
    }
    const size_t chunk_rows = static_cast<size_t>(chunk_q) * n;
    const size_t chunk_leaves = chunk_rows >> k;

    DeviceBufGuard d_panel_buf, d_hashers_buf;
    WHIR_CUDA_CHECK(cudaMalloc(
        &d_panel_buf.ptr,
        static_cast<size_t>(p_cap) * chunk_rows * sizeof(uint64_t)));
    WHIR_CUDA_CHECK(cudaMalloc(
        &d_hashers_buf.ptr,
        chunk_leaves * sizeof(Blake2b512WordHasher)));
    uint64_t* d_panel = static_cast<uint64_t*>(d_panel_buf.ptr);
    Blake2b512WordHasher* d_hashers = static_cast<Blake2b512WordHasher*>(d_hashers_buf.ptr);

    const uint64_t omega4 = (log_domain >= 2U)
        ? gl_pow(omega_domain, 1ULL << (log_domain - 2U))
        : 1ULL;
    const uint32_t block_threads = (chunk_leaves < 256U)
        ? static_cast<uint32_t>(chunk_leaves)
        : 256U;
    const unsigned leaf_blocks = static_cast<unsigned>(chunk_leaves / block_threads);
    const unsigned hash_blocks = static_cast<unsigned>((chunk_leaves + 255U) / 256U);

    for (uint32_t q_start = 0U; q_start < total_q; q_start += chunk_q) {
        merkle_panel_init_hashers_kernel<<<hash_blocks, 256U>>>(
            d_hashers, chunk_leaves, is_zk);
        WHIR_CUDA_CHECK(cudaGetLastError());

        for (uint32_t p_start = 0U; p_start < num_cols; p_start += p_cap) {
            const uint32_t p_len = (num_cols - p_start < p_cap) ? (num_cols - p_start) : p_cap;
            const uint64_t* d_panel_in = d_in_cols + static_cast<size_t>(p_start) * n;
            const dim3 init_grid(
                static_cast<unsigned>((chunk_rows + 255U) / 256U),
                static_cast<unsigned>(p_len),
                1U);
            ntt_init_subcosets_kernel<<<init_grid, dim3(256U, 1U, 1U)>>>(
                d_panel_in, d_panel,
                static_cast<const uint64_t*>(tw_lo.ptr),
                static_cast<const uint64_t*>(tw_hi.ptr),
                static_cast<const uint64_t*>(g_lo.ptr),
                static_cast<const uint64_t*>(g_hi.ptr),
                n, log_inv_rate, q_start, chunk_q, p_len);
            WHIR_CUDA_CHECK(cudaGetLastError());

            const int ntt_rc = launch_dif_ntt_stages(
                d_panel,
                static_cast<const uint64_t*>(tw_lo.ptr),
                static_cast<const uint64_t*>(tw_hi.ptr),
                log_n, log_domain, chunk_q, p_len, omega4);
            if (ntt_rc != 0) {
                return ntt_rc;
            }

            merkle_panel_update_base_kernel<<<hash_blocks, 256U>>>(
                d_hashers, d_panel, chunk_rows, p_len, k, chunk_leaves);
            WHIR_CUDA_CHECK(cudaGetLastError());
        }

        const uint64_t leaf_base = (static_cast<uint64_t>(q_start) * n) >> k;
        merkle_panel_finalize_cut_kernel<<<leaf_blocks, block_threads>>>(
            d_hashers, cut, is_zk,
            static_cast<const uint64_t*>(d_salt_key_buf.ptr),
            static_cast<uint64_t>(num_leaves), leaf_base, d_nodes);
        WHIR_CUDA_CHECK(cudaGetLastError());
    }

    const int int_rc = launch_merkle_internal_levels(d_nodes, num_leaves, depth, cut);
    if (int_rc != 0) {
        return int_rc;
    }
    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_nodes_out, d_nodes, total_nodes * sizeof(Digest64), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

int whir_cuda_gkr_4ary_round(
    int device,
    const Ext5* d_vecs,
    size_t pairs,
    const Ext5* h_lam,
    Ext5 h_evals_out[6]) noexcept {
    if (d_vecs == nullptr || h_lam == nullptr || h_evals_out == nullptr || pairs == 0U) {
        return WHIR_ERR_INVALID_ARG;
    }
    WHIR_CUDA_CHECK(cudaSetDevice(device));

    size_t blocks = (pairs + 255U) / 256U;
    if (blocks > 4096U) {
        blocks = 4096U;
    }
    DeviceBufGuard d_partials, d_res;
    WHIR_CUDA_CHECK(cudaMalloc(&d_partials.ptr, blocks * 6U * sizeof(Ext5)));
    WHIR_CUDA_CHECK(cudaMalloc(&d_res.ptr, 6U * sizeof(Ext5)));

    gkr_4ary_round_stage1_kernel<<<static_cast<unsigned>(blocks), 256U>>>(
        d_vecs, pairs, ext5_canon(*h_lam), static_cast<Ext5*>(d_partials.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    reduce_ext5_stage2_kernel<<<dim3(6U, 1U, 1U), 256U>>>(
        static_cast<const Ext5*>(d_partials.ptr), blocks, 6U,
        static_cast<Ext5*>(d_res.ptr));
    WHIR_CUDA_CHECK(cudaGetLastError());

    WHIR_CUDA_CHECK(cudaMemcpyAsync(
        h_evals_out, d_res.ptr, 6U * sizeof(Ext5), cudaMemcpyDeviceToHost));
    WHIR_CUDA_CHECK(cudaStreamSynchronize(cudaStreamPerThread));
    return 0;
}

} // extern "C"

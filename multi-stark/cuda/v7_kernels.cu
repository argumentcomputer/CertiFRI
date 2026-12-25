// SPDX-License-Identifier: MIT OR Apache-2.0
//
// First-party CUDA kernels for Protocol `v7` (`F9 00`) and `v7-zk` (`F9 02`):
//   - RFC 7693 `BLAKE2b-512` transparent & 64-byte salted MMCS leaf hashing
//     (1 thread/row for short rows <= 1024 B, coalesced 32-lane warp/row with
//     4-lane parallel G compression for wide rows > 1024 B),
//   - Single-block 128-byte 2-to-1 `BLAKE2b-512` binary Merkle tree construction
//     over 64-byte (`[u64; 8]`) digests with mixed-height layer injection and
//     batched authentication sibling extraction,
//   - Quintic extension `Fp^5 = Fp[X] / (X^5 - 3)` barycentric OOD opening
//     interpolation (resident + pinned-host-window chunked),
//   - `Fp^5` tensor-batched opening reductions,
//   - `Fp^5` multi-arity FRI folding (`fold_even_odd` over `Fp^5`),
//   - `Fp^5` constraint-graph & grouped-LogUp quotient evaluation,
//   - `BLAKE2b-512` deterministic smallest-witness PoW grinding.
//
// All dynamic allocations use CUDA's stream-ordered allocator on
// `cudaStreamPerThread`, matching `kernels.cu`'s memory pool &
// `DeviceMemoryReservation` discipline.

#include <cuda_runtime.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include <algorithm>
#include <new>

#include "blake2b512.cuh"
#include "goldilocks_ext5.cuh"
#include "resident_lde_bridge.cuh"

// ============================================================================
// ABI structs shared with Rust (`multi-stark/src/v7_cuda_plan.rs`).
// Kept at external linkage (outside anonymous namespace) so `extern "C"`
// functions taking `const V7InterpolationTask*` / `const V7ReductionTask*`
// are exported with default visibility by `--version-script`.
// ============================================================================

struct V7InterpolationTask {
    const void* lde;
    size_t height;
    size_t inv_offset;
    size_t output_offset;
    uint64_t scale[5];
};
static_assert(sizeof(V7InterpolationTask) == 72, "V7InterpolationTask ABI size");
static_assert(alignof(V7InterpolationTask) == 8, "V7InterpolationTask ABI align");

struct V7ReductionTask {
    void* reduced;
    const void* lde;
    size_t height;
    size_t inv_offset;
    uint64_t y[5];
    uint64_t offset[5];
    size_t row_start;
};
static_assert(sizeof(V7ReductionTask) == 120, "V7ReductionTask ABI size");
static_assert(alignof(V7ReductionTask) == 8, "V7ReductionTask ABI align");

namespace {

using namespace multi_stark_cuda::v7;

constexpr unsigned int V7_THREADS = 256;
constexpr unsigned int V7_WARPS_PER_BLOCK = V7_THREADS / 32U;
constexpr unsigned int V7_MAX_BLOCKS = 65535;
// Rows with <= 128 Goldilocks elements (1024 bytes) use 1 thread/row;
// wider rows use 1 warp/row for coalesced 256-byte loads + 4-lane parallel G.
constexpr size_t V7_SHORT_ROW_WORD_LIMIT = 128;
// Bounded host-matrix upload window when hashing host-backed height groups
// (keeps transient VRAM bounded under `DeviceMemoryReservation`).
constexpr size_t V7_HOST_WINDOW_BYTES = size_t(32) << 20;

// Shared-memory-safe tile parameters for Ext5 (40 bytes/elem):
//   2 * (8 * 32 * 40) + 2 * (256 * 40) = 40,960 B <= 48 KiB static smem limit.
constexpr unsigned int V7_INTERP_COLUMNS = 32;
constexpr unsigned int V7_INTERP_LANES = 8;
constexpr size_t V7_INTERP_ROWS = 256;

inline cudaError_t v7_malloc(void** ptr, size_t bytes) {
    return cudaMallocAsync(ptr, bytes, cudaStreamPerThread);
}

inline cudaError_t v7_free(void* ptr) {
    return ptr ? cudaFreeAsync(ptr, cudaStreamPerThread) : cudaSuccess;
}

inline unsigned int v7_blocks_for(size_t work_items) {
    if (work_items == 0) {
        return 0U;
    }
    const size_t required = (work_items + V7_THREADS - 1) / V7_THREADS;
    return static_cast<unsigned int>(required < V7_MAX_BLOCKS ? required : V7_MAX_BLOCKS);
}

inline unsigned int v7_warp_blocks_for(size_t rows) {
    if (rows == 0) {
        return 0U;
    }
    const size_t required = (rows + V7_WARPS_PER_BLOCK - 1) / V7_WARPS_PER_BLOCK;
    return static_cast<unsigned int>(required < V7_MAX_BLOCKS ? required : V7_MAX_BLOCKS);
}

inline bool v7_is_power_of_two(size_t v) {
    return v != 0 && (v & (v - 1)) == 0;
}

inline bool v7_product_fits(size_t a, size_t b) {
    return a == 0 || b <= SIZE_MAX / a;
}

inline unsigned int v7_strict_log2(size_t v) {
    unsigned int r = 0;
    while (v > 1) {
        v >>= 1;
        ++r;
    }
    return r;
}

inline bool v7_valid_domain(uint32_t domain_id) {
    return domain_id < V7_BLAKE2B_DOMAIN_COUNT;
}

__device__ __forceinline__ size_t v7_reverse_low_bits(size_t value, unsigned int bits) {
    return bits == 0U
               ? 0
               : static_cast<size_t>(
                     __brevll(static_cast<unsigned long long>(value)) >> (64U - bits));
}

// ============================================================================
// ABI structs shared with Rust (`multi-stark/src/cuda/v7_plan.rs`)
// ============================================================================

struct V7MatrixView {
    const uint64_t* values;
    size_t width;
};

// Constraint-graph ABI structs matching `kernels.cu` and `src/cuda/mod.rs`.
struct V7ConstraintNode {
    uint64_t value;
    uint32_t a;
    uint32_t b;
    uint32_t op;
    uint32_t aux;
    uint32_t out;
    uint32_t _pad;
};
static_assert(sizeof(V7ConstraintNode) == 32, "V7ConstraintNode ABI size");

struct V7QuotientRoot {
    uint32_t node;
    uint32_t constraint;
};
static_assert(sizeof(V7QuotientRoot) == 8, "V7QuotientRoot ABI size");

constexpr uint32_t V7_QUOTIENT_LOOKUP_FIRST = 1U << 0;
constexpr uint32_t V7_QUOTIENT_LOOKUP_LAST = 1U << 1;
constexpr uint32_t V7_QUOTIENT_NO_SLOT = 0xffffffffU;

struct V7QuotientLookup {
    uint32_t multiplicity;
    uint32_t arg_start;
    uint32_t arg_count;
    uint32_t emit_after;
    uint32_t group;
    uint32_t state_slot;
    uint32_t flags;
};
static_assert(sizeof(V7QuotientLookup) == 28, "V7QuotientLookup ABI size");

// ============================================================================
// Resident device handles
// ============================================================================

struct ResidentV7MixedMerkleTree {
    // Packed layers of 64-byte (`8 x u64`) digests:
    //   layer 0 (leaves): `row_count` digests at word offset 0
    //   layer L: `count = row_count >> L` digests at word offset `(2*row_count - 2*count) * 8`
    //   root (layer log2(row_count)): 1 digest at word offset `(2*row_count - 2) * 8`
    // Total allocation: `2 * row_count * 8` uint64_t words (`128 * row_count` bytes).
    uint64_t* digests = nullptr;
    size_t row_count = 0;

    ~ResidentV7MixedMerkleTree() {
        if (digests != nullptr) {
            (void)v7_free(digests);
        }
    }
};

struct ResidentV7ReducedOpening {
    Ext5* values = nullptr;
    Ext5* scratch = nullptr;
    size_t scratch_elems = 0;
    size_t height = 0;

    ~ResidentV7ReducedOpening() {
        if (values != nullptr) (void)v7_free(values);
        if (scratch != nullptr) (void)v7_free(scratch);
    }
};

struct ResidentV7FriWorkspace {
    Ext5* inv_denoms = nullptr;
    uint64_t* coset = nullptr;
    Ext5* output = nullptr;
    Ext5* col_weights = nullptr;
    Ext5* partials = nullptr;
    uint64_t* chunk_buf = nullptr;
    size_t inv_count = 0;
    size_t coset_count = 0;
    size_t output_capacity = 0;
    size_t weights_capacity = 0;
    size_t partials_capacity = 0;
    size_t chunk_capacity = 0;

    ~ResidentV7FriWorkspace() {
        if (inv_denoms != nullptr) (void)v7_free(inv_denoms);
        if (coset != nullptr) (void)v7_free(coset);
        if (output != nullptr) (void)v7_free(output);
        if (col_weights != nullptr) (void)v7_free(col_weights);
        if (partials != nullptr) (void)v7_free(partials);
        if (chunk_buf != nullptr) (void)v7_free(chunk_buf);
    }
};

// ============================================================================
// Self-test / primitive kernels
// ============================================================================

__global__ void v7_ext5_ops_kernel(
    Ext5* sums, Ext5* diffs, Ext5* prods, Ext5* squares, Ext5* invs,
    const Ext5* left, const Ext5* right, size_t len) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         i < len; i += stride) {
        const Ext5 a = left[i];
        const Ext5 b = right[i];
        sums[i] = ext5_add(a, b);
        diffs[i] = ext5_sub(a, b);
        prods[i] = ext5_mul(a, b);
        squares[i] = ext5_square(a);
        invs[i] = ext5_inv(a);
    }
}

__global__ void v7_blake2b512_hash_rows_kernel(
    uint64_t* digests, const uint8_t* messages, size_t message_bytes,
    size_t message_count, Blake2bInitState init_state) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < message_count; row += stride) {
        blake2b512_hash_bytes(init_state, messages + row * message_bytes,
                              message_bytes, digests + row * V7_DIGEST_WORDS);
    }
}

__global__ void v7_derive_zk_salts_kernel(
    uint64_t* out_salts, V7ZkSaltKeyState key_state, uint64_t height,
    uint64_t start_row, size_t count) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         i < count; i += stride) {
        blake2b512_derive_v7_zk_salt_keyed(
            key_state, height, start_row + static_cast<uint64_t>(i),
            out_salts + i * V7_ZK_LEAF_SALT_WORDS);
    }
}

// ============================================================================
// BLAKE2b-512 MMCS leaf hashing & binary Merkle compression kernels
// ============================================================================

// Short-row leaf hashing: 1 thread per row (total_base_words <= 128).
__global__ void v7_hash_leaf_group_thread_kernel(
    uint64_t* __restrict__ out_digests, const V7MatrixView* __restrict__ matrices,
    size_t matrix_count, size_t row_count, Blake2bInitState leaf_init,
    bool is_zk, V7ZkSaltKeyState salt_key, uint64_t salt_total_height,
    uint64_t salt_start_row) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < row_count; row += stride) {
        Blake2b512WordHasher hasher;
        hasher.init(leaf_init);
        for (size_t m = 0; m < matrix_count; ++m) {
            const uint64_t* ptr = matrices[m].values + row * matrices[m].width;
            const size_t width = matrices[m].width;
            for (size_t c = 0; c < width; ++c) {
                hasher.push_word(gl_canonicalize(ptr[c]));
            }
        }
        if (is_zk) {
            uint64_t salt[V7_ZK_LEAF_SALT_WORDS];
            blake2b512_derive_v7_zk_salt_keyed(
                salt_key, salt_total_height,
                salt_start_row + static_cast<uint64_t>(row), salt);
#pragma unroll
            for (unsigned int s = 0; s < V7_ZK_LEAF_SALT_WORDS; ++s) {
                // Salt words are uniform 64-bit pseudorandom bytes; do NOT canonicalize.
                hasher.push_word(salt[s]);
            }
        }
        hasher.finalize(out_digests + row * V7_DIGEST_WORDS);
    }
}

// Wide-row leaf hashing: 1 warp (32 threads) per row with coalesced 256-byte
// global loads and 4-lane warp-shuffle parallel BLAKE2b-512 compression.
__global__ void v7_hash_leaf_group_warp_kernel(
    uint64_t* __restrict__ out_digests, const V7MatrixView* __restrict__ matrices,
    size_t matrix_count, size_t row_count, Blake2bInitState leaf_init,
    bool is_zk, V7ZkSaltKeyState salt_key, uint64_t salt_total_height,
    uint64_t salt_start_row) {
    __shared__ uint64_t warp_buf[V7_WARPS_PER_BLOCK][32];
    __shared__ uint64_t warp_salt[V7_WARPS_PER_BLOCK][V7_ZK_LEAF_SALT_WORDS];

    const unsigned int warp_in_block = threadIdx.x >> 5;
    const unsigned int lane = threadIdx.x & 31U;
    const unsigned int sub = lane & 3U;
    const size_t global_warp =
        static_cast<size_t>(blockIdx.x) * V7_WARPS_PER_BLOCK + warp_in_block;
    const size_t total_warps =
        static_cast<size_t>(gridDim.x) * V7_WARPS_PER_BLOCK;

    uint64_t* buf32 = warp_buf[warp_in_block];
    uint64_t* salt_smem = warp_salt[warp_in_block];

    for (size_t row = global_warp; row < row_count; row += total_warps) {
        uint64_t h_lo = leaf_init.h[sub];
        uint64_t h_hi = leaf_init.h[sub + 4U];
        unsigned int buf_len = 0U;
        uint64_t t_lo = 0ULL;
        uint64_t t_hi = 0ULL;

        for (size_t m = 0; m < matrix_count; ++m) {
            const uint64_t* src = matrices[m].values + row * matrices[m].width;
            const size_t run_len = matrices[m].width;
            size_t pos = 0;
            while (pos < run_len) {
                if (buf_len == 16U) {
                    t_lo += 128ULL;
                    if (t_lo < 128ULL) ++t_hi;
                    blake2b512_compress_warp4(h_lo, h_hi, buf32, t_lo, t_hi, false, lane);
                    __syncwarp();
                    buf_len = 0U;
                }
                if (buf_len == 0U && run_len - pos >= 32U) {
                    buf32[lane] = gl_canonicalize(src[pos + lane]);
                    __syncwarp();
                    // First 16 words are guaranteed non-final because words 16..31 follow.
                    t_lo += 128ULL;
                    if (t_lo < 128ULL) ++t_hi;
                    blake2b512_compress_warp4(h_lo, h_hi, buf32, t_lo, t_hi, false, lane);
                    __syncwarp();
                    if (lane < 16U) {
                        buf32[lane] = buf32[lane + 16U];
                    }
                    __syncwarp();
                    buf_len = 16U;
                    pos += 32U;
                } else {
                    const unsigned int space = 16U - buf_len;
                    const size_t rem = run_len - pos;
                    const unsigned int take =
                        rem < space ? static_cast<unsigned int>(rem) : space;
                    if (lane < take) {
                        buf32[buf_len + lane] = gl_canonicalize(src[pos + lane]);
                    }
                    __syncwarp();
                    buf_len += take;
                    pos += take;
                }
            }
        }

        if (is_zk) {
            if (lane == 0U) {
                blake2b512_derive_v7_zk_salt_keyed(
                    salt_key, salt_total_height,
                    salt_start_row + static_cast<uint64_t>(row), salt_smem);
            }
            __syncwarp();
            unsigned int sp = 0U;
            while (sp < V7_ZK_LEAF_SALT_WORDS) {
                if (buf_len == 16U) {
                    t_lo += 128ULL;
                    if (t_lo < 128ULL) ++t_hi;
                    blake2b512_compress_warp4(h_lo, h_hi, buf32, t_lo, t_hi, false, lane);
                    __syncwarp();
                    buf_len = 0U;
                }
                const unsigned int space = 16U - buf_len;
                const unsigned int rem = V7_ZK_LEAF_SALT_WORDS - sp;
                const unsigned int take = rem < space ? rem : space;
                if (lane < take) {
                    // Raw pseudorandom salt words: do NOT canonicalize.
                    buf32[buf_len + lane] = salt_smem[sp + lane];
                }
                __syncwarp();
                buf_len += take;
                sp += take;
            }
        }

        if (lane >= buf_len && lane < 16U) {
            buf32[lane] = 0ULL;
        }
        __syncwarp();
        const uint64_t tail_bytes = static_cast<uint64_t>(buf_len) * 8ULL;
        t_lo += tail_bytes;
        if (t_lo < tail_bytes) ++t_hi;
        blake2b512_compress_warp4(h_lo, h_hi, buf32, t_lo, t_hi, true, lane);
        if (lane < 4U) {
            uint64_t* dst = out_digests + row * V7_DIGEST_WORDS;
            dst[lane] = h_lo;
            dst[lane + 4U] = h_hi;
        }
        __syncwarp();
    }
}

// Single-block 128-byte 2-to-1 BLAKE2b-512 Merkle internal node compression.
// When `adjacent == true`, compresses `(left[2*i], left[2*i + 1])`;
// when `adjacent == false`, compresses `(left[i], right[i])` (height injection).
__global__ void v7_compress_digest_pairs_kernel(
    uint64_t* output, const uint64_t* left,
    const uint64_t* right, size_t pair_count, bool adjacent,
    Blake2bInitState compress_init) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         i < pair_count; i += stride) {
        const uint64_t* lhs = adjacent ? (left + (2 * i) * V7_DIGEST_WORDS)
                                       : (left + i * V7_DIGEST_WORDS);
        const uint64_t* rhs = adjacent ? (left + (2 * i + 1) * V7_DIGEST_WORDS)
                                       : (right + i * V7_DIGEST_WORDS);
        blake2b512_compress_node(compress_init, lhs, rhs,
                                 output + i * V7_DIGEST_WORDS);
    }
}

__global__ void v7_gather_merkle_siblings_kernel(
    uint64_t* __restrict__ output, const uint64_t* __restrict__ digests,
    size_t row_count, size_t index, size_t levels) {
    const size_t word = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (word >= levels * V7_DIGEST_WORDS) return;
    const size_t level = word / V7_DIGEST_WORDS;
    const size_t within = word % V7_DIGEST_WORDS;
    const size_t count = row_count >> level;
    const size_t offset = (2 * row_count - 2 * count) * V7_DIGEST_WORDS;
    const size_t sibling = (index >> level) ^ 1U;
    output[word] = digests[offset + sibling * V7_DIGEST_WORDS + within];
}

__global__ void v7_gather_merkle_siblings_batch_kernel(
    uint64_t* __restrict__ output, const uint64_t* __restrict__ digests,
    size_t row_count, const uint64_t* __restrict__ indices, size_t query_count,
    size_t levels) {
    const size_t word = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const size_t path_words = levels * V7_DIGEST_WORDS;
    if (word >= query_count * path_words) return;
    const size_t query = word / path_words;
    const size_t path_word = word - query * path_words;
    const size_t level = path_word / V7_DIGEST_WORDS;
    const size_t within = path_word % V7_DIGEST_WORDS;
    const size_t count = row_count >> level;
    const size_t offset = (2 * row_count - 2 * count) * V7_DIGEST_WORDS;
    const size_t sibling = (static_cast<size_t>(indices[query]) >> level) ^ 1U;
    output[word] = digests[offset + sibling * V7_DIGEST_WORDS + within];
}

// Launches leaf hashing over a single window `[0, row_count)` of device matrices.
cudaError_t v7_launch_leaf_group(
    uint64_t* out_digests, const V7MatrixView* dev_views, size_t matrix_count,
    size_t total_base_words, size_t row_count, Blake2bInitState leaf_init,
    bool is_zk, V7ZkSaltKeyState salt_key, uint64_t salt_total_height,
    uint64_t salt_start_row) {
    if (row_count == 0) return cudaSuccess;
    if (total_base_words <= V7_SHORT_ROW_WORD_LIMIT) {
        v7_hash_leaf_group_thread_kernel<<<v7_blocks_for(row_count), V7_THREADS,
                                           0, cudaStreamPerThread>>>(
            out_digests, dev_views, matrix_count, row_count, leaf_init, is_zk,
            salt_key, salt_total_height, salt_start_row);
    } else {
        v7_hash_leaf_group_warp_kernel<<<v7_warp_blocks_for(row_count), V7_THREADS,
                                         0, cudaStreamPerThread>>>(
            out_digests, dev_views, matrix_count, row_count, leaf_init, is_zk,
            salt_key, salt_total_height, salt_start_row);
    }
    return cudaGetLastError();
}

// Hashes all matrices belonging to `height` (resident `CudaLde` handles and/or
// host-resident row-major matrices) into `out_digests` (`height * 8` u64s on GPU).
// Host matrices are uploaded in bounded row windows (`<= V7_HOST_WINDOW_BYTES`)
// through a single device staging buffer to keep transient VRAM bounded.
cudaError_t v7_hash_partitioned_height_group(
    uint64_t* out_digests, const void* const* lde_handles,
    const uint64_t* const* host_values, const size_t* widths,
    const size_t* heights, size_t matrix_count, size_t height,
    uint32_t leaf_domain_id, const uint8_t* salt_seed,
    size_t salt_total_height_override, size_t salt_row_offset_override) {
    const Blake2bInitState leaf_init = blake2b512_make_domain_state(leaf_domain_id);
    const bool is_zk = (salt_seed != nullptr);
    const V7ZkSaltKeyState salt_key =
        is_zk ? blake2b512_prepare_v7_zk_salt_key(salt_seed) : V7ZkSaltKeyState{};
    const uint64_t salt_total_height = static_cast<uint64_t>(
        salt_total_height_override != 0 ? salt_total_height_override : height);

    size_t group_count = 0;
    size_t total_base_words = 0;
    size_t host_row_words = 0;
    for (size_t i = 0; i < matrix_count; ++i) {
        if (heights[i] != height) continue;
        ++group_count;
        total_base_words += widths[i];
        if (lde_handles[i] == nullptr) {
            host_row_words += widths[i];
        }
    }
    if (group_count == 0) {
        return cudaErrorInvalidValue;
    }

    V7MatrixView* host_views = new (std::nothrow) V7MatrixView[group_count];
    size_t* group_indices = new (std::nothrow) size_t[group_count];
    if (host_views == nullptr || group_indices == nullptr) {
        delete[] host_views;
        delete[] group_indices;
        return cudaErrorMemoryAllocation;
    }
    size_t g = 0;
    for (size_t i = 0; i < matrix_count; ++i) {
        if (heights[i] == height) {
            group_indices[g++] = i;
        }
    }

    V7MatrixView* dev_views = nullptr;
    uint64_t* host_staging_dev = nullptr;
    cudaError_t status =
        v7_malloc(reinterpret_cast<void**>(&dev_views),
                  group_count * sizeof(V7MatrixView));

    size_t window_rows = height;
    if (status == cudaSuccess && host_row_words > 0) {
        const size_t host_row_bytes = host_row_words * sizeof(uint64_t);
        window_rows = V7_HOST_WINDOW_BYTES / host_row_bytes;
        if (window_rows == 0) window_rows = 1;
        if (window_rows > height) window_rows = height;
        status = v7_malloc(reinterpret_cast<void**>(&host_staging_dev),
                           window_rows * host_row_words * sizeof(uint64_t));
    }

    for (size_t row_start = 0; status == cudaSuccess && row_start < height;
         row_start += window_rows) {
        const size_t rows = std::min(window_rows, height - row_start);
        size_t stage_offset = 0;
        for (size_t k = 0; status == cudaSuccess && k < group_count; ++k) {
            const size_t idx = group_indices[k];
            const size_t w = widths[idx];
            if (lde_handles[idx] != nullptr) {
                const uint64_t* dev_ptr = nullptr;
                size_t lde_h = 0, lde_w = 0;
                const int rc = multi_stark_cuda_lde_inspect(
                    lde_handles[idx], &dev_ptr, &lde_h, &lde_w);
                if (rc != 0 || dev_ptr == nullptr || lde_h != height || lde_w != w) {
                    status = cudaErrorInvalidValue;
                    break;
                }
                host_views[k] = {dev_ptr + row_start * w, w};
            } else {
                const uint64_t* src = host_values[idx] + row_start * w;
                uint64_t* dst = host_staging_dev + stage_offset;
                status = cudaMemcpyAsync(dst, src, rows * w * sizeof(uint64_t),
                                         cudaMemcpyHostToDevice, cudaStreamPerThread);
                host_views[k] = {dst, w};
                stage_offset += rows * w;
            }
        }
        if (status == cudaSuccess) {
            status = cudaMemcpyAsync(dev_views, host_views,
                                     group_count * sizeof(V7MatrixView),
                                     cudaMemcpyHostToDevice, cudaStreamPerThread);
        }
        if (status == cudaSuccess) {
            status = v7_launch_leaf_group(
                out_digests + row_start * V7_DIGEST_WORDS, dev_views,
                group_count, total_base_words, rows, leaf_init, is_zk, salt_key,
                salt_total_height,
                static_cast<uint64_t>(salt_row_offset_override + row_start));
        }
        // If streaming multiple windows, synchronize before reusing `host_staging_dev`
        // and `dev_views` on the next window iteration.
        if (status == cudaSuccess && row_start + rows < height) {
            status = cudaStreamSynchronize(cudaStreamPerThread);
        }
    }

    const cudaError_t freed_stage = v7_free(host_staging_dev);
    const cudaError_t freed_views = v7_free(dev_views);
    if (status == cudaSuccess) status = freed_stage;
    if (status == cudaSuccess) status = freed_views;
    delete[] host_views;
    delete[] group_indices;
    return status;
}

// ============================================================================
// Batch Goldilocks norm inversion & coset selectors (for Fp^5 FRI & quotient)
// ============================================================================

__global__ void v7_norm_block_products_kernel(
    uint64_t* output, const uint64_t* input, size_t count) {
    extern __shared__ uint64_t products[];
    const size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    products[threadIdx.x] = index < count ? gl_canonicalize(input[index]) : 1ULL;
    __syncthreads();
    for (unsigned int stride = blockDim.x / 2; stride > 0; stride >>= 1) {
        if (threadIdx.x < stride) {
            products[threadIdx.x] =
                gl_mul(products[threadIdx.x], products[threadIdx.x + stride]);
        }
        __syncthreads();
    }
    if (threadIdx.x == 0) {
        output[blockIdx.x] = products[0];
    }
}

__global__ void v7_batch_inverse_norm_blocks_kernel(
    uint64_t* output, const uint64_t* input, const uint64_t* block_inverses,
    size_t count) {
    extern __shared__ uint64_t products[];
    const size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const uint64_t own = index < count ? gl_canonicalize(input[index]) : 1ULL;
    products[threadIdx.x] = own;
    __syncthreads();
    for (unsigned int stride = 1; stride < blockDim.x; stride <<= 1) {
        uint64_t prior = 1ULL;
        if (threadIdx.x >= stride) prior = products[threadIdx.x - stride];
        __syncthreads();
        if (threadIdx.x >= stride) products[threadIdx.x] = gl_mul(products[threadIdx.x], prior);
        __syncthreads();
    }
    const uint64_t prefix = threadIdx.x ? products[threadIdx.x - 1] : 1ULL;
    const uint64_t block_product = products[blockDim.x - 1];
    __syncthreads();
    const uint64_t total_inv =
        block_inverses ? block_inverses[blockIdx.x] : gl_inv(block_product);
    products[threadIdx.x] = own;
    __syncthreads();
    for (unsigned int stride = 1; stride < blockDim.x; stride <<= 1) {
        uint64_t prior = 1ULL;
        if (threadIdx.x + stride < blockDim.x) prior = products[threadIdx.x + stride];
        __syncthreads();
        if (threadIdx.x + stride < blockDim.x)
            products[threadIdx.x] = gl_mul(products[threadIdx.x], prior);
        __syncthreads();
    }
    const uint64_t suffix =
        threadIdx.x + 1 < blockDim.x ? products[threadIdx.x + 1] : 1ULL;
    if (index < count) {
        output[index] = gl_mul(total_inv, gl_mul(prefix, suffix));
    }
}

cudaError_t v7_batch_inverse_norms(uint64_t* output, const uint64_t* input,
                                   size_t count) {
    if (count == 0) return cudaSuccess;
    const size_t block_count = (count + V7_THREADS - 1) / V7_THREADS;
    if (block_count <= 1) {
        v7_batch_inverse_norm_blocks_kernel<<<1, V7_THREADS,
                                              V7_THREADS * sizeof(uint64_t),
                                              cudaStreamPerThread>>>(
            output, input, nullptr, count);
        return cudaGetLastError();
    }
    uint64_t* products = nullptr;
    uint64_t* inverses = nullptr;
    cudaError_t status =
        v7_malloc(reinterpret_cast<void**>(&products), block_count * sizeof(uint64_t));
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&inverses),
                           block_count * sizeof(uint64_t));
    }
    if (status == cudaSuccess) {
        v7_norm_block_products_kernel<<<static_cast<unsigned int>(block_count),
                                        V7_THREADS, V7_THREADS * sizeof(uint64_t),
                                        cudaStreamPerThread>>>(
            products, input, count);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = v7_batch_inverse_norms(inverses, products, block_count);
    }
    if (status == cudaSuccess) {
        v7_batch_inverse_norm_blocks_kernel<<<static_cast<unsigned int>(block_count),
                                              V7_THREADS,
                                              V7_THREADS * sizeof(uint64_t),
                                              cudaStreamPerThread>>>(
            output, input, inverses, count);
        status = cudaGetLastError();
    }
    const cudaError_t f1 = v7_free(inverses);
    const cudaError_t f2 = v7_free(products);
    if (status == cudaSuccess) status = f1;
    if (status == cudaSuccess) status = f2;
    return status;
}

// ============================================================================
// Fp^5 FRI interpolation, reduction, and multi-arity folding kernels
// ============================================================================

__global__ void v7_denominator_norms_kernel(
    uint64_t* norms, const uint64_t* coset, size_t count, Ext5 point) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         i < count; i += stride) {
        norms[i] = ext5_denom_norm(point, coset[i]);
    }
}

__global__ void v7_finish_inverse_denominators_kernel(
    Ext5* output, const uint64_t* inv_norms, const uint64_t* coset,
    size_t count, Ext5 point) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         i < count; i += stride) {
        output[i] = ext5_denom_adjugate_scaled(point, coset[i], inv_norms[i]);
    }
}

__global__ void v7_interpolate_lde_columns_kernel(
    Ext5* output, const uint64_t* values, size_t width, size_t height,
    const Ext5* inv_denoms, const uint64_t* coset, Ext5 scale) {
    extern __shared__ uint64_t shared_raw[];
    Ext5* sums = reinterpret_cast<Ext5*>(shared_raw);
    const size_t col = static_cast<size_t>(blockIdx.x);
    Ext5 sum = ext5_zero();
    for (size_t row = threadIdx.x; row < height; row += blockDim.x) {
        const Ext5 weight = ext5_mul_base(inv_denoms[row], coset[row]);
        sum = ext5_fmadd_base(sum, weight, values[row * width + col]);
    }
    sums[threadIdx.x] = sum;
    __syncthreads();
    for (unsigned int stride = blockDim.x / 2; stride > 0; stride >>= 1) {
        if (threadIdx.x < stride) {
            sums[threadIdx.x] = ext5_add(sums[threadIdx.x], sums[threadIdx.x + stride]);
        }
        __syncthreads();
    }
    if (threadIdx.x == 0) {
        output[col] = ext5_mul(sums[0], scale);
    }
}

__global__ void v7_interpolate_chunk_tile_kernel(
    const uint64_t* chunk_values, const uint64_t* coset,
    const Ext5* inv0, const Ext5* inv1, Ext5* partial0, Ext5* partial1,
    size_t width, size_t row_start, size_t row_count) {
    __shared__ Ext5 sums0[V7_INTERP_LANES][V7_INTERP_COLUMNS];
    __shared__ Ext5 sums1[V7_INTERP_LANES][V7_INTERP_COLUMNS];
    __shared__ Ext5 weights0[V7_INTERP_ROWS];
    __shared__ Ext5 weights1[V7_INTERP_ROWS];

    const size_t row_tile = static_cast<size_t>(blockIdx.x);
    const size_t local_begin = row_tile * V7_INTERP_ROWS;
    const size_t local_end =
        local_begin + V7_INTERP_ROWS < row_count ? local_begin + V7_INTERP_ROWS : row_count;
    const size_t col = static_cast<size_t>(blockIdx.y) * V7_INTERP_COLUMNS + threadIdx.x;
    const size_t linear = static_cast<size_t>(threadIdx.y) * V7_INTERP_COLUMNS + threadIdx.x;

    for (size_t off = linear; local_begin + off < local_end;
         off += V7_INTERP_COLUMNS * V7_INTERP_LANES) {
        const size_t global_row = row_start + local_begin + off;
        const uint64_t x = coset[global_row];
        weights0[off] = ext5_mul_base(inv0[global_row], x);
        if (inv1 != nullptr) {
            weights1[off] = ext5_mul_base(inv1[global_row], x);
        }
    }
    __syncthreads();

    Ext5 s0 = ext5_zero();
    Ext5 s1 = ext5_zero();
    if (col < width) {
        for (size_t local = local_begin + threadIdx.y; local < local_end;
             local += V7_INTERP_LANES) {
            const uint64_t v = chunk_values[local * width + col];
            s0 = ext5_fmadd_base(s0, weights0[local - local_begin], v);
            if (inv1 != nullptr) {
                s1 = ext5_fmadd_base(s1, weights1[local - local_begin], v);
            }
        }
    }
    sums0[threadIdx.y][threadIdx.x] = s0;
    sums1[threadIdx.y][threadIdx.x] = s1;
    __syncthreads();

    for (unsigned int stride = V7_INTERP_LANES / 2; stride > 0; stride >>= 1) {
        if (threadIdx.y < stride) {
            sums0[threadIdx.y][threadIdx.x] =
                ext5_add(sums0[threadIdx.y][threadIdx.x],
                         sums0[threadIdx.y + stride][threadIdx.x]);
            if (inv1 != nullptr) {
                sums1[threadIdx.y][threadIdx.x] =
                    ext5_add(sums1[threadIdx.y][threadIdx.x],
                             sums1[threadIdx.y + stride][threadIdx.x]);
            }
        }
        __syncthreads();
    }
    if (threadIdx.y == 0 && col < width) {
        partial0[row_tile * width + col] = sums0[0][threadIdx.x];
        if (inv1 != nullptr) {
            partial1[row_tile * width + col] = sums1[0][threadIdx.x];
        }
    }
}

__global__ void v7_accumulate_chunk_interp_partials_kernel(
    Ext5* output, const Ext5* partials, size_t row_tiles, size_t width) {
    extern __shared__ uint64_t shared_raw[];
    Ext5* sums = reinterpret_cast<Ext5*>(shared_raw);
    const size_t col = static_cast<size_t>(blockIdx.x);
    Ext5 sum = ext5_zero();
    for (size_t tile = threadIdx.x; tile < row_tiles; tile += blockDim.x) {
        sum = ext5_add(sum, partials[tile * width + col]);
    }
    sums[threadIdx.x] = sum;
    __syncthreads();
    for (unsigned int stride = blockDim.x / 2; stride > 0; stride >>= 1) {
        if (threadIdx.x < stride) {
            sums[threadIdx.x] = ext5_add(sums[threadIdx.x], sums[threadIdx.x + stride]);
        }
        __syncthreads();
    }
    if (threadIdx.x == 0) {
        output[col] = ext5_add(output[col], sums[0]);
    }
}

__global__ void v7_scale_chunk_interp_outputs_kernel(
    Ext5* output, size_t width, Ext5 scale) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t col = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         col < width; col += stride) {
        output[col] = ext5_mul(output[col], scale);
    }
}

// Resident batched opening reduction over Fp^5:
//   output[row] += open_weight * (reduced_y - sum_c col_weights[c] * lde[row, c]) * inv_denoms[row]
__global__ void v7_accumulate_reduced_opening_kernel(
    Ext5* __restrict__ output, const uint64_t* __restrict__ values,
    size_t width, size_t height, const Ext5* __restrict__ inv_denoms,
    const Ext5* __restrict__ col_weights, Ext5 reduced_y, Ext5 open_weight) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < height; row += stride) {
        Ext5 compressed = ext5_zero();
        const uint64_t* row_ptr = values + row * width;
        for (size_t c = 0; c < width; ++c) {
            compressed = ext5_fmadd_base(compressed, col_weights[c], row_ptr[c]);
        }
        const Ext5 term = ext5_mul(
            open_weight, ext5_mul(ext5_sub(reduced_y, compressed), inv_denoms[row]));
        output[row] = ext5_add(output[row], term);
    }
}

// Chunked (pinned-window) batched opening reduction supporting 1 or 2 points per pass.
__global__ void v7_accumulate_reduced_opening_chunk_kernel(
    Ext5* __restrict__ output, const uint64_t* __restrict__ chunk_values,
    size_t width, const Ext5* __restrict__ inv_denoms_base,
    const Ext5* __restrict__ col_weights, size_t row_start, size_t row_count,
    size_t inv0, Ext5 y0, Ext5 off0, bool has_second, size_t inv1, Ext5 y1,
    Ext5 off1) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t local = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         local < row_count; local += stride) {
        const size_t row = row_start + local;
        Ext5 compressed = ext5_zero();
        const uint64_t* row_ptr = chunk_values + local * width;
        for (size_t c = 0; c < width; ++c) {
            compressed = ext5_fmadd_base(compressed, col_weights[c], row_ptr[c]);
        }
        Ext5 acc = output[row];
        acc = ext5_add(
            acc, ext5_mul(off0, ext5_mul(ext5_sub(y0, compressed),
                                         inv_denoms_base[inv0 + row])));
        if (has_second) {
            acc = ext5_add(
                acc, ext5_mul(off1, ext5_mul(ext5_sub(y1, compressed),
                                             inv_denoms_base[inv1 + row])));
        }
        output[row] = acc;
    }
}

// FRI powers & binary even-odd fold over Fp^5.
__global__ void v7_init_fri_powers_kernel(
    uint64_t* powers, size_t height, uint64_t g_inv) {
    const unsigned int bits = static_cast<unsigned int>(__ffsll(height) - 1);
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < height; row += stride) {
        const uint64_t exponent =
            bits == 0U ? 0ULL
                       : static_cast<uint64_t>(
                             __brevll(static_cast<unsigned long long>(row)) >>
                             (64U - bits));
        powers[row] = gl_mul(GL_TWO_INV, gl_pow(g_inv, exponent));
    }
}

__global__ void v7_halve_fri_powers_kernel(
    uint64_t* output, const uint64_t* input, size_t height) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < height; row += stride) {
        const uint64_t v = input[row << 1];
        const uint64_t sq = gl_mul(v, v);
        output[row] = gl_canonical_add(sq, sq);
    }
}

__global__ void v7_fold_fri_ext5_kernel(
    Ext5* __restrict__ output, const Ext5* __restrict__ input,
    const uint64_t* __restrict__ powers, size_t height, Ext5 beta) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < height; row += stride) {
        output[row] = ext5_fri_fold_even_odd(
            input[2 * row], input[2 * row + 1], beta, powers[row]);
    }
}

__global__ void v7_add_scaled_ext5_kernel(
    Ext5* __restrict__ output, const Ext5* __restrict__ input, size_t count,
    Ext5 scale) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         i < count; i += stride) {
        output[i] = ext5_add(output[i], ext5_mul(scale, input[i]));
    }
}

// ============================================================================
// Fp^5 Coset Selector & Constraint-Graph Quotient Evaluation Kernels
// ============================================================================

__global__ void v7_init_coset_selector_denoms_kernel(
    uint64_t* selectors, size_t quotient_size, size_t next_step,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step) {
    constexpr size_t ROWS_PER_WORKER = 16;
    const size_t worker_count = (quotient_size + ROWS_PER_WORKER - 1) / ROWS_PER_WORKER;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t worker = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         worker < worker_count; worker += stride) {
        const size_t first_row = worker * ROWS_PER_WORKER;
        uint64_t x = gl_mul(coset_shift, gl_pow(coset_generator, first_row));
        uint64_t v_pow = gl_pow(vanishing_step, first_row & (next_step - 1));
        const size_t last_row = first_row + ROWS_PER_WORKER < quotient_size
                                    ? first_row + ROWS_PER_WORKER
                                    : quotient_size;
        for (size_t row = first_row; row < last_row; ++row) {
            const uint64_t vanishing = gl_sub(gl_mul(vanishing_start, v_pow), 1ULL);
            selectors[row] = gl_sub(x, 1ULL);
            selectors[quotient_size + row] = gl_sub(x, trace_last);
            selectors[2 * quotient_size + row] = gl_sub(x, trace_last);
            selectors[3 * quotient_size + row] = vanishing;
            x = gl_mul(x, coset_generator);
            v_pow = gl_mul(v_pow, vanishing_step);
        }
    }
}

__global__ void v7_finish_coset_selectors_kernel(
    uint64_t* selectors, size_t quotient_size) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < quotient_size; row += stride) {
        const uint64_t vanishing = selectors[3 * quotient_size + row];
        selectors[row] = gl_mul(vanishing, selectors[row]);
        selectors[quotient_size + row] = gl_mul(vanishing, selectors[quotient_size + row]);
    }
}

cudaError_t v7_generate_coset_selectors(
    uint64_t* selectors, size_t quotient_size, size_t next_step,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step) {
    constexpr size_t ROWS_PER_WORKER = 16;
    const size_t worker_count = (quotient_size + ROWS_PER_WORKER - 1) / ROWS_PER_WORKER;
    v7_init_coset_selector_denoms_kernel<<<v7_blocks_for(worker_count), V7_THREADS,
                                           0, cudaStreamPerThread>>>(
        selectors, quotient_size, next_step, coset_shift, coset_generator,
        trace_last, vanishing_start, vanishing_step);
    cudaError_t status = cudaGetLastError();
    if (status == cudaSuccess) {
        status = v7_batch_inverse_norms(selectors, selectors, 2 * quotient_size);
    }
    if (status == cudaSuccess) {
        v7_finish_coset_selectors_kernel<<<v7_blocks_for(quotient_size), V7_THREADS,
                                           0, cudaStreamPerThread>>>(
            selectors, quotient_size);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = v7_batch_inverse_norms(
            selectors + 3 * quotient_size, selectors + 3 * quotient_size,
            quotient_size);
    }
    return status;
}

__device__ __forceinline__ Ext5 v7_load_slot_ext5(
    const uint64_t* values, size_t base_slot, size_t tile, size_t lane) {
    return {
        values[base_slot * tile + lane],
        values[(base_slot + 1) * tile + lane],
        values[(base_slot + 2) * tile + lane],
        values[(base_slot + 3) * tile + lane],
        values[(base_slot + 4) * tile + lane],
    };
}

__device__ __forceinline__ void v7_store_slot_ext5(
    uint64_t* values, size_t base_slot, size_t tile, size_t lane, Ext5 v) {
    values[base_slot * tile + lane] = v.c0;
    values[(base_slot + 1) * tile + lane] = v.c1;
    values[(base_slot + 2) * tile + lane] = v.c2;
    values[(base_slot + 3) * tile + lane] = v.c3;
    values[(base_slot + 4) * tile + lane] = v.c4;
}

__device__ __forceinline__ void v7_accumulate_base_root(
    Ext5& acc, uint64_t c, const uint64_t* __restrict__ alpha,
    size_t total_constraints, size_t ci) {
    acc.c0 = gl_canonical_add(acc.c0, gl_mul(c, alpha[ci]));
    acc.c1 = gl_canonical_add(acc.c1, gl_mul(c, alpha[total_constraints + ci]));
    acc.c2 = gl_canonical_add(acc.c2, gl_mul(c, alpha[2 * total_constraints + ci]));
    acc.c3 = gl_canonical_add(acc.c3, gl_mul(c, alpha[3 * total_constraints + ci]));
    acc.c4 = gl_canonical_add(acc.c4, gl_mul(c, alpha[4 * total_constraints + ci]));
}

__device__ __forceinline__ void v7_accumulate_ext5_constraint(
    Ext5& acc, Ext5 c, const uint64_t* __restrict__ alpha,
    size_t total_constraints, size_t ci) {
    uint64_t coords[5] = {c.c0, c.c1, c.c2, c.c3, c.c4};
    uint64_t out[5] = {acc.c0, acc.c1, acc.c2, acc.c3, acc.c4};
#pragma unroll
    for (size_t d = 0; d < 5; ++d) {
        const size_t base = d * total_constraints + ci;
        uint64_t s = out[d];
#pragma unroll
        for (size_t k = 0; k < 5; ++k) {
            s = gl_canonical_add(s, gl_mul(coords[k], alpha[base + k]));
        }
        out[d] = s;
    }
    acc = {out[0], out[1], out[2], out[3], out[4]};
}

template <bool UseGlobal>
__global__ void v7_evaluate_quotient_ext5_kernel(
    Ext5* __restrict__ output, const V7ConstraintNode* __restrict__ nodes,
    size_t node_count, size_t slot_count,
    const V7QuotientRoot* __restrict__ roots, size_t root_count,
    const V7QuotientLookup* __restrict__ lookups, size_t lookup_count,
    const uint32_t* __restrict__ lookup_args, size_t group_size,
    const uint64_t* __restrict__ prep_values, size_t prep_width,
    const uint64_t* __restrict__ main_values, size_t main_width,
    const uint64_t* __restrict__ s2_values, size_t s2_width,
    const uint64_t* __restrict__ publics, const uint64_t* __restrict__ selectors,
    const uint64_t* __restrict__ alpha, size_t total_constraints,
    Ext5 delta_val, size_t quotient_size, size_t next_step,
    uint64_t* __restrict__ global_scratch) {
    extern __shared__ uint64_t shared_values[];
    const size_t lane = threadIdx.x;
    const size_t tile = blockDim.x;
    uint64_t* values = UseGlobal
                           ? (global_scratch +
                              static_cast<size_t>(blockIdx.x) * slot_count * tile)
                           : shared_values;
    const unsigned int log_size = static_cast<unsigned int>(__ffsll(quotient_size) - 1);
    const size_t groups =
        lookup_count == 0 ? 1 : (lookup_count + group_size - 1) / group_size;
    const Ext5 beta = ext5_load(publics);
    const Ext5 gamma = ext5_load(publics + 5);

    for (size_t row = static_cast<size_t>(blockIdx.x) * tile + lane;
         row < quotient_size; row += static_cast<size_t>(gridDim.x) * tile) {
        const size_t sr = v7_reverse_low_bits(row, log_size);
        const size_t nr =
            v7_reverse_low_bits((row + next_step) & (quotient_size - 1), log_size);

        const uint64_t* prep_cur = prep_values ? prep_values + sr * prep_width : nullptr;
        const uint64_t* prep_next = prep_values ? prep_values + nr * prep_width : nullptr;
        const uint64_t* main_cur = main_values + sr * main_width;
        const uint64_t* main_next = main_values + nr * main_width;
        const uint64_t* s2_cur = s2_values + sr * s2_width;
        const uint64_t* s2_next = s2_values + nr * s2_width;

        const uint64_t sel_first = selectors[row];
        const uint64_t sel_last = selectors[quotient_size + row];
        const uint64_t sel_trans = selectors[2 * quotient_size + row];

        Ext5 acc = ext5_zero();
        size_t next_root = 0;
        size_t next_lookup = 0;
        uint32_t next_root_node = root_count > 0 ? roots[0].node : 0xffffffffU;
        uint32_t next_lookup_node =
            lookup_count > 0 ? lookups[0].emit_after : 0xffffffffU;

        for (size_t i = 0; i < node_count; ++i) {
            const V7ConstraintNode n = nodes[i];
            uint64_t v = 0ULL;
            if (n.op >= 6U) {
                const uint64_t a = values[static_cast<size_t>(n.a) * tile + lane];
                if (n.op == 9U) {
                    v = gl_canonical_neg(a);
                } else {
                    const uint64_t b = values[static_cast<size_t>(n.b) * tile + lane];
                    if (n.op == 8U) v = gl_mul(a, b);
                    else if (n.op == 6U) v = gl_canonical_add(a, b);
                    else v = gl_canonical_sub(a, b);
                }
            } else {
                switch (n.op) {
                    case 0U: v = gl_canonicalize(n.value); break;
                    case 1U: {
                        const uint64_t* ptr = nullptr;
                        switch (n.aux) {
                            case 0U: ptr = prep_cur; break;
                            case 1U: ptr = prep_next; break;
                            case 2U: ptr = main_cur; break;
                            case 3U: ptr = main_next; break;
                            case 4U: ptr = s2_cur; break;
                            default: ptr = s2_next; break;
                        }
                        v = gl_canonicalize(ptr[n.a]);
                        break;
                    }
                    case 2U: v = gl_canonicalize(publics[n.a]); break;
                    case 3U: v = sel_first; break;
                    case 4U: v = sel_last; break;
                    case 5U: v = sel_trans; break;
                    default: v = 0ULL; break;
                }
            }
            if (n.out != V7_QUOTIENT_NO_SLOT) {
                values[static_cast<size_t>(n.out) * tile + lane] = v;
            }
            if (i == next_root_node) {
                do {
                    v7_accumulate_base_root(
                        acc, v, alpha, total_constraints, roots[next_root].constraint);
                    ++next_root;
                } while (next_root < root_count && roots[next_root].node == i);
                next_root_node =
                    next_root < root_count ? roots[next_root].node : 0xffffffffU;
            }
            if (i == next_lookup_node) {
                Ext5 reg_p = ext5_zero();
                Ext5 reg_r = ext5_zero();
                do {
                    const V7QuotientLookup l = lookups[next_lookup++];
                    Ext5 f = ext5_zero();
                    for (size_t k = l.arg_count; k > 0; --k) {
                        const uint32_t slot =
                            lookup_args[static_cast<size_t>(l.arg_start) + (k - 1)];
                        f = ext5_add_base(
                            ext5_mul(f, gamma),
                            values[static_cast<size_t>(slot) * tile + lane]);
                    }
                    const Ext5 msg = ext5_add(f, beta);
                    const uint64_t mult =
                        values[static_cast<size_t>(l.multiplicity) * tile + lane];
                    Ext5 p;
                    Ext5 r;
                    if (l.flags & V7_QUOTIENT_LOOKUP_FIRST) {
                        p = msg;
                        r = ext5_from_base(mult);
                    } else {
                        if (l.state_slot == V7_QUOTIENT_NO_SLOT) {
                            p = reg_p;
                            r = reg_r;
                        } else {
                            p = v7_load_slot_ext5(values, l.state_slot, tile, lane);
                            r = v7_load_slot_ext5(values, l.state_slot + 5, tile, lane);
                        }
                        r = ext5_fmadd_base(ext5_mul(r, msg), p, mult);
                        p = ext5_mul(p, msg);
                    }
                    if (l.flags & V7_QUOTIENT_LOOKUP_LAST) {
                        const size_t g = l.group;
                        const Ext5 source = ext5_load(s2_cur + 5 * g);
                        Ext5 target;
                        if (g + 1 < groups) {
                            target = ext5_load(s2_cur + 5 * (g + 1));
                        } else {
                            const Ext5 injection = ext5_mul_base(delta_val, sel_last);
                            target = ext5_add(ext5_load(s2_next), injection);
                        }
                        const Ext5 c =
                            ext5_sub(ext5_mul(p, ext5_sub(target, source)), r);
                        v7_accumulate_ext5_constraint(
                            acc, c, alpha, total_constraints, root_count + g * 5);
                    } else if (l.state_slot == V7_QUOTIENT_NO_SLOT) {
                        reg_p = p;
                        reg_r = r;
                    } else {
                        v7_store_slot_ext5(values, l.state_slot, tile, lane, p);
                        v7_store_slot_ext5(values, l.state_slot + 5, tile, lane, r);
                    }
                } while (next_lookup < lookup_count &&
                         lookups[next_lookup].emit_after == i);
                next_lookup_node =
                    next_lookup < lookup_count ? lookups[next_lookup].emit_after
                                               : 0xffffffffU;
            }
        }
        if (lookup_count == 0) {
            const Ext5 injection = ext5_mul_base(delta_val, sel_last);
            const Ext5 c = ext5_add(
                ext5_sub(ext5_load(s2_next), ext5_load(s2_cur)), injection);
            v7_accumulate_ext5_constraint(acc, c, alpha, total_constraints, root_count);
        }
        const uint64_t inv = selectors[3 * quotient_size + row];
        output[row] = ext5_mul_base(acc, inv);
    }
}

// ============================================================================
// BLAKE2b-512 Protocol v7 PoW Grinding Kernel
// ============================================================================

struct V7GrindPrefix {
    uint64_t mid_h[8];
    uint64_t tail_words[16];
    uint32_t tail_len;  // 0..127 bytes already in `tail_words`
    uint64_t t_lo;      // bytes already compressed into `mid_h` (multiple of 128)
    uint64_t t_hi;
    Blake2bInitState squeeze_init;
    uint64_t next_round_id;
};

__global__ void v7_blake2b_grind_kernel(
    V7GrindPrefix prefix, uint64_t base, uint64_t count, uint64_t mask,
    unsigned long long* __restrict__ d_min_witness) {
    const uint64_t tid = static_cast<uint64_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const uint64_t stride =
        static_cast<uint64_t>(gridDim.x) * static_cast<uint64_t>(blockDim.x);

    for (uint64_t off = tid; off < count; off += stride) {
        const uint64_t w = base + off;
        if (w >= *reinterpret_cast<const volatile unsigned long long*>(d_min_witness)) {
            break;
        }
        uint64_t h[8];
#pragma unroll
        for (unsigned int i = 0; i < 8; ++i) h[i] = prefix.mid_h[i];

        uint64_t b0[16];
#pragma unroll
        for (unsigned int i = 0; i < 16; ++i) b0[i] = prefix.tail_words[i];

        if (prefix.tail_len <= 120U) {
            if ((prefix.tail_len & 7U) == 0U) {
                b0[prefix.tail_len >> 3] = w;
            } else {
                uint8_t* bytes0 = reinterpret_cast<uint8_t*>(b0);
#pragma unroll
                for (unsigned int k = 0; k < 8; ++k) {
                    bytes0[prefix.tail_len + k] = static_cast<uint8_t>(w >> (8U * k));
                }
            }
            uint64_t t_lo = prefix.t_lo + static_cast<uint64_t>(prefix.tail_len + 8U);
            uint64_t t_hi = prefix.t_hi + (t_lo < prefix.t_lo ? 1ULL : 0ULL);
            blake2b512_compress(h, b0, t_lo, t_hi, true);
        } else {
            uint64_t b1[16];
#pragma unroll
            for (unsigned int i = 0; i < 16; ++i) b1[i] = 0ULL;
            uint8_t* bytes0 = reinterpret_cast<uint8_t*>(b0);
            uint8_t* bytes1 = reinterpret_cast<uint8_t*>(b1);
#pragma unroll
            for (unsigned int k = 0; k < 8; ++k) {
                const uint32_t pos = prefix.tail_len + k;
                const uint8_t bv = static_cast<uint8_t>(w >> (8U * k));
                if (pos < 128U) {
                    bytes0[pos] = bv;
                } else {
                    bytes1[pos - 128U] = bv;
                }
            }
            uint64_t t_lo = prefix.t_lo + 128ULL;
            uint64_t t_hi = prefix.t_hi + (t_lo < prefix.t_lo ? 1ULL : 0ULL);
            blake2b512_compress(h, b0, t_lo, t_hi, false);
            const uint64_t rem = static_cast<uint64_t>(prefix.tail_len + 8U - 128U);
            const uint64_t prev_lo = t_lo;
            t_lo += rem;
            if (t_lo < prev_lo) ++t_hi;
            blake2b512_compress(h, b1, t_lo, t_hi, true);
        }

        // Counter-mode squeeze block 0: `next_round_id_le || new_state[64] || 0_u64_le` (80 bytes).
        uint64_t sq_m[16];
        sq_m[0] = prefix.next_round_id;
#pragma unroll
        for (unsigned int i = 0; i < 8; ++i) sq_m[i + 1] = h[i];
#pragma unroll
        for (unsigned int i = 9; i < 16; ++i) sq_m[i] = 0ULL;
        uint64_t sq_h[8];
#pragma unroll
        for (unsigned int i = 0; i < 8; ++i) sq_h[i] = prefix.squeeze_init.h[i];
        blake2b512_compress(sq_h, sq_m, 80ULL, 0ULL, true);

        if ((sq_h[0] & mask) == 0ULL) {
            atomicMin(d_min_witness, static_cast<unsigned long long>(w));
            break;
        }
    }
}

// ============================================================================
// Internal workspace buffer helpers
// ============================================================================

cudaError_t v7_ensure_chunk_buf(ResidentV7FriWorkspace* w, size_t elements) {
    if (w->chunk_capacity >= elements) return cudaSuccess;
    if (w->chunk_buf != nullptr) {
        cudaError_t s = v7_free(w->chunk_buf);
        w->chunk_buf = nullptr;
        w->chunk_capacity = 0;
        if (s != cudaSuccess) return s;
    }
    cudaError_t s = v7_malloc(reinterpret_cast<void**>(&w->chunk_buf),
                              elements * sizeof(uint64_t));
    if (s == cudaSuccess) w->chunk_capacity = elements;
    return s;
}

cudaError_t v7_ensure_partials(ResidentV7FriWorkspace* w, size_t elems) {
    if (w->partials_capacity >= elems) return cudaSuccess;
    if (w->partials != nullptr) {
        cudaError_t s = v7_free(w->partials);
        w->partials = nullptr;
        w->partials_capacity = 0;
        if (s != cudaSuccess) return s;
    }
    cudaError_t s = v7_malloc(reinterpret_cast<void**>(&w->partials),
                              elems * sizeof(Ext5));
    if (s == cudaSuccess) w->partials_capacity = elems;
    return s;
}

cudaError_t v7_ensure_weights(ResidentV7FriWorkspace* w, const uint64_t* host_weights,
                              size_t count) {
    if (w->weights_capacity < count) {
        if (w->col_weights != nullptr) {
            cudaError_t s = v7_free(w->col_weights);
            w->col_weights = nullptr;
            w->weights_capacity = 0;
            if (s != cudaSuccess) return s;
        }
        cudaError_t s = v7_malloc(reinterpret_cast<void**>(&w->col_weights),
                                  count * sizeof(Ext5));
        if (s != cudaSuccess) return s;
        w->weights_capacity = count;
    }
    return cudaMemcpyAsync(w->col_weights, host_weights, count * sizeof(Ext5),
                           cudaMemcpyHostToDevice, cudaStreamPerThread);
}

} // namespace

// ============================================================================
// C-ABI Exports (all match `multi_stark_*` in `build.rs` export map)
// ============================================================================

extern "C" size_t multi_stark_cuda_v7_zk_leaf_salt_bytes() {
    return V7_ZK_LEAF_SALT_BYTES;
}

extern "C" int multi_stark_cuda_v7_ext5_ops(
    int device_id, uint64_t* sums, uint64_t* diffs, uint64_t* prods,
    uint64_t* squares, uint64_t* invs, const uint64_t* left,
    const uint64_t* right, size_t len) {
    if (!sums || !diffs || !prods || !squares || !invs || !left || !right ||
        len == 0 || !v7_product_fits(len, sizeof(Ext5))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    const size_t bytes = len * sizeof(Ext5);
    Ext5 *d_l = nullptr, *d_r = nullptr, *d_sum = nullptr, *d_dif = nullptr,
         *d_prd = nullptr, *d_sq = nullptr, *d_inv = nullptr;
    if (status == cudaSuccess) status = v7_malloc(reinterpret_cast<void**>(&d_l), bytes);
    if (status == cudaSuccess) status = v7_malloc(reinterpret_cast<void**>(&d_r), bytes);
    if (status == cudaSuccess) status = v7_malloc(reinterpret_cast<void**>(&d_sum), bytes);
    if (status == cudaSuccess) status = v7_malloc(reinterpret_cast<void**>(&d_dif), bytes);
    if (status == cudaSuccess) status = v7_malloc(reinterpret_cast<void**>(&d_prd), bytes);
    if (status == cudaSuccess) status = v7_malloc(reinterpret_cast<void**>(&d_sq), bytes);
    if (status == cudaSuccess) status = v7_malloc(reinterpret_cast<void**>(&d_inv), bytes);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_l, left, bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_r, right, bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) {
        v7_ext5_ops_kernel<<<v7_blocks_for(len), V7_THREADS, 0, cudaStreamPerThread>>>(
            d_sum, d_dif, d_prd, d_sq, d_inv, d_l, d_r, len);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(sums, d_sum, bytes, cudaMemcpyDeviceToHost, cudaStreamPerThread);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(diffs, d_dif, bytes, cudaMemcpyDeviceToHost, cudaStreamPerThread);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(prods, d_prd, bytes, cudaMemcpyDeviceToHost, cudaStreamPerThread);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(squares, d_sq, bytes, cudaMemcpyDeviceToHost, cudaStreamPerThread);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(invs, d_inv, bytes, cudaMemcpyDeviceToHost, cudaStreamPerThread);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    (void)v7_free(d_inv);
    (void)v7_free(d_sq);
    (void)v7_free(d_prd);
    (void)v7_free(d_dif);
    (void)v7_free(d_sum);
    (void)v7_free(d_r);
    (void)v7_free(d_l);
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_blake2b512_hash_rows(
    int device_id, uint64_t* digests, const uint8_t* messages,
    size_t message_bytes, size_t message_count, uint32_t domain_id) {
    if (!digests || (message_bytes > 0 && !messages) || message_count == 0 ||
        !v7_valid_domain(domain_id) ||
        !v7_product_fits(message_bytes, message_count) ||
        !v7_product_fits(V7_DIGEST_BYTES, message_count)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    const size_t in_bytes = message_bytes * message_count;
    const size_t out_bytes = V7_DIGEST_BYTES * message_count;
    uint8_t* d_msg = nullptr;
    uint64_t* d_dig = nullptr;
    if (in_bytes > 0) status = v7_malloc(reinterpret_cast<void**>(&d_msg), in_bytes);
    if (status == cudaSuccess) status = v7_malloc(reinterpret_cast<void**>(&d_dig), out_bytes);
    if (status == cudaSuccess && in_bytes > 0) {
        status = cudaMemcpyAsync(d_msg, messages, in_bytes, cudaMemcpyHostToDevice,
                                 cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        v7_blake2b512_hash_rows_kernel<<<v7_blocks_for(message_count), V7_THREADS,
                                         0, cudaStreamPerThread>>>(
            d_dig, d_msg, message_bytes, message_count,
            blake2b512_make_domain_state(domain_id));
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(digests, d_dig, out_bytes, cudaMemcpyDeviceToHost,
                                 cudaStreamPerThread);
    }
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    (void)v7_free(d_dig);
    (void)v7_free(d_msg);
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_derive_zk_salts(
    int device_id, uint64_t* out_salts, const uint8_t* salt_seed,
    uint64_t height, uint64_t start_row, size_t count) {
    if (!out_salts || !salt_seed || count == 0 ||
        !v7_product_fits(V7_ZK_LEAF_SALT_BYTES, count)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    const size_t out_bytes = V7_ZK_LEAF_SALT_BYTES * count;
    uint64_t* d_out = nullptr;
    status = v7_malloc(reinterpret_cast<void**>(&d_out), out_bytes);
    if (status == cudaSuccess) {
        const V7ZkSaltKeyState key_state = blake2b512_prepare_v7_zk_salt_key(salt_seed);
        v7_derive_zk_salts_kernel<<<v7_blocks_for(count), V7_THREADS, 0,
                                    cudaStreamPerThread>>>(
            d_out, key_state, height, start_row, count);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(out_salts, d_out, out_bytes, cudaMemcpyDeviceToHost,
                                 cudaStreamPerThread);
    }
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    (void)v7_free(d_out);
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_hash_hybrid_height_group(
    int device_id, uint64_t* host_digests, const void* const* lde_handles,
    const uint64_t* const* host_values, const size_t* widths,
    const size_t* heights, size_t matrix_count, size_t height,
    uint32_t leaf_domain_id, const uint8_t* salt_seed,
    size_t salt_total_height, size_t salt_start_row) {
    if (device_id < 0 || !host_digests || !lde_handles || !host_values ||
        !widths || !heights || matrix_count == 0 || !v7_is_power_of_two(height) ||
        !v7_valid_domain(leaf_domain_id) ||
        !v7_product_fits(height, V7_DIGEST_BYTES) ||
        (salt_total_height != 0 &&
         (salt_total_height < height || salt_start_row > salt_total_height - height))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t i = 0; i < matrix_count; ++i) {
        if ((lde_handles[i] == nullptr) == (host_values[i] == nullptr) ||
            widths[i] == 0 || heights[i] != height) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    cudaError_t status = cudaSetDevice(device_id);
    uint64_t* dev_digests = nullptr;
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&dev_digests),
                           height * V7_DIGEST_BYTES);
    }
    if (status == cudaSuccess) {
        status = v7_hash_partitioned_height_group(
            dev_digests, lde_handles, host_values, widths, heights, matrix_count,
            height, leaf_domain_id, salt_seed, salt_total_height, salt_start_row);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(host_digests, dev_digests,
                                 height * V7_DIGEST_BYTES, cudaMemcpyDeviceToHost,
                                 cudaStreamPerThread);
    }
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    (void)v7_free(dev_digests);
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_mixed_merkle_create_hybrid(
    int device_id, void** handle, uint64_t* root,
    const void* const* lde_handles, const uint64_t* const* host_values,
    const size_t* widths, const size_t* heights, size_t matrix_count,
    const uint64_t* const* host_digest_groups,
    const size_t* host_digest_heights, size_t host_digest_group_count,
    uint32_t leaf_domain_id, uint32_t compress_domain_id,
    const uint8_t* salt_seed) {
    if (!handle || !root || matrix_count == 0 || !lde_handles || !host_values ||
        !widths || !heights || !v7_valid_domain(leaf_domain_id) ||
        !v7_valid_domain(compress_domain_id) ||
        (host_digest_group_count != 0 &&
         (!host_digest_groups || !host_digest_heights))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    size_t max_height = 0;
    for (size_t i = 0; i < matrix_count; ++i) {
        bool prehashed = false;
        for (size_t g = 0; g < host_digest_group_count; ++g) {
            if (host_digest_heights[g] == heights[i]) prehashed = true;
        }
        if ((lde_handles[i] != nullptr && host_values[i] != nullptr) ||
            (lde_handles[i] == nullptr && host_values[i] == nullptr && !prehashed) ||
            !v7_is_power_of_two(heights[i]) || widths[i] == 0 ||
            !v7_product_fits(heights[i], widths[i])) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        if (lde_handles[i] != nullptr) {
            const uint64_t* dev_ptr = nullptr;
            size_t lde_h = 0, lde_w = 0;
            if (multi_stark_cuda_lde_inspect(lde_handles[i], &dev_ptr, &lde_h, &lde_w) != 0 ||
                dev_ptr == nullptr || lde_h != heights[i] || lde_w != widths[i]) {
                return static_cast<int>(cudaErrorInvalidValue);
            }
        }
        if (heights[i] > max_height) max_height = heights[i];
    }
    for (size_t g = 0; g < host_digest_group_count; ++g) {
        if (!host_digest_groups[g] || !v7_is_power_of_two(host_digest_heights[g])) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        for (size_t prev = 0; prev < g; ++prev) {
            if (host_digest_heights[prev] == host_digest_heights[g]) {
                return static_cast<int>(cudaErrorInvalidValue);
            }
        }
        bool found = false;
        for (size_t i = 0; i < matrix_count; ++i) {
            if (heights[i] == host_digest_heights[g]) found = true;
        }
        if (!found) return static_cast<int>(cudaErrorInvalidValue);
    }
    if (!v7_product_fits(max_height, 2 * V7_DIGEST_BYTES)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    auto* tree = new (std::nothrow) ResidentV7MixedMerkleTree;
    if (tree == nullptr) return static_cast<int>(cudaErrorMemoryAllocation);
    tree->row_count = max_height;
    status = v7_malloc(reinterpret_cast<void**>(&tree->digests),
                       2 * max_height * V7_DIGEST_BYTES);

    size_t max_injected_height = 0;
    for (size_t i = 0; i < matrix_count; ++i) {
        if (heights[i] < max_height && heights[i] > max_injected_height) {
            max_injected_height = heights[i];
        }
    }
    uint64_t* injected_digests = nullptr;
    if (status == cudaSuccess && max_injected_height > 0) {
        status = v7_malloc(reinterpret_cast<void**>(&injected_digests),
                           max_injected_height * V7_DIGEST_BYTES);
    }

    const Blake2bInitState compress_init =
        blake2b512_make_domain_state(compress_domain_id);

    auto fill_height_group = [&](uint64_t* dst, size_t h) -> cudaError_t {
        for (size_t g = 0; g < host_digest_group_count; ++g) {
            if (host_digest_heights[g] == h) {
                return cudaMemcpyAsync(dst, host_digest_groups[g],
                                       h * V7_DIGEST_BYTES, cudaMemcpyHostToDevice,
                                       cudaStreamPerThread);
            }
        }
        return v7_hash_partitioned_height_group(
            dst, lde_handles, host_values, widths, heights, matrix_count, h,
            leaf_domain_id, salt_seed, 0, 0);
    };

    if (status == cudaSuccess) {
        status = fill_height_group(tree->digests, max_height);
    }

    size_t count = max_height;
    size_t word_offset = 0;
    while (status == cudaSuccess && count > 1) {
        const uint64_t* current = tree->digests + word_offset;
        word_offset += count * V7_DIGEST_WORDS;
        count >>= 1;
        uint64_t* next = tree->digests + word_offset;

        v7_compress_digest_pairs_kernel<<<v7_blocks_for(count), V7_THREADS, 0,
                                          cudaStreamPerThread>>>(
            next, current, current, count, true, compress_init);
        status = cudaGetLastError();

        bool inject = false;
        for (size_t i = 0; i < matrix_count; ++i) {
            if (heights[i] == count) inject = true;
        }
        if (status == cudaSuccess && inject) {
            status = fill_height_group(injected_digests, count);
        }
        if (status == cudaSuccess && inject) {
            v7_compress_digest_pairs_kernel<<<v7_blocks_for(count), V7_THREADS,
                                              0, cudaStreamPerThread>>>(
                next, next, injected_digests, count, false, compress_init);
            status = cudaGetLastError();
        }
    }

    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(root, tree->digests + word_offset,
                                 V7_DIGEST_BYTES, cudaMemcpyDeviceToHost,
                                 cudaStreamPerThread);
    }
    const cudaError_t freed_inj = v7_free(injected_digests);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = freed_inj;
    if (status == cudaSuccess) status = synced;
    if (status != cudaSuccess) {
        delete tree;
        return static_cast<int>(status);
    }
    *handle = tree;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_v7_mixed_merkle_create_from_ldes(
    int device_id, void** handle, uint64_t* root,
    const void* const* lde_handles, size_t lde_count,
    uint32_t leaf_domain_id, uint32_t compress_domain_id,
    const uint8_t* salt_seed) {
    if (!lde_handles || lde_count == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const uint64_t** host_values = new (std::nothrow) const uint64_t*[lde_count]();
    size_t* widths = new (std::nothrow) size_t[lde_count];
    size_t* heights = new (std::nothrow) size_t[lde_count];
    if (!host_values || !widths || !heights) {
        delete[] host_values;
        delete[] widths;
        delete[] heights;
        return static_cast<int>(cudaErrorMemoryAllocation);
    }
    for (size_t i = 0; i < lde_count; ++i) {
        const uint64_t* dev_ptr = nullptr;
        size_t h = 0, w = 0;
        if (!lde_handles[i] ||
            multi_stark_cuda_lde_inspect(lde_handles[i], &dev_ptr, &h, &w) != 0 ||
            !dev_ptr) {
            delete[] host_values;
            delete[] widths;
            delete[] heights;
            return static_cast<int>(cudaErrorInvalidValue);
        }
        widths[i] = w;
        heights[i] = h;
    }
    const int rc = multi_stark_cuda_v7_mixed_merkle_create_hybrid(
        device_id, handle, root, lde_handles, host_values, widths, heights,
        lde_count, nullptr, nullptr, 0, leaf_domain_id, compress_domain_id,
        salt_seed);
    delete[] host_values;
    delete[] widths;
    delete[] heights;
    return rc;
}

extern "C" int multi_stark_cuda_v7_fri_merkle_create(
    int device_id, void** handle, uint64_t* root, const void* codeword_handle,
    size_t arity, uint32_t leaf_domain_id, uint32_t compress_domain_id,
    const uint8_t* salt_seed) {
    if (!handle || !root || !codeword_handle || !v7_is_power_of_two(arity) ||
        !v7_valid_domain(leaf_domain_id) || !v7_valid_domain(compress_domain_id)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const uint64_t* dev_ptr = nullptr;
    size_t cw_height = 0, cw_width = 0;
    if (multi_stark_cuda_lde_inspect(codeword_handle, &dev_ptr, &cw_height, &cw_width) != 0 ||
        !dev_ptr || cw_width != 5 || !v7_is_power_of_two(cw_height) ||
        cw_height < arity) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t row_count = cw_height / arity;
    const size_t row_words = cw_width * arity;
    if (!v7_product_fits(row_count, 2 * V7_DIGEST_BYTES)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    auto* tree = new (std::nothrow) ResidentV7MixedMerkleTree;
    if (!tree) return static_cast<int>(cudaErrorMemoryAllocation);
    tree->row_count = row_count;
    status = v7_malloc(reinterpret_cast<void**>(&tree->digests),
                       2 * row_count * V7_DIGEST_BYTES);

    V7MatrixView* dev_view = nullptr;
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&dev_view), sizeof(V7MatrixView));
    }
    if (status == cudaSuccess) {
        const V7MatrixView host_view = {dev_ptr, row_words};
        status = cudaMemcpyAsync(dev_view, &host_view, sizeof(V7MatrixView),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const Blake2bInitState leaf_init = blake2b512_make_domain_state(leaf_domain_id);
        const bool is_zk = (salt_seed != nullptr);
        const V7ZkSaltKeyState salt_key =
            is_zk ? blake2b512_prepare_v7_zk_salt_key(salt_seed) : V7ZkSaltKeyState{};
        status = v7_launch_leaf_group(
            tree->digests, dev_view, 1, row_words, row_count, leaf_init, is_zk,
            salt_key, static_cast<uint64_t>(row_count), 0ULL);
    }
    const Blake2bInitState compress_init =
        blake2b512_make_domain_state(compress_domain_id);
    size_t count = row_count;
    size_t word_offset = 0;
    while (status == cudaSuccess && count > 1) {
        const uint64_t* current = tree->digests + word_offset;
        word_offset += count * V7_DIGEST_WORDS;
        count >>= 1;
        uint64_t* next = tree->digests + word_offset;
        v7_compress_digest_pairs_kernel<<<v7_blocks_for(count), V7_THREADS, 0,
                                          cudaStreamPerThread>>>(
            next, current, current, count, true, compress_init);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(root, tree->digests + word_offset,
                                 V7_DIGEST_BYTES, cudaMemcpyDeviceToHost,
                                 cudaStreamPerThread);
    }
    const cudaError_t freed_view = v7_free(dev_view);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = freed_view;
    if (status == cudaSuccess) status = synced;
    if (status != cudaSuccess) {
        delete tree;
        return static_cast<int>(status);
    }
    *handle = tree;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_v7_mixed_merkle_open(
    int device_id, const void* handle, size_t index, uint64_t* siblings) {
    if (!handle) return static_cast<int>(cudaErrorInvalidValue);
    const auto* tree = static_cast<const ResidentV7MixedMerkleTree*>(handle);
    if (index >= tree->row_count) return static_cast<int>(cudaErrorInvalidValue);
    const size_t levels = v7_strict_log2(tree->row_count);
    if (levels == 0) return static_cast<int>(cudaSuccess);
    if (!siblings) return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    const size_t total_words = levels * V7_DIGEST_WORDS;
    const size_t bytes = levels * V7_DIGEST_BYTES;
    uint64_t* gathered = nullptr;
    status = v7_malloc(reinterpret_cast<void**>(&gathered), bytes);
    if (status == cudaSuccess) {
        v7_gather_merkle_siblings_kernel<<<v7_blocks_for(total_words), V7_THREADS,
                                           0, cudaStreamPerThread>>>(
            gathered, tree->digests, tree->row_count, index, levels);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(siblings, gathered, bytes, cudaMemcpyDeviceToHost,
                                 cudaStreamPerThread);
    }
    const cudaError_t freed = v7_free(gathered);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = freed;
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_mixed_merkle_open_batch(
    int device_id, const void* handle, const uint64_t* indices,
    size_t query_count, uint64_t* siblings) {
    if (!handle || (query_count > 0 && !indices)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const auto* tree = static_cast<const ResidentV7MixedMerkleTree*>(handle);
    const size_t levels = v7_strict_log2(tree->row_count);
    if (levels == 0 || query_count == 0) return static_cast<int>(cudaSuccess);
    if (!siblings) return static_cast<int>(cudaErrorInvalidValue);
    for (size_t q = 0; q < query_count; ++q) {
        if (indices[q] >= tree->row_count) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    const size_t idx_bytes = query_count * sizeof(uint64_t);
    const size_t total_words = query_count * levels * V7_DIGEST_WORDS;
    const size_t out_bytes = total_words * sizeof(uint64_t);
    uint64_t* d_indices = nullptr;
    uint64_t* d_gathered = nullptr;
    status = v7_malloc(reinterpret_cast<void**>(&d_indices), idx_bytes);
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&d_gathered), out_bytes);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(d_indices, indices, idx_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        v7_gather_merkle_siblings_batch_kernel<<<v7_blocks_for(total_words),
                                                 V7_THREADS, 0,
                                                 cudaStreamPerThread>>>(
            d_gathered, tree->digests, tree->row_count, d_indices, query_count,
            levels);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(siblings, d_gathered, out_bytes,
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    const cudaError_t f1 = v7_free(d_gathered);
    const cudaError_t f2 = v7_free(d_indices);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = f1;
    if (status == cudaSuccess) status = f2;
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_mixed_merkle_copy_upper(
    int device_id, const void* handle, size_t drop_levels,
    uint64_t* host_digests) {
    if (!handle || !host_digests) return static_cast<int>(cudaErrorInvalidValue);
    const auto* tree = static_cast<const ResidentV7MixedMerkleTree*>(handle);
    const size_t levels = v7_strict_log2(tree->row_count);
    if (drop_levels > levels) return static_cast<int>(cudaErrorInvalidValue);
    const size_t start_count = tree->row_count >> drop_levels;
    const size_t start_word_offset =
        (2 * tree->row_count - 2 * start_count) * V7_DIGEST_WORDS;
    const size_t copy_digests = 2 * start_count - 1;
    cudaError_t status = cudaSetDevice(device_id);
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(host_digests, tree->digests + start_word_offset,
                                 copy_digests * V7_DIGEST_BYTES,
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_mixed_merkle_destroy(int device_id,
                                                        void* handle) {
    if (!handle) return static_cast<int>(cudaSuccess);
    const cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    delete static_cast<ResidentV7MixedMerkleTree*>(handle);
    return static_cast<int>(cudaGetLastError());
}

// ============================================================================
// Fp^5 Reduced Opening & FRI Workspace C-ABI Exports
// ============================================================================

extern "C" int multi_stark_cuda_v7_reduced_create(int device_id, void** handle,
                                                  size_t height) {
    if (!handle || !v7_is_power_of_two(height) ||
        !v7_product_fits(height, sizeof(Ext5))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* r = new (std::nothrow) ResidentV7ReducedOpening;
    if (!r) return static_cast<int>(cudaErrorMemoryAllocation);
    r->height = height;
    status = v7_malloc(reinterpret_cast<void**>(&r->values), height * sizeof(Ext5));
    if (status == cudaSuccess) {
        status = cudaMemsetAsync(r->values, 0, height * sizeof(Ext5),
                                 cudaStreamPerThread);
    }
    if (status != cudaSuccess) {
        delete r;
        return static_cast<int>(status);
    }
    *handle = r;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_v7_reduced_add_host(int device_id, void* handle,
                                                    const uint64_t* values,
                                                    size_t height) {
    if (!handle || !values) return static_cast<int>(cudaErrorInvalidValue);
    auto* r = static_cast<ResidentV7ReducedOpening*>(handle);
    if (height != r->height) return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    const size_t bytes = height * sizeof(Ext5);
    if (r->scratch_elems < height) {
        if (r->scratch) {
            status = v7_free(r->scratch);
            r->scratch = nullptr;
            r->scratch_elems = 0;
        }
        if (status == cudaSuccess) {
            status = v7_malloc(reinterpret_cast<void**>(&r->scratch), bytes);
            if (status == cudaSuccess) r->scratch_elems = height;
        }
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(r->scratch, values, bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        v7_add_scaled_ext5_kernel<<<v7_blocks_for(height), V7_THREADS, 0,
                                    cudaStreamPerThread>>>(
            r->values, r->scratch, height, ext5_one());
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_reduced_copy(int device_id,
                                                const void* handle,
                                                uint64_t* output) {
    if (!handle || !output) return static_cast<int>(cudaErrorInvalidValue);
    const auto* r = static_cast<const ResidentV7ReducedOpening*>(handle);
    cudaError_t status = cudaSetDevice(device_id);
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(output, r->values, r->height * sizeof(Ext5),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_reduced_into_lde(int device_id,
                                                    void** output_lde_handle,
                                                    void* reduced_handle) {
    if (!output_lde_handle || !reduced_handle) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_lde_handle = nullptr;
    auto* r = static_cast<ResidentV7ReducedOpening*>(reduced_handle);
    if (!r->values || r->height == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const int rc = multi_stark_cuda_lde_wrap_device_buffer(
        device_id, output_lde_handle, reinterpret_cast<uint64_t*>(r->values),
        r->height, 5);
    if (rc == 0) {
        r->values = nullptr;
    }
    return rc;
}

extern "C" int multi_stark_cuda_v7_reduced_destroy(int device_id,
                                                   void* handle) {
    if (!handle) return static_cast<int>(cudaSuccess);
    const cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    delete static_cast<ResidentV7ReducedOpening*>(handle);
    return static_cast<int>(cudaGetLastError());
}

extern "C" int multi_stark_cuda_v7_fri_workspace_create(
    int device_id, void** handle, const uint64_t* points, const size_t* counts,
    size_t point_count, const uint64_t* coset, size_t coset_count) {
    if (!handle || !points || !counts || point_count == 0 || !coset ||
        coset_count == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    size_t inv_count = 0;
    size_t max_count = 0;
    for (size_t i = 0; i < point_count; ++i) {
        if (counts[i] == 0 || counts[i] > coset_count ||
            inv_count > SIZE_MAX - counts[i]) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        inv_count += counts[i];
        if (counts[i] > max_count) max_count = counts[i];
    }
    if (!v7_product_fits(inv_count, sizeof(Ext5)) ||
        !v7_product_fits(coset_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = new (std::nothrow) ResidentV7FriWorkspace;
    if (!w) return static_cast<int>(cudaErrorMemoryAllocation);
    w->inv_count = inv_count;
    w->coset_count = coset_count;

    uint64_t* norms = nullptr;
    uint64_t* inverses = nullptr;
    status = v7_malloc(reinterpret_cast<void**>(&w->inv_denoms),
                       inv_count * sizeof(Ext5));
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&w->coset),
                           coset_count * sizeof(uint64_t));
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(w->coset, coset, coset_count * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&norms),
                           max_count * sizeof(uint64_t));
    }
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&inverses),
                           max_count * sizeof(uint64_t));
    }

    size_t offset = 0;
    for (size_t i = 0; status == cudaSuccess && i < point_count; ++i) {
        const Ext5 pt = ext5_load(points + 5 * i);
        v7_denominator_norms_kernel<<<v7_blocks_for(counts[i]), V7_THREADS, 0,
                                      cudaStreamPerThread>>>(
            norms, w->coset, counts[i], pt);
        status = cudaGetLastError();
        if (status == cudaSuccess) {
            status = v7_batch_inverse_norms(inverses, norms, counts[i]);
        }
        if (status == cudaSuccess) {
            v7_finish_inverse_denominators_kernel<<<v7_blocks_for(counts[i]),
                                                    V7_THREADS, 0,
                                                    cudaStreamPerThread>>>(
                w->inv_denoms + offset, inverses, w->coset, counts[i], pt);
            status = cudaGetLastError();
        }
        offset += counts[i];
    }

    const cudaError_t f1 = v7_free(inverses);
    const cudaError_t f2 = v7_free(norms);
    if (status == cudaSuccess) status = f1;
    if (status == cudaSuccess) status = f2;
    if (status != cudaSuccess) {
        delete w;
        return static_cast<int>(status);
    }
    *handle = w;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_v7_fri_interpolate_batch(
    int device_id, void* handle, uint64_t* output, size_t output_count,
    const V7InterpolationTask* tasks, size_t task_count) {
    if (!handle || !output || output_count == 0 || !tasks || task_count == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    if (w->output_capacity < output_count) {
        if (w->output) {
            status = v7_free(w->output);
            w->output = nullptr;
            w->output_capacity = 0;
        }
        if (status == cudaSuccess) {
            status = v7_malloc(reinterpret_cast<void**>(&w->output),
                               output_count * sizeof(Ext5));
            if (status == cudaSuccess) w->output_capacity = output_count;
        }
    }
    for (size_t i = 0; status == cudaSuccess && i < task_count; ++i) {
        const auto& t = tasks[i];
        const uint64_t* lde_ptr = nullptr;
        size_t lde_h = 0, lde_w = 0;
        if (!t.lde ||
            multi_stark_cuda_lde_inspect(t.lde, &lde_ptr, &lde_h, &lde_w) != 0 ||
            !lde_ptr || t.height == 0 || t.height > lde_h ||
            t.height > w->coset_count || t.inv_offset > w->inv_count ||
            t.height > w->inv_count - t.inv_offset ||
            t.output_offset > output_count ||
            lde_w > output_count - t.output_offset) {
            status = cudaErrorInvalidValue;
            break;
        }
        const Ext5 scale = ext5_load(t.scale);
        v7_interpolate_lde_columns_kernel<<<static_cast<unsigned int>(lde_w),
                                            V7_THREADS,
                                            V7_THREADS * sizeof(Ext5),
                                            cudaStreamPerThread>>>(
            w->output + t.output_offset, lde_ptr, lde_w, t.height,
            w->inv_denoms + t.inv_offset, w->coset, scale);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(output, w->output, output_count * sizeof(Ext5),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_fri_reduce_batch(
    int device_id, void* handle, const V7ReductionTask* tasks,
    size_t task_count, const uint64_t* col_weights, size_t weight_count) {
    if (!handle || !tasks || task_count == 0 || !col_weights ||
        weight_count == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    status = v7_ensure_weights(w, col_weights, weight_count);
    for (size_t i = 0; status == cudaSuccess && i < task_count; ++i) {
        const auto& t = tasks[i];
        auto* r = static_cast<ResidentV7ReducedOpening*>(t.reduced);
        const uint64_t* lde_ptr = nullptr;
        size_t lde_h = 0, lde_w = 0;
        if (!r || !t.lde ||
            multi_stark_cuda_lde_inspect(t.lde, &lde_ptr, &lde_h, &lde_w) != 0 ||
            !lde_ptr || t.row_start > r->height ||
            t.height > r->height - t.row_start || t.height > lde_h ||
            t.inv_offset > w->inv_count ||
            t.row_start + t.height > w->inv_count - t.inv_offset ||
            lde_w > weight_count) {
            status = cudaErrorInvalidValue;
            break;
        }
        v7_accumulate_reduced_opening_kernel<<<v7_blocks_for(t.height),
                                               V7_THREADS, 0,
                                               cudaStreamPerThread>>>(
            r->values + t.row_start, lde_ptr, lde_w, t.height,
            w->inv_denoms + t.inv_offset + t.row_start, w->col_weights,
            ext5_load(t.y), ext5_load(t.offset));
        status = cudaGetLastError();
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_fri_chunk_interp_begin(int device_id,
                                                          void* handle,
                                                          size_t output_count) {
    if (!handle || output_count == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    if (w->output_capacity < output_count) {
        if (w->output) {
            status = v7_free(w->output);
            w->output = nullptr;
            w->output_capacity = 0;
        }
        if (status == cudaSuccess) {
            status = v7_malloc(reinterpret_cast<void**>(&w->output),
                               output_count * sizeof(Ext5));
            if (status == cudaSuccess) w->output_capacity = output_count;
        }
    }
    if (status == cudaSuccess) {
        status = cudaMemsetAsync(w->output, 0, output_count * sizeof(Ext5),
                                 cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_fri_chunk_interp_add(
    int device_id, void* handle, const uint64_t* host_chunk, size_t width,
    size_t row_start, size_t row_count, const size_t* inv_offsets,
    size_t num_points) {
    if (!handle || !host_chunk || !inv_offsets || width == 0 || row_count == 0 ||
        num_points == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    if (row_start + row_count > w->coset_count ||
        num_points * width > w->output_capacity) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t p = 0; p < num_points; ++p) {
        if (inv_offsets[p] > w->inv_count ||
            row_start + row_count > w->inv_count - inv_offsets[p]) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    const size_t elements = row_count * width;
    status = v7_ensure_chunk_buf(w, elements);
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(w->chunk_buf, host_chunk,
                                 elements * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    const size_t row_tiles = (row_count + V7_INTERP_ROWS - 1) / V7_INTERP_ROWS;
    const size_t col_tiles = (width + V7_INTERP_COLUMNS - 1) / V7_INTERP_COLUMNS;
    const size_t partial_needed = row_tiles * width * (num_points >= 2 ? 2 : 1);
    if (status == cudaSuccess) {
        status = v7_ensure_partials(w, partial_needed);
    }
    const dim3 grid(static_cast<unsigned int>(row_tiles),
                    static_cast<unsigned int>(col_tiles));
    const dim3 block(V7_INTERP_COLUMNS, V7_INTERP_LANES);
    for (size_t p = 0; status == cudaSuccess && p < num_points;) {
        const bool pair = (p + 1 < num_points);
        Ext5* p0 = w->partials;
        Ext5* p1 = pair ? (w->partials + row_tiles * width) : nullptr;
        v7_interpolate_chunk_tile_kernel<<<grid, block, 0, cudaStreamPerThread>>>(
            w->chunk_buf, w->coset, w->inv_denoms + inv_offsets[p],
            pair ? (w->inv_denoms + inv_offsets[p + 1]) : nullptr, p0, p1,
            width, row_start, row_count);
        status = cudaGetLastError();
        if (status == cudaSuccess) {
            v7_accumulate_chunk_interp_partials_kernel<<<
                static_cast<unsigned int>(width), V7_THREADS,
                V7_THREADS * sizeof(Ext5), cudaStreamPerThread>>>(
                w->output + p * width, p0, row_tiles, width);
            status = cudaGetLastError();
        }
        if (status == cudaSuccess && pair) {
            v7_accumulate_chunk_interp_partials_kernel<<<
                static_cast<unsigned int>(width), V7_THREADS,
                V7_THREADS * sizeof(Ext5), cudaStreamPerThread>>>(
                w->output + (p + 1) * width, p1, row_tiles, width);
            status = cudaGetLastError();
        }
        p += pair ? 2 : 1;
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_fri_chunk_interp_finish(
    int device_id, void* handle, uint64_t* host_out, size_t width,
    const uint64_t* scales, size_t num_points) {
    if (!handle || !host_out || !scales || width == 0 || num_points == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    if (num_points * width > w->output_capacity) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t p = 0; status == cudaSuccess && p < num_points; ++p) {
        v7_scale_chunk_interp_outputs_kernel<<<v7_blocks_for(width), V7_THREADS,
                                               0, cudaStreamPerThread>>>(
            w->output + p * width, width, ext5_load(scales + 5 * p));
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(host_out, w->output,
                                 num_points * width * sizeof(Ext5),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_fri_reduce_chunk(
    int device_id, void* handle, void* reduced_handle,
    const uint64_t* host_chunk, size_t width, size_t row_start,
    size_t row_count, const size_t* inv_offsets, const uint64_t* reduced_ys,
    const uint64_t* open_weights, size_t num_points,
    const uint64_t* col_weights, size_t weight_count, bool upload_weights) {
    if (!handle || !reduced_handle || !host_chunk || !inv_offsets ||
        !reduced_ys || !open_weights || width == 0 || row_count == 0 ||
        num_points == 0 ||
        (upload_weights && (!col_weights || weight_count < width))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    auto* r = static_cast<ResidentV7ReducedOpening*>(reduced_handle);
    if (row_start + row_count > r->height ||
        (!upload_weights && w->weights_capacity < width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t p = 0; p < num_points; ++p) {
        if (inv_offsets[p] > w->inv_count ||
            row_start + row_count > w->inv_count - inv_offsets[p]) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    if (upload_weights) {
        status = v7_ensure_weights(w, col_weights, weight_count);
    }
    const size_t elements = row_count * width;
    if (status == cudaSuccess) status = v7_ensure_chunk_buf(w, elements);
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(w->chunk_buf, host_chunk,
                                 elements * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    for (size_t p = 0; status == cudaSuccess && p < num_points;) {
        const bool pair = (p + 1 < num_points);
        const Ext5 y0 = ext5_load(reduced_ys + 5 * p);
        const Ext5 off0 = ext5_load(open_weights + 5 * p);
        const Ext5 y1 = pair ? ext5_load(reduced_ys + 5 * (p + 1)) : ext5_zero();
        const Ext5 off1 = pair ? ext5_load(open_weights + 5 * (p + 1)) : ext5_zero();
        v7_accumulate_reduced_opening_chunk_kernel<<<v7_blocks_for(row_count),
                                                     V7_THREADS, 0,
                                                     cudaStreamPerThread>>>(
            r->values, w->chunk_buf, width, w->inv_denoms, w->col_weights,
            row_start, row_count, inv_offsets[p], y0, off0, pair,
            pair ? inv_offsets[p + 1] : 0, y1, off1);
        status = cudaGetLastError();
        p += pair ? 2 : 1;
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_fri_workspace_destroy(int device_id,
                                                         void* handle) {
    if (!handle) return static_cast<int>(cudaSuccess);
    const cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    delete static_cast<ResidentV7FriWorkspace*>(handle);
    return static_cast<int>(cudaGetLastError());
}

extern "C" int multi_stark_cuda_v7_fri_fold_resident(
    int device_id, void** output_lde_handle, const void* input_lde_handle,
    const void* next_reduced_handle, const uint64_t* betas, size_t log_arity,
    const uint64_t* beta_power, uint64_t g_inv) {
    if (!output_lde_handle || !input_lde_handle || !betas || !beta_power ||
        log_arity == 0 || log_arity >= sizeof(size_t) * 8) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_lde_handle = nullptr;
    const uint64_t* in_ptr = nullptr;
    size_t in_height = 0, in_width = 0;
    if (multi_stark_cuda_lde_inspect(input_lde_handle, &in_ptr, &in_height,
                                     &in_width) != 0 ||
        !in_ptr || in_width != 5 || !v7_is_power_of_two(in_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t arity = size_t(1) << log_arity;
    if (in_height < arity) return static_cast<int>(cudaErrorInvalidValue);
    const size_t final_height = in_height >> log_arity;
    const auto* next =
        static_cast<const ResidentV7ReducedOpening*>(next_reduced_handle);
    if (next && next->height != final_height) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    Ext5* out_buf = nullptr;
    Ext5* scratch_a = nullptr;
    Ext5* scratch_b = nullptr;
    uint64_t* powers_a = nullptr;
    uint64_t* powers_b = nullptr;
    const size_t first_half = in_height >> 1;

    status = v7_malloc(reinterpret_cast<void**>(&out_buf),
                       final_height * sizeof(Ext5));
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&powers_a),
                           first_half * sizeof(uint64_t));
    }
    if (status == cudaSuccess && log_arity >= 2) {
        status = v7_malloc(reinterpret_cast<void**>(&scratch_a),
                           first_half * sizeof(Ext5));
        if (status == cudaSuccess) {
            status = v7_malloc(reinterpret_cast<void**>(&powers_b),
                               (first_half >> 1) * sizeof(uint64_t));
        }
    }
    if (status == cudaSuccess && log_arity >= 3) {
        status = v7_malloc(reinterpret_cast<void**>(&scratch_b),
                           (first_half >> 1) * sizeof(Ext5));
    }

    const Ext5* src = reinterpret_cast<const Ext5*>(in_ptr);
    const uint64_t* cur_powers = powers_a;
    size_t half_height = first_half;
    for (size_t step = 0; status == cudaSuccess && step < log_arity; ++step) {
        if (step == 0) {
            v7_init_fri_powers_kernel<<<v7_blocks_for(half_height), V7_THREADS,
                                        0, cudaStreamPerThread>>>(
                powers_a, half_height, g_inv);
            status = cudaGetLastError();
            cur_powers = powers_a;
        } else {
            uint64_t* next_powers = (step & 1U) ? powers_b : powers_a;
            v7_halve_fri_powers_kernel<<<v7_blocks_for(half_height), V7_THREADS,
                                         0, cudaStreamPerThread>>>(
                next_powers, cur_powers, half_height);
            status = cudaGetLastError();
            cur_powers = next_powers;
        }
        Ext5* dst = (step + 1 == log_arity)
                        ? out_buf
                        : ((step & 1U) == 0 ? scratch_a : scratch_b);
        if (status == cudaSuccess) {
            v7_fold_fri_ext5_kernel<<<v7_blocks_for(half_height), V7_THREADS, 0,
                                      cudaStreamPerThread>>>(
                dst, src, cur_powers, half_height, ext5_load(betas + 5 * step));
            status = cudaGetLastError();
        }
        src = dst;
        half_height >>= 1;
    }

    if (status == cudaSuccess && next != nullptr) {
        v7_add_scaled_ext5_kernel<<<v7_blocks_for(final_height), V7_THREADS, 0,
                                    cudaStreamPerThread>>>(
            out_buf, next->values, final_height, ext5_load(beta_power));
        status = cudaGetLastError();
    }

    if (status == cudaSuccess) {
        const int wrap_rc = multi_stark_cuda_lde_wrap_device_buffer(
            device_id, output_lde_handle, reinterpret_cast<uint64_t*>(out_buf),
            final_height, 5);
        if (wrap_rc == 0) {
            out_buf = nullptr;
        } else {
            status = static_cast<cudaError_t>(wrap_rc);
        }
    }

    (void)v7_free(scratch_b);
    (void)v7_free(powers_b);
    (void)v7_free(scratch_a);
    (void)v7_free(powers_a);
    (void)v7_free(out_buf);
    return static_cast<int>(status);
}

// ============================================================================
// Fp^5 Quotient Evaluation & BLAKE2b-512 Grinding C-ABI Exports
// ============================================================================

extern "C" int multi_stark_cuda_v7_quotient_values(
    int device_id, uint64_t* output, const void* nodes, size_t node_count,
    size_t slot_count, const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size,
    const void* preprocessed_handle, const void* main_handle,
    const void* stage2_handle, const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta, size_t quotient_size,
    size_t next_step) {
    if (!output || !nodes || node_count == 0 ||
        (root_count > 0 && !roots) || (lookup_count > 0 && !lookups) ||
        (lookup_arg_count > 0 && !lookup_args) || group_size == 0 ||
        !main_handle || !stage2_handle || !publics || public_count < 10 ||
        !alpha || constraint_count == 0 || !delta ||
        !v7_is_power_of_two(quotient_size) || !v7_is_power_of_two(next_step) ||
        next_step > quotient_size) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    const uint64_t *prep_ptr = nullptr, *main_ptr = nullptr, *s2_ptr = nullptr;
    size_t prep_h = 0, prep_w = 0, main_h = 0, main_w = 0, s2_h = 0, s2_w = 0;
    if (preprocessed_handle != nullptr) {
        if (multi_stark_cuda_lde_inspect(preprocessed_handle, &prep_ptr, &prep_h,
                                         &prep_w) != 0 ||
            !prep_ptr || prep_h < quotient_size) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    if (multi_stark_cuda_lde_inspect(main_handle, &main_ptr, &main_h, &main_w) != 0 ||
        !main_ptr || main_h < quotient_size ||
        multi_stark_cuda_lde_inspect(stage2_handle, &s2_ptr, &s2_h, &s2_w) != 0 ||
        !s2_ptr || s2_h < quotient_size) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    V7ConstraintNode* d_nodes = nullptr;
    V7QuotientRoot* d_roots = nullptr;
    V7QuotientLookup* d_lookups = nullptr;
    uint32_t* d_args = nullptr;
    uint64_t* d_publics = nullptr;
    uint64_t* d_selectors = nullptr;
    uint64_t* d_alpha = nullptr;
    Ext5* d_output = nullptr;
    uint64_t* d_scratch = nullptr;

    status = v7_malloc(reinterpret_cast<void**>(&d_nodes),
                       node_count * sizeof(V7ConstraintNode));
    if (status == cudaSuccess && root_count > 0)
        status = v7_malloc(reinterpret_cast<void**>(&d_roots),
                           root_count * sizeof(V7QuotientRoot));
    if (status == cudaSuccess && lookup_count > 0)
        status = v7_malloc(reinterpret_cast<void**>(&d_lookups),
                           lookup_count * sizeof(V7QuotientLookup));
    if (status == cudaSuccess && lookup_arg_count > 0)
        status = v7_malloc(reinterpret_cast<void**>(&d_args),
                           lookup_arg_count * sizeof(uint32_t));
    if (status == cudaSuccess)
        status = v7_malloc(reinterpret_cast<void**>(&d_publics),
                           public_count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = v7_malloc(reinterpret_cast<void**>(&d_selectors),
                           4 * quotient_size * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = v7_malloc(reinterpret_cast<void**>(&d_alpha),
                           5 * constraint_count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = v7_malloc(reinterpret_cast<void**>(&d_output),
                           quotient_size * sizeof(Ext5));

    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_nodes, nodes,
                                 node_count * sizeof(V7ConstraintNode),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess && root_count > 0)
        status = cudaMemcpyAsync(d_roots, roots,
                                 root_count * sizeof(V7QuotientRoot),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess && lookup_count > 0)
        status = cudaMemcpyAsync(d_lookups, lookups,
                                 lookup_count * sizeof(V7QuotientLookup),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess && lookup_arg_count > 0)
        status = cudaMemcpyAsync(d_args, lookup_args,
                                 lookup_arg_count * sizeof(uint32_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_publics, publics,
                                 public_count * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_alpha, alpha,
                                 5 * constraint_count * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = v7_generate_coset_selectors(
            d_selectors, quotient_size, next_step, coset_shift, coset_generator,
            trace_last, vanishing_start, vanishing_step);
    }

    if (status == cudaSuccess) {
        const Ext5 delta_val = ext5_load(delta);
        constexpr size_t TILE = 128;
        const size_t eff_slots = slot_count == 0 ? 1 : slot_count;
        const size_t smem_bytes = eff_slots * TILE * sizeof(uint64_t);
        if (smem_bytes <= 32768) {
            const size_t blocks = std::min((quotient_size + TILE - 1) / TILE,
                                           static_cast<size_t>(V7_MAX_BLOCKS));
            v7_evaluate_quotient_ext5_kernel<false>
                <<<static_cast<unsigned int>(blocks), static_cast<unsigned int>(TILE),
                   smem_bytes, cudaStreamPerThread>>>(
                    d_output, d_nodes, node_count, eff_slots, d_roots, root_count,
                    d_lookups, lookup_count, d_args, group_size, prep_ptr, prep_w,
                    main_ptr, main_w, s2_ptr, s2_w, d_publics, d_selectors, d_alpha,
                    constraint_count, delta_val, quotient_size, next_step, nullptr);
            status = cudaGetLastError();
        } else {
            const size_t blocks =
                std::min((quotient_size + TILE - 1) / TILE, size_t(256));
            status = v7_malloc(reinterpret_cast<void**>(&d_scratch),
                               blocks * eff_slots * TILE * sizeof(uint64_t));
            if (status == cudaSuccess) {
                v7_evaluate_quotient_ext5_kernel<true>
                    <<<static_cast<unsigned int>(blocks),
                       static_cast<unsigned int>(TILE), 0, cudaStreamPerThread>>>(
                        d_output, d_nodes, node_count, eff_slots, d_roots,
                        root_count, d_lookups, lookup_count, d_args, group_size,
                        prep_ptr, prep_w, main_ptr, main_w, s2_ptr, s2_w,
                        d_publics, d_selectors, d_alpha, constraint_count,
                        delta_val, quotient_size, next_step, d_scratch);
                status = cudaGetLastError();
            }
        }
    }

    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(output, d_output, quotient_size * sizeof(Ext5),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    (void)v7_free(d_scratch);
    (void)v7_free(d_output);
    (void)v7_free(d_alpha);
    (void)v7_free(d_selectors);
    (void)v7_free(d_publics);
    (void)v7_free(d_args);
    (void)v7_free(d_lookups);
    (void)v7_free(d_roots);
    (void)v7_free(d_nodes);
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_blake2b_grind(
    int device_id, const uint64_t* absorb_mid_h,
    const uint64_t* absorb_tail_words, uint32_t absorb_tail_len,
    uint64_t absorb_t_lo, uint64_t absorb_t_hi, uint32_t squeeze_domain_id,
    uint64_t next_round_id, uint64_t base, uint64_t count, uint64_t mask,
    uint64_t* found_witness) {
    static_assert(sizeof(unsigned long long) == sizeof(uint64_t),
                  "BLAKE2b grind requires 64-bit unsigned long long");
    if (!absorb_mid_h || !absorb_tail_words || !found_witness ||
        absorb_tail_len >= 128U || !v7_valid_domain(squeeze_domain_id)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *found_witness = UINT64_MAX;
    if (count == 0ULL) return static_cast<int>(cudaSuccess);

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    V7GrindPrefix prefix{};
    for (unsigned int i = 0; i < 8; ++i) prefix.mid_h[i] = absorb_mid_h[i];
    for (unsigned int i = 0; i < 16; ++i) prefix.tail_words[i] = absorb_tail_words[i];
    prefix.tail_len = absorb_tail_len;
    prefix.t_lo = absorb_t_lo;
    prefix.t_hi = absorb_t_hi;
    prefix.squeeze_init = blake2b512_make_domain_state(squeeze_domain_id);
    prefix.next_round_id = next_round_id;

    unsigned long long* d_min = nullptr;
    status = v7_malloc(reinterpret_cast<void**>(&d_min), sizeof(unsigned long long));
    if (status == cudaSuccess) {
        const unsigned long long init_min = UINT64_MAX;
        status = cudaMemcpyAsync(d_min, &init_min, sizeof(unsigned long long),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const uint64_t blocks_needed = (count + V7_THREADS - 1ULL) / V7_THREADS;
        const unsigned int grid = static_cast<unsigned int>(
            blocks_needed > V7_MAX_BLOCKS ? V7_MAX_BLOCKS : blocks_needed);
        v7_blake2b_grind_kernel<<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(
            prefix, base, count, mask, d_min);
        status = cudaGetLastError();
    }
    unsigned long long host_min = UINT64_MAX;
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(&host_min, d_min, sizeof(unsigned long long),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    const cudaError_t freed = v7_free(d_min);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = freed;
    if (status == cudaSuccess) status = synced;
    if (status == cudaSuccess) {
        *found_witness = static_cast<uint64_t>(host_min);
    }
    return static_cast<int>(status);
}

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
#include <vector>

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
constexpr unsigned int V7_REG32_THREADS = 128;
constexpr unsigned int V7_REG32_WARPS = V7_REG32_THREADS / 32U;
constexpr unsigned int V7_MAX_BLOCKS = 65535;
// Rows with <= 16 Goldilocks elements (128 bytes) use 1 thread/row directly;
// wider rows use 32-rows-per-warp coalesced SMEM-transpose -> 1-thread/row
// register-resident BLAKE2b-512 (0 SHFL.SYNC, PRMT / __funnelshift_l rotates).
constexpr size_t V7_SHORT_ROW_WORD_LIMIT = 16;
constexpr size_t V7_INLINE_MAX_VIEWS = 16;
// Bounded host-matrix upload window when hashing host-backed height groups
// (keeps transient VRAM bounded under `DeviceMemoryReservation`).
constexpr size_t V7_HOST_WINDOW_BYTES = size_t(32) << 20;

// Shared-memory-safe tile parameters for Ext5 (40 bytes/elem):
//   2 * (8 * 32 * 40) + 2 * (256 * 40) = 40,960 B <= 48 KiB static smem limit.
constexpr unsigned int V7_INTERP_COLUMNS = 32;
constexpr unsigned int V7_INTERP_LANES = 8;
constexpr size_t V7_INTERP_ROWS = 256;
// 1-point chunk interpolation tile (witness_pins / odd-point FRI tail):
//   8 * 32 * 40 + 512 * 40 = 30,720 B <= 32 KiB SMEM (higher occupancy + 2x fewer tiles).
constexpr size_t V7_INTERP_ROWS_1PT = 512;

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

inline unsigned int v7_warp8_blocks_for(size_t items) {
    if (items == 0) {
        return 0U;
    }
    const size_t items_per_block = static_cast<size_t>(V7_WARPS_PER_BLOCK) * 8U;
    const size_t required = (items + items_per_block - 1U) / items_per_block;
    return static_cast<unsigned int>(required < V7_MAX_BLOCKS ? required : V7_MAX_BLOCKS);
}

inline unsigned int v7_reg32_blocks_for(size_t items) {
    if (items == 0) {
        return 0U;
    }
    const size_t items_per_block = static_cast<size_t>(V7_REG32_WARPS) * 32U;
    const size_t required = (items + items_per_block - 1U) / items_per_block;
    return static_cast<unsigned int>(required < V7_MAX_BLOCKS ? required : V7_MAX_BLOCKS);
}

// Per-device non-blocking secondary CUDA stream for overlapping BLAKE2b-512
// Merkle leaf hashing with sppark NTT on `cudaStreamPerThread`.
constexpr int V7_MAX_DEVICES = 64;
cudaStream_t v7_hash_streams[V7_MAX_DEVICES] = {};
volatile int v7_hash_stream_lock = 0;

cudaError_t v7_get_hash_stream(int device_id, cudaStream_t* out) {
    if (device_id < 0 || device_id >= V7_MAX_DEVICES) {
        *out = cudaStreamPerThread;
        return cudaSuccess;
    }
    while (__sync_lock_test_and_set(&v7_hash_stream_lock, 1)) {}
    cudaError_t status = cudaSuccess;
    if (v7_hash_streams[device_id] == nullptr) {
        status = cudaStreamCreateWithFlags(&v7_hash_streams[device_id],
                                           cudaStreamNonBlocking);
    }
    *out = (status == cudaSuccess && v7_hash_streams[device_id] != nullptr)
               ? v7_hash_streams[device_id]
               : cudaStreamPerThread;
    __sync_lock_release(&v7_hash_stream_lock);
    return status;
}

// Per-device reusable 32 MiB pinned host staging buffer for fast PCIe Gen5 D2H
// transfers when copying upper Merkle layers into pageable buffers.
constexpr size_t V7_PINNED_STAGE_BYTES = size_t(32) << 20;
void* v7_pinned_stage[V7_MAX_DEVICES] = {};
volatile int v7_pinned_stage_lock = 0;

struct V7MatrixView {
    const uint64_t* values;
    size_t width;
    size_t stride;
    bool col_major = false;
};

struct V7InlineViews {
    V7MatrixView views[V7_INLINE_MAX_VIEWS];
    size_t count;
    __device__ __forceinline__ V7MatrixView get(size_t i) const { return views[i]; }
};

struct V7PtrViews {
    const V7MatrixView* views;
    size_t count;
    __device__ __forceinline__ V7MatrixView get(size_t i) const { return views[i]; }
};

struct ResidentV7DeviceDigestBuf {
    int device_id = -1;
    uint64_t* digests = nullptr;
    size_t row_count = 0;
    size_t capacity_rows = 0;

    ~ResidentV7DeviceDigestBuf() {
        if (digests != nullptr) {
            (void)v7_free(digests);
        }
    }
};

struct V7AsyncHashJob {
    int device_id = -1;
    cudaEvent_t done_event = nullptr;
    V7MatrixView* dev_views = nullptr;
};

constexpr size_t V7_SHIFTED_EVAL_ROWS = 4096;

struct V7ShiftedEvalBlockDesc {
    const uint64_t* values;
    const Ext5* u0_pows;
    const Ext5* u1_pows;
    Ext5* partial0;
    Ext5* partial1;
    size_t width;
    size_t col_stride;
    size_t column_begin;
    size_t row_begin;
    size_t row_end;
    bool has_p1;
};

__device__ __forceinline__ Ext5 v7_ext5_pow(Ext5 base, uint64_t exp) {
    Ext5 acc = ext5_one();
    while (exp != 0ULL) {
        if ((exp & 1ULL) != 0ULL) {
            acc = ext5_mul(acc, base);
        }
        base = ext5_square(base);
        exp >>= 1;
    }
    return acc;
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

struct V7ConstraintLookup {
    uint32_t multiplicity;
    uint32_t arg_start;
    uint32_t arg_count;
    uint32_t emit_after;
    uint32_t output;
};
static_assert(sizeof(V7ConstraintLookup) == 20, "V7ConstraintLookup ABI size");

struct V7InterpolationBlockDesc {
    const uint64_t* values;
    const uint64_t* coset;
    const Ext5* inv0;
    const Ext5* inv1;
    Ext5* partial0;
    Ext5* partial1;
    size_t width;
    size_t column_begin;
    size_t row_begin;
    size_t row_end;
};

struct V7InterpolationFinishDesc {
    Ext5* output;
    const Ext5* partials;
    size_t partial_rows;
    size_t width;
    size_t column;
    Ext5 scale;
};

constexpr uint32_t V7_MAX_FUSED_REDUCE_PTS = 4U;

struct V7ReduceMatrixDesc {
    const uint64_t* values;
    size_t width;
    uint32_t pt_mask;
    Ext5 offsets[V7_MAX_FUSED_REDUCE_PTS];
};

struct V7ReduceGroupPts {
    size_t inv_offsets[V7_MAX_FUSED_REDUCE_PTS];
    Ext5 const_y_sum[V7_MAX_FUSED_REDUCE_PTS];
};

// ============================================================================
// Resident device handles
// ============================================================================

struct ResidentV7MixedMerkleTree {
    // Packed layers of 64-byte (`8 x u64`) digests:
    //   layer 0 (leaves): `row_count` digests at word offset 0
    //   layer L: `count = row_count >> L` digests at word offset `(2*row_count - 2*count) * 8`
    //   root (layer log2(row_count)): 1 digest at word offset `(2*row_count - 2) * 8`
    // Total allocation: `2 * row_count * 8` uint64_t words (`128 * row_count` bytes).
    int device_id = -1;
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

struct V7CosetCacheEntry {
    int device = -1;
    size_t count = 0;
    uint64_t key0 = 0;
    uint64_t key1 = 0;
    uint64_t key_last = 0;
    bool is_bitrev = false;
    uint64_t* values = nullptr;
    V7CosetCacheEntry* next = nullptr;
};

V7CosetCacheEntry* v7_coset_cache = nullptr;
volatile int v7_coset_cache_lock = 0;

// Persistent device-side cache of FRI / pinning coset arrays (matching v6's
// `cached_device_constants` so 512 MiB bit-reversed cosets are uploaded once
// per process instead of re-copied H2D on every trace shard).
cudaError_t v7_cached_coset_device(int device, const uint64_t* host,
                                   size_t count, const uint64_t** output) {
    const uint64_t key0 = host[0];
    const uint64_t key1 = count > 1 ? host[1] : 0ULL;
    const uint64_t key_last = host[count - 1];
    // Standard bit-reversed coset `GENERATOR * <g>` satisfies:
    //   coset[0] = 7, coset[1] = -7 (mod p), and every smaller power-of-two
    //   bit-reversed coset is an exact prefix of every larger one.
    const bool is_bitrev =
        (count >= 2) && ((count & (count - 1)) == 0) && (key0 == 7ULL) &&
        (key1 == (GL_P - 7ULL));

    while (__sync_lock_test_and_set(&v7_coset_cache_lock, 1)) {}
    for (auto* entry = v7_coset_cache; entry != nullptr; entry = entry->next) {
        if (entry->device != device) continue;
        if (is_bitrev && entry->is_bitrev && entry->count >= count &&
            entry->key0 == key0 && entry->key1 == key1) {
            *output = entry->values;
            __sync_lock_release(&v7_coset_cache_lock);
            return cudaSuccess;
        }
        if (entry->count == count && entry->key0 == key0 &&
            entry->key1 == key1 && entry->key_last == key_last) {
            *output = entry->values;
            __sync_lock_release(&v7_coset_cache_lock);
            return cudaSuccess;
        }
    }
    auto* entry = new (std::nothrow) V7CosetCacheEntry;
    if (!entry) {
        __sync_lock_release(&v7_coset_cache_lock);
        return cudaErrorMemoryAllocation;
    }
    entry->device = device;
    entry->count = count;
    entry->key0 = key0;
    entry->key1 = key1;
    entry->key_last = key_last;
    entry->is_bitrev = is_bitrev;
    cudaError_t status =
        cudaMalloc(reinterpret_cast<void**>(&entry->values), count * sizeof(uint64_t));
    if (status == cudaSuccess) {
        status = cudaMemcpy(entry->values, host, count * sizeof(uint64_t),
                            cudaMemcpyHostToDevice);
    }
    if (status == cudaSuccess) {
        *output = entry->values;
        entry->next = v7_coset_cache;
        v7_coset_cache = entry;
    } else {
        if (entry->values != nullptr) (void)cudaFree(entry->values);
        delete entry;
    }
    __sync_lock_release(&v7_coset_cache_lock);
    return status;
}

struct ResidentV7FriWorkspace {
    Ext5* inv_denoms = nullptr;
    const uint64_t* coset = nullptr;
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
        // `coset` is borrowed from persistent `v7_coset_cache`.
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

// Short-row leaf hashing: 1 thread per row (total_base_words <= 16), supporting
// optional streaming column panels (`is_first_panel`, `is_last_panel`, `prev_bytes`).
template <typename ViewSource>
__global__ void v7_hash_leaf_group_thread_kernel(
    uint64_t* __restrict__ out_digests, ViewSource views, size_t row_count,
    Blake2bInitState leaf_init, bool is_zk, V7ZkSaltKeyState salt_key,
    uint64_t salt_total_height, uint64_t salt_start_row, bool is_first_panel,
    bool is_last_panel, uint64_t prev_bytes) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < row_count; row += stride) {
        Blake2b512WordHasher hasher;
        if (is_first_panel) {
            hasher.init(leaf_init);
        } else {
            const uint64_t* prev = out_digests + row * V7_DIGEST_WORDS;
#pragma unroll
            for (unsigned int k = 0; k < V7_DIGEST_WORDS; ++k) {
                hasher.h[k] = prev[k];
            }
            hasher.buf_words = 0U;
            hasher.t_lo = prev_bytes;
            hasher.t_hi = 0ULL;
        }
        for (size_t m = 0; m < views.count; ++m) {
            const V7MatrixView mv = views.get(m);
            const size_t width = mv.width;
            if (mv.col_major) {
                const uint64_t* base = mv.values + row;
                const size_t cstride = mv.stride;
                for (size_t c = 0; c < width; ++c) {
                    hasher.push_word(gl_canonicalize(__ldg(base + c * cstride)));
                }
            } else {
                const uint64_t* ptr = mv.values + row * mv.stride;
                for (size_t c = 0; c < width; ++c) {
                    hasher.push_word(gl_canonicalize(__ldg(ptr + c)));
                }
            }
        }
        if (!is_last_panel) {
            // Non-final panels have `panel_words > 0 && panel_words % 16 == 0`,
            // so `buf_words == 16` and at least one subsequent word or ZK salt follows.
            hasher.t_lo += 128ULL;
            if (hasher.t_lo < 128ULL) ++hasher.t_hi;
            blake2b512_compress(hasher.h, hasher.buf, hasher.t_lo, hasher.t_hi, false);
            uint64_t* dst = out_digests + row * V7_DIGEST_WORDS;
#pragma unroll
            for (unsigned int k = 0; k < V7_DIGEST_WORDS; ++k) {
                dst[k] = hasher.h[k];
            }
        } else {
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
}

// `sm_120` register-resident wide-row leaf hashing:
//   - 32 rows per warp (1 thread/row for BLAKE2b-512 compression -> 0 SHFL.SYNC!)
//   - Coalesced 128-byte global loads (`__ldg`) into `[17]`-strided SMEM transpose
//     buffer (`4 * 32 * 17 * 8 = 17,408 B` / 128-thread block -> 0 bank conflicts!)
//   - Register-resident `blake2b512_compress` using PRMT / `__funnelshift_l`
//   - Coalesced 256-byte digest writeback + streaming column-panel support.
template <typename ViewSource>
__global__ __launch_bounds__(V7_REG32_THREADS, 3) void v7_hash_leaf_group_reg32_kernel(
    uint64_t* __restrict__ out_digests, ViewSource views, size_t row_count,
    Blake2bInitState leaf_init, bool is_zk, V7ZkSaltKeyState salt_key,
    uint64_t salt_total_height, uint64_t salt_start_row, bool is_first_panel,
    bool is_last_panel, uint64_t prev_bytes) {
    __shared__ uint64_t warp_buf[V7_REG32_WARPS][32][17];

    const unsigned int warp_in_block = threadIdx.x >> 5;
    const unsigned int lane = threadIdx.x & 31U;
    const unsigned int half = lane >> 4;
    const unsigned int col16 = lane & 15U;
    const size_t global_warp =
        static_cast<size_t>(blockIdx.x) * V7_REG32_WARPS + warp_in_block;
    const size_t total_warps =
        static_cast<size_t>(gridDim.x) * V7_REG32_WARPS;

    uint64_t (*buf)[17] = warp_buf[warp_in_block];
    uint64_t* my_buf = buf[lane];

    for (size_t row_base = global_warp * 32U; row_base < row_count;
         row_base += total_warps * 32U) {
        const size_t my_row = row_base + lane;
        const bool my_valid = (my_row < row_count);
        const bool full_warp32 = (row_base + 32U <= row_count);
        const unsigned int rows_valid =
            full_warp32 ? 32U : static_cast<unsigned int>(row_count - row_base);

        uint64_t h[8];
        uint64_t t_lo = 0ULL;
        uint64_t t_hi = 0ULL;
        if (is_first_panel) {
#pragma unroll
            for (unsigned int k = 0; k < 8U; ++k) h[k] = leaf_init.h[k];
        } else {
            if (full_warp32) {
                const unsigned int r_sub = lane >> 3;
                const unsigned int c8 = lane & 7U;
#pragma unroll 4
                for (unsigned int r4 = 0U; r4 < 32U; r4 += 4U) {
                    const unsigned int r = r4 + r_sub;
                    buf[r][c8] = __ldg(out_digests + (row_base + r) * V7_DIGEST_WORDS + c8);
                }
                __syncwarp();
#pragma unroll
                for (unsigned int k = 0; k < 8U; ++k) h[k] = my_buf[k];
                __syncwarp();
            } else if (my_valid) {
                const uint64_t* prev = out_digests + my_row * V7_DIGEST_WORDS;
#pragma unroll
                for (unsigned int k = 0; k < 8U; ++k) h[k] = __ldg(prev + k);
            }
            t_lo = prev_bytes;
        }
        unsigned int buf_len = 0U;

        for (size_t m = 0; m < views.count; ++m) {
            const V7MatrixView mv = views.get(m);
            const uint64_t* base = mv.values;
            const size_t run_len = mv.width;
            const size_t row_stride = mv.stride;
            const bool is_cm = mv.col_major;
            size_t pos = 0;
            while (pos < run_len) {
                if (buf_len == 16U) {
                    uint64_t msg[16];
#pragma unroll
                    for (unsigned int k = 0; k < 16U; ++k) msg[k] = my_buf[k];
                    __syncwarp();
                    t_lo += 128ULL;
                    if (t_lo < 128ULL) ++t_hi;
                    if (my_valid) {
                        blake2b512_compress(h, msg, t_lo, t_hi, false);
                    }
                    buf_len = 0U;
                }
                const unsigned int space = 16U - buf_len;
                const size_t rem = run_len - pos;
                const unsigned int take =
                    rem < space ? static_cast<unsigned int>(rem) : space;
                if (is_cm) {
                    // Column-major fast path: 32 threads in a warp read consecutive
                    // rows `my_row = row_base + lane` (100% coalesced 256B loads,
                    // ZERO SMEM transpose, ZERO __syncwarp()!).
                    const bool more_follows =
                        (pos + 16U < run_len) || (m + 1 < views.count) || !is_last_panel || is_zk;
                    if (buf_len == 0U && take == 16U && more_follows) {
                        uint64_t msg[16];
                        if (my_valid) {
                            const uint64_t* col_ptr = base + pos * row_stride + my_row;
#pragma unroll
                            for (unsigned int k = 0U; k < 16U; ++k) {
                                msg[k] = gl_canonicalize(__ldg(col_ptr + k * row_stride));
                            }
                            t_lo += 128ULL;
                            if (t_lo < 128ULL) ++t_hi;
                            blake2b512_compress(h, msg, t_lo, t_hi, false);
                        } else {
                            t_lo += 128ULL;
                            if (t_lo < 128ULL) ++t_hi;
                        }
                        pos += 16U;
                        continue;
                    }
                    if (my_valid) {
                        const uint64_t* col_ptr = base + pos * row_stride + my_row;
                        for (unsigned int k = 0U; k < take; ++k) {
                            my_buf[buf_len + k] =
                                gl_canonicalize(__ldg(col_ptr + k * row_stride));
                        }
                    }
                    buf_len += take;
                    pos += take;
                    continue;
                }
                if (buf_len == 0U && take == 16U && full_warp32) {
#pragma unroll 4
                    for (unsigned int r2 = 0U; r2 < 32U; r2 += 2U) {
                        const unsigned int r = r2 + half;
                        const uint64_t v =
                            __ldg(base + (row_base + r) * row_stride + pos + col16);
                        buf[r][col16] = gl_canonicalize(v);
                    }
                    __syncwarp();
                } else if (take >= 4U) {
                    if (col16 < take) {
                        for (unsigned int r = half; r < rows_valid; r += 2U) {
                            const uint64_t v =
                                __ldg(base + (row_base + r) * row_stride + pos + col16);
                            buf[r][buf_len + col16] = gl_canonicalize(v);
                        }
                    }
                    __syncwarp();
                } else {
                    if (my_valid) {
                        const uint64_t* src = base + my_row * row_stride + pos;
                        for (unsigned int k = 0U; k < take; ++k) {
                            my_buf[buf_len + k] = gl_canonicalize(__ldg(src + k));
                        }
                    }
                    __syncwarp();
                }
                buf_len += take;
                pos += take;
            }
        }

        if (!is_last_panel) {
            // Non-final panel has `panel_words > 0 && panel_words % 16 == 0`,
            // so `buf_len` is either 16 (buffered in SMEM) or 0 (already
            // compressed directly in registers by the col-major fast path).
            if (buf_len == 16U) {
                uint64_t msg[16];
#pragma unroll
                for (unsigned int k = 0; k < 16U; ++k) msg[k] = my_buf[k];
                __syncwarp();
                t_lo += 128ULL;
                if (t_lo < 128ULL) ++t_hi;
                if (my_valid) {
                    blake2b512_compress(h, msg, t_lo, t_hi, false);
                }
            }
        } else {
            if (is_zk) {
                uint64_t salt[V7_ZK_LEAF_SALT_WORDS];
                if (my_valid) {
                    blake2b512_derive_v7_zk_salt_keyed(
                        salt_key, salt_total_height,
                        salt_start_row + static_cast<uint64_t>(my_row), salt);
                }
                if (buf_len == 16U) {
                    uint64_t msg[16];
#pragma unroll
                    for (unsigned int k = 0; k < 16U; ++k) msg[k] = my_buf[k];
                    __syncwarp();
                    t_lo += 128ULL;
                    if (t_lo < 128ULL) ++t_hi;
                    if (my_valid) {
                        blake2b512_compress(h, msg, t_lo, t_hi, false);
                    }
                    buf_len = 0U;
                }
                if (buf_len <= 8U) {
                    if (my_valid) {
#pragma unroll
                        for (unsigned int s = 0; s < 8U; ++s) {
                            my_buf[buf_len + s] = salt[s];
                        }
                    }
                    buf_len += 8U;
                } else {
                    const unsigned int first = 16U - buf_len;
                    if (my_valid) {
                        for (unsigned int s = 0; s < first; ++s) {
                            my_buf[buf_len + s] = salt[s];
                        }
                    }
                    uint64_t msg[16];
#pragma unroll
                    for (unsigned int k = 0; k < 16U; ++k) msg[k] = my_buf[k];
                    __syncwarp();
                    t_lo += 128ULL;
                    if (t_lo < 128ULL) ++t_hi;
                    if (my_valid) {
                        blake2b512_compress(h, msg, t_lo, t_hi, false);
                        for (unsigned int s = first; s < 8U; ++s) {
                            my_buf[s - first] = salt[s];
                        }
                    }
                    buf_len = 8U - first;
                }
            }

            uint64_t msg[16];
#pragma unroll
            for (unsigned int k = 0; k < 16U; ++k) {
                msg[k] = (k < buf_len) ? my_buf[k] : 0ULL;
            }
            __syncwarp();
            const uint64_t tail_bytes = static_cast<uint64_t>(buf_len) * 8ULL;
            t_lo += tail_bytes;
            if (t_lo < tail_bytes) ++t_hi;
            if (my_valid) {
                blake2b512_compress(h, msg, t_lo, t_hi, true);
            }
        }

        if (full_warp32) {
#pragma unroll
            for (unsigned int k = 0; k < 8U; ++k) my_buf[k] = h[k];
            __syncwarp();
            const unsigned int r_sub = lane >> 3;
            const unsigned int c8 = lane & 7U;
#pragma unroll 4
            for (unsigned int r4 = 0U; r4 < 32U; r4 += 4U) {
                const unsigned int r = r4 + r_sub;
                out_digests[(row_base + r) * V7_DIGEST_WORDS + c8] = buf[r][c8];
            }
            __syncwarp();
        } else if (my_valid) {
            uint64_t* dst = out_digests + my_row * V7_DIGEST_WORDS;
#pragma unroll
            for (unsigned int k = 0; k < 8U; ++k) dst[k] = h[k];
        }
    }
}

// Short-row subset leaf hashing: 1 thread per requested row index.
__global__ void v7_hash_leaf_subset_thread_kernel(
    uint64_t* __restrict__ out_digests, const V7MatrixView* __restrict__ matrices,
    size_t matrix_count, const uint64_t* __restrict__ row_indices,
    size_t num_rows, Blake2bInitState leaf_init, bool is_zk,
    V7ZkSaltKeyState salt_key, uint64_t salt_total_height) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t idx = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         idx < num_rows; idx += stride) {
        const size_t row = static_cast<size_t>(row_indices[idx]);
        Blake2b512WordHasher hasher;
        hasher.init(leaf_init);
        for (size_t m = 0; m < matrix_count; ++m) {
            const uint64_t* ptr = matrices[m].values + row * matrices[m].stride;
            const size_t width = matrices[m].width;
            for (size_t c = 0; c < width; ++c) {
                hasher.push_word(gl_canonicalize(__ldg(ptr + c)));
            }
        }
        if (is_zk) {
            uint64_t salt[V7_ZK_LEAF_SALT_WORDS];
            blake2b512_derive_v7_zk_salt_keyed(
                salt_key, salt_total_height, static_cast<uint64_t>(row), salt);
#pragma unroll
            for (unsigned int s = 0; s < V7_ZK_LEAF_SALT_WORDS; ++s) {
                hasher.push_word(salt[s]);
            }
        }
        hasher.finalize(out_digests + idx * V7_DIGEST_WORDS);
    }
}

// Wide-row subset leaf hashing: 32 requested rows per warp with coalesced
// 128-byte per-row loads into SMEM transpose + 1-thread/row register-resident
// BLAKE2b-512 (0 SHFL.SYNC).
__global__ __launch_bounds__(V7_REG32_THREADS, 3) void v7_hash_leaf_subset_reg32_kernel(
    uint64_t* __restrict__ out_digests, const V7MatrixView* __restrict__ matrices,
    size_t matrix_count, const uint64_t* __restrict__ row_indices,
    size_t num_rows, Blake2bInitState leaf_init, bool is_zk,
    V7ZkSaltKeyState salt_key, uint64_t salt_total_height) {
    __shared__ uint64_t warp_buf[V7_REG32_WARPS][32][17];
    __shared__ uint64_t warp_rows[V7_REG32_WARPS][32];

    const unsigned int warp_in_block = threadIdx.x >> 5;
    const unsigned int lane = threadIdx.x & 31U;
    const unsigned int half = lane >> 4;
    const unsigned int col16 = lane & 15U;
    const size_t global_warp =
        static_cast<size_t>(blockIdx.x) * V7_REG32_WARPS + warp_in_block;
    const size_t total_warps =
        static_cast<size_t>(gridDim.x) * V7_REG32_WARPS;

    uint64_t (*buf)[17] = warp_buf[warp_in_block];
    uint64_t* my_buf = buf[lane];
    uint64_t* rows_smem = warp_rows[warp_in_block];

    for (size_t idx_base = global_warp * 32U; idx_base < num_rows;
         idx_base += total_warps * 32U) {
        const size_t my_idx = idx_base + lane;
        const bool my_valid = (my_idx < num_rows);
        const unsigned int rows_valid =
            (idx_base + 32U <= num_rows)
                ? 32U
                : static_cast<unsigned int>(num_rows - idx_base);
        const size_t my_row =
            my_valid ? static_cast<size_t>(row_indices[my_idx]) : 0;
        rows_smem[lane] = static_cast<uint64_t>(my_row);
        __syncwarp();

        uint64_t h[8];
#pragma unroll
        for (unsigned int k = 0; k < 8U; ++k) h[k] = leaf_init.h[k];
        unsigned int buf_len = 0U;
        uint64_t t_lo = 0ULL;
        uint64_t t_hi = 0ULL;

        for (size_t m = 0; m < matrix_count; ++m) {
            const uint64_t* base = matrices[m].values;
            const size_t run_len = matrices[m].width;
            const size_t row_stride = matrices[m].stride;
            size_t pos = 0;
            while (pos < run_len) {
                if (buf_len == 16U) {
                    uint64_t msg[16];
#pragma unroll
                    for (unsigned int k = 0; k < 16U; ++k) msg[k] = my_buf[k];
                    __syncwarp();
                    t_lo += 128ULL;
                    if (t_lo < 128ULL) ++t_hi;
                    if (my_valid) {
                        blake2b512_compress(h, msg, t_lo, t_hi, false);
                    }
                    buf_len = 0U;
                }
                const unsigned int space = 16U - buf_len;
                const size_t rem = run_len - pos;
                const unsigned int take =
                    rem < space ? static_cast<unsigned int>(rem) : space;
                if (take >= 4U) {
                    if (col16 < take) {
                        for (unsigned int r = half; r < rows_valid; r += 2U) {
                            const size_t rr = static_cast<size_t>(rows_smem[r]);
                            const uint64_t v =
                                __ldg(base + rr * row_stride + pos + col16);
                            buf[r][buf_len + col16] = gl_canonicalize(v);
                        }
                    }
                    __syncwarp();
                } else {
                    if (my_valid) {
                        const uint64_t* src = base + my_row * row_stride + pos;
                        for (unsigned int k = 0U; k < take; ++k) {
                            my_buf[buf_len + k] = gl_canonicalize(__ldg(src + k));
                        }
                    }
                    __syncwarp();
                }
                buf_len += take;
                pos += take;
            }
        }

        if (is_zk) {
            uint64_t salt[V7_ZK_LEAF_SALT_WORDS];
            if (my_valid) {
                blake2b512_derive_v7_zk_salt_keyed(
                    salt_key, salt_total_height, static_cast<uint64_t>(my_row), salt);
            }
            if (buf_len == 16U) {
                uint64_t msg[16];
#pragma unroll
                for (unsigned int k = 0; k < 16U; ++k) msg[k] = my_buf[k];
                __syncwarp();
                t_lo += 128ULL;
                if (t_lo < 128ULL) ++t_hi;
                if (my_valid) {
                    blake2b512_compress(h, msg, t_lo, t_hi, false);
                }
                buf_len = 0U;
            }
            if (buf_len <= 8U) {
                if (my_valid) {
#pragma unroll
                    for (unsigned int s = 0; s < 8U; ++s) {
                        my_buf[buf_len + s] = salt[s];
                    }
                }
                buf_len += 8U;
            } else {
                const unsigned int first = 16U - buf_len;
                if (my_valid) {
                    for (unsigned int s = 0; s < first; ++s) {
                        my_buf[buf_len + s] = salt[s];
                    }
                }
                uint64_t msg[16];
#pragma unroll
                for (unsigned int k = 0; k < 16U; ++k) msg[k] = my_buf[k];
                __syncwarp();
                t_lo += 128ULL;
                if (t_lo < 128ULL) ++t_hi;
                if (my_valid) {
                    blake2b512_compress(h, msg, t_lo, t_hi, false);
                    for (unsigned int s = first; s < 8U; ++s) {
                        my_buf[s - first] = salt[s];
                    }
                }
                buf_len = 8U - first;
            }
        }

        uint64_t msg[16];
#pragma unroll
        for (unsigned int k = 0; k < 16U; ++k) {
            msg[k] = (k < buf_len) ? my_buf[k] : 0ULL;
        }
        __syncwarp();
        const uint64_t tail_bytes = static_cast<uint64_t>(buf_len) * 8ULL;
        t_lo += tail_bytes;
        if (t_lo < tail_bytes) ++t_hi;
        if (my_valid) {
            blake2b512_compress(h, msg, t_lo, t_hi, true);
            uint64_t* dst = out_digests + my_idx * V7_DIGEST_WORDS;
#pragma unroll
            for (unsigned int k = 0; k < 8U; ++k) dst[k] = h[k];
        }
        __syncwarp();
    }
}

// Single-block 128-byte 2-to-1 BLAKE2b-512 Merkle internal node compression:
// 32 nodes per warp (1 thread/node register-resident, 0 SHFL.SYNC!) with
// coalesced global loads/stores through `[17]`-strided SMEM transpose.
// When `adjacent == true`, compresses `(left[2*i], left[2*i + 1])`;
// when `adjacent == false`, compresses `(left[i], right[i])` (height injection).
__global__ __launch_bounds__(V7_REG32_THREADS, 4) void v7_compress_digest_pairs_reg32_kernel(
    uint64_t* __restrict__ output, const uint64_t* __restrict__ left,
    const uint64_t* __restrict__ right, size_t pair_count, bool adjacent,
    Blake2bInitState compress_init) {
    __shared__ uint64_t warp_buf[V7_REG32_WARPS][32][17];

    const unsigned int warp_in_block = threadIdx.x >> 5;
    const unsigned int lane = threadIdx.x & 31U;
    const size_t global_warp =
        static_cast<size_t>(blockIdx.x) * V7_REG32_WARPS + warp_in_block;
    const size_t total_warps =
        static_cast<size_t>(gridDim.x) * V7_REG32_WARPS;

    uint64_t (*buf)[17] = warp_buf[warp_in_block];
    uint64_t* my_buf = buf[lane];

    for (size_t pair_base = global_warp * 32U; pair_base < pair_count;
         pair_base += total_warps * 32U) {
        const size_t my_pair = pair_base + lane;
        const bool full_warp32 = (pair_base + 32U <= pair_count);

        if (full_warp32) {
            if (adjacent) {
                const uint64_t* src = left + pair_base * 16U;
#pragma unroll 4
                for (unsigned int k = 0U; k < 16U; ++k) {
                    const unsigned int idx = k * 32U + lane;
                    buf[idx >> 4][idx & 15U] = __ldg(src + idx);
                }
            } else {
                const uint64_t* lsrc = left + pair_base * 8U;
                const uint64_t* rsrc = right + pair_base * 8U;
#pragma unroll 4
                for (unsigned int k = 0U; k < 8U; ++k) {
                    const unsigned int idx = k * 32U + lane;
                    buf[idx >> 3][idx & 7U] = __ldg(lsrc + idx);
                }
#pragma unroll 4
                for (unsigned int k = 0U; k < 8U; ++k) {
                    const unsigned int idx = k * 32U + lane;
                    buf[idx >> 3][8U + (idx & 7U)] = __ldg(rsrc + idx);
                }
            }
        } else if (my_pair < pair_count) {
            const uint64_t* lhs = adjacent ? (left + (2U * my_pair) * V7_DIGEST_WORDS)
                                           : (left + my_pair * V7_DIGEST_WORDS);
            const uint64_t* rhs = adjacent ? (left + (2U * my_pair + 1U) * V7_DIGEST_WORDS)
                                           : (right + my_pair * V7_DIGEST_WORDS);
#pragma unroll
            for (unsigned int k = 0U; k < 8U; ++k) {
                my_buf[k] = __ldg(lhs + k);
                my_buf[8U + k] = __ldg(rhs + k);
            }
        }
        __syncwarp();

        uint64_t msg[16];
#pragma unroll
        for (unsigned int k = 0U; k < 16U; ++k) msg[k] = my_buf[k];
        __syncwarp();

        uint64_t h[8];
#pragma unroll
        for (unsigned int k = 0U; k < 8U; ++k) h[k] = compress_init.h[k];
        if (my_pair < pair_count) {
            blake2b512_compress(h, msg, 128ULL, 0ULL, true);
        }

        if (full_warp32) {
#pragma unroll
            for (unsigned int k = 0U; k < 8U; ++k) my_buf[k] = h[k];
            __syncwarp();
            const unsigned int r_sub = lane >> 3;
            const unsigned int c8 = lane & 7U;
#pragma unroll 4
            for (unsigned int r4 = 0U; r4 < 32U; r4 += 4U) {
                const unsigned int r = r4 + r_sub;
                output[(pair_base + r) * V7_DIGEST_WORDS + c8] = buf[r][c8];
            }
            __syncwarp();
        } else if (my_pair < pair_count) {
            uint64_t* dst = output + my_pair * V7_DIGEST_WORDS;
#pragma unroll
            for (unsigned int k = 0U; k < 8U; ++k) dst[k] = h[k];
        }
    }
}

// Fused multi-level (4/8/16-to-1) internal Merkle tree builder (`Steps ∈ {2,3,4}`).
// Reads 512 input digests per block into `[17]`-strided SMEM (`34,816 B`, 0 bank
// conflicts!), computes up to 4 levels in-SMEM (eliminating 3 HBM read passes and
// 3 kernel barriers!), and coalesced-writes every output level for Merkle opening.
// Precondition: `base_count >= 512` and power of two; `out1..out{Steps}` hold
// `base_count>>1`, `base_count>>2`, `base_count>>3`, `base_count>>4` digests.
template <unsigned int Steps>
__global__ __launch_bounds__(256, 2) void v7_compress_tree_fused_kernel(
    const uint64_t* __restrict__ in_level, uint64_t* __restrict__ out1,
    uint64_t* __restrict__ out2, uint64_t* __restrict__ out3,
    uint64_t* __restrict__ out4, size_t num_groups,
    Blake2bInitState compress_init) {
    __shared__ uint64_t s_pairs[256][17];
    const unsigned int tid = threadIdx.x;

    for (size_t grp = static_cast<size_t>(blockIdx.x); grp < num_groups;
         grp += static_cast<size_t>(gridDim.x)) {
        // Load 512 input digests (4,096 u64s) coalesced into s_pairs[0..255][0..15].
        const uint64_t* src = in_level + (grp * 512U) * V7_DIGEST_WORDS;
#pragma unroll 4
        for (unsigned int k = 0U; k < 16U; ++k) {
            const unsigned int idx = k * 256U + tid;
            s_pairs[idx >> 4][idx & 15U] = __ldg(src + idx);
        }
        __syncthreads();

        // Step 1: 256 threads compress 512 -> 256 digests.
        {
            uint64_t msg[16];
#pragma unroll
            for (unsigned int k = 0U; k < 16U; ++k) msg[k] = s_pairs[tid][k];
            uint64_t h[8];
#pragma unroll
            for (unsigned int k = 0U; k < 8U; ++k) h[k] = compress_init.h[k];
            blake2b512_compress(h, msg, 128ULL, 0ULL, true);
            __syncthreads();
            const unsigned int pair_idx = tid >> 1;
            const unsigned int half_off = (tid & 1U) * 8U;
#pragma unroll
            for (unsigned int k = 0U; k < 8U; ++k) {
                s_pairs[pair_idx][half_off + k] = h[k];
            }
            __syncthreads();
            uint64_t* dst1 = out1 + (grp * 256U) * V7_DIGEST_WORDS;
#pragma unroll
            for (unsigned int k = 0U; k < 8U; ++k) {
                const unsigned int idx = k * 256U + tid;
                dst1[idx] = s_pairs[idx >> 4][idx & 15U];
            }
        }

        // Step 2: 128 threads (4 full warps, 0 divergence) compress 256 -> 128 digests.
        if constexpr (Steps >= 2U) {
            uint64_t h[8];
            if (tid < 128U) {
                uint64_t msg[16];
#pragma unroll
                for (unsigned int k = 0U; k < 16U; ++k) msg[k] = s_pairs[tid][k];
#pragma unroll
                for (unsigned int k = 0U; k < 8U; ++k) h[k] = compress_init.h[k];
                blake2b512_compress(h, msg, 128ULL, 0ULL, true);
            }
            __syncthreads();
            if (tid < 128U) {
                const unsigned int pair_idx = tid >> 1;
                const unsigned int half_off = (tid & 1U) * 8U;
#pragma unroll
                for (unsigned int k = 0U; k < 8U; ++k) {
                    s_pairs[pair_idx][half_off + k] = h[k];
                }
            }
            __syncthreads();
            uint64_t* dst2 = out2 + (grp * 128U) * V7_DIGEST_WORDS;
#pragma unroll
            for (unsigned int k = 0U; k < 4U; ++k) {
                const unsigned int idx = k * 256U + tid;
                dst2[idx] = s_pairs[idx >> 4][idx & 15U];
            }
        }

        // Step 3: 64 threads (2 full warps, 0 divergence) compress 128 -> 64 digests.
        if constexpr (Steps >= 3U) {
            uint64_t h[8];
            if (tid < 64U) {
                uint64_t msg[16];
#pragma unroll
                for (unsigned int k = 0U; k < 16U; ++k) msg[k] = s_pairs[tid][k];
#pragma unroll
                for (unsigned int k = 0U; k < 8U; ++k) h[k] = compress_init.h[k];
                blake2b512_compress(h, msg, 128ULL, 0ULL, true);
            }
            __syncthreads();
            if (tid < 64U) {
                const unsigned int pair_idx = tid >> 1;
                const unsigned int half_off = (tid & 1U) * 8U;
#pragma unroll
                for (unsigned int k = 0U; k < 8U; ++k) {
                    s_pairs[pair_idx][half_off + k] = h[k];
                }
            }
            __syncthreads();
            uint64_t* dst3 = out3 + (grp * 64U) * V7_DIGEST_WORDS;
#pragma unroll
            for (unsigned int k = 0U; k < 2U; ++k) {
                const unsigned int idx = k * 256U + tid;
                dst3[idx] = s_pairs[idx >> 4][idx & 15U];
            }
        }

        // Step 4: 32 threads (1 full warp, 0 divergence) compress 64 -> 32 digests.
        if constexpr (Steps >= 4U) {
            uint64_t h[8];
            if (tid < 32U) {
                uint64_t msg[16];
#pragma unroll
                for (unsigned int k = 0U; k < 16U; ++k) msg[k] = s_pairs[tid][k];
#pragma unroll
                for (unsigned int k = 0U; k < 8U; ++k) h[k] = compress_init.h[k];
                blake2b512_compress(h, msg, 128ULL, 0ULL, true);
            }
            __syncthreads();
            if (tid < 32U) {
                const unsigned int pair_idx = tid >> 1;
                const unsigned int half_off = (tid & 1U) * 8U;
#pragma unroll
                for (unsigned int k = 0U; k < 8U; ++k) {
                    s_pairs[pair_idx][half_off + k] = h[k];
                }
            }
            __syncthreads();
            uint64_t* dst4 = out4 + (grp * 32U) * V7_DIGEST_WORDS;
            dst4[tid] = s_pairs[tid >> 4][tid & 15U];
        }

        __syncthreads();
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

// Launches leaf hashing over a single window `[0, row_count)` of device matrices
// on `stream` (supporting both by-value inline views and device pointer views,
// plus streaming column panels).
template <typename ViewSource>
cudaError_t v7_launch_leaf_group_ex(
    uint64_t* out_digests, ViewSource views, size_t total_base_words,
    size_t row_count, Blake2bInitState leaf_init, bool is_zk,
    V7ZkSaltKeyState salt_key, uint64_t salt_total_height,
    uint64_t salt_start_row, bool is_first_panel, bool is_last_panel,
    uint64_t prev_bytes, cudaStream_t stream) {
    if (row_count == 0) return cudaSuccess;
    if (total_base_words <= V7_SHORT_ROW_WORD_LIMIT) {
        v7_hash_leaf_group_thread_kernel<ViewSource><<<v7_blocks_for(row_count),
                                                       V7_THREADS, 0, stream>>>(
            out_digests, views, row_count, leaf_init, is_zk, salt_key,
            salt_total_height, salt_start_row, is_first_panel, is_last_panel,
            prev_bytes);
    } else {
        v7_hash_leaf_group_reg32_kernel<ViewSource><<<v7_reg32_blocks_for(row_count),
                                                      V7_REG32_THREADS, 0, stream>>>(
            out_digests, views, row_count, leaf_init, is_zk, salt_key,
            salt_total_height, salt_start_row, is_first_panel, is_last_panel,
            prev_bytes);
    }
    return cudaGetLastError();
}

// Backward-compatible wrapper for device-pointer views on `cudaStreamPerThread`.
cudaError_t v7_launch_leaf_group(
    uint64_t* out_digests, const V7MatrixView* dev_views, size_t matrix_count,
    size_t total_base_words, size_t row_count, Blake2bInitState leaf_init,
    bool is_zk, V7ZkSaltKeyState salt_key, uint64_t salt_total_height,
    uint64_t salt_start_row) {
    const V7PtrViews views{dev_views, matrix_count};
    return v7_launch_leaf_group_ex(
        out_digests, views, total_base_words, row_count, leaf_init, is_zk,
        salt_key, salt_total_height, salt_start_row, true, true, 0ULL,
        cudaStreamPerThread);
}

// Builds all internal layers of a packed binary Merkle tree (`tree_digests`),
// automatically fusing up to 4 levels per launch (`v7_compress_tree_fused_kernel`)
// whenever `count >= 512` and no intermediate height injection interrupts the fusion.
template <typename HasInjectFn, typename InjectFn>
cudaError_t v7_build_merkle_tree_levels(
    uint64_t* tree_digests, size_t max_height, Blake2bInitState compress_init,
    HasInjectFn has_inject, InjectFn do_inject, size_t* final_word_offset_out) {
    cudaError_t status = cudaSuccess;
    size_t count = max_height;
    size_t word_offset = 0;
    while (status == cudaSuccess && count > 1) {
        if (count >= 512U && !has_inject(count >> 1)) {
            unsigned int steps = 2U;
            if (steps < 3U && !has_inject(count >> 2)) {
                steps = 3U;
                if (!has_inject(count >> 3)) {
                    steps = 4U;
                }
            }
            const uint64_t* in_ptr = tree_digests + word_offset;
            const size_t off1 = word_offset + count * V7_DIGEST_WORDS;
            const size_t off2 = off1 + (count >> 1) * V7_DIGEST_WORDS;
            const size_t off3 = off2 + (count >> 2) * V7_DIGEST_WORDS;
            const size_t off4 = off3 + (count >> 3) * V7_DIGEST_WORDS;
            uint64_t* out1 = tree_digests + off1;
            uint64_t* out2 = tree_digests + off2;
            uint64_t* out3 = (steps >= 3U) ? (tree_digests + off3) : nullptr;
            uint64_t* out4 = (steps >= 4U) ? (tree_digests + off4) : nullptr;
            const size_t num_groups = count >> 9;
            const unsigned int grid = static_cast<unsigned int>(
                num_groups < V7_MAX_BLOCKS ? num_groups : V7_MAX_BLOCKS);
            if (steps == 4U) {
                v7_compress_tree_fused_kernel<4U><<<grid, 256, 0, cudaStreamPerThread>>>(
                    in_ptr, out1, out2, out3, out4, num_groups, compress_init);
                word_offset = off4;
                count >>= 4;
            } else if (steps == 3U) {
                v7_compress_tree_fused_kernel<3U><<<grid, 256, 0, cudaStreamPerThread>>>(
                    in_ptr, out1, out2, out3, nullptr, num_groups, compress_init);
                word_offset = off3;
                count >>= 3;
            } else {
                v7_compress_tree_fused_kernel<2U><<<grid, 256, 0, cudaStreamPerThread>>>(
                    in_ptr, out1, out2, nullptr, nullptr, num_groups, compress_init);
                word_offset = off2;
                count >>= 2;
            }
            status = cudaGetLastError();
        } else {
            const uint64_t* current = tree_digests + word_offset;
            word_offset += count * V7_DIGEST_WORDS;
            count >>= 1;
            uint64_t* next = tree_digests + word_offset;
            v7_compress_digest_pairs_reg32_kernel<<<v7_reg32_blocks_for(count),
                                                    V7_REG32_THREADS, 0,
                                                    cudaStreamPerThread>>>(
                next, current, current, count, true, compress_init);
            status = cudaGetLastError();
        }
        if (status == cudaSuccess && has_inject(count)) {
            status = do_inject(tree_digests + word_offset, count);
        }
    }
    if (final_word_offset_out != nullptr) {
        *final_word_offset_out = word_offset;
    }
    return status;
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

    const bool use_inline = (group_count <= V7_INLINE_MAX_VIEWS);
    V7MatrixView* dev_views = nullptr;
    uint64_t* host_staging_dev = nullptr;
    cudaError_t status = cudaSuccess;
    if (!use_inline) {
        status = v7_malloc(reinterpret_cast<void**>(&dev_views),
                           group_count * sizeof(V7MatrixView));
    }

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
                host_views[k] = {dev_ptr + row_start * w, w, w};
            } else {
                const uint64_t* src = host_values[idx] + row_start * w;
                uint64_t* dst = host_staging_dev + stage_offset;
                status = cudaMemcpyAsync(dst, src, rows * w * sizeof(uint64_t),
                                         cudaMemcpyHostToDevice, cudaStreamPerThread);
                host_views[k] = {dst, w, w};
                stage_offset += rows * w;
            }
        }
        if (status == cudaSuccess) {
            if (use_inline) {
                V7InlineViews iv{};
                iv.count = group_count;
                for (size_t k = 0; k < group_count; ++k) iv.views[k] = host_views[k];
                status = v7_launch_leaf_group_ex(
                    out_digests + row_start * V7_DIGEST_WORDS, iv,
                    total_base_words, rows, leaf_init, is_zk, salt_key,
                    salt_total_height,
                    static_cast<uint64_t>(salt_row_offset_override + row_start),
                    true, true, 0ULL, cudaStreamPerThread);
            } else {
                status = cudaMemcpyAsync(dev_views, host_views,
                                         group_count * sizeof(V7MatrixView),
                                         cudaMemcpyHostToDevice, cudaStreamPerThread);
                if (status == cudaSuccess) {
                    status = v7_launch_leaf_group(
                        out_digests + row_start * V7_DIGEST_WORDS, dev_views,
                        group_count, total_base_words, rows, leaf_init, is_zk,
                        salt_key, salt_total_height,
                        static_cast<uint64_t>(salt_row_offset_override + row_start));
                }
            }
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

// Pass 1 of workspace inverse-denominator build: compute adjugate AND norm
// once, storing adjugate directly in `adj_out` (reusing `w->inv_denoms`) so
// Pass 3 only scales by `inv_norm` instead of recomputing 4 Frobenius maps!
__global__ void v7_denominator_norms_and_adj_kernel(
    Ext5* __restrict__ adj_out, uint64_t* __restrict__ norms,
    const uint64_t* __restrict__ coset, size_t count, Ext5 point) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         i < count; i += stride) {
        const Ext5 diff = {
            gl_sub(point.c0, coset[i]),
            gl_canonicalize(point.c1),
            gl_canonicalize(point.c2),
            gl_canonicalize(point.c3),
            gl_canonicalize(point.c4),
        };
        Ext5 adj;
        uint64_t norm = 0ULL;
        ext5_adjugate_and_norm(diff, adj, norm);
        adj_out[i] = adj;
        norms[i] = norm;
    }
}

__global__ void v7_scale_adj_by_inv_norm_kernel(
    Ext5* __restrict__ adj_inout, const uint64_t* __restrict__ inv_norms,
    size_t count) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         i < count; i += stride) {
        adj_inout[i] = ext5_mul_base(adj_inout[i], inv_norms[i]);
    }
}

// Coalesced 2D tiled resident barycentric interpolation over Fp^5, pairing up
// to 2 opening points per matrix so each LDE matrix is read once.
__global__ void v7_interpolate_lde_blocks_kernel(
    const V7InterpolationBlockDesc* __restrict__ blocks) {
    const V7InterpolationBlockDesc d = blocks[blockIdx.x];
    __shared__ Ext5 sums0[V7_INTERP_LANES][V7_INTERP_COLUMNS];
    __shared__ Ext5 sums1[V7_INTERP_LANES][V7_INTERP_COLUMNS];
    __shared__ Ext5 weights0[V7_INTERP_ROWS];
    __shared__ Ext5 weights1[V7_INTERP_ROWS];

    const size_t col = d.column_begin + threadIdx.x;
    const size_t linear = static_cast<size_t>(threadIdx.y) * V7_INTERP_COLUMNS + threadIdx.x;
    for (size_t off = linear; d.row_begin + off < d.row_end;
         off += V7_INTERP_COLUMNS * V7_INTERP_LANES) {
        const size_t row = d.row_begin + off;
        const uint64_t x = d.coset[row];
        weights0[off] = ext5_mul_base(d.inv0[row], x);
        if (d.inv1 != nullptr) {
            weights1[off] = ext5_mul_base(d.inv1[row], x);
        }
    }
    __syncthreads();

    Ext5 s0 = ext5_zero();
    Ext5 s1 = ext5_zero();
    if (col < d.width) {
        GlAcc192 a0 = gl_acc192_zero(), a1 = gl_acc192_zero(),
                 a2 = gl_acc192_zero(), a3 = gl_acc192_zero(),
                 a4 = gl_acc192_zero();
        if (d.inv1 != nullptr) {
            GlAcc192 b0 = gl_acc192_zero(), b1 = gl_acc192_zero(),
                     b2 = gl_acc192_zero(), b3 = gl_acc192_zero(),
                     b4 = gl_acc192_zero();
            for (size_t row = d.row_begin + threadIdx.y; row < d.row_end;
                 row += V7_INTERP_LANES) {
                const uint64_t v = d.values[row * d.width + col];
                const size_t wi = row - d.row_begin;
                const Ext5 w0 = weights0[wi];
                const Ext5 w1 = weights1[wi];
                gl_acc192_madd(a0, w0.c0, v);
                gl_acc192_madd(a1, w0.c1, v);
                gl_acc192_madd(a2, w0.c2, v);
                gl_acc192_madd(a3, w0.c3, v);
                gl_acc192_madd(a4, w0.c4, v);
                gl_acc192_madd(b0, w1.c0, v);
                gl_acc192_madd(b1, w1.c1, v);
                gl_acc192_madd(b2, w1.c2, v);
                gl_acc192_madd(b3, w1.c3, v);
                gl_acc192_madd(b4, w1.c4, v);
            }
            s1 = {gl_acc192_reduce(b0), gl_acc192_reduce(b1),
                  gl_acc192_reduce(b2), gl_acc192_reduce(b3),
                  gl_acc192_reduce(b4)};
        } else {
            for (size_t row = d.row_begin + threadIdx.y; row < d.row_end;
                 row += V7_INTERP_LANES) {
                const uint64_t v = d.values[row * d.width + col];
                const Ext5 w0 = weights0[row - d.row_begin];
                gl_acc192_madd(a0, w0.c0, v);
                gl_acc192_madd(a1, w0.c1, v);
                gl_acc192_madd(a2, w0.c2, v);
                gl_acc192_madd(a3, w0.c3, v);
                gl_acc192_madd(a4, w0.c4, v);
            }
        }
        s0 = {gl_acc192_reduce(a0), gl_acc192_reduce(a1),
              gl_acc192_reduce(a2), gl_acc192_reduce(a3),
              gl_acc192_reduce(a4)};
    }
    sums0[threadIdx.y][threadIdx.x] = s0;
    sums1[threadIdx.y][threadIdx.x] = s1;
    __syncthreads();

    for (unsigned int stride = V7_INTERP_LANES / 2; stride > 0; stride >>= 1) {
        if (threadIdx.y < stride) {
            sums0[threadIdx.y][threadIdx.x] =
                ext5_add(sums0[threadIdx.y][threadIdx.x],
                         sums0[threadIdx.y + stride][threadIdx.x]);
            if (d.inv1 != nullptr) {
                sums1[threadIdx.y][threadIdx.x] =
                    ext5_add(sums1[threadIdx.y][threadIdx.x],
                             sums1[threadIdx.y + stride][threadIdx.x]);
            }
        }
        __syncthreads();
    }
    if (threadIdx.y == 0 && col < d.width) {
        const size_t at = (d.row_begin / V7_INTERP_ROWS) * d.width + col;
        d.partial0[at] = sums0[0][threadIdx.x];
        if (d.inv1 != nullptr) {
            d.partial1[at] = sums1[0][threadIdx.x];
        }
    }
}

__global__ void v7_finish_lde_interpolation_blocks_kernel(
    const V7InterpolationFinishDesc* __restrict__ finishes) {
    const V7InterpolationFinishDesc d = finishes[blockIdx.x];
    extern __shared__ uint64_t shared_raw[];
    Ext5* sums = reinterpret_cast<Ext5*>(shared_raw);
    Ext5 sum = ext5_zero();
    for (size_t row = threadIdx.x; row < d.partial_rows; row += blockDim.x) {
        sum = ext5_add(sum, d.partials[row * d.width + d.column]);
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
        *d.output = ext5_mul(sums[0], d.scale);
    }
}

// Precomputes `out[r] = u^r` for `0 <= r < height` in 32-row segments (1 pass,
// ~0.2 ms for h = 2^21), eliminating redundant per-tile `v7_ext5_pow` across
// all columns and matrices sharing `(height, u)`!
__global__ void v7_init_ext5_powers_kernel(Ext5* __restrict__ out, size_t height, Ext5 u) {
    constexpr size_t SEG = 32U;
    const size_t segs = (height + SEG - 1U) / SEG;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t seg = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         seg < segs; seg += stride) {
        const size_t first = seg * SEG;
        const size_t end = first + SEG < height ? first + SEG : height;
        Ext5 p = v7_ext5_pow(u, static_cast<uint64_t>(first));
        for (size_t r = first; r < end; ++r) {
            out[r] = p;
            p = ext5_mul(p, u);
        }
    }
}

__device__ __forceinline__ Ext5 v7_warp_reduce_ext5(Ext5 v) {
#pragma unroll
    for (int offset = 16; offset > 0; offset >>= 1) {
        Ext5 other;
        other.c0 = __shfl_down_sync(0xffffffffU, v.c0, offset);
        other.c1 = __shfl_down_sync(0xffffffffU, v.c1, offset);
        other.c2 = __shfl_down_sync(0xffffffffU, v.c2, offset);
        other.c3 = __shfl_down_sync(0xffffffffU, v.c3, offset);
        other.c4 = __shfl_down_sync(0xffffffffU, v.c4, offset);
        v = ext5_add(v, other);
    }
    return v;
}

// Column-major fast path for direct OOD evaluation of 1x shifted coefficients:
// block(32, 8) = 8 warps = 8 columns, lane `tx` reads 32 consecutive rows
// (100% coalesced 256B loads + warp-shuffle reduction, ONLY 2.5 KiB SMEM -> 100% occupancy!).
__global__ void v7_eval_shifted_coeffs_colmajor_kernel(
    const V7ShiftedEvalBlockDesc* __restrict__ blocks) {
    const V7ShiftedEvalBlockDesc d = blocks[blockIdx.x];
    const size_t tile_idx = d.row_begin / V7_SHIFTED_EVAL_ROWS;
    __shared__ Ext5 s_w0[32];
    __shared__ Ext5 s_w1[32];
    const unsigned int tx = threadIdx.x;
    const unsigned int ty = threadIdx.y;
    const size_t col = d.column_begin + ty;
    const bool col_valid = (col < d.width);
    const uint64_t* col_ptr = col_valid ? (d.values + col * d.col_stride) : nullptr;

    GlAcc192 a0 = gl_acc192_zero(), a1 = gl_acc192_zero(),
             a2 = gl_acc192_zero(), a3 = gl_acc192_zero(),
             a4 = gl_acc192_zero();
    GlAcc192 b0 = gl_acc192_zero(), b1 = gl_acc192_zero(),
             b2 = gl_acc192_zero(), b3 = gl_acc192_zero(),
             b4 = gl_acc192_zero();

    for (size_t rb = d.row_begin; rb < d.row_end; rb += 32U) {
        const size_t r = rb + tx;
        const bool r_valid = (r < d.row_end);
        if (ty == 0U && r_valid) {
            s_w0[tx] = d.u0_pows[r];
        } else if (ty == 1U && d.has_p1 && r_valid) {
            s_w1[tx] = d.u1_pows[r];
        }
        __syncthreads();
        if (col_valid && r_valid) {
            const uint64_t v = gl_canonicalize(__ldg(col_ptr + r));
            const Ext5 w0 = s_w0[tx];
            gl_acc192_madd(a0, w0.c0, v);
            gl_acc192_madd(a1, w0.c1, v);
            gl_acc192_madd(a2, w0.c2, v);
            gl_acc192_madd(a3, w0.c3, v);
            gl_acc192_madd(a4, w0.c4, v);
            if (d.has_p1) {
                const Ext5 w1 = s_w1[tx];
                gl_acc192_madd(b0, w1.c0, v);
                gl_acc192_madd(b1, w1.c1, v);
                gl_acc192_madd(b2, w1.c2, v);
                gl_acc192_madd(b3, w1.c3, v);
                gl_acc192_madd(b4, w1.c4, v);
            }
        }
        __syncthreads();
    }
    if (col_valid) {
        Ext5 s0 = {gl_acc192_reduce(a0), gl_acc192_reduce(a1),
                   gl_acc192_reduce(a2), gl_acc192_reduce(a3),
                   gl_acc192_reduce(a4)};
        s0 = v7_warp_reduce_ext5(s0);
        if (tx == 0U) {
            d.partial0[tile_idx * d.width + col] = s0;
        }
        if (d.has_p1) {
            Ext5 s1 = {gl_acc192_reduce(b0), gl_acc192_reduce(b1),
                       gl_acc192_reduce(b2), gl_acc192_reduce(b3),
                       gl_acc192_reduce(b4)};
            s1 = v7_warp_reduce_ext5(s1);
            if (tx == 0U) {
                d.partial1[tile_idx * d.width + col] = s1;
            }
        }
    }
}

// Row-major direct OOD evaluation of 1x shifted coefficients using precomputed
// `u0_pows` / `u1_pows` (ZERO per-tile `v7_ext5_pow`!).
__global__ void v7_eval_shifted_coeffs_blocks_kernel(
    const V7ShiftedEvalBlockDesc* __restrict__ blocks) {
    const V7ShiftedEvalBlockDesc d = blocks[blockIdx.x];
    const size_t tile_idx = d.row_begin / V7_SHIFTED_EVAL_ROWS;

    // Row-major path: block(32, 8) processes 32 cols x V7_SHIFTED_EVAL_ROWS in
    // 256-row SMEM weight strips loaded coalesced from precomputed `u0_pows/u1_pows`.
    __shared__ Ext5 sums0[V7_INTERP_LANES][V7_INTERP_COLUMNS];
    __shared__ Ext5 sums1[V7_INTERP_LANES][V7_INTERP_COLUMNS];
    __shared__ Ext5 weights0[V7_INTERP_ROWS];
    __shared__ Ext5 weights1[V7_INTERP_ROWS];

    const size_t linear =
        static_cast<size_t>(threadIdx.y) * V7_INTERP_COLUMNS + threadIdx.x;
    const size_t col = d.column_begin + threadIdx.x;
    const bool col_valid = (col < d.width);

    GlAcc192 a0 = gl_acc192_zero(), a1 = gl_acc192_zero(),
             a2 = gl_acc192_zero(), a3 = gl_acc192_zero(),
             a4 = gl_acc192_zero();
    GlAcc192 b0 = gl_acc192_zero(), b1 = gl_acc192_zero(),
             b2 = gl_acc192_zero(), b3 = gl_acc192_zero(),
             b4 = gl_acc192_zero();

    for (size_t rb = d.row_begin; rb < d.row_end; rb += V7_INTERP_ROWS) {
        const size_t re =
            rb + V7_INTERP_ROWS < d.row_end ? rb + V7_INTERP_ROWS : d.row_end;
        if (rb + linear < re) {
            weights0[linear] = d.u0_pows[rb + linear];
            if (d.has_p1) {
                weights1[linear] = d.u1_pows[rb + linear];
            }
        }
        __syncthreads();
        if (col_valid) {
            if (d.has_p1) {
                for (size_t row = rb + threadIdx.y; row < re;
                     row += V7_INTERP_LANES) {
                    const uint64_t v = gl_canonicalize(__ldg(d.values + row * d.width + col));
                    const size_t wi = row - rb;
                    const Ext5 w0 = weights0[wi];
                    const Ext5 w1 = weights1[wi];
                    gl_acc192_madd(a0, w0.c0, v);
                    gl_acc192_madd(a1, w0.c1, v);
                    gl_acc192_madd(a2, w0.c2, v);
                    gl_acc192_madd(a3, w0.c3, v);
                    gl_acc192_madd(a4, w0.c4, v);
                    gl_acc192_madd(b0, w1.c0, v);
                    gl_acc192_madd(b1, w1.c1, v);
                    gl_acc192_madd(b2, w1.c2, v);
                    gl_acc192_madd(b3, w1.c3, v);
                    gl_acc192_madd(b4, w1.c4, v);
                }
            } else {
                for (size_t row = rb + threadIdx.y; row < re;
                     row += V7_INTERP_LANES) {
                    const uint64_t v = gl_canonicalize(__ldg(d.values + row * d.width + col));
                    const Ext5 w0 = weights0[row - rb];
                    gl_acc192_madd(a0, w0.c0, v);
                    gl_acc192_madd(a1, w0.c1, v);
                    gl_acc192_madd(a2, w0.c2, v);
                    gl_acc192_madd(a3, w0.c3, v);
                    gl_acc192_madd(a4, w0.c4, v);
                }
            }
        }
        __syncthreads();
    }

    Ext5 s0 = ext5_zero();
    Ext5 s1 = ext5_zero();
    if (col_valid) {
        s0 = {gl_acc192_reduce(a0), gl_acc192_reduce(a1),
              gl_acc192_reduce(a2), gl_acc192_reduce(a3),
              gl_acc192_reduce(a4)};
        if (d.has_p1) {
            s1 = {gl_acc192_reduce(b0), gl_acc192_reduce(b1),
                  gl_acc192_reduce(b2), gl_acc192_reduce(b3),
                  gl_acc192_reduce(b4)};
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
            if (d.has_p1) {
                sums1[threadIdx.y][threadIdx.x] =
                    ext5_add(sums1[threadIdx.y][threadIdx.x],
                             sums1[threadIdx.y + stride][threadIdx.x]);
            }
        }
        __syncthreads();
    }
    if (threadIdx.y == 0 && col_valid) {
        const size_t at = tile_idx * d.width + col;
        d.partial0[at] = sums0[0][threadIdx.x];
        if (d.has_p1) {
            d.partial1[at] = sums1[0][threadIdx.x];
        }
    }
}

__global__ void v7_interpolate_chunk_tile_1pt_kernel(
    const uint64_t* __restrict__ chunk_values, const uint64_t* __restrict__ coset,
    const Ext5* __restrict__ inv0, Ext5* __restrict__ partial0,
    size_t width, size_t row_start, size_t row_count) {
    __shared__ Ext5 sums0[V7_INTERP_LANES][V7_INTERP_COLUMNS];
    __shared__ Ext5 weights0[V7_INTERP_ROWS_1PT];

    const size_t row_tile = static_cast<size_t>(blockIdx.x);
    const size_t local_begin = row_tile * V7_INTERP_ROWS_1PT;
    const size_t local_end =
        local_begin + V7_INTERP_ROWS_1PT < row_count ? local_begin + V7_INTERP_ROWS_1PT : row_count;
    const size_t col = static_cast<size_t>(blockIdx.y) * V7_INTERP_COLUMNS + threadIdx.x;
    const size_t linear = static_cast<size_t>(threadIdx.y) * V7_INTERP_COLUMNS + threadIdx.x;

    for (size_t off = linear; local_begin + off < local_end;
         off += V7_INTERP_COLUMNS * V7_INTERP_LANES) {
        const size_t global_row = row_start + local_begin + off;
        const uint64_t x = __ldg(coset + global_row);
        weights0[off] = ext5_mul_base(inv0[global_row], x);
    }
    __syncthreads();

    GlAcc192 a0[5] = {gl_acc192_zero(), gl_acc192_zero(), gl_acc192_zero(),
                      gl_acc192_zero(), gl_acc192_zero()};
    if (col < width) {
        for (size_t local = local_begin + threadIdx.y; local < local_end;
             local += V7_INTERP_LANES) {
            const uint64_t v = gl_canonicalize(__ldg(chunk_values + local * width + col));
            const Ext5 w0 = weights0[local - local_begin];
            gl_acc192_madd(a0[0], w0.c0, v);
            gl_acc192_madd(a0[1], w0.c1, v);
            gl_acc192_madd(a0[2], w0.c2, v);
            gl_acc192_madd(a0[3], w0.c3, v);
            gl_acc192_madd(a0[4], w0.c4, v);
        }
    }
    sums0[threadIdx.y][threadIdx.x] = {
        gl_acc192_reduce(a0[0]), gl_acc192_reduce(a0[1]),
        gl_acc192_reduce(a0[2]), gl_acc192_reduce(a0[3]),
        gl_acc192_reduce(a0[4]),
    };
    __syncthreads();

    for (unsigned int stride = V7_INTERP_LANES / 2; stride > 0; stride >>= 1) {
        if (threadIdx.y < stride) {
            sums0[threadIdx.y][threadIdx.x] =
                ext5_add(sums0[threadIdx.y][threadIdx.x],
                         sums0[threadIdx.y + stride][threadIdx.x]);
        }
        __syncthreads();
    }
    if (threadIdx.y == 0 && col < width) {
        partial0[row_tile * width + col] = sums0[0][threadIdx.x];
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

    GlAcc192 a0[5] = {gl_acc192_zero(), gl_acc192_zero(), gl_acc192_zero(),
                      gl_acc192_zero(), gl_acc192_zero()};
    GlAcc192 a1[5] = {gl_acc192_zero(), gl_acc192_zero(), gl_acc192_zero(),
                      gl_acc192_zero(), gl_acc192_zero()};
    if (col < width) {
        for (size_t local = local_begin + threadIdx.y; local < local_end;
             local += V7_INTERP_LANES) {
            const uint64_t v = gl_canonicalize(__ldg(chunk_values + local * width + col));
            const Ext5 w0 = weights0[local - local_begin];
            gl_acc192_madd(a0[0], w0.c0, v);
            gl_acc192_madd(a0[1], w0.c1, v);
            gl_acc192_madd(a0[2], w0.c2, v);
            gl_acc192_madd(a0[3], w0.c3, v);
            gl_acc192_madd(a0[4], w0.c4, v);
            if (inv1 != nullptr) {
                const Ext5 w1 = weights1[local - local_begin];
                gl_acc192_madd(a1[0], w1.c0, v);
                gl_acc192_madd(a1[1], w1.c1, v);
                gl_acc192_madd(a1[2], w1.c2, v);
                gl_acc192_madd(a1[3], w1.c3, v);
                gl_acc192_madd(a1[4], w1.c4, v);
            }
        }
    }
    const Ext5 s0 = {gl_acc192_reduce(a0[0]), gl_acc192_reduce(a0[1]),
                     gl_acc192_reduce(a0[2]), gl_acc192_reduce(a0[3]),
                     gl_acc192_reduce(a0[4])};
    const Ext5 s1 = (inv1 != nullptr)
                        ? Ext5{gl_acc192_reduce(a1[0]), gl_acc192_reduce(a1[1]),
                               gl_acc192_reduce(a1[2]), gl_acc192_reduce(a1[3]),
                               gl_acc192_reduce(a1[4])}
                        : ext5_zero();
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

// Coalesced 1-thread-per-row fused multi-matrix resident opening reduction over Fp^5.
// Processes ALL matrices at the same `(reduced, height, row_start)` in ONE kernel launch:
//   - 100% coalesced 128-byte global matrix loads across 32x16 bank-conflict-free SMEM tiles
//   - 192-bit deferred accumulation (only 5 Goldilocks reductions per matrix row!)
//   - Reads `inv_denoms` and reads+writes `output` EXACTLY ONCE across all matrices in the group!
constexpr unsigned int V7_REDUCE_WARPS = 4;
constexpr unsigned int V7_REDUCE_THREADS = V7_REDUCE_WARPS * 32U;
constexpr unsigned int V7_REDUCE_COL_TILE = 16;

template <int NumPts>
__global__ void v7_accumulate_reduced_opening_multi_kernel(
    Ext5* __restrict__ output,
    const V7ReduceMatrixDesc* __restrict__ mats, size_t mat_count,
    size_t height, size_t row_start,
    const Ext5* __restrict__ inv_denoms_base,
    const Ext5* __restrict__ col_weights, V7ReduceGroupPts group_pts) {
    __shared__ uint64_t tile[V7_REDUCE_WARPS][32][V7_REDUCE_COL_TILE + 1];
    const unsigned int warp_in_block = threadIdx.x >> 5;
    const unsigned int lane = threadIdx.x & 31U;
    const unsigned int r_sub = lane >> 4;
    const unsigned int c_sub = lane & 15U;
    const size_t global_warp =
        static_cast<size_t>(blockIdx.x) * V7_REDUCE_WARPS + warp_in_block;
    const size_t warp_stride =
        static_cast<size_t>(gridDim.x) * V7_REDUCE_WARPS;

    for (size_t row_base = global_warp * 32U; row_base < height;
         row_base += warp_stride * 32U) {
        const size_t rem = height - row_base;
        const unsigned int rows_valid =
            rem < 32U ? static_cast<unsigned int>(rem) : 32U;

        Ext5 pt_acc[NumPts];
#pragma unroll
        for (int p = 0; p < NumPts; ++p) {
            pt_acc[p] = ext5_zero();
        }

        for (size_t m = 0; m < mat_count; ++m) {
            const uint64_t* values = mats[m].values;
            const size_t width = mats[m].width;
            const uint32_t pt_mask = mats[m].pt_mask;

            GlAcc192 a0 = gl_acc192_zero();
            GlAcc192 a1 = gl_acc192_zero();
            GlAcc192 a2 = gl_acc192_zero();
            GlAcc192 a3 = gl_acc192_zero();
            GlAcc192 a4 = gl_acc192_zero();

            if (width <= 4U) {
                if (lane < rows_valid) {
                    const uint64_t* row_ptr = values + (row_base + lane) * width;
                    for (size_t c = 0; c < width; ++c) {
                        const uint64_t v = __ldg(row_ptr + c);
                        const Ext5 w = col_weights[c];
                        gl_acc192_madd(a0, w.c0, v);
                        gl_acc192_madd(a1, w.c1, v);
                        gl_acc192_madd(a2, w.c2, v);
                        gl_acc192_madd(a3, w.c3, v);
                        gl_acc192_madd(a4, w.c4, v);
                    }
                }
            } else {
                for (size_t c_base = 0; c_base < width; c_base += V7_REDUCE_COL_TILE) {
                    const size_t c_rem = width - c_base;
                    const unsigned int c_len =
                        c_rem < V7_REDUCE_COL_TILE ? static_cast<unsigned int>(c_rem)
                                                   : V7_REDUCE_COL_TILE;
                    const uint64_t* tile_base = values + row_base * width + c_base;
                    if (c_sub < c_len) {
                        for (unsigned int r = r_sub; r < rows_valid; r += 2U) {
                            tile[warp_in_block][r][c_sub] =
                                __ldg(tile_base + r * width + c_sub);
                        }
                    }
                    __syncwarp();
                    if (lane < rows_valid) {
                        for (unsigned int k = 0; k < c_len; ++k) {
                            const uint64_t v = tile[warp_in_block][lane][k];
                            const Ext5 w = col_weights[c_base + k];
                            gl_acc192_madd(a0, w.c0, v);
                            gl_acc192_madd(a1, w.c1, v);
                            gl_acc192_madd(a2, w.c2, v);
                            gl_acc192_madd(a3, w.c3, v);
                            gl_acc192_madd(a4, w.c4, v);
                        }
                    }
                    __syncwarp();
                }
            }

            if (lane < rows_valid) {
                const Ext5 compressed = {
                    gl_acc192_reduce(a0), gl_acc192_reduce(a1),
                    gl_acc192_reduce(a2), gl_acc192_reduce(a3),
                    gl_acc192_reduce(a4),
                };
#pragma unroll
                for (int p = 0; p < NumPts; ++p) {
                    if ((pt_mask & (1U << p)) != 0U) {
                        pt_acc[p] = ext5_add(
                            pt_acc[p], ext5_mul(mats[m].offsets[p], compressed));
                    }
                }
            }
        }

        if (lane < rows_valid) {
            const size_t row = row_base + lane;
            const size_t inv_row = row_start + row;
            Ext5 acc = output[row];
#pragma unroll
            for (int p = 0; p < NumPts; ++p) {
                const Ext5 diff = ext5_sub(group_pts.const_y_sum[p], pt_acc[p]);
                const Ext5 inv = inv_denoms_base[group_pts.inv_offsets[p] + inv_row];
                acc = ext5_add(acc, ext5_mul(diff, inv));
            }
            output[row] = acc;
        }
    }
}

template <int NumPts>
cudaError_t v7_launch_reduce_multi_kernel(
    Ext5* output, const V7ReduceMatrixDesc* dev_mats, size_t mat_count,
    size_t height, size_t row_start, const Ext5* inv_denoms,
    const Ext5* col_weights, const V7ReduceGroupPts& group_pts) {
    const size_t warps_needed = (height + 31U) >> 5;
    const size_t blocks_needed =
        (warps_needed + V7_REDUCE_WARPS - 1U) / V7_REDUCE_WARPS;
    const unsigned int grid = static_cast<unsigned int>(
        blocks_needed < V7_MAX_BLOCKS ? blocks_needed : V7_MAX_BLOCKS);
    v7_accumulate_reduced_opening_multi_kernel<NumPts><<<
        grid, V7_REDUCE_THREADS, 0, cudaStreamPerThread>>>(
        output, dev_mats, mat_count, height, row_start, inv_denoms,
        col_weights, group_pts);
    return cudaGetLastError();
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
    Ext5 delta_val, const Ext5* __restrict__ delta_rows, bool logup_use_first,
    size_t quotient_size, size_t next_step,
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
                            const Ext5 eff_delta = delta_rows ? delta_rows[sr] : delta_val;
                            const uint64_t boundary_sel = logup_use_first ? sel_first : sel_last;
                            const Ext5 injection = ext5_mul_base(eff_delta, boundary_sel);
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
            const Ext5 eff_delta = delta_rows ? delta_rows[sr] : delta_val;
            const uint64_t boundary_sel = logup_use_first ? sel_first : sel_last;
            const Ext5 injection = ext5_mul_base(eff_delta, boundary_sel);
            const Ext5 c = ext5_add(
                ext5_sub(ext5_load(s2_next), ext5_load(s2_cur)), injection);
            v7_accumulate_ext5_constraint(acc, c, alpha, total_constraints, root_count);
        }
        const uint64_t inv = selectors[3 * quotient_size + row];
        output[row] = ext5_mul_base(acc, inv);
    }
}

// ============================================================================
// v7-zk Device CSPRNG, Interleaving, Telescoping Slicing & Fp^5 LogUp Kernels
// ============================================================================

// Samples 8 unbiased uniform Goldilocks elements `< GL_P` via keyed BLAKE2b-512
// counter-mode rejection sampling.
__device__ __forceinline__ void v7_csprng_sample_gl8(
    const V7ZkCsprngKeyState& key_state, uint64_t tag, uint64_t block_idx,
    uint64_t out[8]) {
    uint64_t ctr = 0ULL;
    blake2b512_csprng_block(key_state, tag, block_idx, ctr, out);
    // Rejection probability per word is (2^32 - 1) / 2^64 ~= 2.3e-10; almost
    // every block passes on ctr == 0 with zero extra compressions.
#pragma unroll
    for (unsigned int k = 0; k < 8; ++k) {
        if (out[k] >= GL_P) {
            uint64_t refill[8];
            unsigned int pos = 8U;
            while (out[k] >= GL_P) {
                if (pos == 8U) {
                    ++ctr;
                    blake2b512_csprng_block(key_state, tag, block_idx, ctr, refill);
                    pos = 0U;
                }
                out[k] = refill[pos++];
            }
        }
    }
}

// Fills `count` canonical uniform Goldilocks elements (8 per thread) directly on GPU.
__global__ void v7_zk_fill_csprng_kernel(
    uint64_t* __restrict__ dst, size_t count, V7ZkCsprngKeyState key_state,
    uint64_t tag) {
    const size_t blocks = (count + 7U) >> 3;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t blk = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         blk < blocks; blk += stride) {
        uint64_t words[8];
        v7_csprng_sample_gl8(key_state, tag, static_cast<uint64_t>(blk), words);
        const size_t base = blk << 3;
        const size_t rem = count - base;
        const size_t take = rem < 8U ? rem : 8U;
        for (size_t k = 0; k < take; ++k) {
            dst[base + k] = words[k];
        }
    }
}

// Interleaves 1x `src` (`height x width`) into even rows `2*r` of `dst`
// (`(2*height) x width`) and fills odd rows `2*r + 1` with GPU BLAKE2b-512 CSPRNG.
__global__ void v7_zk_interleave_1x_kernel(
    uint64_t* __restrict__ dst, const uint64_t* __restrict__ src,
    size_t height, size_t width, V7ZkCsprngKeyState key_state, uint64_t tag) {
    const size_t total = height * width;
    const size_t blocks = (total + 7U) >> 3;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t blk = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         blk < blocks; blk += stride) {
        uint64_t rnd[8];
        v7_csprng_sample_gl8(key_state, tag, static_cast<uint64_t>(blk), rnd);
        const size_t base = blk << 3;
        const size_t rem = total - base;
        const size_t take = rem < 8U ? rem : 8U;
        for (size_t k = 0; k < take; ++k) {
            const size_t idx = base + k;
            const size_t r = idx / width;
            const size_t c = idx - r * width;
            dst[(2 * r) * width + c] = src ? gl_canonicalize(src[idx]) : 0ULL;
            dst[(2 * r + 1) * width + c] = rnd[k];
        }
    }
}

// Same as `v7_zk_interleave_1x_kernel`, optionally adding `row0_delta` (Ext5)
// to every group slot in row 0 (`apply_first_row_delta_shift`) for multi-circuit
// `v7-zk` Stage-2 boundary masking!
__global__ void v7_zk_interleave_stage2_kernel(
    uint64_t* __restrict__ dst, const uint64_t* __restrict__ src,
    size_t height, size_t width, bool apply_shift,
    const Ext5* __restrict__ row0_delta_ptr, V7ZkCsprngKeyState key_state,
    uint64_t tag) {
    const size_t total = height * width;
    const size_t blocks = (total + 7U) >> 3;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    const Ext5 delta = apply_shift ? *row0_delta_ptr : ext5_zero();
    const uint64_t d_coords[5] = {delta.c0, delta.c1, delta.c2, delta.c3, delta.c4};
    for (size_t blk = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         blk < blocks; blk += stride) {
        uint64_t rnd[8];
        v7_csprng_sample_gl8(key_state, tag, static_cast<uint64_t>(blk), rnd);
        const size_t base = blk << 3;
        const size_t rem = total - base;
        const size_t take = rem < 8U ? rem : 8U;
        for (size_t k = 0; k < take; ++k) {
            const size_t idx = base + k;
            const size_t r = idx / width;
            const size_t c = idx - r * width;
            uint64_t v = src ? gl_canonicalize(src[idx]) : 0ULL;
            if (apply_shift && r == 0) {
                v = gl_canonical_add(v, d_coords[c % 5U]);
            }
            dst[(2 * r) * width + c] = v;
            dst[(2 * r + 1) * width + c] = rnd[k];
        }
    }
}

// Telescoping half-stride `v7-zk` quotient slice gather directly on GPU:
// reads forward-DFT storage at `transformed = values + 2 * 5 * quotient_size`
// and writes `low_rows` `[0..n)` and `high_rows` `[n..2n)` into `values` with
// register-only on-the-fly `BLAKE2b-512` blinding polynomials `tilde_rho`.
__global__ void v7_gather_shifted_quotient_slices_zk_kernel(
    uint64_t* __restrict__ values, const uint64_t* __restrict__ transformed,
    const uint64_t* __restrict__ weights, size_t quotient_size,
    size_t trace_height, size_t num_slices, uint64_t gen_n,
    V7ZkCsprngKeyState csprng_key, uint64_t circuit_tag) {
    const unsigned int log_qsize =
        static_cast<unsigned int>(__ffsll(quotient_size) - 1);
    const size_t width = num_slices * 5U;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < trace_height; row += stride) {
        uint64_t prev_rho[5] = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
        uint64_t* low_row = values + row * width;
        uint64_t* high_row = values + (trace_height + row) * width;
        for (size_t s = 0; s < num_slices; ++s) {
            const size_t j = s * trace_height + row;
            const size_t neg = (quotient_size - j) & (quotient_size - 1);
            const size_t src_idx = v7_reverse_low_bits(neg, log_qsize);
            const uint64_t w = weights[s];
            const uint64_t* src = transformed + src_idx * 5U;
#pragma unroll
            for (unsigned int c = 0; c < 5U; ++c) {
                const uint64_t prod = gl_mul(src[c], w);
                low_row[s * 5U + c] =
                    s == 0 ? prod : gl_canonical_sub(prod, prev_rho[c]);
            }
            if (s + 1 < num_slices) {
                uint64_t rnd[8];
                v7_csprng_sample_gl8(
                    csprng_key, circuit_tag,
                    static_cast<uint64_t>(s * trace_height + row), rnd);
#pragma unroll
                for (unsigned int c = 0; c < 5U; ++c) {
                    high_row[s * 5U + c] = gl_mul(gen_n, rnd[c]);
                    prev_rho[c] = rnd[c];
                }
            } else {
#pragma unroll
                for (unsigned int c = 0; c < 5U; ++c) {
                    high_row[s * 5U + c] = 0ULL;
                }
            }
        }
    }
}

// Fp^5 LogUp lookup message evaluation directly from host-uploaded LookupValues.
__global__ void v7_lookup_messages_direct_kernel(
    Ext5* __restrict__ adjugates, uint64_t* __restrict__ norms,
    const uint64_t* __restrict__ multiplicities,
    const uint64_t* __restrict__ args, const size_t* __restrict__ arg_offsets,
    size_t row_count, size_t num_lookups, size_t args_width, Ext5 beta,
    Ext5 gamma) {
    const size_t count = row_count * num_lookups;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t idx = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         idx < count; idx += stride) {
        if (gl_canonicalize(multiplicities[idx]) == 0ULL) {
            adjugates[idx] = ext5_zero();
            norms[idx] = 1ULL;
            continue;
        }
        const size_t row = idx / num_lookups;
        const size_t lookup = idx - row * num_lookups;
        Ext5 fp = ext5_zero();
        for (size_t j = arg_offsets[lookup + 1]; j > arg_offsets[lookup]; --j) {
            fp = ext5_add_base(ext5_mul(fp, gamma),
                               args[row * args_width + (j - 1)]);
        }
        const Ext5 msg = ext5_add(beta, fp);
        ext5_adjugate_and_norm(msg, adjugates[idx], norms[idx]);
    }
}

// Fp^5 LogUp lookup message evaluation directly from resident 1x traces via the
// compiled lookup prefix DAG (zero LookupValues host materialization/upload!).
template <bool UseGlobal>
__global__ void v7_lookup_messages_graph_kernel(
    Ext5* __restrict__ adjugates, uint64_t* __restrict__ norms,
    uint64_t* __restrict__ multiplicities,
    const V7ConstraintNode* __restrict__ nodes, size_t node_count,
    size_t slot_count, const V7ConstraintLookup* __restrict__ lookups,
    size_t lookup_count, const uint32_t* __restrict__ lookup_args,
    const uint64_t* __restrict__ prep_trace, size_t prep_width,
    bool prep_is_chunk, const uint64_t* __restrict__ main_trace,
    size_t main_width, bool main_is_chunk, bool main_zk_interleaved,
    Ext5 beta, Ext5 gamma, size_t height, size_t row_start, size_t row_count,
    uint64_t* __restrict__ global_scratch) {
    extern __shared__ uint64_t shared_values[];
    const size_t lane = threadIdx.x;
    const size_t tile = blockDim.x;
    uint64_t* __restrict__ values =
        UseGlobal ? (global_scratch +
                     static_cast<size_t>(blockIdx.x) * slot_count * tile)
                  : shared_values;
    for (size_t local_row = static_cast<size_t>(blockIdx.x) * tile + lane;
         local_row < row_count; local_row += static_cast<size_t>(gridDim.x) * tile) {
        const size_t row = row_start + local_row;
        const size_t next = (row + 1) & (height - 1);
        const size_t prep_cur_r = prep_is_chunk ? local_row : row;
        const size_t prep_next_r = prep_is_chunk ? local_row + 1 : next;
        const size_t main_cur_r =
            main_is_chunk ? local_row : (main_zk_interleaved ? (row << 1) : row);
        const size_t main_next_r =
            main_is_chunk ? local_row + 1 : (main_zk_interleaved ? (next << 1) : next);
        const uint64_t* prep_cur =
            prep_trace ? prep_trace + prep_cur_r * prep_width : nullptr;
        const uint64_t* prep_next =
            prep_trace ? prep_trace + prep_next_r * prep_width : nullptr;
        const uint64_t* main_cur = main_trace + main_cur_r * main_width;
        const uint64_t* main_next = main_trace + main_next_r * main_width;

        size_t next_lookup = 0;
        uint32_t next_lookup_node =
            lookup_count > 0 ? __ldg(&lookups[0].emit_after) : 0xffffffffU;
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
                            default: ptr = main_next; break;
                        }
                        v = gl_canonicalize(__ldg(ptr + n.a));
                        break;
                    }
                    case 2U: v = 0ULL; break;
                    case 3U: v = static_cast<uint64_t>(row == 0); break;
                    case 4U: v = static_cast<uint64_t>(row + 1 == height); break;
                    default: v = static_cast<uint64_t>(row + 1 != height); break;
                }
            }
            values[static_cast<size_t>(n.out) * tile + lane] = v;
            if (i == next_lookup_node) {
                do {
                    const V7ConstraintLookup l = lookups[next_lookup++];
                    const size_t index = local_row * lookup_count + l.output;
                    const uint64_t mult =
                        values[static_cast<size_t>(l.multiplicity) * tile + lane];
                    multiplicities[index] = mult;
                    if (mult == 0ULL) {
                        adjugates[index] = ext5_zero();
                        norms[index] = 1ULL;
                    } else {
                        Ext5 fp = ext5_zero();
                        for (size_t k = l.arg_count; k > 0; --k) {
                            const uint32_t arg_slot =
                                __ldg(lookup_args + l.arg_start + (k - 1));
                            fp = ext5_add_base(
                                ext5_mul(fp, gamma),
                                values[static_cast<size_t>(arg_slot) * tile + lane]);
                        }
                        const Ext5 msg = ext5_add(beta, fp);
                        ext5_adjugate_and_norm(msg, adjugates[index], norms[index]);
                    }
                } while (next_lookup < lookup_count &&
                         __ldg(&lookups[next_lookup].emit_after) == i);
                next_lookup_node =
                    next_lookup < lookup_count ? __ldg(&lookups[next_lookup].emit_after)
                                               : 0xffffffffU;
            }
        }
    }
}

__global__ void v7_lookup_group_deltas_kernel(
    Ext5* __restrict__ output, const uint64_t* __restrict__ multiplicities,
    const Ext5* __restrict__ adjugates, const uint64_t* __restrict__ norm_inverses,
    size_t row_count, size_t num_lookups, size_t group_size) {
    const size_t slots = (num_lookups + group_size - 1) / group_size;
    const size_t total = row_count * slots;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t idx = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         idx < total; idx += stride) {
        const size_t row = idx / slots;
        const size_t slot = idx - row * slots;
        const size_t begin = slot * group_size;
        const size_t end =
            begin + group_size < num_lookups ? begin + group_size : num_lookups;
        Ext5 delta = ext5_zero();
        for (size_t l = begin; l < end; ++l) {
            const size_t mi = row * num_lookups + l;
            const uint64_t scale = gl_mul(multiplicities[mi], norm_inverses[mi]);
            delta = ext5_fmadd_base(delta, adjugates[mi], scale);
        }
        output[idx] = delta;
    }
}

__global__ void v7_scan_ext5_blocks_kernel(
    Ext5* __restrict__ output, Ext5* __restrict__ sums,
    const Ext5* __restrict__ input, size_t count) {
    extern __shared__ uint64_t shared_raw[];
    Ext5* scan_vals = reinterpret_cast<Ext5*>(shared_raw);
    const size_t idx = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const Ext5 own = idx < count ? input[idx] : ext5_zero();
    scan_vals[threadIdx.x] = own;
    __syncthreads();
    for (unsigned int stride = 1; stride < blockDim.x; stride <<= 1) {
        Ext5 prior = ext5_zero();
        if (threadIdx.x >= stride) prior = scan_vals[threadIdx.x - stride];
        __syncthreads();
        if (threadIdx.x >= stride) {
            scan_vals[threadIdx.x] = ext5_add(scan_vals[threadIdx.x], prior);
        }
        __syncthreads();
    }
    if (idx < count) output[idx] = ext5_sub(scan_vals[threadIdx.x], own);
    if (threadIdx.x == blockDim.x - 1) sums[blockIdx.x] = scan_vals[threadIdx.x];
}

__global__ void v7_add_scan_ext5_offsets_kernel(
    Ext5* __restrict__ values, const Ext5* __restrict__ offsets, size_t count) {
    const size_t idx = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (idx < count) values[idx] = ext5_add(values[idx], offsets[blockIdx.x]);
}

__global__ void v7_compute_scan_total_kernel(
    Ext5* __restrict__ total_out, const Ext5* __restrict__ last_scan,
    const Ext5* __restrict__ last_delta) {
    if (blockIdx.x == 0 && threadIdx.x == 0) {
        *total_out = ext5_add(*last_scan, *last_delta);
    }
}

cudaError_t v7_exclusive_scan_ext5(Ext5* output, const Ext5* input, size_t count) {
    const size_t blocks = (count + V7_THREADS - 1) / V7_THREADS;
    Ext5* sums = nullptr;
    Ext5* offsets = nullptr;
    cudaError_t status =
        v7_malloc(reinterpret_cast<void**>(&sums), blocks * sizeof(Ext5));
    if (status == cudaSuccess) {
        v7_scan_ext5_blocks_kernel<<<static_cast<unsigned int>(blocks), V7_THREADS,
                                     V7_THREADS * sizeof(Ext5),
                                     cudaStreamPerThread>>>(
            output, sums, input, count);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess && blocks > 1) {
        status = v7_malloc(reinterpret_cast<void**>(&offsets),
                           blocks * sizeof(Ext5));
    }
    if (status == cudaSuccess && blocks > 1) {
        status = v7_exclusive_scan_ext5(offsets, sums, blocks);
    }
    if (status == cudaSuccess && blocks > 1) {
        v7_add_scan_ext5_offsets_kernel<<<static_cast<unsigned int>(blocks),
                                          V7_THREADS, 0, cudaStreamPerThread>>>(
            output, offsets, count);
        status = cudaGetLastError();
    }
    const cudaError_t f1 = v7_free(offsets);
    const cudaError_t f2 = v7_free(sums);
    if (status == cudaSuccess) status = f1;
    if (status == cudaSuccess) status = f2;
    return status;
}

// Helper to choose shared-memory vs global-scratch launch for `v7_evaluate_quotient_ext5_kernel`.
cudaError_t v7_launch_quotient_kernel(
    int device_id, Ext5* d_output, const V7ConstraintNode* d_nodes,
    size_t node_count, size_t slot_count, const V7QuotientRoot* d_roots,
    size_t root_count, const V7QuotientLookup* d_lookups, size_t lookup_count,
    const uint32_t* d_args, size_t group_size, const uint64_t* prep_ptr,
    size_t prep_w, const uint64_t* main_ptr, size_t main_w,
    const uint64_t* s2_ptr, size_t s2_w, const uint64_t* d_publics,
    const uint64_t* d_selectors, const uint64_t* d_alpha,
    size_t constraint_count, Ext5 delta_val, const Ext5* delta_rows,
    bool logup_use_first, size_t quotient_size, size_t next_step,
    uint64_t** d_scratch_out) {
    const size_t eff_slots = slot_count == 0 ? 1 : slot_count;
    const size_t bytes_per_thread = eff_slots * sizeof(uint64_t);
    int max_optin = 0;
    cudaError_t status = cudaDeviceGetAttribute(
        &max_optin, cudaDevAttrMaxSharedMemoryPerBlockOptin, device_id);
    size_t smem_budget = 48 * 1024;
    if (status == cudaSuccess && max_optin > 48 * 1024) {
        size_t target = static_cast<size_t>(max_optin) > 96 * 1024
                            ? 96 * 1024
                            : static_cast<size_t>(max_optin);
        if (cudaFuncSetAttribute(
                v7_evaluate_quotient_ext5_kernel<false>,
                cudaFuncAttributeMaxDynamicSharedMemorySize,
                static_cast<int>(target)) == cudaSuccess) {
            smem_budget = target;
        } else {
            (void)cudaGetLastError();
        }
    }
    status = cudaSuccess;
    size_t chosen_tile = 0;
    for (size_t candidate : {size_t(128), size_t(64), size_t(32)}) {
        if (candidate * bytes_per_thread <= smem_budget) {
            chosen_tile = candidate;
            break;
        }
    }
    if (chosen_tile != 0) {
        const size_t smem_bytes = chosen_tile * bytes_per_thread;
        const size_t blocks = std::min(
            (quotient_size + chosen_tile - 1) / chosen_tile,
            static_cast<size_t>(V7_MAX_BLOCKS));
        v7_evaluate_quotient_ext5_kernel<false>
            <<<static_cast<unsigned int>(blocks),
               static_cast<unsigned int>(chosen_tile), smem_bytes,
               cudaStreamPerThread>>>(
                d_output, d_nodes, node_count, eff_slots, d_roots, root_count,
                d_lookups, lookup_count, d_args, group_size, prep_ptr, prep_w,
                main_ptr, main_w, s2_ptr, s2_w, d_publics, d_selectors, d_alpha,
                constraint_count, delta_val, delta_rows, logup_use_first,
                quotient_size, next_step, nullptr);
        return cudaGetLastError();
    }
    constexpr size_t TILE = 128;
    const size_t blocks =
        std::min((quotient_size + TILE - 1) / TILE, size_t(256));
    status = v7_malloc(reinterpret_cast<void**>(d_scratch_out),
                       blocks * eff_slots * TILE * sizeof(uint64_t));
    if (status == cudaSuccess) {
        v7_evaluate_quotient_ext5_kernel<true>
            <<<static_cast<unsigned int>(blocks), static_cast<unsigned int>(TILE),
               0, cudaStreamPerThread>>>(
                d_output, d_nodes, node_count, eff_slots, d_roots, root_count,
                d_lookups, lookup_count, d_args, group_size, prep_ptr, prep_w,
                main_ptr, main_w, s2_ptr, s2_w, d_publics, d_selectors, d_alpha,
                constraint_count, delta_val, delta_rows, logup_use_first,
                quotient_size, next_step, *d_scratch_out);
        status = cudaGetLastError();
    }
    return status;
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

// Register-only PoW grinding kernel for 8-byte-aligned `tail_len <= 120`
// (`TailWordIdx = tail_len >> 3 ∈ 0..15`): compile-time indexing keeps all
// 16 message words `b0[16]` strictly in registers (ZERO local-memory spills!)
// and uses `blake2b512_compress_squeeze80_w0` with compile-time zero elision.
template <unsigned int TailWordIdx>
__global__ __launch_bounds__(V7_THREADS, 2) void v7_blake2b_grind_aligned_kernel(
    V7GrindPrefix prefix, uint64_t base, uint64_t count, uint64_t mask,
    unsigned long long* __restrict__ d_min_witness) {
    const uint64_t tid = static_cast<uint64_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const uint64_t stride =
        static_cast<uint64_t>(gridDim.x) * static_cast<uint64_t>(blockDim.x);
    const uint64_t t_lo = prefix.t_lo + static_cast<uint64_t>(TailWordIdx * 8U + 8U);
    const uint64_t t_hi = prefix.t_hi + (t_lo < prefix.t_lo ? 1ULL : 0ULL);

    uint32_t iter = 0U;
    for (uint64_t off = tid; off < count; off += stride, ++iter) {
        const uint64_t w = base + off;
        if ((iter & 7U) == 0U && iter > 0U &&
            w >= *reinterpret_cast<const volatile unsigned long long*>(d_min_witness)) {
            break;
        }
        uint64_t h[8];
#pragma unroll
        for (unsigned int i = 0; i < 8; ++i) h[i] = prefix.mid_h[i];

        uint64_t b0[16];
#pragma unroll
        for (unsigned int i = 0; i < 16; ++i) {
            b0[i] = (i == TailWordIdx) ? w : prefix.tail_words[i];
        }
        blake2b512_compress(h, b0, t_lo, t_hi, true);

        const uint64_t sq_w0 = blake2b512_compress_squeeze80_w0(
            prefix.squeeze_init, prefix.next_round_id, h);
        if ((sq_w0 & mask) == 0ULL) {
            atomicMin(d_min_witness, static_cast<unsigned long long>(w));
            break;
        }
    }
}

__global__ void v7_blake2b_grind_kernel(
    V7GrindPrefix prefix, uint64_t base, uint64_t count, uint64_t mask,
    unsigned long long* __restrict__ d_min_witness) {
    const uint64_t tid = static_cast<uint64_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const uint64_t stride =
        static_cast<uint64_t>(gridDim.x) * static_cast<uint64_t>(blockDim.x);

    uint32_t iter = 0U;
    for (uint64_t off = tid; off < count; off += stride, ++iter) {
        const uint64_t w = base + off;
        if ((iter & 7U) == 0U && iter > 0U &&
            w >= *reinterpret_cast<const volatile unsigned long long*>(d_min_witness)) {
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

        const uint64_t sq_w0 = blake2b512_compress_squeeze80_w0(
            prefix.squeeze_init, prefix.next_round_id, h);
        if ((sq_w0 & mask) == 0ULL) {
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

extern "C" int multi_stark_cuda_v7_hash_leaf_rows_subset(
    int device_id, uint64_t* host_digests, const void* const* lde_handles,
    size_t lde_count, size_t height, const uint64_t* row_indices,
    size_t num_rows, uint32_t leaf_domain_id, const uint8_t* salt_seed) {
    if (device_id < 0 || !host_digests || !lde_handles || lde_count == 0 ||
        !v7_is_power_of_two(height) || !row_indices || num_rows == 0 ||
        !v7_valid_domain(leaf_domain_id) ||
        !v7_product_fits(num_rows, V7_DIGEST_BYTES) ||
        !v7_product_fits(num_rows, sizeof(uint64_t)) ||
        !v7_product_fits(lde_count, sizeof(V7MatrixView))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t r = 0; r < num_rows; ++r) {
        if (row_indices[r] >= height) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    V7MatrixView* host_views = new (std::nothrow) V7MatrixView[lde_count];
    if (!host_views) return static_cast<int>(cudaErrorMemoryAllocation);
    size_t total_base_words = 0;
    for (size_t i = 0; i < lde_count; ++i) {
        const uint64_t* dev_ptr = nullptr;
        size_t lde_h = 0, lde_w = 0;
        if (!lde_handles[i] ||
            multi_stark_cuda_lde_inspect(lde_handles[i], &dev_ptr, &lde_h, &lde_w) != 0 ||
            !dev_ptr || lde_h != height || lde_w == 0) {
            delete[] host_views;
            return static_cast<int>(cudaErrorInvalidValue);
        }
        host_views[i] = {dev_ptr, lde_w, lde_w};
        total_base_words += lde_w;
    }

    cudaError_t status = cudaSetDevice(device_id);
    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    const size_t views_bytes = lde_count * sizeof(V7MatrixView);
    const size_t idx_bytes = num_rows * sizeof(uint64_t);
    const size_t dig_bytes = num_rows * V7_DIGEST_BYTES;
    const size_t off_idx = align64(views_bytes);
    const size_t off_dig = off_idx + align64(idx_bytes);
    const size_t total_bytes = off_dig + dig_bytes;

    uint8_t* dev_slab = nullptr;
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&dev_slab), total_bytes);
    }
    V7MatrixView* dev_views =
        dev_slab ? reinterpret_cast<V7MatrixView*>(dev_slab) : nullptr;
    uint64_t* dev_indices =
        dev_slab ? reinterpret_cast<uint64_t*>(dev_slab + off_idx) : nullptr;
    uint64_t* dev_digests =
        dev_slab ? reinterpret_cast<uint64_t*>(dev_slab + off_dig) : nullptr;

    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(dev_views, host_views, views_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(dev_indices, row_indices, idx_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const Blake2bInitState leaf_init =
            blake2b512_make_domain_state(leaf_domain_id);
        const bool is_zk = (salt_seed != nullptr);
        const V7ZkSaltKeyState salt_key =
            is_zk ? blake2b512_prepare_v7_zk_salt_key(salt_seed)
                  : V7ZkSaltKeyState{};
        if (total_base_words <= V7_SHORT_ROW_WORD_LIMIT) {
            v7_hash_leaf_subset_thread_kernel<<<v7_blocks_for(num_rows),
                                                V7_THREADS, 0,
                                                cudaStreamPerThread>>>(
                dev_digests, dev_views, lde_count, dev_indices, num_rows,
                leaf_init, is_zk, salt_key, static_cast<uint64_t>(height));
        } else {
            v7_hash_leaf_subset_reg32_kernel<<<v7_reg32_blocks_for(num_rows),
                                               V7_REG32_THREADS, 0,
                                               cudaStreamPerThread>>>(
                dev_digests, dev_views, lde_count, dev_indices, num_rows,
                leaf_init, is_zk, salt_key, static_cast<uint64_t>(height));
        }
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(host_digests, dev_digests, dig_bytes,
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    const cudaError_t freed = v7_free(dev_slab);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    delete[] host_views;
    if (status == cudaSuccess) status = freed;
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_pinned_alloc(size_t bytes, void** out_ptr) {
    if (!out_ptr || bytes == 0) return static_cast<int>(cudaErrorInvalidValue);
    *out_ptr = nullptr;
    const cudaError_t status = cudaHostAlloc(out_ptr, bytes, cudaHostAllocDefault);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_pinned_free(void* ptr) {
    if (!ptr) return static_cast<int>(cudaSuccess);
    return static_cast<int>(cudaFreeHost(ptr));
}

extern "C" int multi_stark_cuda_v7_digest_buf_create(
    int device_id, void** handle, size_t row_count, size_t capacity_rows) {
    if (device_id < 0 || !handle || !v7_is_power_of_two(row_count) ||
        capacity_rows < row_count ||
        !v7_product_fits(capacity_rows, V7_DIGEST_BYTES)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* buf = new (std::nothrow) ResidentV7DeviceDigestBuf;
    if (!buf) return static_cast<int>(cudaErrorMemoryAllocation);
    buf->device_id = device_id;
    buf->row_count = row_count;
    buf->capacity_rows = capacity_rows;
    status = v7_malloc(reinterpret_cast<void**>(&buf->digests),
                       capacity_rows * V7_DIGEST_BYTES);
    if (status != cudaSuccess) {
        delete buf;
        return static_cast<int>(status);
    }
    *handle = buf;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_v7_digest_buf_destroy(int device_id,
                                                      void* handle) {
    if (!handle) return static_cast<int>(cudaSuccess);
    auto* buf = static_cast<ResidentV7DeviceDigestBuf*>(handle);
    if (device_id < 0 || device_id != buf->device_id) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    delete buf;
    return static_cast<int>(cudaGetLastError());
}

extern "C" int multi_stark_cuda_v7_hash_device_panel(
    int device_id, void* digest_buf_handle, size_t row_offset, size_t row_count,
    const void* const* lde_handles, const size_t* col_offsets,
    const size_t* col_widths, size_t matrix_count, uint32_t leaf_domain_id,
    const uint8_t* salt_seed, size_t salt_total_height, size_t salt_start_row,
    bool is_first_panel, bool is_last_panel, uint64_t prev_bytes,
    bool async_stream, void** out_async_job) {
    if (device_id < 0 || !digest_buf_handle || row_count == 0 ||
        !v7_valid_domain(leaf_domain_id) ||
        (matrix_count > 0 && !lde_handles) ||
        (async_stream && !out_async_job) ||
        (salt_total_height != 0 &&
         (salt_total_height < row_count ||
          salt_start_row > salt_total_height - row_count))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (out_async_job) *out_async_job = nullptr;
    auto* buf = static_cast<ResidentV7DeviceDigestBuf*>(digest_buf_handle);
    if (buf->device_id != device_id || buf->digests == nullptr ||
        row_offset > buf->row_count || row_count > buf->row_count - row_offset) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const bool is_zk = (salt_seed != nullptr);
    if (!is_first_panel && (prev_bytes & 127ULL) != 0ULL) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    V7MatrixView* host_views =
        matrix_count > 0 ? new (std::nothrow) V7MatrixView[matrix_count] : nullptr;
    if (matrix_count > 0 && !host_views) {
        return static_cast<int>(cudaErrorMemoryAllocation);
    }
    size_t total_base_words = 0;
    for (size_t i = 0; i < matrix_count; ++i) {
        const uint64_t* dev_ptr = nullptr;
        size_t lde_h = 0, lde_w = 0, col_stride = 0;
        if (!lde_handles[i] ||
            multi_stark_cuda_lde_inspect_layout(
                lde_handles[i], &dev_ptr, &lde_h, &lde_w, &col_stride) != 0 ||
            !dev_ptr || lde_h != row_count || lde_w == 0) {
            delete[] host_views;
            return static_cast<int>(cudaErrorInvalidValue);
        }
        const size_t c_off = col_offsets ? col_offsets[i] : 0;
        const size_t c_w = col_widths ? col_widths[i] : lde_w;
        if (c_w == 0 || c_off > lde_w || c_w > lde_w - c_off) {
            delete[] host_views;
            return static_cast<int>(cudaErrorInvalidValue);
        }
        if (col_stride != 0) {
            host_views[i] = {dev_ptr + c_off * col_stride, c_w, col_stride, true};
        } else {
            host_views[i] = {dev_ptr + c_off, c_w, lde_w, false};
        }
        total_base_words += c_w;
    }
    if (!is_last_panel && (total_base_words == 0 || (total_base_words & 15U) != 0U)) {
        delete[] host_views;
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (!is_first_panel && is_last_panel && total_base_words == 0 && !is_zk) {
        delete[] host_views;
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        delete[] host_views;
        return static_cast<int>(status);
    }

    cudaStream_t stream = cudaStreamPerThread;
    if (async_stream) {
        status = v7_get_hash_stream(device_id, &stream);
        if (status == cudaSuccess && stream != cudaStreamPerThread) {
            cudaEvent_t ready_ev = nullptr;
            status = cudaEventCreateWithFlags(&ready_ev, cudaEventDisableTiming);
            if (status == cudaSuccess) {
                status = cudaEventRecord(ready_ev, cudaStreamPerThread);
            }
            if (status == cudaSuccess) {
                status = cudaStreamWaitEvent(stream, ready_ev, 0);
            }
            if (ready_ev != nullptr) {
                const cudaError_t destroyed = cudaEventDestroy(ready_ev);
                if (status == cudaSuccess) status = destroyed;
            }
        }
    }

    const bool use_inline = (matrix_count <= V7_INLINE_MAX_VIEWS);
    V7MatrixView* dev_views = nullptr;
    if (status == cudaSuccess && !use_inline) {
        // Allocate on `cudaStreamPerThread`, then wait if running on `stream`.
        status = v7_malloc(reinterpret_cast<void**>(&dev_views),
                           matrix_count * sizeof(V7MatrixView));
        if (status == cudaSuccess) {
            status = cudaMemcpyAsync(dev_views, host_views,
                                     matrix_count * sizeof(V7MatrixView),
                                     cudaMemcpyHostToDevice, cudaStreamPerThread);
        }
        if (status == cudaSuccess && stream != cudaStreamPerThread) {
            cudaEvent_t views_ev = nullptr;
            status = cudaEventCreateWithFlags(&views_ev, cudaEventDisableTiming);
            if (status == cudaSuccess) status = cudaEventRecord(views_ev, cudaStreamPerThread);
            if (status == cudaSuccess) status = cudaStreamWaitEvent(stream, views_ev, 0);
            if (views_ev != nullptr) {
                const cudaError_t destroyed = cudaEventDestroy(views_ev);
                if (status == cudaSuccess) status = destroyed;
            }
        }
    }

    const Blake2bInitState leaf_init = blake2b512_make_domain_state(leaf_domain_id);
    const V7ZkSaltKeyState salt_key =
        is_zk ? blake2b512_prepare_v7_zk_salt_key(salt_seed) : V7ZkSaltKeyState{};
    const uint64_t eff_salt_h = static_cast<uint64_t>(
        salt_total_height != 0 ? salt_total_height : buf->row_count);
    uint64_t* dst = buf->digests + row_offset * V7_DIGEST_WORDS;

    if (status == cudaSuccess) {
        if (use_inline) {
            V7InlineViews iv{};
            iv.count = matrix_count;
            for (size_t i = 0; i < matrix_count; ++i) iv.views[i] = host_views[i];
            status = v7_launch_leaf_group_ex(
                dst, iv, total_base_words, row_count, leaf_init, is_zk, salt_key,
                eff_salt_h, static_cast<uint64_t>(salt_start_row),
                is_first_panel, is_last_panel, prev_bytes, stream);
        } else {
            const V7PtrViews pv{dev_views, matrix_count};
            status = v7_launch_leaf_group_ex(
                dst, pv, total_base_words, row_count, leaf_init, is_zk, salt_key,
                eff_salt_h, static_cast<uint64_t>(salt_start_row),
                is_first_panel, is_last_panel, prev_bytes, stream);
        }
    }

    delete[] host_views;

    if (async_stream) {
        if (status == cudaSuccess) {
            auto* job = new (std::nothrow) V7AsyncHashJob;
            if (!job) {
                status = cudaErrorMemoryAllocation;
            } else {
                job->device_id = device_id;
                job->dev_views = dev_views;
                status = cudaEventCreateWithFlags(&job->done_event,
                                                  cudaEventDisableTiming);
                if (status == cudaSuccess) {
                    status = cudaEventRecord(job->done_event, stream);
                }
                if (status == cudaSuccess) {
                    dev_views = nullptr;
                    *out_async_job = job;
                } else {
                    if (job->done_event) (void)cudaEventDestroy(job->done_event);
                    delete job;
                }
            }
        }
        if (dev_views != nullptr) {
            (void)cudaStreamSynchronize(stream);
            (void)v7_free(dev_views);
        }
    } else {
        if (dev_views != nullptr) {
            const cudaError_t freed = v7_free(dev_views);
            if (status == cudaSuccess) status = freed;
        }
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_hash_async_wait(int device_id,
                                                   void* job_handle,
                                                   bool sync_host) {
    if (!job_handle) return static_cast<int>(cudaSuccess);
    auto* job = static_cast<V7AsyncHashJob*>(job_handle);
    if (device_id < 0 || device_id != job->device_id) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status == cudaSuccess && job->done_event != nullptr) {
        if (sync_host) {
            status = cudaEventSynchronize(job->done_event);
        } else {
            status = cudaStreamWaitEvent(cudaStreamPerThread, job->done_event, 0);
        }
    }
    if (job->dev_views != nullptr) {
        // Ordered after `cudaStreamWaitEvent` / `cudaEventSynchronize` above.
        const cudaError_t freed = v7_free(job->dev_views);
        if (status == cudaSuccess) status = freed;
        job->dev_views = nullptr;
    }
    if (job->done_event != nullptr) {
        const cudaError_t destroyed = cudaEventDestroy(job->done_event);
        if (status == cudaSuccess) status = destroyed;
        job->done_event = nullptr;
    }
    delete job;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_mixed_merkle_create_hybrid_v2(
    int device_id, void** handle, uint64_t* root,
    const void* const* lde_handles, const uint64_t* const* host_values,
    const size_t* widths, const size_t* heights, size_t matrix_count,
    const uint64_t* const* host_digest_groups,
    const size_t* host_digest_heights, size_t host_digest_group_count,
    void* const* dev_digest_bufs, const size_t* dev_digest_heights,
    size_t dev_digest_count, uint8_t* dev_digest_consumed,
    uint32_t leaf_domain_id, uint32_t compress_domain_id,
    const uint8_t* salt_seed) {
    if (device_id < 0 || !handle || !root || matrix_count == 0 || !lde_handles ||
        !host_values || !widths || !heights || !v7_valid_domain(leaf_domain_id) ||
        !v7_valid_domain(compress_domain_id) ||
        (host_digest_group_count != 0 &&
         (!host_digest_groups || !host_digest_heights)) ||
        (dev_digest_count != 0 && (!dev_digest_bufs || !dev_digest_heights))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (dev_digest_consumed != nullptr) {
        for (size_t d = 0; d < dev_digest_count; ++d) dev_digest_consumed[d] = 0U;
    }
    size_t max_height = 0;
    for (size_t i = 0; i < matrix_count; ++i) {
        bool prehashed = false;
        for (size_t g = 0; g < host_digest_group_count; ++g) {
            if (host_digest_heights[g] == heights[i]) prehashed = true;
        }
        for (size_t d = 0; d < dev_digest_count; ++d) {
            if (dev_digest_heights[d] == heights[i]) prehashed = true;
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
    for (size_t d = 0; d < dev_digest_count; ++d) {
        if (!dev_digest_bufs[d] || !v7_is_power_of_two(dev_digest_heights[d])) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        auto* db = static_cast<ResidentV7DeviceDigestBuf*>(dev_digest_bufs[d]);
        if (db->device_id != device_id || db->digests == nullptr ||
            db->row_count != dev_digest_heights[d]) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        for (size_t prev = 0; prev < d; ++prev) {
            if (dev_digest_heights[prev] == dev_digest_heights[d]) {
                return static_cast<int>(cudaErrorInvalidValue);
            }
        }
        for (size_t g = 0; g < host_digest_group_count; ++g) {
            if (host_digest_heights[g] == dev_digest_heights[d]) {
                return static_cast<int>(cudaErrorInvalidValue);
            }
        }
        bool found = false;
        for (size_t i = 0; i < matrix_count; ++i) {
            if (heights[i] == dev_digest_heights[d]) found = true;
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
    tree->device_id = device_id;
    tree->row_count = max_height;

    // Zero-copy take ownership of the `max_height` device digest buffer when
    // pre-allocated with full `2 * max_height` Merkle tree capacity!
    bool max_height_transferred = false;
    size_t max_height_dev_idx = SIZE_MAX;
    for (size_t d = 0; d < dev_digest_count; ++d) {
        if (dev_digest_heights[d] == max_height) {
            max_height_dev_idx = d;
            auto* db = static_cast<ResidentV7DeviceDigestBuf*>(dev_digest_bufs[d]);
            if (db->capacity_rows >= 2U * max_height) {
                tree->digests = db->digests;
                db->digests = nullptr;
                max_height_transferred = true;
                if (dev_digest_consumed != nullptr) dev_digest_consumed[d] = 1U;
            }
            break;
        }
    }
    if (!max_height_transferred) {
        status = v7_malloc(reinterpret_cast<void**>(&tree->digests),
                           2 * max_height * V7_DIGEST_BYTES);
    }

    // Only allocate `injected_digests` for injected heights that do NOT already
    // have a precomputed device digest buffer.
    size_t max_non_dev_injected_height = 0;
    for (size_t i = 0; i < matrix_count; ++i) {
        if (heights[i] >= max_height) continue;
        bool has_dev = false;
        for (size_t d = 0; d < dev_digest_count; ++d) {
            if (dev_digest_heights[d] == heights[i]) has_dev = true;
        }
        if (!has_dev && heights[i] > max_non_dev_injected_height) {
            max_non_dev_injected_height = heights[i];
        }
    }
    uint64_t* injected_digests = nullptr;
    if (status == cudaSuccess && max_non_dev_injected_height > 0) {
        status = v7_malloc(reinterpret_cast<void**>(&injected_digests),
                           max_non_dev_injected_height * V7_DIGEST_BYTES);
    }

    const Blake2bInitState compress_init =
        blake2b512_make_domain_state(compress_domain_id);

    auto find_dev_digests = [&](size_t h) -> const uint64_t* {
        for (size_t d = 0; d < dev_digest_count; ++d) {
            if (dev_digest_heights[d] == h) {
                auto* db = static_cast<ResidentV7DeviceDigestBuf*>(dev_digest_bufs[d]);
                return db->digests;
            }
        }
        return nullptr;
    };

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

    if (status == cudaSuccess && !max_height_transferred) {
        if (max_height_dev_idx != SIZE_MAX) {
            auto* db = static_cast<ResidentV7DeviceDigestBuf*>(
                dev_digest_bufs[max_height_dev_idx]);
            status = cudaMemcpyAsync(tree->digests, db->digests,
                                     max_height * V7_DIGEST_BYTES,
                                     cudaMemcpyDeviceToDevice,
                                     cudaStreamPerThread);
        } else {
            status = fill_height_group(tree->digests, max_height);
        }
    }

    auto has_inject = [&](size_t level_count) -> bool {
        for (size_t i = 0; i < matrix_count; ++i) {
            if (heights[i] == level_count) return true;
        }
        return false;
    };

    auto do_inject = [&](uint64_t* level_ptr, size_t level_count) -> cudaError_t {
        const uint64_t* rhs_ptr = find_dev_digests(level_count);
        cudaError_t s = cudaSuccess;
        if (rhs_ptr == nullptr) {
            s = fill_height_group(injected_digests, level_count);
            rhs_ptr = injected_digests;
        }
        if (s == cudaSuccess) {
            v7_compress_digest_pairs_reg32_kernel<<<v7_reg32_blocks_for(level_count),
                                                    V7_REG32_THREADS, 0,
                                                    cudaStreamPerThread>>>(
                level_ptr, level_ptr, rhs_ptr, level_count, false, compress_init);
            s = cudaGetLastError();
        }
        return s;
    };

    size_t final_word_offset = 0;
    if (status == cudaSuccess) {
        status = v7_build_merkle_tree_levels(
            tree->digests, max_height, compress_init, has_inject, do_inject,
            &final_word_offset);
    }

    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(root, tree->digests + final_word_offset,
                                 V7_DIGEST_BYTES, cudaMemcpyDeviceToHost,
                                 cudaStreamPerThread);
    }
    const cudaError_t freed_inj = v7_free(injected_digests);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = freed_inj;
    if (status == cudaSuccess) status = synced;
    if (status != cudaSuccess) {
        if (max_height_transferred && max_height_dev_idx != SIZE_MAX) {
            // Return buffer ownership to caller on failure so no double-free or leak occurs.
            auto* db = static_cast<ResidentV7DeviceDigestBuf*>(
                dev_digest_bufs[max_height_dev_idx]);
            db->digests = tree->digests;
            tree->digests = nullptr;
            if (dev_digest_consumed != nullptr) {
                dev_digest_consumed[max_height_dev_idx] = 0U;
            }
        }
        delete tree;
        return static_cast<int>(status);
    }
    *handle = tree;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_v7_mixed_merkle_create_hybrid(
    int device_id, void** handle, uint64_t* root,
    const void* const* lde_handles, const uint64_t* const* host_values,
    const size_t* widths, const size_t* heights, size_t matrix_count,
    const uint64_t* const* host_digest_groups,
    const size_t* host_digest_heights, size_t host_digest_group_count,
    uint32_t leaf_domain_id, uint32_t compress_domain_id,
    const uint8_t* salt_seed) {
    return multi_stark_cuda_v7_mixed_merkle_create_hybrid_v2(
        device_id, handle, root, lde_handles, host_values, widths, heights,
        matrix_count, host_digest_groups, host_digest_heights,
        host_digest_group_count, nullptr, nullptr, 0, nullptr, leaf_domain_id,
        compress_domain_id, salt_seed);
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
    tree->device_id = device_id;
    tree->row_count = row_count;
    status = v7_malloc(reinterpret_cast<void**>(&tree->digests),
                       2 * row_count * V7_DIGEST_BYTES);

    if (status == cudaSuccess) {
        V7InlineViews iv{};
        iv.count = 1;
        iv.views[0] = {dev_ptr, row_words, row_words};
        const Blake2bInitState leaf_init = blake2b512_make_domain_state(leaf_domain_id);
        const bool is_zk = (salt_seed != nullptr);
        const V7ZkSaltKeyState salt_key =
            is_zk ? blake2b512_prepare_v7_zk_salt_key(salt_seed) : V7ZkSaltKeyState{};
        status = v7_launch_leaf_group_ex(
            tree->digests, iv, row_words, row_count, leaf_init, is_zk, salt_key,
            static_cast<uint64_t>(row_count), 0ULL, true, true, 0ULL,
            cudaStreamPerThread);
    }
    const Blake2bInitState compress_init =
        blake2b512_make_domain_state(compress_domain_id);
    size_t final_word_offset = 0;
    if (status == cudaSuccess) {
        auto no_inject = [](size_t) -> bool { return false; };
        auto noop_inject = [](uint64_t*, size_t) -> cudaError_t { return cudaSuccess; };
        status = v7_build_merkle_tree_levels(
            tree->digests, row_count, compress_init, no_inject, noop_inject,
            &final_word_offset);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(root, tree->digests + final_word_offset,
                                 V7_DIGEST_BYTES, cudaMemcpyDeviceToHost,
                                 cudaStreamPerThread);
    }
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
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
    if (device_id < 0 || !handle) return static_cast<int>(cudaErrorInvalidValue);
    const auto* tree = static_cast<const ResidentV7MixedMerkleTree*>(handle);
    if (device_id != tree->device_id || index >= tree->row_count) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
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
    if (device_id < 0 || !handle || (query_count > 0 && !indices)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const auto* tree = static_cast<const ResidentV7MixedMerkleTree*>(handle);
    if (device_id != tree->device_id) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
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
    if (device_id < 0 || !handle || !host_digests) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const auto* tree = static_cast<const ResidentV7MixedMerkleTree*>(handle);
    if (device_id != tree->device_id) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t levels = v7_strict_log2(tree->row_count);
    if (drop_levels > levels) return static_cast<int>(cudaErrorInvalidValue);
    const size_t start_count = tree->row_count >> drop_levels;
    const size_t start_word_offset =
        (2 * tree->row_count - 2 * start_count) * V7_DIGEST_WORDS;
    const size_t copy_digests = 2 * start_count - 1;
    const size_t total_bytes = copy_digests * V7_DIGEST_BYTES;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    bool already_pinned = false;
    cudaPointerAttributes attr{};
    if (cudaPointerGetAttributes(&attr, host_digests) == cudaSuccess) {
        already_pinned = (attr.type == cudaMemoryTypeHost);
    } else {
        (void)cudaGetLastError();
    }

    const uint8_t* src_bytes =
        reinterpret_cast<const uint8_t*>(tree->digests + start_word_offset);
    uint8_t* dst_bytes = reinterpret_cast<uint8_t*>(host_digests);

    if (already_pinned || total_bytes < (size_t(4) << 20) ||
        device_id >= V7_MAX_DEVICES) {
        status = cudaMemcpyAsync(dst_bytes, src_bytes, total_bytes,
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
        if (status == cudaSuccess) {
            status = cudaStreamSynchronize(cudaStreamPerThread);
        }
        return static_cast<int>(status);
    }

    // Stage through a reusable 32 MiB pinned host slab for full PCIe Gen5 D2H BW.
    while (__sync_lock_test_and_set(&v7_pinned_stage_lock, 1)) {}
    if (v7_pinned_stage[device_id] == nullptr) {
        if (cudaHostAlloc(&v7_pinned_stage[device_id], V7_PINNED_STAGE_BYTES,
                          cudaHostAllocDefault) != cudaSuccess) {
            (void)cudaGetLastError();
            v7_pinned_stage[device_id] = nullptr;
        }
    }
    void* stage = v7_pinned_stage[device_id];
    if (stage != nullptr) {
        for (size_t off = 0; status == cudaSuccess && off < total_bytes;
             off += V7_PINNED_STAGE_BYTES) {
            const size_t chunk =
                std::min(V7_PINNED_STAGE_BYTES, total_bytes - off);
            status = cudaMemcpyAsync(stage, src_bytes + off, chunk,
                                     cudaMemcpyDeviceToHost, cudaStreamPerThread);
            if (status == cudaSuccess) {
                status = cudaStreamSynchronize(cudaStreamPerThread);
            }
            if (status == cudaSuccess) {
                memcpy(dst_bytes + off, stage, chunk);
            }
        }
        __sync_lock_release(&v7_pinned_stage_lock);
        return static_cast<int>(status);
    }
    __sync_lock_release(&v7_pinned_stage_lock);

    status = cudaMemcpyAsync(dst_bytes, src_bytes, total_bytes,
                             cudaMemcpyDeviceToHost, cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_mixed_merkle_destroy(int device_id,
                                                        void* handle) {
    if (!handle) return static_cast<int>(cudaSuccess);
    auto* tree = static_cast<ResidentV7MixedMerkleTree*>(handle);
    if (device_id < 0 || device_id != tree->device_id) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    delete tree;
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
        status = v7_cached_coset_device(device_id, coset, coset_count, &w->coset);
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
        v7_denominator_norms_and_adj_kernel<<<v7_blocks_for(counts[i]),
                                              V7_THREADS, 0,
                                              cudaStreamPerThread>>>(
            w->inv_denoms + offset, norms, w->coset, counts[i], pt);
        status = cudaGetLastError();
        if (status == cudaSuccess) {
            status = v7_batch_inverse_norms(inverses, norms, counts[i]);
        }
        if (status == cudaSuccess) {
            v7_scale_adj_by_inv_norm_kernel<<<v7_blocks_for(counts[i]),
                                              V7_THREADS, 0,
                                              cudaStreamPerThread>>>(
                w->inv_denoms + offset, inverses, counts[i]);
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

    size_t partial_count = 0;
    size_t block_count = 0;
    size_t finish_count = 0;
    for (size_t i = 0; status == cudaSuccess && i < task_count;) {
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
        const bool pair =
            (i + 1 < task_count) &&
            tasks[i + 1].lde == t.lde &&
            tasks[i + 1].height == t.height &&
            tasks[i + 1].inv_offset <= w->inv_count &&
            t.height <= w->inv_count - tasks[i + 1].inv_offset &&
            tasks[i + 1].output_offset <= output_count &&
            lde_w <= output_count - tasks[i + 1].output_offset;
        const size_t partial_rows =
            (t.height + V7_INTERP_ROWS - 1) / V7_INTERP_ROWS;
        const size_t col_tiles =
            (lde_w + V7_INTERP_COLUMNS - 1) / V7_INTERP_COLUMNS;
        partial_count += partial_rows * lde_w * (pair ? 2 : 1);
        block_count += partial_rows * col_tiles;
        finish_count += lde_w * (pair ? 2 : 1);
        i += pair ? 2 : 1;
    }

    if (status == cudaSuccess) {
        status = v7_ensure_partials(w, partial_count);
    }

    V7InterpolationBlockDesc* host_blocks =
        status == cudaSuccess
            ? new (std::nothrow) V7InterpolationBlockDesc[block_count]
            : nullptr;
    V7InterpolationFinishDesc* host_finishes =
        status == cudaSuccess
            ? new (std::nothrow) V7InterpolationFinishDesc[finish_count]
            : nullptr;
    if (status == cudaSuccess && (!host_blocks || !host_finishes)) {
        status = cudaErrorMemoryAllocation;
    }

    size_t partial_at = 0;
    size_t block_at = 0;
    size_t finish_at = 0;
    for (size_t i = 0; status == cudaSuccess && i < task_count;) {
        const auto& t = tasks[i];
        const uint64_t* lde_ptr = nullptr;
        size_t lde_h = 0, lde_w = 0;
        (void)multi_stark_cuda_lde_inspect(t.lde, &lde_ptr, &lde_h, &lde_w);
        const bool pair =
            (i + 1 < task_count) &&
            tasks[i + 1].lde == t.lde &&
            tasks[i + 1].height == t.height &&
            tasks[i + 1].inv_offset <= w->inv_count &&
            t.height <= w->inv_count - tasks[i + 1].inv_offset &&
            tasks[i + 1].output_offset <= output_count &&
            lde_w <= output_count - tasks[i + 1].output_offset;
        const size_t partial_rows =
            (t.height + V7_INTERP_ROWS - 1) / V7_INTERP_ROWS;
        const size_t one_count = partial_rows * lde_w;
        Ext5* p0 = w->partials + partial_at;
        Ext5* p1 = pair ? (p0 + one_count) : nullptr;
        for (size_t row = 0; row < t.height; row += V7_INTERP_ROWS) {
            const size_t row_end =
                row + V7_INTERP_ROWS < t.height ? row + V7_INTERP_ROWS : t.height;
            for (size_t col = 0; col < lde_w; col += V7_INTERP_COLUMNS) {
                host_blocks[block_at++] = {
                    lde_ptr,
                    w->coset,
                    w->inv_denoms + t.inv_offset,
                    pair ? (w->inv_denoms + tasks[i + 1].inv_offset) : nullptr,
                    p0,
                    p1,
                    lde_w,
                    col,
                    row,
                    row_end,
                };
            }
        }
        const Ext5 scale0 = ext5_load(t.scale);
        for (size_t col = 0; col < lde_w; ++col) {
            host_finishes[finish_at++] = {
                w->output + t.output_offset + col, p0, partial_rows, lde_w, col,
                scale0};
        }
        if (pair) {
            const auto& u = tasks[i + 1];
            const Ext5 scale1 = ext5_load(u.scale);
            for (size_t col = 0; col < lde_w; ++col) {
                host_finishes[finish_at++] = {
                    w->output + u.output_offset + col, p1, partial_rows, lde_w,
                    col, scale1};
            }
        }
        partial_at += one_count * (pair ? 2 : 1);
        i += pair ? 2 : 1;
    }

    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    const size_t blocks_bytes = block_count * sizeof(V7InterpolationBlockDesc);
    const size_t finishes_bytes =
        finish_count * sizeof(V7InterpolationFinishDesc);
    const size_t o_finishes = align64(blocks_bytes);
    uint8_t* desc_slab = nullptr;
    V7InterpolationBlockDesc* dev_blocks = nullptr;
    V7InterpolationFinishDesc* dev_finishes = nullptr;
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&desc_slab),
                           o_finishes + finishes_bytes);
    }
    if (status == cudaSuccess) {
        dev_blocks = reinterpret_cast<V7InterpolationBlockDesc*>(desc_slab);
        dev_finishes =
            reinterpret_cast<V7InterpolationFinishDesc*>(desc_slab + o_finishes);
        status = cudaMemcpyAsync(dev_blocks, host_blocks, blocks_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(dev_finishes, host_finishes, finishes_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const dim3 block(V7_INTERP_COLUMNS, V7_INTERP_LANES);
        v7_interpolate_lde_blocks_kernel<<<static_cast<unsigned int>(block_count),
                                           block, 0, cudaStreamPerThread>>>(
            dev_blocks);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        v7_finish_lde_interpolation_blocks_kernel<<<
            static_cast<unsigned int>(finish_count), V7_THREADS,
            V7_THREADS * sizeof(Ext5), cudaStreamPerThread>>>(dev_finishes);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(output, w->output, output_count * sizeof(Ext5),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    const cudaError_t freed = v7_free(desc_slab);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    delete[] host_finishes;
    delete[] host_blocks;
    if (status == cudaSuccess) status = freed;
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

// Same as `multi_stark_cuda_v7_fri_interpolate_batch`, reading directly from
// device-resident 1x trace buffers (`multi_stark_cuda_lde_inspect_trace`) for
// zero-NTT direct OOD barycentric evaluation of `RecomputeLde` matrices!
extern "C" int multi_stark_cuda_v7_fri_interpolate_device_traces_batch(
    int device_id, void* handle, uint64_t* output, size_t output_count,
    const V7InterpolationTask* tasks, size_t task_count) {
    if (device_id < 0 || !handle || !output || output_count == 0 || !tasks ||
        task_count == 0) {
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

    size_t partial_count = 0;
    size_t block_count = 0;
    size_t finish_count = 0;
    for (size_t i = 0; status == cudaSuccess && i < task_count;) {
        const auto& t = tasks[i];
        const uint64_t* trace_ptr = nullptr;
        size_t trace_h = 0, trace_w = 0;
        if (!t.lde ||
            multi_stark_cuda_lde_inspect_trace(t.lde, &trace_ptr, &trace_h, &trace_w) != 0 ||
            !trace_ptr || t.height == 0 || t.height > trace_h ||
            t.height > w->coset_count || t.inv_offset > w->inv_count ||
            t.height > w->inv_count - t.inv_offset ||
            t.output_offset > output_count ||
            trace_w > output_count - t.output_offset) {
            status = cudaErrorInvalidValue;
            break;
        }
        const bool pair =
            (i + 1 < task_count) &&
            tasks[i + 1].lde == t.lde &&
            tasks[i + 1].height == t.height &&
            tasks[i + 1].inv_offset <= w->inv_count &&
            t.height <= w->inv_count - tasks[i + 1].inv_offset &&
            tasks[i + 1].output_offset <= output_count &&
            trace_w <= output_count - tasks[i + 1].output_offset;
        const size_t partial_rows =
            (t.height + V7_INTERP_ROWS - 1) / V7_INTERP_ROWS;
        const size_t col_tiles =
            (trace_w + V7_INTERP_COLUMNS - 1) / V7_INTERP_COLUMNS;
        partial_count += partial_rows * trace_w * (pair ? 2 : 1);
        block_count += partial_rows * col_tiles;
        finish_count += trace_w * (pair ? 2 : 1);
        i += pair ? 2 : 1;
    }

    if (status == cudaSuccess) {
        status = v7_ensure_partials(w, partial_count);
    }

    V7InterpolationBlockDesc* host_blocks =
        status == cudaSuccess
            ? new (std::nothrow) V7InterpolationBlockDesc[block_count]
            : nullptr;
    V7InterpolationFinishDesc* host_finishes =
        status == cudaSuccess
            ? new (std::nothrow) V7InterpolationFinishDesc[finish_count]
            : nullptr;
    if (status == cudaSuccess && (!host_blocks || !host_finishes)) {
        status = cudaErrorMemoryAllocation;
    }

    size_t partial_at = 0;
    size_t block_at = 0;
    size_t finish_at = 0;
    for (size_t i = 0; status == cudaSuccess && i < task_count;) {
        const auto& t = tasks[i];
        const uint64_t* trace_ptr = nullptr;
        size_t trace_h = 0, trace_w = 0;
        (void)multi_stark_cuda_lde_inspect_trace(t.lde, &trace_ptr, &trace_h, &trace_w);
        const bool pair =
            (i + 1 < task_count) &&
            tasks[i + 1].lde == t.lde &&
            tasks[i + 1].height == t.height &&
            tasks[i + 1].inv_offset <= w->inv_count &&
            t.height <= w->inv_count - tasks[i + 1].inv_offset &&
            tasks[i + 1].output_offset <= output_count &&
            trace_w <= output_count - tasks[i + 1].output_offset;
        const size_t partial_rows =
            (t.height + V7_INTERP_ROWS - 1) / V7_INTERP_ROWS;
        const size_t one_count = partial_rows * trace_w;
        Ext5* p0 = w->partials + partial_at;
        Ext5* p1 = pair ? (p0 + one_count) : nullptr;
        for (size_t row = 0; row < t.height; row += V7_INTERP_ROWS) {
            const size_t row_end =
                row + V7_INTERP_ROWS < t.height ? row + V7_INTERP_ROWS : t.height;
            for (size_t col = 0; col < trace_w; col += V7_INTERP_COLUMNS) {
                host_blocks[block_at++] = {
                    trace_ptr,
                    w->coset,
                    w->inv_denoms + t.inv_offset,
                    pair ? (w->inv_denoms + tasks[i + 1].inv_offset) : nullptr,
                    p0,
                    p1,
                    trace_w,
                    col,
                    row,
                    row_end,
                };
            }
        }
        const Ext5 scale0 = ext5_load(t.scale);
        for (size_t col = 0; col < trace_w; ++col) {
            host_finishes[finish_at++] = {
                w->output + t.output_offset + col, p0, partial_rows, trace_w, col,
                scale0};
        }
        if (pair) {
            const auto& u = tasks[i + 1];
            const Ext5 scale1 = ext5_load(u.scale);
            for (size_t col = 0; col < trace_w; ++col) {
                host_finishes[finish_at++] = {
                    w->output + u.output_offset + col, p1, partial_rows, trace_w,
                    col, scale1};
            }
        }
        partial_at += one_count * (pair ? 2 : 1);
        i += pair ? 2 : 1;
    }

    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    const size_t blocks_bytes = block_count * sizeof(V7InterpolationBlockDesc);
    const size_t finishes_bytes =
        finish_count * sizeof(V7InterpolationFinishDesc);
    const size_t o_finishes = align64(blocks_bytes);
    uint8_t* desc_slab = nullptr;
    V7InterpolationBlockDesc* dev_blocks = nullptr;
    V7InterpolationFinishDesc* dev_finishes = nullptr;
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&desc_slab),
                           o_finishes + finishes_bytes);
    }
    if (status == cudaSuccess) {
        dev_blocks = reinterpret_cast<V7InterpolationBlockDesc*>(desc_slab);
        dev_finishes =
            reinterpret_cast<V7InterpolationFinishDesc*>(desc_slab + o_finishes);
        status = cudaMemcpyAsync(dev_blocks, host_blocks, blocks_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(dev_finishes, host_finishes, finishes_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const dim3 block(V7_INTERP_COLUMNS, V7_INTERP_LANES);
        v7_interpolate_lde_blocks_kernel<<<static_cast<unsigned int>(block_count),
                                           block, 0, cudaStreamPerThread>>>(
            dev_blocks);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        v7_finish_lde_interpolation_blocks_kernel<<<
            static_cast<unsigned int>(finish_count), V7_THREADS,
            V7_THREADS * sizeof(Ext5), cudaStreamPerThread>>>(dev_finishes);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(output, w->output, output_count * sizeof(Ext5),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    const cudaError_t freed = v7_free(desc_slab);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    delete[] host_finishes;
    delete[] host_blocks;
    if (status == cudaSuccess) status = freed;
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

// Direct OOD evaluation of device-resident 1x shifted-coefficient matrices
// (`P_col(z) = sum_r c[r, col] * u^r`), pairing consecutive tasks on the same
// matrix so `(zeta, zeta*g)` read `c` only once, precomputing `u^r` ONCE per
// unique `(u, max_height)` (zero redundant `v7_ext5_pow`!), and supporting both
// row-major and column-major 1x shifted-coefficient buffers!
extern "C" int multi_stark_cuda_v7_eval_shifted_coeffs_batch(
    int device_id, uint64_t* output, size_t output_count,
    const void* const* trace_handles, const size_t* heights,
    const uint64_t* u_points, const size_t* output_offsets, size_t task_count) {
    if (device_id < 0 || !output || output_count == 0 || !trace_handles ||
        !heights || !u_points || !output_offsets || task_count == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    // Deduplicate unique `u` values across all tasks and track max required height
    // so every distinct `u` builds `u^0..u^(max_h-1)` ONCE on the GPU (~0.2 ms).
    struct UniqueU {
        Ext5 u;
        size_t max_h;
        size_t offset;
    };
    std::vector<UniqueU> unique_us;
    std::vector<size_t> task_u_idx(task_count, 0);
    auto intern_u = [&](Ext5 u, size_t h) -> size_t {
        for (size_t k = 0; k < unique_us.size(); ++k) {
            const Ext5& e = unique_us[k].u;
            if (e.c0 == u.c0 && e.c1 == u.c1 && e.c2 == u.c2 && e.c3 == u.c3 && e.c4 == u.c4) {
                if (h > unique_us[k].max_h) unique_us[k].max_h = h;
                return k;
            }
        }
        unique_us.push_back({u, h, 0});
        return unique_us.size() - 1;
    };

    size_t partial_count = 0;
    size_t block_count = 0;
    size_t finish_count = 0;
    for (size_t i = 0; status == cudaSuccess && i < task_count;) {
        const uint64_t* trace_ptr = nullptr;
        size_t trace_h = 0, trace_w = 0, trace_cs = 0;
        const size_t h = heights[i];
        if (!trace_handles[i] ||
            multi_stark_cuda_lde_inspect_trace_layout(
                trace_handles[i], &trace_ptr, &trace_h, &trace_w, &trace_cs) != 0 ||
            !trace_ptr || h == 0 || h > trace_h ||
            output_offsets[i] > output_count ||
            trace_w > output_count - output_offsets[i]) {
            status = cudaErrorInvalidValue;
            break;
        }
        const bool pair =
            (i + 1 < task_count) &&
            trace_handles[i + 1] == trace_handles[i] &&
            heights[i + 1] == h &&
            output_offsets[i + 1] <= output_count &&
            trace_w <= output_count - output_offsets[i + 1];
        task_u_idx[i] = intern_u(ext5_load(u_points + 5 * i), h);
        if (pair) {
            task_u_idx[i + 1] = intern_u(ext5_load(u_points + 5 * (i + 1)), h);
        }
        const size_t partial_rows = (h + V7_SHIFTED_EVAL_ROWS - 1) / V7_SHIFTED_EVAL_ROWS;
        const size_t col_step = (trace_cs != 0) ? size_t(V7_INTERP_LANES) : size_t(V7_INTERP_COLUMNS);
        const size_t col_tiles = (trace_w + col_step - 1) / col_step;
        partial_count += partial_rows * trace_w * (pair ? 2 : 1);
        block_count += partial_rows * col_tiles;
        finish_count += trace_w * (pair ? 2 : 1);
        i += pair ? 2 : 1;
    }

    size_t total_u_pows = 0;
    for (auto& uu : unique_us) {
        uu.offset = total_u_pows;
        total_u_pows += uu.max_h;
    }

    Ext5* dev_out = nullptr;
    Ext5* dev_partials = nullptr;
    Ext5* dev_u_pows = nullptr;
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&dev_out),
                           output_count * sizeof(Ext5));
    }
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&dev_partials),
                           partial_count * sizeof(Ext5));
    }
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&dev_u_pows),
                           total_u_pows * sizeof(Ext5));
    }
    for (size_t k = 0; status == cudaSuccess && k < unique_us.size(); ++k) {
        const size_t segs = (unique_us[k].max_h + 31U) >> 5;
        v7_init_ext5_powers_kernel<<<v7_blocks_for(segs), V7_THREADS, 0,
                                     cudaStreamPerThread>>>(
            dev_u_pows + unique_us[k].offset, unique_us[k].max_h, unique_us[k].u);
        status = cudaGetLastError();
    }

    V7ShiftedEvalBlockDesc* host_blocks =
        status == cudaSuccess
            ? new (std::nothrow) V7ShiftedEvalBlockDesc[block_count]
            : nullptr;
    V7InterpolationFinishDesc* host_finishes =
        status == cudaSuccess
            ? new (std::nothrow) V7InterpolationFinishDesc[finish_count]
            : nullptr;
    if (status == cudaSuccess && (!host_blocks || !host_finishes)) {
        status = cudaErrorMemoryAllocation;
    }

    size_t partial_at = 0;
    size_t cm_block_count = 0;
    size_t rm_block_count = 0;
    size_t finish_at = 0;
    std::vector<V7ShiftedEvalBlockDesc> cm_blocks;
    std::vector<V7ShiftedEvalBlockDesc> rm_blocks;
    cm_blocks.reserve(block_count);
    rm_blocks.reserve(block_count);
    for (size_t i = 0; status == cudaSuccess && i < task_count;) {
        const uint64_t* trace_ptr = nullptr;
        size_t trace_h = 0, trace_w = 0, trace_cs = 0;
        (void)multi_stark_cuda_lde_inspect_trace_layout(
            trace_handles[i], &trace_ptr, &trace_h, &trace_w, &trace_cs);
        const size_t h = heights[i];
        const bool pair =
            (i + 1 < task_count) &&
            trace_handles[i + 1] == trace_handles[i] &&
            heights[i + 1] == h &&
            output_offsets[i + 1] <= output_count &&
            trace_w <= output_count - output_offsets[i + 1];
        const size_t partial_rows = (h + V7_SHIFTED_EVAL_ROWS - 1) / V7_SHIFTED_EVAL_ROWS;
        const size_t one_count = partial_rows * trace_w;
        Ext5* p0 = dev_partials + partial_at;
        Ext5* p1 = pair ? (p0 + one_count) : nullptr;
        const Ext5* u0_ptr = dev_u_pows + unique_us[task_u_idx[i]].offset;
        const Ext5* u1_ptr = pair ? (dev_u_pows + unique_us[task_u_idx[i + 1]].offset) : nullptr;
        const size_t col_step = (trace_cs != 0) ? size_t(V7_INTERP_LANES) : size_t(V7_INTERP_COLUMNS);
        auto& dst_vec = (trace_cs != 0) ? cm_blocks : rm_blocks;
        for (size_t row = 0; row < h; row += V7_SHIFTED_EVAL_ROWS) {
            const size_t row_end =
                row + V7_SHIFTED_EVAL_ROWS < h ? row + V7_SHIFTED_EVAL_ROWS : h;
            for (size_t col = 0; col < trace_w; col += col_step) {
                dst_vec.push_back({
                    trace_ptr, u0_ptr, u1_ptr, p0, p1, trace_w, trace_cs,
                    col, row, row_end, pair,
                });
            }
        }
        const Ext5 one = ext5_one();
        for (size_t col = 0; col < trace_w; ++col) {
            host_finishes[finish_at++] = {
                dev_out + output_offsets[i] + col, p0, partial_rows, trace_w,
                col, one};
        }
        if (pair) {
            for (size_t col = 0; col < trace_w; ++col) {
                host_finishes[finish_at++] = {
                    dev_out + output_offsets[i + 1] + col, p1, partial_rows,
                    trace_w, col, one};
            }
        }
        partial_at += one_count * (pair ? 2 : 1);
        i += pair ? 2 : 1;
    }
    if (status == cudaSuccess) {
        cm_block_count = cm_blocks.size();
        rm_block_count = rm_blocks.size();
        if (cm_block_count > 0) {
            memcpy(host_blocks, cm_blocks.data(),
                   cm_block_count * sizeof(V7ShiftedEvalBlockDesc));
        }
        if (rm_block_count > 0) {
            memcpy(host_blocks + cm_block_count, rm_blocks.data(),
                   rm_block_count * sizeof(V7ShiftedEvalBlockDesc));
        }
    }

    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    const size_t blocks_bytes = block_count * sizeof(V7ShiftedEvalBlockDesc);
    const size_t finishes_bytes =
        finish_count * sizeof(V7InterpolationFinishDesc);
    const size_t o_finishes = align64(blocks_bytes);
    uint8_t* desc_slab = nullptr;
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&desc_slab),
                           o_finishes + finishes_bytes);
    }
    V7ShiftedEvalBlockDesc* dev_blocks =
        desc_slab ? reinterpret_cast<V7ShiftedEvalBlockDesc*>(desc_slab) : nullptr;
    V7InterpolationFinishDesc* dev_finishes =
        desc_slab ? reinterpret_cast<V7InterpolationFinishDesc*>(desc_slab + o_finishes)
                  : nullptr;
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(dev_blocks, host_blocks, blocks_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(dev_finishes, host_finishes, finishes_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess && cm_block_count > 0) {
        const dim3 block(V7_INTERP_COLUMNS, V7_INTERP_LANES);
        v7_eval_shifted_coeffs_colmajor_kernel<<<static_cast<unsigned int>(cm_block_count),
                                                 block, 0, cudaStreamPerThread>>>(
            dev_blocks);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess && rm_block_count > 0) {
        const dim3 block(V7_INTERP_COLUMNS, V7_INTERP_LANES);
        v7_eval_shifted_coeffs_blocks_kernel<<<static_cast<unsigned int>(rm_block_count),
                                               block, 0, cudaStreamPerThread>>>(
            dev_blocks + cm_block_count);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        v7_finish_lde_interpolation_blocks_kernel<<<
            static_cast<unsigned int>(finish_count), V7_THREADS,
            V7_THREADS * sizeof(Ext5), cudaStreamPerThread>>>(dev_finishes);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(output, dev_out, output_count * sizeof(Ext5),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    const cudaError_t f1 = v7_free(desc_slab);
    const cudaError_t f2 = v7_free(dev_u_pows);
    const cudaError_t f3 = v7_free(dev_partials);
    const cudaError_t f4 = v7_free(dev_out);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    delete[] host_finishes;
    delete[] host_blocks;
    if (status == cudaSuccess) status = f1;
    if (status == cudaSuccess) status = f2;
    if (status == cudaSuccess) status = f3;
    if (status == cudaSuccess) status = f4;
    if (status == cudaSuccess) status = synced;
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
    if (status != cudaSuccess) return static_cast<int>(status);

    // Group ALL tasks across all rounds targeting the same `(reduced, height, row_start)`
    // and up to 4 unique opening points (`zeta, zeta*g, z0`) into ONE fused multi-matrix
    // kernel launch per group, reading `inv_denoms` once and reading/writing `output` once.
    struct ReduceGroup {
        ResidentV7ReducedOpening* reduced;
        size_t height;
        size_t row_start;
        size_t num_pts;
        V7ReduceGroupPts group_pts;
        std::vector<V7ReduceMatrixDesc> mats;
    };
    std::vector<ReduceGroup> groups;
    for (size_t i = 0; i < task_count; ++i) {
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
            return static_cast<int>(cudaErrorInvalidValue);
        }
        // Find an existing compatible group with room for `t.inv_offset`.
        ReduceGroup* target = nullptr;
        size_t pt_idx = 0;
        for (auto& g : groups) {
            if (g.reduced != r || g.height != t.height || g.row_start != t.row_start) {
                continue;
            }
            bool found_pt = false;
            for (size_t p = 0; p < g.num_pts; ++p) {
                if (g.group_pts.inv_offsets[p] == t.inv_offset) {
                    pt_idx = p;
                    found_pt = true;
                    break;
                }
            }
            if (found_pt) {
                target = &g;
                break;
            }
            if (g.num_pts < V7_MAX_FUSED_REDUCE_PTS) {
                pt_idx = g.num_pts++;
                g.group_pts.inv_offsets[pt_idx] = t.inv_offset;
                g.group_pts.const_y_sum[pt_idx] = ext5_zero();
                target = &g;
                break;
            }
        }
        if (target == nullptr) {
            ReduceGroup ng{};
            ng.reduced = r;
            ng.height = t.height;
            ng.row_start = t.row_start;
            ng.num_pts = 1;
            ng.group_pts.inv_offsets[0] = t.inv_offset;
            for (size_t p = 0; p < V7_MAX_FUSED_REDUCE_PTS; ++p) {
                ng.group_pts.const_y_sum[p] = ext5_zero();
            }
            groups.push_back(std::move(ng));
            target = &groups.back();
            pt_idx = 0;
        }
        const Ext5 off_val = ext5_load(t.offset);
        const Ext5 y_val = ext5_load(t.y);
        target->group_pts.const_y_sum[pt_idx] = ext5_add(
            target->group_pts.const_y_sum[pt_idx], ext5_mul(off_val, y_val));

        V7ReduceMatrixDesc* mat_desc = nullptr;
        for (auto& md : target->mats) {
            if (md.values == lde_ptr && md.width == lde_w) {
                mat_desc = &md;
                break;
            }
        }
        if (mat_desc == nullptr) {
            V7ReduceMatrixDesc md{};
            md.values = lde_ptr;
            md.width = lde_w;
            md.pt_mask = 0U;
            for (size_t p = 0; p < V7_MAX_FUSED_REDUCE_PTS; ++p) {
                md.offsets[p] = ext5_zero();
            }
            target->mats.push_back(md);
            mat_desc = &target->mats.back();
        }
        mat_desc->pt_mask |= (1U << pt_idx);
        mat_desc->offsets[pt_idx] = ext5_add(mat_desc->offsets[pt_idx], off_val);
    }

    // Upload all matrix descriptors across all groups in ONE contiguous slab.
    size_t total_mats = 0;
    for (const auto& g : groups) {
        total_mats += g.mats.size();
    }
    V7ReduceMatrixDesc* dev_mats_slab = nullptr;
    if (total_mats > 0) {
        std::vector<V7ReduceMatrixDesc> host_slab;
        host_slab.reserve(total_mats);
        for (const auto& g : groups) {
            host_slab.insert(host_slab.end(), g.mats.begin(), g.mats.end());
        }
        status = v7_malloc(reinterpret_cast<void**>(&dev_mats_slab),
                           total_mats * sizeof(V7ReduceMatrixDesc));
        if (status == cudaSuccess) {
            status = cudaMemcpyAsync(dev_mats_slab, host_slab.data(),
                                     total_mats * sizeof(V7ReduceMatrixDesc),
                                     cudaMemcpyHostToDevice, cudaStreamPerThread);
        }
    }

    size_t mat_cursor = 0;
    for (const auto& g : groups) {
        if (status != cudaSuccess || g.mats.empty()) break;
        const V7ReduceMatrixDesc* dm = dev_mats_slab + mat_cursor;
        mat_cursor += g.mats.size();
        switch (g.num_pts) {
            case 1U:
                status = v7_launch_reduce_multi_kernel<1>(
                    g.reduced->values + g.row_start, dm, g.mats.size(),
                    g.height, g.row_start, w->inv_denoms, w->col_weights,
                    g.group_pts);
                break;
            case 2U:
                status = v7_launch_reduce_multi_kernel<2>(
                    g.reduced->values + g.row_start, dm, g.mats.size(),
                    g.height, g.row_start, w->inv_denoms, w->col_weights,
                    g.group_pts);
                break;
            case 3U:
                status = v7_launch_reduce_multi_kernel<3>(
                    g.reduced->values + g.row_start, dm, g.mats.size(),
                    g.height, g.row_start, w->inv_denoms, w->col_weights,
                    g.group_pts);
                break;
            default:
                status = v7_launch_reduce_multi_kernel<4>(
                    g.reduced->values + g.row_start, dm, g.mats.size(),
                    g.height, g.row_start, w->inv_denoms, w->col_weights,
                    g.group_pts);
                break;
        }
    }
    const cudaError_t f_slab = v7_free(dev_mats_slab);
    if (status == cudaSuccess) status = f_slab;
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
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
    const size_t row_tiles_2pt = (row_count + V7_INTERP_ROWS - 1) / V7_INTERP_ROWS;
    const size_t row_tiles_1pt = (row_count + V7_INTERP_ROWS_1PT - 1) / V7_INTERP_ROWS_1PT;
    const size_t col_tiles = (width + V7_INTERP_COLUMNS - 1) / V7_INTERP_COLUMNS;
    const size_t partial_needed =
        (num_points >= 2) ? (row_tiles_2pt * width * 2) : (row_tiles_1pt * width);
    if (status == cudaSuccess) {
        status = v7_ensure_partials(w, partial_needed);
    }
    const dim3 block(V7_INTERP_COLUMNS, V7_INTERP_LANES);
    for (size_t p = 0; status == cudaSuccess && p < num_points;) {
        const bool pair = (p + 1 < num_points);
        const size_t row_tiles = pair ? row_tiles_2pt : row_tiles_1pt;
        const dim3 grid(static_cast<unsigned int>(row_tiles),
                        static_cast<unsigned int>(col_tiles));
        Ext5* p0 = w->partials;
        Ext5* p1 = pair ? (w->partials + row_tiles * width) : nullptr;
        if (pair) {
            v7_interpolate_chunk_tile_kernel<<<grid, block, 0, cudaStreamPerThread>>>(
                w->chunk_buf, w->coset, w->inv_denoms + inv_offsets[p],
                w->inv_denoms + inv_offsets[p + 1], p0, p1,
                width, row_start, row_count);
        } else {
            v7_interpolate_chunk_tile_1pt_kernel<<<grid, block, 0, cudaStreamPerThread>>>(
                w->chunk_buf, w->coset, w->inv_denoms + inv_offsets[p], p0,
                width, row_start, row_count);
        }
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

extern "C" int multi_stark_cuda_v7_fri_chunk_buf_prepare(
    int device_id, void* handle, size_t elements, uint64_t** out_dev_ptr) {
    if (!handle || !out_dev_ptr || elements == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *out_dev_ptr = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    status = v7_ensure_chunk_buf(w, elements);
    if (status == cudaSuccess) {
        *out_dev_ptr = w->chunk_buf;
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_fri_chunk_interp_add_device(
    int device_id, void* handle, size_t width, size_t row_start,
    size_t row_count, const size_t* inv_offsets, size_t num_points) {
    if (!handle || !inv_offsets || width == 0 || row_count == 0 ||
        num_points == 0 || !v7_product_fits(row_count, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    const size_t elements = row_count * width;
    if (row_start + row_count > w->coset_count ||
        num_points * width > w->output_capacity ||
        !w->chunk_buf || elements > w->chunk_capacity) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t p = 0; p < num_points; ++p) {
        if (inv_offsets[p] > w->inv_count ||
            row_start + row_count > w->inv_count - inv_offsets[p]) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    const size_t row_tiles_2pt = (row_count + V7_INTERP_ROWS - 1) / V7_INTERP_ROWS;
    const size_t row_tiles_1pt = (row_count + V7_INTERP_ROWS_1PT - 1) / V7_INTERP_ROWS_1PT;
    const size_t col_tiles = (width + V7_INTERP_COLUMNS - 1) / V7_INTERP_COLUMNS;
    const size_t partial_needed =
        (num_points >= 2) ? (row_tiles_2pt * width * 2) : (row_tiles_1pt * width);
    status = v7_ensure_partials(w, partial_needed);
    const dim3 block(V7_INTERP_COLUMNS, V7_INTERP_LANES);
    for (size_t p = 0; status == cudaSuccess && p < num_points;) {
        const bool pair = (p + 1 < num_points);
        const size_t row_tiles = pair ? row_tiles_2pt : row_tiles_1pt;
        const dim3 grid(static_cast<unsigned int>(row_tiles),
                        static_cast<unsigned int>(col_tiles));
        Ext5* p0 = w->partials;
        Ext5* p1 = pair ? (w->partials + row_tiles * width) : nullptr;
        if (pair) {
            v7_interpolate_chunk_tile_kernel<<<grid, block, 0, cudaStreamPerThread>>>(
                w->chunk_buf, w->coset, w->inv_denoms + inv_offsets[p],
                w->inv_denoms + inv_offsets[p + 1], p0, p1,
                width, row_start, row_count);
        } else {
            v7_interpolate_chunk_tile_1pt_kernel<<<grid, block, 0, cudaStreamPerThread>>>(
                w->chunk_buf, w->coset, w->inv_denoms + inv_offsets[p], p0,
                width, row_start, row_count);
        }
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
    if (status == cudaSuccess && row_start + row_count < w->coset_count) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

// Batched 1-point interpolation over multiple packed circuits sitting in
// disjoint regions of `w->chunk_buf` (for batched GPU `pin` per `(height, shift)`):
// launches ONE `v7_interpolate_lde_blocks_kernel` + ONE finish + ONE D2H + ONE sync!
extern "C" int multi_stark_cuda_v7_fri_interp_chunk_slices_1pt(
    int device_id, void* handle, uint64_t* host_out, size_t total_width,
    const size_t* elem_offsets, const size_t* widths,
    const size_t* output_offsets, size_t slice_count, size_t height,
    size_t inv_offset, const uint64_t* scale) {
    if (device_id < 0 || !handle || !host_out || total_width == 0 ||
        !elem_offsets || !widths || !output_offsets || slice_count == 0 ||
        height == 0 || !scale) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    if (!w->chunk_buf || height > w->coset_count || inv_offset > w->inv_count ||
        height > w->inv_count - inv_offset) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (w->output_capacity < total_width) {
        if (w->output) {
            status = v7_free(w->output);
            w->output = nullptr;
            w->output_capacity = 0;
        }
        if (status == cudaSuccess) {
            status = v7_malloc(reinterpret_cast<void**>(&w->output),
                               total_width * sizeof(Ext5));
            if (status == cudaSuccess) w->output_capacity = total_width;
        }
    }

    const size_t partial_rows = (height + V7_INTERP_ROWS - 1) / V7_INTERP_ROWS;
    size_t partial_count = 0;
    size_t block_count = 0;
    size_t finish_count = 0;
    for (size_t s = 0; status == cudaSuccess && s < slice_count; ++s) {
        const size_t sw = widths[s];
        if (sw == 0 || !v7_product_fits(height, sw) ||
            elem_offsets[s] > w->chunk_capacity ||
            height * sw > w->chunk_capacity - elem_offsets[s] ||
            output_offsets[s] > total_width ||
            sw > total_width - output_offsets[s]) {
            status = cudaErrorInvalidValue;
            break;
        }
        const size_t col_tiles = (sw + V7_INTERP_COLUMNS - 1) / V7_INTERP_COLUMNS;
        partial_count += partial_rows * sw;
        block_count += partial_rows * col_tiles;
        finish_count += sw;
    }
    if (status == cudaSuccess) {
        status = v7_ensure_partials(w, partial_count);
    }

    V7InterpolationBlockDesc* host_blocks =
        status == cudaSuccess
            ? new (std::nothrow) V7InterpolationBlockDesc[block_count]
            : nullptr;
    V7InterpolationFinishDesc* host_finishes =
        status == cudaSuccess
            ? new (std::nothrow) V7InterpolationFinishDesc[finish_count]
            : nullptr;
    if (status == cudaSuccess && (!host_blocks || !host_finishes)) {
        status = cudaErrorMemoryAllocation;
    }

    const Ext5 scale_val = ext5_load(scale);
    size_t partial_at = 0;
    size_t block_at = 0;
    size_t finish_at = 0;
    for (size_t s = 0; status == cudaSuccess && s < slice_count; ++s) {
        const size_t sw = widths[s];
        const uint64_t* slice_ptr = w->chunk_buf + elem_offsets[s];
        Ext5* p0 = w->partials + partial_at;
        for (size_t row = 0; row < height; row += V7_INTERP_ROWS) {
            const size_t row_end =
                row + V7_INTERP_ROWS < height ? row + V7_INTERP_ROWS : height;
            for (size_t col = 0; col < sw; col += V7_INTERP_COLUMNS) {
                host_blocks[block_at++] = {
                    slice_ptr, w->coset, w->inv_denoms + inv_offset, nullptr,
                    p0, nullptr, sw, col, row, row_end,
                };
            }
        }
        for (size_t col = 0; col < sw; ++col) {
            host_finishes[finish_at++] = {
                w->output + output_offsets[s] + col, p0, partial_rows, sw, col,
                scale_val};
        }
        partial_at += partial_rows * sw;
    }

    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    const size_t blocks_bytes = block_count * sizeof(V7InterpolationBlockDesc);
    const size_t finishes_bytes =
        finish_count * sizeof(V7InterpolationFinishDesc);
    const size_t o_finishes = align64(blocks_bytes);
    uint8_t* desc_slab = nullptr;
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&desc_slab),
                           o_finishes + finishes_bytes);
    }
    V7InterpolationBlockDesc* dev_blocks =
        desc_slab ? reinterpret_cast<V7InterpolationBlockDesc*>(desc_slab) : nullptr;
    V7InterpolationFinishDesc* dev_finishes =
        desc_slab ? reinterpret_cast<V7InterpolationFinishDesc*>(desc_slab + o_finishes)
                  : nullptr;
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(dev_blocks, host_blocks, blocks_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(dev_finishes, host_finishes, finishes_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const dim3 block(V7_INTERP_COLUMNS, V7_INTERP_LANES);
        v7_interpolate_lde_blocks_kernel<<<static_cast<unsigned int>(block_count),
                                           block, 0, cudaStreamPerThread>>>(
            dev_blocks);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        v7_finish_lde_interpolation_blocks_kernel<<<
            static_cast<unsigned int>(finish_count), V7_THREADS,
            V7_THREADS * sizeof(Ext5), cudaStreamPerThread>>>(dev_finishes);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(host_out, w->output,
                                 total_width * sizeof(Ext5),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    const cudaError_t freed = v7_free(desc_slab);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    delete[] host_finishes;
    delete[] host_blocks;
    if (status == cudaSuccess) status = freed;
    if (status == cudaSuccess) status = synced;
    return static_cast<int>(status);
}

// 1-point device chunk accumulation into `w->output + output_offset` without
// forced host sync (allows batching multiple giant circuits in one workspace).
extern "C" int multi_stark_cuda_v7_fri_chunk_interp_add_device_at(
    int device_id, void* handle, size_t width, size_t row_start,
    size_t row_count, size_t inv_offset, size_t output_offset, bool sync_after) {
    if (device_id < 0 || !handle || width == 0 || row_count == 0 ||
        !v7_product_fits(row_count, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    const size_t elements = row_count * width;
    if (row_start + row_count > w->coset_count ||
        output_offset > w->output_capacity ||
        width > w->output_capacity - output_offset ||
        !w->chunk_buf || elements > w->chunk_capacity ||
        inv_offset > w->inv_count ||
        row_start + row_count > w->inv_count - inv_offset) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t row_tiles = (row_count + V7_INTERP_ROWS_1PT - 1) / V7_INTERP_ROWS_1PT;
    const size_t col_tiles = (width + V7_INTERP_COLUMNS - 1) / V7_INTERP_COLUMNS;
    status = v7_ensure_partials(w, row_tiles * width);
    if (status == cudaSuccess) {
        const dim3 block(V7_INTERP_COLUMNS, V7_INTERP_LANES);
        const dim3 grid(static_cast<unsigned int>(row_tiles),
                        static_cast<unsigned int>(col_tiles));
        v7_interpolate_chunk_tile_1pt_kernel<<<grid, block, 0, cudaStreamPerThread>>>(
            w->chunk_buf, w->coset, w->inv_denoms + inv_offset, w->partials,
            width, row_start, row_count);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        v7_accumulate_chunk_interp_partials_kernel<<<
            static_cast<unsigned int>(width), V7_THREADS,
            V7_THREADS * sizeof(Ext5), cudaStreamPerThread>>>(
            w->output + output_offset, w->partials, row_tiles, width);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess && sync_after) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

// 1-point host chunk accumulation into `w->output + output_offset`.
extern "C" int multi_stark_cuda_v7_fri_chunk_interp_add_at(
    int device_id, void* handle, const uint64_t* host_chunk, size_t width,
    size_t row_start, size_t row_count, size_t inv_offset,
    size_t output_offset) {
    if (device_id < 0 || !handle || !host_chunk || width == 0 ||
        row_count == 0 || !v7_product_fits(row_count, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* w = static_cast<ResidentV7FriWorkspace*>(handle);
    const size_t elements = row_count * width;
    if (row_start + row_count > w->coset_count ||
        output_offset > w->output_capacity ||
        width > w->output_capacity - output_offset ||
        inv_offset > w->inv_count ||
        row_start + row_count > w->inv_count - inv_offset) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    status = v7_ensure_chunk_buf(w, elements);
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(w->chunk_buf, host_chunk,
                                 elements * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = static_cast<cudaError_t>(
            multi_stark_cuda_v7_fri_chunk_interp_add_device_at(
                device_id, handle, width, row_start, row_count, inv_offset,
                output_offset, true));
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
        status = v7_launch_quotient_kernel(
            device_id, d_output, d_nodes, node_count, slot_count, d_roots,
            root_count, d_lookups, lookup_count, d_args, group_size, prep_ptr,
            prep_w, main_ptr, main_w, s2_ptr, s2_w, d_publics, d_selectors,
            d_alpha, constraint_count, delta_val, nullptr, false, quotient_size,
            next_step, &d_scratch);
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

// ============================================================================
// Resident v7 / v7-zk Stage-1 Interleave, LogUp Scan, Quotient Eval & ZK Slice
// ============================================================================

extern "C" int multi_stark_cuda_v7_zk_interleave_1x_to_lde(
    int device_id, void** output_handle, const uint64_t* host_1x,
    size_t height, size_t width, size_t log_blowup, bool keep_trace,
    const uint8_t* seed, uint64_t tag) {
    if (!output_handle || !host_1x || !seed || !v7_is_power_of_two(height) ||
        width == 0 || log_blowup >= sizeof(size_t) * 8 ||
        height > (SIZE_MAX >> (log_blowup + 1))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t ext_height = (height << 1) << log_blowup;
    if (!v7_product_fits(ext_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    uint64_t* values = nullptr;
    uint64_t* trace_dev = nullptr;
    status = v7_malloc(reinterpret_cast<void**>(&values),
                       ext_height * width * sizeof(uint64_t));
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&trace_dev),
                           height * width * sizeof(uint64_t));
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(trace_dev, host_1x,
                                 height * width * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const V7ZkCsprngKeyState key_state =
            blake2b512_prepare_v7_zk_csprng_key(seed);
        const size_t blocks = ((height * width) + 7U) >> 3;
        v7_zk_interleave_1x_kernel<<<v7_blocks_for(blocks), V7_THREADS, 0,
                                     cudaStreamPerThread>>>(
            values, trace_dev, height, width, key_state, tag);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess && !keep_trace) {
        status = v7_free(trace_dev);
        trace_dev = nullptr;
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const int wrap_rc = multi_stark_cuda_lde_wrap_device_buffer_with_trace(
            device_id, output_handle, values, ext_height, width, trace_dev,
            keep_trace ? height : 0);
        if (wrap_rc == 0) {
            values = nullptr;
            trace_dev = nullptr;
        } else {
            status = static_cast<cudaError_t>(wrap_rc);
        }
    }
    (void)v7_free(trace_dev);
    (void)v7_free(values);
    return static_cast<int>(status);
}

// Interleaves 1x `host_1x` (`height x width`) into a trace-only `ResidentLde`
// (`(2*height) x width`) for `v7-zk` `RecomputeLde` (`ld = 22..23` in <45 GiB VRAM!).
extern "C" int multi_stark_cuda_v7_zk_interleave_1x_to_trace(
    int device_id, void** output_handle, const uint64_t* host_1x,
    size_t height, size_t width, const uint8_t* seed, uint64_t tag) {
    if (device_id < 0 || !output_handle || !host_1x || !seed ||
        !v7_is_power_of_two(height) || width == 0 || height > (SIZE_MAX >> 1)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t base_h = height << 1;
    if (!v7_product_fits(base_h, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    uint64_t* interleaved = nullptr;
    uint64_t* src_dev = nullptr;
    status = v7_malloc(reinterpret_cast<void**>(&interleaved),
                       base_h * width * sizeof(uint64_t));
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&src_dev),
                           height * width * sizeof(uint64_t));
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(src_dev, host_1x,
                                 height * width * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const V7ZkCsprngKeyState key_state =
            blake2b512_prepare_v7_zk_csprng_key(seed);
        const size_t blocks = ((height * width) + 7U) >> 3;
        v7_zk_interleave_1x_kernel<<<v7_blocks_for(blocks), V7_THREADS, 0,
                                     cudaStreamPerThread>>>(
            interleaved, src_dev, height, width, key_state, tag);
        status = cudaGetLastError();
    }
    const cudaError_t freed_src = v7_free(src_dev);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = freed_src;
    if (status == cudaSuccess) status = synced;
    if (status == cudaSuccess) {
        const int wrap_rc = multi_stark_cuda_trace_from_device_1x(
            device_id, output_handle, interleaved, base_h, width);
        if (wrap_rc == 0) {
            interleaved = nullptr;
        } else {
            status = static_cast<cudaError_t>(wrap_rc);
        }
    }
    (void)v7_free(interleaved);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_zk_randomizer_lde_prep(
    int device_id, void** output_handle, size_t coeff_height, size_t width,
    size_t log_blowup, const uint8_t* seed, uint64_t tag) {
    if (!output_handle || !seed || !v7_is_power_of_two(coeff_height) ||
        width == 0 || log_blowup >= sizeof(size_t) * 8 ||
        coeff_height > (SIZE_MAX >> log_blowup)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t lde_height = coeff_height << log_blowup;
    if (!v7_product_fits(lde_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    uint64_t* values = nullptr;
    const size_t coeff_elems = coeff_height * width;
    const size_t total_elems = lde_height * width;
    status = v7_malloc(reinterpret_cast<void**>(&values),
                       total_elems * sizeof(uint64_t));
    if (status == cudaSuccess) {
        const V7ZkCsprngKeyState key_state =
            blake2b512_prepare_v7_zk_csprng_key(seed);
        const size_t blocks = (coeff_elems + 7U) >> 3;
        v7_zk_fill_csprng_kernel<<<v7_blocks_for(blocks), V7_THREADS, 0,
                                   cudaStreamPerThread>>>(
            values, coeff_elems, key_state, tag);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess && total_elems > coeff_elems) {
        status = cudaMemsetAsync(values + coeff_elems, 0,
                                 (total_elems - coeff_elems) * sizeof(uint64_t),
                                 cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const int wrap_rc = multi_stark_cuda_lde_wrap_device_buffer(
            device_id, output_handle, values, lde_height, width);
        if (wrap_rc == 0) {
            values = nullptr;
        } else {
            status = static_cast<cudaError_t>(wrap_rc);
        }
    }
    (void)v7_free(values);
    return static_cast<int>(status);
}

// Trace-only 1x randomizer polynomial `R(X)` (`coeff_height x width`) for
// `v7-zk` `RecomputeLde` Quotient commitments (`8x` less VRAM!).
extern "C" int multi_stark_cuda_v7_zk_randomizer_trace_prep(
    int device_id, void** output_handle, size_t coeff_height, size_t width,
    const uint8_t* seed, uint64_t tag) {
    if (device_id < 0 || !output_handle || !seed || !v7_is_power_of_two(coeff_height) ||
        width == 0 || !v7_product_fits(coeff_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    uint64_t* values = nullptr;
    const size_t coeff_elems = coeff_height * width;
    status = v7_malloc(reinterpret_cast<void**>(&values),
                       coeff_elems * sizeof(uint64_t));
    if (status == cudaSuccess) {
        const V7ZkCsprngKeyState key_state =
            blake2b512_prepare_v7_zk_csprng_key(seed);
        const size_t blocks = (coeff_elems + 7U) >> 3;
        v7_zk_fill_csprng_kernel<<<v7_blocks_for(blocks), V7_THREADS, 0,
                                   cudaStreamPerThread>>>(
            values, coeff_elems, key_state, tag);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const int wrap_rc = multi_stark_cuda_trace_from_device_1x(
            device_id, output_handle, values, coeff_height, width);
        if (wrap_rc == 0) {
            values = nullptr;
        } else {
            status = static_cast<cudaError_t>(wrap_rc);
        }
    }
    (void)v7_free(values);
    return static_cast<int>(status);
}

// Extracts 1x telescoping blinded `v7-zk` shifted quotient slices (`2*n x 5*2*qdeg`)
// directly from a forward-transformed quotient handle into a trace-only
// `ResidentLde` for `RecomputeLde` Quotient commitments (`8x` less VRAM!).
extern "C" int multi_stark_cuda_v7_quotient_shifted_coeffs_zk_from_transformed(
    int device_id, void** output_handle, const void* transformed_handle,
    const uint64_t* slice_weights, size_t quotient_degree, size_t trace_height,
    uint64_t gen_n, const uint8_t* seed, uint64_t circuit_tag) {
    if (device_id < 0 || !output_handle || !transformed_handle ||
        !slice_weights || !seed || !v7_is_power_of_two(quotient_degree) ||
        !v7_is_power_of_two(trace_height) || trace_height > (SIZE_MAX >> 1)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t num_slices = 2U * quotient_degree;
    const size_t coeff_height = 2U * trace_height;
    const size_t width = 5U * num_slices;
    const uint64_t* trans_ptr = nullptr;
    size_t trans_h = 0, trans_w = 0;
    if (multi_stark_cuda_lde_inspect(transformed_handle, &trans_ptr, &trans_h,
                                     &trans_w) != 0 ||
        !trans_ptr || trans_w != 5U || trans_h != trace_height * num_slices ||
        !v7_product_fits(coeff_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    uint64_t* values = nullptr;
    uint64_t* d_weights = nullptr;
    status = v7_malloc(reinterpret_cast<void**>(&values),
                       coeff_height * width * sizeof(uint64_t));
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&d_weights),
                           num_slices * sizeof(uint64_t));
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(d_weights, slice_weights,
                                 num_slices * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        const V7ZkCsprngKeyState csprng_key =
            blake2b512_prepare_v7_zk_csprng_key(seed);
        v7_gather_shifted_quotient_slices_zk_kernel<<<
            v7_blocks_for(trace_height), V7_THREADS, 0, cudaStreamPerThread>>>(
            values, trans_ptr, d_weights, trans_h, trace_height, num_slices,
            gl_canonicalize(gen_n), csprng_key, circuit_tag);
        status = cudaGetLastError();
    }
    const cudaError_t freed_w = v7_free(d_weights);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = freed_w;
    if (status == cudaSuccess) status = synced;
    if (status == cudaSuccess) {
        const int wrap_rc = multi_stark_cuda_trace_from_device_1x(
            device_id, output_handle, values, coeff_height, width);
        if (wrap_rc == 0) {
            values = nullptr;
        } else {
            status = static_cast<cudaError_t>(wrap_rc);
        }
    }
    (void)v7_free(values);
    return static_cast<int>(status);
}

// Resident Fp^5 LogUp graph scan -> LDE (or trace-only `ResidentLde` when
// `return_trace_only && added_bits == 0` for Stage-2 `RecomputeLde`).
// Supports `main_zk_interleaved == true` when `main_handle`'s device trace is
// already 2x-interleaved (`2 * height` rows with real trace in even rows `2*r`).
extern "C" int multi_stark_cuda_v7_lookup_graph_scan_v2(
    int device_id, void** output_handle, uint64_t* total_out,
    const void* nodes, size_t node_count, size_t slot_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, const void* preprocessed_handle,
    const uint64_t* preprocessed_host, size_t preprocessed_width,
    const void* main_handle, size_t height, size_t group_size,
    const uint64_t* beta, const uint64_t* gamma, size_t added_bits, bool is_zk,
    bool apply_first_row_delta_shift, const uint8_t* zk_seed, uint64_t zk_tag,
    bool main_zk_interleaved, bool return_trace_only) {
    if (device_id < 0 || !output_handle || !total_out || !v7_is_power_of_two(height) ||
        group_size == 0 || !beta || !gamma || added_bits >= sizeof(size_t) * 8 ||
        (is_zk && !zk_seed) || (return_trace_only && added_bits != 0)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t base_h = is_zk ? (height << 1) : height;
    if (base_h > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t extended_height = base_h << added_bits;
    *output_handle = nullptr;
    for (unsigned int k = 0; k < 5U; ++k) total_out[k] = 0ULL;

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    // Zero-lookup pass-through circuit.
    if (lookup_count == 0) {
        const size_t width = 5U;
        if (!v7_product_fits(extended_height, width)) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        uint64_t* values = nullptr;
        status = v7_malloc(reinterpret_cast<void**>(&values),
                           extended_height * width * sizeof(uint64_t));
        if (status == cudaSuccess) {
            if (!is_zk) {
                status = cudaMemsetAsync(values, 0,
                                         extended_height * width * sizeof(uint64_t),
                                         cudaStreamPerThread);
            } else {
                const V7ZkCsprngKeyState key_state =
                    blake2b512_prepare_v7_zk_csprng_key(zk_seed);
                const size_t blocks = ((height * width) + 7U) >> 3;
                v7_zk_interleave_1x_kernel<<<v7_blocks_for(blocks), V7_THREADS,
                                             0, cudaStreamPerThread>>>(
                    values, nullptr, height, width, key_state, zk_tag);
                status = cudaGetLastError();
            }
        }
        if (status == cudaSuccess) {
            status = cudaStreamSynchronize(cudaStreamPerThread);
        }
        if (status == cudaSuccess) {
            const int wrap_rc =
                return_trace_only
                    ? multi_stark_cuda_trace_from_device_1x(
                          device_id, output_handle, values, extended_height, width)
                    : multi_stark_cuda_lde_wrap_device_buffer(
                          device_id, output_handle, values, extended_height, width);
            if (wrap_rc == 0) {
                values = nullptr;
            } else {
                status = static_cast<cudaError_t>(wrap_rc);
            }
        }
        (void)v7_free(values);
        return static_cast<int>(status);
    }

    if (!nodes || node_count == 0 || slot_count == 0 || !lookups ||
        (lookup_arg_count > 0 && !lookup_args) || !main_handle) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    const uint64_t* main_trace = nullptr;
    size_t main_trace_h = 0, main_w = 0;
    const size_t expected_main_h = main_zk_interleaved ? (height << 1) : height;
    if (multi_stark_cuda_lde_inspect_trace(main_handle, &main_trace,
                                           &main_trace_h, &main_w) != 0 ||
        !main_trace || main_trace_h != expected_main_h) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    const uint64_t* prep_dev_trace = nullptr;
    size_t prep_trace_h = 0, prep_w = preprocessed_width;
    if (preprocessed_handle != nullptr) {
        size_t inspected_w = 0;
        if (multi_stark_cuda_lde_inspect_trace(preprocessed_handle, &prep_dev_trace,
                                               &prep_trace_h, &inspected_w) == 0 &&
            prep_dev_trace != nullptr && prep_trace_h == height) {
            prep_w = inspected_w;
        } else {
            prep_dev_trace = nullptr;
        }
    }
    const bool prep_tiled = (prep_dev_trace == nullptr && preprocessed_host != nullptr && prep_w > 0);

    const size_t groups = (lookup_count + group_size - 1) / group_size;
    const size_t width = 5U * groups;
    const size_t count = height * groups;
    constexpr size_t LOOKUP_ROWS_PER_CHUNK = size_t(1) << 16;
    const size_t chunk_rows =
        height < LOOKUP_ROWS_PER_CHUNK ? height : LOOKUP_ROWS_PER_CHUNK;
    const size_t message_count = chunk_rows * lookup_count;
    if (!v7_product_fits(extended_height, width) ||
        !v7_product_fits(height, lookup_count)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    size_t meta_bytes = 0;
    auto res_meta = [&](size_t n) {
        const size_t at = meta_bytes;
        meta_bytes += align64(n);
        return at;
    };
    const size_t o_nodes = res_meta(node_count * sizeof(V7ConstraintNode));
    const size_t o_lookups = res_meta(lookup_count * sizeof(V7ConstraintLookup));
    const size_t o_args = res_meta(lookup_arg_count * sizeof(uint32_t));

    size_t work_bytes = 0;
    auto res_work = [&](size_t n) {
        const size_t at = work_bytes;
        work_bytes += align64(n);
        return at;
    };
    const size_t o_adj = res_work(message_count * sizeof(Ext5));
    const size_t o_norms = res_work(message_count * sizeof(uint64_t));
    const size_t o_inv = res_work(message_count * sizeof(uint64_t));
    const size_t o_mult = res_work(message_count * sizeof(uint64_t));
    const size_t o_deltas = res_work(count * sizeof(Ext5));
    const size_t o_total = res_work(sizeof(Ext5));
    const size_t o_scan_tmp = is_zk ? res_work(count * sizeof(Ext5)) : 0;

    uint8_t* meta_slab = nullptr;
    uint8_t* work_slab = nullptr;
    uint64_t* values = nullptr;
    uint64_t* d_scratch = nullptr;
    uint64_t* prep_chunk = nullptr;

    status = v7_malloc(reinterpret_cast<void**>(&meta_slab), meta_bytes);
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&work_slab), work_bytes);
    }
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&values),
                           extended_height * width * sizeof(uint64_t));
    }
    if (status == cudaSuccess && prep_tiled) {
        status = v7_malloc(reinterpret_cast<void**>(&prep_chunk),
                           (chunk_rows + 1) * prep_w * sizeof(uint64_t));
    }

    auto* d_nodes = reinterpret_cast<V7ConstraintNode*>(meta_slab + o_nodes);
    auto* d_lookups =
        reinterpret_cast<V7ConstraintLookup*>(meta_slab + o_lookups);
    auto* d_args = reinterpret_cast<uint32_t*>(meta_slab + o_args);
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(d_nodes, nodes,
                                 node_count * sizeof(V7ConstraintNode),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(d_lookups, lookups,
                                 lookup_count * sizeof(V7ConstraintLookup),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess && lookup_arg_count > 0) {
        status = cudaMemcpyAsync(d_args, lookup_args,
                                 lookup_arg_count * sizeof(uint32_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }

    auto* d_adj = reinterpret_cast<Ext5*>(work_slab + o_adj);
    auto* d_norms = reinterpret_cast<uint64_t*>(work_slab + o_norms);
    auto* d_inv = reinterpret_cast<uint64_t*>(work_slab + o_inv);
    auto* d_mult = reinterpret_cast<uint64_t*>(work_slab + o_mult);
    auto* d_deltas = reinterpret_cast<Ext5*>(work_slab + o_deltas);
    auto* d_total = reinterpret_cast<Ext5*>(work_slab + o_total);
    Ext5* d_scan =
        is_zk ? reinterpret_cast<Ext5*>(work_slab + o_scan_tmp)
              : reinterpret_cast<Ext5*>(values);

    // Cached per-device shared-memory budget + SM count for `v7_lookup_messages_graph_kernel`.
    static volatile int lg_props_lock = 0;
    static bool lg_props_init[64] = {};
    static size_t lg_smem_budget[64] = {};
    static size_t lg_sm_count[64] = {};
    size_t smem_budget = 48 * 1024;
    size_t sm_count = 64;
    if (status == cudaSuccess && device_id >= 0 && device_id < 64) {
        while (__sync_lock_test_and_set(&lg_props_lock, 1)) {}
        if (!lg_props_init[device_id]) {
            int max_optin = 0;
            size_t budget = 48 * 1024;
            if (cudaDeviceGetAttribute(&max_optin,
                                       cudaDevAttrMaxSharedMemoryPerBlockOptin,
                                       device_id) == cudaSuccess &&
                max_optin > 48 * 1024) {
                const size_t target = static_cast<size_t>(max_optin) > 96 * 1024
                                          ? 96 * 1024
                                          : static_cast<size_t>(max_optin);
                if (cudaFuncSetAttribute(
                        v7_lookup_messages_graph_kernel<false>,
                        cudaFuncAttributeMaxDynamicSharedMemorySize,
                        static_cast<int>(target)) == cudaSuccess) {
                    budget = target;
                } else {
                    (void)cudaGetLastError();
                }
            }
            (void)cudaFuncSetAttribute(
                v7_lookup_messages_graph_kernel<false>,
                cudaFuncAttributePreferredSharedMemoryCarveout,
                static_cast<int>(cudaSharedmemCarveoutMaxShared));
            (void)cudaFuncSetAttribute(
                v7_lookup_messages_graph_kernel<true>,
                cudaFuncAttributePreferredSharedMemoryCarveout,
                static_cast<int>(cudaSharedmemCarveoutMaxL1));
            int sms = 0;
            if (cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount,
                                       device_id) != cudaSuccess || sms <= 0) {
                sms = 64;
                (void)cudaGetLastError();
            }
            lg_smem_budget[device_id] = budget;
            lg_sm_count[device_id] = static_cast<size_t>(sms);
            lg_props_init[device_id] = true;
        }
        smem_budget = lg_smem_budget[device_id];
        sm_count = lg_sm_count[device_id];
        __sync_lock_release(&lg_props_lock);
    }
    const size_t bytes_per_thread = slot_count * sizeof(uint64_t);
    // Avoid 1-2 warp/SM occupancy cliffs by requiring >= 2 blocks of 128 (or
    // >= 4 blocks of 64) to fit in shared memory; otherwise promote to SM-aligned
    // L1/L2-cached global scratch.
    size_t tile = 0;
    for (size_t cand : {size_t(128), size_t(64)}) {
        const size_t dyn = cand * bytes_per_thread;
        if (dyn * 2U <= smem_budget) {
            tile = cand;
            break;
        }
    }
    const bool use_global = (tile == 0);
    if (use_global) tile = 128;
    const size_t block_cap = use_global ? std::min<size_t>(sm_count * 4U, 4096U) : 4096U;
    if (status == cudaSuccess && use_global) {
        const size_t max_blocks =
            std::min((chunk_rows + tile - 1) / tile, block_cap);
        status = v7_malloc(reinterpret_cast<void**>(&d_scratch),
                           max_blocks * slot_count * tile * sizeof(uint64_t));
    }

    const Ext5 beta_ext = ext5_load(beta);
    const Ext5 gamma_ext = ext5_load(gamma);

    for (size_t row_start = 0; status == cudaSuccess && row_start < height;
         row_start += LOOKUP_ROWS_PER_CHUNK) {
        const size_t rows = height - row_start < LOOKUP_ROWS_PER_CHUNK
                                ? height - row_start
                                : LOOKUP_ROWS_PER_CHUNK;
        const size_t messages = rows * lookup_count;
        const size_t blocks = std::min((rows + tile - 1) / tile, block_cap);
        if (prep_tiled) {
            status = cudaMemcpyAsync(prep_chunk,
                                     preprocessed_host + row_start * prep_w,
                                     rows * prep_w * sizeof(uint64_t),
                                     cudaMemcpyHostToDevice,
                                     cudaStreamPerThread);
            const size_t next_row = (row_start + rows) & (height - 1);
            if (status == cudaSuccess) {
                status = cudaMemcpyAsync(prep_chunk + rows * prep_w,
                                         preprocessed_host + next_row * prep_w,
                                         prep_w * sizeof(uint64_t),
                                         cudaMemcpyHostToDevice,
                                         cudaStreamPerThread);
            }
        }
        if (status == cudaSuccess) {
            const uint64_t* prep_ptr =
                prep_tiled ? prep_chunk : prep_dev_trace;
            if (use_global) {
                v7_lookup_messages_graph_kernel<true>
                    <<<static_cast<unsigned int>(blocks),
                       static_cast<unsigned int>(tile), 0,
                       cudaStreamPerThread>>>(
                        d_adj, d_norms, d_mult, d_nodes, node_count, slot_count,
                        d_lookups, lookup_count, d_args, prep_ptr, prep_w,
                        prep_tiled, main_trace, main_w, false,
                        main_zk_interleaved, beta_ext, gamma_ext, height,
                        row_start, rows, d_scratch);
            } else {
                v7_lookup_messages_graph_kernel<false>
                    <<<static_cast<unsigned int>(blocks),
                       static_cast<unsigned int>(tile),
                       tile * bytes_per_thread, cudaStreamPerThread>>>(
                        d_adj, d_norms, d_mult, d_nodes, node_count, slot_count,
                        d_lookups, lookup_count, d_args, prep_ptr, prep_w,
                        prep_tiled, main_trace, main_w, false,
                        main_zk_interleaved, beta_ext, gamma_ext, height,
                        row_start, rows, nullptr);
            }
            status = cudaGetLastError();
        }
        if (status == cudaSuccess) {
            status = v7_batch_inverse_norms(d_inv, d_norms, messages);
        }
        if (status == cudaSuccess) {
            v7_lookup_group_deltas_kernel<<<v7_blocks_for(rows * groups),
                                            V7_THREADS, 0,
                                            cudaStreamPerThread>>>(
                d_deltas + row_start * groups, d_mult, d_adj, d_inv, rows,
                lookup_count, group_size);
            status = cudaGetLastError();
        }
    }

    if (status == cudaSuccess) {
        status = v7_exclusive_scan_ext5(d_scan, d_deltas, count);
    }
    if (status == cudaSuccess) {
        v7_compute_scan_total_kernel<<<1, 1, 0, cudaStreamPerThread>>>(
            d_total, d_scan + (count - 1), d_deltas + (count - 1));
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(total_out, d_total, sizeof(Ext5),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    if (status == cudaSuccess && is_zk) {
        const V7ZkCsprngKeyState key_state =
            blake2b512_prepare_v7_zk_csprng_key(zk_seed);
        const size_t blocks = ((height * width) + 7U) >> 3;
        v7_zk_interleave_stage2_kernel<<<v7_blocks_for(blocks), V7_THREADS, 0,
                                         cudaStreamPerThread>>>(
            values, reinterpret_cast<const uint64_t*>(d_scan), height, width,
            apply_first_row_delta_shift, d_total, key_state, zk_tag);
        status = cudaGetLastError();
    }

    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    (void)v7_free(prep_chunk);
    (void)v7_free(d_scratch);
    (void)v7_free(work_slab);
    (void)v7_free(meta_slab);
    if (status == cudaSuccess) status = synced;

    if (status == cudaSuccess) {
        const int wrap_rc =
            return_trace_only
                ? multi_stark_cuda_trace_from_device_1x(
                      device_id, output_handle, values, extended_height, width)
                : multi_stark_cuda_lde_wrap_device_buffer(
                      device_id, output_handle, values, extended_height, width);
        if (wrap_rc == 0) {
            values = nullptr;
        } else {
            status = static_cast<cudaError_t>(wrap_rc);
        }
    }
    (void)v7_free(values);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_lookup_graph_scan(
    int device_id, void** output_handle, uint64_t* total_out,
    const void* nodes, size_t node_count, size_t slot_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, const void* preprocessed_handle,
    const uint64_t* preprocessed_host, size_t preprocessed_width,
    const void* main_handle, size_t height, size_t group_size,
    const uint64_t* beta, const uint64_t* gamma, size_t added_bits, bool is_zk,
    bool apply_first_row_delta_shift, const uint8_t* zk_seed, uint64_t zk_tag) {
    return multi_stark_cuda_v7_lookup_graph_scan_v2(
        device_id, output_handle, total_out, nodes, node_count, slot_count,
        lookups, lookup_count, lookup_args, lookup_arg_count,
        preprocessed_handle, preprocessed_host, preprocessed_width, main_handle,
        height, group_size, beta, gamma, added_bits, is_zk,
        apply_first_row_delta_shift, zk_seed, zk_tag, false, false);
}

// Resident Fp^5 LogUp direct scan from host-materialized `LookupValues` (fallback
// when stage-1 device trace was not retained or lookup graph encoding declined).
extern "C" int multi_stark_cuda_v7_lookup_direct_scan_v2(
    int device_id, void** output_handle, uint64_t* total_out,
    const uint64_t* multiplicities, const uint64_t* args,
    const size_t* arg_offsets, size_t height, size_t num_lookups,
    size_t args_width, size_t group_size, const uint64_t* beta,
    const uint64_t* gamma, size_t added_bits, bool is_zk,
    bool apply_first_row_delta_shift, const uint8_t* zk_seed, uint64_t zk_tag,
    bool return_trace_only) {
    if (device_id < 0 || !output_handle || !total_out || !v7_is_power_of_two(height) ||
        group_size == 0 || !beta || !gamma || added_bits >= sizeof(size_t) * 8 ||
        (is_zk && !zk_seed) || (return_trace_only && added_bits != 0)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (num_lookups == 0) {
        return multi_stark_cuda_v7_lookup_graph_scan_v2(
            device_id, output_handle, total_out, nullptr, 0, 0, nullptr, 0,
            nullptr, 0, nullptr, nullptr, 0, nullptr, height, group_size, beta,
            gamma, added_bits, is_zk, apply_first_row_delta_shift, zk_seed,
            zk_tag, false, return_trace_only);
    }
    if (!multiplicities || !arg_offsets || (args_width > 0 && !args)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t base_h = is_zk ? (height << 1) : height;
    if (base_h > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t extended_height = base_h << added_bits;
    const size_t groups = (num_lookups + group_size - 1) / group_size;
    const size_t width = 5U * groups;
    const size_t count = height * groups;
    constexpr size_t LOOKUP_ROWS_PER_CHUNK = size_t(1) << 16;
    const size_t chunk_rows =
        height < LOOKUP_ROWS_PER_CHUNK ? height : LOOKUP_ROWS_PER_CHUNK;
    const size_t message_count = chunk_rows * num_lookups;
    if (!v7_product_fits(extended_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    size_t work_bytes = 0;
    auto res_work = [&](size_t n) {
        const size_t at = work_bytes;
        work_bytes += align64(n);
        return at;
    };
    const size_t o_dm = res_work(message_count * sizeof(uint64_t));
    const size_t o_da =
        args_width ? res_work(chunk_rows * args_width * sizeof(uint64_t)) : 0;
    const size_t o_off = res_work((num_lookups + 1) * sizeof(size_t));
    const size_t o_adj = res_work(message_count * sizeof(Ext5));
    const size_t o_norms = res_work(message_count * sizeof(uint64_t));
    const size_t o_inv = res_work(message_count * sizeof(uint64_t));
    const size_t o_deltas = res_work(count * sizeof(Ext5));
    const size_t o_total = res_work(sizeof(Ext5));
    const size_t o_scan_tmp = is_zk ? res_work(count * sizeof(Ext5)) : 0;

    uint8_t* work_slab = nullptr;
    uint64_t* values = nullptr;
    status = v7_malloc(reinterpret_cast<void**>(&work_slab), work_bytes);
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&values),
                           extended_height * width * sizeof(uint64_t));
    }

    auto* dm = reinterpret_cast<uint64_t*>(work_slab + o_dm);
    auto* da = args_width ? reinterpret_cast<uint64_t*>(work_slab + o_da) : nullptr;
    auto* d_off = reinterpret_cast<size_t*>(work_slab + o_off);
    auto* d_adj = reinterpret_cast<Ext5*>(work_slab + o_adj);
    auto* d_norms = reinterpret_cast<uint64_t*>(work_slab + o_norms);
    auto* d_inv = reinterpret_cast<uint64_t*>(work_slab + o_inv);
    auto* d_deltas = reinterpret_cast<Ext5*>(work_slab + o_deltas);
    auto* d_total = reinterpret_cast<Ext5*>(work_slab + o_total);
    Ext5* d_scan =
        is_zk ? reinterpret_cast<Ext5*>(work_slab + o_scan_tmp)
              : reinterpret_cast<Ext5*>(values);

    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(d_off, arg_offsets,
                                 (num_lookups + 1) * sizeof(size_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }

    const Ext5 beta_ext = ext5_load(beta);
    const Ext5 gamma_ext = ext5_load(gamma);
    for (size_t row_start = 0; status == cudaSuccess && row_start < height;
         row_start += LOOKUP_ROWS_PER_CHUNK) {
        const size_t rows = height - row_start < LOOKUP_ROWS_PER_CHUNK
                                ? height - row_start
                                : LOOKUP_ROWS_PER_CHUNK;
        const size_t messages = rows * num_lookups;
        status = cudaMemcpyAsync(dm, multiplicities + row_start * num_lookups,
                                 messages * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
        if (status == cudaSuccess && args_width > 0) {
            status = cudaMemcpyAsync(da, args + row_start * args_width,
                                     rows * args_width * sizeof(uint64_t),
                                     cudaMemcpyHostToDevice,
                                     cudaStreamPerThread);
        }
        if (status == cudaSuccess) {
            v7_lookup_messages_direct_kernel<<<v7_blocks_for(messages),
                                               V7_THREADS, 0,
                                               cudaStreamPerThread>>>(
                d_adj, d_norms, dm, da, d_off, rows, num_lookups, args_width,
                beta_ext, gamma_ext);
            status = cudaGetLastError();
        }
        if (status == cudaSuccess) {
            status = v7_batch_inverse_norms(d_inv, d_norms, messages);
        }
        if (status == cudaSuccess) {
            v7_lookup_group_deltas_kernel<<<v7_blocks_for(rows * groups),
                                            V7_THREADS, 0,
                                            cudaStreamPerThread>>>(
                d_deltas + row_start * groups, dm, d_adj, d_inv, rows,
                num_lookups, group_size);
            status = cudaGetLastError();
        }
    }

    if (status == cudaSuccess) {
        status = v7_exclusive_scan_ext5(d_scan, d_deltas, count);
    }
    if (status == cudaSuccess) {
        v7_compute_scan_total_kernel<<<1, 1, 0, cudaStreamPerThread>>>(
            d_total, d_scan + (count - 1), d_deltas + (count - 1));
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(total_out, d_total, sizeof(Ext5),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    if (status == cudaSuccess && is_zk) {
        const V7ZkCsprngKeyState key_state =
            blake2b512_prepare_v7_zk_csprng_key(zk_seed);
        const size_t blocks = ((height * width) + 7U) >> 3;
        v7_zk_interleave_stage2_kernel<<<v7_blocks_for(blocks), V7_THREADS, 0,
                                         cudaStreamPerThread>>>(
            values, reinterpret_cast<const uint64_t*>(d_scan), height, width,
            apply_first_row_delta_shift, d_total, key_state, zk_tag);
        status = cudaGetLastError();
    }

    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    (void)v7_free(work_slab);
    if (status == cudaSuccess) status = synced;

    if (status == cudaSuccess) {
        const int wrap_rc =
            return_trace_only
                ? multi_stark_cuda_trace_from_device_1x(
                      device_id, output_handle, values, extended_height, width)
                : multi_stark_cuda_lde_wrap_device_buffer(
                      device_id, output_handle, values, extended_height, width);
        if (wrap_rc == 0) {
            values = nullptr;
        } else {
            status = static_cast<cudaError_t>(wrap_rc);
        }
    }
    (void)v7_free(values);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_v7_lookup_direct_scan(
    int device_id, void** output_handle, uint64_t* total_out,
    const uint64_t* multiplicities, const uint64_t* args,
    const size_t* arg_offsets, size_t height, size_t num_lookups,
    size_t args_width, size_t group_size, const uint64_t* beta,
    const uint64_t* gamma, size_t added_bits, bool is_zk,
    bool apply_first_row_delta_shift, const uint8_t* zk_seed, uint64_t zk_tag) {
    return multi_stark_cuda_v7_lookup_direct_scan_v2(
        device_id, output_handle, total_out, multiplicities, args, arg_offsets,
        height, num_lookups, args_width, group_size, beta, gamma, added_bits,
        is_zk, apply_first_row_delta_shift, zk_seed, zk_tag, false);
}

// Evaluates Fp^5 quotient directly into the staged region of the final output
// `ResidentLde` buffer (zero host copy!), ready for batched `sppark` forward NTT
// and slice gathering (both non-ZK `v7` and `v7-zk` with optional `delta_rows`).
extern "C" int multi_stark_cuda_v7_quotient_eval_resident(
    int device_id, void** output_handle, const void* nodes, size_t node_count,
    size_t slot_count, const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size,
    const void* preprocessed_handle, const void* main_handle,
    const void* stage2_handle, const void* delta_rows_handle,
    bool logup_use_first, const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta, size_t quotient_size,
    size_t next_step, size_t quotient_degree, size_t log_blowup, bool is_zk) {
    if (!output_handle || !nodes || node_count == 0 ||
        (root_count > 0 && !roots) || (lookup_count > 0 && !lookups) ||
        (lookup_arg_count > 0 && !lookup_args) || group_size == 0 ||
        !main_handle || !stage2_handle || !publics || public_count < 10 ||
        !alpha || constraint_count == 0 || !delta ||
        !v7_is_power_of_two(quotient_size) || !v7_is_power_of_two(next_step) ||
        next_step > quotient_size || !v7_is_power_of_two(quotient_degree) ||
        log_blowup == 0 || log_blowup >= sizeof(size_t) * 8) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    const size_t num_slices = is_zk ? (2U * quotient_degree) : quotient_degree;
    if (quotient_size % num_slices != 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t trace_height = quotient_size / num_slices;
    const size_t coeff_height = is_zk ? (2U * trace_height) : trace_height;
    if (coeff_height > (SIZE_MAX >> log_blowup)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t lde_height = coeff_height << log_blowup;
    const size_t width = 5U * num_slices;
    if (!v7_product_fits(lde_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t staged_offset = (is_zk ? 2U : 1U) * 5U * quotient_size;
    if (staged_offset + 5U * quotient_size > lde_height * width) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    const uint64_t *prep_ptr = nullptr, *main_ptr = nullptr, *s2_ptr = nullptr;
    const uint64_t* delta_rows_ptr = nullptr;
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
    if (delta_rows_handle != nullptr) {
        size_t dh = 0, dw = 0;
        if (multi_stark_cuda_lde_inspect(delta_rows_handle, &delta_rows_ptr,
                                         &dh, &dw) != 0 ||
            !delta_rows_ptr || dh < quotient_size || dw != 5U) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }

    *output_handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    size_t meta_bytes = 0;
    auto res_meta = [&](size_t n) {
        const size_t at = meta_bytes;
        meta_bytes += align64(n);
        return at;
    };
    const size_t o_nodes = res_meta(node_count * sizeof(V7ConstraintNode));
    const size_t o_roots = res_meta(root_count * sizeof(V7QuotientRoot));
    const size_t o_lookups = res_meta(lookup_count * sizeof(V7QuotientLookup));
    const size_t o_args = res_meta(lookup_arg_count * sizeof(uint32_t));
    const size_t o_publics = res_meta(public_count * sizeof(uint64_t));
    const size_t o_alpha = res_meta(5U * constraint_count * sizeof(uint64_t));

    uint8_t* meta_slab = nullptr;
    uint64_t* d_selectors = nullptr;
    uint64_t* values = nullptr;
    uint64_t* d_scratch = nullptr;

    status = v7_malloc(reinterpret_cast<void**>(&meta_slab), meta_bytes);
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&d_selectors),
                           4U * quotient_size * sizeof(uint64_t));
    }
    if (status == cudaSuccess) {
        status = v7_malloc(reinterpret_cast<void**>(&values),
                           lde_height * width * sizeof(uint64_t));
    }

    auto* d_nodes = reinterpret_cast<V7ConstraintNode*>(meta_slab + o_nodes);
    auto* d_roots = root_count > 0
                        ? reinterpret_cast<V7QuotientRoot*>(meta_slab + o_roots)
                        : nullptr;
    auto* d_lookups =
        lookup_count > 0
            ? reinterpret_cast<V7QuotientLookup*>(meta_slab + o_lookups)
            : nullptr;
    auto* d_args = lookup_arg_count > 0
                       ? reinterpret_cast<uint32_t*>(meta_slab + o_args)
                       : nullptr;
    auto* d_publics = reinterpret_cast<uint64_t*>(meta_slab + o_publics);
    auto* d_alpha = reinterpret_cast<uint64_t*>(meta_slab + o_alpha);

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
                                 5U * constraint_count * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = v7_generate_coset_selectors(
            d_selectors, quotient_size, next_step, coset_shift, coset_generator,
            trace_last, vanishing_start, vanishing_step);
    }
    if (status == cudaSuccess) {
        const Ext5 delta_val = ext5_load(delta);
        Ext5* staged_out = reinterpret_cast<Ext5*>(values + staged_offset);
        status = v7_launch_quotient_kernel(
            device_id, staged_out, d_nodes, node_count, slot_count, d_roots,
            root_count, d_lookups, lookup_count, d_args, group_size, prep_ptr,
            prep_w, main_ptr, main_w, s2_ptr, s2_w, d_publics, d_selectors,
            d_alpha, constraint_count, delta_val,
            reinterpret_cast<const Ext5*>(delta_rows_ptr), logup_use_first,
            quotient_size, next_step, &d_scratch);
    }

    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    (void)v7_free(d_scratch);
    (void)v7_free(d_selectors);
    (void)v7_free(meta_slab);
    if (status == cudaSuccess) status = synced;

    if (status == cudaSuccess) {
        const int wrap_rc = multi_stark_cuda_lde_wrap_device_buffer(
            device_id, output_handle, values, lde_height, width);
        if (wrap_rc == 0) {
            values = nullptr;
        } else {
            status = static_cast<cudaError_t>(wrap_rc);
        }
    }
    (void)v7_free(values);
    return static_cast<int>(status);
}

// Phase B2 (ZK) of deferred v7-zk quotient LDE: gathers telescoping blinded
// shifted slices `[0..2*n)` from transformed storage at `values + 2*5*qsize`
// and zero-pads `[2*n..lde_height)` for all circuits in one GPU batch.
extern "C" int multi_stark_cuda_v7_quotient_gather_slices_zk_batch(
    int device_id, void* const* handles, const size_t* quotient_sizes,
    const size_t* quotient_degrees, const uint64_t* const* slice_weights,
    const uint64_t* gen_ns, size_t count, size_t log_blowup,
    const uint8_t* seed) {
    if (!handles || !quotient_sizes || !quotient_degrees || !slice_weights ||
        !gen_ns || !seed || count == 0 || log_blowup == 0 ||
        log_blowup >= sizeof(size_t) * 8) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    const V7ZkCsprngKeyState csprng_key =
        blake2b512_prepare_v7_zk_csprng_key(seed);
    size_t max_slices = 0;
    for (size_t i = 0; i < count; ++i) {
        const size_t num_slices = 2U * quotient_degrees[i];
        if (num_slices > max_slices) max_slices = num_slices;
    }
    uint64_t* d_weights = nullptr;
    status = v7_malloc(reinterpret_cast<void**>(&d_weights),
                       max_slices * sizeof(uint64_t));

    for (size_t i = 0; status == cudaSuccess && i < count; ++i) {
        const uint64_t* val_const = nullptr;
        size_t lde_h = 0, lde_w = 0;
        const size_t qsize = quotient_sizes[i];
        const size_t qdeg = quotient_degrees[i];
        const size_t num_slices = 2U * qdeg;
        if (!handles[i] || !slice_weights[i] || !v7_is_power_of_two(qsize) ||
            !v7_is_power_of_two(qdeg) || qsize % num_slices != 0 ||
            multi_stark_cuda_lde_inspect(handles[i], &val_const, &lde_h,
                                         &lde_w) != 0 ||
            !val_const) {
            status = cudaErrorInvalidValue;
            break;
        }
        const size_t n = qsize / num_slices;
        const size_t width = 5U * num_slices;
        const size_t expected_lde_h = (2U * n) << log_blowup;
        if (lde_h != expected_lde_h || lde_w != width) {
            status = cudaErrorInvalidValue;
            break;
        }
        uint64_t* values = const_cast<uint64_t*>(val_const);
        const uint64_t* transformed = values + 2U * 5U * qsize;
        status = cudaMemcpyAsync(d_weights, slice_weights[i],
                                 num_slices * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
        if (status == cudaSuccess) {
            v7_gather_shifted_quotient_slices_zk_kernel<<<
                v7_blocks_for(n), V7_THREADS, 0, cudaStreamPerThread>>>(
                values, transformed, d_weights, qsize, n, num_slices,
                gl_canonicalize(gen_ns[i]), csprng_key,
                static_cast<uint64_t>(0x51554f5400000000ULL | i));
            status = cudaGetLastError();
        }
        if (status == cudaSuccess) {
            const size_t coeff_elems = 2U * n * width;
            const size_t tail_elems = lde_h * width - coeff_elems;
            status = cudaMemsetAsync(values + coeff_elems, 0,
                                     tail_elems * sizeof(uint64_t),
                                     cudaStreamPerThread);
        }
        // Sync before reusing `d_weights` on the next circuit.
        if (status == cudaSuccess && i + 1 < count) {
            status = cudaStreamSynchronize(cudaStreamPerThread);
        }
    }
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    (void)v7_free(d_weights);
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
        if (absorb_tail_len <= 120U && (absorb_tail_len & 7U) == 0U) {
            switch (absorb_tail_len >> 3) {
                case 0U: v7_blake2b_grind_aligned_kernel<0U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 1U: v7_blake2b_grind_aligned_kernel<1U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 2U: v7_blake2b_grind_aligned_kernel<2U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 3U: v7_blake2b_grind_aligned_kernel<3U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 4U: v7_blake2b_grind_aligned_kernel<4U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 5U: v7_blake2b_grind_aligned_kernel<5U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 6U: v7_blake2b_grind_aligned_kernel<6U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 7U: v7_blake2b_grind_aligned_kernel<7U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 8U: v7_blake2b_grind_aligned_kernel<8U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 9U: v7_blake2b_grind_aligned_kernel<9U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 10U: v7_blake2b_grind_aligned_kernel<10U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 11U: v7_blake2b_grind_aligned_kernel<11U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 12U: v7_blake2b_grind_aligned_kernel<12U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 13U: v7_blake2b_grind_aligned_kernel<13U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                case 14U: v7_blake2b_grind_aligned_kernel<14U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
                default: v7_blake2b_grind_aligned_kernel<15U><<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(prefix, base, count, mask, d_min); break;
            }
        } else {
            v7_blake2b_grind_kernel<<<grid, V7_THREADS, 0, cudaStreamPerThread>>>(
                prefix, base, count, mask, d_min);
        }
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

// SPDX-License-Identifier: MIT OR Apache-2.0
//
// First-party CUDA kernels: Goldilocks arithmetic, BLAKE3 Merkle
// commitments, lookup and quotient construction and FRI over device-resident
// LDEs. Transforms go through the sppark adapter declared in ntt.cuh.

#include <cuda_runtime.h>
#include "goldilocks.cuh"

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <pthread.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/mman.h>
#endif
#include <algorithm>
#include <cstring>
#include <new>
#include "ntt.cuh"
#include "quotient_jit.cuh"

namespace multi_stark_cuda {

enum class Blake3DomainMode : uint32_t {
    Plain = 0,
    V6 = 1,
    V6Zk = 2,
};

struct Blake3SaltSeed {
    uint32_t words[8];
};

} // namespace multi_stark_cuda

namespace {

using namespace multi_stark_cuda;
constexpr unsigned int THREADS = 256;
constexpr unsigned int MAX_BLOCKS = 65535;
constexpr size_t BLAKE3_CHUNK_BYTES = 1024;
constexpr size_t MAX_DEVICE_LEAF_ROW_BYTES = size_t(1024) * 1024;
constexpr uint32_t BLAKE3_CHUNK_START = 1U << 0;
constexpr uint32_t BLAKE3_CHUNK_END = 1U << 1;
constexpr uint32_t BLAKE3_PARENT = 1U << 2;

inline bool cuda_memory_log_enabled() {
    static const bool enabled = getenv("MULTI_STARK_CUDA_MEMORY_LOG") != nullptr;
    return enabled;
}

inline bool s1_profile_enabled() {
    static const bool enabled = getenv("MULTI_STARK_S1_PROFILE") != nullptr;
    return enabled;
}

inline uint64_t monotonic_ns() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return static_cast<uint64_t>(ts.tv_sec) * 1000000000ULL + static_cast<uint64_t>(ts.tv_nsec);
}

// Thread-safe nanosecond accumulators for `MULTI_STARK_S1_PROFILE=1`:
// [0]=alloc_ns, [1]=upload_ns, [2]=write_ns, [3]=ntt_ns, [4]=sync_ns, [5]=calls.
uint64_t g_s1_prof[6] = {0, 0, 0, 0, 0, 0};

inline void s1_prof_add(size_t idx, uint64_t delta) {
    __atomic_fetch_add(&g_s1_prof[idx], delta, __ATOMIC_RELAXED);
}
constexpr uint32_t BLAKE3_ROOT = 1U << 3;
constexpr uint32_t BLAKE3_KEYED_HASH = 1U << 4;
constexpr uint32_t BLAKE3_DERIVE_KEY_MATERIAL = 1U << 6;

inline Blake3SaltSeed load_salt_seed_host(const uint8_t* seed_bytes) {
    Blake3SaltSeed seed{};
    for (unsigned int i = 0; i < 8; ++i) {
        seed.words[i] =
            static_cast<uint32_t>(seed_bytes[4 * i]) |
            (static_cast<uint32_t>(seed_bytes[4 * i + 1]) << 8) |
            (static_cast<uint32_t>(seed_bytes[4 * i + 2]) << 16) |
            (static_cast<uint32_t>(seed_bytes[4 * i + 3]) << 24);
    }
    return seed;
}
// All work currently uses CUDA's per-thread default stream. Stream-ordered
// allocation preserves the same dependency order while avoiding cudaFree's
// device-wide synchronization on thousands of short-lived PCS buffers.
inline cudaError_t persistent_malloc(void** pointer,size_t bytes){return cudaMalloc(pointer,bytes);}
inline cudaError_t persistent_free(void* pointer){return pointer?cudaFree(pointer):cudaSuccess;}
inline cudaError_t stream_malloc(void** pointer,size_t bytes){return cudaMallocAsync(pointer,bytes,cudaStreamPerThread);}
inline cudaError_t stream_free(void* pointer){return pointer?cudaFreeAsync(pointer,cudaStreamPerThread):cudaSuccess;}
#define cudaMalloc stream_malloc
#define cudaFree stream_free
// Host-side pools are kept per device, so provers on different devices in
// one process never lease each other's buffers or control blocks. Every
// entry point selects its device first, so the pools index by the calling
// thread's current device.
constexpr int MAX_CUDA_DEVICES = 64;
inline int current_device_index() {
    int device = 0;
    if (cudaGetDevice(&device) != cudaSuccess || device < 0 || device >= MAX_CUDA_DEVICES) {
        return 0;
    }
    return device;
}

struct ConstantCacheEntry{int device=-1;size_t count=0;uint64_t kind=0,key0=0,key1=0;uint64_t* values=nullptr;ConstantCacheEntry* next=nullptr;};
ConstantCacheEntry* constant_cache=nullptr;volatile int constant_cache_lock=0;
cudaError_t cached_device_constants(int device,const uint64_t* host,size_t count,
    uint64_t kind,uint64_t key0,uint64_t key1,const uint64_t** output){
    while(__sync_lock_test_and_set(&constant_cache_lock,1)){}
    for(auto* entry=constant_cache;entry;entry=entry->next)if(entry->device==device&&
        entry->count==count&&entry->kind==kind&&entry->key0==key0&&entry->key1==key1){
        *output=entry->values;__sync_lock_release(&constant_cache_lock);return cudaSuccess;}
    auto* entry=new(std::nothrow) ConstantCacheEntry;
    if(!entry){__sync_lock_release(&constant_cache_lock);return cudaErrorMemoryAllocation;}
    entry->device=device;entry->count=count;entry->kind=kind;entry->key0=key0;entry->key1=key1;
    cudaError_t status=persistent_malloc(reinterpret_cast<void**>(&entry->values),count*sizeof(uint64_t));
    if(status==cudaSuccess)status=cudaMemcpy(entry->values,host,count*sizeof(uint64_t),cudaMemcpyHostToDevice);
    if(status==cudaSuccess){*output=entry->values;entry->next=constant_cache;constant_cache=entry;}
    else{persistent_free(entry->values);delete entry;}
    __sync_lock_release(&constant_cache_lock);return status;
}
__device__ __constant__ uint32_t BLAKE3_IV[8] = {
    0x6A09E667U, 0xBB67AE85U, 0x3C6EF372U, 0xA54FF53AU,
    0x510E527FU, 0x9B05688CU, 0x1F83D9ABU, 0x5BE0CD19U,
};
// Precomputed BLAKE3 derive_key context keys for Protocol v6 Merkle hashing
// (pinned against Rust's `Blake3Domain::MerkleLeaf` and `Blake3Domain::MerkleCompress`).
// Context "multi-stark/v6/merkle/leaf":
__device__ __constant__ uint32_t BLAKE3_V6_LEAF_CV[8] = {
    0x77042819U, 0x5A1DD04FU, 0x2F8D0BB8U, 0x39D27832U,
    0x552A30F6U, 0x546C9899U, 0x8510A8EFU, 0x83ECCD66U,
};
// Context "multi-stark/v6/merkle/compress":
__device__ __constant__ uint32_t BLAKE3_V6_COMPRESS_CV[8] = {
    0xCC4D7633U, 0xF8492FECU, 0x5704B1FDU, 0x2D69A6B5U,
    0xA871EBB5U, 0x6439610DU, 0x89E86BE6U, 0x02E22A34U,
};
// Precomputed BLAKE3 derive_key context keys for Protocol v6-zk Merkle hashing
// (pinned against Rust's `Blake3Domain::ZkMerkleLeaf` and
// `Blake3Domain::ZkMerkleCompress`).
// Context "multi-stark/v6-zk/merkle/leaf":
__device__ __constant__ uint32_t BLAKE3_V6ZK_LEAF_CV[8] = {
    0x8A663924U, 0x051A410EU, 0xB5929C7AU, 0x52E6E08CU,
    0x51D3B0FAU, 0x1D1687C6U, 0x472E9E06U, 0x5A324ECAU,
};
// Context "multi-stark/v6-zk/merkle/compress":
__device__ __constant__ uint32_t BLAKE3_V6ZK_COMPRESS_CV[8] = {
    0x6E9B081EU, 0xBAEEB5DAU, 0x18652A0DU, 0xA2D1B4E1U,
    0x9E40FB01U, 0xE905254DU, 0x451628D5U, 0x3D606842U,
};

__device__ __forceinline__ const uint32_t* blake3_leaf_cv(
    Blake3DomainMode domain) {
    if (domain == Blake3DomainMode::V6) {
        return BLAKE3_V6_LEAF_CV;
    }
    if (domain == Blake3DomainMode::V6Zk) {
        return BLAKE3_V6ZK_LEAF_CV;
    }
    return BLAKE3_IV;
}

__device__ __forceinline__ const uint32_t* blake3_compress_cv(
    Blake3DomainMode domain) {
    if (domain == Blake3DomainMode::V6) {
        return BLAKE3_V6_COMPRESS_CV;
    }
    if (domain == Blake3DomainMode::V6Zk) {
        return BLAKE3_V6ZK_COMPRESS_CV;
    }
    return BLAKE3_IV;
}

__device__ __forceinline__ uint32_t blake3_domain_flags(
    Blake3DomainMode domain) {
    return domain == Blake3DomainMode::Plain ? 0U : BLAKE3_DERIVE_KEY_MATERIAL;
}

__device__ __forceinline__ uint32_t rotate_right(uint32_t value,
                                                  unsigned int count) {
    return __funnelshift_r(value, value, count);
}

__device__ __forceinline__ void blake3_g(uint32_t state[16], unsigned int a,
                                         unsigned int b, unsigned int c,
                                         unsigned int d, uint32_t x,
                                         uint32_t y) {
    state[a] = state[a] + state[b] + x;
    state[d] = rotate_right(state[d] ^ state[a], 16);
    state[c] += state[d];
    state[b] = rotate_right(state[b] ^ state[c], 12);
    state[a] = state[a] + state[b] + y;
    state[d] = rotate_right(state[d] ^ state[a], 8);
    state[c] += state[d];
    state[b] = rotate_right(state[b] ^ state[c], 7);
}

__device__ __forceinline__ void blake3_compress(
    const uint32_t chaining_value[8], const uint32_t block[16],
    uint64_t counter, uint32_t block_length, uint32_t flags,
    uint32_t output[16]) {
    uint32_t state[16];
    uint32_t message[16];
#pragma unroll
    for (unsigned int i = 0; i < 8; ++i) {
        state[i] = chaining_value[i];
        state[i + 8] = BLAKE3_IV[i];
    }
    state[12] = static_cast<uint32_t>(counter);
    state[13] = static_cast<uint32_t>(counter >> 32);
    state[14] = block_length;
    state[15] = flags;
#pragma unroll
    for (unsigned int i = 0; i < 16; ++i) {
        message[i] = block[i];
    }

#pragma unroll
    for (unsigned int round = 0; round < 7; ++round) {
        blake3_g(state, 0, 4, 8, 12, message[0], message[1]);
        blake3_g(state, 1, 5, 9, 13, message[2], message[3]);
        blake3_g(state, 2, 6, 10, 14, message[4], message[5]);
        blake3_g(state, 3, 7, 11, 15, message[6], message[7]);
        blake3_g(state, 0, 5, 10, 15, message[8], message[9]);
        blake3_g(state, 1, 6, 11, 12, message[10], message[11]);
        blake3_g(state, 2, 7, 8, 13, message[12], message[13]);
        blake3_g(state, 3, 4, 9, 14, message[14], message[15]);
        if (round != 6) {
            constexpr unsigned int BLAKE3_PERMUTATION[16] = {
                2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8,
            };
            uint32_t permuted[16];
#pragma unroll
            for (unsigned int i = 0; i < 16; ++i) {
                permuted[i] = message[BLAKE3_PERMUTATION[i]];
            }
#pragma unroll
            for (unsigned int i = 0; i < 16; ++i) {
                message[i] = permuted[i];
            }
        }
    }

#pragma unroll
    for (unsigned int i = 0; i < 8; ++i) {
        output[i] = state[i] ^ state[i + 8];
        output[i + 8] = state[i + 8] ^ chaining_value[i];
    }
}

__device__ __forceinline__ uint32_t load_u32_le(const uint8_t* bytes,
                                                 size_t available,
                                                 size_t offset) {
    uint32_t result = 0;
#pragma unroll
    for (unsigned int byte = 0; byte < 4; ++byte) {
        if (offset + byte < available) {
            result |= static_cast<uint32_t>(bytes[offset + byte]) << (8 * byte);
        }
    }
    return result;
}

__device__ __forceinline__ void blake3_chunk(
    const uint8_t* bytes, size_t length, uint64_t chunk_counter, bool root,
    uint32_t output[8], Blake3DomainMode domain = Blake3DomainMode::Plain) {
    uint32_t chaining_value[8];
    const uint32_t domain_flags = blake3_domain_flags(domain);
    const uint32_t* cv = blake3_leaf_cv(domain);
#pragma unroll
    for (unsigned int i = 0; i < 8; ++i) {
        chaining_value[i] = cv[i];
    }
    const size_t blocks = length == 0 ? 1 : (length + 63) / 64;
    for (size_t block_index = 0; block_index < blocks; ++block_index) {
        const size_t block_offset = block_index * 64;
        const size_t block_length =
            block_offset < length
                ? ((length - block_offset) < 64 ? length - block_offset : 64)
                : 0;
        uint32_t block[16];
        if (block_length == 64 &&
            (reinterpret_cast<uintptr_t>(bytes + block_offset) & 3U) == 0) {
            const uint32_t* words =
                reinterpret_cast<const uint32_t*>(bytes + block_offset);
#pragma unroll
            for (unsigned int word = 0; word < 16; ++word) {
                block[word] = words[word];
            }
        } else {
#pragma unroll
            for (unsigned int word = 0; word < 16; ++word) {
                block[word] = load_u32_le(bytes + block_offset, block_length,
                                          static_cast<size_t>(word) * 4);
            }
        }
        uint32_t flags = domain_flags | (block_index == 0 ? BLAKE3_CHUNK_START : 0U);
        const bool last = block_index + 1 == blocks;
        if (last) {
            flags |= BLAKE3_CHUNK_END;
            if (root) {
                flags |= BLAKE3_ROOT;
            }
        }
        uint32_t compressed[16];
        blake3_compress(chaining_value, block, chunk_counter,
                        static_cast<uint32_t>(block_length), flags, compressed);
        if (last) {
#pragma unroll
            for (unsigned int i = 0; i < 8; ++i) {
                output[i] = compressed[i];
            }
        } else {
#pragma unroll
            for (unsigned int i = 0; i < 8; ++i) {
                chaining_value[i] = compressed[i];
            }
        }
    }
}

__device__ __forceinline__ void blake3_parent(
    const uint32_t left[8], const uint32_t right[8], bool root,
    uint32_t output[8], Blake3DomainMode domain = Blake3DomainMode::Plain) {
    uint32_t block[16];
#pragma unroll
    for (unsigned int i = 0; i < 8; ++i) {
        block[i] = left[i];
        block[i + 8] = right[i];
    }
    uint32_t compressed[16];
    const uint32_t flags = BLAKE3_PARENT | (root ? BLAKE3_ROOT : 0U) |
                           blake3_domain_flags(domain);
    blake3_compress(blake3_leaf_cv(domain), block, 0, 64, flags, compressed);
#pragma unroll
    for (unsigned int i = 0; i < 8; ++i) {
        output[i] = compressed[i];
    }
}

__device__ __forceinline__ void blake3_hash_digest_pair(
    const uint8_t* left, const uint8_t* right, uint8_t* digest,
    Blake3DomainMode domain = Blake3DomainMode::Plain) {
    uint32_t block[16];
#pragma unroll
    for (unsigned int word = 0; word < 8; ++word) {
        block[word] = load_u32_le(left, 32, static_cast<size_t>(word) * 4);
        block[word + 8] =
            load_u32_le(right, 32, static_cast<size_t>(word) * 4);
    }
    uint32_t compressed[16];
    const uint32_t flags = BLAKE3_CHUNK_START | BLAKE3_CHUNK_END | BLAKE3_ROOT |
                           blake3_domain_flags(domain);
    blake3_compress(blake3_compress_cv(domain), block, 0, 64, flags,
                    compressed);
#pragma unroll
    for (unsigned int word = 0; word < 8; ++word) {
        const uint32_t value = compressed[word];
        digest[word * 4] = static_cast<uint8_t>(value);
        digest[word * 4 + 1] = static_cast<uint8_t>(value >> 8);
        digest[word * 4 + 2] = static_cast<uint8_t>(value >> 16);
        digest[word * 4 + 3] = static_cast<uint8_t>(value >> 24);
    }
}

// Byte length of a v6-zk Merkle leaf salt (`ZK_LEAF_SALT_BYTES` in
// `crate::p3_adapter::zk`). The leaf kernels move message data in `u64` words:
// a salt occupies `ZK_LEAF_SALT_WORDS` words, the last of which carries only its
// low `8 - ZK_LEAF_SALT_PAD_BYTES` bytes, and a salted leaf message ends at the
// salt's last byte.
constexpr size_t ZK_LEAF_SALT_BYTES = 32;
constexpr size_t ZK_LEAF_SALT_WORDS = (ZK_LEAF_SALT_BYTES + 7) / 8;
constexpr size_t ZK_LEAF_SALT_PAD_BYTES = ZK_LEAF_SALT_WORDS * 8 - ZK_LEAF_SALT_BYTES;
static_assert(ZK_LEAF_SALT_BYTES >= 1 && ZK_LEAF_SALT_BYTES <= 32,
              "a leaf salt is a truncated BLAKE3 output");

// On-the-fly single-block keyed BLAKE3-CTR leaf salt derivation for Protocol
// v6-zk: `BLAKE3_keyed(salt_seed, height_u64_le || row_index_u64_le)` truncated
// to `ZK_LEAF_SALT_BYTES` bytes, as little-endian words whose bytes past the
// salt are zero. Matches `crate::p3_adapter::zk::derive_leaf_salt`
// byte-for-byte with zero persistent VRAM salt storage.
__device__ __forceinline__ void blake3_derive_leaf_salt(
    const uint32_t seed_words[8], uint64_t height, uint64_t row_index,
    uint64_t out_salt[ZK_LEAF_SALT_WORDS]) {
    uint32_t block[16];
    block[0] = static_cast<uint32_t>(height);
    block[1] = static_cast<uint32_t>(height >> 32);
    block[2] = static_cast<uint32_t>(row_index);
    block[3] = static_cast<uint32_t>(row_index >> 32);
#pragma unroll
    for (unsigned int i = 4; i < 16; ++i) {
        block[i] = 0U;
    }
    uint32_t compressed[16];
    const uint32_t flags = BLAKE3_KEYED_HASH | BLAKE3_CHUNK_START |
                           BLAKE3_CHUNK_END | BLAKE3_ROOT;
    blake3_compress(seed_words, block, 0, 16, flags, compressed);
#pragma unroll
    for (unsigned int i = 0; i < ZK_LEAF_SALT_WORDS; ++i) {
        out_salt[i] = static_cast<uint64_t>(compressed[2 * i]) |
                      (static_cast<uint64_t>(compressed[2 * i + 1]) << 32);
    }
    out_salt[ZK_LEAF_SALT_WORDS - 1] &= ~uint64_t{0} >> (8 * ZK_LEAF_SALT_PAD_BYTES);
}

unsigned int blocks_for(size_t work_items) {
    if (work_items == 0) {
        return 0;
    }
    const size_t required = (work_items + THREADS - 1) / THREADS;
    return static_cast<unsigned int>(required < MAX_BLOCKS ? required : MAX_BLOCKS);
}

bool is_power_of_two(size_t value) {
    return value != 0 && (value & (value - 1)) == 0;
}

bool product_fits(size_t left, size_t right) {
    return left == 0 || right <= SIZE_MAX / left;
}

unsigned int strict_log2(size_t value) {
    unsigned int result = 0;
    while (value > 1) {
        value >>= 1;
        ++result;
    }
    return result;
}

class DeviceBuffer {
  public:
    DeviceBuffer() = default;
    DeviceBuffer(const DeviceBuffer&) = delete;
    DeviceBuffer& operator=(const DeviceBuffer&) = delete;

    ~DeviceBuffer() {
        if (pointer_ != nullptr) {
            cudaFree(pointer_);
        }
    }

    cudaError_t allocate(size_t elements) {
        if (!product_fits(elements, sizeof(uint64_t))) {
            return cudaErrorInvalidValue;
        }
        return cudaMalloc(reinterpret_cast<void**>(&pointer_), elements * sizeof(uint64_t));
    }

    uint64_t* get() { return pointer_; }
    const uint64_t* get() const { return pointer_; }

  private:
    uint64_t* pointer_ = nullptr;
};

// cudaMemcpy from ordinary Vec storage uses an internal pageable-memory
// staging buffer.  Large LDEs are dominated by that staging copy, so pin the
// caller's matrix for the duration of the synchronous operation.  Registration
// is deliberately best-effort: constrained hosts can reject pinning without
// making the CUDA backend unusable, in which case cudaMemcpy retains its
// normal pageable fallback.
class HostRegistration {
  public:
    HostRegistration(void* pointer, size_t bytes) : pointer_(pointer) {
        if (pointer != nullptr && bytes != 0) {
            registered_ = cudaHostRegister(pointer, bytes, cudaHostRegisterDefault) ==
                          cudaSuccess;
            if (!registered_) {
                // Do not let an optional registration failure poison the
                // thread-local CUDA error observed by the real operation.
                cudaGetLastError();
            }
        }
    }

    HostRegistration(const HostRegistration&) = delete;
    HostRegistration& operator=(const HostRegistration&) = delete;

    ~HostRegistration() {
        if (registered_) {
            cudaHostUnregister(pointer_);
        }
    }

  private:
    void* pointer_ = nullptr;
    bool registered_ = false;
};

// Mixed quotient evaluation double-buffers host rows through pinned memory.
// Allocating and releasing those large buffers for every circuit is expensive,
// so retain one complete double-buffer working set across sequential jobs.
// Leases make reuse safe when multiple provers call into CUDA concurrently:
// callers beyond the two cached slots receive an uncached temporary buffer.
struct PinnedHostPoolEntry {
    uint64_t* pointer = nullptr;
    size_t capacity = 0;
    bool in_use = false;
};

constexpr size_t PINNED_HOST_POOL_SIZE = 2;
PinnedHostPoolEntry pinned_host_pool[MAX_CUDA_DEVICES][PINNED_HOST_POOL_SIZE];
pthread_mutex_t pinned_host_pool_mutex = PTHREAD_MUTEX_INITIALIZER;

class PinnedHostBuffer {
  public:
    PinnedHostBuffer() = default;
    PinnedHostBuffer(const PinnedHostBuffer&) = delete;
    PinnedHostBuffer& operator=(const PinnedHostBuffer&) = delete;

    ~PinnedHostBuffer() {
        if (pool_index_ < PINNED_HOST_POOL_SIZE) {
            pthread_mutex_lock(&pinned_host_pool_mutex);
            pinned_host_pool[device_][pool_index_].in_use = false;
            pthread_mutex_unlock(&pinned_host_pool_mutex);
        } else if (pointer_ != nullptr) {
            cudaFreeHost(pointer_);
        }
    }

    cudaError_t allocate(size_t bytes) {
        if (bytes == 0 || pointer_ != nullptr) {
            return cudaErrorInvalidValue;
        }
        device_ = current_device_index();
        PinnedHostPoolEntry* pool = pinned_host_pool[device_];

        pthread_mutex_lock(&pinned_host_pool_mutex);
        size_t reusable = PINNED_HOST_POOL_SIZE;
        for (size_t i = 0; i < PINNED_HOST_POOL_SIZE; ++i) {
            const auto& entry = pool[i];
            if (!entry.in_use && entry.pointer != nullptr && entry.capacity >= bytes &&
                (reusable == PINNED_HOST_POOL_SIZE ||
                 entry.capacity < pool[reusable].capacity)) {
                reusable = i;
            }
        }
        if (reusable < PINNED_HOST_POOL_SIZE) {
            auto& entry = pool[reusable];
            entry.in_use = true;
            pointer_ = entry.pointer;
            pool_index_ = reusable;
            pthread_mutex_unlock(&pinned_host_pool_mutex);
            return cudaSuccess;
        }

        size_t available = PINNED_HOST_POOL_SIZE;
        for (size_t i = 0; i < PINNED_HOST_POOL_SIZE; ++i) {
            if (!pool[i].in_use &&
                (available == PINNED_HOST_POOL_SIZE ||
                 pool[i].capacity < pool[available].capacity)) {
                available = i;
            }
        }
        if (available == PINNED_HOST_POOL_SIZE) {
            pthread_mutex_unlock(&pinned_host_pool_mutex);
            return cudaMallocHost(reinterpret_cast<void**>(&pointer_), bytes);
        }

        auto& entry = pool[available];
        entry.in_use = true;
        uint64_t* old_pointer = entry.pointer;
        const size_t old_capacity = entry.capacity;
        entry.pointer = nullptr;
        entry.capacity = 0;
        pool_index_ = available;
        pthread_mutex_unlock(&pinned_host_pool_mutex);

        cudaError_t status = old_pointer == nullptr ? cudaSuccess : cudaFreeHost(old_pointer);
        const bool old_pointer_freed = status == cudaSuccess;
        if (status == cudaSuccess) {
            status = cudaMallocHost(reinterpret_cast<void**>(&pointer_), bytes);
        }

        pthread_mutex_lock(&pinned_host_pool_mutex);
        entry.pointer = status == cudaSuccess ? pointer_
                                             : (old_pointer_freed ? nullptr : old_pointer);
        entry.capacity = status == cudaSuccess ? bytes
                                              : (old_pointer_freed ? 0 : old_capacity);
        if (status != cudaSuccess) {
            entry.in_use = false;
            pool_index_ = PINNED_HOST_POOL_SIZE;
        }
        pthread_mutex_unlock(&pinned_host_pool_mutex);
        return status;
    }

    uint64_t* get() { return pointer_; }

  private:
    uint64_t* pointer_ = nullptr;
    size_t pool_index_ = PINNED_HOST_POOL_SIZE;
    int device_ = 0;
};

struct ResidentMerkleTree {
    uint8_t* rows = nullptr;
    uint8_t* digests = nullptr;
    size_t row_bytes = 0;
    size_t row_count = 0;

    ~ResidentMerkleTree() {
        if (digests != nullptr) {
            cudaFree(digests);
        }
        if (rows != nullptr) {
            cudaFree(rows);
        }
    }
};

struct ResidentMixedMerkleTree {
    uint8_t* digests = nullptr;
    size_t row_count = 0;

    ~ResidentMixedMerkleTree() {
        if (digests != nullptr) {
            cudaFree(digests);
        }
    }
};

// Large pageable matrices use a few persistent pinned staging buffers
// rather than being pinned in place: registering a multi-gigabyte host
// buffer walks every page and unregistering walks it again, while a staged
// copy costs one host memcpy per chunk. Slots are leased under a mutex and
// callers wait for a free one, which bounds concurrent transfers to the slot
// count (the PCIe link is shared anyway).
// A slot is a ring of chunks, each with the event of its last transfer, so
// the host copy of one chunk overlaps the DMA of the chunks before it.
constexpr size_t UPLOAD_STAGING_SLOTS = 4;
constexpr size_t UPLOAD_STAGING_BYTES = size_t(128) << 20;
constexpr size_t UPLOAD_STAGING_RING = 4;
constexpr size_t UPLOAD_STAGING_CHUNK = UPLOAD_STAGING_BYTES / UPLOAD_STAGING_RING;
uint64_t* upload_staging[MAX_CUDA_DEVICES][UPLOAD_STAGING_SLOTS] = {{nullptr}};
cudaEvent_t upload_staging_events[MAX_CUDA_DEVICES][UPLOAD_STAGING_SLOTS][UPLOAD_STAGING_RING] = {{{nullptr}}};
bool upload_staging_in_use[MAX_CUDA_DEVICES][UPLOAD_STAGING_SLOTS] = {{false}};
pthread_mutex_t upload_staging_mutex = PTHREAD_MUTEX_INITIALIZER;
pthread_cond_t upload_staging_cond = PTHREAD_COND_INITIALIZER;

// Both directions share the per-device ring. Every event and host copy has
// completed before the slot is released to a caller on another thread.
cudaError_t staged_transfer(void* destination, const void* source, size_t bytes,
                            bool upload) {
    const int device_index = current_device_index();
    cudaError_t status = cudaSuccess;
    uint64_t** slots = upload_staging[device_index];
    bool* in_use = upload_staging_in_use[device_index];
    pthread_mutex_lock(&upload_staging_mutex);
    size_t slot = UPLOAD_STAGING_SLOTS;
    while (slot == UPLOAD_STAGING_SLOTS) {
        for (size_t i = 0; i < UPLOAD_STAGING_SLOTS; ++i) {
            if (!in_use[i]) {
                slot = i;
                break;
            }
        }
        if (slot == UPLOAD_STAGING_SLOTS) {
            pthread_cond_wait(&upload_staging_cond, &upload_staging_mutex);
        }
    }
    in_use[slot] = true;
    cudaEvent_t* events = upload_staging_events[device_index][slot];
    if (slots[slot] == nullptr) {
        status = cudaMallocHost(reinterpret_cast<void**>(&slots[slot]),
                                UPLOAD_STAGING_BYTES);
        if (status != cudaSuccess) slots[slot] = nullptr;
        for (size_t i = 0; status == cudaSuccess && i < UPLOAD_STAGING_RING; ++i) {
            status = cudaEventCreateWithFlags(&events[i], cudaEventDisableTiming);
        }
        if (status != cudaSuccess) {
            for (size_t i = 0; i < UPLOAD_STAGING_RING; ++i) {
                if (events[i]) cudaEventDestroy(events[i]);
                events[i] = nullptr;
            }
            if (slots[slot]) cudaFreeHost(slots[slot]);
            slots[slot] = nullptr;
        }
    }
    pthread_mutex_unlock(&upload_staging_mutex);
    auto* staging = reinterpret_cast<unsigned char*>(slots[slot]);
    if (status == cudaSuccess) {
        const auto* input = static_cast<const unsigned char*>(source);
        auto* output = static_cast<unsigned char*>(destination);
        if (!upload) {
            // Prime the DMA queue; later chunks refill a buffer only after
            // its previous contents have reached the caller's host matrix.
            for (size_t ring = 0; ring < UPLOAD_STAGING_RING && status == cudaSuccess; ++ring) {
                const size_t offset = ring * UPLOAD_STAGING_CHUNK;
                if (offset >= bytes) break;
                const size_t chunk = std::min(UPLOAD_STAGING_CHUNK, bytes - offset);
                status = cudaMemcpyAsync(staging + offset, input + offset, chunk,
                                         cudaMemcpyDeviceToHost, cudaStreamPerThread);
                if (status == cudaSuccess) status = cudaEventRecord(events[ring], cudaStreamPerThread);
            }
        }
        size_t index = 0;
        for (size_t offset = 0; offset < bytes && status == cudaSuccess;
             offset += UPLOAD_STAGING_CHUNK, ++index) {
            const size_t ring = index % UPLOAD_STAGING_RING;
            unsigned char* buffer = staging + ring * UPLOAD_STAGING_CHUNK;
            if (!upload || index >= UPLOAD_STAGING_RING) status = cudaEventSynchronize(events[ring]);
            const size_t chunk = std::min(UPLOAD_STAGING_CHUNK, bytes - offset);
            if (status == cudaSuccess && upload) {
                status = static_cast<cudaError_t>(multi_stark_sppark_parallel_memcpy(
                    device_index, buffer, input + offset, chunk));
                if (status == cudaSuccess)
                    status = cudaMemcpyAsync(output + offset, buffer, chunk,
                                             cudaMemcpyHostToDevice, cudaStreamPerThread);
                if (status == cudaSuccess) status = cudaEventRecord(events[ring], cudaStreamPerThread);
            } else if (status == cudaSuccess) {
                status = static_cast<cudaError_t>(multi_stark_sppark_parallel_memcpy(
                    device_index, output + offset, buffer, chunk));
                const size_t next = offset + UPLOAD_STAGING_BYTES;
                if (status == cudaSuccess && next < bytes) {
                    const size_t following = std::min(UPLOAD_STAGING_CHUNK, bytes - next);
                    status = cudaMemcpyAsync(buffer, input + next, following,
                                             cudaMemcpyDeviceToHost, cudaStreamPerThread);
                    if (status == cudaSuccess) status = cudaEventRecord(events[ring], cudaStreamPerThread);
                }
            }
        }
        // The slot is handed to the next caller on release.
        // On a clean download every queued D2H chunk was already awaited via
        // its ring event before copying to the caller's host buffer; on a clean
        // upload waiting on the last ring event drains every in-flight H2D
        // chunk in FIFO stream order. On error, drain the stream before
        // releasing the staging buffer to another caller.
        if (status != cudaSuccess) {
            (void)cudaStreamSynchronize(cudaStreamPerThread);
        } else if (upload && index > 0) {
            status = cudaEventSynchronize(events[(index - 1) % UPLOAD_STAGING_RING]);
        }
    }
    pthread_mutex_lock(&upload_staging_mutex);
    in_use[slot] = false;
    pthread_cond_broadcast(&upload_staging_cond);
    pthread_mutex_unlock(&upload_staging_mutex);
    return status;
}

#ifdef __linux__
// Advises transparent huge pages on large pageable source buffers before
// parallel memcpy reads unfaulted zero-padding rows, reducing 4 KiB minor
// page-fault traps by up to 512x with zero extra RSS. Disable with
// `MULTI_STARK_MADV_HUGEPAGE=0`.
inline void hint_hugepage_read(const void* ptr, size_t bytes) {
    static const bool enabled = [] {
        const char* v = std::getenv("MULTI_STARK_MADV_HUGEPAGE");
        return v == nullptr || (v[0] != '0' && v[0] != 'n' && v[0] != 'f');
    }();
    if (!enabled || bytes < (size_t(4) << 20)) return;
    const uintptr_t start = reinterpret_cast<uintptr_t>(ptr);
    const uintptr_t aligned_start = (start + 4095u) & ~uintptr_t(4095u);
    const uintptr_t end = start + bytes;
    if (end <= aligned_start + (size_t(2) << 20)) return;
    const size_t aligned_len = (end - aligned_start) & ~size_t(4095u);
    (void)madvise(reinterpret_cast<void*>(aligned_start), aligned_len, MADV_HUGEPAGE);
}
#else
inline void hint_hugepage_read(const void*, size_t) {}
#endif

cudaError_t staged_upload(void* device, const void* host, size_t bytes) {
    hint_hugepage_read(host, bytes);
    return staged_transfer(device, host, bytes, true);
}

// Streams an entire batch of host matrices (small and large) continuously
// through one leased 4-chunk pinned staging ring without inter-matrix event
// drains or pageable driver stalls.
cudaError_t staged_upload_batch(
    void* const* destinations, const void* const* sources,
    const size_t* bytes_list, size_t count) {
    if (count == 0) return cudaSuccess;
    for (size_t m = 0; m < count; ++m) {
        hint_hugepage_read(sources[m], bytes_list[m]);
    }
    const int device_index = current_device_index();
    cudaError_t status = cudaSuccess;
    uint64_t** slots = upload_staging[device_index];
    bool* in_use = upload_staging_in_use[device_index];
    pthread_mutex_lock(&upload_staging_mutex);
    size_t slot = UPLOAD_STAGING_SLOTS;
    while (slot == UPLOAD_STAGING_SLOTS) {
        for (size_t i = 0; i < UPLOAD_STAGING_SLOTS; ++i) {
            if (!in_use[i]) {
                slot = i;
                break;
            }
        }
        if (slot == UPLOAD_STAGING_SLOTS) {
            pthread_cond_wait(&upload_staging_cond, &upload_staging_mutex);
        }
    }
    in_use[slot] = true;
    cudaEvent_t* events = upload_staging_events[device_index][slot];
    if (slots[slot] == nullptr) {
        status = cudaMallocHost(reinterpret_cast<void**>(&slots[slot]),
                                UPLOAD_STAGING_BYTES);
        for (size_t i = 0; status == cudaSuccess && i < UPLOAD_STAGING_RING; ++i) {
            status = cudaEventCreateWithFlags(&events[i], cudaEventDisableTiming);
        }
        if (status != cudaSuccess) {
            for (size_t i = 0; i < UPLOAD_STAGING_RING; ++i) {
                if (events[i]) cudaEventDestroy(events[i]);
                events[i] = nullptr;
            }
            if (slots[slot]) cudaFreeHost(slots[slot]);
            slots[slot] = nullptr;
        }
    }
    pthread_mutex_unlock(&upload_staging_mutex);

    auto* staging = reinterpret_cast<unsigned char*>(slots[slot]);
    size_t ring_idx = 0;
    size_t chunk_used = 0;
    bool any_event = false;
    size_t last_event_ring = 0;

    auto flush_chunk = [&]() -> cudaError_t {
        if (chunk_used == 0) return cudaSuccess;
        const size_t r = ring_idx % UPLOAD_STAGING_RING;
        const cudaError_t ev = cudaEventRecord(events[r], cudaStreamPerThread);
        if (ev != cudaSuccess) return ev;
        any_event = true;
        last_event_ring = r;
        ++ring_idx;
        chunk_used = 0;
        return cudaSuccess;
    };

    for (size_t m = 0; m < count && status == cudaSuccess; ++m) {
        const auto* src = static_cast<const unsigned char*>(sources[m]);
        auto* dst = static_cast<unsigned char*>(destinations[m]);
        size_t remaining = bytes_list[m];
        size_t src_off = 0;
        while (remaining > 0 && status == cudaSuccess) {
            if (chunk_used == 0 && ring_idx >= UPLOAD_STAGING_RING) {
                status = cudaEventSynchronize(events[ring_idx % UPLOAD_STAGING_RING]);
                if (status != cudaSuccess) break;
            }
            const size_t avail = UPLOAD_STAGING_CHUNK - chunk_used;
            const size_t take = std::min(remaining, avail);
            const size_t r = ring_idx % UPLOAD_STAGING_RING;
            unsigned char* buf = staging + r * UPLOAD_STAGING_CHUNK + chunk_used;
            if (take <= (size_t(2) << 20)) {
                std::memcpy(buf, src + src_off, take);
            } else {
                status = static_cast<cudaError_t>(
                    multi_stark_sppark_parallel_memcpy(device_index, buf, src + src_off, take));
            }
            if (status == cudaSuccess) {
                status = cudaMemcpyAsync(dst + src_off, buf, take,
                                         cudaMemcpyHostToDevice, cudaStreamPerThread);
            }
            chunk_used += take;
            src_off += take;
            remaining -= take;
            if (status == cudaSuccess && chunk_used == UPLOAD_STAGING_CHUNK) {
                status = flush_chunk();
            }
        }
    }
    if (status == cudaSuccess) {
        status = flush_chunk();
    }
    if (status != cudaSuccess) {
        (void)cudaStreamSynchronize(cudaStreamPerThread);
    } else if (any_event) {
        status = cudaEventSynchronize(events[last_event_ring]);
    }

    pthread_mutex_lock(&upload_staging_mutex);
    in_use[slot] = false;
    pthread_cond_broadcast(&upload_staging_cond);
    pthread_mutex_unlock(&upload_staging_mutex);
    return status;
}

cudaError_t staged_download(void* host, const void* device, size_t bytes) {
    return staged_transfer(host, device, bytes, false);
}

using TraceWriter = int (*)(void*, int, uint64_t*, size_t, size_t);
using TraceDestroy = void (*)(void*);

// Synchronous `cudaMalloc` cannot reuse pages held idle inside CUDA's default
// `cudaMallocAsync` mempool (which we keep warm up to 85%–90% of VRAM for fast
// scratch recycling). On OOM, trim the default mempool once and retry — zero
// overhead on the fast path, 100% immunity to async-pool starvation!
static inline cudaError_t cuda_malloc_retry_trim(int device_id, void** ptr, size_t bytes) {
    cudaError_t s = cudaMalloc(ptr, bytes);
    if (s == cudaErrorMemoryAllocation) {
        (void)cudaGetLastError();
        cudaMemPool_t pool = nullptr;
        if (cudaDeviceGetDefaultMemPool(&pool, device_id) == cudaSuccess && pool != nullptr) {
            (void)cudaMemPoolTrimTo(pool, 0);
            s = cudaMalloc(ptr, bytes);
        }
    }
    return s;
}

struct ResidentLde {
    uint64_t* values = nullptr;
    // Original row-major evaluations, retained for prover stages (notably
    // lookup construction) which consume the witness after its LDE has been
    // committed. Null for LDEs synthesized directly on the device.
    uint64_t* trace_values = nullptr;
    const uint64_t* host_trace_values = nullptr;
    bool host_trace_registered = false;
    size_t trace_height = 0;
    void* trace_context = nullptr;
    TraceWriter trace_writer = nullptr;
    TraceDestroy trace_destroy = nullptr;
    size_t height = 0;
    size_t width = 0;
    // 0 => row-major `values[row * width + col]`; >0 => col-major `values[col * col_stride + row]`.
    size_t col_stride = 0;
    // 0 => row-major `trace_values[row * width + col]`; >0 => col-major `trace_values[col * trace_col_stride + row]`.
    size_t trace_col_stride = 0;
    uint8_t* interpolation_scratch = nullptr;
    size_t interpolation_scratch_bytes = 0;
    // The device whose slab this control block came from, so it returns
    // there when destroyed from a thread on another device.
    int device = 0;

    ~ResidentLde() {
        if (trace_destroy) trace_destroy(trace_context);
        if (values != nullptr) {
            cudaFree(values);
        }
        if (trace_values != nullptr) cudaFree(trace_values);
        if (host_trace_registered) cudaHostUnregister(
            const_cast<uint64_t*>(host_trace_values));
        if (interpolation_scratch != nullptr) cudaFree(interpolation_scratch);
    }
};

// Kernels read ResidentLde metadata directly. Keep that small control block in
// CUDA managed memory so device access does not depend on Linux HMM support for
// arbitrary pageable host allocations. A managed allocation synchronizes the
// whole device, so control blocks come from slabs allocated once per process
// and are recycled through a free list rather than allocated per LDE.
constexpr size_t RESIDENT_LDE_SLAB = 256;
// One free list per device: a slab is allocated with its device current, so
// its pages prefer that device and are never read by kernels on another.
void* resident_lde_free[MAX_CUDA_DEVICES] = {nullptr};
volatile int resident_lde_lock = 0;

cudaError_t create_resident_lde(ResidentLde** output) {
    if (output == nullptr) return cudaErrorInvalidValue;
    *output = nullptr;
    const int device = current_device_index();
    while (__sync_lock_test_and_set(&resident_lde_lock, 1)) {}
    if (resident_lde_free[device] == nullptr) {
        void* slab = nullptr;
        const cudaError_t status =
            cudaMallocManaged(&slab, RESIDENT_LDE_SLAB * sizeof(ResidentLde));
        if (status != cudaSuccess) {
            __sync_lock_release(&resident_lde_lock);
            return status;
        }
        auto* bytes = static_cast<unsigned char*>(slab);
        for (size_t i = 0; i < RESIDENT_LDE_SLAB; ++i) {
            void* slot = bytes + i * sizeof(ResidentLde);
            *static_cast<void**>(slot) = resident_lde_free[device];
            resident_lde_free[device] = slot;
        }
    }
    void* slot = resident_lde_free[device];
    resident_lde_free[device] = *static_cast<void**>(slot);
    __sync_lock_release(&resident_lde_lock);
    *output = new (slot) ResidentLde;
    (*output)->device = device;
    return cudaSuccess;
}

cudaError_t destroy_resident_lde(ResidentLde* lde) {
    if (lde == nullptr) return cudaSuccess;
    const int device = lde->device;
    lde->~ResidentLde();
    while (__sync_lock_test_and_set(&resident_lde_lock, 1)) {}
    *reinterpret_cast<void**>(lde) = resident_lde_free[device];
    resident_lde_free[device] = lde;
    __sync_lock_release(&resident_lde_lock);
    return cudaSuccess;
}

// Stable C ABI instruction used by Rust's compiled constraint DAG. All
// expressions are base-field-only by this stage.
struct ConstraintNode {
    uint64_t value;
    uint32_t a;
    uint32_t b;
    uint32_t op;
    uint32_t aux;
    uint32_t out;
    uint32_t _pad;
};
static_assert(sizeof(ConstraintNode) == 32, "ConstraintNode ABI size");

struct ConstraintLookup {
    uint32_t multiplicity;
    uint32_t arg_start;
    uint32_t arg_count;
    uint32_t emit_after;
    uint32_t output;
};

struct QuotientRoot {
    uint32_t node;
    uint32_t constraint;
};

constexpr uint32_t QUOTIENT_LOOKUP_FIRST = 1U << 0;
constexpr uint32_t QUOTIENT_LOOKUP_LAST = 1U << 1;
constexpr uint32_t QUOTIENT_NO_SLOT = 0xffffffffU;

struct QuotientLookup {
    uint32_t multiplicity;
    uint32_t arg_start;
    uint32_t arg_count;
    uint32_t emit_after;
    uint32_t group;
    uint32_t state_slot;
    uint32_t flags;
};

struct Ext2 { uint64_t c0; uint64_t c1; };
struct Ext3 { uint64_t c0; uint64_t c1; uint64_t c2; };
struct Ext5 { uint64_t c0; uint64_t c1; uint64_t c2; uint64_t c3; uint64_t c4; };

struct PendingLookupLde {
    ResidentLde* lde = nullptr;
    uint64_t* deltas = nullptr;
    uint64_t* multiplicities = nullptr;
    uint64_t* args = nullptr;
    uint64_t* norms = nullptr;
    uint64_t* norm_inverses = nullptr;
    size_t* arg_offsets = nullptr;
    uint64_t* conjugates = nullptr;
    size_t height = 0;
    size_t slots = 0;
    size_t extended_height = 0;
    size_t num_lookups = 0;
    size_t args_width = 0;
    size_t group_size = 0;
    size_t scratch_rows = 0;
    size_t ext_degree = 2;

    ~PendingLookupLde() {
        if (norm_inverses != nullptr) cudaFree(norm_inverses);
        if (norms != nullptr) cudaFree(norms);
        if (conjugates != nullptr) cudaFree(conjugates);
        if (arg_offsets != nullptr) cudaFree(arg_offsets);
        if (args != nullptr) cudaFree(args);
        if (multiplicities != nullptr) cudaFree(multiplicities);
        if (deltas != nullptr) cudaFree(deltas);
        if (lde != nullptr) destroy_resident_lde(lde);
    }
};

__device__ __forceinline__ Ext2 canonical_ext2_add(Ext2 a,Ext2 b){
    return {canonical_add(a.c0,b.c0),canonical_add(a.c1,b.c1)};
}
__device__ __forceinline__ Ext2 canonical_ext2_mul(Ext2 a,Ext2 b,uint64_t w){
    const uint64_t p0=canonical_mul(a.c0,b.c0),p1=canonical_mul(a.c1,b.c1);
    return {canonical_add(p0,canonical_mul(w,p1)),
            canonical_add(canonical_mul(a.c0,b.c1),canonical_mul(a.c1,b.c0))};
}

__device__ __forceinline__ Ext2 ext2_add(Ext2 a, Ext2 b) {
    return {goldilocks_add(a.c0, b.c0), goldilocks_add(a.c1, b.c1)};
}
__device__ __forceinline__ Ext2 ext2_sub(Ext2 a, Ext2 b) {
    return {goldilocks_sub(a.c0, b.c0), goldilocks_sub(a.c1, b.c1)};
}
__device__ __forceinline__ Ext2 ext2_mul(Ext2 a, Ext2 b, uint64_t w) {
    const uint64_t p0 = goldilocks_mul(a.c0, b.c0);
    const uint64_t p1 = goldilocks_mul(a.c1, b.c1);
    return {goldilocks_add(p0, goldilocks_mul(w, p1)),
            goldilocks_add(goldilocks_mul(a.c0, b.c1),
                           goldilocks_mul(a.c1, b.c0))};
}

// Cubic trinomial extension F_p[X] / (X^3 - X - 1) arithmetic (matches stock
// Plonky3 `CubicTrinomialExtensionField<Goldilocks>`).
__device__ __forceinline__ Ext3 canonical_ext3_add(Ext3 a, Ext3 b) {
    return {canonical_add(a.c0, b.c0), canonical_add(a.c1, b.c1),
            canonical_add(a.c2, b.c2)};
}
__device__ __forceinline__ Ext3 canonical_ext3_mul(Ext3 a, Ext3 b) {
    const uint64_t v0 = canonical_mul(a.c0, b.c0);
    const uint64_t v1 = canonical_mul(a.c1, b.c1);
    const uint64_t v2 = canonical_mul(a.c2, b.c2);
    const uint64_t m01 = canonical_sub(
        canonical_sub(canonical_mul(canonical_add(a.c0, a.c1),
                                    canonical_add(b.c0, b.c1)),
                      v0),
        v1);
    const uint64_t m02 = canonical_sub(
        canonical_sub(canonical_mul(canonical_add(a.c0, a.c2),
                                    canonical_add(b.c0, b.c2)),
                      v0),
        v2);
    const uint64_t m12 = canonical_sub(
        canonical_sub(canonical_mul(canonical_add(a.c1, a.c2),
                                    canonical_add(b.c1, b.c2)),
                      v1),
        v2);
    return {canonical_add(v0, m12),
            canonical_add(canonical_add(m01, m12), v2),
            canonical_add(canonical_add(m02, v1), v2)};
}
__device__ __noinline__ Ext3 canonical_ext3_mul_ni(Ext3 a, Ext3 b) {
    return canonical_ext3_mul(a, b);
}
__device__ __forceinline__ Ext2 canonical_mul_ext_lookup(Ext2 a, Ext2 b, uint64_t ext_w) {
    return canonical_ext2_mul(a, b, ext_w);
}
__device__ __forceinline__ Ext3 canonical_mul_ext_lookup(Ext3 a, Ext3 b, uint64_t) {
    return canonical_ext3_mul_ni(a, b);
}

// Quintic binomial extension F_p[X] / (X^5 - 3) arithmetic (Protocol v7 / v7-zk).
constexpr uint64_t EXT5_ZETA1 = 1041288259238279555ULL;
constexpr uint64_t EXT5_ZETA2 = 15820824984080659046ULL;
constexpr uint64_t EXT5_ZETA3 = 211587555138949697ULL;
constexpr uint64_t EXT5_ZETA4 = 1373043270956696022ULL;

__device__ __forceinline__ uint64_t canonical_mul3(uint64_t x) {
    return canonical_add(canonical_add(x, x), x);
}
__device__ __forceinline__ Ext5 canonical_ext5_add(Ext5 a, Ext5 b) {
    return {canonical_add(a.c0, b.c0), canonical_add(a.c1, b.c1),
            canonical_add(a.c2, b.c2), canonical_add(a.c3, b.c3),
            canonical_add(a.c4, b.c4)};
}
__device__ __forceinline__ Ext5 canonical_ext5_sub(Ext5 a, Ext5 b) {
    return {canonical_sub(a.c0, b.c0), canonical_sub(a.c1, b.c1),
            canonical_sub(a.c2, b.c2), canonical_sub(a.c3, b.c3),
            canonical_sub(a.c4, b.c4)};
}
__device__ __forceinline__ Ext5 canonical_ext5_mul(Ext5 a, Ext5 b) {
    const uint64_t b1_3 = canonical_mul3(b.c1);
    const uint64_t b2_3 = canonical_mul3(b.c2);
    const uint64_t b3_3 = canonical_mul3(b.c3);
    const uint64_t b4_3 = canonical_mul3(b.c4);

    Acc160 r0{0, 0, 0};
    acc160_madd(r0, a.c0, b.c0);
    acc160_madd(r0, a.c1, b4_3);
    acc160_madd(r0, a.c2, b3_3);
    acc160_madd(r0, a.c3, b2_3);
    acc160_madd(r0, a.c4, b1_3);

    Acc160 r1{0, 0, 0};
    acc160_madd(r1, a.c0, b.c1);
    acc160_madd(r1, a.c1, b.c0);
    acc160_madd(r1, a.c2, b4_3);
    acc160_madd(r1, a.c3, b3_3);
    acc160_madd(r1, a.c4, b2_3);

    Acc160 r2{0, 0, 0};
    acc160_madd(r2, a.c0, b.c2);
    acc160_madd(r2, a.c1, b.c1);
    acc160_madd(r2, a.c2, b.c0);
    acc160_madd(r2, a.c3, b4_3);
    acc160_madd(r2, a.c4, b3_3);

    Acc160 r3{0, 0, 0};
    acc160_madd(r3, a.c0, b.c3);
    acc160_madd(r3, a.c1, b.c2);
    acc160_madd(r3, a.c2, b.c1);
    acc160_madd(r3, a.c3, b.c0);
    acc160_madd(r3, a.c4, b4_3);

    Acc160 r4{0, 0, 0};
    acc160_madd(r4, a.c0, b.c4);
    acc160_madd(r4, a.c1, b.c3);
    acc160_madd(r4, a.c2, b.c2);
    acc160_madd(r4, a.c3, b.c1);
    acc160_madd(r4, a.c4, b.c0);

    return {acc160_reduce(r0), acc160_reduce(r1), acc160_reduce(r2),
            acc160_reduce(r3), acc160_reduce(r4)};
}
__device__ __noinline__ Ext5 canonical_ext5_mul_ni(Ext5 a, Ext5 b) {
    return canonical_ext5_mul(a, b);
}
__device__ __forceinline__ Ext5 canonical_mul_ext_lookup(Ext5 a, Ext5 b, uint64_t) {
    return canonical_ext5_mul_ni(a, b);
}
__device__ __forceinline__ Ext5 ext5_add(Ext5 a, Ext5 b) {
    return {goldilocks_add(a.c0, b.c0), goldilocks_add(a.c1, b.c1),
            goldilocks_add(a.c2, b.c2), goldilocks_add(a.c3, b.c3),
            goldilocks_add(a.c4, b.c4)};
}
__device__ __forceinline__ Ext5 ext5_sub(Ext5 a, Ext5 b) {
    return {goldilocks_sub(a.c0, b.c0), goldilocks_sub(a.c1, b.c1),
            goldilocks_sub(a.c2, b.c2), goldilocks_sub(a.c3, b.c3),
            goldilocks_sub(a.c4, b.c4)};
}
__device__ __forceinline__ Ext5 ext5_mul(Ext5 a, Ext5 b) {
    return canonical_ext5_mul(
        {canonicalize(a.c0), canonicalize(a.c1), canonicalize(a.c2),
         canonicalize(a.c3), canonicalize(a.c4)},
        {canonicalize(b.c0), canonicalize(b.c1), canonicalize(b.c2),
         canonicalize(b.c3), canonicalize(b.c4)});
}
__device__ __forceinline__ Ext5 ext5_frob1(Ext5 a) {
    return {a.c0, canonical_mul(a.c1, EXT5_ZETA1),
            canonical_mul(a.c2, EXT5_ZETA2), canonical_mul(a.c3, EXT5_ZETA3),
            canonical_mul(a.c4, EXT5_ZETA4)};
}
__device__ __forceinline__ Ext5 ext5_frob2(Ext5 a) {
    return {a.c0, canonical_mul(a.c1, EXT5_ZETA2),
            canonical_mul(a.c2, EXT5_ZETA4), canonical_mul(a.c3, EXT5_ZETA1),
            canonical_mul(a.c4, EXT5_ZETA3)};
}
__device__ __forceinline__ void ext5_adjugate_and_norm(
    Ext5 a, Ext5& adj, uint64_t& norm) {
    const Ext5 ca = {canonicalize(a.c0), canonicalize(a.c1), canonicalize(a.c2),
                     canonicalize(a.c3), canonicalize(a.c4)};
    const Ext5 f12 = canonical_ext5_mul(ext5_frob1(ca), ext5_frob2(ca));
    const Ext5 f34 = ext5_frob2(f12);
    adj = canonical_ext5_mul(f12, f34);
    const uint64_t s5 = canonical_add(
        canonical_add(canonical_mul(ca.c1, adj.c4), canonical_mul(ca.c2, adj.c3)),
        canonical_add(canonical_mul(ca.c3, adj.c2), canonical_mul(ca.c4, adj.c1)));
    norm = canonical_add(canonical_mul(ca.c0, adj.c0), canonical_mul3(s5));
}
__device__ __forceinline__ Ext3 ext3_add(Ext3 a, Ext3 b) {
    return {goldilocks_add(a.c0, b.c0), goldilocks_add(a.c1, b.c1),
            goldilocks_add(a.c2, b.c2)};
}
__device__ __forceinline__ Ext3 ext3_sub(Ext3 a, Ext3 b) {
    return {goldilocks_sub(a.c0, b.c0), goldilocks_sub(a.c1, b.c1),
            goldilocks_sub(a.c2, b.c2)};
}
__device__ __forceinline__ Ext3 ext3_mul(Ext3 a, Ext3 b) {
    const uint64_t a0 = canonicalize(a.c0), a1 = canonicalize(a.c1),
                   a2 = canonicalize(a.c2);
    const uint64_t b0 = canonicalize(b.c0), b1 = canonicalize(b.c1),
                   b2 = canonicalize(b.c2);
    return canonical_ext3_mul({a0, a1, a2}, {b0, b1, b2});
}
__device__ __forceinline__ void ext3_adjugate_and_norm(
    Ext3 a, Ext3& adj, uint64_t& norm) {
    const uint64_t a0 = canonicalize(a.c0), a1 = canonicalize(a.c1),
                   a2 = canonicalize(a.c2);
    const uint64_t s02 = canonical_add(a0, a2);
    const uint64_t s12 = canonical_add(a1, a2);
    const uint64_t d0 = canonical_sub(canonical_mul(s02, s02),
                                      canonical_mul(a1, s12));
    const uint64_t d1 = canonical_sub(canonical_mul(a2, a2),
                                      canonical_mul(a0, a1));
    const uint64_t d2 = canonical_sub(canonical_mul(a1, a1),
                                      canonical_mul(a2, s02));
    adj = {d0, d1, d2};
    norm = canonical_add(canonical_add(canonical_mul(a0, d0),
                                       canonical_mul(a2, d1)),
                         canonical_mul(a1, d2));
}
__device__ __forceinline__ Ext3 ext3_inverse(Ext3 value) {
    Ext3 adj;
    uint64_t norm = 0;
    ext3_adjugate_and_norm(value, adj, norm);
    const uint64_t inv = norm == 0 ? 0 : goldilocks_pow(norm, GOLDILOCKS_P - 2);
    return {canonical_mul(adj.c0, inv), canonical_mul(adj.c1, inv),
            canonical_mul(adj.c2, inv)};
}

template <typename Ext>
struct ExtOps;

template <>
struct ExtOps<Ext2> {
    static constexpr size_t D = 2;
    __device__ __host__ __forceinline__ static Ext2 zero() { return {0, 0}; }
    __device__ __host__ __forceinline__ static Ext2 one() { return {1, 0}; }
    __device__ __host__ __forceinline__ static Ext2 from_base(uint64_t x) { return {x, 0}; }
    __device__ __host__ __forceinline__ static Ext2 load(const uint64_t* p) {
        return {p[0], p[1]};
    }
    __device__ __forceinline__ static Ext2 canonical_load(const uint64_t* p) {
        return {canonicalize(__ldg(p)), canonicalize(__ldg(p + 1))};
    }
    __device__ __host__ __forceinline__ static void store(uint64_t* p, Ext2 v) {
        p[0] = v.c0;
        p[1] = v.c1;
    }
    __device__ __forceinline__ static Ext2 load_slot(
        const uint64_t* values, size_t base_slot, size_t tile, size_t lane) {
        return {
            values[base_slot * tile + lane],
            values[(base_slot + 1) * tile + lane],
        };
    }
    __device__ __forceinline__ static void store_slot(
        uint64_t* values, size_t base_slot, size_t tile, size_t lane, Ext2 v) {
        values[base_slot * tile + lane] = v.c0;
        values[(base_slot + 1) * tile + lane] = v.c1;
    }
    __device__ __forceinline__ static Ext2 add(Ext2 a, Ext2 b) { return ext2_add(a, b); }
    __device__ __forceinline__ static Ext2 sub(Ext2 a, Ext2 b) { return ext2_sub(a, b); }
    __device__ __forceinline__ static Ext2 mul(Ext2 a, Ext2 b, uint64_t w) {
        return ext2_mul(a, b, w);
    }
    __device__ __forceinline__ static Ext2 canonical_add_ext(Ext2 a, Ext2 b) {
        return canonical_ext2_add(a, b);
    }
    __device__ __forceinline__ static Ext2 canonical_sub_ext(Ext2 a, Ext2 b) {
        return {canonical_sub(a.c0, b.c0), canonical_sub(a.c1, b.c1)};
    }
    __device__ __forceinline__ static Ext2 canonical_mul_ext(Ext2 a, Ext2 b, uint64_t w) {
        return canonical_ext2_mul(a, b, w);
    }
    __device__ __forceinline__ static Ext2 scale(Ext2 a, uint64_t s) {
        return {goldilocks_mul(a.c0, s), goldilocks_mul(a.c1, s)};
    }
    __device__ __forceinline__ static Ext2 canonical_scale(Ext2 a, uint64_t s) {
        return {canonical_mul(a.c0, s), canonical_mul(a.c1, s)};
    }
    __device__ __forceinline__ static Ext2 fmadd_base(Ext2 acc, Ext2 w, uint64_t s) {
        return {goldilocks_add(acc.c0, goldilocks_mul(w.c0, s)),
                goldilocks_add(acc.c1, goldilocks_mul(w.c1, s))};
    }
    __device__ __forceinline__ static Ext2 canonical_fmadd_base(Ext2 acc, Ext2 w, uint64_t s) {
        return {canonical_add(acc.c0, canonical_mul(w.c0, s)),
                canonical_add(acc.c1, canonical_mul(w.c1, s))};
    }
    __device__ __forceinline__ static Ext2 add_base(Ext2 a, uint64_t s) {
        return {goldilocks_add(a.c0, s), a.c1};
    }
    __device__ __forceinline__ static Ext2 canonical_add_base(Ext2 a, uint64_t s) {
        return {canonical_add(a.c0, s), a.c1};
    }
    __device__ __forceinline__ static void adjugate_and_norm(
        Ext2 a, uint64_t w, Ext2& adj, uint64_t& norm) {
        adj = {a.c0, goldilocks_sub(0, a.c1)};
        norm = goldilocks_sub(goldilocks_mul(a.c0, a.c0),
                              goldilocks_mul(w, goldilocks_mul(a.c1, a.c1)));
    }
    __device__ __forceinline__ static void canonical_adjugate_and_norm(
        Ext2 a, uint64_t w, Ext2& adj, uint64_t& norm) {
        adj = {a.c0, canonical_neg(a.c1)};
        norm = canonical_sub(canonical_mul(a.c0, a.c0),
                             canonical_mul(w, canonical_mul(a.c1, a.c1)));
    }
    __device__ __forceinline__ static uint64_t denom_norm(
        Ext2 point, uint64_t x, uint64_t w) {
        const uint64_t real = goldilocks_sub(point.c0, x);
        return goldilocks_sub(goldilocks_mul(real, real),
                              goldilocks_mul(w, goldilocks_mul(point.c1, point.c1)));
    }
    __device__ __forceinline__ static Ext2 denom_adjugate_scaled(
        Ext2 point, uint64_t x, uint64_t inv_norm) {
        return {goldilocks_mul(goldilocks_sub(point.c0, x), inv_norm),
                goldilocks_mul(goldilocks_sub(0, point.c1), inv_norm)};
    }
    __device__ __forceinline__ static void accumulate_base_root(
        Ext2& acc, uint64_t c, const uint64_t* alpha, size_t total_constraints, size_t ci) {
        acc.c0 = goldilocks_add(acc.c0, goldilocks_mul(c, alpha[ci]));
        acc.c1 = goldilocks_add(acc.c1, goldilocks_mul(c, alpha[total_constraints + ci]));
    }
    __device__ __forceinline__ static void canonical_accumulate_base_root(
        Ext2& acc, uint64_t c, const uint64_t* __restrict__ alpha,
        size_t total_constraints, size_t ci) {
        acc.c0 = canonical_add(acc.c0, canonical_mul(c, __ldg(alpha + ci)));
        acc.c1 = canonical_add(acc.c1, canonical_mul(c, __ldg(alpha + total_constraints + ci)));
    }
    __device__ __forceinline__ static void accumulate_ext_constraint(
        Ext2& acc, Ext2 c, const uint64_t* alpha, size_t total_constraints, size_t ci) {
        acc.c0 = goldilocks_add(acc.c0,
            goldilocks_add(goldilocks_mul(c.c0, alpha[ci]),
                           goldilocks_mul(c.c1, alpha[ci + 1])));
        acc.c1 = goldilocks_add(acc.c1,
            goldilocks_add(goldilocks_mul(c.c0, alpha[total_constraints + ci]),
                           goldilocks_mul(c.c1, alpha[total_constraints + ci + 1])));
    }
    __device__ __forceinline__ static void canonical_accumulate_ext_constraint(
        Ext2& acc, Ext2 c, const uint64_t* __restrict__ alpha,
        size_t total_constraints, size_t ci) {
        acc.c0 = canonical_add(acc.c0,
            canonical_add(canonical_mul(c.c0, __ldg(alpha + ci)),
                          canonical_mul(c.c1, __ldg(alpha + ci + 1))));
        const size_t o1 = total_constraints + ci;
        acc.c1 = canonical_add(acc.c1,
            canonical_add(canonical_mul(c.c0, __ldg(alpha + o1)),
                          canonical_mul(c.c1, __ldg(alpha + o1 + 1))));
    }
    struct Acc160Type {
        Acc160 c0;
        Acc160 c1;
    };
    __device__ __forceinline__ static Acc160Type acc160_zero() {
        return {{0, 0, 0}, {0, 0, 0}};
    }
    __device__ __forceinline__ static void acc160_madd_base_aos(
        Acc160Type& acc, uint64_t c, const uint64_t* __restrict__ ra) {
        acc160_madd(acc.c0, c, __ldg(ra));
        acc160_madd(acc.c1, c, __ldg(ra + 1));
    }
    __device__ __forceinline__ static void acc160_madd_ext_aos(
        Acc160Type& acc, Ext2 c, const uint64_t* __restrict__ la) {
        acc160_madd(acc.c0, c.c0, __ldg(la));
        acc160_madd(acc.c0, c.c1, __ldg(la + 1));
        acc160_madd(acc.c1, c.c0, __ldg(la + 2));
        acc160_madd(acc.c1, c.c1, __ldg(la + 3));
    }
    __device__ __forceinline__ static Ext2 acc160_reduce_ext(Acc160Type acc) {
        return {acc160_reduce(acc.c0), acc160_reduce(acc.c1)};
    }
};

template <>
struct ExtOps<Ext3> {
    static constexpr size_t D = 3;
    __device__ __host__ __forceinline__ static Ext3 zero() { return {0, 0, 0}; }
    __device__ __host__ __forceinline__ static Ext3 one() { return {1, 0, 0}; }
    __device__ __host__ __forceinline__ static Ext3 from_base(uint64_t x) { return {x, 0, 0}; }
    __device__ __host__ __forceinline__ static Ext3 load(const uint64_t* p) {
        return {p[0], p[1], p[2]};
    }
    __device__ __forceinline__ static Ext3 canonical_load(const uint64_t* p) {
        return {canonicalize(__ldg(p)), canonicalize(__ldg(p + 1)),
                canonicalize(__ldg(p + 2))};
    }
    __device__ __host__ __forceinline__ static void store(uint64_t* p, Ext3 v) {
        p[0] = v.c0;
        p[1] = v.c1;
        p[2] = v.c2;
    }
    __device__ __forceinline__ static Ext3 load_slot(
        const uint64_t* values, size_t base_slot, size_t tile, size_t lane) {
        return {
            values[base_slot * tile + lane],
            values[(base_slot + 1) * tile + lane],
            values[(base_slot + 2) * tile + lane],
        };
    }
    __device__ __forceinline__ static void store_slot(
        uint64_t* values, size_t base_slot, size_t tile, size_t lane, Ext3 v) {
        values[base_slot * tile + lane] = v.c0;
        values[(base_slot + 1) * tile + lane] = v.c1;
        values[(base_slot + 2) * tile + lane] = v.c2;
    }
    __device__ __forceinline__ static Ext3 add(Ext3 a, Ext3 b) { return ext3_add(a, b); }
    __device__ __forceinline__ static Ext3 sub(Ext3 a, Ext3 b) { return ext3_sub(a, b); }
    __device__ __forceinline__ static Ext3 mul(Ext3 a, Ext3 b, uint64_t) {
        return ext3_mul(a, b);
    }
    __device__ __forceinline__ static Ext3 canonical_add_ext(Ext3 a, Ext3 b) {
        return canonical_ext3_add(a, b);
    }
    __device__ __forceinline__ static Ext3 canonical_sub_ext(Ext3 a, Ext3 b) {
        return {canonical_sub(a.c0, b.c0), canonical_sub(a.c1, b.c1),
                canonical_sub(a.c2, b.c2)};
    }
    __device__ __forceinline__ static Ext3 canonical_mul_ext(Ext3 a, Ext3 b, uint64_t) {
        return canonical_ext3_mul(a, b);
    }
    __device__ __forceinline__ static Ext3 scale(Ext3 a, uint64_t s) {
        return {goldilocks_mul(a.c0, s), goldilocks_mul(a.c1, s),
                goldilocks_mul(a.c2, s)};
    }
    __device__ __forceinline__ static Ext3 canonical_scale(Ext3 a, uint64_t s) {
        return {canonical_mul(a.c0, s), canonical_mul(a.c1, s),
                canonical_mul(a.c2, s)};
    }
    __device__ __forceinline__ static Ext3 fmadd_base(Ext3 acc, Ext3 w, uint64_t s) {
        return {goldilocks_add(acc.c0, goldilocks_mul(w.c0, s)),
                goldilocks_add(acc.c1, goldilocks_mul(w.c1, s)),
                goldilocks_add(acc.c2, goldilocks_mul(w.c2, s))};
    }
    __device__ __forceinline__ static Ext3 canonical_fmadd_base(Ext3 acc, Ext3 w, uint64_t s) {
        return {canonical_add(acc.c0, canonical_mul(w.c0, s)),
                canonical_add(acc.c1, canonical_mul(w.c1, s)),
                canonical_add(acc.c2, canonical_mul(w.c2, s))};
    }
    __device__ __forceinline__ static Ext3 add_base(Ext3 a, uint64_t s) {
        return {goldilocks_add(a.c0, s), a.c1, a.c2};
    }
    __device__ __forceinline__ static Ext3 canonical_add_base(Ext3 a, uint64_t s) {
        return {canonical_add(a.c0, s), a.c1, a.c2};
    }
    __device__ __forceinline__ static void adjugate_and_norm(
        Ext3 a, uint64_t, Ext3& adj, uint64_t& norm) {
        ext3_adjugate_and_norm(a, adj, norm);
    }
    __device__ __forceinline__ static void canonical_adjugate_and_norm(
        Ext3 a, uint64_t, Ext3& adj, uint64_t& norm) {
        const uint64_t s02 = canonical_add(a.c0, a.c2);
        const uint64_t s12 = canonical_add(a.c1, a.c2);
        const uint64_t d0 = canonical_sub(canonical_mul(s02, s02),
                                          canonical_mul(a.c1, s12));
        const uint64_t d1 = canonical_sub(canonical_mul(a.c2, a.c2),
                                          canonical_mul(a.c0, a.c1));
        const uint64_t d2 = canonical_sub(canonical_mul(a.c1, a.c1),
                                          canonical_mul(a.c2, s02));
        adj = {d0, d1, d2};
        norm = canonical_add(canonical_add(canonical_mul(a.c0, d0),
                                           canonical_mul(a.c2, d1)),
                             canonical_mul(a.c1, d2));
    }
    __device__ __forceinline__ static uint64_t denom_norm(
        Ext3 point, uint64_t x, uint64_t) {
        Ext3 adj;
        uint64_t norm = 0;
        ext3_adjugate_and_norm({goldilocks_sub(point.c0, x), point.c1, point.c2},
                               adj, norm);
        return norm;
    }
    __device__ __forceinline__ static Ext3 denom_adjugate_scaled(
        Ext3 point, uint64_t x, uint64_t inv_norm) {
        Ext3 adj;
        uint64_t norm = 0;
        ext3_adjugate_and_norm({goldilocks_sub(point.c0, x), point.c1, point.c2},
                               adj, norm);
        const uint64_t inv = canonicalize(inv_norm);
        return {canonical_mul(adj.c0, inv), canonical_mul(adj.c1, inv),
                canonical_mul(adj.c2, inv)};
    }
    __device__ __forceinline__ static void accumulate_base_root(
        Ext3& acc, uint64_t c, const uint64_t* alpha, size_t total_constraints, size_t ci) {
        acc.c0 = goldilocks_add(acc.c0, goldilocks_mul(c, alpha[ci]));
        acc.c1 = goldilocks_add(acc.c1, goldilocks_mul(c, alpha[total_constraints + ci]));
        acc.c2 = goldilocks_add(acc.c2, goldilocks_mul(c, alpha[2 * total_constraints + ci]));
    }
    __device__ __forceinline__ static void canonical_accumulate_base_root(
        Ext3& acc, uint64_t c, const uint64_t* __restrict__ alpha,
        size_t total_constraints, size_t ci) {
        acc.c0 = canonical_add(acc.c0, canonical_mul(c, __ldg(alpha + ci)));
        acc.c1 = canonical_add(acc.c1, canonical_mul(c, __ldg(alpha + total_constraints + ci)));
        acc.c2 = canonical_add(acc.c2, canonical_mul(c, __ldg(alpha + 2 * total_constraints + ci)));
    }
    __device__ __forceinline__ static void accumulate_ext_constraint(
        Ext3& acc, Ext3 c, const uint64_t* alpha, size_t total_constraints, size_t ci) {
        acc.c0 = goldilocks_add(acc.c0,
            goldilocks_add(goldilocks_add(goldilocks_mul(c.c0, alpha[ci]),
                                          goldilocks_mul(c.c1, alpha[ci + 1])),
                           goldilocks_mul(c.c2, alpha[ci + 2])));
        const size_t o1 = total_constraints + ci;
        acc.c1 = goldilocks_add(acc.c1,
            goldilocks_add(goldilocks_add(goldilocks_mul(c.c0, alpha[o1]),
                                          goldilocks_mul(c.c1, alpha[o1 + 1])),
                           goldilocks_mul(c.c2, alpha[o1 + 2])));
        const size_t o2 = 2 * total_constraints + ci;
        acc.c2 = goldilocks_add(acc.c2,
            goldilocks_add(goldilocks_add(goldilocks_mul(c.c0, alpha[o2]),
                                          goldilocks_mul(c.c1, alpha[o2 + 1])),
                           goldilocks_mul(c.c2, alpha[o2 + 2])));
    }
    __device__ __forceinline__ static void canonical_accumulate_ext_constraint(
        Ext3& acc, Ext3 c, const uint64_t* __restrict__ alpha,
        size_t total_constraints, size_t ci) {
        acc.c0 = canonical_add(acc.c0,
            canonical_add(canonical_add(canonical_mul(c.c0, __ldg(alpha + ci)),
                                        canonical_mul(c.c1, __ldg(alpha + ci + 1))),
                          canonical_mul(c.c2, __ldg(alpha + ci + 2))));
        const size_t o1 = total_constraints + ci;
        acc.c1 = canonical_add(acc.c1,
            canonical_add(canonical_add(canonical_mul(c.c0, __ldg(alpha + o1)),
                                        canonical_mul(c.c1, __ldg(alpha + o1 + 1))),
                          canonical_mul(c.c2, __ldg(alpha + o1 + 2))));
        const size_t o2 = 2 * total_constraints + ci;
        acc.c2 = canonical_add(acc.c2,
            canonical_add(canonical_add(canonical_mul(c.c0, __ldg(alpha + o2)),
                                        canonical_mul(c.c1, __ldg(alpha + o2 + 1))),
                          canonical_mul(c.c2, __ldg(alpha + o2 + 2))));
    }
    struct Acc160Type {
        Acc160 c0;
        Acc160 c1;
        Acc160 c2;
    };
    __device__ __forceinline__ static Acc160Type acc160_zero() {
        return {{0, 0, 0}, {0, 0, 0}, {0, 0, 0}};
    }
    __device__ __forceinline__ static void acc160_madd_base_aos(
        Acc160Type& acc, uint64_t c, const uint64_t* __restrict__ ra) {
        acc160_madd(acc.c0, c, __ldg(ra));
        acc160_madd(acc.c1, c, __ldg(ra + 1));
        acc160_madd(acc.c2, c, __ldg(ra + 2));
    }
    __device__ __forceinline__ static void acc160_madd_ext_aos(
        Acc160Type& acc, Ext3 c, const uint64_t* __restrict__ la) {
        acc160_madd(acc.c0, c.c0, __ldg(la));
        acc160_madd(acc.c0, c.c1, __ldg(la + 1));
        acc160_madd(acc.c0, c.c2, __ldg(la + 2));
        acc160_madd(acc.c1, c.c0, __ldg(la + 3));
        acc160_madd(acc.c1, c.c1, __ldg(la + 4));
        acc160_madd(acc.c1, c.c2, __ldg(la + 5));
        acc160_madd(acc.c2, c.c0, __ldg(la + 6));
        acc160_madd(acc.c2, c.c1, __ldg(la + 7));
        acc160_madd(acc.c2, c.c2, __ldg(la + 8));
    }
    __device__ __forceinline__ static Ext3 acc160_reduce_ext(Acc160Type acc) {
        return {acc160_reduce(acc.c0), acc160_reduce(acc.c1), acc160_reduce(acc.c2)};
    }
};

template <>
struct ExtOps<Ext5> {
    static constexpr size_t D = 5;
    __device__ __host__ __forceinline__ static Ext5 zero() { return {0, 0, 0, 0, 0}; }
    __device__ __host__ __forceinline__ static Ext5 one() { return {1, 0, 0, 0, 0}; }
    __device__ __host__ __forceinline__ static Ext5 from_base(uint64_t x) { return {x, 0, 0, 0, 0}; }
    __device__ __host__ __forceinline__ static Ext5 load(const uint64_t* p) {
        return {p[0], p[1], p[2], p[3], p[4]};
    }
    __device__ __forceinline__ static Ext5 canonical_load(const uint64_t* p) {
        return {canonicalize(__ldg(p)), canonicalize(__ldg(p + 1)),
                canonicalize(__ldg(p + 2)), canonicalize(__ldg(p + 3)),
                canonicalize(__ldg(p + 4))};
    }
    __device__ __host__ __forceinline__ static void store(uint64_t* p, Ext5 v) {
        p[0] = v.c0;
        p[1] = v.c1;
        p[2] = v.c2;
        p[3] = v.c3;
        p[4] = v.c4;
    }
    __device__ __forceinline__ static Ext5 load_slot(
        const uint64_t* values, size_t base_slot, size_t tile, size_t lane) {
        return {
            values[base_slot * tile + lane],
            values[(base_slot + 1) * tile + lane],
            values[(base_slot + 2) * tile + lane],
            values[(base_slot + 3) * tile + lane],
            values[(base_slot + 4) * tile + lane],
        };
    }
    __device__ __forceinline__ static void store_slot(
        uint64_t* values, size_t base_slot, size_t tile, size_t lane, Ext5 v) {
        values[base_slot * tile + lane] = v.c0;
        values[(base_slot + 1) * tile + lane] = v.c1;
        values[(base_slot + 2) * tile + lane] = v.c2;
        values[(base_slot + 3) * tile + lane] = v.c3;
        values[(base_slot + 4) * tile + lane] = v.c4;
    }
    __device__ __forceinline__ static Ext5 add(Ext5 a, Ext5 b) { return ext5_add(a, b); }
    __device__ __forceinline__ static Ext5 sub(Ext5 a, Ext5 b) { return ext5_sub(a, b); }
    __device__ __forceinline__ static Ext5 mul(Ext5 a, Ext5 b, uint64_t) {
        return ext5_mul(a, b);
    }
    __device__ __forceinline__ static Ext5 canonical_add_ext(Ext5 a, Ext5 b) {
        return canonical_ext5_add(a, b);
    }
    __device__ __forceinline__ static Ext5 canonical_sub_ext(Ext5 a, Ext5 b) {
        return canonical_ext5_sub(a, b);
    }
    __device__ __forceinline__ static Ext5 canonical_mul_ext(Ext5 a, Ext5 b, uint64_t) {
        return canonical_ext5_mul(a, b);
    }
    __device__ __forceinline__ static Ext5 scale(Ext5 a, uint64_t s) {
        return {goldilocks_mul(a.c0, s), goldilocks_mul(a.c1, s),
                goldilocks_mul(a.c2, s), goldilocks_mul(a.c3, s),
                goldilocks_mul(a.c4, s)};
    }
    __device__ __forceinline__ static Ext5 canonical_scale(Ext5 a, uint64_t s) {
        return {canonical_mul(a.c0, s), canonical_mul(a.c1, s),
                canonical_mul(a.c2, s), canonical_mul(a.c3, s),
                canonical_mul(a.c4, s)};
    }
    __device__ __forceinline__ static Ext5 fmadd_base(Ext5 acc, Ext5 w, uint64_t s) {
        return {goldilocks_add(acc.c0, goldilocks_mul(w.c0, s)),
                goldilocks_add(acc.c1, goldilocks_mul(w.c1, s)),
                goldilocks_add(acc.c2, goldilocks_mul(w.c2, s)),
                goldilocks_add(acc.c3, goldilocks_mul(w.c3, s)),
                goldilocks_add(acc.c4, goldilocks_mul(w.c4, s))};
    }
    __device__ __forceinline__ static Ext5 canonical_fmadd_base(Ext5 acc, Ext5 w, uint64_t s) {
        return {canonical_add(acc.c0, canonical_mul(w.c0, s)),
                canonical_add(acc.c1, canonical_mul(w.c1, s)),
                canonical_add(acc.c2, canonical_mul(w.c2, s)),
                canonical_add(acc.c3, canonical_mul(w.c3, s)),
                canonical_add(acc.c4, canonical_mul(w.c4, s))};
    }
    __device__ __forceinline__ static Ext5 add_base(Ext5 a, uint64_t s) {
        return {goldilocks_add(a.c0, s), a.c1, a.c2, a.c3, a.c4};
    }
    __device__ __forceinline__ static Ext5 canonical_add_base(Ext5 a, uint64_t s) {
        return {canonical_add(a.c0, s), a.c1, a.c2, a.c3, a.c4};
    }
    __device__ __forceinline__ static void adjugate_and_norm(
        Ext5 a, uint64_t, Ext5& adj, uint64_t& norm) {
        ext5_adjugate_and_norm(a, adj, norm);
    }
    __device__ __forceinline__ static void canonical_adjugate_and_norm(
        Ext5 a, uint64_t, Ext5& adj, uint64_t& norm) {
        ext5_adjugate_and_norm(a, adj, norm);
    }
    __device__ __forceinline__ static uint64_t denom_norm(
        Ext5 point, uint64_t x, uint64_t) {
        Ext5 adj;
        uint64_t norm = 0;
        ext5_adjugate_and_norm(
            {goldilocks_sub(point.c0, x), point.c1, point.c2, point.c3, point.c4},
            adj, norm);
        return norm;
    }
    __device__ __forceinline__ static Ext5 denom_adjugate_scaled(
        Ext5 point, uint64_t x, uint64_t inv_norm) {
        Ext5 adj;
        uint64_t norm = 0;
        ext5_adjugate_and_norm(
            {goldilocks_sub(point.c0, x), point.c1, point.c2, point.c3, point.c4},
            adj, norm);
        const uint64_t inv = canonicalize(inv_norm);
        return {canonical_mul(adj.c0, inv), canonical_mul(adj.c1, inv),
                canonical_mul(adj.c2, inv), canonical_mul(adj.c3, inv),
                canonical_mul(adj.c4, inv)};
    }
    __device__ __forceinline__ static void accumulate_base_root(
        Ext5& acc, uint64_t c, const uint64_t* alpha, size_t total_constraints, size_t ci) {
        acc.c0 = goldilocks_add(acc.c0, goldilocks_mul(c, alpha[ci]));
        acc.c1 = goldilocks_add(acc.c1, goldilocks_mul(c, alpha[total_constraints + ci]));
        acc.c2 = goldilocks_add(acc.c2, goldilocks_mul(c, alpha[2 * total_constraints + ci]));
        acc.c3 = goldilocks_add(acc.c3, goldilocks_mul(c, alpha[3 * total_constraints + ci]));
        acc.c4 = goldilocks_add(acc.c4, goldilocks_mul(c, alpha[4 * total_constraints + ci]));
    }
    __device__ __forceinline__ static void canonical_accumulate_base_root(
        Ext5& acc, uint64_t c, const uint64_t* __restrict__ alpha,
        size_t total_constraints, size_t ci) {
        acc.c0 = canonical_add(acc.c0, canonical_mul(c, __ldg(alpha + ci)));
        acc.c1 = canonical_add(acc.c1, canonical_mul(c, __ldg(alpha + total_constraints + ci)));
        acc.c2 = canonical_add(acc.c2, canonical_mul(c, __ldg(alpha + 2 * total_constraints + ci)));
        acc.c3 = canonical_add(acc.c3, canonical_mul(c, __ldg(alpha + 3 * total_constraints + ci)));
        acc.c4 = canonical_add(acc.c4, canonical_mul(c, __ldg(alpha + 4 * total_constraints + ci)));
    }
    __device__ __forceinline__ static void accumulate_ext_constraint(
        Ext5& acc, Ext5 c, const uint64_t* alpha, size_t total_constraints, size_t ci) {
        const uint64_t cs[5] = {c.c0, c.c1, c.c2, c.c3, c.c4};
        uint64_t out[5] = {acc.c0, acc.c1, acc.c2, acc.c3, acc.c4};
#pragma unroll
        for (size_t d = 0; d < 5; ++d) {
            const size_t o = d * total_constraints + ci;
            uint64_t s = 0;
#pragma unroll
            for (size_t k = 0; k < 5; ++k) {
                s = goldilocks_add(s, goldilocks_mul(cs[k], alpha[o + k]));
            }
            out[d] = goldilocks_add(out[d], s);
        }
        acc = {out[0], out[1], out[2], out[3], out[4]};
    }
    __device__ __forceinline__ static void canonical_accumulate_ext_constraint(
        Ext5& acc, Ext5 c, const uint64_t* __restrict__ alpha,
        size_t total_constraints, size_t ci) {
        const uint64_t cs[5] = {c.c0, c.c1, c.c2, c.c3, c.c4};
        uint64_t out[5] = {acc.c0, acc.c1, acc.c2, acc.c3, acc.c4};
#pragma unroll
        for (size_t d = 0; d < 5; ++d) {
            const size_t o = d * total_constraints + ci;
            uint64_t s = 0;
#pragma unroll
            for (size_t k = 0; k < 5; ++k) {
                s = canonical_add(s, canonical_mul(cs[k], __ldg(alpha + o + k)));
            }
            out[d] = canonical_add(out[d], s);
        }
        acc = {out[0], out[1], out[2], out[3], out[4]};
    }
    struct Acc160Type {
        Acc160 c0;
        Acc160 c1;
        Acc160 c2;
        Acc160 c3;
        Acc160 c4;
    };
    __device__ __forceinline__ static Acc160Type acc160_zero() {
        return {{0, 0, 0}, {0, 0, 0}, {0, 0, 0}, {0, 0, 0}, {0, 0, 0}};
    }
    __device__ __forceinline__ static void acc160_madd_base_aos(
        Acc160Type& acc, uint64_t c, const uint64_t* __restrict__ ra) {
        acc160_madd(acc.c0, c, __ldg(ra));
        acc160_madd(acc.c1, c, __ldg(ra + 1));
        acc160_madd(acc.c2, c, __ldg(ra + 2));
        acc160_madd(acc.c3, c, __ldg(ra + 3));
        acc160_madd(acc.c4, c, __ldg(ra + 4));
    }
    __device__ __forceinline__ static void acc160_madd_ext_aos(
        Acc160Type& acc, Ext5 c, const uint64_t* __restrict__ la) {
        acc160_madd(acc.c0, c.c0, __ldg(la + 0));
        acc160_madd(acc.c0, c.c1, __ldg(la + 1));
        acc160_madd(acc.c0, c.c2, __ldg(la + 2));
        acc160_madd(acc.c0, c.c3, __ldg(la + 3));
        acc160_madd(acc.c0, c.c4, __ldg(la + 4));
        acc160_madd(acc.c1, c.c0, __ldg(la + 5));
        acc160_madd(acc.c1, c.c1, __ldg(la + 6));
        acc160_madd(acc.c1, c.c2, __ldg(la + 7));
        acc160_madd(acc.c1, c.c3, __ldg(la + 8));
        acc160_madd(acc.c1, c.c4, __ldg(la + 9));
        acc160_madd(acc.c2, c.c0, __ldg(la + 10));
        acc160_madd(acc.c2, c.c1, __ldg(la + 11));
        acc160_madd(acc.c2, c.c2, __ldg(la + 12));
        acc160_madd(acc.c2, c.c3, __ldg(la + 13));
        acc160_madd(acc.c2, c.c4, __ldg(la + 14));
        acc160_madd(acc.c3, c.c0, __ldg(la + 15));
        acc160_madd(acc.c3, c.c1, __ldg(la + 16));
        acc160_madd(acc.c3, c.c2, __ldg(la + 17));
        acc160_madd(acc.c3, c.c3, __ldg(la + 18));
        acc160_madd(acc.c3, c.c4, __ldg(la + 19));
        acc160_madd(acc.c4, c.c0, __ldg(la + 20));
        acc160_madd(acc.c4, c.c1, __ldg(la + 21));
        acc160_madd(acc.c4, c.c2, __ldg(la + 22));
        acc160_madd(acc.c4, c.c3, __ldg(la + 23));
        acc160_madd(acc.c4, c.c4, __ldg(la + 24));
    }
    __device__ __forceinline__ static Ext5 acc160_reduce_ext(Acc160Type acc) {
        return {acc160_reduce(acc.c0), acc160_reduce(acc.c1),
                acc160_reduce(acc.c2), acc160_reduce(acc.c3),
                acc160_reduce(acc.c4)};
    }
};

struct ResidentReducedOpening {
    uint64_t* values=nullptr; uint8_t* scratch=nullptr; size_t scratch_bytes=0;
    size_t height=0; size_t ext_degree=2;
    ~ResidentReducedOpening(){if(values)cudaFree(values);if(scratch)cudaFree(scratch);}
};

struct ResidentFriWorkspace {
    // The coset is a process-wide device constant shared by every workspace
    // of its size; the workspace does not own it.
    uint64_t* inv_denoms=nullptr; const uint64_t* coset=nullptr; uint64_t* output=nullptr;
    uint64_t* alpha=nullptr; uint64_t* interpolation_partials=nullptr;
    uint64_t* chunk_buf=nullptr;
    size_t inv_count=0; size_t coset_count=0;
    size_t output_capacity=0; size_t alpha_capacity=0,partial_capacity=0;
    size_t chunk_capacity=0;
    size_t ext_degree=2;
    ~ResidentFriWorkspace(){if(inv_denoms)cudaFree(inv_denoms);if(output)cudaFree(output);if(alpha)cudaFree(alpha);if(interpolation_partials)cudaFree(interpolation_partials);if(chunk_buf)cudaFree(chunk_buf);}
};

struct InterpolationTask {
    const void* lde; size_t height; size_t inv_offset; size_t output_offset;
    uint64_t scale0; uint64_t scale1;
};

struct InterpolationTaskExt3 {
    const void* lde; size_t height; size_t inv_offset; size_t output_offset;
    uint64_t scale0; uint64_t scale1; uint64_t scale2;
};

// Reduces the `height` rows of `lde` into rows `row_start ..
// row_start + height` of the reduced opening.
struct ReductionTask {
    void* reduced; const void* lde; size_t height; size_t inv_offset;
    uint64_t y0; uint64_t y1; uint64_t offset0; uint64_t offset1;
    size_t row_start;
};

struct ReductionTaskExt3 {
    void* reduced; const void* lde; size_t height; size_t inv_offset;
    uint64_t y0; uint64_t y1; uint64_t y2;
    uint64_t offset0; uint64_t offset1; uint64_t offset2;
    size_t row_start;
};

inline Ext2 task_scale(const InterpolationTask& t) { return {t.scale0, t.scale1}; }
inline Ext3 task_scale(const InterpolationTaskExt3& t) { return {t.scale0, t.scale1, t.scale2}; }
inline Ext2 task_y(const ReductionTask& t) { return {t.y0, t.y1}; }
inline Ext3 task_y(const ReductionTaskExt3& t) { return {t.y0, t.y1, t.y2}; }
inline Ext2 task_offset(const ReductionTask& t) { return {t.offset0, t.offset1}; }
inline Ext3 task_offset(const ReductionTaskExt3& t) { return {t.offset0, t.offset1, t.offset2}; }

template <typename Ext>
__global__ void interpolate_lde_columns_t(Ext* output, const ResidentLde* lde,
    const Ext* inv_denoms, const uint64_t* coset, size_t height, Ext scale,
    uint64_t ext_w) {
    using Ops = ExtOps<Ext>;
    extern __shared__ uint64_t shared_raw[];
    Ext* sums = reinterpret_cast<Ext*>(shared_raw);
    const size_t column=blockIdx.x; Ext sum=Ops::zero();
    for(size_t row=threadIdx.x;row<height;row+=blockDim.x){
        const Ext weight=Ops::scale(inv_denoms[row],coset[row]);
        sum=Ops::fmadd_base(sum,weight,lde->values[row*lde->width+column]);
    }
    sums[threadIdx.x]=sum;__syncthreads();
    for(unsigned int stride=blockDim.x/2;stride;stride>>=1){
        if(threadIdx.x<stride)sums[threadIdx.x]=Ops::add(sums[threadIdx.x],sums[threadIdx.x+stride]);
        __syncthreads();
    }
    if(threadIdx.x==0)output[column]=Ops::mul(sums[0],scale,ext_w);
}

constexpr unsigned int INTERPOLATION_COLUMNS=32;
constexpr unsigned int INTERPOLATION_LANES=8;
constexpr size_t INTERPOLATION_ROWS=512;

template <typename Ext>
struct InterpolationBlockDescT {
    const uint64_t* values;
    const uint64_t* coset;
    const Ext* inv0;
    const Ext* inv1;
    Ext* partial0;
    Ext* partial1;
    size_t width;
    size_t column_begin;
    size_t row_begin;
    size_t row_end;
};

template <typename Ext>
struct InterpolationFinishDescT {
    Ext* output;
    const Ext* partials;
    size_t partial_rows;
    size_t width;
    size_t column;
    Ext scale;
};

template <typename Ext>
__global__ void interpolate_lde_blocks_t(const InterpolationBlockDescT<Ext>* blocks,
    uint64_t) {
    using Ops = ExtOps<Ext>;
    const InterpolationBlockDescT<Ext> d=blocks[blockIdx.x];
    __shared__ Ext sums0[INTERPOLATION_LANES][INTERPOLATION_COLUMNS];
    __shared__ Ext sums1[INTERPOLATION_LANES][INTERPOLATION_COLUMNS];
    __shared__ Ext weights0[INTERPOLATION_ROWS];
    __shared__ Ext weights1[INTERPOLATION_ROWS];
    const size_t column=d.column_begin+threadIdx.x;
    const size_t linear_thread=threadIdx.y*INTERPOLATION_COLUMNS+threadIdx.x;
    for(size_t offset=linear_thread;d.row_begin+offset<d.row_end;
        offset+=INTERPOLATION_COLUMNS*INTERPOLATION_LANES){
        const size_t row=d.row_begin+offset;const uint64_t x=d.coset[row];
        weights0[offset]=Ops::canonical_scale(d.inv0[row],x);
        if(d.inv1)weights1[offset]=Ops::canonical_scale(d.inv1[row],x);
    }
    __syncthreads();Ext sum0=Ops::zero(),sum1=Ops::zero();
    if(column<d.width){
        for(size_t row=d.row_begin+threadIdx.y;row<d.row_end;row+=INTERPOLATION_LANES){
            const uint64_t value=d.values[row*d.width+column];
            sum0=Ops::canonical_fmadd_base(sum0,weights0[row-d.row_begin],value);
            if(d.inv1)sum1=Ops::canonical_fmadd_base(sum1,weights1[row-d.row_begin],value);
        }
    }
    sums0[threadIdx.y][threadIdx.x]=sum0;sums1[threadIdx.y][threadIdx.x]=sum1;
    __syncthreads();
    for(unsigned int stride=INTERPOLATION_LANES/2;stride;stride>>=1){
        if(threadIdx.y<stride){
            sums0[threadIdx.y][threadIdx.x]=Ops::canonical_add_ext(sums0[threadIdx.y][threadIdx.x],sums0[threadIdx.y+stride][threadIdx.x]);
            if(d.inv1)sums1[threadIdx.y][threadIdx.x]=Ops::canonical_add_ext(sums1[threadIdx.y][threadIdx.x],sums1[threadIdx.y+stride][threadIdx.x]);
        }
        __syncthreads();
    }
    if(threadIdx.y==0&&column<d.width){const size_t at=(d.row_begin/INTERPOLATION_ROWS)*d.width+column;
        d.partial0[at]=sums0[0][threadIdx.x];
        if(d.inv1)d.partial1[at]=sums1[0][threadIdx.x];}
}

template <typename Ext>
__global__ void finish_lde_interpolation_blocks_t(const InterpolationFinishDescT<Ext>* finishes,
    uint64_t ext_w) {
    using Ops = ExtOps<Ext>;
    const InterpolationFinishDescT<Ext> d=finishes[blockIdx.x];
    extern __shared__ uint64_t shared_raw[];
    Ext* sums = reinterpret_cast<Ext*>(shared_raw);
    Ext sum=Ops::zero();
    for(size_t row=threadIdx.x;row<d.partial_rows;row+=blockDim.x)
        sum=Ops::canonical_add_ext(sum,d.partials[row*d.width+d.column]);
    sums[threadIdx.x]=sum;__syncthreads();
    for(unsigned int stride=blockDim.x/2;stride;stride>>=1){
        if(threadIdx.x<stride)sums[threadIdx.x]=Ops::canonical_add_ext(sums[threadIdx.x],sums[threadIdx.x+stride]);
        __syncthreads();
    }
    if(threadIdx.x==0)*d.output=Ops::canonical_mul_ext(sums[0],d.scale,ext_w);
}

template <typename Ext>
__global__ void accumulate_reduced_opening_t(Ext* output,const ResidentLde* lde,
    const Ext* inv_denoms,const Ext* alpha_powers,size_t height,Ext reduced_y,
    Ext alpha_offset,uint64_t ext_w){
    using Ops = ExtOps<Ext>;
    for(size_t row=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;row<height;row+=static_cast<size_t>(gridDim.x)*blockDim.x){
        Ext compressed=Ops::zero();
        for(size_t column=0;column<lde->width;++column){
            const uint64_t v=lde->values[row*lde->width+column];
            compressed=Ops::fmadd_base(compressed,alpha_powers[column],v);
        }
        const Ext term=Ops::mul(alpha_offset,Ops::mul(Ops::sub(reduced_y,compressed),inv_denoms[row],ext_w),ext_w);
        output[row]=Ops::add(output[row],term);
    }
}

template <typename Ext>
__global__ void interpolate_chunk_tile_t(
    const uint64_t* chunk_values, const uint64_t* coset,
    const Ext* inv0, const Ext* inv1,
    Ext* partial0, Ext* partial1,
    size_t width, size_t row_start, size_t row_count) {
    using Ops = ExtOps<Ext>;
    __shared__ Ext sums0[INTERPOLATION_LANES][INTERPOLATION_COLUMNS];
    __shared__ Ext sums1[INTERPOLATION_LANES][INTERPOLATION_COLUMNS];
    __shared__ Ext weights0[INTERPOLATION_ROWS];
    __shared__ Ext weights1[INTERPOLATION_ROWS];
    const size_t row_tile = static_cast<size_t>(blockIdx.x);
    const size_t local_begin = row_tile * INTERPOLATION_ROWS;
    const size_t local_end = local_begin + INTERPOLATION_ROWS < row_count
                                 ? local_begin + INTERPOLATION_ROWS
                                 : row_count;
    const size_t column = static_cast<size_t>(blockIdx.y) * INTERPOLATION_COLUMNS + threadIdx.x;
    const size_t linear_thread = threadIdx.y * INTERPOLATION_COLUMNS + threadIdx.x;
    for (size_t offset = linear_thread; local_begin + offset < local_end;
         offset += INTERPOLATION_COLUMNS * INTERPOLATION_LANES) {
        const size_t global_row = row_start + local_begin + offset;
        const uint64_t x = coset[global_row];
        weights0[offset] = Ops::canonical_scale(inv0[global_row], x);
        if (inv1) weights1[offset] = Ops::canonical_scale(inv1[global_row], x);
    }
    __syncthreads();
    Ext sum0 = Ops::zero(), sum1 = Ops::zero();
    if (column < width) {
        for (size_t local = local_begin + threadIdx.y; local < local_end;
             local += INTERPOLATION_LANES) {
            const uint64_t value = chunk_values[local * width + column];
            sum0 = Ops::canonical_fmadd_base(sum0, weights0[local - local_begin], value);
            if (inv1) sum1 = Ops::canonical_fmadd_base(sum1, weights1[local - local_begin], value);
        }
    }
    sums0[threadIdx.y][threadIdx.x] = sum0;
    sums1[threadIdx.y][threadIdx.x] = sum1;
    __syncthreads();
    for (unsigned int stride = INTERPOLATION_LANES / 2; stride; stride >>= 1) {
        if (threadIdx.y < stride) {
            sums0[threadIdx.y][threadIdx.x] = Ops::canonical_add_ext(
                sums0[threadIdx.y][threadIdx.x], sums0[threadIdx.y + stride][threadIdx.x]);
            if (inv1)
                sums1[threadIdx.y][threadIdx.x] = Ops::canonical_add_ext(
                    sums1[threadIdx.y][threadIdx.x], sums1[threadIdx.y + stride][threadIdx.x]);
        }
        __syncthreads();
    }
    if (threadIdx.y == 0 && column < width) {
        const size_t at = row_tile * width + column;
        partial0[at] = sums0[0][threadIdx.x];
        if (inv1) partial1[at] = sums1[0][threadIdx.x];
    }
}

template <typename Ext>
__global__ void accumulate_chunk_interp_partials_t(
    Ext* output, const Ext* partials, size_t partial_rows, size_t width) {
    using Ops = ExtOps<Ext>;
    const size_t column = static_cast<size_t>(blockIdx.x);
    if (column >= width) return;
    extern __shared__ uint64_t shared_raw[];
    Ext* sums = reinterpret_cast<Ext*>(shared_raw);
    Ext sum = Ops::zero();
    for (size_t row = threadIdx.x; row < partial_rows; row += blockDim.x) {
        sum = Ops::canonical_add_ext(sum, partials[row * width + column]);
    }
    sums[threadIdx.x] = sum;
    __syncthreads();
    for (unsigned int stride = blockDim.x / 2; stride; stride >>= 1) {
        if (threadIdx.x < stride) {
            sums[threadIdx.x] = Ops::canonical_add_ext(sums[threadIdx.x], sums[threadIdx.x + stride]);
        }
        __syncthreads();
    }
    if (threadIdx.x == 0) {
        output[column] = Ops::canonical_add_ext(output[column], sums[0]);
    }
}

template <typename Ext>
__global__ void scale_chunk_interp_outputs_t(
    Ext* output, size_t width, Ext scale, uint64_t ext_w) {
    using Ops = ExtOps<Ext>;
    const size_t col = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (col < width) {
        output[col] = Ops::canonical_mul_ext(output[col], scale, ext_w);
    }
}

template <typename Ext>
__global__ void accumulate_reduced_opening_chunk_t(
    Ext* output, const uint64_t* chunk_values, size_t width,
    const Ext* inv_denoms_base, const Ext* alpha_powers,
    size_t row_start, size_t row_count,
    size_t inv0, Ext y0, Ext off0,
    bool has_second, size_t inv1, Ext y1, Ext off1,
    uint64_t ext_w) {
    using Ops = ExtOps<Ext>;
    for (size_t local = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         local < row_count; local += static_cast<size_t>(gridDim.x) * blockDim.x) {
        const size_t row = row_start + local;
        Ext compressed = Ops::zero();
        const uint64_t* row_ptr = chunk_values + local * width;
        for (size_t column = 0; column < width; ++column) {
            compressed = Ops::fmadd_base(compressed, alpha_powers[column], row_ptr[column]);
        }
        Ext acc = output[row];
        const Ext term0 = Ops::mul(
            off0, Ops::mul(Ops::sub(y0, compressed), inv_denoms_base[inv0 + row], ext_w), ext_w);
        acc = Ops::add(acc, term0);
        if (has_second) {
            const Ext term1 = Ops::mul(
                off1, Ops::mul(Ops::sub(y1, compressed), inv_denoms_base[inv1 + row], ext_w), ext_w);
            acc = Ops::add(acc, term1);
        }
        output[row] = acc;
    }
}

template <typename Ext>
__global__ void fold_fri_t(Ext* output,const Ext* input,const uint64_t* powers,
    size_t height,Ext beta,uint64_t ext_w){
    using Ops = ExtOps<Ext>;
    for(size_t row=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;row<height;row+=static_cast<size_t>(gridDim.x)*blockDim.x){
        const Ext lo=input[2*row],hi=input[2*row+1];
        const Ext even=Ops::scale(Ops::add(lo,hi),0x7fffffff80000001ULL);
        const Ext odd=Ops::scale(Ops::mul(Ops::sub(lo,hi),beta,ext_w),powers[row]);
        output[row]=Ops::add(even,odd);
    }
}
__global__ void init_fri_powers(uint64_t* powers,size_t height,uint64_t g_inv){
    const unsigned int bits=static_cast<unsigned int>(__ffsll(height)-1);
    for(size_t row=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;row<height;row+=static_cast<size_t>(gridDim.x)*blockDim.x){
        const uint64_t exponent=bits==0?0:__brevll(static_cast<unsigned long long>(row))>>(64U-bits);
        powers[row]=goldilocks_mul(0x7fffffff80000001ULL,goldilocks_pow(g_inv,exponent));
    }
}
__global__ void halve_fri_powers(uint64_t* output,const uint64_t* input,size_t height){
    for(size_t row=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;row<height;row+=static_cast<size_t>(gridDim.x)*blockDim.x){
        const uint64_t v=input[row<<1];
        const uint64_t sq=goldilocks_mul(v,v);
        output[row]=goldilocks_add(sq,sq);
    }
}
template <typename Ext>
__global__ void add_scaled_t(Ext* output,const Ext* input,size_t count,Ext scale,uint64_t ext_w){
    using Ops = ExtOps<Ext>;
    for(size_t i=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;i<count;i+=static_cast<size_t>(gridDim.x)*blockDim.x)
        output[i]=Ops::add(output[i],Ops::mul(scale,input[i],ext_w));
}

template <typename Ext>
__global__ void lookup_messages_t(Ext* conjugates,uint64_t* norms,const uint64_t* multiplicities,
    const uint64_t* args,const size_t* arg_offsets,size_t height,size_t num_lookups,size_t args_width,
    Ext beta,Ext gamma,uint64_t ext_w){
    using Ops = ExtOps<Ext>;
    const size_t count=height*num_lookups;
    for(size_t index=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;index<count;index+=static_cast<size_t>(gridDim.x)*blockDim.x){
        if(canonicalize(multiplicities[index])==0){conjugates[index]=Ops::zero();norms[index]=1;continue;}
        const size_t row=index/num_lookups,lookup=index%num_lookups;Ext fingerprint=Ops::zero();
        for(size_t j=arg_offsets[lookup+1];j>arg_offsets[lookup];--j)
            fingerprint=Ops::add_base(Ops::mul(fingerprint,gamma,ext_w),args[row*args_width+j-1]);
        const Ext message=Ops::add(beta,fingerprint);
        Ops::adjugate_and_norm(message,ext_w,conjugates[index],norms[index]);
    }
}
// Evaluate the lookup-only prefix of a circuit DAG against the original
// row-major witnesses retained by the preprocessed and stage-1 LDEs. This
// avoids materializing and uploading the much wider concrete LookupValues
// buffer. A trace flagged as a chunk holds rows [row_start, row_start+row_count)
// followed by the wrapped successor of its last row.
template <typename Ext, bool UseGlobal>
__global__ void lookup_messages_graph_t(
    Ext* __restrict__ conjugates, uint64_t* __restrict__ norms,
    uint64_t* __restrict__ multiplicities,
    const ConstraintNode* __restrict__ nodes, size_t node_count, size_t slot_count,
    const ConstraintLookup* __restrict__ lookups, size_t lookup_count,
    const uint32_t* __restrict__ lookup_args,
    const uint64_t* __restrict__ prep_trace, size_t prep_width, bool prep_trace_is_chunk,
    const uint64_t* __restrict__ main_trace, size_t main_width, bool main_trace_is_chunk,
    Ext beta, Ext gamma, uint64_t ext_w, size_t height, size_t row_start,
    size_t row_count, uint64_t* __restrict__ global_scratch) {
    using Ops = ExtOps<Ext>;
    extern __shared__ uint64_t shared_values[];
    const size_t lane = threadIdx.x, tile = blockDim.x;
    uint64_t* __restrict__ values;
    if constexpr (UseGlobal) {
        values = global_scratch + static_cast<size_t>(blockIdx.x) * slot_count * tile;
    } else {
        values = shared_values;
    }
    for (size_t local_row = static_cast<size_t>(blockIdx.x) * tile + lane;
         local_row < row_count; local_row += static_cast<size_t>(gridDim.x) * tile) {
        const size_t row = row_start + local_row;
        const size_t next = (row + 1) & (height - 1);
        const size_t prep_cur_r = prep_trace_is_chunk ? local_row : row;
        const size_t prep_next_r = prep_trace_is_chunk ? local_row + 1 : next;
        const size_t main_cur_r = main_trace_is_chunk ? local_row : row;
        const size_t main_next_r = main_trace_is_chunk ? local_row + 1 : next;
        const uint64_t* const prep_cur_ptr = prep_trace ? prep_trace + prep_cur_r * prep_width : nullptr;
        const uint64_t* const prep_next_ptr = prep_trace ? prep_trace + prep_next_r * prep_width : nullptr;
        const uint64_t* const main_cur_ptr = main_trace + main_cur_r * main_width;
        const uint64_t* const main_next_ptr = main_trace + main_next_r * main_width;
        size_t next_lookup = 0;
        uint32_t next_lookup_node =
            lookup_count > 0 ? __ldg(&lookups[0].emit_after) : 0xffffffffU;
        for (size_t i = 0; i < node_count; ++i) {
            const ConstraintNode n = nodes[i];
            uint64_t v = 0;
            if (n.op >= 6) {
                const uint64_t a = values[static_cast<size_t>(n.a) * tile + lane];
                if (n.op == 9) {
                    v = canonical_neg(a);
                } else {
                    const uint64_t b = values[static_cast<size_t>(n.b) * tile + lane];
                    if (n.op == 8) {
                        v = canonical_mul(a, b);
                    } else if (n.op == 6) {
                        v = canonical_add(a, b);
                    } else {
                        v = canonical_sub(a, b);
                    }
                }
            } else {
                switch (n.op) {
                    case 0: v = canonicalize(n.value); break;
                    case 1: {
                        const uint64_t* ptr = nullptr;
                        switch (n.aux) {
                            case 0: ptr = prep_cur_ptr; break;
                            case 1: ptr = prep_next_ptr; break;
                            case 2: ptr = main_cur_ptr; break;
                            default: ptr = main_next_ptr; break;
                        }
                        v = canonicalize(__ldg(ptr + n.a));
                        break;
                    }
                    case 2: v = 0; break;
                    case 3: v = static_cast<uint64_t>(row == 0); break;
                    case 4: v = static_cast<uint64_t>(row + 1 == height); break;
                    case 5: v = static_cast<uint64_t>(row + 1 != height); break;
                }
            }
            values[static_cast<size_t>(n.out) * tile + lane] = v;
            if (i == next_lookup_node) {
                do {
                    const ConstraintLookup l = lookups[next_lookup++];
                    const size_t index = local_row * lookup_count + l.output;
                    const uint64_t mult = values[static_cast<size_t>(l.multiplicity) * tile + lane];
                    multiplicities[index] = mult;
                    if (mult == 0) {
                        conjugates[index] = Ops::zero();
                        norms[index] = 1;
                    } else {
                        Ext fingerprint = Ops::zero();
                        for (size_t k = l.arg_count; k > 0; --k) {
                            const uint32_t arg_slot = __ldg(lookup_args + l.arg_start + k - 1);
                            fingerprint = Ops::canonical_add_base(
                                Ops::canonical_mul_ext(fingerprint, gamma, ext_w),
                                values[static_cast<size_t>(arg_slot) * tile + lane]);
                        }
                        const Ext message = Ops::canonical_add_ext(beta, fingerprint);
                        Ops::canonical_adjugate_and_norm(message, ext_w, conjugates[index], norms[index]);
                    }
                } while (next_lookup < lookup_count && __ldg(&lookups[next_lookup].emit_after) == i);
                next_lookup_node =
                    next_lookup < lookup_count ? __ldg(&lookups[next_lookup].emit_after) : 0xffffffffU;
            }
        }
    }
}

struct LookupGraphLaunchConfig {
    size_t tile = 32;
    size_t block_cap = 1024;
    size_t dynamic_shared = 0;
    bool global = false;
};

template <typename Ext>
cudaError_t prepare_lookup_graph_shared_memory_t(int device_id, size_t* budget_out) {
    static volatile int lock = 0;
    static size_t configured_budget[64] = {};
    static bool initialized[64] = {};
    if (device_id < 0 || device_id >= 64) return cudaErrorInvalidDevice;
    while (__sync_lock_test_and_set(&lock, 1)) {}
    cudaError_t status = cudaSuccess;
    if (!initialized[device_id]) {
        int max_optin = 0;
        status = cudaDeviceGetAttribute(
            &max_optin, cudaDevAttrMaxSharedMemoryPerBlockOptin, device_id);
        cudaFuncAttributes attr{};
        if (status == cudaSuccess) {
            status = cudaFuncGetAttributes(&attr, lookup_messages_graph_t<Ext, false>);
        }
        if (status == cudaSuccess) {
            const size_t optin = max_optin > 0 ? static_cast<size_t>(max_optin) : 0;
            size_t budget = optin > attr.sharedSizeBytes ? optin - attr.sharedSizeBytes : 0;
            if (budget > 48 * 1024) {
                cudaError_t set_status = cudaFuncSetAttribute(
                    lookup_messages_graph_t<Ext, false>,
                    cudaFuncAttributeMaxDynamicSharedMemorySize,
                    static_cast<int>(budget));
                if (set_status != cudaSuccess && budget > 96 * 1024) {
                    (void)cudaGetLastError();
                    budget = 96 * 1024;
                    set_status = cudaFuncSetAttribute(
                        lookup_messages_graph_t<Ext, false>,
                        cudaFuncAttributeMaxDynamicSharedMemorySize,
                        static_cast<int>(budget));
                }
                if (set_status != cudaSuccess) {
                    (void)cudaGetLastError();
                    budget = 48 * 1024;
                }
            }
            if (cudaFuncSetAttribute(
                    lookup_messages_graph_t<Ext, false>,
                    cudaFuncAttributePreferredSharedMemoryCarveout,
                    static_cast<int>(cudaSharedmemCarveoutMaxShared)) != cudaSuccess) {
                (void)cudaGetLastError();
            }
            configured_budget[device_id] = budget;
            initialized[device_id] = true;
        }
    }
    if (status == cudaSuccess) {
        *budget_out = configured_budget[device_id];
    }
    __sync_lock_release(&lock);
    return status;
}

template <typename Ext>
cudaError_t choose_lookup_graph_launch(
    int device_id, size_t slot_count, LookupGraphLaunchConfig* out) {
    if (out == nullptr || slot_count == 0) return cudaErrorInvalidValue;
    size_t budget = 0;
    cudaError_t status = prepare_lookup_graph_shared_memory_t<Ext>(device_id, &budget);
    if (status != cudaSuccess) return status;
    const size_t bytes_per_thread = slot_count * sizeof(uint64_t);
    const size_t max_tile = budget / bytes_per_thread;
    if (max_tile < 32) {
        out->tile = 128;
        out->block_cap = 256;
        out->dynamic_shared = 0;
        out->global = true;
        return cudaSuccess;
    }
    constexpr size_t CANDIDATES[] = {32, 64, 96, 128, 160, 192, 224, 256};
    size_t best_tile = 0;
    size_t best_threads_per_sm = 0;
    for (size_t tile : CANDIDATES) {
        if (tile > max_tile) break;
        const size_t dyn_smem = tile * bytes_per_thread;
        int active_blocks = 0;
        status = cudaOccupancyMaxActiveBlocksPerMultiprocessor(
            &active_blocks, lookup_messages_graph_t<Ext, false>,
            static_cast<int>(tile), dyn_smem);
        if (status != cudaSuccess) return status;
        if (active_blocks <= 0) continue;
        const size_t threads_per_sm = static_cast<size_t>(active_blocks) * tile;
        const bool better_tie =
            (threads_per_sm == best_threads_per_sm) &&
            ((best_tile < 128 && tile <= 128 && tile > best_tile) ||
             (best_tile > 128 && tile <= 128));
        if (threads_per_sm > best_threads_per_sm || better_tie) {
            best_threads_per_sm = threads_per_sm;
            best_tile = tile;
        }
    }
    if (best_tile == 0) best_tile = 32;
    out->tile = best_tile;
    out->block_cap = 4096;
    out->dynamic_shared = best_tile * bytes_per_thread;
    out->global = false;
    return cudaSuccess;
}
template <typename Ext>
__global__ void lookup_group_deltas_batched_t(Ext* output,const uint64_t* multiplicities,
    const Ext* conjugates,const uint64_t* norm_inverses,
    size_t height,size_t num_lookups,size_t group_size){
    using Ops = ExtOps<Ext>;
    const size_t slots=(num_lookups+group_size-1)/group_size,total=height*slots;
    for(size_t index=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;index<total;index+=static_cast<size_t>(gridDim.x)*blockDim.x){
        const size_t row=index/slots,slot=index%slots,begin=slot*group_size,end=(begin+group_size<num_lookups?begin+group_size:num_lookups);Ext delta=Ops::zero();
        for(size_t lookup=begin;lookup<end;++lookup){const size_t message_index=row*num_lookups+lookup;
            const uint64_t scale=goldilocks_mul(multiplicities[message_index],norm_inverses[message_index]);
            delta=Ops::fmadd_base(delta,conjugates[message_index],scale);
        }output[index]=delta;
    }
}
__global__ void norm_block_products(uint64_t* output,const uint64_t* input,size_t count){
    extern __shared__ uint64_t products[];const size_t index=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;
    products[threadIdx.x]=index<count?input[index]:1;__syncthreads();
    for(unsigned int stride=blockDim.x/2;stride;stride>>=1){if(threadIdx.x<stride)products[threadIdx.x]=goldilocks_mul(products[threadIdx.x],products[threadIdx.x+stride]);__syncthreads();}
    if(threadIdx.x==0)output[blockIdx.x]=products[0];
}
__global__ void batch_inverse_norm_blocks(uint64_t* output,const uint64_t* input,
    const uint64_t* block_inverses,size_t count){
    extern __shared__ uint64_t products[];const size_t index=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;const uint64_t own=index<count?input[index]:1;
    products[threadIdx.x]=own;__syncthreads();for(unsigned int stride=1;stride<blockDim.x;stride<<=1){uint64_t prior=1;if(threadIdx.x>=stride)prior=products[threadIdx.x-stride];__syncthreads();if(threadIdx.x>=stride)products[threadIdx.x]=goldilocks_mul(products[threadIdx.x],prior);__syncthreads();}
    const uint64_t prefix=threadIdx.x?products[threadIdx.x-1]:1;
    const uint64_t block_product=products[blockDim.x-1];__syncthreads();
    const uint64_t total_inverse=block_inverses?block_inverses[blockIdx.x]:goldilocks_pow(block_product,GOLDILOCKS_P-2);
    products[threadIdx.x]=own;__syncthreads();for(unsigned int stride=1;stride<blockDim.x;stride<<=1){uint64_t prior=1;if(threadIdx.x+stride<blockDim.x)prior=products[threadIdx.x+stride];__syncthreads();if(threadIdx.x+stride<blockDim.x)products[threadIdx.x]=goldilocks_mul(products[threadIdx.x],prior);__syncthreads();}
    const uint64_t suffix=threadIdx.x+1<blockDim.x?products[threadIdx.x+1]:1;if(index<count)output[index]=goldilocks_mul(total_inverse,goldilocks_mul(prefix,suffix));
}
cudaError_t batch_inverse_norms(uint64_t* output,const uint64_t* input,size_t count){
    const size_t block_count=(count+THREADS-1)/THREADS;uint64_t *products=nullptr,*inverses=nullptr;cudaError_t status=cudaSuccess;
    if(block_count<=1){batch_inverse_norm_blocks<<<1,THREADS,THREADS*sizeof(uint64_t)>>>(output,input,nullptr,count);return cudaGetLastError();}
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&products),block_count*sizeof(uint64_t));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&inverses),block_count*sizeof(uint64_t));
    if(status==cudaSuccess){norm_block_products<<<static_cast<unsigned int>(block_count),THREADS,THREADS*sizeof(uint64_t)>>>(products,input,count);status=cudaGetLastError();}
    if(status==cudaSuccess){batch_inverse_norm_blocks<<<static_cast<unsigned int>((block_count+THREADS-1)/THREADS),THREADS,THREADS*sizeof(uint64_t)>>>(inverses,products,nullptr,block_count);status=cudaGetLastError();}
    if(status==cudaSuccess){batch_inverse_norm_blocks<<<static_cast<unsigned int>(block_count),THREADS,THREADS*sizeof(uint64_t)>>>(output,input,inverses,count);status=cudaGetLastError();}
    cudaFree(inverses);cudaFree(products);return status;
}

inline uint64_t canonicalize_host(uint64_t value) {
    return value >= GOLDILOCKS_P ? value - GOLDILOCKS_P : value;
}

inline uint64_t goldilocks_add_host(uint64_t a, uint64_t b) {
    const uint64_t gap = GOLDILOCKS_P - b;
    return a >= gap ? a - gap : a + b;
}

inline uint64_t goldilocks_sub_host(uint64_t a, uint64_t b) {
    return a >= b ? a - b : GOLDILOCKS_P - (b - a);
}

inline uint64_t goldilocks_neg_host(uint64_t a) {
    return a == 0 ? 0 : GOLDILOCKS_P - a;
}

inline uint64_t goldilocks_mul_host(uint64_t a, uint64_t b) {
    const uint64_t a0 = a & 0xffffffffULL, a1 = a >> 32;
    const uint64_t b0 = b & 0xffffffffULL, b1 = b >> 32;
    const uint64_t p00 = a0 * b0;
    const uint64_t p01 = a0 * b1;
    const uint64_t p10 = a1 * b0;
    const uint64_t p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (p01 & 0xffffffffULL) + (p10 & 0xffffffffULL);
    const uint64_t low = (p00 & 0xffffffffULL) | (mid << 32);
    const uint64_t high = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    const uint64_t high_high = high >> 32;
    uint64_t reduced_low = low - high_high;
    if (low < high_high) {
        reduced_low -= GOLDILOCKS_EPSILON;
    }
    const uint64_t reduced_high = (high & GOLDILOCKS_EPSILON) * GOLDILOCKS_EPSILON;
    const uint64_t sum = reduced_low + reduced_high;
    if (sum < reduced_low) {
        return sum + GOLDILOCKS_EPSILON;
    }
    return sum >= GOLDILOCKS_P ? sum - GOLDILOCKS_P : sum;
}

inline uint64_t goldilocks_pow_host(uint64_t base, uint64_t exponent) {
    uint64_t result = 1;
    base = canonicalize_host(base);
    while (exponent != 0) {
        if (exponent & 1ULL) {
            result = goldilocks_mul_host(result, base);
        }
        base = goldilocks_mul_host(base, base);
        exponent >>= 1;
    }
    return result;
}

__device__ __forceinline__ size_t reverse_low_bits(size_t value,
                                                   unsigned int bits) {
    return bits == 0
               ? 0
               : static_cast<size_t>(
                     __brevll(static_cast<unsigned long long>(value)) >>
                     (64U - bits));
}

// Coalesced bit-reversed selector initialization for quotient_size >= 32:
// each warp writes 32 consecutive storage indices `sr = warp_base + lane`.
// Splitting `sr = (hi << 5) | lane` gives
//   row = rev(sr) = (rev5(lane) << (log_size - 5)) | rev(hi),
// so lane 0 computes `x_base = coset_shift * g^rev(hi)` once per warp,
// broadcasts via __shfl_sync, and each lane scales by precomputed
// `lane_pow[lane] = g^(rev5(lane) * (quotient_size >> 5))`.
__global__ void initialize_coset_selector_denominators_bitrev(
    uint64_t* __restrict__ denominators, size_t quotient_size, size_t next_step,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t bitrev_step,
    uint64_t trace_last, uint64_t vanishing_start, uint64_t vanishing_step) {
    __shared__ uint64_t lane_pow[32];
    if (threadIdx.x < 32) {
        const unsigned int r5 = __brev(threadIdx.x) >> 27;
        lane_pow[threadIdx.x] = goldilocks_pow(bitrev_step, r5);
    }
    __syncthreads();

    const unsigned int log_size =
        static_cast<unsigned int>(__ffsll(quotient_size) - 1);
    const unsigned int hi_bits = log_size - 5U;
    const unsigned int lane = threadIdx.x & 31U;
    const unsigned int r5 = __brev(lane) >> 27;
    const uint64_t lp = lane_pow[lane];
    const size_t first_warp_base =
        (static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x) & ~size_t(31);
    const size_t warp_stride =
        (static_cast<size_t>(gridDim.x) * blockDim.x) & ~size_t(31);
    for (size_t warp_base = first_warp_base; warp_base < quotient_size;
         warp_base += warp_stride) {
        const size_t base_row = reverse_low_bits(warp_base >> 5, hi_bits);
        unsigned long long x_base_ull = 0;
        if (lane == 0) {
            x_base_ull = static_cast<unsigned long long>(
                goldilocks_mul(coset_shift, goldilocks_pow(coset_generator, base_row)));
        }
        const uint64_t x_base = static_cast<uint64_t>(
            __shfl_sync(0xffffffffU, x_base_ull, 0));
        const uint64_t x = goldilocks_mul(x_base, lp);
        const size_t row = (static_cast<size_t>(r5) << hi_bits) | base_row;
        const uint64_t vanishing_power =
            goldilocks_pow(vanishing_step, row & (next_step - 1));
        const uint64_t vanishing =
            goldilocks_sub(goldilocks_mul(vanishing_start, vanishing_power), 1);
        const size_t sr = warp_base + lane;
        denominators[sr] = goldilocks_sub(x, 1);
        denominators[quotient_size + sr] = goldilocks_sub(x, trace_last);
        denominators[2 * quotient_size + sr] = goldilocks_sub(x, trace_last);
        denominators[3 * quotient_size + sr] = vanishing;
    }
}

__global__ void initialize_coset_selector_denominators(
    uint64_t* denominators, size_t quotient_size, size_t next_step,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, bool bit_reversed) {
    constexpr size_t ROWS_PER_WORKER = 16;
    const size_t worker_count =
        (quotient_size + ROWS_PER_WORKER - 1) / ROWS_PER_WORKER;
    const unsigned int log_size =
        static_cast<unsigned int>(__ffsll(quotient_size) - 1);
    for (size_t worker = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         worker < worker_count;
         worker += static_cast<size_t>(gridDim.x) * blockDim.x) {
        const size_t first_row = worker * ROWS_PER_WORKER;
        uint64_t x = goldilocks_mul(
            coset_shift, goldilocks_pow(coset_generator, first_row));
        uint64_t vanishing_power = goldilocks_pow(
            vanishing_step, first_row & (next_step - 1));
        const size_t last_row =
            first_row + ROWS_PER_WORKER < quotient_size
                ? first_row + ROWS_PER_WORKER
                : quotient_size;
        for (size_t row = first_row; row < last_row; ++row) {
            const uint64_t vanishing = goldilocks_sub(
                goldilocks_mul(vanishing_start, vanishing_power), 1);
            const size_t dst =
                bit_reversed ? reverse_low_bits(row, log_size) : row;
            denominators[dst] = goldilocks_sub(x, 1);
            denominators[quotient_size + dst] =
                goldilocks_sub(x, trace_last);
            denominators[2 * quotient_size + dst] =
                goldilocks_sub(x, trace_last);
            denominators[3 * quotient_size + dst] = vanishing;
            x = goldilocks_mul(x, coset_generator);
            vanishing_power = goldilocks_mul(vanishing_power, vanishing_step);
        }
    }
}

__global__ void finish_coset_selectors(
    uint64_t* selectors, size_t quotient_size) {
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < quotient_size;
         row += static_cast<size_t>(gridDim.x) * blockDim.x) {
        const uint64_t vanishing = selectors[3 * quotient_size + row];
        selectors[row] = goldilocks_mul(vanishing, selectors[row]);
        selectors[quotient_size + row] = goldilocks_mul(
            vanishing, selectors[quotient_size + row]);
    }
}

cudaError_t generate_coset_selectors(
    uint64_t* selectors, size_t quotient_size, size_t next_step,
    uint64_t coset_shift, uint64_t coset_generator,
    uint64_t trace_last, uint64_t vanishing_start, uint64_t vanishing_step,
    bool bit_reversed = false) {
    if (bit_reversed && quotient_size >= 32) {
        const uint64_t bitrev_step =
            goldilocks_pow_host(coset_generator, quotient_size >> 5);
        initialize_coset_selector_denominators_bitrev<<<blocks_for(quotient_size), THREADS>>>(
            selectors, quotient_size, next_step, coset_shift, coset_generator,
            bitrev_step, trace_last, vanishing_start, vanishing_step);
    } else {
        constexpr size_t ROWS_PER_WORKER = 16;
        const size_t worker_count =
            (quotient_size + ROWS_PER_WORKER - 1) / ROWS_PER_WORKER;
        initialize_coset_selector_denominators<<<blocks_for(worker_count), THREADS>>>(
            selectors, quotient_size, next_step, coset_shift, coset_generator,
            trace_last, vanishing_start, vanishing_step, bit_reversed);
    }
    cudaError_t status = cudaGetLastError();
    if (status == cudaSuccess) {
        status = batch_inverse_norms(selectors, selectors, 2 * quotient_size);
    }
    if (status == cudaSuccess) {
        finish_coset_selectors<<<blocks_for(quotient_size), THREADS>>>(
            selectors, quotient_size);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = batch_inverse_norms(
            selectors + 3 * quotient_size,
            selectors + 3 * quotient_size,
            quotient_size);
    }
    return status;
}

extern "C" __attribute__((visibility("default"))) int multi_stark_cuda_generate_coset_selectors(
    int device_id, uint64_t* output, size_t quotient_size, size_t next_step,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step) {
    if (output == nullptr || !is_power_of_two(quotient_size) ||
        !is_power_of_two(next_step) || next_step > quotient_size) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    uint64_t* selectors = nullptr;
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&selectors),
                            4 * quotient_size * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = generate_coset_selectors(
            selectors, quotient_size, next_step, coset_shift,
            coset_generator, trace_last, vanishing_start, vanishing_step);
    if (status == cudaSuccess)
        status = cudaMemcpy(output, selectors,
                            4 * quotient_size * sizeof(uint64_t),
                            cudaMemcpyDeviceToHost);
    cudaFree(selectors);
    return static_cast<int>(status);
}
template <typename Ext>
__global__ void denominator_norms_t(uint64_t* norms,const uint64_t* coset,
    size_t count,Ext point,uint64_t ext_w){
    using Ops = ExtOps<Ext>;
    for(size_t i=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;i<count;
        i+=static_cast<size_t>(gridDim.x)*blockDim.x){
        norms[i]=Ops::denom_norm(point,coset[i],ext_w);
    }
}
template <typename Ext>
__global__ void finish_inverse_denominators_t(Ext* output,const uint64_t* inverses,
    const uint64_t* coset,size_t count,Ext point){
    using Ops = ExtOps<Ext>;
    for(size_t i=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;i<count;
        i+=static_cast<size_t>(gridDim.x)*blockDim.x){
        output[i]=Ops::denom_adjugate_scaled(point,coset[i],inverses[i]);
    }
}
__global__ void ext3_ops_kernel(Ext3* sums, Ext3* differences, Ext3* products,
                                Ext3* inverses, const Ext3* left,
                                const Ext3* right, size_t len) {
    const size_t grid_stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         index < len; index += grid_stride) {
        const Ext3 a = left[index];
        const Ext3 b = right[index];
        sums[index] = ext3_add(a, b);
        differences[index] = ext3_sub(a, b);
        products[index] = ext3_mul(a, b);
        inverses[index] = ext3_inverse(a);
    }
}
__global__ void reverse_u64(uint64_t* output,const uint64_t* input,size_t count){const size_t i=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;if(i<count)output[i]=input[count-1-i];}
__global__ void finish_product_inverse(uint64_t* output,const uint64_t* prefix,const uint64_t* input,size_t count){if(blockIdx.x==0&&threadIdx.x==0)output[0]=goldilocks_pow(goldilocks_mul(prefix[count-1],input[count-1]),GOLDILOCKS_P-2);}
template <typename Ext>
__global__ void scan_ext_blocks_t(Ext* output,Ext* sums,const Ext* input,size_t count){
    using Ops = ExtOps<Ext>;
    extern __shared__ uint64_t shared_raw[];
    Ext* scan_values = reinterpret_cast<Ext*>(shared_raw);
    const size_t index=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;
    const Ext own=index<count?input[index]:Ops::zero();scan_values[threadIdx.x]=own;__syncthreads();
    for(unsigned int stride=1;stride<blockDim.x;stride<<=1){
        Ext prior=Ops::zero();
        if(threadIdx.x>=stride)prior=scan_values[threadIdx.x-stride];
        __syncthreads();
        if(threadIdx.x>=stride)scan_values[threadIdx.x]=Ops::add(scan_values[threadIdx.x],prior);
        __syncthreads();
    }
    if(index<count)output[index]=Ops::sub(scan_values[threadIdx.x],own);
    if(threadIdx.x==blockDim.x-1)sums[blockIdx.x]=scan_values[threadIdx.x];
}
template <typename Ext>
__global__ void add_scan_block_offsets_t(Ext* values,const Ext* offsets,size_t count){
    using Ops = ExtOps<Ext>;
    const size_t index=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;
    if(index<count)values[index]=Ops::add(values[index],offsets[blockIdx.x]);
}

template <typename Ext>
cudaError_t exclusive_scan_ext_t(Ext* output,const Ext* input,size_t count){
    const size_t blocks=(count+THREADS-1)/THREADS;Ext* sums=nullptr;Ext* offsets=nullptr;
    cudaError_t status=cudaMalloc(reinterpret_cast<void**>(&sums),blocks*sizeof(Ext));
    if(status==cudaSuccess){scan_ext_blocks_t<Ext><<<static_cast<unsigned int>(blocks),THREADS,THREADS*sizeof(Ext)>>>(output,sums,input,count);status=cudaGetLastError();}
    if(status==cudaSuccess&&blocks>1)status=cudaMalloc(reinterpret_cast<void**>(&offsets),blocks*sizeof(Ext));
    if(status==cudaSuccess&&blocks>1)status=exclusive_scan_ext_t<Ext>(offsets,sums,blocks);
    if(status==cudaSuccess&&blocks>1){add_scan_block_offsets_t<Ext><<<static_cast<unsigned int>(blocks),THREADS>>>(output,offsets,count);status=cudaGetLastError();}
    cudaFree(offsets);cudaFree(sums);return status;
}
__global__ void scan_mul_blocks(uint64_t* output,uint64_t* sums,const uint64_t* input,size_t count){
    extern __shared__ uint64_t scan_products[];const size_t index=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;
    const uint64_t own=index<count?input[index]:1;scan_products[threadIdx.x]=own;__syncthreads();
    for(unsigned int stride=1;stride<blockDim.x;stride<<=1){uint64_t prior=1;if(threadIdx.x>=stride)prior=scan_products[threadIdx.x-stride];__syncthreads();if(threadIdx.x>=stride)scan_products[threadIdx.x]=goldilocks_mul(scan_products[threadIdx.x],prior);__syncthreads();}
    if(index<count)output[index]=threadIdx.x?scan_products[threadIdx.x-1]:1;if(threadIdx.x==blockDim.x-1)sums[blockIdx.x]=scan_products[threadIdx.x];
}
__global__ void mul_scan_block_offsets(uint64_t* values,const uint64_t* offsets,size_t count){const size_t i=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;if(i<count)values[i]=goldilocks_mul(values[i],offsets[blockIdx.x]);}
cudaError_t exclusive_scan_mul(uint64_t* output,const uint64_t* input,size_t count){
    const size_t blocks=(count+THREADS-1)/THREADS;uint64_t *sums=nullptr,*offsets=nullptr;cudaError_t status=cudaMalloc(reinterpret_cast<void**>(&sums),blocks*sizeof(uint64_t));
    if(status==cudaSuccess){scan_mul_blocks<<<static_cast<unsigned int>(blocks),THREADS,THREADS*sizeof(uint64_t)>>>(output,sums,input,count);status=cudaGetLastError();}
    if(status==cudaSuccess&&blocks>1)status=cudaMalloc(reinterpret_cast<void**>(&offsets),blocks*sizeof(uint64_t));if(status==cudaSuccess&&blocks>1)status=exclusive_scan_mul(offsets,sums,blocks);
    if(status==cudaSuccess&&blocks>1){mul_scan_block_offsets<<<static_cast<unsigned int>(blocks),THREADS>>>(output,offsets,count);status=cudaGetLastError();}cudaFree(offsets);cudaFree(sums);return status;
}

__global__ void evaluate_constraint_graph(
    uint64_t* output, const ConstraintNode* nodes, size_t node_count,
    const uint32_t* roots, size_t root_count, const ResidentLde* preprocessed,
    const ResidentLde* main, const ResidentLde* stage2,
    const uint64_t* publics, const uint64_t* selectors, size_t quotient_size,
    size_t next_step) {
    extern __shared__ uint64_t values[];
    const size_t lane = threadIdx.x;
    const size_t tile = blockDim.x;
    const unsigned int log_size = static_cast<unsigned int>(__ffsll(quotient_size) - 1);
    for (size_t row = static_cast<size_t>(blockIdx.x) * tile + lane;
         row < quotient_size; row += static_cast<size_t>(gridDim.x) * tile) {
        const size_t storage_row = reverse_low_bits(row, log_size);
        const size_t next_storage_row =
            reverse_low_bits((row + next_step) & (quotient_size - 1), log_size);
        for (size_t i = 0; i < node_count; ++i) {
            const ConstraintNode node = nodes[i];
            uint64_t result = 0;
            const uint64_t left = node.a < i ? values[node.a * tile + lane] : 0;
            const uint64_t right = node.b < i ? values[node.b * tile + lane] : 0;
            switch (node.op) {
                case 0: result = node.value; break;
                case 1: {
                    const ResidentLde* matrix = node.aux < 2 ? preprocessed
                                               : node.aux < 4 ? main : stage2;
                    const bool next = (node.aux & 1U) != 0;
                    const size_t r = next ? next_storage_row : storage_row;
                    result = matrix->values[r * matrix->width + node.a];
                    break;
                }
                case 2: result = publics[node.a]; break;
                case 3: result = selectors[row]; break;
                case 4: result = selectors[quotient_size + row]; break;
                case 5: result = selectors[2 * quotient_size + row]; break;
                case 6: result = goldilocks_add(left, right); break;
                case 7: result = goldilocks_sub(left, right); break;
                case 8: result = goldilocks_mul(left, right); break;
                case 9: { const uint64_t cl = canonicalize(left); result = cl == 0 ? 0 : GOLDILOCKS_P - cl; break; }
            }
            values[node.out * tile + lane] = result;
        }
        for (size_t root = 0; root < root_count; ++root) {
            output[row * root_count + root] = values[roots[root] * tile + lane];
        }
    }
}

struct QuotientMatrix {
    const uint64_t* values;
    size_t width;
    bool staged;
    bool staged_next;
    size_t col_stride = 0;
};

template <typename Ext>
__device__ __forceinline__ Ext qm_canonical_load_ext(
    const uint64_t* __restrict__ row_ptr, size_t col_base, size_t col_step) {
    using Ops = ExtOps<Ext>;
    if (col_step == 1U) {
        return Ops::canonical_load(row_ptr + col_base);
    }
    if constexpr (Ops::D == 2) {
        return {canonicalize(__ldg(row_ptr + col_base * col_step)),
                canonicalize(__ldg(row_ptr + (col_base + 1) * col_step))};
    } else if constexpr (Ops::D == 3) {
        return {canonicalize(__ldg(row_ptr + col_base * col_step)),
                canonicalize(__ldg(row_ptr + (col_base + 1) * col_step)),
                canonicalize(__ldg(row_ptr + (col_base + 2) * col_step))};
    } else {
        return {canonicalize(__ldg(row_ptr + col_base * col_step)),
                canonicalize(__ldg(row_ptr + (col_base + 1) * col_step)),
                canonicalize(__ldg(row_ptr + (col_base + 2) * col_step)),
                canonicalize(__ldg(row_ptr + (col_base + 3) * col_step)),
                canonicalize(__ldg(row_ptr + (col_base + 4) * col_step))};
    }
}

struct QuotientHostSource {
    const uint64_t* values;
    size_t width;
    size_t offset;
    bool needs_next;
};

struct QuotientPackTask {
    uint64_t* destination;
    const QuotientHostSource* sources;
    size_t source_count;
    size_t storage_start;
    size_t block_base;
    size_t begin;
    size_t end;
    size_t quotient_size;
    size_t next_step;
    unsigned int log_size;
};

static inline size_t reverse_low_bits_host(size_t value, unsigned int bits) {
    if (bits == 0) return 0;
    uint64_t x=static_cast<uint64_t>(value);
    x=((x>>1)&0x5555555555555555ULL)|((x&0x5555555555555555ULL)<<1);
    x=((x>>2)&0x3333333333333333ULL)|((x&0x3333333333333333ULL)<<2);
    x=((x>>4)&0x0f0f0f0f0f0f0f0fULL)|((x&0x0f0f0f0f0f0f0f0fULL)<<4);
    x=((x>>8)&0x00ff00ff00ff00ffULL)|((x&0x00ff00ff00ff00ffULL)<<8);
    x=((x>>16)&0x0000ffff0000ffffULL)|((x&0x0000ffff0000ffffULL)<<16);
    x=(x>>32)|(x<<32);
    return static_cast<size_t>(x>>(64U-bits));
}

static void* pack_quotient_rows(void* opaque) {
    const auto& task=*static_cast<const QuotientPackTask*>(opaque);
    for(size_t local=task.begin;local<task.end;++local){
        const size_t storage_row=task.storage_start+local;
        const size_t row=reverse_low_bits_host(storage_row,task.log_size);
        const size_t next_storage=reverse_low_bits_host(
            (row+task.next_step)&(task.quotient_size-1),task.log_size);
        const size_t local_storage=storage_row-task.block_base;
        const size_t local_next=next_storage-task.block_base;
        for(size_t i=0;i<task.source_count;++i){const auto& source=task.sources[i];
            const size_t row_stride=source.width*(source.needs_next?2:1);
            uint64_t* out=task.destination+source.offset+local*row_stride;
            std::memcpy(out,source.values+local_storage*source.width,source.width*sizeof(uint64_t));
            if(source.needs_next)
                std::memcpy(out+source.width,source.values+local_next*source.width,source.width*sizeof(uint64_t));
        }
    }
    return nullptr;
}

constexpr uint64_t PACKED_OP_MASK    = 0x0fULL;
constexpr uint64_t PACKED_AUX_SHIFT  = 4;
constexpr uint64_t PACKED_AUX_MASK   = 0x07ULL;
constexpr uint64_t PACKED_A_PREV1    = 1ULL << 7;
constexpr uint64_t PACKED_B_PREV1    = 1ULL << 8;
constexpr uint64_t PACKED_HAS_OUT    = 1ULL << 9;
constexpr uint64_t PACKED_HAS_ROOT   = 1ULL << 10;
constexpr uint64_t PACKED_HAS_LOOKUP = 1ULL << 11;
constexpr uint64_t PACKED_A_PREV2    = 1ULL << 12;
constexpr uint64_t PACKED_B_PREV2    = 1ULL << 13;
constexpr uint64_t PACKED_B_CONST    = 1ULL << 14;
constexpr uint64_t PACKED_A_CONST    = 1ULL << 15;
constexpr uint64_t PACKED_A_SHIFT    = 16;
constexpr uint64_t PACKED_B_SHIFT    = 32;
constexpr uint64_t PACKED_OUT_SHIFT  = 48;
constexpr size_t   PACKED_REG_SLOTS  = 8;

struct PackedQuotientProgram {
    bool packed = false;
    uint64_t* packed_nodes = nullptr;
    size_t packed_node_count = 0;
    uint64_t* const_pool = nullptr;
    size_t const_count = 0;
    uint64_t* root_alpha = nullptr;
    size_t unique_root_count = 0;
    uint64_t* lookup_alpha = nullptr;
    size_t lookup_alpha_count = 0;
    QuotientLookup* packed_lookups = nullptr;
    size_t packed_lookup_count = 0;
    uint32_t* packed_lookup_args = nullptr;
    size_t packed_lookup_arg_count = 0;
    size_t effective_slot_count = 0;

    PackedQuotientProgram() = default;
    PackedQuotientProgram(const PackedQuotientProgram&) = delete;
    PackedQuotientProgram& operator=(const PackedQuotientProgram&) = delete;
    PackedQuotientProgram(PackedQuotientProgram&& other) noexcept
        : packed(other.packed), packed_nodes(other.packed_nodes),
          packed_node_count(other.packed_node_count),
          const_pool(other.const_pool), const_count(other.const_count),
          root_alpha(other.root_alpha), unique_root_count(other.unique_root_count),
          lookup_alpha(other.lookup_alpha), lookup_alpha_count(other.lookup_alpha_count),
          packed_lookups(other.packed_lookups), packed_lookup_count(other.packed_lookup_count),
          packed_lookup_args(other.packed_lookup_args),
          packed_lookup_arg_count(other.packed_lookup_arg_count),
          effective_slot_count(other.effective_slot_count) {
        other.packed = false;
        other.packed_nodes = nullptr;
        other.packed_node_count = 0;
        other.const_pool = nullptr;
        other.const_count = 0;
        other.root_alpha = nullptr;
        other.unique_root_count = 0;
        other.lookup_alpha = nullptr;
        other.lookup_alpha_count = 0;
        other.packed_lookups = nullptr;
        other.packed_lookup_count = 0;
        other.packed_lookup_args = nullptr;
        other.packed_lookup_arg_count = 0;
        other.effective_slot_count = 0;
    }
    ~PackedQuotientProgram() {
        delete[] packed_nodes;
        delete[] const_pool;
        delete[] root_alpha;
        delete[] lookup_alpha;
        delete[] packed_lookups;
        delete[] packed_lookup_args;
    }
};

struct PackedIrNode {
    uint8_t op;
    uint8_t aux;
    uint8_t flags;
    uint8_t const_mask; // bit 0: a is const_id, bit 1: b is const_id
    uint32_t a;
    uint32_t b;
    uint32_t out;
};

template <size_t D>
void pack_quotient_nodes(
    const ConstraintNode* nodes, size_t node_count, size_t slot_count,
    const QuotientRoot* roots, size_t root_count,
    const QuotientLookup* lookups, size_t lookup_count,
    const uint32_t* lookup_args, size_t lookup_arg_count,
    size_t group_size, const uint64_t* alpha, size_t constraint_count,
    PackedQuotientProgram* out) {
    out->packed = false;
    out->effective_slot_count = slot_count;
    if (node_count == 0 || slot_count == 0 || slot_count >= 0xffffU ||
        node_count >= (size_t(1) << 31) || lookup_count >= (size_t(1) << 31) ||
        group_size == 0 || alpha == nullptr) {
        return;
    }
    const size_t groups =
        lookup_count == 0 ? 1 : (lookup_count + group_size - 1) / group_size;
    if (groups > (SIZE_MAX - root_count) / D) {
        return;
    }
    const size_t total_constraints = root_count + groups * D;
    // Keep total constraints well below 2^32 so 160-bit Acc160 carry never wraps.
    if (constraint_count != total_constraints ||
        total_constraints >= (size_t(1) << 31)) {
        return;
    }
    for (size_t r = 0; r < root_count; ++r) {
        if (roots[r].node >= node_count ||
            roots[r].constraint >= total_constraints ||
            (r > 0 && roots[r].node < roots[r - 1].node)) {
            return;
        }
    }
    for (size_t l = 0; l < lookup_count; ++l) {
        if (lookups[l].emit_after >= node_count ||
            lookups[l].group >= groups ||
            (l > 0 && lookups[l].emit_after < lookups[l - 1].emit_after) ||
            lookups[l].multiplicity >= slot_count ||
            lookups[l].arg_start > lookup_arg_count ||
            lookups[l].arg_count > lookup_arg_count - lookups[l].arg_start) {
            return;
        }
        if (lookups[l].state_slot != QUOTIENT_NO_SLOT &&
            (lookups[l].state_slot > slot_count ||
             2 * D > slot_count - lookups[l].state_slot)) {
            return;
        }
        for (size_t k = 0; k < lookups[l].arg_count; ++k) {
            if (lookup_args[lookups[l].arg_start + k] >= slot_count) {
                return;
            }
        }
    }

    size_t ht_cap = 16;
    while (ht_cap < node_count * 2 && ht_cap < (size_t(1) << 18)) {
        ht_cap <<= 1;
    }
    constexpr uint16_t NO_CONST = 0xffffU;

    uint64_t* ht_key = new (std::nothrow) uint64_t[ht_cap];
    uint16_t* ht_val = new (std::nothrow) uint16_t[ht_cap];
    uint64_t* pool = new (std::nothrow) uint64_t[node_count];
    uint16_t* slot_const = new (std::nothrow) uint16_t[slot_count];
    uint8_t* node_flags = new (std::nothrow) uint8_t[node_count]();
    PackedIrNode* ir = new (std::nothrow) PackedIrNode[node_count];
    bool* live = new (std::nothrow) bool[slot_count]();
    bool* keep = new (std::nothrow) bool[node_count]();
    uint32_t* old_to_new = new (std::nothrow) uint32_t[node_count];
    PackedIrNode* comp = nullptr;
    uint32_t* lk_start = nullptr;
    uint32_t* lk_len = nullptr;
    uint64_t* packed = nullptr;
    uint64_t* root_alpha = nullptr;
    uint64_t* lookup_alpha = nullptr;
    QuotientLookup* packed_lookups = nullptr;
    uint32_t* packed_lookup_args = nullptr;
    uint32_t* slot_freq = nullptr;
    bool* state_base = nullptr;
    bool* is_state_slot = nullptr;
    uint16_t* new_slot = nullptr;
    uint32_t* order = nullptr;

    auto cleanup_temps = [&]() {
        delete[] ht_key;
        delete[] ht_val;
        delete[] slot_const;
        delete[] node_flags;
        delete[] ir;
        delete[] live;
        delete[] keep;
        delete[] old_to_new;
        delete[] comp;
        delete[] lk_start;
        delete[] lk_len;
        delete[] slot_freq;
        delete[] state_base;
        delete[] is_state_slot;
        delete[] new_slot;
        delete[] order;
    };
    auto cleanup_all = [&]() {
        cleanup_temps();
        delete[] pool;
        delete[] packed;
        delete[] root_alpha;
        delete[] lookup_alpha;
        delete[] packed_lookups;
        delete[] packed_lookup_args;
    };

    if (!ht_key || !ht_val || !pool || !slot_const || !node_flags ||
        !ir || !live || !keep || !old_to_new) {
        cleanup_all();
        return;
    }
    std::memset(ht_val, 0xff, ht_cap * sizeof(uint16_t));
    std::memset(slot_const, 0xff, slot_count * sizeof(uint16_t));

    for (size_t r = 0; r < root_count; ++r) {
        node_flags[roots[r].node] |= 1U;
    }
    for (size_t l = 0; l < lookup_count; ++l) {
        node_flags[lookups[l].emit_after] |= 2U;
    }

    size_t const_count = 0;
    const size_t ht_mask = ht_cap - 1;
    auto intern_const = [&](uint64_t c, uint16_t* out_id) -> bool {
        size_t pos = static_cast<size_t>((c ^ (c >> 32)) * 0x9e3779b97f4a7c15ULL) & ht_mask;
        for (size_t probe = 0; probe < ht_cap; ++probe) {
            const uint16_t cur = ht_val[pos];
            if (cur == NO_CONST) {
                if (const_count >= NO_CONST || const_count >= node_count) {
                    return false;
                }
                const uint16_t id = static_cast<uint16_t>(const_count);
                ht_key[pos] = c;
                ht_val[pos] = id;
                pool[const_count++] = c;
                *out_id = id;
                return true;
            }
            if (ht_key[pos] == c) {
                *out_id = cur;
                return true;
            }
            pos = (pos + 1) & ht_mask;
        }
        return false;
    };

    // Pass 1: Forward constant propagation & host constant folding.
    bool ok = true;
    size_t l_fwd = 0;
    for (size_t i = 0; i < node_count; ++i) {
        const ConstraintNode& n = nodes[i];
        if (n.op > 9 || (n.out != QUOTIENT_NO_SLOT && n.out >= slot_count)) {
            ok = false;
            break;
        }
        PackedIrNode& dst = ir[i];
        dst.op = static_cast<uint8_t>(n.op);
        dst.aux = static_cast<uint8_t>(n.aux);
        dst.flags = node_flags[i];
        dst.const_mask = 0;
        dst.a = n.a;
        dst.b = n.b;
        dst.out = n.out;

        if (n.op == 0) {
            uint16_t cid = NO_CONST;
            if (!intern_const(canonicalize_host(n.value), &cid)) {
                ok = false;
                break;
            }
            dst.a = cid;
            dst.b = 0;
            if (n.out != QUOTIENT_NO_SLOT) {
                slot_const[n.out] = cid;
            }
        } else if (n.op == 1) {
            if (n.aux > 5 || n.a >= 0xffffU) {
                ok = false;
                break;
            }
            if (n.out != QUOTIENT_NO_SLOT) {
                slot_const[n.out] = NO_CONST;
            }
        } else if (n.op == 2) {
            if (n.a >= 0xffffU) {
                ok = false;
                break;
            }
            if (n.out != QUOTIENT_NO_SLOT) {
                slot_const[n.out] = NO_CONST;
            }
        } else if (n.op >= 6) {
            if (n.a >= slot_count || (n.op != 9 && n.b >= slot_count)) {
                ok = false;
                break;
            }
            const uint16_t ca = slot_const[n.a];
            const uint16_t cb = (n.op != 9) ? slot_const[n.b] : NO_CONST;
            const bool a_is_c = (ca != NO_CONST);
            const bool b_is_c = (n.op != 9) && (cb != NO_CONST);
            if ((n.op == 9 && a_is_c) || (n.op != 9 && a_is_c && b_is_c)) {
                uint64_t folded = 0;
                if (n.op == 9) {
                    folded = goldilocks_neg_host(pool[ca]);
                } else if (n.op == 6) {
                    folded = goldilocks_add_host(pool[ca], pool[cb]);
                } else if (n.op == 7) {
                    folded = goldilocks_sub_host(pool[ca], pool[cb]);
                } else {
                    folded = goldilocks_mul_host(pool[ca], pool[cb]);
                }
                uint16_t cid = NO_CONST;
                if (!intern_const(folded, &cid)) {
                    ok = false;
                    break;
                }
                dst.op = 0;
                dst.aux = 0;
                dst.const_mask = 0;
                dst.a = cid;
                dst.b = 0;
                if (n.out != QUOTIENT_NO_SLOT) {
                    slot_const[n.out] = cid;
                }
            } else {
                if (a_is_c) {
                    dst.const_mask |= 1U;
                    dst.a = ca;
                }
                if (b_is_c) {
                    dst.const_mask |= 2U;
                    dst.b = cb;
                }
                if (n.op == 9) {
                    dst.b = 0;
                }
                if (n.out != QUOTIENT_NO_SLOT) {
                    slot_const[n.out] = NO_CONST;
                }
            }
        } else {
            // Selectors (op 3..5)
            if (n.out != QUOTIENT_NO_SLOT) {
                slot_const[n.out] = NO_CONST;
            }
        }

        // Lookups emitting after node i may overwrite state_slot..state_slot+2*D-1.
        while (l_fwd < lookup_count && lookups[l_fwd].emit_after == i) {
            const QuotientLookup& lk = lookups[l_fwd++];
            if (lk.state_slot != QUOTIENT_NO_SLOT) {
                for (size_t k = 0; k < 2 * D; ++k) {
                    slot_const[lk.state_slot + k] = NO_CONST;
                }
            }
        }
    }
    if (!ok) {
        cleanup_all();
        return;
    }

    // Pass 2: Backward dead-Const elision & node compaction.
    size_t l_idx = lookup_count;
    size_t comp_count = 0;
    for (size_t ii = node_count; ii > 0; --ii) {
        const size_t i = ii - 1;
        while (l_idx > 0 && lookups[l_idx - 1].emit_after >= i) {
            const QuotientLookup& lk = lookups[--l_idx];
            live[lk.multiplicity] = true;
            for (size_t k = 0; k < lk.arg_count; ++k) {
                live[lookup_args[lk.arg_start + k]] = true;
            }
        }
        const PackedIrNode& cur = ir[i];
        bool need_store = false;
        if (cur.out != QUOTIENT_NO_SLOT) {
            need_store = live[cur.out];
            live[cur.out] = false;
        }
        const bool keep_node = (cur.op != 0) || need_store || (cur.flags != 0);
        keep[i] = keep_node;
        if (keep_node) {
            ++comp_count;
            if (cur.op >= 6) {
                if ((cur.const_mask & 1U) == 0) {
                    live[cur.a] = true;
                }
                if (cur.op != 9 && (cur.const_mask & 2U) == 0) {
                    live[cur.b] = true;
                }
            }
        }
    }
    if (comp_count == 0) {
        cleanup_all();
        return;
    }

    comp = new (std::nothrow) PackedIrNode[comp_count];
    lk_start = new (std::nothrow) uint32_t[comp_count]();
    lk_len = new (std::nothrow) uint32_t[comp_count]();
    packed = new (std::nothrow) uint64_t[comp_count];
    slot_freq = new (std::nothrow) uint32_t[slot_count]();
    state_base = new (std::nothrow) bool[slot_count]();
    is_state_slot = new (std::nothrow) bool[slot_count]();
    new_slot = new (std::nothrow) uint16_t[slot_count];
    order = new (std::nothrow) uint32_t[slot_count];
    const size_t lookup_alpha_count = groups * D * D;
    lookup_alpha = new (std::nothrow) uint64_t[lookup_alpha_count];
    if (lookup_count > 0) {
        packed_lookups = new (std::nothrow) QuotientLookup[lookup_count];
    }
    if (lookup_arg_count > 0) {
        packed_lookup_args = new (std::nothrow) uint32_t[lookup_arg_count];
    }
    if (!comp || !lk_start || !lk_len || !packed || !slot_freq ||
        !state_base || !is_state_slot || !new_slot || !order ||
        !lookup_alpha || (lookup_count > 0 && !packed_lookups) ||
        (lookup_arg_count > 0 && !packed_lookup_args)) {
        cleanup_all();
        return;
    }

    size_t unique_root_count = 0;
    size_t ci_write = 0;
    for (size_t i = 0; i < node_count; ++i) {
        if (keep[i]) {
            old_to_new[i] = static_cast<uint32_t>(ci_write);
            comp[ci_write] = ir[i];
            if (ir[i].flags & 1U) {
                ++unique_root_count;
            }
            ++ci_write;
        } else {
            old_to_new[i] = QUOTIENT_NO_SLOT;
        }
    }

    // Build pre-merged AoS root_alpha[unique_root_count * D].
    if (unique_root_count > 0) {
        root_alpha = new (std::nothrow) uint64_t[unique_root_count * D];
        if (!root_alpha) {
            cleanup_all();
            return;
        }
        size_t u_idx = 0;
        for (size_t r = 0; r < root_count; ) {
            const uint32_t node = roots[r].node;
            size_t r_end = r + 1;
            while (r_end < root_count && roots[r_end].node == node) {
                ++r_end;
            }
            if (u_idx >= unique_root_count) {
                cleanup_all();
                return;
            }
            for (size_t d = 0; d < D; ++d) {
                uint64_t sum = 0;
                for (size_t k = r; k < r_end; ++k) {
                    sum = goldilocks_add_host(
                        sum, canonicalize_host(alpha[d * total_constraints + roots[k].constraint]));
                }
                root_alpha[u_idx * D + d] = sum;
            }
            ++u_idx;
            r = r_end;
        }
        if (u_idx != unique_root_count) {
            cleanup_all();
            return;
        }
    }

    // Build AoS lookup_alpha[groups * D * D] for LogUp group constraints.
    for (size_t g = 0; g < groups; ++g) {
        const size_t base_ci = root_count + g * D;
        for (size_t d = 0; d < D; ++d) {
            for (size_t j = 0; j < D; ++j) {
                lookup_alpha[(g * D + d) * D + j] =
                    canonicalize_host(alpha[d * total_constraints + base_ci + j]);
            }
        }
    }

    // Remap lookups[].emit_after to compacted node indices and index per node.
    for (size_t l = 0; l < lookup_count; ++l) {
        packed_lookups[l] = lookups[l];
        const uint32_t mapped = old_to_new[lookups[l].emit_after];
        if (mapped == QUOTIENT_NO_SLOT) {
            cleanup_all();
            return;
        }
        packed_lookups[l].emit_after = mapped;
        if (lk_len[mapped] == 0) {
            lk_start[mapped] = static_cast<uint32_t>(l);
        }
        ++lk_len[mapped];
    }
    if (lookup_arg_count > 0) {
        std::memcpy(packed_lookup_args, lookup_args, lookup_arg_count * sizeof(uint32_t));
    }

    // Pass 3: Backward prev1/prev2 forwarding + final liveness + slot frequencies.
    std::memset(live, 0, slot_count * sizeof(bool));
    auto clobbered_by_lookup = [&](size_t idx, uint32_t s) -> bool {
        const uint32_t beg = lk_start[idx];
        const uint32_t end = beg + lk_len[idx];
        for (uint32_t l = beg; l < end; ++l) {
            const QuotientLookup& lk = packed_lookups[l];
            if (!(lk.flags & QUOTIENT_LOOKUP_LAST) &&
                lk.state_slot != QUOTIENT_NO_SLOT &&
                s >= lk.state_slot && s < lk.state_slot + 2 * D) {
                return true;
            }
        }
        return false;
    };

    for (size_t ii = comp_count; ii > 0; --ii) {
        const size_t ci = ii - 1;
        const uint32_t beg = lk_start[ci];
        const uint32_t end = beg + lk_len[ci];
        for (uint32_t l = beg; l < end; ++l) {
            const QuotientLookup& lk = packed_lookups[l];
            live[lk.multiplicity] = true;
            ++slot_freq[lk.multiplicity];
            for (size_t k = 0; k < lk.arg_count; ++k) {
                const uint32_t s = packed_lookup_args[lk.arg_start + k];
                live[s] = true;
                ++slot_freq[s];
            }
        }

        const PackedIrNode& cur = comp[ci];
        bool need_store = false;
        if (cur.out != QUOTIENT_NO_SLOT) {
            need_store = live[cur.out];
            live[cur.out] = false;
            if (need_store) {
                ++slot_freq[cur.out];
            }
        }

        const uint32_t prev1_out = (ci >= 1) ? comp[ci - 1].out : QUOTIENT_NO_SLOT;
        const uint32_t prev2_out = (ci >= 2) ? comp[ci - 2].out : QUOTIENT_NO_SLOT;
        bool a_prev1 = false, a_prev2 = false;
        bool b_prev1 = false, b_prev2 = false;
        const bool a_const = (cur.op >= 6) && ((cur.const_mask & 1U) != 0);
        const bool b_const = (cur.op >= 6 && cur.op != 9) && ((cur.const_mask & 2U) != 0);

        if (cur.op >= 6 && !a_const) {
            if (prev1_out != QUOTIENT_NO_SLOT && cur.a == prev1_out &&
                !clobbered_by_lookup(ci - 1, cur.a)) {
                a_prev1 = true;
            } else if (prev2_out != QUOTIENT_NO_SLOT && cur.a == prev2_out &&
                       prev1_out != cur.a &&
                       !clobbered_by_lookup(ci - 1, cur.a) &&
                       !clobbered_by_lookup(ci - 2, cur.a)) {
                a_prev2 = true;
            } else {
                live[cur.a] = true;
                ++slot_freq[cur.a];
            }
        }
        if (cur.op >= 6 && cur.op != 9 && !b_const) {
            if (prev1_out != QUOTIENT_NO_SLOT && cur.b == prev1_out &&
                !clobbered_by_lookup(ci - 1, cur.b)) {
                b_prev1 = true;
            } else if (prev2_out != QUOTIENT_NO_SLOT && cur.b == prev2_out &&
                       prev1_out != cur.b &&
                       !clobbered_by_lookup(ci - 1, cur.b) &&
                       !clobbered_by_lookup(ci - 2, cur.b)) {
                b_prev2 = true;
            } else {
                live[cur.b] = true;
                ++slot_freq[cur.b];
            }
        }

        uint64_t w = static_cast<uint64_t>(cur.op & 0x0fU);
        if (cur.op == 1) {
            w |= static_cast<uint64_t>(cur.aux & 0x07U) << PACKED_AUX_SHIFT;
        }
        if (a_prev1) w |= PACKED_A_PREV1;
        if (b_prev1) w |= PACKED_B_PREV1;
        if (a_prev2) w |= PACKED_A_PREV2;
        if (b_prev2) w |= PACKED_B_PREV2;
        if (a_const) w |= PACKED_A_CONST;
        if (b_const) w |= PACKED_B_CONST;
        if (need_store) w |= PACKED_HAS_OUT;
        if (cur.flags & 1U) w |= PACKED_HAS_ROOT;
        if (cur.flags & 2U) w |= PACKED_HAS_LOOKUP;

        const uint32_t a_val =
            (cur.op == 0 || cur.op == 1 || cur.op == 2 ||
             (cur.op >= 6 && !a_prev1 && !a_prev2))
                ? cur.a : 0U;
        const uint32_t b_val =
            (cur.op >= 6 && cur.op != 9 && !b_prev1 && !b_prev2)
                ? cur.b : 0U;
        const uint32_t out_val = need_store ? cur.out : 0U;
        w |= static_cast<uint64_t>(a_val & 0xffffU) << PACKED_A_SHIFT;
        w |= static_cast<uint64_t>(b_val & 0xffffU) << PACKED_B_SHIFT;
        w |= static_cast<uint64_t>(out_val & 0xffffU) << PACKED_OUT_SHIFT;
        packed[ci] = w;
    }

    // Pass 4: Frequency-sorted live-slot compaction (pinning top PACKED_REG_SLOTS
    // hottest scalar slots to 0..PACKED_REG_SLOTS-1 while preserving contiguous
    // 2*D blocks for lookup state_slot).
    for (size_t l = 0; l < lookup_count; ++l) {
        const uint32_t s = packed_lookups[l].state_slot;
        if (s != QUOTIENT_NO_SLOT) {
            state_base[s] = true;
            for (size_t k = 0; k < 2 * D; ++k) {
                is_state_slot[s + k] = true;
            }
        }
    }
    bool state_overlap = false;
    for (size_t s = 0; s < slot_count && !state_overlap; ++s) {
        if (state_base[s]) {
            for (size_t k = 1; k < 2 * D && s + k < slot_count; ++k) {
                if (state_base[s + k]) {
                    state_overlap = true;
                    break;
                }
            }
        }
    }

    std::memset(new_slot, 0xff, slot_count * sizeof(uint16_t));
    size_t next_slot = 0;
    if (!state_overlap) {
        size_t non_state_count = 0;
        for (size_t s = 0; s < slot_count; ++s) {
            if (!is_state_slot[s] && slot_freq[s] > 0) {
                order[non_state_count++] = static_cast<uint32_t>(s);
            }
        }
        std::sort(order, order + non_state_count, [&](uint32_t lhs, uint32_t rhs) {
            if (slot_freq[lhs] != slot_freq[rhs]) {
                return slot_freq[lhs] > slot_freq[rhs];
            }
            return lhs < rhs;
        });
        for (size_t k = 0; k < non_state_count; ++k) {
            new_slot[order[k]] = static_cast<uint16_t>(next_slot++);
        }
        size_t state_slot_count = 0;
        for (size_t s = 0; s < slot_count; ++s) {
            if (state_base[s]) {
                state_slot_count += 2 * D;
            }
        }
        // When a packed program uses memory slots (`effective_slot_count > PACKED_REG_SLOTS`),
        // place all lookup state blocks at >= PACKED_REG_SLOTS so outlined lookup evaluation
        // never mutates scalar register slots r0..r7.
        if (state_slot_count > 0 &&
            next_slot + state_slot_count > PACKED_REG_SLOTS &&
            next_slot < PACKED_REG_SLOTS) {
            next_slot = PACKED_REG_SLOTS;
        }
        if (next_slot + state_slot_count >= 0xffffU) {
            cleanup_all();
            return;
        }
        for (size_t s = 0; s < slot_count; ++s) {
            if (state_base[s]) {
                for (size_t k = 0; k < 2 * D; ++k) {
                    new_slot[s + k] = static_cast<uint16_t>(next_slot + k);
                }
                next_slot += 2 * D;
            }
        }
    } else {
        size_t max_used = 0;
        bool any_used = false;
        bool reg_state_slot = false;
        for (size_t s = 0; s < slot_count; ++s) {
            if (state_base[s] && s < PACKED_REG_SLOTS) {
                reg_state_slot = true;
            }
            if (slot_freq[s] > 0 || is_state_slot[s]) {
                new_slot[s] = static_cast<uint16_t>(s);
                max_used = s;
                any_used = true;
            }
        }
        next_slot = any_used ? max_used + 1 : 0;
        if (next_slot > PACKED_REG_SLOTS && reg_state_slot) {
            cleanup_all();
            return;
        }
    }

    // Remap all slot operands in packed_nodes, packed_lookups, packed_lookup_args.
    for (size_t ci = 0; ci < comp_count; ++ci) {
        uint64_t w = packed[ci];
        const uint32_t op = static_cast<uint32_t>(w & PACKED_OP_MASK);
        if (op >= 6 && (w & (PACKED_A_PREV1 | PACKED_A_PREV2 | PACKED_A_CONST)) == 0) {
            const uint32_t old_a = static_cast<uint32_t>((w >> PACKED_A_SHIFT) & 0xffffU);
            const uint16_t mapped = new_slot[old_a];
            if (mapped == 0xffffU) {
                cleanup_all();
                return;
            }
            w = (w & ~(0xffffULL << PACKED_A_SHIFT)) |
                (static_cast<uint64_t>(mapped) << PACKED_A_SHIFT);
        }
        if (op >= 6 && op != 9 &&
            (w & (PACKED_B_PREV1 | PACKED_B_PREV2 | PACKED_B_CONST)) == 0) {
            const uint32_t old_b = static_cast<uint32_t>((w >> PACKED_B_SHIFT) & 0xffffU);
            const uint16_t mapped = new_slot[old_b];
            if (mapped == 0xffffU) {
                cleanup_all();
                return;
            }
            w = (w & ~(0xffffULL << PACKED_B_SHIFT)) |
                (static_cast<uint64_t>(mapped) << PACKED_B_SHIFT);
        }
        if (w & PACKED_HAS_OUT) {
            const uint32_t old_out = static_cast<uint32_t>((w >> PACKED_OUT_SHIFT) & 0xffffU);
            const uint16_t mapped = new_slot[old_out];
            if (mapped == 0xffffU) {
                cleanup_all();
                return;
            }
            w = (w & ~(0xffffULL << PACKED_OUT_SHIFT)) |
                (static_cast<uint64_t>(mapped) << PACKED_OUT_SHIFT);
        }
        packed[ci] = w;
    }
    for (size_t l = 0; l < lookup_count; ++l) {
        const uint16_t mapped_mult = new_slot[packed_lookups[l].multiplicity];
        if (mapped_mult == 0xffffU) {
            cleanup_all();
            return;
        }
        packed_lookups[l].multiplicity = mapped_mult;
        if (packed_lookups[l].state_slot != QUOTIENT_NO_SLOT) {
            const uint16_t mapped_state = new_slot[packed_lookups[l].state_slot];
            if (mapped_state == 0xffffU) {
                cleanup_all();
                return;
            }
            packed_lookups[l].state_slot = mapped_state;
        }
        for (size_t k = 0; k < packed_lookups[l].arg_count; ++k) {
            const size_t idx = static_cast<size_t>(packed_lookups[l].arg_start) + k;
            const uint16_t mapped = new_slot[lookup_args[idx]];
            if (mapped == 0xffffU) {
                cleanup_all();
                return;
            }
            packed_lookup_args[idx] = mapped;
        }
    }

    cleanup_temps();

    out->packed = true;
    out->packed_nodes = packed;
    out->packed_node_count = comp_count;
    out->const_pool = pool;
    out->const_count = const_count;
    out->root_alpha = root_alpha;
    out->unique_root_count = unique_root_count;
    out->lookup_alpha = lookup_alpha;
    out->lookup_alpha_count = lookup_alpha_count;
    out->packed_lookups = packed_lookups;
    out->packed_lookup_count = lookup_count;
    out->packed_lookup_args = packed_lookup_args;
    out->packed_lookup_arg_count = lookup_arg_count;
    out->effective_slot_count = next_slot;
}

template <bool HasMem>
__device__ __forceinline__ uint64_t load_packed_slot(
    uint32_t slot,
    uint64_t r0, uint64_t r1, uint64_t r2, uint64_t r3,
    uint64_t r4, uint64_t r5, uint64_t r6, uint64_t r7,
    const uint64_t* __restrict__ values, uint32_t tile, uint32_t lane) {
    if constexpr (HasMem) {
        if (slot >= static_cast<uint32_t>(PACKED_REG_SLOTS)) {
            return values[(slot - static_cast<uint32_t>(PACKED_REG_SLOTS)) * tile + lane];
        }
    }
    switch (slot) {
        case 0: return r0;
        case 1: return r1;
        case 2: return r2;
        case 3: return r3;
        case 4: return r4;
        case 5: return r5;
        case 6: return r6;
        default: return r7;
    }
}

template <bool HasMem>
__device__ __forceinline__ void store_packed_slot(
    uint32_t slot, uint64_t v,
    uint64_t& r0, uint64_t& r1, uint64_t& r2, uint64_t& r3,
    uint64_t& r4, uint64_t& r5, uint64_t& r6, uint64_t& r7,
    uint64_t* __restrict__ values, uint32_t tile, uint32_t lane) {
    if constexpr (HasMem) {
        if (slot >= static_cast<uint32_t>(PACKED_REG_SLOTS)) {
            values[(slot - static_cast<uint32_t>(PACKED_REG_SLOTS)) * tile + lane] = v;
            return;
        }
    }
    switch (slot) {
        case 0: r0 = v; break;
        case 1: r1 = v; break;
        case 2: r2 = v; break;
        case 3: r3 = v; break;
        case 4: r4 = v; break;
        case 5: r5 = v; break;
        case 6: r6 = v; break;
        default: r7 = v; break;
    }
}

template <typename Ext, bool HasMem>
__device__ __forceinline__ Ext load_packed_ext_slot(
    uint32_t base_slot,
    uint64_t r0, uint64_t r1, uint64_t r2, uint64_t r3,
    uint64_t r4, uint64_t r5, uint64_t r6, uint64_t r7,
    const uint64_t* __restrict__ values, uint32_t tile, uint32_t lane) {
    const uint64_t c0 = load_packed_slot<HasMem>(
        base_slot, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
    const uint64_t c1 = load_packed_slot<HasMem>(
        base_slot + 1, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
    if constexpr (ExtOps<Ext>::D == 2) {
        return {c0, c1};
    } else if constexpr (ExtOps<Ext>::D == 3) {
        const uint64_t c2 = load_packed_slot<HasMem>(
            base_slot + 2, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
        return {c0, c1, c2};
    } else {
        const uint64_t c2 = load_packed_slot<HasMem>(
            base_slot + 2, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
        const uint64_t c3 = load_packed_slot<HasMem>(
            base_slot + 3, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
        const uint64_t c4 = load_packed_slot<HasMem>(
            base_slot + 4, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
        return {c0, c1, c2, c3, c4};
    }
}

template <typename Ext, bool HasMem>
__device__ __forceinline__ void store_packed_ext_slot(
    uint32_t base_slot, Ext v,
    uint64_t& r0, uint64_t& r1, uint64_t& r2, uint64_t& r3,
    uint64_t& r4, uint64_t& r5, uint64_t& r6, uint64_t& r7,
    uint64_t* __restrict__ values, uint32_t tile, uint32_t lane) {
    store_packed_slot<HasMem>(
        base_slot, v.c0, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
    store_packed_slot<HasMem>(
        base_slot + 1, v.c1, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
    if constexpr (ExtOps<Ext>::D == 3) {
        store_packed_slot<HasMem>(
            base_slot + 2, v.c2, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
    } else if constexpr (ExtOps<Ext>::D == 5) {
        store_packed_slot<HasMem>(
            base_slot + 2, v.c2, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
        store_packed_slot<HasMem>(
            base_slot + 3, v.c3, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
        store_packed_slot<HasMem>(
            base_slot + 4, v.c4, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
    }
}

template <typename Ext>
struct PackedLookupMemResult {
    typename ExtOps<Ext>::Acc160Type acc;
    uint32_t next_lookup;
};

template <typename Ext>
__device__ __noinline__ PackedLookupMemResult<Ext> eval_packed_lookups_mem_t(
    typename ExtOps<Ext>::Acc160Type acc,
    uint32_t next_lookup,
    uint32_t i,
    uint64_t r0, uint64_t r1, uint64_t r2, uint64_t r3,
    uint64_t r4, uint64_t r5, uint64_t r6, uint64_t r7,
    uint64_t* __restrict__ values, uint32_t tile, uint32_t lane,
    const QuotientLookup* __restrict__ lookups, uint32_t lookup_count,
    const uint32_t* __restrict__ lookup_args, uint32_t groups,
    const uint64_t* __restrict__ publics,
    const uint64_t* __restrict__ s2_cur_ptr,
    const uint64_t* __restrict__ s2_next_ptr,
    size_t s2_col_step,
    const uint64_t* __restrict__ delta,
    uint64_t sel_last,
    const uint64_t* __restrict__ lookup_alpha,
    uint64_t ext_w) {
    using Ops = ExtOps<Ext>;
    const Ext beta = Ops::canonical_load(publics);
    const Ext gamma = Ops::canonical_load(publics + Ops::D);
    Ext reg_p = Ops::zero();
    Ext reg_r = Ops::zero();
    do {
        const QuotientLookup l = lookups[next_lookup++];
        Ext f = Ops::zero();
        for (uint32_t k = l.arg_count; k > 0; --k) {
            const uint32_t slot = __ldg(lookup_args + static_cast<size_t>(l.arg_start) + (k - 1));
            const uint64_t arg_v = load_packed_slot<true>(
                slot, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
            f = Ops::canonical_add_base(
                canonical_mul_ext_lookup(f, gamma, ext_w), arg_v);
        }
        const Ext msg = Ops::canonical_add_ext(f, beta);
        const uint64_t mult = load_packed_slot<true>(
            l.multiplicity, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
        Ext p;
        Ext r;
        if (l.flags & QUOTIENT_LOOKUP_FIRST) {
            p = msg;
            r = Ops::from_base(mult);
        } else {
            if (l.state_slot == QUOTIENT_NO_SLOT) {
                p = reg_p;
                r = reg_r;
            } else {
                // `pack_quotient_nodes` guarantees state_slot >= PACKED_REG_SLOTS for HasMem.
                const size_t base = static_cast<size_t>(l.state_slot) - PACKED_REG_SLOTS;
                p = Ops::load_slot(values, base, tile, lane);
                r = Ops::load_slot(values, base + Ops::D, tile, lane);
            }
            r = Ops::canonical_fmadd_base(
                canonical_mul_ext_lookup(r, msg, ext_w), p, mult);
            p = canonical_mul_ext_lookup(p, msg, ext_w);
        }
        if (l.flags & QUOTIENT_LOOKUP_LAST) {
            const uint32_t g = l.group;
            const Ext source = qm_canonical_load_ext<Ext>(
                s2_cur_ptr, static_cast<size_t>(g) * Ops::D, s2_col_step);
            Ext target;
            if (g + 1 < groups) {
                target = qm_canonical_load_ext<Ext>(
                    s2_cur_ptr, static_cast<size_t>(g + 1) * Ops::D, s2_col_step);
            } else {
                const Ext injection = Ops::canonical_scale(
                    Ops::canonical_load(delta), sel_last);
                target = Ops::canonical_add_ext(
                    qm_canonical_load_ext<Ext>(s2_next_ptr, 0, s2_col_step), injection);
            }
            const Ext c = Ops::canonical_sub_ext(
                canonical_mul_ext_lookup(
                    p, Ops::canonical_sub_ext(target, source), ext_w),
                r);
            Ops::acc160_madd_ext_aos(
                acc, c, lookup_alpha + static_cast<size_t>(g) * Ops::D * Ops::D);
        } else if (l.state_slot == QUOTIENT_NO_SLOT) {
            reg_p = p;
            reg_r = r;
        } else {
            const size_t base = static_cast<size_t>(l.state_slot) - PACKED_REG_SLOTS;
            Ops::store_slot(values, base, tile, lane, p);
            Ops::store_slot(values, base + Ops::D, tile, lane, r);
        }
    } while (next_lookup < lookup_count && __ldg(&lookups[next_lookup].emit_after) == i);
    return {acc, next_lookup};
}

template <typename Ext>
struct PackedLookupRegResult {
    typename ExtOps<Ext>::Acc160Type acc;
    uint64_t r0, r1, r2, r3, r4, r5, r6, r7;
    uint32_t next_lookup;
};

template <typename Ext>
__device__ __noinline__ PackedLookupRegResult<Ext> eval_packed_lookups_reg_t(
    typename ExtOps<Ext>::Acc160Type acc,
    uint32_t next_lookup,
    uint32_t i,
    uint64_t r0, uint64_t r1, uint64_t r2, uint64_t r3,
    uint64_t r4, uint64_t r5, uint64_t r6, uint64_t r7,
    const QuotientLookup* __restrict__ lookups, uint32_t lookup_count,
    const uint32_t* __restrict__ lookup_args, uint32_t groups,
    const uint64_t* __restrict__ publics,
    const uint64_t* __restrict__ s2_cur_ptr,
    const uint64_t* __restrict__ s2_next_ptr,
    size_t s2_col_step,
    const uint64_t* __restrict__ delta,
    uint64_t sel_last,
    const uint64_t* __restrict__ lookup_alpha,
    uint64_t ext_w) {
    using Ops = ExtOps<Ext>;
    const Ext beta = Ops::canonical_load(publics);
    const Ext gamma = Ops::canonical_load(publics + Ops::D);
    Ext reg_p = Ops::zero();
    Ext reg_r = Ops::zero();
    do {
        const QuotientLookup l = lookups[next_lookup++];
        Ext f = Ops::zero();
        for (uint32_t k = l.arg_count; k > 0; --k) {
            const uint32_t slot = __ldg(lookup_args + static_cast<size_t>(l.arg_start) + (k - 1));
            const uint64_t arg_v = load_packed_slot<false>(
                slot, r0, r1, r2, r3, r4, r5, r6, r7, nullptr, 0, 0);
            f = Ops::canonical_add_base(
                canonical_mul_ext_lookup(f, gamma, ext_w), arg_v);
        }
        const Ext msg = Ops::canonical_add_ext(f, beta);
        const uint64_t mult = load_packed_slot<false>(
            l.multiplicity, r0, r1, r2, r3, r4, r5, r6, r7, nullptr, 0, 0);
        Ext p;
        Ext r;
        if (l.flags & QUOTIENT_LOOKUP_FIRST) {
            p = msg;
            r = Ops::from_base(mult);
        } else {
            if (l.state_slot == QUOTIENT_NO_SLOT) {
                p = reg_p;
                r = reg_r;
            } else {
                p = load_packed_ext_slot<Ext, false>(
                    l.state_slot, r0, r1, r2, r3, r4, r5, r6, r7, nullptr, 0, 0);
                r = load_packed_ext_slot<Ext, false>(
                    l.state_slot + Ops::D, r0, r1, r2, r3, r4, r5, r6, r7, nullptr, 0, 0);
            }
            r = Ops::canonical_fmadd_base(
                canonical_mul_ext_lookup(r, msg, ext_w), p, mult);
            p = canonical_mul_ext_lookup(p, msg, ext_w);
        }
        if (l.flags & QUOTIENT_LOOKUP_LAST) {
            const uint32_t g = l.group;
            const Ext source = qm_canonical_load_ext<Ext>(
                s2_cur_ptr, static_cast<size_t>(g) * Ops::D, s2_col_step);
            Ext target;
            if (g + 1 < groups) {
                target = qm_canonical_load_ext<Ext>(
                    s2_cur_ptr, static_cast<size_t>(g + 1) * Ops::D, s2_col_step);
            } else {
                const Ext injection = Ops::canonical_scale(
                    Ops::canonical_load(delta), sel_last);
                target = Ops::canonical_add_ext(
                    qm_canonical_load_ext<Ext>(s2_next_ptr, 0, s2_col_step), injection);
            }
            const Ext c = Ops::canonical_sub_ext(
                canonical_mul_ext_lookup(
                    p, Ops::canonical_sub_ext(target, source), ext_w),
                r);
            Ops::acc160_madd_ext_aos(
                acc, c, lookup_alpha + static_cast<size_t>(g) * Ops::D * Ops::D);
        } else if (l.state_slot == QUOTIENT_NO_SLOT) {
            reg_p = p;
            reg_r = r;
        } else {
            store_packed_ext_slot<Ext, false>(
                l.state_slot, p, r0, r1, r2, r3, r4, r5, r6, r7, nullptr, 0, 0);
            store_packed_ext_slot<Ext, false>(
                l.state_slot + Ops::D, r, r0, r1, r2, r3, r4, r5, r6, r7, nullptr, 0, 0);
        }
    } while (next_lookup < lookup_count && __ldg(&lookups[next_lookup].emit_after) == i);
    return {acc, r0, r1, r2, r3, r4, r5, r6, r7, next_lookup};
}

template <typename Ext, bool UseGlobal, bool HasMem>
__global__ void evaluate_quotient_packed_t(
    uint64_t* __restrict__ output,
    const uint64_t* __restrict__ packed_nodes, size_t node_count,
    const uint64_t* __restrict__ const_pool, size_t mem_slots,
    const uint64_t* __restrict__ root_alpha,
    const uint64_t* __restrict__ lookup_alpha,
    const QuotientLookup* __restrict__ lookups, size_t lookup_count,
    const uint32_t* __restrict__ lookup_args, size_t group_size,
    QuotientMatrix preprocessed, QuotientMatrix main, QuotientMatrix stage2,
    const uint64_t* __restrict__ publics,
    const uint64_t* __restrict__ selectors,
    const uint64_t* __restrict__ delta,
    uint64_t ext_w, size_t quotient_size, size_t next_step,
    uint64_t* __restrict__ global_scratch, size_t work_start, size_t work_count,
    bool storage_order,
    const uint64_t* __restrict__ delta_rows = nullptr,
    bool logup_use_first = false) {
    using Ops = ExtOps<Ext>;
    extern __shared__ uint64_t shared_values[];
    const uint32_t lane = threadIdx.x, tile = blockDim.x;
    uint64_t* __restrict__ values;
    if constexpr (!HasMem) {
        values = nullptr;
    } else if constexpr (UseGlobal) {
        values = global_scratch + static_cast<size_t>(blockIdx.x) * mem_slots * tile;
    } else {
        values = shared_values;
    }
    const unsigned int log_size = static_cast<unsigned int>(__ffsll(quotient_size) - 1);
    const uint32_t node_count_u32 = static_cast<uint32_t>(node_count);
    const uint32_t lookup_count_u32 = static_cast<uint32_t>(lookup_count);
    const uint32_t groups_u32 = static_cast<uint32_t>(
        lookup_count == 0 ? 1 : (lookup_count + group_size - 1) / group_size);

    for (size_t work_row = static_cast<size_t>(blockIdx.x) * tile + lane;
         work_row < work_count; work_row += static_cast<size_t>(gridDim.x) * tile) {
        const size_t work_index = work_start + work_row;
        const size_t row = storage_order ? reverse_low_bits(work_index, log_size) : work_index;
        const size_t sr = storage_order ? work_index : reverse_low_bits(row, log_size);
        const size_t nr = reverse_low_bits((row + next_step) & (quotient_size - 1), log_size);

        const size_t prep_cur_r = preprocessed.staged
            ? work_row * (preprocessed.staged_next ? 2 : 1) : sr;
        const size_t prep_next_r = preprocessed.staged ? prep_cur_r + 1 : nr;
        const size_t main_cur_r = main.staged
            ? work_row * (main.staged_next ? 2 : 1) : sr;
        const size_t main_next_r = main.staged ? main_cur_r + 1 : nr;
        const size_t s2_cur_r = stage2.staged
            ? work_row * (stage2.staged_next ? 2 : 1) : sr;
        const size_t s2_next_r = stage2.staged ? s2_cur_r + 1 : nr;

        const size_t prep_col_step = preprocessed.col_stride ? preprocessed.col_stride : 1U;
        const size_t main_col_step = main.col_stride ? main.col_stride : 1U;
        const size_t s2_col_step = stage2.col_stride ? stage2.col_stride : 1U;
        const uint64_t* const prep_cur_ptr =
            preprocessed.values
                ? (preprocessed.col_stride ? (preprocessed.values + prep_cur_r)
                                           : (preprocessed.values + prep_cur_r * preprocessed.width))
                : nullptr;
        const uint64_t* const prep_next_ptr =
            preprocessed.values
                ? (preprocessed.col_stride ? (preprocessed.values + prep_next_r)
                                           : (preprocessed.values + prep_next_r * preprocessed.width))
                : nullptr;
        const uint64_t* const main_cur_ptr =
            main.col_stride ? (main.values + main_cur_r) : (main.values + main_cur_r * main.width);
        const uint64_t* const main_next_ptr =
            main.col_stride ? (main.values + main_next_r) : (main.values + main_next_r * main.width);
        const uint64_t* const s2_cur_ptr =
            stage2.col_stride ? (stage2.values + s2_cur_r) : (stage2.values + s2_cur_r * stage2.width);
        const uint64_t* const s2_next_ptr =
            stage2.col_stride ? (stage2.values + s2_next_r) : (stage2.values + s2_next_r * stage2.width);

        // When storage_order is true, selectors are stored bit-reversed so
        // selectors[k * quotient_size + work_index] is coalesced across the warp.
        const size_t sel_idx = storage_order ? sr : row;
        const uint64_t sel_first = __ldg(selectors + sel_idx);
        const uint64_t sel_last  = __ldg(selectors + quotient_size + sel_idx);
        const uint64_t sel_trans = __ldg(selectors + 2 * quotient_size + sel_idx);
        const uint64_t* const row_delta =
            delta_rows ? (delta_rows + Ops::D * sr) : delta;
        const uint64_t logup_sel = logup_use_first ? sel_first : sel_last;

        typename Ops::Acc160Type acc = Ops::acc160_zero();
        uint32_t next_root = 0;
        uint32_t next_lookup = 0;
        uint64_t prev1 = 0;
        uint64_t prev2 = 0;
        uint64_t r0 = 0, r1 = 0, r2 = 0, r3 = 0;
        uint64_t r4 = 0, r5 = 0, r6 = 0, r7 = 0;

        for (uint32_t i = 0; i < node_count_u32; ++i) {
            const uint64_t word = __ldg(packed_nodes + i);
            const uint32_t op = static_cast<uint32_t>(word & PACKED_OP_MASK);
            const uint32_t arg_a = static_cast<uint32_t>((word >> PACKED_A_SHIFT) & 0xffffU);
            uint64_t v = 0;
            if (op >= 6) {
                uint64_t a;
                if (word & (PACKED_A_PREV1 | PACKED_A_PREV2 | PACKED_A_CONST)) {
                    if (word & PACKED_A_PREV1) {
                        a = prev1;
                    } else if (word & PACKED_A_PREV2) {
                        a = prev2;
                    } else {
                        a = __ldg(const_pool + arg_a);
                    }
                } else {
                    a = load_packed_slot<HasMem>(
                        arg_a, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
                }
                if (op == 9) {
                    v = canonical_neg(a);
                } else {
                    const uint32_t arg_b = static_cast<uint32_t>((word >> PACKED_B_SHIFT) & 0xffffU);
                    uint64_t b;
                    if (word & (PACKED_B_PREV1 | PACKED_B_PREV2 | PACKED_B_CONST)) {
                        if (word & PACKED_B_PREV1) {
                            b = prev1;
                        } else if (word & PACKED_B_PREV2) {
                            b = prev2;
                        } else {
                            b = __ldg(const_pool + arg_b);
                        }
                    } else {
                        b = load_packed_slot<HasMem>(
                            arg_b, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
                    }
                    if (op == 8) {
                        v = canonical_mul(a, b);
                    } else if (op == 6) {
                        v = canonical_add(a, b);
                    } else {
                        v = canonical_sub(a, b);
                    }
                }
            } else {
                switch (op) {
                    case 0: v = __ldg(const_pool + arg_a); break;
                    case 1: {
                        const uint32_t aux = static_cast<uint32_t>((word >> PACKED_AUX_SHIFT) & PACKED_AUX_MASK);
                        const uint64_t* ptr = nullptr;
                        size_t cstep = 1U;
                        switch (aux) {
                            case 0: ptr = prep_cur_ptr; cstep = prep_col_step; break;
                            case 1: ptr = prep_next_ptr; cstep = prep_col_step; break;
                            case 2: ptr = main_cur_ptr; cstep = main_col_step; break;
                            case 3: ptr = main_next_ptr; cstep = main_col_step; break;
                            case 4: ptr = s2_cur_ptr; cstep = s2_col_step; break;
                            default: ptr = s2_next_ptr; cstep = s2_col_step; break;
                        }
                        v = canonicalize(__ldg(ptr + static_cast<size_t>(arg_a) * cstep));
                        break;
                    }
                    case 2: v = canonicalize(__ldg(publics + arg_a)); break;
                    case 3: v = sel_first; break;
                    case 4: v = sel_last; break;
                    case 5: v = sel_trans; break;
                }
            }
            prev2 = prev1;
            prev1 = v;
            if (word & PACKED_HAS_OUT) {
                const uint32_t out_slot = static_cast<uint32_t>(word >> PACKED_OUT_SHIFT);
                store_packed_slot<HasMem>(
                    out_slot, v, r0, r1, r2, r3, r4, r5, r6, r7, values, tile, lane);
            }
            if (word & (PACKED_HAS_ROOT | PACKED_HAS_LOOKUP)) {
                if (word & PACKED_HAS_ROOT) {
                    Ops::acc160_madd_base_aos(
                        acc, v, root_alpha + static_cast<size_t>(next_root) * Ops::D);
                    ++next_root;
                }
                if (word & PACKED_HAS_LOOKUP) {
                    if constexpr (HasMem) {
                        const auto res = eval_packed_lookups_mem_t<Ext>(
                            acc, next_lookup, i,
                            r0, r1, r2, r3, r4, r5, r6, r7,
                            values, tile, lane,
                            lookups, lookup_count_u32, lookup_args, groups_u32,
                            publics, s2_cur_ptr, s2_next_ptr, s2_col_step, row_delta, logup_sel,
                            lookup_alpha, ext_w);
                        acc = res.acc;
                        next_lookup = res.next_lookup;
                    } else {
                        const auto res = eval_packed_lookups_reg_t<Ext>(
                            acc, next_lookup, i,
                            r0, r1, r2, r3, r4, r5, r6, r7,
                            lookups, lookup_count_u32, lookup_args, groups_u32,
                            publics, s2_cur_ptr, s2_next_ptr, s2_col_step, row_delta, logup_sel,
                            lookup_alpha, ext_w);
                        acc = res.acc;
                        r0 = res.r0; r1 = res.r1; r2 = res.r2; r3 = res.r3;
                        r4 = res.r4; r5 = res.r5; r6 = res.r6; r7 = res.r7;
                        next_lookup = res.next_lookup;
                    }
                }
            }
        }
        if (lookup_count_u32 == 0) {
            const Ext injection = Ops::canonical_scale(
                Ops::canonical_load(row_delta), logup_sel);
            const Ext c = Ops::canonical_add_ext(
                Ops::canonical_sub_ext(
                    qm_canonical_load_ext<Ext>(s2_next_ptr, 0, s2_col_step),
                    qm_canonical_load_ext<Ext>(s2_cur_ptr, 0, s2_col_step)),
                injection);
            Ops::acc160_madd_ext_aos(acc, c, lookup_alpha);
        }
        const uint64_t inv = __ldg(selectors + 3 * quotient_size + sel_idx);
        Ops::store(output + Ops::D * row, Ops::canonical_scale(Ops::acc160_reduce_ext(acc), inv));
    }
}

template <typename Ext, bool UseGlobal>
__global__ void evaluate_quotient_t(
    uint64_t* __restrict__ output, const ConstraintNode* __restrict__ nodes,
    size_t node_count, size_t slot_count,
    const QuotientRoot* __restrict__ roots, size_t root_count,
    const QuotientLookup* __restrict__ lookups, size_t lookup_count,
    const uint32_t* __restrict__ lookup_args, size_t group_size,
    QuotientMatrix preprocessed, QuotientMatrix main, QuotientMatrix stage2,
    const uint64_t* __restrict__ publics,
    const uint64_t* __restrict__ selectors,
    const uint64_t* __restrict__ alpha,
    const uint64_t* __restrict__ delta,
    uint64_t ext_w, size_t quotient_size, size_t next_step,
    uint64_t* __restrict__ global_scratch, size_t work_start, size_t work_count,
    bool storage_order,
    const uint64_t* __restrict__ delta_rows = nullptr,
    bool logup_use_first = false) {
    using Ops = ExtOps<Ext>;
    extern __shared__ uint64_t shared_values[];
    const size_t lane = threadIdx.x, tile = blockDim.x;
    uint64_t* __restrict__ values;
    if constexpr (UseGlobal) {
        values = global_scratch + static_cast<size_t>(blockIdx.x) * slot_count * tile;
    } else {
        values = shared_values;
    }
    const unsigned int log_size = static_cast<unsigned int>(__ffsll(quotient_size) - 1);
    const size_t groups = lookup_count == 0 ? 1 : (lookup_count + group_size - 1) / group_size;
    const size_t total_constraints = root_count + groups * Ops::D;
    const Ext beta = lookup_count > 0 ? Ops::canonical_load(publics) : Ops::zero();
    const Ext gamma = lookup_count > 0 ? Ops::canonical_load(publics + Ops::D) : Ops::zero();
    const Ext const_delta_val = Ops::canonical_load(delta);
    for (size_t work_row = static_cast<size_t>(blockIdx.x) * tile + lane;
         work_row < work_count; work_row += static_cast<size_t>(gridDim.x) * tile) {
        const size_t work_index = work_start + work_row;
        const size_t row = storage_order ? reverse_low_bits(work_index, log_size) : work_index;
        const size_t sr = storage_order ? work_index : reverse_low_bits(row, log_size);
        const size_t nr = reverse_low_bits((row + next_step) & (quotient_size - 1), log_size);

        const size_t prep_cur_r = preprocessed.staged
            ? work_row * (preprocessed.staged_next ? 2 : 1) : sr;
        const size_t prep_next_r = preprocessed.staged ? prep_cur_r + 1 : nr;
        const size_t main_cur_r = main.staged
            ? work_row * (main.staged_next ? 2 : 1) : sr;
        const size_t main_next_r = main.staged ? main_cur_r + 1 : nr;
        const size_t s2_cur_r = stage2.staged
            ? work_row * (stage2.staged_next ? 2 : 1) : sr;
        const size_t s2_next_r = stage2.staged ? s2_cur_r + 1 : nr;
        const size_t prep_col_step = preprocessed.col_stride ? preprocessed.col_stride : 1U;
        const size_t main_col_step = main.col_stride ? main.col_stride : 1U;
        const size_t s2_col_step = stage2.col_stride ? stage2.col_stride : 1U;
        const uint64_t* const prep_cur_ptr =
            preprocessed.values
                ? (preprocessed.col_stride ? (preprocessed.values + prep_cur_r)
                                           : (preprocessed.values + prep_cur_r * preprocessed.width))
                : nullptr;
        const uint64_t* const prep_next_ptr =
            preprocessed.values
                ? (preprocessed.col_stride ? (preprocessed.values + prep_next_r)
                                           : (preprocessed.values + prep_next_r * preprocessed.width))
                : nullptr;
        const uint64_t* const main_cur_ptr =
            main.col_stride ? (main.values + main_cur_r) : (main.values + main_cur_r * main.width);
        const uint64_t* const main_next_ptr =
            main.col_stride ? (main.values + main_next_r) : (main.values + main_next_r * main.width);
        const uint64_t* const s2_cur_ptr =
            stage2.col_stride ? (stage2.values + s2_cur_r) : (stage2.values + s2_cur_r * stage2.width);
        const uint64_t* const s2_next_ptr =
            stage2.col_stride ? (stage2.values + s2_next_r) : (stage2.values + s2_next_r * stage2.width);

        const size_t sel_idx = storage_order ? sr : row;
        const uint64_t sel_first = __ldg(selectors + sel_idx);
        const uint64_t sel_last  = __ldg(selectors + quotient_size + sel_idx);
        const uint64_t sel_trans = __ldg(selectors + 2 * quotient_size + sel_idx);
        const Ext delta_val = delta_rows
            ? Ops::canonical_load(delta_rows + Ops::D * sr)
            : const_delta_val;
        const uint64_t logup_sel = logup_use_first ? sel_first : sel_last;

        Ext acc = Ops::zero();
        size_t next_root = 0;
        size_t next_lookup = 0;
        uint32_t next_root_node = root_count > 0 ? __ldg(&roots[0].node) : 0xffffffffU;
        uint32_t next_lookup_node = lookup_count > 0 ? __ldg(&lookups[0].emit_after) : 0xffffffffU;
        for (size_t i = 0; i < node_count; ++i) {
            const ConstraintNode n = nodes[i];
            uint64_t v = 0;
            if (n.op >= 6) {
                const uint64_t a = values[static_cast<size_t>(n.a) * tile + lane];
                if (n.op == 9) {
                    v = canonical_neg(a);
                } else {
                    const uint64_t b = values[static_cast<size_t>(n.b) * tile + lane];
                    if (n.op == 8) v = canonical_mul(a, b);
                    else if (n.op == 6) v = canonical_add(a, b);
                    else v = canonical_sub(a, b);
                }
            } else {
                switch (n.op) {
                    case 0: v = canonicalize(n.value); break;
                    case 1: {
                        const uint64_t* ptr = nullptr;
                        size_t cstep = 1U;
                        switch (n.aux) {
                            case 0: ptr = prep_cur_ptr; cstep = prep_col_step; break;
                            case 1: ptr = prep_next_ptr; cstep = prep_col_step; break;
                            case 2: ptr = main_cur_ptr; cstep = main_col_step; break;
                            case 3: ptr = main_next_ptr; cstep = main_col_step; break;
                            case 4: ptr = s2_cur_ptr; cstep = s2_col_step; break;
                            default: ptr = s2_next_ptr; cstep = s2_col_step; break;
                        }
                        v = canonicalize(__ldg(ptr + static_cast<size_t>(n.a) * cstep));
                        break;
                    }
                    case 2: v = canonicalize(__ldg(publics + n.a)); break;
                    case 3: v = sel_first; break;
                    case 4: v = sel_last; break;
                    case 5: v = sel_trans; break;
                }
            }
            if (n.out != QUOTIENT_NO_SLOT) {
                values[static_cast<size_t>(n.out) * tile + lane] = v;
            }
            if (i == next_root_node) {
                do {
                    Ops::canonical_accumulate_base_root(
                        acc, v, alpha, total_constraints, __ldg(&roots[next_root].constraint));
                    ++next_root;
                } while (next_root < root_count && __ldg(&roots[next_root].node) == i);
                next_root_node = next_root < root_count ? __ldg(&roots[next_root].node) : 0xffffffffU;
            }
            if (i == next_lookup_node) {
                Ext reg_p = Ops::zero();
                Ext reg_r = Ops::zero();
                do {
                    const QuotientLookup l = lookups[next_lookup++];
                    Ext f = Ops::zero();
                    for (size_t k = l.arg_count; k > 0; --k) {
                        const uint32_t slot = __ldg(lookup_args + static_cast<size_t>(l.arg_start) + (k - 1));
                        f = Ops::canonical_add_base(
                            Ops::canonical_mul_ext(f, gamma, ext_w),
                            values[static_cast<size_t>(slot) * tile + lane]);
                    }
                    const Ext msg = Ops::canonical_add_ext(f, beta);
                    const uint64_t mult = values[static_cast<size_t>(l.multiplicity) * tile + lane];
                    Ext p;
                    Ext r;
                    if (l.flags & QUOTIENT_LOOKUP_FIRST) {
                        p = msg;
                        r = Ops::from_base(mult);
                    } else {
                        if (l.state_slot == QUOTIENT_NO_SLOT) {
                            p = reg_p;
                            r = reg_r;
                        } else {
                            p = Ops::load_slot(values, l.state_slot, tile, lane);
                            r = Ops::load_slot(values, l.state_slot + Ops::D, tile, lane);
                        }
                        r = Ops::canonical_fmadd_base(
                            Ops::canonical_mul_ext(r, msg, ext_w), p, mult);
                        p = Ops::canonical_mul_ext(p, msg, ext_w);
                    }
                    if (l.flags & QUOTIENT_LOOKUP_LAST) {
                        const size_t g = l.group;
                        const Ext source = qm_canonical_load_ext<Ext>(
                            s2_cur_ptr, Ops::D * g, s2_col_step);
                        Ext target;
                        if (g + 1 < groups) {
                            target = qm_canonical_load_ext<Ext>(
                                s2_cur_ptr, Ops::D * (g + 1), s2_col_step);
                        } else {
                            const Ext injection = Ops::canonical_scale(
                                delta_val, logup_sel);
                            target = Ops::canonical_add_ext(
                                qm_canonical_load_ext<Ext>(s2_next_ptr, 0, s2_col_step), injection);
                        }
                        const Ext c = Ops::canonical_sub_ext(
                            Ops::canonical_mul_ext(
                                p, Ops::canonical_sub_ext(target, source), ext_w),
                            r);
                        Ops::canonical_accumulate_ext_constraint(
                            acc, c, alpha, total_constraints, root_count + g * Ops::D);
                    } else if (l.state_slot == QUOTIENT_NO_SLOT) {
                        reg_p = p;
                        reg_r = r;
                    } else {
                        Ops::store_slot(values, l.state_slot, tile, lane, p);
                        Ops::store_slot(values, l.state_slot + Ops::D, tile, lane, r);
                    }
                } while (next_lookup < lookup_count && __ldg(&lookups[next_lookup].emit_after) == i);
                next_lookup_node =
                    next_lookup < lookup_count ? __ldg(&lookups[next_lookup].emit_after) : 0xffffffffU;
            }
        }
        if (lookup_count == 0) {
            const Ext injection = Ops::canonical_scale(delta_val, logup_sel);
            const Ext c = Ops::canonical_add_ext(
                Ops::canonical_sub_ext(
                    qm_canonical_load_ext<Ext>(s2_next_ptr, 0, s2_col_step),
                    qm_canonical_load_ext<Ext>(s2_cur_ptr, 0, s2_col_step)),
                injection);
            Ops::canonical_accumulate_ext_constraint(
                acc, c, alpha, total_constraints, root_count);
        }
        const uint64_t inv = __ldg(selectors + 3 * quotient_size + sel_idx);
        Ops::store(output + Ops::D * row, Ops::canonical_scale(acc, inv));
    }
}

struct QuotientLaunchConfig {
    size_t tile = 32;
    size_t block_cap = 1024;
    size_t dynamic_shared = 0;
    size_t mem_slots = 0;
    bool global = false;
};

constexpr size_t GLOBAL_QUOTIENT_TILE = 128;
constexpr size_t GLOBAL_QUOTIENT_SCRATCH_TARGET_BYTES = size_t(256) << 20;
constexpr size_t GLOBAL_QUOTIENT_DEFAULT_SCRATCH_BUDGET_BYTES = size_t(224) << 20;
constexpr size_t GLOBAL_QUOTIENT_HEADROOM_SCRATCH_BUDGET_BYTES = size_t(512) << 20;
constexpr size_t GLOBAL_QUOTIENT_HEADROOM_MIN_FREE_BYTES = size_t(6) << 30;
constexpr size_t DEFAULT_QUOTIENT_MIN_SMEM_THREADS = 192;
constexpr size_t SHARED_QUOTIENT_MAX_BLOCKS = 16384;

inline size_t quotient_min_smem_threads() {
    static const size_t value = []() -> size_t {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_MIN_SMEM_THREADS");
        if (raw == nullptr || raw[0] == '\0') {
            return DEFAULT_QUOTIENT_MIN_SMEM_THREADS;
        }
        char* end = nullptr;
        const unsigned long parsed = strtoul(raw, &end, 10);
        if (end == raw) {
            return DEFAULT_QUOTIENT_MIN_SMEM_THREADS;
        }
        return static_cast<size_t>(parsed);
    }();
    return value;
}

inline size_t quotient_global_scratch_budget_bytes(size_t l2_bytes) {
    static const size_t override_mb = []() -> size_t {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_GLOBAL_SCRATCH_MB");
        if (raw == nullptr || raw[0] == '\0') {
            return 0;
        }
        char* end = nullptr;
        const unsigned long parsed = strtoul(raw, &end, 10);
        if (end == raw || parsed == 0) {
            return 0;
        }
        if (parsed < 16) return 16;
        if (parsed > 2048) return 2048;
        return static_cast<size_t>(parsed);
    }();
    if (override_mb != 0) {
        return override_mb << 20;
    }
    size_t free_bytes = 0;
    size_t total_bytes = 0;
    if (cudaMemGetInfo(&free_bytes, &total_bytes) == cudaSuccess &&
        free_bytes >= GLOBAL_QUOTIENT_HEADROOM_MIN_FREE_BYTES) {
        return GLOBAL_QUOTIENT_HEADROOM_SCRATCH_BUDGET_BYTES;
    }
    (void)cudaGetLastError();
    const size_t l2_scaled = l2_bytes > 0 ? (l2_bytes * 2) : GLOBAL_QUOTIENT_DEFAULT_SCRATCH_BUDGET_BYTES;
    size_t budget = l2_scaled > GLOBAL_QUOTIENT_DEFAULT_SCRATCH_BUDGET_BYTES
        ? l2_scaled
        : GLOBAL_QUOTIENT_DEFAULT_SCRATCH_BUDGET_BYTES;
    if (budget > GLOBAL_QUOTIENT_SCRATCH_TARGET_BYTES) {
        budget = GLOBAL_QUOTIENT_SCRATCH_TARGET_BYTES;
    }
    return budget;
}

struct QuotientDeviceProps {
    size_t sm_count = 1;
    size_t l2_bytes = 0;
    int sm_major = 0;
    int sm_minor = 0;
};

inline cudaError_t get_quotient_device_props(int device_id, QuotientDeviceProps* out) {
    static volatile int lock = 0;
    static QuotientDeviceProps cached[64] = {};
    static bool initialized[64] = {};
    if (device_id < 0 || device_id >= 64) return cudaErrorInvalidDevice;
    while (__sync_lock_test_and_set(&lock, 1)) {}
    cudaError_t status = cudaSuccess;
    if (!initialized[device_id]) {
        int sm_count = 0;
        int l2_bytes = 0;
        int sm_major = 0;
        int sm_minor = 0;
        status = cudaDeviceGetAttribute(&sm_count, cudaDevAttrMultiProcessorCount, device_id);
        if (status == cudaSuccess) {
            if (cudaDeviceGetAttribute(&l2_bytes, cudaDevAttrL2CacheSize, device_id) != cudaSuccess) {
                (void)cudaGetLastError();
                l2_bytes = 0;
            }
            if (cudaDeviceGetAttribute(&sm_major, cudaDevAttrComputeCapabilityMajor, device_id) != cudaSuccess ||
                cudaDeviceGetAttribute(&sm_minor, cudaDevAttrComputeCapabilityMinor, device_id) != cudaSuccess) {
                (void)cudaGetLastError();
                sm_major = 0;
                sm_minor = 0;
            }
            cached[device_id].sm_count = sm_count > 0 ? static_cast<size_t>(sm_count) : 1;
            cached[device_id].l2_bytes = l2_bytes > 0 ? static_cast<size_t>(l2_bytes) : 0;
            cached[device_id].sm_major = sm_major;
            cached[device_id].sm_minor = sm_minor;
            initialized[device_id] = true;
        }
    }
    if (status == cudaSuccess) {
        *out = cached[device_id];
    }
    __sync_lock_release(&lock);
    return status;
}

template <typename Ext, bool Packed>
cudaError_t prepare_quotient_shared_memory_t(int device_id, size_t* budget_out) {
    static volatile int lock = 0;
    static size_t configured_budget[64] = {};
    static bool initialized[64] = {};
    if (device_id < 0 || device_id >= 64) return cudaErrorInvalidDevice;
    while (__sync_lock_test_and_set(&lock, 1)) {}
    cudaError_t status = cudaSuccess;
    if (!initialized[device_id]) {
        int max_optin = 0;
        status = cudaDeviceGetAttribute(
            &max_optin, cudaDevAttrMaxSharedMemoryPerBlockOptin, device_id);
        cudaFuncAttributes attr{};
        if (status == cudaSuccess) {
            if constexpr (Packed) {
                status = cudaFuncGetAttributes(
                    &attr, evaluate_quotient_packed_t<Ext, false, true>);
            } else {
                status = cudaFuncGetAttributes(&attr, evaluate_quotient_t<Ext, false>);
            }
        }
        if (status == cudaSuccess) {
            const size_t optin = max_optin > 0 ? static_cast<size_t>(max_optin) : 0;
            size_t budget = optin > attr.sharedSizeBytes ? optin - attr.sharedSizeBytes : 0;
            auto set_max_dyn = [&](size_t b) -> cudaError_t {
                if constexpr (Packed) {
                    return cudaFuncSetAttribute(
                        evaluate_quotient_packed_t<Ext, false, true>,
                        cudaFuncAttributeMaxDynamicSharedMemorySize,
                        static_cast<int>(b));
                } else {
                    return cudaFuncSetAttribute(
                        evaluate_quotient_t<Ext, false>,
                        cudaFuncAttributeMaxDynamicSharedMemorySize,
                        static_cast<int>(b));
                }
            };
            if (budget > 48 * 1024) {
                cudaError_t set_status = set_max_dyn(budget);
                if (set_status != cudaSuccess && budget > 96 * 1024) {
                    (void)cudaGetLastError();
                    budget = 96 * 1024;
                    set_status = set_max_dyn(budget);
                }
                if (set_status != cudaSuccess) {
                    (void)cudaGetLastError();
                    budget = 48 * 1024;
                }
            }
            auto set_carveout = [](auto kernel, int carveout) {
                if (cudaFuncSetAttribute(
                        kernel,
                        cudaFuncAttributePreferredSharedMemoryCarveout,
                        carveout) != cudaSuccess) {
                    (void)cudaGetLastError();
                }
            };
            if constexpr (Packed) {
                set_carveout(
                    evaluate_quotient_packed_t<Ext, false, true>,
                    static_cast<int>(cudaSharedmemCarveoutMaxShared));
                set_carveout(
                    evaluate_quotient_packed_t<Ext, true, true>,
                    static_cast<int>(cudaSharedmemCarveoutMaxL1));
                set_carveout(
                    evaluate_quotient_packed_t<Ext, false, false>,
                    static_cast<int>(cudaSharedmemCarveoutMaxL1));
            } else {
                set_carveout(
                    evaluate_quotient_t<Ext, false>,
                    static_cast<int>(cudaSharedmemCarveoutMaxShared));
                set_carveout(
                    evaluate_quotient_t<Ext, true>,
                    static_cast<int>(cudaSharedmemCarveoutMaxL1));
            }
            configured_budget[device_id] = budget;
            initialized[device_id] = true;
        }
    }
    if (status == cudaSuccess) {
        *budget_out = configured_budget[device_id];
    }
    __sync_lock_release(&lock);
    return status;
}

template <typename Ext, bool Packed>
cudaError_t choose_global_quotient_launch(
    size_t mem_slots, const QuotientDeviceProps& props,
    QuotientLaunchConfig* out, size_t* threads_per_sm_out) {
    const size_t bytes_per_thread = mem_slots * sizeof(uint64_t);
    const size_t scratch_budget = quotient_global_scratch_budget_bytes(props.l2_bytes);
    const size_t sm_count = props.sm_count;

    // Pick (tile, blocks_per_sm) with SM-aligned grid (`blocks = blocks_per_sm * sm_count`)
    // to maximize active threads/SM within `scratch_budget` while avoiding wave-tail
    // imbalance and never dropping below 4 warps/SM (128 threads/SM).
    constexpr size_t GLOBAL_TILES[] = {128, 64};
    size_t best_tile = 0;
    size_t best_blk_per_sm = 0;
    size_t best_threads_per_sm = 0;
    for (size_t tile : GLOBAL_TILES) {
        int max_blk_per_sm = 0;
        cudaError_t status;
        if constexpr (Packed) {
            status = cudaOccupancyMaxActiveBlocksPerMultiprocessor(
                &max_blk_per_sm, evaluate_quotient_packed_t<Ext, true, true>,
                static_cast<int>(tile), 0);
        } else {
            status = cudaOccupancyMaxActiveBlocksPerMultiprocessor(
                &max_blk_per_sm, evaluate_quotient_t<Ext, true>,
                static_cast<int>(tile), 0);
        }
        if (status != cudaSuccess) return status;
        if (max_blk_per_sm <= 0) continue;
        const size_t bytes_per_wave = sm_count * tile * bytes_per_thread;
        size_t fit_blk_per_sm = bytes_per_wave > 0 ? (scratch_budget / bytes_per_wave) : 0;
        if (fit_blk_per_sm > static_cast<size_t>(max_blk_per_sm)) {
            fit_blk_per_sm = static_cast<size_t>(max_blk_per_sm);
        }
        const size_t thr_per_sm = fit_blk_per_sm * tile;
        if (thr_per_sm < GLOBAL_QUOTIENT_TILE) {
            continue;
        }
        if (thr_per_sm > best_threads_per_sm ||
            (thr_per_sm == best_threads_per_sm && tile == GLOBAL_QUOTIENT_TILE)) {
            best_threads_per_sm = thr_per_sm;
            best_tile = tile;
            best_blk_per_sm = fit_blk_per_sm;
        }
    }

    if (best_tile == 0) {
        // Very wide circuit (e.g. Blake3::compress `mem_slots = 2360`): launch
        // 1 block of 128 threads per SM (4 warps/SM, zero wave tail, strictly
        // smaller scratch than the legacy 256-block floor on <=256-SM GPUs).
        best_tile = GLOBAL_QUOTIENT_TILE;
        best_blk_per_sm = 1;
        best_threads_per_sm = GLOBAL_QUOTIENT_TILE;
    }

    size_t global_cap = best_blk_per_sm * sm_count;
    if (global_cap > SHARED_QUOTIENT_MAX_BLOCKS) {
        global_cap = SHARED_QUOTIENT_MAX_BLOCKS;
    }
    out->tile = best_tile;
    out->block_cap = global_cap;
    out->dynamic_shared = 0;
    out->mem_slots = mem_slots;
    out->global = true;
    *threads_per_sm_out = best_threads_per_sm;
    return cudaSuccess;
}

template <typename Ext, bool Packed>
cudaError_t choose_quotient_launch_impl(
    int device_id, size_t slot_count, QuotientLaunchConfig* out) {
    if (out == nullptr || (!Packed && slot_count == 0)) return cudaErrorInvalidValue;

    constexpr size_t CANDIDATES[] = {32, 64, 96, 128, 160, 192, 224, 256};

    // Packed circuits whose compacted live slots fit entirely in PACKED_REG_SLOTS
    // run register-only with zero dynamic shared memory.
    if constexpr (Packed) {
        if (slot_count <= PACKED_REG_SLOTS) {
            size_t dummy_budget = 0;
            (void)prepare_quotient_shared_memory_t<Ext, true>(device_id, &dummy_budget);
            size_t best_tile = 128;
            size_t best_threads_per_sm = 0;
            for (size_t tile : CANDIDATES) {
                int active_blocks = 0;
                cudaError_t status = cudaOccupancyMaxActiveBlocksPerMultiprocessor(
                    &active_blocks, evaluate_quotient_packed_t<Ext, false, false>,
                    static_cast<int>(tile), 0);
                if (status != cudaSuccess) return status;
                if (active_blocks <= 0) continue;
                const size_t threads_per_sm = static_cast<size_t>(active_blocks) * tile;
                const bool better_tie =
                    (threads_per_sm == best_threads_per_sm) &&
                    ((best_tile < 128 && tile <= 128 && tile > best_tile) ||
                     (best_tile > 128 && tile <= 128));
                if (threads_per_sm > best_threads_per_sm || better_tie) {
                    best_threads_per_sm = threads_per_sm;
                    best_tile = tile;
                }
            }
            out->tile = best_tile;
            out->block_cap = SHARED_QUOTIENT_MAX_BLOCKS;
            out->dynamic_shared = 0;
            out->mem_slots = 0;
            out->global = false;
            return cudaSuccess;
        }
    }

    const size_t mem_slots = Packed ? (slot_count - PACKED_REG_SLOTS) : slot_count;
    size_t budget = 0;
    cudaError_t status = prepare_quotient_shared_memory_t<Ext, Packed>(device_id, &budget);
    if (status != cudaSuccess) return status;
    QuotientDeviceProps props{};
    status = get_quotient_device_props(device_id, &props);
    if (status != cudaSuccess) return status;

    const size_t bytes_per_thread = mem_slots * sizeof(uint64_t);
    const size_t max_tile = budget / bytes_per_thread;
    if (max_tile < 28) {
        size_t global_threads_per_sm = 0;
        return choose_global_quotient_launch<Ext, Packed>(
            mem_slots, props, out, &global_threads_per_sm);
    }

    size_t best_tile = 0;
    size_t best_threads_per_sm = 0;
    for (size_t tile : CANDIDATES) {
        if (tile > max_tile) break;
        const size_t dyn_smem = tile * bytes_per_thread;
        int active_blocks = 0;
        if constexpr (Packed) {
            status = cudaOccupancyMaxActiveBlocksPerMultiprocessor(
                &active_blocks, evaluate_quotient_packed_t<Ext, false, true>,
                static_cast<int>(tile), dyn_smem);
        } else {
            status = cudaOccupancyMaxActiveBlocksPerMultiprocessor(
                &active_blocks, evaluate_quotient_t<Ext, false>,
                static_cast<int>(tile), dyn_smem);
        }
        if (status != cudaSuccess) return status;
        if (active_blocks <= 0) continue;
        const size_t threads_per_sm = static_cast<size_t>(active_blocks) * tile;
        const bool better_tie =
            (threads_per_sm == best_threads_per_sm) &&
            ((best_tile < 128 && tile <= 128 && tile > best_tile) ||
             (best_tile > 128 && tile <= 128));
        if (threads_per_sm > best_threads_per_sm || better_tie) {
            best_threads_per_sm = threads_per_sm;
            best_tile = tile;
        }
    }
    if (best_tile == 0) {
        best_tile = max_tile < 32 ? max_tile : 32;
        best_threads_per_sm = best_tile;
    }

    // Avoid severe SMEM occupancy cliffs (e.g. 1-2 warps/SM at tile=32/64 with
    // >50 KB dynamic SMEM, which collapses IPC ~13x) by promoting to L2/L1-cached
    // global scratch whenever global scratch yields strictly higher SM occupancy.
    const size_t min_smem_threads = quotient_min_smem_threads();
    if (best_threads_per_sm < min_smem_threads) {
        QuotientLaunchConfig global_cfg{};
        size_t global_threads_per_sm = 0;
        status = choose_global_quotient_launch<Ext, Packed>(
            mem_slots, props, &global_cfg, &global_threads_per_sm);
        if (status != cudaSuccess) return status;
        if (global_threads_per_sm > best_threads_per_sm) {
            *out = global_cfg;
            return cudaSuccess;
        }
    }

    out->tile = best_tile;
    out->block_cap = SHARED_QUOTIENT_MAX_BLOCKS;
    out->dynamic_shared = best_tile * bytes_per_thread;
    out->mem_slots = mem_slots;
    out->global = false;
    return cudaSuccess;
}

template <typename Ext>
cudaError_t choose_quotient_launch(
    int device_id, size_t slot_count, bool packed, QuotientLaunchConfig* out) {
    return packed
        ? choose_quotient_launch_impl<Ext, true>(device_id, slot_count, out)
        : choose_quotient_launch_impl<Ext, false>(device_id, slot_count, out);
}

template <typename Ext>
cudaError_t launch_quotient_eval(
    const QuotientLaunchConfig& launch, size_t blocks, cudaStream_t stream,
    bool packed, uint64_t* output,
    const uint64_t* packed_nodes, const uint64_t* const_pool,
    const uint64_t* root_alpha, const uint64_t* lookup_alpha,
    const ConstraintNode* raw_nodes, size_t node_count, size_t raw_slot_count,
    const QuotientRoot* roots, size_t root_count,
    const QuotientLookup* lookups, size_t lookup_count,
    const uint32_t* lookup_args, size_t group_size,
    QuotientMatrix prep, QuotientMatrix main, QuotientMatrix stage2,
    const uint64_t* publics, const uint64_t* selectors,
    const uint64_t* alpha, const uint64_t* delta,
    uint64_t ext_w, size_t quotient_size, size_t next_step,
    uint64_t* global_scratch, size_t work_start, size_t work_count,
    bool storage_order,
    const uint64_t* delta_rows = nullptr,
    bool logup_use_first = false) {
    const unsigned int grid_x = static_cast<unsigned int>(blocks);
    const unsigned int block_x = static_cast<unsigned int>(launch.tile);
    if (packed) {
        if (launch.mem_slots == 0) {
            evaluate_quotient_packed_t<Ext, false, false><<<grid_x, block_x, 0, stream>>>(
                output, packed_nodes, node_count, const_pool, 0,
                root_alpha, lookup_alpha, lookups, lookup_count, lookup_args, group_size,
                prep, main, stage2, publics, selectors, delta,
                ext_w, quotient_size, next_step, nullptr, work_start,
                work_count, storage_order, delta_rows, logup_use_first);
        } else if (launch.global) {
            evaluate_quotient_packed_t<Ext, true, true><<<grid_x, block_x, 0, stream>>>(
                output, packed_nodes, node_count, const_pool, launch.mem_slots,
                root_alpha, lookup_alpha, lookups, lookup_count, lookup_args, group_size,
                prep, main, stage2, publics, selectors, delta,
                ext_w, quotient_size, next_step, global_scratch, work_start,
                work_count, storage_order, delta_rows, logup_use_first);
        } else {
            evaluate_quotient_packed_t<Ext, false, true><<<grid_x, block_x, launch.dynamic_shared, stream>>>(
                output, packed_nodes, node_count, const_pool, launch.mem_slots,
                root_alpha, lookup_alpha, lookups, lookup_count, lookup_args, group_size,
                prep, main, stage2, publics, selectors, delta,
                ext_w, quotient_size, next_step, nullptr, work_start,
                work_count, storage_order, delta_rows, logup_use_first);
        }
    } else if (launch.global) {
        evaluate_quotient_t<Ext, true><<<grid_x, block_x, 0, stream>>>(
            output, raw_nodes, node_count, raw_slot_count,
            roots, root_count, lookups, lookup_count, lookup_args, group_size,
            prep, main, stage2, publics, selectors, alpha, delta,
            ext_w, quotient_size, next_step, global_scratch, work_start,
            work_count, storage_order, delta_rows, logup_use_first);
    } else {
        evaluate_quotient_t<Ext, false><<<grid_x, block_x, launch.dynamic_shared, stream>>>(
            output, raw_nodes, node_count, raw_slot_count,
            roots, root_count, lookups, lookup_count, lookup_args, group_size,
            prep, main, stage2, publics, selectors, alpha, delta,
            ext_w, quotient_size, next_step, nullptr, work_start,
            work_count, storage_order, delta_rows, logup_use_first);
    }
    return cudaGetLastError();
}

template <typename Ext>
multi_stark_quotient_jit::JitCompiledKernel* compile_quotient_jit_t(
    int device_id,
    const ConstraintNode* nodes, size_t node_count, size_t slot_count,
    const QuotientRoot* roots, size_t root_count,
    const QuotientLookup* lookups, size_t lookup_count,
    const uint32_t* lookup_args, size_t lookup_arg_count,
    size_t group_size, size_t expected_unique_roots,
    uint32_t col_major_mask,
    uint64_t hash0, uint64_t hash1,
    const std::vector<uint32_t>& root_nodes_key) {
    using namespace multi_stark_quotient_jit;
    constexpr size_t D = ExtOps<Ext>::D;
    const auto& api = driver_api();
    if (!api.ready) return nullptr;

    auto* entry = new (std::nothrow) JitCompiledKernel();
    if (!entry) return nullptr;
    entry->device_id = device_id;
    entry->ext_degree = static_cast<uint32_t>(D);
    entry->group_size = static_cast<uint32_t>(group_size);
    entry->col_major_mask = col_major_mask;
    entry->hash0 = hash0;
    entry->hash1 = hash1;
    entry->nodes_bytes.resize(node_count * sizeof(ConstraintNode));
    if (node_count > 0) {
        auto* dst_nodes = reinterpret_cast<ConstraintNode*>(entry->nodes_bytes.data());
        for (size_t i = 0; i < node_count; ++i) {
            dst_nodes[i] = nodes[i];
            dst_nodes[i]._pad = 0;
        }
    }
    entry->root_nodes = root_nodes_key;
    entry->lookups_bytes.resize(lookup_count * sizeof(QuotientLookup));
    if (lookup_count > 0) {
        memcpy(entry->lookups_bytes.data(), lookups, lookup_count * sizeof(QuotientLookup));
    }
    entry->lookup_args.assign(lookup_args, lookup_args + lookup_arg_count);
    entry->state = JitState::Failed;
    QuotientDeviceProps dev_props{};
    if (get_quotient_device_props(device_id, &dev_props) == cudaSuccess) {
        entry->sm_major = dev_props.sm_major;
        entry->sm_minor = dev_props.sm_minor;
    }

    const size_t groups = lookup_count == 0 ? 1 : (lookup_count + group_size - 1) / group_size;

    // Step 1: Identical Pass 1 (const propagation/folding) & Pass 2 (dead-Const elision)
    // to `pack_quotient_nodes` so unique root order matches `prog.root_alpha` 1-to-1.
    size_t ht_cap = 16;
    while (ht_cap < node_count * 2 && ht_cap < (size_t(1) << 18)) {
        ht_cap <<= 1;
    }
    constexpr uint16_t NO_CONST = 0xffffU;
    std::vector<uint64_t> ht_key(ht_cap, 0);
    std::vector<uint16_t> ht_val(ht_cap, NO_CONST);
    std::vector<uint64_t> pool;
    pool.reserve(std::min<size_t>(node_count, 4096));
    std::vector<uint16_t> slot_const(slot_count, NO_CONST);
    std::vector<uint8_t> node_flags(node_count, 0);
    std::vector<PackedIrNode> ir(node_count);
    std::vector<uint8_t> live(slot_count, 0);
    std::vector<uint8_t> keep(node_count, 0);
    std::vector<uint32_t> old_to_new(node_count, QUOTIENT_NO_SLOT);

    for (size_t r = 0; r < root_count; ++r) {
        node_flags[roots[r].node] |= 1U;
    }
    for (size_t l = 0; l < lookup_count; ++l) {
        node_flags[lookups[l].emit_after] |= 2U;
    }

    const size_t ht_mask = ht_cap - 1;
    auto intern_const = [&](uint64_t c, uint16_t* out_id) -> bool {
        size_t pos = static_cast<size_t>((c ^ (c >> 32)) * 0x9e3779b97f4a7c15ULL) & ht_mask;
        for (size_t probe = 0; probe < ht_cap; ++probe) {
            const uint16_t cur = ht_val[pos];
            if (cur == NO_CONST) {
                if (pool.size() >= NO_CONST || pool.size() >= node_count) return false;
                const uint16_t id = static_cast<uint16_t>(pool.size());
                ht_key[pos] = c;
                ht_val[pos] = id;
                pool.push_back(c);
                *out_id = id;
                return true;
            }
            if (ht_key[pos] == c) {
                *out_id = cur;
                return true;
            }
            pos = (pos + 1) & ht_mask;
        }
        return false;
    };

    size_t l_fwd = 0;
    for (size_t i = 0; i < node_count; ++i) {
        const ConstraintNode& n = nodes[i];
        PackedIrNode& dst = ir[i];
        dst.op = static_cast<uint8_t>(n.op);
        dst.aux = static_cast<uint8_t>(n.aux);
        dst.flags = node_flags[i];
        dst.const_mask = 0;
        dst.a = n.a;
        dst.b = n.b;
        dst.out = n.out;
        if (n.op == 0) {
            uint16_t cid = NO_CONST;
            if (!intern_const(canonicalize_host(n.value), &cid)) return entry;
            dst.a = cid;
            dst.b = 0;
            if (n.out != QUOTIENT_NO_SLOT) slot_const[n.out] = cid;
        } else if (n.op == 1 || n.op == 2) {
            if (n.out != QUOTIENT_NO_SLOT) slot_const[n.out] = NO_CONST;
        } else if (n.op >= 6) {
            const uint16_t ca = slot_const[n.a];
            const uint16_t cb = (n.op != 9) ? slot_const[n.b] : NO_CONST;
            const bool a_is_c = (ca != NO_CONST);
            const bool b_is_c = (n.op != 9) && (cb != NO_CONST);
            if ((n.op == 9 && a_is_c) || (n.op != 9 && a_is_c && b_is_c)) {
                uint64_t folded = 0;
                if (n.op == 9) folded = goldilocks_neg_host(pool[ca]);
                else if (n.op == 6) folded = goldilocks_add_host(pool[ca], pool[cb]);
                else if (n.op == 7) folded = goldilocks_sub_host(pool[ca], pool[cb]);
                else folded = goldilocks_mul_host(pool[ca], pool[cb]);
                uint16_t cid = NO_CONST;
                if (!intern_const(folded, &cid)) return entry;
                dst.op = 0;
                dst.aux = 0;
                dst.const_mask = 0;
                dst.a = cid;
                dst.b = 0;
                if (n.out != QUOTIENT_NO_SLOT) slot_const[n.out] = cid;
            } else {
                if (a_is_c) { dst.const_mask |= 1U; dst.a = ca; }
                if (b_is_c) { dst.const_mask |= 2U; dst.b = cb; }
                if (n.op == 9) dst.b = 0;
                if (n.out != QUOTIENT_NO_SLOT) slot_const[n.out] = NO_CONST;
            }
        } else {
            if (n.out != QUOTIENT_NO_SLOT) slot_const[n.out] = NO_CONST;
        }
        while (l_fwd < lookup_count && lookups[l_fwd].emit_after == i) {
            const QuotientLookup& lk = lookups[l_fwd++];
            if (lk.state_slot != QUOTIENT_NO_SLOT) {
                for (size_t k = 0; k < 2 * D; ++k) slot_const[lk.state_slot + k] = NO_CONST;
            }
        }
    }

    size_t l_idx = lookup_count;
    size_t comp_count = 0;
    for (size_t ii = node_count; ii > 0; --ii) {
        const size_t i = ii - 1;
        while (l_idx > 0 && lookups[l_idx - 1].emit_after >= i) {
            const QuotientLookup& lk = lookups[--l_idx];
            live[lk.multiplicity] = 1;
            for (size_t k = 0; k < lk.arg_count; ++k) {
                live[lookup_args[lk.arg_start + k]] = 1;
            }
        }
        const PackedIrNode& cur = ir[i];
        bool need_store = false;
        if (cur.out != QUOTIENT_NO_SLOT) {
            need_store = live[cur.out] != 0;
            live[cur.out] = 0;
        }
        const bool keep_node = (cur.op != 0) || need_store || (cur.flags != 0);
        keep[i] = keep_node ? 1 : 0;
        if (keep_node) {
            ++comp_count;
            if (cur.op >= 6) {
                if ((cur.const_mask & 1U) == 0) live[cur.a] = 1;
                if (cur.op != 9 && (cur.const_mask & 2U) == 0) live[cur.b] = 1;
            }
        }
    }
    if (comp_count == 0) return entry;

    std::vector<PackedIrNode> comp(comp_count);
    size_t unique_root_count = 0;
    size_t ci_write = 0;
    for (size_t i = 0; i < node_count; ++i) {
        if (keep[i]) {
            old_to_new[i] = static_cast<uint32_t>(ci_write);
            comp[ci_write] = ir[i];
            if (ir[i].flags & 1U) ++unique_root_count;
            ++ci_write;
        }
    }
    if (unique_root_count != expected_unique_roots) return entry;

    std::vector<QuotientLookup> jit_lookups(lookup_count);
    std::vector<uint32_t> lk_start(comp_count, 0);
    std::vector<uint32_t> lk_len(comp_count, 0);
    for (size_t l = 0; l < lookup_count; ++l) {
        jit_lookups[l] = lookups[l];
        const uint32_t mapped = old_to_new[lookups[l].emit_after];
        if (mapped == QUOTIENT_NO_SLOT) return entry;
        jit_lookups[l].emit_after = mapped;
        if (lk_len[mapped] == 0) lk_start[mapped] = static_cast<uint32_t>(l);
        ++lk_len[mapped];
    }

    // Step 2: SSA def-use linking over `comp[0..comp_count-1]`.
    std::vector<int32_t> slot_def(slot_count, -1);
    std::vector<int32_t> a_def(comp_count, -1);
    std::vector<int32_t> b_def(comp_count, -1);
    std::vector<int32_t> lk_mult_def(lookup_count, -1);
    std::vector<int32_t> lk_arg_def(lookup_arg_count, -1);

    for (size_t ci = 0; ci < comp_count; ++ci) {
        const PackedIrNode& cur = comp[ci];
        if (cur.op >= 6) {
            if ((cur.const_mask & 1U) == 0) {
                a_def[ci] = slot_def[cur.a];
                if (a_def[ci] < 0) return entry;
            }
            if (cur.op != 9 && (cur.const_mask & 2U) == 0) {
                b_def[ci] = slot_def[cur.b];
                if (b_def[ci] < 0) return entry;
            }
        }
        if (cur.out != QUOTIENT_NO_SLOT) {
            slot_def[cur.out] = static_cast<int32_t>(ci);
        }
        const uint32_t beg = lk_start[ci];
        const uint32_t end = beg + lk_len[ci];
        for (uint32_t l = beg; l < end; ++l) {
            const QuotientLookup& lk = jit_lookups[l];
            lk_mult_def[l] = slot_def[lk.multiplicity];
            if (lk_mult_def[l] < 0) return entry;
            for (size_t k = 0; k < lk.arg_count; ++k) {
                const size_t idx = static_cast<size_t>(lk.arg_start) + k;
                lk_arg_def[idx] = slot_def[lookup_args[idx]];
                if (lk_arg_def[idx] < 0) return entry;
            }
            if (!(lk.flags & QUOTIENT_LOOKUP_LAST) && lk.state_slot != QUOTIENT_NO_SLOT) {
                for (size_t k = 0; k < 2 * D; ++k) slot_def[lk.state_slot + k] = -1;
            }
        }
    }

    // Step 3: Backward liveness, use counting, and dead-node elimination.
    std::vector<uint32_t> use_count(comp_count, 0);
    std::vector<uint32_t> last_use(comp_count, 0);
    std::vector<uint8_t> node_needed(comp_count, 0);

    for (size_t ii = comp_count; ii > 0; --ii) {
        const size_t ci = ii - 1;
        const uint32_t beg = lk_start[ci];
        const uint32_t end = beg + lk_len[ci];
        for (uint32_t l = beg; l < end; ++l) {
            const QuotientLookup& lk = jit_lookups[l];
            const uint32_t md = static_cast<uint32_t>(lk_mult_def[l]);
            ++use_count[md];
            if (ci > last_use[md]) last_use[md] = static_cast<uint32_t>(ci);
            for (size_t k = 0; k < lk.arg_count; ++k) {
                const uint32_t ad = static_cast<uint32_t>(lk_arg_def[static_cast<size_t>(lk.arg_start) + k]);
                ++use_count[ad];
                if (ci > last_use[ad]) last_use[ad] = static_cast<uint32_t>(ci);
            }
        }
        const PackedIrNode& cur = comp[ci];
        const bool needed = ((cur.flags & 1U) != 0) || (use_count[ci] > 0);
        node_needed[ci] = needed ? 1 : 0;
        if (needed && cur.op >= 6) {
            if ((cur.const_mask & 1U) == 0) {
                const uint32_t ad = static_cast<uint32_t>(a_def[ci]);
                ++use_count[ad];
                if (ci > last_use[ad]) last_use[ad] = static_cast<uint32_t>(ci);
            }
            if (cur.op != 9 && (cur.const_mask & 2U) == 0) {
                const uint32_t bd = static_cast<uint32_t>(b_def[ci]);
                ++use_count[bd];
                if (ci > last_use[bd]) last_use[bd] = static_cast<uint32_t>(ci);
            }
        }
    }

    // Step 4: Linear-scan register + memory-slot allocation with Var rematerialization.
    // Large graphs (`comp_count > chunk_size`) split into independent `.visible .func`
    // chunks so `ptxas` compiles O(N/chunk) small functions instead of one giant O(L^2.8) CFG.
    const size_t reg_slots = configured_jit_reg_slots();
    const size_t chunk_size = configured_jit_chunk_nodes();
    const bool chunked = (chunk_size > 0) && (comp_count > chunk_size);
    const size_t num_chunks = chunked ? (comp_count + chunk_size - 1) / chunk_size : 1;
    std::vector<uint8_t> reg_free(reg_slots, 1);
    std::vector<uint8_t> mem_free;
    std::vector<int32_t> loc(comp_count, LOC_INLINE);
    std::vector<std::vector<uint32_t>> expire_at(comp_count);
    std::vector<int32_t> group_state_mem(groups, -1);
    size_t max_reg_used = 0;

    auto alloc_mem_block = [&](size_t width) -> size_t {
        size_t run = 0;
        for (size_t m = 0; m < mem_free.size(); ++m) {
            if (mem_free[m]) {
                if (++run == width) {
                    const size_t start = m + 1 - width;
                    for (size_t k = 0; k < width; ++k) mem_free[start + k] = 0;
                    return start;
                }
            } else {
                run = 0;
            }
        }
        const size_t start = mem_free.size();
        mem_free.resize(start + width, 0);
        return start;
    };

    bool uses_prep_cur = false, uses_prep_next = false;
    bool uses_main_cur = false, uses_main_next = false;
    bool uses_s2_cur = (lookup_count == 0), uses_s2_next = (lookup_count == 0);
    bool uses_sel_first = false, uses_sel_last = (lookup_count == 0), uses_sel_trans = false;
    bool uses_pub = (lookup_count > 0);
    bool uses_delta = (lookup_count == 0);

    for (size_t ci = 0; ci < comp_count; ++ci) {
        const PackedIrNode& cur = comp[ci];
        if (node_needed[ci]) {
            if (cur.op == 1) {
                switch (cur.aux) {
                    case 0: uses_prep_cur = true; break;
                    case 1: uses_prep_next = true; break;
                    case 2: uses_main_cur = true; break;
                    case 3: uses_main_next = true; break;
                    case 4: uses_s2_cur = true; break;
                    default: uses_s2_next = true; break;
                }
            } else if (cur.op == 2) {
                uses_pub = true;
            } else if (cur.op == 3) {
                uses_sel_first = true;
            } else if (cur.op == 4) {
                uses_sel_last = true;
            } else if (cur.op == 5) {
                uses_sel_trans = true;
            }

            // Constants, Publics, Selectors, and single-use Vars are always inlined
            // directly at use sites with zero register or scratch-slot pressure.
            const bool always_inline =
                (cur.op == 0) || (cur.op == 2) || (cur.op >= 3 && cur.op <= 5) ||
                (cur.op == 1 && use_count[ci] <= 1);
            if (!always_inline && use_count[ci] > 0) {
                // Keep hardware registers `%s0..%s<K-1>` strictly chunk-local when chunked.
                const bool crosses_chunk = chunked && ((last_use[ci] / chunk_size) > (ci / chunk_size));
                int32_t chosen_reg = -1;
                if (!crosses_chunk) {
                    for (size_t r = 0; r < reg_slots; ++r) {
                        if (reg_free[r]) {
                            chosen_reg = static_cast<int32_t>(r);
                            reg_free[r] = 0;
                            if (r + 1 > max_reg_used) max_reg_used = r + 1;
                            break;
                        }
                    }
                }
                if (chosen_reg >= 0) {
                    loc[ci] = chosen_reg;
                    expire_at[last_use[ci]].push_back(static_cast<uint32_t>(ci));
                } else if (cur.op == 1) {
                    // Never spill column loads to scratch memory: re-reading via
                    // `ld.global.nc` uses strictly fewer global ops than load +
                    // scratch store + reload, and slashes long-lived mem_slots.
                    loc[ci] = LOC_INLINE;
                } else {
                    const size_t m = alloc_mem_block(1);
                    loc[ci] = static_cast<int32_t>(reg_slots + m);
                    expire_at[last_use[ci]].push_back(static_cast<uint32_t>(ci));
                }
            }
        }

        // Lookup state_slot lifetimes for cross-node LogUp groups.
        const uint32_t beg = lk_start[ci];
        const uint32_t end = beg + lk_len[ci];
        for (uint32_t l = beg; l < end; ++l) {
            const QuotientLookup& lk = jit_lookups[l];
            if (lk.flags & QUOTIENT_LOOKUP_LAST) {
                uses_s2_cur = true;
                if (lk.group + 1 >= groups) {
                    uses_s2_next = true;
                    uses_sel_last = true;
                    uses_delta = true;
                }
            }
            if (lk.state_slot != QUOTIENT_NO_SLOT) {
                if ((lk.flags & QUOTIENT_LOOKUP_FIRST) && !(lk.flags & QUOTIENT_LOOKUP_LAST)) {
                    group_state_mem[lk.group] = static_cast<int32_t>(alloc_mem_block(2 * D));
                }
            }
        }
        for (uint32_t l = beg; l < end; ++l) {
            const QuotientLookup& lk = jit_lookups[l];
            if (lk.state_slot != QUOTIENT_NO_SLOT && (lk.flags & QUOTIENT_LOOKUP_LAST) &&
                !(lk.flags & QUOTIENT_LOOKUP_FIRST) && group_state_mem[lk.group] >= 0) {
                const size_t base = static_cast<size_t>(group_state_mem[lk.group]);
                for (size_t k = 0; k < 2 * D; ++k) mem_free[base + k] = 1;
            }
        }

        // Expire operands whose last use was at `ci`.
        for (uint32_t d : expire_at[ci]) {
            const int32_t dl = loc[d];
            if (dl >= 0 && static_cast<size_t>(dl) < reg_slots) {
                reg_free[dl] = 1;
            } else if (dl >= static_cast<int32_t>(reg_slots)) {
                mem_free[static_cast<size_t>(dl) - reg_slots] = 1;
            }
        }
    }

    // Pre-scan active chunks when `chunked == true` so mega-circuits
    // (`active_chunks > 16`, e.g. `B2M16::compress_ref` with 42k nodes / 82 chunks)
    // can split cleanly into multi-stage PTX modules (<=12 chunks each) sharing
    // `global_scratch`, compiling in parallel in ~3s instead of blowing up `ptxas -O1`.
    struct ActiveChunkInfo {
        size_t id;
        size_t begin;
        size_t end;
        bool has_lookups;
        bool touches_acc;
        size_t max_reg;
        size_t lookup_count;
    };
    std::vector<ActiveChunkInfo> active_chunks;
    if (chunked) {
        active_chunks.reserve(num_chunks);
        for (size_t c = 0; c < num_chunks; ++c) {
            const size_t c_begin = c * chunk_size;
            const size_t c_end = std::min(comp_count, c_begin + chunk_size);
            bool has_work = false;
            bool has_lookups = false;
            bool touches_acc = false;
            size_t chunk_max_reg = 0;
            size_t chunk_lookups = 0;
            for (size_t ci = c_begin; ci < c_end; ++ci) {
                const int32_t dl = loc[ci];
                const bool is_root = (comp[ci].flags & 1U) != 0;
                if (node_needed[ci] && ((dl >= 0) || is_root)) {
                    has_work = true;
                    if (is_root) touches_acc = true;
                    if (dl >= 0 && static_cast<size_t>(dl) < reg_slots &&
                        static_cast<size_t>(dl) + 1 > chunk_max_reg) {
                        chunk_max_reg = static_cast<size_t>(dl) + 1;
                    }
                }
                if (lk_len[ci] > 0) {
                    has_work = true;
                    has_lookups = true;
                    chunk_lookups += lk_len[ci];
                    const uint32_t beg = lk_start[ci];
                    const uint32_t end = beg + lk_len[ci];
                    for (uint32_t l = beg; l < end; ++l) {
                        if (jit_lookups[l].flags & QUOTIENT_LOOKUP_LAST) {
                            touches_acc = true;
                        }
                    }
                }
            }
            if (has_work) {
                active_chunks.push_back(
                    ActiveChunkInfo{
                        c, c_begin, c_end, has_lookups, touches_acc, chunk_max_reg, chunk_lookups});
            }
        }
    }
    constexpr size_t JIT_MULTI_STAGE_THRESHOLD = 16;
    constexpr size_t JIT_CHUNKS_PER_STAGE = 10;
    constexpr size_t JIT_STAGE_WEIGHT_LIMIT = 4096;
    const bool multi_stage = chunked && (active_chunks.size() > JIT_MULTI_STAGE_THRESHOLD);

    // Reserve `3 * D` trailing scratch slots for cross-chunk `Acc160` state when chunked.
    const size_t acc_mem_base = mem_free.size();
    const size_t jit_mem_slots = chunked ? (acc_mem_base + 3 * D) : mem_free.size();
    size_t smem_budget = 0;
    if (prepare_quotient_shared_memory_t<Ext, true>(device_id, &smem_budget) != cudaSuccess) {
        return entry;
    }
    const size_t min_smem_thr = quotient_min_smem_threads();
    const size_t smem_bytes_needed = jit_mem_slots * JIT_TILE * sizeof(uint64_t);
    // Keep SMEM only when at least 2 blocks of 128 (256 thr/SM = 8 warps/SM) fit
    // (or `smem_bytes_needed <= smem_budget` if user explicitly disabled min_smem_thr).
    const size_t smem_limit = (min_smem_thr == 0) ? smem_budget : (smem_budget / 2);
    const bool use_global =
        multi_stage || ((jit_mem_slots > 0) && (smem_bytes_needed > smem_limit));
    const size_t dyn_shared = (!use_global && jit_mem_slots > 0) ? smem_bytes_needed : 0;

    // Step 5: Emit PTX (`sm_70+`, forward-compiled to native SASS by `libcuda.so.1`).
    PtxBuf ptx;
    if (!multi_stage) {
        ptx.reserve(comp_count * 260 + 8192);
        ptx.line(".version 7.0");
        ptx.line(".target sm_70");
        ptx.line(".address_size 64");
        ptx.line("");

        if (lookup_count > 0) {
            if constexpr (D == 2) {
                emit_ext2_mul_func(ptx);
            } else if constexpr (D == 3) {
                emit_ext3_mul_func(ptx);
            } else {
                emit_ext5_mul_func(ptx);
            }
            ptx.line("");
        }

        if (!use_global && jit_mem_slots > 0) {
            ptx.line(".extern .shared .align 8 .b64 shared_values[];");
            ptx.line("");
        }
    }

    auto emit_mem_load = [&](const char* dst, size_t m_slot) {
        char addr[64];
        format_offset_addr(addr, sizeof(addr), "%r_mbase", m_slot * JIT_TILE * sizeof(uint64_t));
        if (use_global) {
            ptx.fmt("  ld.global.u64 %s, %s;\n", dst, addr);
        } else {
            ptx.fmt("  ld.shared.u64 %s, %s;\n", dst, addr);
        }
    };
    auto emit_mem_store = [&](size_t m_slot, const char* src) {
        char addr[64];
        format_offset_addr(addr, sizeof(addr), "%r_mbase", m_slot * JIT_TILE * sizeof(uint64_t));
        if (use_global) {
            ptx.fmt("  st.global.u64 %s, %s;\n", addr, src);
        } else {
            ptx.fmt("  st.shared.u64 %s, %s;\n", addr, src);
        }
    };
    const bool prep_cm = (col_major_mask & 1U) != 0U;
    const bool main_cm = (col_major_mask & 2U) != 0U;
    const bool s2_cm = (col_major_mask & 4U) != 0U;
    const bool need_pcs = prep_cm && (uses_prep_cur || uses_prep_next);
    const bool need_mcs = main_cm && (uses_main_cur || uses_main_next);
    const bool need_s2cs = s2_cm && (uses_s2_cur || uses_s2_next);

    auto emit_materialize_leaf = [&](const PackedIrNode& leaf, const char* dst) {
        char addr[64];
        switch (leaf.op) {
            case 0:
                ptx.fmt("  mov.u64 %s, 0x%llxU;\n", dst,
                        static_cast<unsigned long long>(pool[leaf.a]));
                break;
            case 1: {
                const char* base = "%r_mcur";
                const char* cstride_reg = nullptr;
                switch (leaf.aux) {
                    case 0: base = "%r_pcur"; if (prep_cm) cstride_reg = "%r_pcs32"; break;
                    case 1: base = "%r_pnext"; if (prep_cm) cstride_reg = "%r_pcs32"; break;
                    case 2: base = "%r_mcur"; if (main_cm) cstride_reg = "%r_mcs32"; break;
                    case 3: base = "%r_mnext"; if (main_cm) cstride_reg = "%r_mcs32"; break;
                    case 4: base = "%r_s2cur"; if (s2_cm) cstride_reg = "%r_s2cs32"; break;
                    default: base = "%r_s2next"; if (s2_cm) cstride_reg = "%r_s2cs32"; break;
                }
                if (cstride_reg != nullptr) {
                    const size_t col = static_cast<size_t>(leaf.a);
                    if (col == 0) {
                        ptx.fmt("  ld.global.nc.u64 %s, [%s];\n", dst, base);
                    } else if (col == 1) {
                        ptx.fmt("  cvt.u64.u32 %%t0, %s;\n", cstride_reg);
                        ptx.fmt("  add.u64 %%t0, %s, %%t0;\n", base);
                        ptx.fmt("  ld.global.nc.u64 %s, [%%t0];\n", dst);
                    } else {
                        ptx.fmt("  mul.wide.u32 %%t0, %s, %zuU;\n", cstride_reg, col);
                        ptx.fmt("  add.u64 %%t0, %s, %%t0;\n", base);
                        ptx.fmt("  ld.global.nc.u64 %s, [%%t0];\n", dst);
                    }
                } else {
                    format_offset_addr(addr, sizeof(addr), base, static_cast<size_t>(leaf.a) * 8);
                    ptx.fmt("  ld.global.nc.u64 %s, %s;\n", dst, addr);
                }
                emit_canonicalize(ptx, dst, "%kp");
                break;
            }
            case 2:
                format_offset_addr(addr, sizeof(addr), "%r_pub", static_cast<size_t>(leaf.a) * 8);
                ptx.fmt("  ld.global.nc.u64 %s, %s;\n", dst, addr);
                emit_canonicalize(ptx, dst, "%kp");
                break;
            case 3: ptx.fmt("  mov.u64 %s, %%r_sfirst;\n", dst); break;
            case 4: ptx.fmt("  mov.u64 %s, %%r_slast;\n", dst); break;
            default: ptx.fmt("  mov.u64 %s, %%r_strans;\n", dst); break;
        }
    };
    auto resolve_node_reg = [&](uint32_t def_ci, const char* scratch_reg, char* reg_buf, size_t reg_buf_sz) -> const char* {
        const int32_t dl = loc[def_ci];
        if (dl >= 0 && static_cast<size_t>(dl) < reg_slots) {
            snprintf(reg_buf, reg_buf_sz, "%%s%d", dl);
            return reg_buf;
        }
        if (dl >= static_cast<int32_t>(reg_slots)) {
            emit_mem_load(scratch_reg, static_cast<size_t>(dl) - reg_slots);
            return scratch_reg;
        }
        const PackedIrNode& leaf = comp[def_ci];
        if (leaf.op == 3) return "%r_sfirst";
        if (leaf.op == 4) return "%r_slast";
        if (leaf.op == 5) return "%r_strans";
        emit_materialize_leaf(leaf, scratch_reg);
        return scratch_reg;
    };
    static constexpr const char* const LB_REGS[5] = {"%lb0", "%lb1", "%lb2", "%lb3", "%lb4"};
    static constexpr const char* const LG_REGS[5] = {"%lg0", "%lg1", "%lg2", "%lg3", "%lg4"};
    static constexpr const char* const LF_REGS[5] = {"%lf0", "%lf1", "%lf2", "%lf3", "%lf4"};
    static constexpr const char* const LP_REGS[5] = {"%lp0", "%lp1", "%lp2", "%lp3", "%lp4"};
    static constexpr const char* const LR_REGS[5] = {"%lr0", "%lr1", "%lr2", "%lr3", "%lr4"};
    static constexpr const char* const LS_REGS[5] = {"%ls0", "%ls1", "%ls2", "%ls3", "%ls4"};
    static constexpr const char* const LT_REGS[5] = {"%lt0", "%lt1", "%lt2", "%lt3", "%lt4"};

    auto emit_ext_mul_call = [&](const char* const o[5],
                                 const char* const a[5],
                                 const char* const b[5]) {
        if constexpr (D == 2) {
            emit_ext2_mul_call_abi(ptx, o[0], o[1], a[0], a[1], b[0], b[1], "%r_ext_w");
        } else if constexpr (D == 3) {
            emit_ext3_mul_call_abi(ptx, o[0], o[1], o[2], a[0], a[1], a[2], b[0], b[1], b[2]);
        } else {
            emit_ext5_mul_call_abi(ptx, o, a, b);
        }
    };
    auto emit_canonical_load_ext = [&](const char* const regs[5],
                                       const char* base, size_t byte_off,
                                       const char* col_stride_reg32 = nullptr) {
        if (col_stride_reg32 != nullptr) {
            const size_t col0 = byte_off / 8;
            ptx.fmt("  cvt.u64.u32 %%t1, %s;\n", col_stride_reg32);
            if (col0 == 0) {
                ptx.fmt("  mov.u64 %%t0, %s;\n", base);
            } else {
                ptx.fmt("  mul.wide.u32 %%t0, %s, %zuU;\n", col_stride_reg32, col0);
                ptx.fmt("  add.u64 %%t0, %s, %%t0;\n", base);
            }
            for (size_t d = 0; d < D; ++d) {
                if (d > 0) {
                    ptx.line("  add.u64 %t0, %t0, %t1;");
                }
                ptx.fmt("  ld.global.nc.u64 %s, [%%t0];\n", regs[d]);
                emit_canonicalize(ptx, regs[d], "%kp");
            }
            return;
        }
        char addr[64];
        for (size_t d = 0; d < D; ++d) {
            format_offset_addr(addr, sizeof(addr), base, byte_off + d * 8);
            ptx.fmt("  ld.global.nc.u64 %s, %s;\n", regs[d], addr);
            emit_canonicalize(ptx, regs[d], "%kp");
        }
    };
    auto emit_acc160_madd_ext = [&](const char* const cs[5], size_t group) {
        char addr[64];
        for (size_t d_out = 0; d_out < D; ++d_out) {
            for (size_t d_in = 0; d_in < D; ++d_in) {
                const size_t la_off = ((group * D + d_out) * D + d_in) * 8;
                format_offset_addr(addr, sizeof(addr), "%r_la", la_off);
                ptx.fmt("  ld.global.nc.u64 %%t2, %s;\n", addr);
                emit_acc160_madd(ptx, static_cast<int>(d_out), cs[d_in], "%t2");
            }
        }
    };

    // Shared emitter for node slice `[ci_begin, ci_end)`. Returns false on invalid lookup state.
    auto emit_node_range = [&](size_t ci_begin, size_t ci_end, size_t& next_root_idx,
                               bool load_delta_from_param) -> bool {
        for (size_t ci = ci_begin; ci < ci_end; ++ci) {
            const PackedIrNode& cur = comp[ci];
            const int32_t dl = loc[ci];
            const bool is_root = (cur.flags & 1U) != 0;
            const bool must_emit_val = (dl >= 0) || is_root;
            if (node_needed[ci] && must_emit_val) {
                char dst_buf[32];
                const char* dst = "%vv";
                if (dl >= 0 && static_cast<size_t>(dl) < reg_slots) {
                    snprintf(dst_buf, sizeof(dst_buf), "%%s%d", dl);
                    dst = dst_buf;
                }
                if (cur.op < 6) {
                    emit_materialize_leaf(cur, dst);
                } else {
                    const bool a_is_c = ((cur.const_mask & 1U) != 0) ||
                                        (a_def[ci] >= 0 && comp[a_def[ci]].op == 0);
                    const uint64_t a_cval = (cur.const_mask & 1U)
                        ? pool[cur.a]
                        : (a_is_c ? pool[comp[a_def[ci]].a] : 0ULL);
                    if (cur.op == 9) {
                        if (a_is_c) {
                            ptx.fmt("  mov.u64 %s, 0x%llxU;\n", dst,
                                    static_cast<unsigned long long>(goldilocks_neg_host(a_cval)));
                        } else {
                            char abuf[32];
                            const char* ar = resolve_node_reg(
                                static_cast<uint32_t>(a_def[ci]), "%va", abuf, sizeof(abuf));
                            emit_canonical_neg(ptx, dst, ar, "%kp");
                        }
                    } else {
                        const bool b_is_c = ((cur.const_mask & 2U) != 0) ||
                                            (b_def[ci] >= 0 && comp[b_def[ci]].op == 0);
                        const uint64_t b_cval = (cur.const_mask & 2U)
                            ? pool[cur.b]
                            : (b_is_c ? pool[comp[b_def[ci]].a] : 0ULL);
                        bool handled = false;
                        if (cur.op == 8) {
                            if ((a_is_c && a_cval == 0) || (b_is_c && b_cval == 0)) {
                                ptx.fmt("  mov.u64 %s, 0;\n", dst);
                                handled = true;
                            } else if (b_is_c && b_cval == 1 && !a_is_c) {
                                char abuf[32];
                                const char* ar = resolve_node_reg(
                                    static_cast<uint32_t>(a_def[ci]), "%va", abuf, sizeof(abuf));
                                if (strcmp(dst, ar) != 0) ptx.fmt("  mov.u64 %s, %s;\n", dst, ar);
                                handled = true;
                            } else if (a_is_c && a_cval == 1 && !b_is_c) {
                                char bbuf[32];
                                const char* br = resolve_node_reg(
                                    static_cast<uint32_t>(b_def[ci]), "%vb", bbuf, sizeof(bbuf));
                                if (strcmp(dst, br) != 0) ptx.fmt("  mov.u64 %s, %s;\n", dst, br);
                                handled = true;
                            } else if (b_is_c && b_cval == GOLDILOCKS_P - 1 && !a_is_c) {
                                char abuf[32];
                                const char* ar = resolve_node_reg(
                                    static_cast<uint32_t>(a_def[ci]), "%va", abuf, sizeof(abuf));
                                emit_canonical_neg(ptx, dst, ar, "%kp");
                                handled = true;
                            } else if (a_is_c && a_cval == GOLDILOCKS_P - 1 && !b_is_c) {
                                char bbuf[32];
                                const char* br = resolve_node_reg(
                                    static_cast<uint32_t>(b_def[ci]), "%vb", bbuf, sizeof(bbuf));
                                emit_canonical_neg(ptx, dst, br, "%kp");
                                handled = true;
                            }
                        } else if (cur.op == 6) {
                            if (b_is_c && b_cval == 0 && !a_is_c) {
                                char abuf[32];
                                const char* ar = resolve_node_reg(
                                    static_cast<uint32_t>(a_def[ci]), "%va", abuf, sizeof(abuf));
                                if (strcmp(dst, ar) != 0) ptx.fmt("  mov.u64 %s, %s;\n", dst, ar);
                                handled = true;
                            } else if (a_is_c && a_cval == 0 && !b_is_c) {
                                char bbuf[32];
                                const char* br = resolve_node_reg(
                                    static_cast<uint32_t>(b_def[ci]), "%vb", bbuf, sizeof(bbuf));
                                if (strcmp(dst, br) != 0) ptx.fmt("  mov.u64 %s, %s;\n", dst, br);
                                handled = true;
                            }
                        } else if (cur.op == 7) {
                            if (b_is_c && b_cval == 0 && !a_is_c) {
                                char abuf[32];
                                const char* ar = resolve_node_reg(
                                    static_cast<uint32_t>(a_def[ci]), "%va", abuf, sizeof(abuf));
                                if (strcmp(dst, ar) != 0) ptx.fmt("  mov.u64 %s, %s;\n", dst, ar);
                                handled = true;
                            } else if (a_is_c && a_cval == 0 && !b_is_c) {
                                char bbuf[32];
                                const char* br = resolve_node_reg(
                                    static_cast<uint32_t>(b_def[ci]), "%vb", bbuf, sizeof(bbuf));
                                emit_canonical_neg(ptx, dst, br, "%kp");
                                handled = true;
                            }
                        }
                        if (!handled) {
                            char abuf[32], bbuf[32];
                            const char* ar = "%va";
                            if (a_is_c) {
                                ptx.fmt("  mov.u64 %%va, 0x%llxU;\n",
                                        static_cast<unsigned long long>(a_cval));
                            } else {
                                ar = resolve_node_reg(
                                    static_cast<uint32_t>(a_def[ci]), "%va", abuf, sizeof(abuf));
                            }
                            const char* br = "%vb";
                            if (b_is_c) {
                                ptx.fmt("  mov.u64 %%vb, 0x%llxU;\n",
                                        static_cast<unsigned long long>(b_cval));
                            } else {
                                br = resolve_node_reg(
                                    static_cast<uint32_t>(b_def[ci]), "%vb", bbuf, sizeof(bbuf));
                            }
                            if (cur.op == 8) {
                                emit_canonical_mul(
                                    ptx, dst, ar, br, "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
                            } else if (cur.op == 6) {
                                emit_canonical_add(ptx, dst, ar, br, "%t0", "%kp", "%ke");
                            } else {
                                emit_canonical_sub(ptx, dst, ar, br, "%ke");
                            }
                        }
                    }
                }
                if (dl >= static_cast<int32_t>(reg_slots)) {
                    emit_mem_store(static_cast<size_t>(dl) - reg_slots, dst);
                }
                if (is_root) {
                    char addr[64];
                    for (size_t d = 0; d < D; ++d) {
                        format_offset_addr(addr, sizeof(addr), "%r_ra", (next_root_idx * D + d) * 8);
                        ptx.fmt("  ld.global.nc.u64 %%t2, %s;\n", addr);
                        emit_acc160_madd(ptx, static_cast<int>(d), dst, "%t2");
                    }
                    ++next_root_idx;
                }
            }

            const uint32_t beg = lk_start[ci];
            const uint32_t end = beg + lk_len[ci];
            if (beg < end) {
                emit_canonical_load_ext(LB_REGS, "%r_pub", 0);
                emit_canonical_load_ext(LG_REGS, "%r_pub", D * 8);
                for (uint32_t l = beg; l < end; ++l) {
                    const QuotientLookup& lk = jit_lookups[l];
                    if (lk.arg_count == 0) {
                        for (size_t d = 0; d < D; ++d) {
                            ptx.fmt("  mov.u64 %s, 0;\n", LF_REGS[d]);
                        }
                    } else {
                        for (uint32_t k = lk.arg_count; k > 0; --k) {
                            const uint32_t ad = static_cast<uint32_t>(
                                lk_arg_def[static_cast<size_t>(lk.arg_start) + (k - 1)]);
                            char abuf[32];
                            const char* ar = resolve_node_reg(ad, "%lm0", abuf, sizeof(abuf));
                            if (k == lk.arg_count) {
                                ptx.fmt("  mov.u64 %%lf0, %s;\n", ar);
                                if (lk.arg_count == 1) {
                                    for (size_t d = 1; d < D; ++d) {
                                        ptx.fmt("  mov.u64 %s, 0;\n", LF_REGS[d]);
                                    }
                                }
                            } else if (k + 1 == lk.arg_count) {
                                // First Horner step multiplies a base-field scalar `(%lf0, 0, ..., 0)`
                                // by `gamma`: `D` inline scalar multiplies instead of an outlined
                                // extension-field ABI call (5x fewer muls + zero ABI spill for Ext5!).
                                for (size_t d = D; d-- > 0;) {
                                    emit_canonical_mul(
                                        ptx, LF_REGS[d], "%lf0", LG_REGS[d],
                                        "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
                                }
                                emit_canonical_add(ptx, "%lf0", "%lf0", ar, "%t0", "%kp", "%ke");
                            } else {
                                emit_ext_mul_call(LF_REGS, LF_REGS, LG_REGS);
                                emit_canonical_add(ptx, "%lf0", "%lf0", ar, "%t0", "%kp", "%ke");
                            }
                        }
                    }
                    for (size_t d = 0; d < D; ++d) {
                        emit_canonical_add(ptx, LF_REGS[d], LF_REGS[d], LB_REGS[d], "%t0", "%kp", "%ke");
                    }
                    char mbuf[32];
                    const char* mr = resolve_node_reg(
                        static_cast<uint32_t>(lk_mult_def[l]), "%lm0", mbuf, sizeof(mbuf));
                    if (lk.flags & QUOTIENT_LOOKUP_FIRST) {
                        for (size_t d = 0; d < D; ++d) {
                            ptx.fmt("  mov.u64 %s, %s;\n", LP_REGS[d], LF_REGS[d]);
                        }
                        ptx.fmt("  mov.u64 %%lr0, %s;\n", mr);
                        for (size_t d = 1; d < D; ++d) {
                            ptx.fmt("  mov.u64 %s, 0;\n", LR_REGS[d]);
                        }
                    } else {
                        if (lk.state_slot != QUOTIENT_NO_SLOT) {
                            if (group_state_mem[lk.group] < 0) return false;
                            const size_t sb = static_cast<size_t>(group_state_mem[lk.group]);
                            for (size_t d = 0; d < D; ++d) emit_mem_load(LP_REGS[d], sb + d);
                            for (size_t d = 0; d < D; ++d) emit_mem_load(LR_REGS[d], sb + D + d);
                        }
                        const bool prev_was_first_in_group =
                            (l > beg) && (lk.state_slot == QUOTIENT_NO_SLOT) &&
                            ((jit_lookups[l - 1].flags & QUOTIENT_LOOKUP_FIRST) != 0) &&
                            (jit_lookups[l - 1].group == lk.group);
                        if (prev_was_first_in_group) {
                            // `LR_REGS` is base-field `(%lr0, 0, ..., 0)` from the immediately
                            // preceding `QUOTIENT_LOOKUP_FIRST` entry in this group.
                            for (size_t d = 0; d < D; ++d) {
                                emit_canonical_mul(
                                    ptx, LT_REGS[d], "%lr0", LF_REGS[d],
                                    "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
                            }
                        } else {
                            emit_ext_mul_call(LT_REGS, LR_REGS, LF_REGS);
                        }
                        for (size_t d = 0; d < D; ++d) {
                            emit_canonical_mul(
                                ptx, LS_REGS[d], LP_REGS[d], mr, "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
                            emit_canonical_add(ptx, LR_REGS[d], LT_REGS[d], LS_REGS[d], "%t0", "%kp", "%ke");
                        }
                        emit_ext_mul_call(LP_REGS, LP_REGS, LF_REGS);
                    }
                    if (lk.flags & QUOTIENT_LOOKUP_LAST) {
                        const size_t g = lk.group;
                        emit_canonical_load_ext(LS_REGS, "%r_s2cur", g * D * 8,
                                                s2_cm ? "%r_s2cs32" : nullptr);
                        if (g + 1 < groups) {
                            emit_canonical_load_ext(LT_REGS, "%r_s2cur", (g + 1) * D * 8,
                                                    s2_cm ? "%r_s2cs32" : nullptr);
                        } else {
                            if (load_delta_from_param) {
                                ptx.line("  ld.param.u64 %vb, [p_delta];");
                            }
                            const char* delta_base = load_delta_from_param ? "%vb" : "%r_delta";
                            char addr[64];
                            for (size_t d = 0; d < D; ++d) {
                                format_offset_addr(addr, sizeof(addr), delta_base, d * 8);
                                ptx.fmt("  ld.global.nc.u64 %%va, %s;\n", addr);
                                emit_canonicalize(ptx, "%va", "%kp");
                                emit_canonical_mul(
                                    ptx, LT_REGS[d], "%va", "%r_slast", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
                                if (s2_cm) {
                                    if (d == 0) {
                                        ptx.line("  ld.global.nc.u64 %va, [%r_s2next];");
                                    } else {
                                        ptx.fmt("  mul.wide.u32 %%t0, %%r_s2cs32, %zuU;\n", d);
                                        ptx.line("  add.u64 %t0, %r_s2next, %t0;");
                                        ptx.line("  ld.global.nc.u64 %va, [%t0];");
                                    }
                                } else {
                                    format_offset_addr(addr, sizeof(addr), "%r_s2next", d * 8);
                                    ptx.fmt("  ld.global.nc.u64 %%va, %s;\n", addr);
                                }
                                emit_canonicalize(ptx, "%va", "%kp");
                                emit_canonical_add(ptx, LT_REGS[d], "%va", LT_REGS[d], "%t0", "%kp", "%ke");
                            }
                        }
                        for (size_t d = 0; d < D; ++d) {
                            emit_canonical_sub(ptx, LS_REGS[d], LT_REGS[d], LS_REGS[d], "%ke");
                        }
                        emit_ext_mul_call(LT_REGS, LP_REGS, LS_REGS);
                        for (size_t d = 0; d < D; ++d) {
                            emit_canonical_sub(ptx, LT_REGS[d], LT_REGS[d], LR_REGS[d], "%ke");
                        }
                        emit_acc160_madd_ext(LT_REGS, g);
                    } else if (lk.state_slot != QUOTIENT_NO_SLOT) {
                        const size_t sb = static_cast<size_t>(group_state_mem[lk.group]);
                        for (size_t d = 0; d < D; ++d) emit_mem_store(sb + d, LP_REGS[d]);
                        for (size_t d = 0; d < D; ++d) emit_mem_store(sb + D + d, LR_REGS[d]);
                    }
                }
            }
        }
        return true;
    };

    // Build chunk `.visible .func` list when `chunked == true`.
    struct ChunkParamDesc {
        const char* param_name;
        const char* reg_name;
        bool is_u32 = false;
    };
    std::vector<ChunkParamDesc> chunk_params;
    std::vector<size_t> active_chunk_ids;
    if (chunked) {
        if (unique_root_count > 0) chunk_params.push_back({"cp_ra", "%r_ra", false});
        if (lookup_count > 0) chunk_params.push_back({"cp_la", "%r_la", false});
        if (uses_prep_cur) chunk_params.push_back({"cp_pcur", "%r_pcur", false});
        if (uses_prep_next) chunk_params.push_back({"cp_pnext", "%r_pnext", false});
        if (need_pcs) chunk_params.push_back({"cp_pcs", "%r_pcs32", true});
        if (uses_main_cur) chunk_params.push_back({"cp_mcur", "%r_mcur", false});
        if (uses_main_next) chunk_params.push_back({"cp_mnext", "%r_mnext", false});
        if (need_mcs) chunk_params.push_back({"cp_mcs", "%r_mcs32", true});
        if (uses_s2_cur) chunk_params.push_back({"cp_s2cur", "%r_s2cur", false});
        if (uses_s2_next) chunk_params.push_back({"cp_s2next", "%r_s2next", false});
        if (need_s2cs) chunk_params.push_back({"cp_s2cs", "%r_s2cs32", true});
        if (uses_pub) chunk_params.push_back({"cp_pub", "%r_pub", false});
        if (uses_delta && lookup_count > 0) chunk_params.push_back({"cp_delta", "%r_delta", false});
        if constexpr (D == 2) {
            if (lookup_count > 0) chunk_params.push_back({"cp_ext_w", "%r_ext_w", false});
        }
        if (uses_sel_first) chunk_params.push_back({"cp_sfirst", "%r_sfirst", false});
        if (uses_sel_last) chunk_params.push_back({"cp_slast", "%r_slast", false});
        if (uses_sel_trans) chunk_params.push_back({"cp_strans", "%r_strans", false});
        chunk_params.push_back({"cp_mbase", "%r_mbase", false});
    }

    auto emit_chunk_func = [&](const ActiveChunkInfo& ac, size_t& chunk_root_cursor) -> bool {
        ptx.fmt(".visible .func chunk_%zu(\n", ac.id);
        for (size_t pi = 0; pi < chunk_params.size(); ++pi) {
            ptx.fmt("    .param %s %s%s\n",
                    chunk_params[pi].is_u32 ? ".b32" : ".b64",
                    chunk_params[pi].param_name,
                    (pi + 1 < chunk_params.size()) ? "," : "");
        }
        ptx.line(") {");
        ptx.line("  .reg .pred %p0, %p1;");
        ptx.line("  .reg .u64 %kp, %ke, %t0, %t1, %t2, %tl, %th, %va, %vb, %vv;");
        for (const auto& cp : chunk_params) {
            ptx.fmt("  .reg %s %s;\n", cp.is_u32 ? ".u32" : ".u64", cp.reg_name);
        }
        if (ac.touches_acc) {
            if constexpr (D == 2) {
                ptx.line("  .reg .u64 %acc0_lo, %acc0_hi, %acc1_lo, %acc1_hi;");
                ptx.line("  .reg .u32 %acc0_c, %acc1_c;");
            } else if constexpr (D == 3) {
                ptx.line("  .reg .u64 %acc0_lo, %acc0_hi, %acc1_lo, %acc1_hi, %acc2_lo, %acc2_hi;");
                ptx.line("  .reg .u32 %acc0_c, %acc1_c, %acc2_c;");
            } else {
                ptx.line("  .reg .u64 %acc0_lo, %acc0_hi, %acc1_lo, %acc1_hi, %acc2_lo, %acc2_hi, %acc3_lo, %acc3_hi, %acc4_lo, %acc4_hi;");
                ptx.line("  .reg .u32 %acc0_c, %acc1_c, %acc2_c, %acc3_c, %acc4_c;");
            }
        }
        if (ac.max_reg > 0) {
            ptx.fmt("  .reg .u64 %%s<%zu>;\n", ac.max_reg);
        }
        if (ac.has_lookups) {
            if constexpr (D == 2) {
                ptx.line("  .reg .u64 %lb0, %lb1, %lg0, %lg1, %lf0, %lf1, %lp0, %lp1, %lr0, %lr1, %ls0, %ls1, %lt0, %lt1, %lm0;");
            } else if constexpr (D == 3) {
                ptx.line("  .reg .u64 %lb0, %lb1, %lb2, %lg0, %lg1, %lg2, %lf0, %lf1, %lf2, %lp0, %lp1, %lp2, %lr0, %lr1, %lr2, %ls0, %ls1, %ls2, %lt0, %lt1, %lt2, %lm0;");
            } else {
                ptx.line("  .reg .u64 %lb0, %lb1, %lb2, %lb3, %lb4, %lg0, %lg1, %lg2, %lg3, %lg4;");
                ptx.line("  .reg .u64 %lf0, %lf1, %lf2, %lf3, %lf4, %lp0, %lp1, %lp2, %lp3, %lp4;");
                ptx.line("  .reg .u64 %lr0, %lr1, %lr2, %lr3, %lr4, %ls0, %ls1, %ls2, %ls3, %ls4;");
                ptx.line("  .reg .u64 %lt0, %lt1, %lt2, %lt3, %lt4, %lm0;");
            }
        }
        ptx.line("  mov.u64 %kp, 0xffffffff00000001U;");
        ptx.line("  mov.u64 %ke, 0x00000000ffffffffU;");
        for (const auto& cp : chunk_params) {
            ptx.fmt("  ld.param.%s %s, [%s];\n",
                    cp.is_u32 ? "u32" : "u64", cp.reg_name, cp.param_name);
        }
        if (ac.touches_acc) {
            for (size_t d = 0; d < D; ++d) {
                char reg_lo[20], reg_hi[20];
                snprintf(reg_lo, sizeof(reg_lo), "%%acc%zu_lo", d);
                snprintf(reg_hi, sizeof(reg_hi), "%%acc%zu_hi", d);
                emit_mem_load(reg_lo, acc_mem_base + 3 * d + 0);
                emit_mem_load(reg_hi, acc_mem_base + 3 * d + 1);
                emit_mem_load("%t0", acc_mem_base + 3 * d + 2);
                ptx.fmt("  cvt.u32.u64 %%acc%zu_c, %%t0;\n", d);
            }
        }
        if (!emit_node_range(ac.begin, ac.end, chunk_root_cursor, false)) {
            return false;
        }
        if (ac.touches_acc) {
            for (size_t d = 0; d < D; ++d) {
                char reg_lo[20], reg_hi[20];
                snprintf(reg_lo, sizeof(reg_lo), "%%acc%zu_lo", d);
                snprintf(reg_hi, sizeof(reg_hi), "%%acc%zu_hi", d);
                emit_mem_store(acc_mem_base + 3 * d + 0, reg_lo);
                emit_mem_store(acc_mem_base + 3 * d + 1, reg_hi);
                ptx.fmt("  cvt.u64.u32 %%t0, %%acc%zu_c;\n", d);
                emit_mem_store(acc_mem_base + 3 * d + 2, "%t0");
            }
        }
        ptx.line("  ret;");
        ptx.line("}");
        ptx.line("");
        return true;
    };

    if (multi_stage) {
        // Weight lookup-heavy chunks by 64x per lookup so every stage has ~1.5-2.5 MB
        // PTX and compiles cleanly in ~4-10 seconds in parallel under `ptxas -O1`.
        std::vector<std::pair<size_t, size_t>> stage_ranges;
        for (size_t sb = 0; sb < active_chunks.size();) {
            size_t se = sb;
            size_t w = 0;
            while (se < active_chunks.size() && (se - sb) < JIT_CHUNKS_PER_STAGE) {
                const auto& ac = active_chunks[se];
                const size_t cw = (ac.end - ac.begin) + ac.lookup_count * 64;
                if (se > sb && w + cw > JIT_STAGE_WEIGHT_LIMIT) break;
                w += cw;
                ++se;
            }
            stage_ranges.push_back({sb, se});
            sb = se;
        }
        const size_t num_stages = stage_ranges.size();
        entry->stage_ptx_sources.reserve(num_stages);
        entry->stage_ptx_hash0.reserve(num_stages);
        entry->stage_ptx_hash1.reserve(num_stages);
        uint64_t combined_ph0 = mix64(0x70747838ULL ^ num_stages);
        uint64_t combined_ph1 = mix64(0x637562696fULL ^ static_cast<uint64_t>(D));
        size_t chunk_root_cursor = 0;

        for (size_t s = 0; s < num_stages; ++s) {
            const size_t sb = stage_ranges[s].first;
            const size_t se = stage_ranges[s].second;
            const bool is_first = (s == 0);
            const bool is_last = (s + 1 == num_stages);
            bool stage_has_lookups = false;
            for (size_t k = sb; k < se; ++k) {
                if (active_chunks[k].has_lookups) stage_has_lookups = true;
            }

            ptx.s.clear();
            ptx.reserve((se - sb) * chunk_size * 280 + 8192);
            ptx.line(".version 7.0");
            ptx.line(".target sm_70");
            ptx.line(".address_size 64");
            ptx.line("");
            if (stage_has_lookups) {
                if constexpr (D == 2) {
                    emit_ext2_mul_func(ptx);
                } else if constexpr (D == 3) {
                    emit_ext3_mul_func(ptx);
                } else {
                    emit_ext5_mul_func(ptx);
                }
                ptx.line("");
            }
            for (size_t k = sb; k < se; ++k) {
                if (!emit_chunk_func(active_chunks[k], chunk_root_cursor)) {
                    return entry;
                }
            }

            ptx.line(".visible .entry quotient_jit_kernel(");
            ptx.line("    .param .u64 p_output,");
            ptx.line("    .param .u64 p_root_alpha,");
            ptx.line("    .param .u64 p_lookup_alpha,");
            ptx.line("    .param .u64 p_prep_vals,");
            ptx.line("    .param .u64 p_prep_width,");
            ptx.line("    .param .u64 p_main_vals,");
            ptx.line("    .param .u64 p_main_width,");
            ptx.line("    .param .u64 p_s2_vals,");
            ptx.line("    .param .u64 p_s2_width,");
            ptx.line("    .param .u64 p_publics,");
            ptx.line("    .param .u64 p_selectors,");
            ptx.line("    .param .u64 p_delta,");
            ptx.line("    .param .u64 p_ext_w,");
            ptx.line("    .param .u64 p_quotient_size,");
            ptx.line("    .param .u64 p_next_step,");
            ptx.line("    .param .u64 p_global_scratch,");
            ptx.line("    .param .u64 p_work_start,");
            ptx.line("    .param .u64 p_work_count");
            ptx.line(") {");

            ptx.line("  .reg .pred %p0, %p1, %p_zlog;");
            ptx.line("  .reg .u32 %utid, %uctaid, %ulog, %ursh;");
            ptx.line("  .reg .u64 %kp, %ke, %t0, %t1, %t2, %tl, %th, %va, %vb, %vv;");
            ptx.line("  .reg .u64 %r_wrow, %r_sr, %r_row, %r_nr;");
            if (unique_root_count > 0) ptx.line("  .reg .u64 %r_ra;");
            ptx.line("  .reg .u64 %r_la;");
            if (uses_pub) ptx.line("  .reg .u64 %r_pub;");
            if (uses_delta && lookup_count > 0) ptx.line("  .reg .u64 %r_delta;");
            if constexpr (D == 2) {
                if (lookup_count > 0) ptx.line("  .reg .u64 %r_ext_w;");
            }
            if (is_last) {
                if constexpr (D == 2) {
                    ptx.line("  .reg .u64 %acc0_lo, %acc0_hi, %acc1_lo, %acc1_hi;");
                    ptx.line("  .reg .u32 %acc0_c, %acc1_c;");
                    if (lookup_count == 0) ptx.line("  .reg .u64 %ls0, %ls1, %lt0, %lt1;");
                } else if constexpr (D == 3) {
                    ptx.line("  .reg .u64 %acc0_lo, %acc0_hi, %acc1_lo, %acc1_hi, %acc2_lo, %acc2_hi;");
                    ptx.line("  .reg .u32 %acc0_c, %acc1_c, %acc2_c;");
                    if (lookup_count == 0) ptx.line("  .reg .u64 %ls0, %ls1, %ls2, %lt0, %lt1, %lt2;");
                } else {
                    ptx.line("  .reg .u64 %acc0_lo, %acc0_hi, %acc1_lo, %acc1_hi, %acc2_lo, %acc2_hi, %acc3_lo, %acc3_hi, %acc4_lo, %acc4_hi;");
                    ptx.line("  .reg .u32 %acc0_c, %acc1_c, %acc2_c, %acc3_c, %acc4_c;");
                    if (lookup_count == 0) {
                        ptx.line("  .reg .u64 %ls0, %ls1, %ls2, %ls3, %ls4, %lt0, %lt1, %lt2, %lt3, %lt4;");
                    }
                }
            }
            if (uses_prep_cur) ptx.line("  .reg .u64 %r_pcur;");
            if (uses_prep_next) ptx.line("  .reg .u64 %r_pnext;");
            if (need_pcs) ptx.line("  .reg .u32 %r_pcs32;");
            if (uses_main_cur) ptx.line("  .reg .u64 %r_mcur;");
            if (uses_main_next) ptx.line("  .reg .u64 %r_mnext;");
            if (need_mcs) ptx.line("  .reg .u32 %r_mcs32;");
            if (uses_s2_cur) ptx.line("  .reg .u64 %r_s2cur;");
            if (uses_s2_next) ptx.line("  .reg .u64 %r_s2next;");
            if (need_s2cs) ptx.line("  .reg .u32 %r_s2cs32;");
            if (uses_sel_first) ptx.line("  .reg .u64 %r_sfirst;");
            if (uses_sel_last) ptx.line("  .reg .u64 %r_slast;");
            if (uses_sel_trans) ptx.line("  .reg .u64 %r_strans;");
            ptx.line("  .reg .u64 %r_mbase;");

            ptx.line("  mov.u64 %kp, 0xffffffff00000001U;");
            ptx.line("  mov.u64 %ke, 0x00000000ffffffffU;");
            ptx.line("  mov.u32 %utid, %tid.x;");
            ptx.line("  mov.u32 %uctaid, %ctaid.x;");
            ptx.line("  cvt.u64.u32 %va, %utid;");
            ptx.line("  cvt.u64.u32 %vb, %uctaid;");
            ptx.fmt("  mad.lo.u64 %%r_wrow, %%vb, %zu, %%va;\n", JIT_TILE);
            ptx.line("  ld.param.u64 %t0, [p_work_count];");
            ptx.line("  setp.ge.u64 %p0, %r_wrow, %t0;");
            ptx.line("  @%p0 bra DONE;");

            if (unique_root_count > 0) ptx.line("  ld.param.u64 %r_ra, [p_root_alpha];");
            ptx.line("  ld.param.u64 %r_la, [p_lookup_alpha];");
            if (uses_pub) ptx.line("  ld.param.u64 %r_pub, [p_publics];");
            if (uses_delta && lookup_count > 0) ptx.line("  ld.param.u64 %r_delta, [p_delta];");
            if constexpr (D == 2) {
                if (lookup_count > 0) ptx.line("  ld.param.u64 %r_ext_w, [p_ext_w];");
            }
            ptx.line("  ld.param.u64 %r_mbase, [p_global_scratch];");
            ptx.fmt("  mul.lo.u64 %%t0, %%vb, %zu;\n", jit_mem_slots * JIT_TILE);
            ptx.line("  add.u64 %t0, %t0, %va;");
            ptx.line("  shl.b64 %t0, %t0, 3;");
            ptx.line("  add.u64 %r_mbase, %r_mbase, %t0;");

            ptx.line("  ld.param.u64 %t0, [p_quotient_size];");
            ptx.line("  bfind.u64 %ulog, %t0;");
            ptx.line("  setp.eq.u32 %p_zlog, %ulog, 0;");
            ptx.line("  sub.u32 %ursh, 64, %ulog;");
            ptx.line("  ld.param.u64 %t0, [p_work_start];");
            ptx.line("  add.u64 %r_sr, %t0, %r_wrow;");
            ptx.line("  brev.b64 %t0, %r_sr;");
            ptx.line("  shr.u64 %r_row, %t0, %ursh;");
            ptx.line("  @%p_zlog mov.u64 %r_row, 0;");
            ptx.line("  ld.param.u64 %t1, [p_next_step];");
            ptx.line("  ld.param.u64 %t2, [p_quotient_size];");
            ptx.line("  sub.u64 %t2, %t2, 1;");
            ptx.line("  add.u64 %t0, %r_row, %t1;");
            ptx.line("  and.b64 %t0, %t0, %t2;");
            ptx.line("  brev.b64 %t0, %t0;");
            ptx.line("  shr.u64 %r_nr, %t0, %ursh;");
            ptx.line("  @%p_zlog mov.u64 %r_nr, 0;");

            auto emit_stage_row_ptr = [&](const char* dst, const char* vals_param, const char* width_param, const char* row_reg, bool is_cm) {
                ptx.fmt("  ld.param.u64 %%t1, [%s];\n", vals_param);
                if (is_cm) {
                    ptx.fmt("  shl.b64 %%t0, %s, 3;\n", row_reg);
                } else {
                    ptx.fmt("  ld.param.u64 %%t2, [%s];\n", width_param);
                    ptx.fmt("  mul.lo.u64 %%t0, %s, %%t2;\n", row_reg);
                    ptx.line("  shl.b64 %t0, %t0, 3;");
                }
                ptx.fmt("  add.u64 %s, %%t1, %%t0;\n", dst);
            };
            if (need_pcs) {
                ptx.line("  ld.param.u64 %t0, [p_prep_width];");
                ptx.line("  cvt.u32.u64 %r_pcs32, %t0;");
                ptx.line("  shl.b32 %r_pcs32, %r_pcs32, 3;");
            }
            if (need_mcs) {
                ptx.line("  ld.param.u64 %t0, [p_main_width];");
                ptx.line("  cvt.u32.u64 %r_mcs32, %t0;");
                ptx.line("  shl.b32 %r_mcs32, %r_mcs32, 3;");
            }
            if (need_s2cs) {
                ptx.line("  ld.param.u64 %t0, [p_s2_width];");
                ptx.line("  cvt.u32.u64 %r_s2cs32, %t0;");
                ptx.line("  shl.b32 %r_s2cs32, %r_s2cs32, 3;");
            }
            if (uses_prep_cur) emit_stage_row_ptr("%r_pcur", "p_prep_vals", "p_prep_width", "%r_sr", prep_cm);
            if (uses_prep_next) emit_stage_row_ptr("%r_pnext", "p_prep_vals", "p_prep_width", "%r_nr", prep_cm);
            if (uses_main_cur) emit_stage_row_ptr("%r_mcur", "p_main_vals", "p_main_width", "%r_sr", main_cm);
            if (uses_main_next) emit_stage_row_ptr("%r_mnext", "p_main_vals", "p_main_width", "%r_nr", main_cm);
            if (uses_s2_cur) emit_stage_row_ptr("%r_s2cur", "p_s2_vals", "p_s2_width", "%r_sr", s2_cm);
            if (uses_s2_next) emit_stage_row_ptr("%r_s2next", "p_s2_vals", "p_s2_width", "%r_nr", s2_cm);

            if (uses_sel_first || uses_sel_last || uses_sel_trans) {
                ptx.line("  ld.param.u64 %t1, [p_selectors];");
                ptx.line("  shl.b64 %t0, %r_sr, 3;");
                ptx.line("  add.u64 %t1, %t1, %t0;");
                if (uses_sel_first) ptx.line("  ld.global.nc.u64 %r_sfirst, [%t1];");
                if (uses_sel_last || uses_sel_trans) {
                    ptx.line("  ld.param.u64 %t2, [p_quotient_size];");
                    ptx.line("  shl.b64 %t2, %t2, 3;");
                    ptx.line("  add.u64 %t1, %t1, %t2;");
                    if (uses_sel_last) ptx.line("  ld.global.nc.u64 %r_slast, [%t1];");
                    if (uses_sel_trans) {
                        ptx.line("  add.u64 %t1, %t1, %t2;");
                        ptx.line("  ld.global.nc.u64 %r_strans, [%t1];");
                    }
                }
            }

            if (is_first) {
                ptx.line("  mov.u64 %t0, 0;");
                for (size_t k = 0; k < 3 * D; ++k) {
                    emit_mem_store(acc_mem_base + k, "%t0");
                }
            }
            for (size_t k = sb; k < se; ++k) {
                ptx.line("  {");
                for (size_t pi = 0; pi < chunk_params.size(); ++pi) {
                    ptx.fmt("    .param %s ca%zu;\n",
                            chunk_params[pi].is_u32 ? ".b32" : ".b64", pi);
                }
                for (size_t pi = 0; pi < chunk_params.size(); ++pi) {
                    ptx.fmt("    st.param.%s [ca%zu], %s;\n",
                            chunk_params[pi].is_u32 ? "u32" : "u64", pi, chunk_params[pi].reg_name);
                }
                ptx.fmt("    call.uni chunk_%zu, (", active_chunks[k].id);
                for (size_t pi = 0; pi < chunk_params.size(); ++pi) {
                    ptx.fmt("ca%zu%s", pi, (pi + 1 < chunk_params.size()) ? ", " : "");
                }
                ptx.line(");");
                ptx.line("  }");
            }
            if (is_last) {
                for (size_t d = 0; d < D; ++d) {
                    char reg_lo[20], reg_hi[20];
                    snprintf(reg_lo, sizeof(reg_lo), "%%acc%zu_lo", d);
                    snprintf(reg_hi, sizeof(reg_hi), "%%acc%zu_hi", d);
                    emit_mem_load(reg_lo, acc_mem_base + 3 * d + 0);
                    emit_mem_load(reg_hi, acc_mem_base + 3 * d + 1);
                    emit_mem_load("%t0", acc_mem_base + 3 * d + 2);
                    ptx.fmt("  cvt.u32.u64 %%acc%zu_c, %%t0;\n", d);
                }
                if (lookup_count == 0) {
                    emit_canonical_load_ext(LS_REGS, "%r_s2cur", 0, s2_cm ? "%r_s2cs32" : nullptr);
                    emit_canonical_load_ext(LT_REGS, "%r_s2next", 0, s2_cm ? "%r_s2cs32" : nullptr);
                    ptx.line("  ld.param.u64 %vv, [p_delta];");
                    char addr[64];
                    for (size_t d = 0; d < D; ++d) {
                        emit_canonical_sub(ptx, LT_REGS[d], LT_REGS[d], LS_REGS[d], "%ke");
                        format_offset_addr(addr, sizeof(addr), "%vv", d * 8);
                        ptx.fmt("  ld.global.nc.u64 %%va, %s;\n", addr);
                        emit_canonicalize(ptx, "%va", "%kp");
                        emit_canonical_mul(
                            ptx, "%vb", "%va", "%r_slast", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
                        emit_canonical_add(ptx, LT_REGS[d], LT_REGS[d], "%vb", "%t0", "%kp", "%ke");
                    }
                    emit_acc160_madd_ext(LT_REGS, 0);
                }
                ptx.line("  ld.param.u64 %t1, [p_quotient_size];");
                ptx.line("  ld.param.u64 %t2, [p_selectors];");
                ptx.line("  mad.lo.u64 %t0, %t1, 3, %r_sr;");
                ptx.line("  shl.b64 %t0, %t0, 3;");
                ptx.line("  add.u64 %t0, %t2, %t0;");
                ptx.line("  ld.global.nc.u64 %vv, [%t0];");
                ptx.line("  ld.param.u64 %t1, [p_output];");
                ptx.fmt("  mul.lo.u64 %%t0, %%r_row, %zu;\n", D);
                ptx.line("  shl.b64 %t0, %t0, 3;");
                ptx.line("  add.u64 %va, %t1, %t0;");
                for (size_t d = 0; d < D; ++d) {
                    char lo_reg[16], hi_reg[16], c_reg[16], addr[32];
                    snprintf(lo_reg, sizeof(lo_reg), "%%acc%zu_lo", d);
                    snprintf(hi_reg, sizeof(hi_reg), "%%acc%zu_hi", d);
                    snprintf(c_reg, sizeof(c_reg), "%%acc%zu_c", d);
                    emit_reduce128(ptx, "%vb", lo_reg, hi_reg, "%t0", "%t1", "%t2", "%kp", "%ke");
                    ptx.fmt("  cvt.u64.u32 %%t0, %s;\n", c_reg);
                    ptx.line("  shl.b64 %t0, %t0, 32;");
                    emit_canonical_sub(ptx, "%vb", "%vb", "%t0", "%ke");
                    emit_canonical_mul(
                        ptx, "%vb", "%vb", "%vv", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
                    format_offset_addr(addr, sizeof(addr), "%va", d * 8);
                    ptx.fmt("  st.global.u64 %s, %%vb;\n", addr);
                }
            }
            ptx.line("DONE:");
            ptx.line("  ret;");
            ptx.line("}");

            uint64_t sph0 = mix64(0x70747837ULL ^ ptx.s.size() ^ (s << 32));
            uint64_t sph1 = mix64(0x637562696eULL ^ static_cast<uint64_t>(D) ^ (s << 16));
            hash_bytes(sph0, sph1, ptx.s.data(), ptx.s.size());
            combined_ph0 = mix64(combined_ph0 ^ sph0);
            combined_ph1 = mix64(combined_ph1 ^ sph1);
            entry->stage_ptx_hash0.push_back(sph0);
            entry->stage_ptx_hash1.push_back(sph1);
            entry->stage_ptx_sources.push_back(std::move(ptx.s));
        }

        entry->ptx_hash0 = combined_ph0;
        entry->ptx_hash1 = combined_ph1;
        entry->node_count = node_count;
        entry->comp_count = comp_count;
        entry->chunk_count = active_chunks.size();
        entry->plan_slots = slot_count;
        entry->max_reg_used = max_reg_used;
        entry->smem_budget = smem_budget;
        entry->mem_slots = jit_mem_slots;
        entry->dynamic_shared = 0;
        entry->tile = JIT_TILE;
        entry->global = true;
        entry->state = JitState::Pending;
        return entry;
    }

    if (chunked) {
        size_t chunk_root_cursor = 0;
        for (const auto& ac : active_chunks) {
            active_chunk_ids.push_back(ac.id);
            if (!emit_chunk_func(ac, chunk_root_cursor)) {
                return entry;
            }
        }
    }

    ptx.line(".visible .entry quotient_jit_kernel(");
    ptx.line("    .param .u64 p_output,");
    ptx.line("    .param .u64 p_root_alpha,");
    ptx.line("    .param .u64 p_lookup_alpha,");
    ptx.line("    .param .u64 p_prep_vals,");
    ptx.line("    .param .u64 p_prep_width,");
    ptx.line("    .param .u64 p_main_vals,");
    ptx.line("    .param .u64 p_main_width,");
    ptx.line("    .param .u64 p_s2_vals,");
    ptx.line("    .param .u64 p_s2_width,");
    ptx.line("    .param .u64 p_publics,");
    ptx.line("    .param .u64 p_selectors,");
    ptx.line("    .param .u64 p_delta,");
    ptx.line("    .param .u64 p_ext_w,");
    ptx.line("    .param .u64 p_quotient_size,");
    ptx.line("    .param .u64 p_next_step,");
    ptx.line("    .param .u64 p_global_scratch,");
    ptx.line("    .param .u64 p_work_start,");
    ptx.line("    .param .u64 p_work_count");
    ptx.line(") {");

    ptx.line("  .reg .pred %p0, %p1, %p_zlog;");
    ptx.line("  .reg .u32 %utid, %uctaid, %unctaid, %ulog, %ursh;");
    ptx.line("  .reg .u64 %kp, %ke, %t0, %t1, %t2, %tl, %th, %va, %vb, %vv;");
    ptx.line("  .reg .u64 %r_wrow, %r_gstride, %r_sr, %r_row, %r_nr;");
    if (unique_root_count > 0) ptx.line("  .reg .u64 %r_ra;");
    ptx.line("  .reg .u64 %r_la;");
    if (uses_pub) ptx.line("  .reg .u64 %r_pub;");
    if (chunked && uses_delta && lookup_count > 0) ptx.line("  .reg .u64 %r_delta;");
    if constexpr (D == 2) {
        if (lookup_count > 0) ptx.line("  .reg .u64 %r_ext_w;");
        ptx.line("  .reg .u64 %acc0_lo, %acc0_hi, %acc1_lo, %acc1_hi;");
        ptx.line("  .reg .u32 %acc0_c, %acc1_c;");
    } else if constexpr (D == 3) {
        ptx.line("  .reg .u64 %acc0_lo, %acc0_hi, %acc1_lo, %acc1_hi, %acc2_lo, %acc2_hi;");
        ptx.line("  .reg .u32 %acc0_c, %acc1_c, %acc2_c;");
    } else {
        ptx.line("  .reg .u64 %acc0_lo, %acc0_hi, %acc1_lo, %acc1_hi, %acc2_lo, %acc2_hi, %acc3_lo, %acc3_hi, %acc4_lo, %acc4_hi;");
        ptx.line("  .reg .u32 %acc0_c, %acc1_c, %acc2_c, %acc3_c, %acc4_c;");
    }
    if (uses_prep_cur) ptx.line("  .reg .u64 %r_pcur;");
    if (uses_prep_next) ptx.line("  .reg .u64 %r_pnext;");
    if (need_pcs) ptx.line("  .reg .u32 %r_pcs32;");
    if (uses_main_cur) ptx.line("  .reg .u64 %r_mcur;");
    if (uses_main_next) ptx.line("  .reg .u64 %r_mnext;");
    if (need_mcs) ptx.line("  .reg .u32 %r_mcs32;");
    if (uses_s2_cur) ptx.line("  .reg .u64 %r_s2cur;");
    if (uses_s2_next) ptx.line("  .reg .u64 %r_s2next;");
    if (need_s2cs) ptx.line("  .reg .u32 %r_s2cs32;");
    if (uses_sel_first) ptx.line("  .reg .u64 %r_sfirst;");
    if (uses_sel_last) ptx.line("  .reg .u64 %r_slast;");
    if (uses_sel_trans) ptx.line("  .reg .u64 %r_strans;");
    if (jit_mem_slots > 0) ptx.line("  .reg .u64 %r_mbase;");
    if (!chunked && max_reg_used > 0) {
        ptx.fmt("  .reg .u64 %%s<%zu>;\n", max_reg_used);
    }
    if (!chunked && lookup_count > 0) {
        if constexpr (D == 2) {
            ptx.line("  .reg .u64 %lb0, %lb1, %lg0, %lg1, %lf0, %lf1, %lp0, %lp1, %lr0, %lr1, %ls0, %ls1, %lt0, %lt1, %lm0;");
        } else if constexpr (D == 3) {
            ptx.line("  .reg .u64 %lb0, %lb1, %lb2, %lg0, %lg1, %lg2, %lf0, %lf1, %lf2, %lp0, %lp1, %lp2, %lr0, %lr1, %lr2, %ls0, %ls1, %ls2, %lt0, %lt1, %lt2, %lm0;");
        } else {
            ptx.line("  .reg .u64 %lb0, %lb1, %lb2, %lb3, %lb4, %lg0, %lg1, %lg2, %lg3, %lg4;");
            ptx.line("  .reg .u64 %lf0, %lf1, %lf2, %lf3, %lf4, %lp0, %lp1, %lp2, %lp3, %lp4;");
            ptx.line("  .reg .u64 %lr0, %lr1, %lr2, %lr3, %lr4, %ls0, %ls1, %ls2, %ls3, %ls4;");
            ptx.line("  .reg .u64 %lt0, %lt1, %lt2, %lt3, %lt4, %lm0;");
        }
    } else if (lookup_count == 0) {
        if constexpr (D == 2) {
            ptx.line("  .reg .u64 %ls0, %ls1, %lt0, %lt1;");
        } else if constexpr (D == 3) {
            ptx.line("  .reg .u64 %ls0, %ls1, %ls2, %lt0, %lt1, %lt2;");
        } else {
            ptx.line("  .reg .u64 %ls0, %ls1, %ls2, %ls3, %ls4, %lt0, %lt1, %lt2, %lt3, %lt4;");
        }
    }

    // Load only body-hot constants/pointers once; read cold loop-boundary `.param`s
    // from constant cache inside LOOP to save ~36 registers and eliminate local spills.
    ptx.line("  mov.u64 %kp, 0xffffffff00000001U;");
    ptx.line("  mov.u64 %ke, 0x00000000ffffffffU;");
    ptx.line("  mov.u32 %utid, %tid.x;");
    ptx.line("  mov.u32 %uctaid, %ctaid.x;");
    ptx.line("  mov.u32 %unctaid, %nctaid.x;");
    ptx.line("  cvt.u64.u32 %va, %utid;");
    ptx.line("  cvt.u64.u32 %vb, %uctaid;");
    ptx.line("  cvt.u64.u32 %vv, %unctaid;");
    if (unique_root_count > 0) ptx.line("  ld.param.u64 %r_ra, [p_root_alpha];");
    ptx.line("  ld.param.u64 %r_la, [p_lookup_alpha];");
    if (uses_pub) ptx.line("  ld.param.u64 %r_pub, [p_publics];");
    if (chunked && uses_delta && lookup_count > 0) ptx.line("  ld.param.u64 %r_delta, [p_delta];");
    if constexpr (D == 2) {
        if (lookup_count > 0) ptx.line("  ld.param.u64 %r_ext_w, [p_ext_w];");
    }
    if (jit_mem_slots > 0) {
        if (use_global) {
            ptx.line("  ld.param.u64 %r_mbase, [p_global_scratch];");
            ptx.fmt("  mul.lo.u64 %%t0, %%vb, %zu;\n", jit_mem_slots * JIT_TILE);
            ptx.line("  add.u64 %t0, %t0, %va;");
            ptx.line("  shl.b64 %t0, %t0, 3;");
            ptx.line("  add.u64 %r_mbase, %r_mbase, %t0;");
        } else {
            ptx.line("  mov.u64 %r_mbase, shared_values;");
            ptx.line("  mad.lo.u64 %r_mbase, %va, 8, %r_mbase;");
        }
    }

    ptx.line("  ld.param.u64 %t0, [p_quotient_size];");
    ptx.line("  bfind.u64 %ulog, %t0;");
    ptx.line("  setp.eq.u32 %p_zlog, %ulog, 0;");
    ptx.line("  sub.u32 %ursh, 64, %ulog;");
    ptx.fmt("  mad.lo.u64 %%r_wrow, %%vb, %zu, %%va;\n", JIT_TILE);
    ptx.fmt("  mul.lo.u64 %%r_gstride, %%vv, %zu;\n", JIT_TILE);
    ptx.line("LOOP:");
    ptx.line("  ld.param.u64 %t0, [p_work_count];");
    ptx.line("  setp.ge.u64 %p0, %r_wrow, %t0;");
    ptx.line("  @%p0 bra DONE;");

    // sr = work_start + work_row; row = rev(sr); nr = rev((row + next_step) & (qsize - 1))
    ptx.line("  ld.param.u64 %t0, [p_work_start];");
    ptx.line("  add.u64 %r_sr, %t0, %r_wrow;");
    ptx.line("  brev.b64 %t0, %r_sr;");
    ptx.line("  shr.u64 %r_row, %t0, %ursh;");
    ptx.line("  @%p_zlog mov.u64 %r_row, 0;");
    ptx.line("  ld.param.u64 %t1, [p_next_step];");
    ptx.line("  ld.param.u64 %t2, [p_quotient_size];");
    ptx.line("  sub.u64 %t2, %t2, 1;");
    ptx.line("  add.u64 %t0, %r_row, %t1;");
    ptx.line("  and.b64 %t0, %t0, %t2;");
    ptx.line("  brev.b64 %t0, %t0;");
    ptx.line("  shr.u64 %r_nr, %t0, %ursh;");
    ptx.line("  @%p_zlog mov.u64 %r_nr, 0;");

    if (need_pcs) {
        ptx.line("  ld.param.u64 %t0, [p_prep_width];");
        ptx.line("  cvt.u32.u64 %r_pcs32, %t0;");
        ptx.line("  shl.b32 %r_pcs32, %r_pcs32, 3;");
    }
    if (need_mcs) {
        ptx.line("  ld.param.u64 %t0, [p_main_width];");
        ptx.line("  cvt.u32.u64 %r_mcs32, %t0;");
        ptx.line("  shl.b32 %r_mcs32, %r_mcs32, 3;");
    }
    if (need_s2cs) {
        ptx.line("  ld.param.u64 %t0, [p_s2_width];");
        ptx.line("  cvt.u32.u64 %r_s2cs32, %t0;");
        ptx.line("  shl.b32 %r_s2cs32, %r_s2cs32, 3;");
    }
    auto emit_row_ptr_from_param = [&](const char* dst, const char* vals_param, const char* width_param, const char* row_reg, bool is_cm) {
        ptx.fmt("  ld.param.u64 %%t1, [%s];\n", vals_param);
        if (is_cm) {
            ptx.fmt("  shl.b64 %%t0, %s, 3;\n", row_reg);
        } else {
            ptx.fmt("  ld.param.u64 %%t2, [%s];\n", width_param);
            ptx.fmt("  mul.lo.u64 %%t0, %s, %%t2;\n", row_reg);
            ptx.line("  shl.b64 %t0, %t0, 3;");
        }
        ptx.fmt("  add.u64 %s, %%t1, %%t0;\n", dst);
    };
    if (uses_prep_cur) emit_row_ptr_from_param("%r_pcur", "p_prep_vals", "p_prep_width", "%r_sr", prep_cm);
    if (uses_prep_next) emit_row_ptr_from_param("%r_pnext", "p_prep_vals", "p_prep_width", "%r_nr", prep_cm);
    if (uses_main_cur) emit_row_ptr_from_param("%r_mcur", "p_main_vals", "p_main_width", "%r_sr", main_cm);
    if (uses_main_next) emit_row_ptr_from_param("%r_mnext", "p_main_vals", "p_main_width", "%r_nr", main_cm);
    if (uses_s2_cur) emit_row_ptr_from_param("%r_s2cur", "p_s2_vals", "p_s2_width", "%r_sr", s2_cm);
    if (uses_s2_next) emit_row_ptr_from_param("%r_s2next", "p_s2_vals", "p_s2_width", "%r_nr", s2_cm);

    if (uses_sel_first || uses_sel_last || uses_sel_trans) {
        ptx.line("  ld.param.u64 %t1, [p_selectors];");
        ptx.line("  shl.b64 %t0, %r_sr, 3;");
        ptx.line("  add.u64 %t1, %t1, %t0;");
        if (uses_sel_first) ptx.line("  ld.global.nc.u64 %r_sfirst, [%t1];");
        if (uses_sel_last || uses_sel_trans) {
            ptx.line("  ld.param.u64 %t2, [p_quotient_size];");
            ptx.line("  shl.b64 %t2, %t2, 3;");
            ptx.line("  add.u64 %t1, %t1, %t2;");
            if (uses_sel_last) ptx.line("  ld.global.nc.u64 %r_slast, [%t1];");
            if (uses_sel_trans) {
                ptx.line("  add.u64 %t1, %t1, %t2;");
                ptx.line("  ld.global.nc.u64 %r_strans, [%t1];");
            }
        }
    }

    if (chunked) {
        ptx.line("  mov.u64 %t0, 0;");
        for (size_t k = 0; k < 3 * D; ++k) {
            emit_mem_store(acc_mem_base + k, "%t0");
        }
        for (size_t c : active_chunk_ids) {
            ptx.line("  {");
            for (size_t pi = 0; pi < chunk_params.size(); ++pi) {
                ptx.fmt("    .param %s ca%zu;\n",
                        chunk_params[pi].is_u32 ? ".b32" : ".b64", pi);
            }
            for (size_t pi = 0; pi < chunk_params.size(); ++pi) {
                ptx.fmt("    st.param.%s [ca%zu], %s;\n",
                        chunk_params[pi].is_u32 ? "u32" : "u64", pi, chunk_params[pi].reg_name);
            }
            ptx.fmt("    call.uni chunk_%zu, (", c);
            for (size_t pi = 0; pi < chunk_params.size(); ++pi) {
                ptx.fmt("ca%zu%s", pi, (pi + 1 < chunk_params.size()) ? ", " : "");
            }
            ptx.line(");");
            ptx.line("  }");
        }
        for (size_t d = 0; d < D; ++d) {
            char reg_lo[20], reg_hi[20];
            snprintf(reg_lo, sizeof(reg_lo), "%%acc%zu_lo", d);
            snprintf(reg_hi, sizeof(reg_hi), "%%acc%zu_hi", d);
            emit_mem_load(reg_lo, acc_mem_base + 3 * d + 0);
            emit_mem_load(reg_hi, acc_mem_base + 3 * d + 1);
            emit_mem_load("%t0", acc_mem_base + 3 * d + 2);
            ptx.fmt("  cvt.u32.u64 %%acc%zu_c, %%t0;\n", d);
        }
    } else {
        for (size_t d = 0; d < D; ++d) {
            ptx.fmt("  mov.u64 %%acc%zu_lo, 0;\n", d);
            ptx.fmt("  mov.u64 %%acc%zu_hi, 0;\n", d);
            ptx.fmt("  mov.u32 %%acc%zu_c, 0;\n", d);
        }
        size_t next_root_idx = 0;
        if (!emit_node_range(0, comp_count, next_root_idx, true)) {
            return entry;
        }
    }

    if (lookup_count == 0) {
        emit_canonical_load_ext(LS_REGS, "%r_s2cur", 0, s2_cm ? "%r_s2cs32" : nullptr);
        emit_canonical_load_ext(LT_REGS, "%r_s2next", 0, s2_cm ? "%r_s2cs32" : nullptr);
        ptx.line("  ld.param.u64 %vv, [p_delta];");
        char addr[64];
        for (size_t d = 0; d < D; ++d) {
            emit_canonical_sub(ptx, LT_REGS[d], LT_REGS[d], LS_REGS[d], "%ke");
            format_offset_addr(addr, sizeof(addr), "%vv", d * 8);
            ptx.fmt("  ld.global.nc.u64 %%va, %s;\n", addr);
            emit_canonicalize(ptx, "%va", "%kp");
            emit_canonical_mul(
                ptx, "%vb", "%va", "%r_slast", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
            emit_canonical_add(ptx, LT_REGS[d], LT_REGS[d], "%vb", "%t0", "%kp", "%ke");
        }
        emit_acc160_madd_ext(LT_REGS, 0);
    }

    // inv = selectors[3 * quotient_size + sr]; output[D * row + d] = reduce(acc[d]) * inv
    ptx.line("  ld.param.u64 %t1, [p_quotient_size];");
    ptx.line("  ld.param.u64 %t2, [p_selectors];");
    ptx.line("  mad.lo.u64 %t0, %t1, 3, %r_sr;");
    ptx.line("  shl.b64 %t0, %t0, 3;");
    ptx.line("  add.u64 %t0, %t2, %t0;");
    ptx.line("  ld.global.nc.u64 %vv, [%t0];");
    ptx.line("  ld.param.u64 %t1, [p_output];");
    ptx.fmt("  mul.lo.u64 %%t0, %%r_row, %zu;\n", D);
    ptx.line("  shl.b64 %t0, %t0, 3;");
    ptx.line("  add.u64 %va, %t1, %t0;");
    for (size_t d = 0; d < D; ++d) {
        char lo_reg[16], hi_reg[16], c_reg[16], addr[32];
        snprintf(lo_reg, sizeof(lo_reg), "%%acc%zu_lo", d);
        snprintf(hi_reg, sizeof(hi_reg), "%%acc%zu_hi", d);
        snprintf(c_reg, sizeof(c_reg), "%%acc%zu_c", d);
        emit_reduce128(ptx, "%vb", lo_reg, hi_reg, "%t0", "%t1", "%t2", "%kp", "%ke");
        ptx.fmt("  cvt.u64.u32 %%t0, %s;\n", c_reg);
        ptx.line("  shl.b64 %t0, %t0, 32;");
        emit_canonical_sub(ptx, "%vb", "%vb", "%t0", "%ke");
        emit_canonical_mul(
            ptx, "%vb", "%vb", "%vv", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
        format_offset_addr(addr, sizeof(addr), "%va", d * 8);
        ptx.fmt("  st.global.u64 %s, %%vb;\n", addr);
    }

    ptx.line("  add.u64 %r_wrow, %r_wrow, %r_gstride;");
    ptx.line("  bra LOOP;");
    ptx.line("DONE:");
    ptx.line("  ret;");
    ptx.line("}");

    entry->ptx_source = std::move(ptx.s);
    uint64_t ph0 = mix64(0x70747837ULL ^ entry->ptx_source.size());
    uint64_t ph1 = mix64(0x637562696eULL ^ static_cast<uint64_t>(D));
    hash_bytes(ph0, ph1, entry->ptx_source.data(), entry->ptx_source.size());
    entry->ptx_hash0 = ph0;
    entry->ptx_hash1 = ph1;
    entry->node_count = node_count;
    entry->comp_count = comp_count;
    entry->chunk_count = chunked ? active_chunk_ids.size() : size_t(1);
    entry->plan_slots = slot_count;
    entry->max_reg_used = max_reg_used;
    entry->smem_budget = smem_budget;
    entry->mem_slots = jit_mem_slots;
    entry->dynamic_shared = dyn_shared;
    entry->tile = JIT_TILE;
    entry->global = use_global;
    entry->state = JitState::Pending;
    return entry;
}

// Loads either a precompiled CUBIN (`from_cubin == true`, <0.5 ms) or raw PTX
// (`from_cubin == false`, fallback when `ptxas` binary is unavailable) into
// the calling GPU thread's active CUDA context.
inline bool load_jit_module_on_gpu_thread(
    multi_stark_quotient_jit::JitCompiledKernel* entry, bool from_cubin) {
    using namespace multi_stark_quotient_jit;
    const auto& api = driver_api();
    if (!api.ready || !entry) return false;

    const uint64_t t_load_ns = monotonic_ns();
    if (!entry->stage_cubins.empty() || !entry->stage_ptx_sources.empty()) {
        const size_t n = from_cubin ? entry->stage_cubins.size() : entry->stage_ptx_sources.size();
        if (n == 0) return false;
        std::vector<CUmodule> mods;
        std::vector<CUfunction> fns;
        mods.reserve(n);
        fns.reserve(n);
        int min_max_blk = 64;
        int worst_regs = 0;
        int worst_local = 0;
        auto cleanup = [&]() {
            for (CUmodule m : mods) {
                if (m != nullptr) api.module_unload(m);
            }
            std::vector<std::vector<uint8_t>>().swap(entry->stage_cubins);
            std::vector<std::string>().swap(entry->stage_ptx_sources);
        };
        const unsigned int opt_level = configured_jit_opt_level();
        const unsigned int max_regs = configured_jit_max_regs(entry->ext_degree);
        for (size_t s = 0; s < n; ++s) {
            CUmodule mod = nullptr;
            CUresult cr = CUDA_DRV_SUCCESS;
            if (from_cubin) {
                if (entry->stage_cubins[s].empty()) {
                    cleanup();
                    return false;
                }
                cr = api.module_load_data_ex(&mod, entry->stage_cubins[s].data(), 0, nullptr, nullptr);
                std::vector<uint8_t>().swap(entry->stage_cubins[s]);
            } else {
                if (entry->stage_ptx_sources[s].empty()) {
                    cleanup();
                    return false;
                }
                char err_log[2048] = {};
                int opts[4] = {};
                void* opt_vals[4] = {};
                unsigned int num_opts = 0;
                opts[num_opts] = CU_JIT_OPTIMIZATION_LEVEL;
                opt_vals[num_opts] = reinterpret_cast<void*>(static_cast<uintptr_t>(opt_level));
                ++num_opts;
                if (max_regs > 0) {
                    opts[num_opts] = CU_JIT_MAX_REGISTERS;
                    opt_vals[num_opts] = reinterpret_cast<void*>(static_cast<uintptr_t>(max_regs));
                    ++num_opts;
                }
                opts[num_opts] = CU_JIT_ERROR_LOG_BUFFER;
                opt_vals[num_opts] = static_cast<void*>(err_log);
                ++num_opts;
                opts[num_opts] = CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES;
                opt_vals[num_opts] = reinterpret_cast<void*>(static_cast<uintptr_t>(sizeof(err_log)));
                ++num_opts;
                cr = api.module_load_data_ex(&mod, entry->stage_ptx_sources[s].c_str(), num_opts, opts, opt_vals);
                std::string().swap(entry->stage_ptx_sources[s]);
            }
            if (cr != CUDA_DRV_SUCCESS || mod == nullptr) {
                if (cuda_memory_log_enabled()) {
                    fprintf(stderr,
                            "[multi-stark cuda] quotient jit stage %zu/%zu load FAILED (cr=%d nodes=%zu chunks=%zu)\n",
                            s, n, cr, entry->node_count, entry->chunk_count);
                }
                cleanup();
                return false;
            }
            CUfunction fn = nullptr;
            cr = api.module_get_function(&fn, mod, "quotient_jit_kernel");
            if (cr != CUDA_DRV_SUCCESS || fn == nullptr) {
                api.module_unload(mod);
                cleanup();
                return false;
            }
            int num_regs = 0, local_bytes = 0;
            (void)api.func_get_attribute(&num_regs, CU_FUNC_ATTRIBUTE_NUM_REGS, fn);
            (void)api.func_get_attribute(&local_bytes, CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES, fn);
            (void)api.func_set_attribute(fn, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 0);
            int max_blk = 1;
            if (api.occ_max_active_blocks(&max_blk, fn, static_cast<int>(JIT_TILE), 0) != CUDA_DRV_SUCCESS ||
                max_blk <= 0) {
                max_blk = 1;
            }
            if (max_blk < min_max_blk) min_max_blk = max_blk;
            if (num_regs > worst_regs) worst_regs = num_regs;
            if (local_bytes > worst_local) worst_local = local_bytes;
            mods.push_back(mod);
            fns.push_back(fn);
        }
        std::vector<std::vector<uint8_t>>().swap(entry->stage_cubins);
        std::vector<std::string>().swap(entry->stage_ptx_sources);
        entry->stage_modules = std::move(mods);
        entry->stage_funcs = std::move(fns);
        entry->max_active_blocks_per_sm = min_max_blk;
        entry->num_regs = worst_regs;
        entry->local_bytes = worst_local;
        if (!from_cubin) {
            entry->compile_ms = static_cast<double>(monotonic_ns() - t_load_ns) / 1e6;
        }
        if (cuda_memory_log_enabled()) {
            const double load_ms = static_cast<double>(monotonic_ns() - t_load_ns) / 1e6;
            fprintf(stderr,
                    "[multi-stark cuda] quotient jit compile: ext=Ext%u nodes=%zu comp=%zu chunks=%zu stages=%zu plan_slots=%zu jit_regs=%zu jit_mem=%zu ptxas_regs=%d local=%d smem=0 global=1 max_blk_sm=%d compile_ms=%.1f load_ms=%.2f\n",
                    entry->ext_degree, entry->node_count, entry->comp_count, entry->chunk_count, n,
                    entry->plan_slots, entry->max_reg_used, entry->mem_slots,
                    worst_regs, worst_local, min_max_blk,
                    entry->compile_ms, from_cubin ? load_ms : 0.0);
        }
        return true;
    }

    CUmodule mod = nullptr;
    CUresult cr = CUDA_DRV_SUCCESS;
    if (from_cubin) {
        if (entry->cubin_bytes.empty()) return false;
        cr = api.module_load_data_ex(&mod, entry->cubin_bytes.data(), 0, nullptr, nullptr);
        std::vector<uint8_t>().swap(entry->cubin_bytes);
        if (cr != CUDA_DRV_SUCCESS || mod == nullptr) {
            if (cuda_memory_log_enabled()) {
                fprintf(stderr,
                        "[multi-stark cuda] quotient jit cubin load FAILED (cr=%d nodes=%zu chunks=%zu)\n",
                        cr, entry->node_count, entry->chunk_count);
            }
            return false;
        }
    } else {
        if (entry->ptx_source.empty()) return false;
        char err_log[4096] = {};
        const unsigned int opt_level = configured_jit_opt_level();
        const unsigned int max_regs = configured_jit_max_regs(entry->ext_degree);
        int opts[4] = {};
        void* opt_vals[4] = {};
        unsigned int num_opts = 0;
        opts[num_opts] = CU_JIT_OPTIMIZATION_LEVEL;
        opt_vals[num_opts] = reinterpret_cast<void*>(static_cast<uintptr_t>(opt_level));
        ++num_opts;
        if (max_regs > 0) {
            opts[num_opts] = CU_JIT_MAX_REGISTERS;
            opt_vals[num_opts] = reinterpret_cast<void*>(static_cast<uintptr_t>(max_regs));
            ++num_opts;
        }
        opts[num_opts] = CU_JIT_ERROR_LOG_BUFFER;
        opt_vals[num_opts] = static_cast<void*>(err_log);
        ++num_opts;
        opts[num_opts] = CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES;
        opt_vals[num_opts] = reinterpret_cast<void*>(static_cast<uintptr_t>(sizeof(err_log)));
        ++num_opts;
        cr = api.module_load_data_ex(&mod, entry->ptx_source.c_str(), num_opts, opts, opt_vals);
        std::string().swap(entry->ptx_source);
        entry->compile_ms = static_cast<double>(monotonic_ns() - t_load_ns) / 1e6;
        if (cr != CUDA_DRV_SUCCESS || mod == nullptr) {
            if (cuda_memory_log_enabled()) {
                fprintf(stderr,
                        "[multi-stark cuda] quotient jit compile FAILED (cr=%d nodes=%zu chunks=%zu): %s\n",
                        cr, entry->node_count, entry->chunk_count, err_log);
            }
            return false;
        }
    }

    CUfunction fn = nullptr;
    cr = api.module_get_function(&fn, mod, "quotient_jit_kernel");
    if (cr != CUDA_DRV_SUCCESS || fn == nullptr) {
        api.module_unload(mod);
        return false;
    }

    int num_regs = 0;
    int local_bytes = 0;
    (void)api.func_get_attribute(&num_regs, CU_FUNC_ATTRIBUTE_NUM_REGS, fn);
    (void)api.func_get_attribute(&local_bytes, CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES, fn);
    if (!entry->global && entry->mem_slots > 0) {
        if (entry->dynamic_shared > 48 * 1024) {
            (void)api.func_set_attribute(
                fn, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
                static_cast<int>(entry->smem_budget));
        }
        (void)api.func_set_attribute(
            fn, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100);
    } else {
        (void)api.func_set_attribute(
            fn, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 0);
    }
    int max_blk = 1;
    if (api.occ_max_active_blocks(&max_blk, fn, static_cast<int>(JIT_TILE), entry->dynamic_shared) != CUDA_DRV_SUCCESS ||
        max_blk <= 0) {
        max_blk = 1;
    }

    entry->module = mod;
    entry->func = fn;
    entry->max_active_blocks_per_sm = max_blk;
    entry->num_regs = num_regs;
    entry->local_bytes = local_bytes;

    if (cuda_memory_log_enabled()) {
        const double load_ms = static_cast<double>(monotonic_ns() - t_load_ns) / 1e6;
        fprintf(stderr,
                "[multi-stark cuda] quotient jit compile: ext=Ext%u nodes=%zu comp=%zu chunks=%zu plan_slots=%zu jit_regs=%zu jit_mem=%zu ptxas_regs=%d local=%d smem=%zu global=%d max_blk_sm=%d compile_ms=%.1f load_ms=%.2f\n",
                entry->ext_degree, entry->node_count, entry->comp_count, entry->chunk_count,
                entry->plan_slots, entry->max_reg_used, entry->mem_slots,
                num_regs, local_bytes, entry->dynamic_shared, entry->global ? 1 : 0, max_blk,
                entry->compile_ms, from_cubin ? load_ms : 0.0);
    }
    return true;
}

template <typename Ext>
const multi_stark_quotient_jit::JitCompiledKernel* lookup_or_compile_quotient_jit(
    int device_id,
    const ConstraintNode* nodes, size_t node_count, size_t slot_count,
    const QuotientRoot* roots, size_t root_count,
    const QuotientLookup* lookups, size_t lookup_count,
    const uint32_t* lookup_args, size_t lookup_arg_count,
    size_t group_size, const PackedQuotientProgram& prog, size_t quotient_size,
    uint32_t col_major_mask = 0) {
    using namespace multi_stark_quotient_jit;
    if (!prog.packed || !jit_enabled() || node_count == 0) {
        return nullptr;
    }
    const JitMode mode = configured_jit_mode();
    if (mode != JitMode::Force && node_count < 32) {
        return nullptr;
    }
    constexpr uint32_t D = static_cast<uint32_t>(ExtOps<Ext>::D);

    // Deduplicated sorted root node indices (matches `root_alpha` structure, independent of alpha).
    std::vector<uint32_t> root_nodes_key;
    root_nodes_key.reserve(prog.unique_root_count);
    for (size_t r = 0; r < root_count; ++r) {
        if (r == 0 || roots[r].node != roots[r - 1].node) {
            root_nodes_key.push_back(roots[r].node);
        }
    }

    uint64_t h0 = mix64(static_cast<uint64_t>(device_id) ^ (static_cast<uint64_t>(D) << 16) ^
                        (static_cast<uint64_t>(group_size) << 32) ^
                        (static_cast<uint64_t>(col_major_mask) << 48));
    uint64_t h1 = mix64(node_count ^ (root_nodes_key.size() << 24) ^ (lookup_count << 40));
    for (size_t i = 0; i < node_count; ++i) {
        ConstraintNode clean = nodes[i];
        clean._pad = 0;
        hash_bytes(h0, h1, &clean, sizeof(ConstraintNode));
    }
    if (!root_nodes_key.empty()) {
        hash_bytes(h0, h1, root_nodes_key.data(), root_nodes_key.size() * sizeof(uint32_t));
    }
    if (lookup_count > 0) {
        hash_bytes(h0, h1, lookups, lookup_count * sizeof(QuotientLookup));
    }
    if (lookup_arg_count > 0) {
        hash_bytes(h0, h1, lookup_args, lookup_arg_count * sizeof(uint32_t));
    }

    auto nodes_equal = [&](const JitCompiledKernel* e) -> bool {
        if (e->nodes_bytes.size() != node_count * sizeof(ConstraintNode)) return false;
        const auto* stored = reinterpret_cast<const ConstraintNode*>(e->nodes_bytes.data());
        for (size_t i = 0; i < node_count; ++i) {
            if (stored[i].value != nodes[i].value || stored[i].a != nodes[i].a ||
                stored[i].b != nodes[i].b || stored[i].op != nodes[i].op ||
                stored[i].aux != nodes[i].aux || stored[i].out != nodes[i].out) {
                return false;
            }
        }
        return true;
    };

    auto matches = [&](const JitCompiledKernel* e) -> bool {
        return e->device_id == device_id &&
               e->ext_degree == D &&
               e->group_size == static_cast<uint32_t>(group_size) &&
               e->col_major_mask == col_major_mask &&
               e->hash0 == h0 && e->hash1 == h1 &&
               e->root_nodes == root_nodes_key &&
               e->lookups_bytes.size() == lookup_count * sizeof(QuotientLookup) &&
               e->lookup_args.size() == lookup_arg_count &&
               nodes_equal(e) &&
               (lookup_count == 0 || memcmp(e->lookups_bytes.data(), lookups, e->lookups_bytes.size()) == 0) &&
               (lookup_arg_count == 0 || memcmp(e->lookup_args.data(), lookup_args, lookup_arg_count * sizeof(uint32_t)) == 0);
    };

    const uint64_t work = static_cast<uint64_t>(quotient_size) * static_cast<uint64_t>(node_count);
    auto& cache = jit_cache();
    pthread_mutex_lock(&cache.lock);
    for (auto* e : cache.entries) {
        if (matches(e)) {
            if (e->state == JitState::Loaded) {
                pthread_mutex_unlock(&cache.lock);
                return e;
            }
            if (e->state == JitState::CubinReady) {
                // Claim one-shot fast (<0.5 ms) cuModuleLoadData on this GPU thread.
                e->state = JitState::Pending;
                pthread_mutex_unlock(&cache.lock);
                const bool loaded = load_jit_module_on_gpu_thread(e, true);
                pthread_mutex_lock(&cache.lock);
                e->state = loaded ? JitState::Loaded : JitState::Failed;
                pthread_mutex_unlock(&cache.lock);
                return loaded ? e : nullptr;
            }
            pthread_mutex_unlock(&cache.lock);
            return nullptr;
        }
    }
    const bool cache_full = cache.entries.size() >= JIT_MAX_CACHE_ENTRIES;
    bool should_compile = (mode == JitMode::Force);
    uint64_t total_work = work;
    if (!should_compile && !cache_full && quotient_size >= configured_jit_min_rows()) {
        const uint64_t threshold = configured_jit_cum_work();
        bool found = false;
        for (auto& ctr : cache.counters) {
            if (ctr.device_id == device_id && ctr.ext_degree == D &&
                ctr.group_size == static_cast<uint32_t>(group_size) &&
                ctr.col_major_mask == col_major_mask &&
                ctr.hash0 == h0 && ctr.hash1 == h1) {
                ctr.cumulative_work = (ctr.cumulative_work > UINT64_MAX - work)
                    ? UINT64_MAX : (ctr.cumulative_work + work);
                total_work = ctr.cumulative_work;
                found = true;
                break;
            }
        }
        if (!found && cache.counters.size() < 4096) {
            cache.counters.push_back({device_id, D, static_cast<uint32_t>(group_size), col_major_mask, h0, h1, 0, 0, work});
        }
        should_compile = (total_work >= threshold);
    }
    pthread_mutex_unlock(&cache.lock);
    if (cache_full || !should_compile) {
        return nullptr;
    }

    JitCompiledKernel* prepared = compile_quotient_jit_t<Ext>(
        device_id, nodes, node_count, slot_count, roots, root_count,
        lookups, lookup_count, lookup_args, lookup_arg_count,
        group_size, prog.unique_root_count, col_major_mask, h0, h1, root_nodes_key);
    if (!prepared) {
        return nullptr;
    }
    prepared->priority_work = total_work;

    const bool want_sync = (mode == JitMode::Force) || configured_jit_sync();
    const bool has_ptxas = !find_ptxas_path().empty() && prepared->sm_major > 0;

    if (prepared->state == JitState::Pending) {
        // Check opt-in on-disk CUBIN cache first: instant (<0.5 ms) load even in async mode.
        bool disk_hit = false;
        if (has_ptxas) {
            const unsigned int opt_level = configured_jit_opt_level();
            const unsigned int max_regs = configured_jit_max_regs(prepared->ext_degree);
            if (!prepared->stage_ptx_sources.empty()) {
                const size_t n = prepared->stage_ptx_sources.size();
                std::vector<std::vector<uint8_t>> cached(n);
                bool all_cached = true;
                for (size_t s = 0; s < n; ++s) {
                    const std::string cpath =
                        jit_stage_disk_cache_path(prepared, s, n, opt_level, max_regs);
                    if (cpath.empty() || !jit_read_file(cpath.c_str(), &cached[s])) {
                        all_cached = false;
                        break;
                    }
                }
                if (all_cached) {
                    prepared->stage_cubins = std::move(cached);
                    std::vector<std::string>().swap(prepared->stage_ptx_sources);
                    disk_hit = true;
                }
            } else {
                const std::string cpath = jit_disk_cache_path(prepared, opt_level, max_regs);
                if (!cpath.empty() && jit_read_file(cpath.c_str(), &prepared->cubin_bytes)) {
                    std::string().swap(prepared->ptx_source);
                    disk_hit = true;
                }
            }
        }
        if (disk_hit) {
            prepared->state = load_jit_module_on_gpu_thread(prepared, true)
                ? JitState::Loaded : JitState::Failed;
        } else if (!want_sync && has_ptxas) {
            // Non-blocking HotSpot tier-up: enqueue out-of-process `ptxas` onto
            // background worker pool and return nullptr immediately (0 ms GPU stall!).
            pthread_mutex_lock(&cache.lock);
            for (const auto* e : cache.entries) {
                if (matches(e)) {
                    pthread_mutex_unlock(&cache.lock);
                    delete prepared;
                    return e->state == JitState::Loaded ? e : nullptr;
                }
            }
            if (cache.entries.size() < JIT_MAX_CACHE_ENTRIES) {
                cache.entries.push_back(prepared);
                ensure_jit_workers_locked(cache, cuda_memory_log_enabled());
                cache.pending_queue.push_back(prepared);
                pthread_cond_signal(&cache.queue_cv);
                pthread_mutex_unlock(&cache.lock);
                return nullptr;
            }
            pthread_mutex_unlock(&cache.lock);
            delete prepared;
            return nullptr;
        } else if (has_ptxas) {
            // Synchronous compilation via out-of-process `ptxas` (`JIT=force` or `JIT_SYNC=1`).
            const bool ok = compile_ptx_via_ptxas(prepared, cuda_memory_log_enabled());
            prepared->state = (ok && load_jit_module_on_gpu_thread(prepared, true))
                ? JitState::Loaded : JitState::Failed;
        } else if (mode == JitMode::Force || prepared->comp_count <= 2048) {
            // Fallback when `ptxas` binary is absent: compile PTX via CUDA driver API.
            prepared->state = load_jit_module_on_gpu_thread(prepared, false)
                ? JitState::Loaded : JitState::Failed;
        } else {
            std::string().swap(prepared->ptx_source);
            prepared->state = JitState::Failed;
        }
    }

    auto unload_prepared = [&]() {
        if (prepared->module != nullptr) driver_api().module_unload(prepared->module);
        for (CUmodule m : prepared->stage_modules) {
            if (m != nullptr) driver_api().module_unload(m);
        }
    };
    pthread_mutex_lock(&cache.lock);
    for (const auto* e : cache.entries) {
        if (matches(e)) {
            pthread_mutex_unlock(&cache.lock);
            unload_prepared();
            delete prepared;
            return e->state == JitState::Loaded ? e : nullptr;
        }
    }
    if (cache.entries.size() < JIT_MAX_CACHE_ENTRIES) {
        cache.entries.push_back(prepared);
        pthread_mutex_unlock(&cache.lock);
        return prepared->state == JitState::Loaded ? prepared : nullptr;
    }
    pthread_mutex_unlock(&cache.lock);
    unload_prepared();
    delete prepared;
    return nullptr;
}

inline cudaError_t compute_jit_launch(
    int device_id,
    const multi_stark_quotient_jit::JitCompiledKernel* jit,
    size_t quotient_size,
    size_t* blocks_out,
    size_t* scratch_bytes_out) {
    QuotientDeviceProps props{};
    cudaError_t status = get_quotient_device_props(device_id, &props);
    if (status != cudaSuccess) return status;

    const size_t raw_blocks = (quotient_size + jit->tile - 1) / jit->tile;
    if (!jit->global) {
        *blocks_out = raw_blocks > SHARED_QUOTIENT_MAX_BLOCKS ? SHARED_QUOTIENT_MAX_BLOCKS : raw_blocks;
        *scratch_bytes_out = 0;
        return cudaSuccess;
    }

    const size_t scratch_budget = quotient_global_scratch_budget_bytes(props.l2_bytes);
    const size_t bytes_per_wave = props.sm_count * jit->tile * jit->mem_slots * sizeof(uint64_t);
    size_t fit_blk_per_sm = bytes_per_wave > 0 ? (scratch_budget / bytes_per_wave) : 1;
    if (fit_blk_per_sm < 1) fit_blk_per_sm = 1;
    if (fit_blk_per_sm > static_cast<size_t>(jit->max_active_blocks_per_sm)) {
        fit_blk_per_sm = static_cast<size_t>(jit->max_active_blocks_per_sm);
    }
    size_t cap = fit_blk_per_sm * props.sm_count;
    if (cap > SHARED_QUOTIENT_MAX_BLOCKS) cap = SHARED_QUOTIENT_MAX_BLOCKS;
    const size_t blocks = raw_blocks > cap ? cap : raw_blocks;
    *blocks_out = blocks;
    *scratch_bytes_out = blocks * jit->mem_slots * jit->tile * sizeof(uint64_t);
    return cudaSuccess;
}

inline cudaError_t launch_quotient_jit(
    const multi_stark_quotient_jit::JitCompiledKernel* jit,
    size_t blocks, cudaStream_t stream,
    uint64_t* output,
    const uint64_t* root_alpha, const uint64_t* lookup_alpha,
    QuotientMatrix prep, QuotientMatrix main, QuotientMatrix stage2,
    const uint64_t* publics, const uint64_t* selectors,
    const uint64_t* delta, uint64_t ext_w,
    size_t quotient_size, size_t next_step,
    uint64_t* global_scratch, size_t work_start, size_t work_count) {
    uint64_t p0 = reinterpret_cast<uint64_t>(output);
    uint64_t p1 = reinterpret_cast<uint64_t>(root_alpha);
    uint64_t p2 = reinterpret_cast<uint64_t>(lookup_alpha);
    uint64_t p3 = reinterpret_cast<uint64_t>(prep.values);
    uint64_t p4 = static_cast<uint64_t>(prep.col_stride ? prep.col_stride : prep.width);
    uint64_t p5 = reinterpret_cast<uint64_t>(main.values);
    uint64_t p6 = static_cast<uint64_t>(main.col_stride ? main.col_stride : main.width);
    uint64_t p7 = reinterpret_cast<uint64_t>(stage2.values);
    uint64_t p8 = static_cast<uint64_t>(stage2.col_stride ? stage2.col_stride : stage2.width);
    uint64_t p9 = reinterpret_cast<uint64_t>(publics);
    uint64_t p10 = reinterpret_cast<uint64_t>(selectors);
    uint64_t p11 = reinterpret_cast<uint64_t>(delta);
    uint64_t p12 = ext_w;
    uint64_t p13 = static_cast<uint64_t>(quotient_size);
    uint64_t p14 = static_cast<uint64_t>(next_step);
    uint64_t p15 = reinterpret_cast<uint64_t>(global_scratch);
    uint64_t p16 = static_cast<uint64_t>(work_start);
    uint64_t p17 = static_cast<uint64_t>(work_count);
    void* params[18] = {
        &p0, &p1, &p2, &p3, &p4, &p5, &p6, &p7, &p8,
        &p9, &p10, &p11, &p12, &p13, &p14, &p15, &p16, &p17,
    };
    if (!jit->stage_funcs.empty()) {
        const size_t wave_rows = blocks * jit->tile;
        if (wave_rows == 0) return cudaErrorInvalidValue;
        for (size_t off = 0; off < work_count; off += wave_rows) {
            const size_t cur = std::min(wave_rows, work_count - off);
            const size_t cur_blocks = (cur + jit->tile - 1) / jit->tile;
            p16 = static_cast<uint64_t>(work_start + off);
            p17 = static_cast<uint64_t>(cur);
            for (auto fn : jit->stage_funcs) {
                const auto cr = multi_stark_quotient_jit::driver_api().launch_kernel(
                    fn,
                    static_cast<unsigned int>(cur_blocks), 1, 1,
                    static_cast<unsigned int>(jit->tile), 1, 1,
                    0,
                    reinterpret_cast<void*>(stream),
                    params,
                    nullptr);
                if (cr != multi_stark_quotient_jit::CUDA_DRV_SUCCESS) {
                    return cudaErrorLaunchFailure;
                }
            }
        }
        return cudaSuccess;
    }
    const auto cr = multi_stark_quotient_jit::driver_api().launch_kernel(
        jit->func,
        static_cast<unsigned int>(blocks), 1, 1,
        static_cast<unsigned int>(jit->tile), 1, 1,
        static_cast<unsigned int>(jit->dynamic_shared),
        reinterpret_cast<void*>(stream),
        params,
        nullptr);
    return cr == multi_stark_quotient_jit::CUDA_DRV_SUCCESS
        ? cudaSuccess
        : cudaErrorLaunchFailure;
}

__global__ void canonicalize_goldilocks(uint64_t* values, size_t count) {
    for (size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         index < count;
         index += static_cast<size_t>(gridDim.x) * blockDim.x) {
        values[index] = canonicalize(values[index]);
    }
}

__global__ void init_relative_shift_powers_kernel(
    uint64_t* __restrict__ powers, size_t height, uint64_t relative_shift) {
    constexpr size_t SEG = 32;
    const size_t segs = (height + SEG - 1) / SEG;
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    for (size_t seg = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         seg < segs; seg += stride) {
        const size_t first = seg * SEG;
        const size_t end = first + SEG < height ? first + SEG : height;
        uint64_t p = goldilocks_pow(relative_shift, static_cast<uint64_t>(first));
        for (size_t r = first; r < end; ++r) {
            powers[r] = p;
            p = goldilocks_mul(p, relative_shift);
        }
    }
}

static cudaError_t build_relative_shift_powers(
    size_t height, uint64_t relative_shift, uint64_t** powers_out) {
    *powers_out = nullptr;
    const uint64_t shift = canonicalize_host(relative_shift);
    if (shift == 1ULL || height == 0) {
        return cudaSuccess;
    }
    uint64_t* d_powers = nullptr;
    cudaError_t status =
        cudaMalloc(reinterpret_cast<void**>(&d_powers), height * sizeof(uint64_t));
    if (status == cudaSuccess) {
        const size_t segs = (height + 31U) >> 5;
        init_relative_shift_powers_kernel<<<blocks_for(segs), THREADS, 0,
                                            cudaStreamPerThread>>>(
            d_powers, height, shift);
        status = cudaGetLastError();
    }
    if (status != cudaSuccess) {
        if (d_powers != nullptr) (void)cudaFree(d_powers);
        return status;
    }
    *powers_out = d_powers;
    return cudaSuccess;
}

__global__ void scale_rows_by_relative_shift(uint64_t* values, size_t height,
                                             size_t width,
                                             uint64_t relative_shift) {
    const size_t total = height * width;
    for (size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         index < total;
         index += static_cast<size_t>(gridDim.x) * blockDim.x) {
        const size_t row = index / width;
        const uint64_t power =
            goldilocks_pow(relative_shift, static_cast<uint64_t>(row));
        values[index] = goldilocks_mul(values[index], power);
    }
}

__global__ void gather_lde_rows(uint64_t* output, const uint64_t* values,
                                const uint64_t* rows, size_t row_count,
                                size_t width, size_t col_stride) {
    const size_t stride = static_cast<size_t>(gridDim.x) * blockDim.x;
    const size_t elements = row_count * width;
    for (size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         index < elements; index += stride) {
        const size_t output_row = index / width;
        const size_t column = index - output_row * width;
        const size_t src_row = rows[output_row];
        output[index] = col_stride
            ? __ldg(values + column * col_stride + src_row)
            : __ldg(values + src_row * width + column);
    }
}

// Convert the raw bit-reversed storage of DFT(quotient evaluations) into
// shifted coefficient slices.  This is the device form of
// shifted_quotient_slices: output rows are natural coefficient indices and
// columns are [slice][extension coordinate].  The tail of the blown-up
// allocation is zeroed by the caller before this kernel runs.
__global__ void gather_shifted_quotient_slices(
    uint64_t* output, const uint64_t* transformed, const uint64_t* weights,
    size_t quotient_height, size_t trace_height, size_t quotient_degree,
    size_t extension_degree) {
    const size_t width = quotient_degree * extension_degree;
    const size_t elements = trace_height * width;
    const unsigned int log_height = static_cast<unsigned int>(__ffsll(quotient_height) - 1);
    const size_t grid_stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         index < elements; index += grid_stride) {
        const size_t row = index / width;
        const size_t column = index - row * width;
        const size_t chunk = column / extension_degree;
        const size_t coordinate = column - chunk * extension_degree;
        const size_t coefficient = chunk * trace_height + row;
        const size_t negated = (quotient_height - coefficient) & (quotient_height - 1);
        const size_t source = reverse_low_bits(negated, log_height);
        output[index] = goldilocks_mul(
            transformed[source * extension_degree + coordinate], weights[chunk]);
    }
}

__global__ void gather_shifted_quotient_slices_panel(
    uint64_t* output, const uint64_t* transformed, const uint64_t* weights,
    size_t quotient_height, size_t trace_height, size_t chunk_start,
    size_t chunk_count, size_t extension_degree) {
    const size_t width = chunk_count * extension_degree;
    const size_t elements = trace_height * width;
    const unsigned int log_height = static_cast<unsigned int>(__ffsll(quotient_height) - 1);
    const size_t grid_stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         index < elements; index += grid_stride) {
        const size_t row = index / width;
        const size_t column = index - row * width;
        const size_t local_chunk = column / extension_degree;
        const size_t chunk = chunk_start + local_chunk;
        const size_t coordinate = column - local_chunk * extension_degree;
        const size_t coefficient = chunk * trace_height + row;
        const size_t negated = (quotient_height - coefficient) & (quotient_height - 1);
        const size_t source = reverse_low_bits(negated, log_height);
        output[index] = goldilocks_mul(
            transformed[source * extension_degree + coordinate], weights[chunk]);
    }
}

__global__ void gather_mixed_lde_row(uint64_t* output,
                                     const uint64_t* const* values,
                                     const size_t* widths,
                                     const size_t* rows,
                                     const size_t* offsets,
                                     size_t matrix_count) {
    const size_t matrix = blockIdx.x;
    if (matrix >= matrix_count) return;
    for (size_t column = threadIdx.x; column < widths[matrix]; column += blockDim.x) {
        output[offsets[matrix] + column] =
            values[matrix][rows[matrix] * widths[matrix] + column];
    }
}

__global__ void gather_mixed_lde_rows(uint64_t* output,
                                      const uint64_t* const* values,
                                      const size_t* widths,
                                      const size_t* row_shifts,
                                      const size_t* offsets,
                                      const uint64_t* indices,
                                      size_t matrix_count, size_t query_count,
                                      size_t max_height, size_t row_width) {
    const size_t task = blockIdx.x;
    const size_t matrix = task % matrix_count;
    const size_t query = task / matrix_count;
    if (query >= query_count) return;
    const size_t row = static_cast<size_t>(indices[query]) >> row_shifts[matrix];
    for (size_t column = threadIdx.x; column < widths[matrix]; column += blockDim.x) {
        output[query * row_width + offsets[matrix] + column] =
            values[matrix][row * widths[matrix] + column];
    }
}

__global__ void goldilocks_ops_kernel(uint64_t* sums, uint64_t* differences,
                                      uint64_t* products, uint64_t* inverses,
                                      const uint64_t* left, const uint64_t* right,
                                      size_t len) {
    const size_t grid_stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         index < len; index += grid_stride) {
        const uint64_t a = left[index];
        const uint64_t b = right[index];
        sums[index] = goldilocks_add(a, b);
        differences[index] = goldilocks_sub(a, b);
        products[index] = goldilocks_mul(a, b);
        const uint64_t canonical_a = canonicalize(a);
        inverses[index] = canonical_a == 0
                              ? 0
                              : goldilocks_pow(canonical_a, GOLDILOCKS_P - 2);
    }
}

__device__ __forceinline__ void blake3_store_digest(uint8_t* digest,
                                                    const uint32_t output[8]) {
#pragma unroll
    for (unsigned int word = 0; word < 8; ++word) {
        const uint32_t value = output[word];
        digest[word * 4] = static_cast<uint8_t>(value);
        digest[word * 4 + 1] = static_cast<uint8_t>(value >> 8);
        digest[word * 4 + 2] = static_cast<uint8_t>(value >> 16);
        digest[word * 4 + 3] = static_cast<uint8_t>(value >> 24);
    }
}

template <unsigned int GROUP_SIZE>
__device__ __forceinline__ void blake3_reduce_wave_subwarp(
    uint32_t cv[8], unsigned int sub_lane, size_t valid, bool is_only_wave,
    Blake3DomainMode domain) {
    size_t count = valid;
#pragma unroll
    for (unsigned int step = 1; step < GROUP_SIZE; step <<= 1) {
        uint32_t right[8];
#pragma unroll
        for (unsigned int word = 0; word < 8; ++word) {
            right[word] = __shfl_down_sync(0xffffffffU, cv[word], step, GROUP_SIZE);
        }
        if (count > 1) {
            const bool final_root = is_only_wave && count == 2;
            if ((sub_lane & ((step << 1) - 1)) == 0) {
                const size_t idx = sub_lane / step;
                if (idx + 1 < count) {
                    blake3_parent(cv, right, final_root, cv, domain);
                }
            }
            count = (count + 1) >> 1;
        }
    }
}

// Single-chunk rows (<= 1 KiB): one thread per row keeps every lane busy
// with zero warp shuffles or shared memory.
__global__ void blake3_hash_short_rows_kernel(uint8_t* digests,
                                              const uint8_t* messages,
                                              size_t message_bytes,
                                              size_t message_count,
                                              Blake3DomainMode domain) {
    const size_t grid_stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         index < message_count; index += grid_stride) {
        uint32_t output[8];
        blake3_chunk(messages + index * message_bytes, message_bytes, 0, true,
                     output, domain);
        blake3_store_digest(digests + index * 32, output);
    }
}

// Sub-warp rows (2..16 chunks): GROUP_SIZE lanes cooperate per row using
// warp shuffles only (0 shared memory), avoiding 87.5-93.75% idle lanes on
// 2-4 chunk rows.
template <unsigned int GROUP_SIZE>
__global__ void blake3_hash_rows_subwarp_t(uint8_t* digests,
                                           const uint8_t* messages,
                                           size_t message_bytes,
                                           size_t message_count,
                                           Blake3DomainMode domain) {
    constexpr unsigned int GROUPS_PER_WARP = 32U / GROUP_SIZE;
    const unsigned int sub_lane = threadIdx.x & (GROUP_SIZE - 1U);
    const size_t group_index =
        (static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x) / GROUP_SIZE;
    const size_t group_stride =
        (static_cast<size_t>(gridDim.x) * blockDim.x) / GROUP_SIZE;
    const size_t total_groups =
        ((message_count + GROUPS_PER_WARP - 1) / GROUPS_PER_WARP) * GROUPS_PER_WARP;
    const size_t chunks =
        message_bytes == 0 ? 1 : (message_bytes + BLAKE3_CHUNK_BYTES - 1) / BLAKE3_CHUNK_BYTES;

    for (size_t row = group_index; row < total_groups; row += group_stride) {
        const bool row_valid = row < message_count;
        uint32_t cv[8] = {};
        if (row_valid && sub_lane < chunks) {
            const uint8_t* message = messages + row * message_bytes;
            const size_t chunk_offset = static_cast<size_t>(sub_lane) * BLAKE3_CHUNK_BYTES;
            const size_t chunk_length =
                chunk_offset < message_bytes
                    ? ((message_bytes - chunk_offset) < BLAKE3_CHUNK_BYTES
                           ? message_bytes - chunk_offset
                           : BLAKE3_CHUNK_BYTES)
                    : 0;
            blake3_chunk(message + chunk_offset, chunk_length, sub_lane,
                         chunks == 1, cv, domain);
        }
        blake3_reduce_wave_subwarp<GROUP_SIZE>(cv, sub_lane, chunks, true, domain);
        if (row_valid && sub_lane == 0) {
            blake3_store_digest(digests + row * 32, cv);
        }
    }
}

// Wide rows (17..1024 chunks, up to 1 MiB): one warp per row streams waves of
// 32 chunks into a 6-deep BLAKE3 CV stack (1.5 KiB SMEM/block, zero local
// memory spill).
__global__ void blake3_hash_rows_wide_kernel(uint8_t* digests,
                                             const uint8_t* messages,
                                             size_t message_bytes,
                                             size_t message_count,
                                             Blake3DomainMode domain) {
    __shared__ uint32_t wave_stack[THREADS / 32][6][8];
    const unsigned int lane = threadIdx.x & 31U;
    const unsigned int warp_in_block = threadIdx.x >> 5;
    const size_t warp_index =
        static_cast<size_t>(blockIdx.x) * (blockDim.x / 32) + warp_in_block;
    const size_t warp_stride =
        static_cast<size_t>(gridDim.x) * (blockDim.x / 32);
    const size_t chunks =
        message_bytes == 0 ? 1 : (message_bytes + BLAKE3_CHUNK_BYTES - 1) / BLAKE3_CHUNK_BYTES;
    const size_t num_waves = (chunks + 31) / 32;

    for (size_t row = warp_index; row < message_count; row += warp_stride) {
        const uint8_t* message = messages + row * message_bytes;
        unsigned int stack_top = 0;
        for (size_t wave = 0; wave < num_waves; ++wave) {
            const size_t base = wave * 32;
            const size_t valid = (chunks - base < 32) ? (chunks - base) : 32;
            const bool is_only_wave = num_waves == 1;
            const bool is_last_wave = wave + 1 == num_waves;
            uint32_t cv[8] = {};
            if (lane < valid) {
                const size_t chunk_idx = base + lane;
                const size_t chunk_offset = chunk_idx * BLAKE3_CHUNK_BYTES;
                const size_t chunk_length =
                    chunk_offset < message_bytes
                        ? ((message_bytes - chunk_offset) < BLAKE3_CHUNK_BYTES
                               ? message_bytes - chunk_offset
                               : BLAKE3_CHUNK_BYTES)
                        : 0;
                blake3_chunk(message + chunk_offset, chunk_length, chunk_idx,
                             chunks == 1, cv, domain);
            }
            blake3_reduce_wave_subwarp<32>(cv, lane, valid, is_only_wave, domain);
            if (lane == 0) {
                if (is_only_wave) {
                    blake3_store_digest(digests + row * 32, cv);
                } else if (!is_last_wave) {
                    size_t total_waves = wave + 1;
                    while ((total_waves & 1U) == 0) {
                        --stack_top;
                        blake3_parent(wave_stack[warp_in_block][stack_top], cv,
                                      false, cv, domain);
                        total_waves >>= 1;
                    }
#pragma unroll
                    for (unsigned int word = 0; word < 8; ++word) {
                        wave_stack[warp_in_block][stack_top][word] = cv[word];
                    }
                    ++stack_top;
                } else {
                    while (stack_top > 1) {
                        --stack_top;
                        blake3_parent(wave_stack[warp_in_block][stack_top], cv,
                                      false, cv, domain);
                    }
                    blake3_parent(wave_stack[warp_in_block][0], cv, true, cv,
                                  domain);
                    blake3_store_digest(digests + row * 32, cv);
                }
            }
        }
    }
}

__global__ void blake3_hash_digest_pairs_kernel(
    uint8_t* digests, const uint8_t* left, const uint8_t* right,
    size_t count, bool interleaved, Blake3DomainMode domain) {
    const size_t grid_stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x +
                        threadIdx.x;
         index < count; index += grid_stride) {
        const uint8_t* left_digest =
            left + (interleaved ? 2 * index : index) * 32;
        const uint8_t* right_digest =
            right + (interleaved ? 2 * index + 1 : index) * 32;
        blake3_hash_digest_pair(left_digest, right_digest,
                                digests + index * 32, domain);
    }
}

unsigned int blocks_for_groups(size_t message_count, unsigned int group_size) {
    if (message_count == 0) {
        return 0;
    }
    const unsigned int groups_per_block = THREADS / group_size;
    const size_t required =
        (message_count + groups_per_block - 1) / groups_per_block;
    return static_cast<unsigned int>(required < MAX_BLOCKS ? required : MAX_BLOCKS);
}

cudaError_t launch_blake3_rows(
    uint8_t* digests, const uint8_t* messages, size_t message_bytes,
    size_t message_count,
    Blake3DomainMode domain = Blake3DomainMode::Plain) {
    if (message_bytes <= BLAKE3_CHUNK_BYTES) {
        blake3_hash_short_rows_kernel<<<blocks_for(message_count), THREADS, 0,
                                       cudaStreamPerThread>>>(
            digests, messages, message_bytes, message_count, domain);
        return cudaGetLastError();
    }
    const size_t chunks =
        (message_bytes + BLAKE3_CHUNK_BYTES - 1) / BLAKE3_CHUNK_BYTES;
    if (chunks <= 2) {
        blake3_hash_rows_subwarp_t<2><<<blocks_for_groups(message_count, 2), THREADS, 0,
                                        cudaStreamPerThread>>>(
            digests, messages, message_bytes, message_count, domain);
    } else if (chunks <= 4) {
        blake3_hash_rows_subwarp_t<4><<<blocks_for_groups(message_count, 4), THREADS, 0,
                                        cudaStreamPerThread>>>(
            digests, messages, message_bytes, message_count, domain);
    } else if (chunks <= 8) {
        blake3_hash_rows_subwarp_t<8><<<blocks_for_groups(message_count, 8), THREADS, 0,
                                        cudaStreamPerThread>>>(
            digests, messages, message_bytes, message_count, domain);
    } else if (chunks <= 16) {
        blake3_hash_rows_subwarp_t<16><<<blocks_for_groups(message_count, 16), THREADS, 0,
                                         cudaStreamPerThread>>>(
            digests, messages, message_bytes, message_count, domain);
    } else {
        blake3_hash_rows_wide_kernel<<<blocks_for_groups(message_count, 32), THREADS, 0,
                                       cudaStreamPerThread>>>(
            digests, messages, message_bytes, message_count, domain);
    }
    return cudaGetLastError();
}

cudaError_t launch_blake3_digest_pairs(
    uint8_t* digests, const uint8_t* left, const uint8_t* right, size_t count,
    bool interleaved, Blake3DomainMode domain = Blake3DomainMode::Plain) {
    blake3_hash_digest_pairs_kernel<<<blocks_for(count), THREADS, 0,
                                      cudaStreamPerThread>>>(
        digests, left, right, count, interleaved, domain);
    return cudaGetLastError();
}

// Per-matrix descriptor for direct-read BLAKE3 leaf hashing (eliminates both
// per-column pointer tables and intermediate `combined_rows` staging copies).
struct LeafMatrixDesc {
    const uint64_t* values;
    uint32_t width;
    uint32_t col_prefix;
};

constexpr size_t INLINE_LEAF_MATRICES = 64;

struct InlineLeafMatrixTable {
    LeafMatrixDesc descs[INLINE_LEAF_MATRICES];
    uint32_t count;
};

struct InlineDescSource {
    InlineLeafMatrixTable table;
    __device__ __forceinline__ const LeafMatrixDesc* ptr() const {
        return table.descs;
    }
    __device__ __forceinline__ uint32_t len() const { return table.count; }
};

struct PtrDescSource {
    const LeafMatrixDesc* descs;
    uint32_t count;
    __device__ __forceinline__ const LeafMatrixDesc* ptr() const {
        return descs;
    }
    __device__ __forceinline__ uint32_t len() const { return count; }
};

__device__ __forceinline__ void blake3_chunk_lde(
    const LeafMatrixDesc* descs, uint32_t matrix_count, size_t total_width,
    size_t output_stride, uint64_t salt_height, uint64_t salt_row_offset,
    size_t row, size_t chunk_idx, bool root, bool salted, Blake3SaltSeed seed,
    uint32_t output[8], Blake3DomainMode domain) {
    constexpr size_t CHUNK_WORDS = BLAKE3_CHUNK_BYTES / sizeof(uint64_t);
    const size_t w_start = chunk_idx * CHUNK_WORDS;
    const size_t w_end =
        (w_start + CHUNK_WORDS < output_stride) ? (w_start + CHUNK_WORDS) : output_stride;
    const size_t chunk_words = w_end - w_start;
    const size_t blocks = (chunk_words + 7) / 8;

    uint32_t m = matrix_count;
    const uint64_t* cur_row = nullptr;
    uint32_t cur_width = 0;
    uint32_t local_col = 0;
    if (w_start < total_width) {
        uint32_t lo = 0;
        uint32_t hi = matrix_count;
        while (lo + 1 < hi) {
            const uint32_t mid = lo + ((hi - lo) >> 1);
            if (descs[mid].col_prefix <= w_start) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        m = lo;
        cur_width = descs[m].width;
        cur_row = descs[m].values + row * static_cast<size_t>(cur_width);
        local_col = static_cast<uint32_t>(w_start - descs[m].col_prefix);
    }

    uint64_t salt[ZK_LEAF_SALT_WORDS] = {};
    if (salted && w_end > total_width) {
        blake3_derive_leaf_salt(seed.words, salt_height,
                                salt_row_offset + static_cast<uint64_t>(row), salt);
    }

    uint32_t chaining_value[8];
    const uint32_t domain_flags = blake3_domain_flags(domain);
    const uint32_t* init_cv = blake3_leaf_cv(domain);
#pragma unroll
    for (unsigned int i = 0; i < 8; ++i) {
        chaining_value[i] = init_cv[i];
    }

    for (size_t block_index = 0; block_index < blocks; ++block_index) {
        const size_t w_base = w_start + block_index * 8;
        const size_t block_words = (w_end - w_base < 8) ? (w_end - w_base) : 8;
        uint32_t block[16];
        if (m < matrix_count && block_words == 8 && local_col + 8 <= cur_width) {
            const uint64_t* ptr = cur_row + local_col;
#pragma unroll
            for (unsigned int i = 0; i < 8; ++i) {
                const uint64_t v = ptr[i];
                block[2 * i] = static_cast<uint32_t>(v);
                block[2 * i + 1] = static_cast<uint32_t>(v >> 32);
            }
            local_col += 8;
            if (local_col == cur_width) {
                ++m;
                if (m < matrix_count) {
                    cur_width = descs[m].width;
                    cur_row = descs[m].values + row * static_cast<size_t>(cur_width);
                    local_col = 0;
                }
            }
        } else {
#pragma unroll
            for (unsigned int i = 0; i < 8; ++i) {
                uint64_t v = 0;
                if (i < block_words) {
                    const size_t w = w_base + i;
                    if (m < matrix_count) {
                        v = cur_row[local_col++];
                        if (local_col == cur_width) {
                            ++m;
                            if (m < matrix_count) {
                                cur_width = descs[m].width;
                                cur_row = descs[m].values + row * static_cast<size_t>(cur_width);
                                local_col = 0;
                            }
                        }
                    } else {
                        v = salt[w - total_width];
                    }
                }
                block[2 * i] = static_cast<uint32_t>(v);
                block[2 * i + 1] = static_cast<uint32_t>(v >> 32);
            }
        }
        uint32_t flags = domain_flags | (block_index == 0 ? BLAKE3_CHUNK_START : 0U);
        const bool last = block_index + 1 == blocks;
        if (last) {
            flags |= BLAKE3_CHUNK_END;
            if (root) {
                flags |= BLAKE3_ROOT;
            }
        }
        // A salted leaf message ends `ZK_LEAF_SALT_PAD_BYTES` before the end of
        // its last word; the zeroed bytes past it are block padding.
        const bool ends_message = salted && w_base + block_words == output_stride;
        const size_t block_bytes = block_words * sizeof(uint64_t) -
                                   (ends_message ? ZK_LEAF_SALT_PAD_BYTES : 0);
        uint32_t compressed[16];
        blake3_compress(chaining_value, block, static_cast<uint64_t>(chunk_idx),
                        static_cast<uint32_t>(block_bytes), flags, compressed);
        if (last) {
#pragma unroll
            for (unsigned int i = 0; i < 8; ++i) {
                output[i] = compressed[i];
            }
        } else {
#pragma unroll
            for (unsigned int i = 0; i < 8; ++i) {
                chaining_value[i] = compressed[i];
            }
        }
    }
}

template <typename DescSource>
__global__ void blake3_hash_lde_short_t(uint8_t* digests, DescSource source,
                                        size_t total_width,
                                        size_t output_stride, size_t height,
                                        uint64_t salt_height,
                                        uint64_t salt_row_offset, bool salted,
                                        Blake3SaltSeed seed,
                                        Blake3DomainMode domain) {
    const LeafMatrixDesc* descs = source.ptr();
    const uint32_t matrix_count = source.len();
    const size_t grid_stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < height; row += grid_stride) {
        uint32_t output[8];
        blake3_chunk_lde(descs, matrix_count, total_width, output_stride,
                         salt_height, salt_row_offset, row, 0, true, salted,
                         seed, output, domain);
        blake3_store_digest(digests + row * 32, output);
    }
}

template <typename DescSource, unsigned int GROUP_SIZE>
__global__ void blake3_hash_lde_subwarp_t(uint8_t* digests, DescSource source,
                                          size_t total_width,
                                          size_t output_stride, size_t height,
                                          uint64_t salt_height,
                                          uint64_t salt_row_offset, bool salted,
                                          Blake3SaltSeed seed,
                                          Blake3DomainMode domain) {
    constexpr unsigned int GROUPS_PER_WARP = 32U / GROUP_SIZE;
    constexpr size_t CHUNK_WORDS = BLAKE3_CHUNK_BYTES / sizeof(uint64_t);
    const LeafMatrixDesc* descs = source.ptr();
    const uint32_t matrix_count = source.len();
    const unsigned int sub_lane = threadIdx.x & (GROUP_SIZE - 1U);
    const size_t group_index =
        (static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x) / GROUP_SIZE;
    const size_t group_stride =
        (static_cast<size_t>(gridDim.x) * blockDim.x) / GROUP_SIZE;
    const size_t total_groups =
        ((height + GROUPS_PER_WARP - 1) / GROUPS_PER_WARP) * GROUPS_PER_WARP;
    const size_t chunks = (output_stride + CHUNK_WORDS - 1) / CHUNK_WORDS;

    for (size_t row = group_index; row < total_groups; row += group_stride) {
        const bool row_valid = row < height;
        uint32_t cv[8] = {};
        if (row_valid && sub_lane < chunks) {
            blake3_chunk_lde(descs, matrix_count, total_width, output_stride,
                             salt_height, salt_row_offset, row, sub_lane,
                             chunks == 1, salted, seed, cv, domain);
        }
        blake3_reduce_wave_subwarp<GROUP_SIZE>(cv, sub_lane, chunks, true, domain);
        if (row_valid && sub_lane == 0) {
            blake3_store_digest(digests + row * 32, cv);
        }
    }
}

template <typename DescSource>
__global__ void blake3_hash_lde_wide_t(uint8_t* digests, DescSource source,
                                       size_t total_width,
                                       size_t output_stride, size_t height,
                                       uint64_t salt_height,
                                       uint64_t salt_row_offset, bool salted,
                                       Blake3SaltSeed seed,
                                       Blake3DomainMode domain) {
    __shared__ uint32_t wave_stack[THREADS / 32][6][8];
    constexpr size_t CHUNK_WORDS = BLAKE3_CHUNK_BYTES / sizeof(uint64_t);
    const LeafMatrixDesc* descs = source.ptr();
    const uint32_t matrix_count = source.len();
    const unsigned int lane = threadIdx.x & 31U;
    const unsigned int warp_in_block = threadIdx.x >> 5;
    const size_t warp_index =
        static_cast<size_t>(blockIdx.x) * (blockDim.x / 32) + warp_in_block;
    const size_t warp_stride =
        static_cast<size_t>(gridDim.x) * (blockDim.x / 32);
    const size_t chunks = (output_stride + CHUNK_WORDS - 1) / CHUNK_WORDS;
    const size_t num_waves = (chunks + 31) / 32;

    for (size_t row = warp_index; row < height; row += warp_stride) {
        unsigned int stack_top = 0;
        for (size_t wave = 0; wave < num_waves; ++wave) {
            const size_t base = wave * 32;
            const size_t valid = (chunks - base < 32) ? (chunks - base) : 32;
            const bool is_only_wave = num_waves == 1;
            const bool is_last_wave = wave + 1 == num_waves;
            uint32_t cv[8] = {};
            if (lane < valid) {
                blake3_chunk_lde(descs, matrix_count, total_width, output_stride,
                                 salt_height, salt_row_offset, row, base + lane,
                                 chunks == 1, salted, seed, cv, domain);
            }
            blake3_reduce_wave_subwarp<32>(cv, lane, valid, is_only_wave, domain);
            if (lane == 0) {
                if (is_only_wave) {
                    blake3_store_digest(digests + row * 32, cv);
                } else if (!is_last_wave) {
                    size_t total_waves = wave + 1;
                    while ((total_waves & 1U) == 0) {
                        --stack_top;
                        blake3_parent(wave_stack[warp_in_block][stack_top], cv,
                                      false, cv, domain);
                        total_waves >>= 1;
                    }
#pragma unroll
                    for (unsigned int word = 0; word < 8; ++word) {
                        wave_stack[warp_in_block][stack_top][word] = cv[word];
                    }
                    ++stack_top;
                } else {
                    while (stack_top > 1) {
                        --stack_top;
                        blake3_parent(wave_stack[warp_in_block][stack_top], cv,
                                      false, cv, domain);
                    }
                    blake3_parent(wave_stack[warp_in_block][0], cv, true, cv,
                                  domain);
                    blake3_store_digest(digests + row * 32, cv);
                }
            }
        }
    }
}

template <typename DescSource>
cudaError_t launch_blake3_lde_source(uint8_t* digests, DescSource source,
                                     size_t total_width, size_t output_stride,
                                     size_t height, uint64_t salt_height,
                                     uint64_t salt_row_offset, bool salted,
                                     Blake3SaltSeed seed,
                                     Blake3DomainMode domain) {
    constexpr size_t CHUNK_WORDS = BLAKE3_CHUNK_BYTES / sizeof(uint64_t);
    const size_t chunks = (output_stride + CHUNK_WORDS - 1) / CHUNK_WORDS;
    if (chunks <= 1) {
        blake3_hash_lde_short_t<DescSource><<<blocks_for(height), THREADS, 0,
                                              cudaStreamPerThread>>>(
            digests, source, total_width, output_stride, height, salt_height,
            salt_row_offset, salted, seed, domain);
    } else if (chunks <= 2) {
        blake3_hash_lde_subwarp_t<DescSource, 2><<<blocks_for_groups(height, 2),
                                                   THREADS, 0,
                                                   cudaStreamPerThread>>>(
            digests, source, total_width, output_stride, height, salt_height,
            salt_row_offset, salted, seed, domain);
    } else if (chunks <= 4) {
        blake3_hash_lde_subwarp_t<DescSource, 4><<<blocks_for_groups(height, 4),
                                                   THREADS, 0,
                                                   cudaStreamPerThread>>>(
            digests, source, total_width, output_stride, height, salt_height,
            salt_row_offset, salted, seed, domain);
    } else if (chunks <= 8) {
        blake3_hash_lde_subwarp_t<DescSource, 8><<<blocks_for_groups(height, 8),
                                                   THREADS, 0,
                                                   cudaStreamPerThread>>>(
            digests, source, total_width, output_stride, height, salt_height,
            salt_row_offset, salted, seed, domain);
    } else if (chunks <= 16) {
        blake3_hash_lde_subwarp_t<DescSource, 16><<<blocks_for_groups(height, 16),
                                                    THREADS, 0,
                                                    cudaStreamPerThread>>>(
            digests, source, total_width, output_stride, height, salt_height,
            salt_row_offset, salted, seed, domain);
    } else {
        blake3_hash_lde_wide_t<DescSource><<<blocks_for_groups(height, 32),
                                             THREADS, 0, cudaStreamPerThread>>>(
            digests, source, total_width, output_stride, height, salt_height,
            salt_row_offset, salted, seed, domain);
    }
    return cudaGetLastError();
}

constexpr size_t LEAF_DESC_RING_SLOTS = 8;

struct LeafDescRingSlot {
    LeafMatrixDesc* pinned = nullptr;
    size_t capacity = 0;
    cudaEvent_t copy_done = nullptr;
    bool busy = false;
};

struct LeafDescRing {
    LeafDescRingSlot slots[LEAF_DESC_RING_SLOTS];
    size_t next = 0;
};

LeafDescRing leaf_desc_rings[MAX_CUDA_DEVICES];
pthread_mutex_t leaf_desc_ring_mutex = PTHREAD_MUTEX_INITIALIZER;

cudaError_t launch_blake3_lde_descs(uint8_t* digests,
                                    const LeafMatrixDesc* host_descs,
                                    size_t matrix_count, size_t total_width,
                                    size_t output_stride, size_t height,
                                    uint64_t salt_height,
                                    uint64_t salt_row_offset, bool salted,
                                    Blake3SaltSeed seed,
                                    Blake3DomainMode domain) {
    if (matrix_count == 0) {
        return cudaErrorInvalidValue;
    }
    if (matrix_count <= INLINE_LEAF_MATRICES) {
        InlineDescSource source{};
        source.table.count = static_cast<uint32_t>(matrix_count);
        for (size_t i = 0; i < matrix_count; ++i) {
            source.table.descs[i] = host_descs[i];
        }
        return launch_blake3_lde_source(digests, source, total_width,
                                        output_stride, height, salt_height,
                                        salt_row_offset, salted, seed, domain);
    }
    if (matrix_count > UINT32_MAX) {
        return cudaErrorInvalidValue;
    }

    const int dev = current_device_index();
    const size_t desc_bytes = matrix_count * sizeof(LeafMatrixDesc);
    LeafMatrixDesc* device_descs = nullptr;

    pthread_mutex_lock(&leaf_desc_ring_mutex);
    LeafDescRing& ring = leaf_desc_rings[dev];
    LeafDescRingSlot& slot = ring.slots[ring.next++ % LEAF_DESC_RING_SLOTS];
    cudaError_t status = cudaSuccess;
    if (slot.busy && slot.copy_done != nullptr) {
        status = cudaEventSynchronize(slot.copy_done);
        slot.busy = false;
    }
    if (status == cudaSuccess && slot.capacity < matrix_count) {
        const size_t new_cap = matrix_count > 256 ? matrix_count : 256;
        if (slot.pinned != nullptr) {
            status = cudaFreeHost(slot.pinned);
            if (status == cudaSuccess) {
                slot.pinned = nullptr;
                slot.capacity = 0;
            }
        }
        if (status == cudaSuccess) {
            status = cudaMallocHost(reinterpret_cast<void**>(&slot.pinned),
                                    new_cap * sizeof(LeafMatrixDesc));
            if (status == cudaSuccess) {
                slot.capacity = new_cap;
            }
        }
    }
    if (status == cudaSuccess && slot.copy_done == nullptr) {
        status = cudaEventCreateWithFlags(&slot.copy_done,
                                          cudaEventDisableTiming);
    }
    if (status == cudaSuccess) {
        std::memcpy(slot.pinned, host_descs, desc_bytes);
        status = cudaMalloc(reinterpret_cast<void**>(&device_descs), desc_bytes);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(device_descs, slot.pinned, desc_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        status = cudaEventRecord(slot.copy_done, cudaStreamPerThread);
        slot.busy = (status == cudaSuccess);
    }
    pthread_mutex_unlock(&leaf_desc_ring_mutex);

    if (status == cudaSuccess) {
        PtrDescSource source{device_descs, static_cast<uint32_t>(matrix_count)};
        status = launch_blake3_lde_source(digests, source, total_width,
                                          output_stride, height, salt_height,
                                          salt_row_offset, salted, seed, domain);
    }
    if (device_descs != nullptr) {
        const cudaError_t free_status = cudaFree(device_descs);
        if (status == cudaSuccess) {
            status = free_status;
        }
    }
    return status;
}

cudaError_t hash_resident_lde_group(
    uint8_t* digests, const void* const* handles, size_t handle_count,
    size_t height, Blake3DomainMode domain = Blake3DomainMode::Plain,
    const uint8_t* salt_seed = nullptr, size_t salt_height = 0,
    size_t salt_row_offset = 0) {
    const bool salted = salt_seed != nullptr;
    const size_t salt_words = salted ? ZK_LEAF_SALT_WORDS : 0;
    const size_t max_words = MAX_DEVICE_LEAF_ROW_BYTES / sizeof(uint64_t) - salt_words;
    size_t total_width = 0;
    size_t matrix_count = 0;
    for (size_t index = 0; index < handle_count; ++index) {
        const ResidentLde* lde = static_cast<const ResidentLde*>(handles[index]);
        if (lde != nullptr && lde->height == height && lde->width != 0) {
            if (lde->width > SIZE_MAX - total_width) {
                return cudaErrorInvalidValue;
            }
            total_width += lde->width;
            ++matrix_count;
        }
    }
    if (total_width == 0 || total_width > max_words || matrix_count == 0) {
        return cudaErrorInvalidValue;
    }
    const size_t output_stride = total_width + salt_words;
    if (!product_fits(height, output_stride)) {
        return cudaErrorInvalidValue;
    }

    const Blake3SaltSeed seed_words =
        salted ? load_salt_seed_host(salt_seed) : Blake3SaltSeed{};
    LeafMatrixDesc inline_buf[INLINE_LEAF_MATRICES];
    LeafMatrixDesc* heap_buf = nullptr;
    LeafMatrixDesc* descs = inline_buf;
    if (matrix_count > INLINE_LEAF_MATRICES) {
        heap_buf = new (std::nothrow) LeafMatrixDesc[matrix_count];
        if (heap_buf == nullptr) {
            return cudaErrorMemoryAllocation;
        }
        descs = heap_buf;
    }
    size_t out_idx = 0;
    uint32_t prefix = 0;
    for (size_t index = 0; index < handle_count; ++index) {
        const ResidentLde* lde = static_cast<const ResidentLde*>(handles[index]);
        if (lde == nullptr || lde->height != height || lde->width == 0) {
            continue;
        }
        descs[out_idx++] = {lde->values, static_cast<uint32_t>(lde->width), prefix};
        prefix += static_cast<uint32_t>(lde->width);
    }
    const uint64_t eff_salt_height =
        static_cast<uint64_t>(salt_height == 0 ? height : salt_height);
    const uint64_t eff_salt_row_offset = static_cast<uint64_t>(salt_row_offset);
    const cudaError_t status = launch_blake3_lde_descs(
        digests, descs, out_idx, total_width, output_stride, height,
        eff_salt_height, eff_salt_row_offset, salted, seed_words, domain);
    delete[] heap_buf;
    return status;
}

cudaError_t hash_partitioned_lde_group(
    uint8_t* digests, const void* const* handles,
    const uint64_t* const* host_values, const size_t* widths,
    const size_t* heights, size_t matrix_count, size_t height,
    Blake3DomainMode domain = Blake3DomainMode::Plain,
    const uint8_t* salt_seed = nullptr, size_t salt_height = 0,
    size_t salt_row_offset = 0) {
    bool has_host = false;
    bool has_resident = false;
    size_t total_width = 0;
    size_t active_matrices = 0;
    for (size_t index = 0; index < matrix_count; ++index) {
        if (heights[index] != height) {
            continue;
        }
        if (widths[index] > SIZE_MAX - total_width) {
            return cudaErrorInvalidValue;
        }
        total_width += widths[index];
        has_host = has_host || host_values[index] != nullptr;
        has_resident = has_resident || handles[index] != nullptr;
        if (widths[index] != 0) {
            ++active_matrices;
        }
    }
    if (!has_host) {
        return hash_resident_lde_group(digests, handles, matrix_count, height,
                                       domain, salt_seed, salt_height,
                                       salt_row_offset);
    }
    const bool salted = salt_seed != nullptr;
    const size_t salt_words = salted ? ZK_LEAF_SALT_WORDS : 0;
    const size_t max_words = MAX_DEVICE_LEAF_ROW_BYTES / sizeof(uint64_t) - salt_words;
    if (!has_resident || total_width == 0 || total_width > max_words ||
        active_matrices == 0) {
        return cudaErrorInvalidValue;
    }
    const size_t output_stride = total_width + salt_words;
    if (!product_fits(height, output_stride)) {
        return cudaErrorInvalidValue;
    }

    LeafMatrixDesc inline_buf[INLINE_LEAF_MATRICES];
    LeafMatrixDesc* heap_buf = nullptr;
    LeafMatrixDesc* descs = inline_buf;
    if (active_matrices > INLINE_LEAF_MATRICES) {
        heap_buf = new (std::nothrow) LeafMatrixDesc[active_matrices];
        if (heap_buf == nullptr) {
            return cudaErrorMemoryAllocation;
        }
        descs = heap_buf;
    }
    void** registered = new (std::nothrow) void*[matrix_count]();
    if (registered == nullptr) {
        delete[] heap_buf;
        return cudaErrorMemoryAllocation;
    }

    cudaError_t status = cudaSuccess;
    size_t out_idx = 0;
    uint32_t prefix = 0;
    for (size_t index = 0; status == cudaSuccess && index < matrix_count;
         ++index) {
        if (heights[index] != height || widths[index] == 0) {
            continue;
        }
        const uint64_t* values = nullptr;
        if (const ResidentLde* lde =
                static_cast<const ResidentLde*>(handles[index])) {
            values = lde->values;
        } else {
            const size_t elements = heights[index] * widths[index];
            void* host = const_cast<uint64_t*>(host_values[index]);
            status = cudaHostRegister(host, elements * sizeof(uint64_t),
                                      cudaHostRegisterMapped |
                                          cudaHostRegisterPortable);
            if (status != cudaSuccess) {
                break;
            }
            registered[index] = host;
            void* mapped = nullptr;
            status = cudaHostGetDevicePointer(&mapped, host, 0);
            values = static_cast<const uint64_t*>(mapped);
        }
        if (status == cudaSuccess) {
            descs[out_idx++] = {values, static_cast<uint32_t>(widths[index]), prefix};
            prefix += static_cast<uint32_t>(widths[index]);
        }
    }

    const Blake3SaltSeed seed_words =
        salted ? load_salt_seed_host(salt_seed) : Blake3SaltSeed{};
    const uint64_t eff_salt_height =
        static_cast<uint64_t>(salt_height == 0 ? height : salt_height);
    const uint64_t eff_salt_row_offset = static_cast<uint64_t>(salt_row_offset);
    if (status == cudaSuccess) {
        status = launch_blake3_lde_descs(
            digests, descs, out_idx, total_width, output_stride, height,
            eff_salt_height, eff_salt_row_offset, salted, seed_words, domain);
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    for (size_t index = 0; index < matrix_count; ++index) {
        if (registered[index] != nullptr) {
            const cudaError_t unregister_status =
                cudaHostUnregister(registered[index]);
            if (status == cudaSuccess) {
                status = unregister_status;
            }
        }
    }
    delete[] registered;
    delete[] heap_buf;
    return status;
}

cudaError_t copy_to_device(DeviceBuffer& destination, const uint64_t* source,
                           size_t elements) {
    cudaError_t status = destination.allocate(elements);
    if (status != cudaSuccess) {
        return status;
    }
    return cudaMemcpy(destination.get(), source, elements * sizeof(uint64_t),
                      cudaMemcpyHostToDevice);
}

cudaError_t copy_to_host(uint64_t* destination, const DeviceBuffer& source,
                         size_t elements) {
    return cudaMemcpy(destination, source.get(), elements * sizeof(uint64_t),
                      cudaMemcpyDeviceToHost);
}

}  // namespace

static cudaError_t plan_constants(int device, const MultiStarkNttPlan* plan,
                                  const uint64_t** powers) {
    if (!plan || !plan->shift_powers) return cudaErrorInvalidValue;
    const auto* host = plan->shift_powers;
    return cached_device_constants(device, host, plan->height, 3, host[0],
                                    plan->height > 1 ? host[1] : 0, powers);
}

static bool plan_matches(const MultiStarkNttPlan* plan, size_t height,
                         size_t width, size_t extended_height) {
    return plan && plan->height == height && plan->width == width &&
           plan->extended_height == extended_height;
}

static cudaError_t coset_lde(int device, const uint64_t* trace, uint64_t* values,
                             size_t height, size_t width, size_t extended_height,
                             const MultiStarkNttPlan* plan) {
    if (!plan_matches(plan, height, width, extended_height)) return cudaErrorInvalidValue;
    const uint64_t* powers = nullptr;
    cudaError_t status = plan_constants(device, plan, &powers);
    if (status != cudaSuccess) return status;
    return static_cast<cudaError_t>(multi_stark_sppark_coset_lde(device, trace, values, plan, powers));
}

static cudaError_t forward_in_place(int device, uint64_t* values, size_t height,
                                     size_t width, const MultiStarkNttPlan* plan) {
    if (!plan_matches(plan, height, width, height) || plan->shift_powers)
        return cudaErrorInvalidValue;
    return static_cast<cudaError_t>(multi_stark_sppark_forward(device, values, plan));
}

extern "C" int multi_stark_cuda_dft_batch(int device_id, uint64_t* values,
                                           size_t height, size_t width,
                                           const MultiStarkNttPlan* plan) {
    if (values == nullptr || !is_power_of_two(height) ||
        width == 0 || !product_fits(height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    const size_t elements = height * width;
    HostRegistration registered_values(values, elements * sizeof(uint64_t));
    DeviceBuffer device_values;
    status = copy_to_device(device_values, values, elements);
    if (status == cudaSuccess) {
        status = forward_in_place(device_id, device_values.get(), height, width, plan);
    }
    if (status == cudaSuccess) {
        status = copy_to_host(values, device_values, elements);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_coset_lde_batch(
    int device_id, uint64_t* output, const uint64_t* input, size_t height,
    size_t width, size_t added_bits, const MultiStarkNttPlan* plan) {
    if (output == nullptr || input == nullptr || plan == nullptr || plan->shift_powers == nullptr ||
        !is_power_of_two(height) || width == 0 ||
        added_bits >= sizeof(size_t) * 8 || height > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t extended_height = height << added_bits;
    if (!product_fits(extended_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    const size_t input_elements = height * width;
    const size_t output_elements = extended_height * width;
    HostRegistration registered_input(
        const_cast<uint64_t*>(input), input_elements * sizeof(uint64_t));
    HostRegistration registered_output(output,
                                       output_elements * sizeof(uint64_t));
    DeviceBuffer device_values;
    status = device_values.allocate(output_elements);
    if (status == cudaSuccess) {
        status = cudaMemcpy(device_values.get(), input,
                            input_elements * sizeof(uint64_t),
                            cudaMemcpyHostToDevice);
    }
    if (status == cudaSuccess) {
        status = coset_lde(device_id, device_values.get(), device_values.get(), height, width, extended_height, plan);
    }
    if (status == cudaSuccess) {
        status = copy_to_host(output, device_values, output_elements);
    }
    return static_cast<int>(status);
}

static int coset_lde_create(
    int device_id, void** handle, const uint64_t* input, size_t height,
    size_t width, size_t added_bits, const MultiStarkNttPlan* plan, void* context, TraceWriter writer) {
    if (handle == nullptr || (input == nullptr && writer == nullptr) ||
        plan == nullptr || plan->shift_powers == nullptr ||
        !is_power_of_two(height) || width == 0 ||
        added_bits >= sizeof(size_t) * 8 || height > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    const size_t extended_height = height << added_bits;
    if (!product_fits(extended_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    ResidentLde* lde = nullptr;
    status = create_resident_lde(&lde);
    if (status != cudaSuccess) return static_cast<int>(status);
    lde->trace_context = context;
    lde->trace_writer = writer;
    lde->height = extended_height;
    lde->width = width;
    const size_t input_elements = height * width;
    const size_t output_elements = extended_height * width;
    const size_t input_bytes=input_elements*sizeof(uint64_t);
    const bool prof = s1_profile_enabled();
    uint64_t t0 = prof ? monotonic_ns() : 0;
    bool in_place_no_trace = false;
    status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&lde->values),
                                    output_elements * sizeof(uint64_t));
    if (status == cudaSuccess) {
        status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&lde->trace_values),
                                        input_elements * sizeof(uint64_t));
        if (status == cudaErrorMemoryAllocation && added_bits == 0 && writer == nullptr) {
            // In-place 1x coset LDE fallback when double-buffering `trace_values` + `values`
            // exceeds device VRAM (e.g. wide Hop 2.5 circuits): `multi_stark_sppark_coset_lde`
            // processes disjoint column panels through scratch, so `trace == values` is exact.
            (void)cudaGetLastError();
            lde->trace_values = nullptr;
            lde->trace_height = 0;
            in_place_no_trace = true;
            status = cudaSuccess;
        }
    }
    if (status == cudaSuccess && !in_place_no_trace) lde->trace_height = height;
    if (prof) {
        const uint64_t t1 = monotonic_ns();
        s1_prof_add(0, t1 - t0);
        t0 = t1;
    }

    uint64_t* upload_dst = in_place_no_trace ? lde->values : lde->trace_values;
    if (status == cudaSuccess) {
        if (writer) {
            status = static_cast<cudaError_t>(
                writer(context, device_id, upload_dst, 0, height));
        } else if (input_bytes >= (size_t(256) << 10)) {
            status = staged_upload(upload_dst, input, input_bytes);
        } else {
            status = cudaMemcpyAsync(upload_dst, input,
                                     input_bytes,
                                     cudaMemcpyHostToDevice,
                                     cudaStreamPerThread);
        }
    }
    if (prof) {
        const uint64_t t1 = monotonic_ns();
        s1_prof_add(writer ? 2 : 1, t1 - t0);
        t0 = t1;
    }
    if (status == cudaSuccess)
        status = coset_lde(device_id, upload_dst, lde->values, height, width, extended_height, plan);
    if (prof) {
        const uint64_t t1 = monotonic_ns();
        s1_prof_add(3, t1 - t0);
        t0 = t1;
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    if (prof) {
        s1_prof_add(4, monotonic_ns() - t0);
        s1_prof_add(5, 1);
    }
    if (status != cudaSuccess) {
        destroy_resident_lde(lde);
        return static_cast<int>(status);
    }
    *handle = lde;
    return static_cast<int>(cudaSuccess);
}

extern "C" void multi_stark_cuda_s1_profile_take(uint64_t out[6]) {
    for (size_t i = 0; i < 6; ++i) {
        out[i] = __atomic_exchange_n(&g_s1_prof[i], 0ULL, __ATOMIC_RELAXED);
    }
}

extern "C" int multi_stark_cuda_coset_lde_create(
    int device_id, void** handle, const uint64_t* input, size_t height,
    size_t width, size_t added_bits, const MultiStarkNttPlan* plan) {
    return coset_lde_create(device_id, handle, input, height, width, added_bits,
        plan, nullptr, nullptr);
}

extern "C" int multi_stark_cuda_coset_lde_create_batch(
    int device_id, void** handles, const uint64_t* const* inputs,
    const size_t* widths, size_t count, size_t height, size_t added_bits,
    const MultiStarkNttPlan* plan, bool release_traces) {
    if (handles == nullptr || inputs == nullptr || widths == nullptr ||
        count == 0 || plan == nullptr || plan->shift_powers == nullptr ||
        !is_power_of_two(height) || added_bits >= sizeof(size_t) * 8 ||
        height > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t i = 0; i < count; ++i) {
        handles[i] = nullptr;
    }
    const size_t extended_height = height << added_bits;
    size_t total_width = 0;
    for (size_t i = 0; i < count; ++i) {
        if (inputs[i] == nullptr || widths[i] == 0 || widths[i] > UINT32_MAX ||
            widths[i] > UINT32_MAX - total_width) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        total_width += widths[i];
    }
    if (!product_fits(extended_height, total_width) ||
        !plan_matches(plan, height, total_width, extended_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const uint64_t* powers = nullptr;
    status = plan_constants(device_id, plan, &powers);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    constexpr size_t STACK_BATCH = 64;
    ResidentLde* inline_ldes[STACK_BATCH];
    MultiStarkLdeGroupItem inline_items[STACK_BATCH];
    void* inline_dsts[STACK_BATCH];
    const void* inline_srcs[STACK_BATCH];
    size_t inline_bytes[STACK_BATCH];
    ResidentLde** heap_ldes = nullptr;
    MultiStarkLdeGroupItem* heap_items = nullptr;
    void** heap_dsts = nullptr;
    const void** heap_srcs = nullptr;
    size_t* heap_bytes = nullptr;
    ResidentLde** ldes = inline_ldes;
    MultiStarkLdeGroupItem* items = inline_items;
    void** upload_dsts = inline_dsts;
    const void** upload_srcs = inline_srcs;
    size_t* upload_bytes = inline_bytes;
    if (count > STACK_BATCH) {
        heap_ldes = new (std::nothrow) ResidentLde*[count]();
        heap_items = new (std::nothrow) MultiStarkLdeGroupItem[count];
        heap_dsts = new (std::nothrow) void*[count];
        heap_srcs = new (std::nothrow) const void*[count];
        heap_bytes = new (std::nothrow) size_t[count];
        if (heap_ldes == nullptr || heap_items == nullptr || heap_dsts == nullptr ||
            heap_srcs == nullptr || heap_bytes == nullptr) {
            delete[] heap_ldes;
            delete[] heap_items;
            delete[] heap_dsts;
            delete[] heap_srcs;
            delete[] heap_bytes;
            return static_cast<int>(cudaErrorMemoryAllocation);
        }
        ldes = heap_ldes;
        items = heap_items;
        upload_dsts = heap_dsts;
        upload_srcs = heap_srcs;
        upload_bytes = heap_bytes;
    } else {
        for (size_t i = 0; i < count; ++i) {
            ldes[i] = nullptr;
        }
    }

    const bool prof = s1_profile_enabled();
    uint64_t alloc_ns = 0;
    uint64_t upload_ns = 0;
    uint64_t temp_t0 = prof ? monotonic_ns() : 0;
    uint64_t* temp_traces = nullptr;
    if (release_traces) {
        status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&temp_traces),
                                        height * total_width * sizeof(uint64_t));
    }

    size_t trace_offset = 0;
    uint32_t col_prefix = 0;
    for (size_t i = 0; status == cudaSuccess && i < count; ++i) {
        const size_t width = widths[i];
        status = create_resident_lde(&ldes[i]);
        if (status != cudaSuccess) {
            break;
        }
        ldes[i]->height = extended_height;
        ldes[i]->width = width;
        const size_t input_elements = height * width;
        const size_t output_elements = extended_height * width;
        const size_t input_bytes = input_elements * sizeof(uint64_t);
        status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&ldes[i]->values),
                                        output_elements * sizeof(uint64_t));
        uint64_t* dst_trace = nullptr;
        if (status == cudaSuccess) {
            if (release_traces) {
                dst_trace = temp_traces + trace_offset;
                trace_offset += input_elements;
            } else {
                status = cuda_malloc_retry_trim(
                    device_id,
                    reinterpret_cast<void**>(&ldes[i]->trace_values),
                    input_bytes);
                if (status == cudaSuccess) {
                    ldes[i]->trace_height = height;
                    dst_trace = ldes[i]->trace_values;
                }
            }
        }
        if (status == cudaSuccess) {
            upload_dsts[i] = dst_trace;
            upload_srcs[i] = inputs[i];
            upload_bytes[i] = input_bytes;
            items[i] = {dst_trace, ldes[i]->values, static_cast<uint32_t>(width),
                        col_prefix};
            col_prefix += static_cast<uint32_t>(width);
        }
    }
    const uint64_t tu = prof ? monotonic_ns() : 0;
    if (prof) alloc_ns += tu - temp_t0;
    if (status == cudaSuccess) {
        status = staged_upload_batch(upload_dsts, upload_srcs, upload_bytes, count);
    }
    if (prof) upload_ns += monotonic_ns() - tu;

    const uint64_t tn = prof ? monotonic_ns() : 0;
    if (status == cudaSuccess) {
        status = static_cast<cudaError_t>(multi_stark_sppark_coset_lde_group(
            device_id, items, count, plan, powers));
    }
    const uint64_t ts = prof ? monotonic_ns() : 0;
    if (temp_traces != nullptr) {
        const cudaError_t freed = cudaFree(temp_traces);
        if (status == cudaSuccess) {
            status = freed;
        }
    }
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = synced;
    }
    if (prof) {
        s1_prof_add(0, alloc_ns);
        s1_prof_add(1, upload_ns);
        s1_prof_add(3, ts - tn);
        s1_prof_add(4, monotonic_ns() - ts);
        s1_prof_add(5, 1);
    }

    if (status != cudaSuccess) {
        for (size_t i = 0; i < count; ++i) {
            if (ldes[i] != nullptr) {
                destroy_resident_lde(ldes[i]);
            }
            handles[i] = nullptr;
        }
    } else {
        for (size_t i = 0; i < count; ++i) {
            handles[i] = ldes[i];
        }
    }
    delete[] heap_ldes;
    delete[] heap_items;
    delete[] heap_dsts;
    delete[] heap_srcs;
    delete[] heap_bytes;
    return static_cast<int>(status);
}

// Computes resident coset LDEs directly from already-resident 1x device traces,
// skipping host upload and GPU trace generation completely. On success, for
// each matrix `i`, ownership of `traces[i]` transfers into `handles[i]` if
// `keep_traces[i]` is non-zero, otherwise `traces[i]` is freed after sync.
// On error, `traces[i]` remain owned by the caller (no double-free).
extern "C" int multi_stark_cuda_coset_lde_from_device_1x_batch(
    int device_id, void** handles, uint64_t* const* traces,
    const size_t* widths, const uint8_t* keep_traces,
    size_t count, size_t height, size_t added_bits,
    const MultiStarkNttPlan* plan) {
    if (handles == nullptr || traces == nullptr || widths == nullptr ||
        keep_traces == nullptr || count == 0 || plan == nullptr ||
        plan->shift_powers == nullptr || !is_power_of_two(height) ||
        added_bits >= sizeof(size_t) * 8 || height > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t i = 0; i < count; ++i) {
        handles[i] = nullptr;
    }
    const size_t extended_height = height << added_bits;
    size_t total_width = 0;
    for (size_t i = 0; i < count; ++i) {
        if (traces[i] == nullptr || widths[i] == 0 || widths[i] > UINT32_MAX ||
            widths[i] > UINT32_MAX - total_width) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        total_width += widths[i];
    }
    if (!product_fits(extended_height, total_width) ||
        !plan_matches(plan, height, total_width, extended_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const uint64_t* powers = nullptr;
    status = plan_constants(device_id, plan, &powers);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    constexpr size_t STACK_BATCH = 64;
    ResidentLde* inline_ldes[STACK_BATCH];
    MultiStarkLdeGroupItem inline_items[STACK_BATCH];
    ResidentLde** heap_ldes = nullptr;
    MultiStarkLdeGroupItem* heap_items = nullptr;
    ResidentLde** ldes = inline_ldes;
    MultiStarkLdeGroupItem* items = inline_items;
    if (count > STACK_BATCH) {
        heap_ldes = new (std::nothrow) ResidentLde*[count]();
        heap_items = new (std::nothrow) MultiStarkLdeGroupItem[count];
        if (heap_ldes == nullptr || heap_items == nullptr) {
            delete[] heap_ldes;
            delete[] heap_items;
            return static_cast<int>(cudaErrorMemoryAllocation);
        }
        ldes = heap_ldes;
        items = heap_items;
    } else {
        for (size_t i = 0; i < count; ++i) {
            ldes[i] = nullptr;
        }
    }

    const bool prof = s1_profile_enabled();
    const uint64_t ta = prof ? monotonic_ns() : 0;
    uint32_t col_prefix = 0;
    for (size_t i = 0; status == cudaSuccess && i < count; ++i) {
        const size_t width = widths[i];
        status = create_resident_lde(&ldes[i]);
        if (status != cudaSuccess) {
            break;
        }
        ldes[i]->height = extended_height;
        ldes[i]->width = width;
        const size_t output_elements = extended_height * width;
        status = cudaMalloc(reinterpret_cast<void**>(&ldes[i]->values),
                            output_elements * sizeof(uint64_t));
        if (status == cudaSuccess) {
            items[i] = {traces[i], ldes[i]->values, static_cast<uint32_t>(width),
                        col_prefix};
            col_prefix += static_cast<uint32_t>(width);
        }
    }
    const uint64_t tn = prof ? monotonic_ns() : 0;
    if (status == cudaSuccess) {
        status = static_cast<cudaError_t>(multi_stark_sppark_coset_lde_group(
            device_id, items, count, plan, powers));
    }
    const uint64_t ts = prof ? monotonic_ns() : 0;
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = synced;
    }
    if (prof) {
        s1_prof_add(0, tn - ta);
        s1_prof_add(3, ts - tn);
        s1_prof_add(4, monotonic_ns() - ts);
        s1_prof_add(5, 1);
    }

    if (status != cudaSuccess) {
        for (size_t i = 0; i < count; ++i) {
            if (ldes[i] != nullptr) {
                destroy_resident_lde(ldes[i]);
            }
            handles[i] = nullptr;
        }
    } else {
        for (size_t i = 0; i < count; ++i) {
            if (keep_traces[i]) {
                ldes[i]->trace_values = traces[i];
                ldes[i]->trace_height = height;
            } else {
                (void)cudaFree(traces[i]);
            }
            handles[i] = ldes[i];
        }
    }
    delete[] heap_ldes;
    delete[] heap_items;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_shifted_coeffs_to_lde_shifted(
    int device_id, void** handle, const uint64_t* shifted_coeffs,
    size_t coeff_height, size_t width, size_t log_blowup,
    uint64_t relative_shift, const MultiStarkNttPlan* lde_plan) {
    if (handle == nullptr || shifted_coeffs == nullptr || lde_plan == nullptr ||
        !is_power_of_two(coeff_height) || width == 0 ||
        log_blowup >= sizeof(size_t) * 8 ||
        coeff_height > (SIZE_MAX >> log_blowup)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    const size_t lde_height = coeff_height << log_blowup;
    if (!product_fits(lde_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    ResidentLde* lde = nullptr;
    status = create_resident_lde(&lde);
    if (status != cudaSuccess) return static_cast<int>(status);
    lde->height = lde_height;
    lde->width = width;
    const size_t coeff_elements = coeff_height * width;
    const size_t lde_elements = lde_height * width;
    const size_t coeff_bytes = coeff_elements * sizeof(uint64_t);
    status = cudaMalloc(reinterpret_cast<void**>(&lde->values),
                        lde_elements * sizeof(uint64_t));
    if (status == cudaSuccess) {
        if (coeff_bytes >= (size_t(8) << 20)) {
            status = staged_upload(lde->values, shifted_coeffs, coeff_bytes);
        } else {
            status = cudaMemcpyAsync(lde->values, shifted_coeffs, coeff_bytes,
                                     cudaMemcpyHostToDevice, cudaStreamPerThread);
        }
    }
    uint64_t* d_powers = nullptr;
    if (status == cudaSuccess) {
        status = build_relative_shift_powers(coeff_height, relative_shift, &d_powers);
    }
    if (status == cudaSuccess) {
        if (!plan_matches(lde_plan, lde_height, width, lde_height) || lde_plan->shift_powers) {
            status = cudaErrorInvalidValue;
        } else {
            status = static_cast<cudaError_t>(multi_stark_sppark_shifted_forward(
                device_id, lde->values, coeff_height, width, 0, lde->values,
                lde_plan, d_powers));
        }
    }
    if (d_powers != nullptr) {
        const cudaError_t freed = cudaFree(d_powers);
        if (status == cudaSuccess) status = freed;
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    if (status != cudaSuccess) {
        destroy_resident_lde(lde);
        return static_cast<int>(status);
    }
    *handle = lde;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_shifted_coeffs_to_lde(
    int device_id, void** handle, const uint64_t* shifted_coeffs,
    size_t coeff_height, size_t width, size_t log_blowup,
    const MultiStarkNttPlan* lde_plan) {
    return multi_stark_cuda_shifted_coeffs_to_lde_shifted(
        device_id, handle, shifted_coeffs, coeff_height, width, log_blowup,
        1ULL, lde_plan);
}

// Context ownership transfers only on success. Its lifetime covers trace
// release and LDE eviction because lookup recovery still needs original rows.
extern "C" int multi_stark_cuda_coset_lde_generate(
    int device_id, void** handle, size_t height, size_t width, size_t added_bits,
    const MultiStarkNttPlan* plan,
    void* context, TraceWriter writer, TraceDestroy destroy) {
    if (!context || !writer || !destroy) return static_cast<int>(cudaErrorInvalidValue);
    const int status = coset_lde_create(device_id, handle, nullptr, height, width, added_bits,
        plan, context, writer);
    if (status == 0) static_cast<ResidentLde*>(*handle)->trace_destroy = destroy;
    return status;
}

// Batched generated-trace LDE construction for `count` same-height sources.
// Each source writes its full 1x trace in one call, then one batched sppark
// coset-LDE transforms all matrices together. Context ownership transfers
// atomically only when the entire batch succeeds.
extern "C" int multi_stark_cuda_coset_lde_generate_batch(
    int device_id, void** handles, void* const* contexts, const size_t* widths,
    size_t count, size_t height, size_t added_bits,
    const MultiStarkNttPlan* plan, TraceWriter writer, TraceDestroy destroy) {
    if (handles == nullptr || contexts == nullptr || widths == nullptr ||
        count == 0 || plan == nullptr || plan->shift_powers == nullptr ||
        writer == nullptr || destroy == nullptr || !is_power_of_two(height) ||
        added_bits >= sizeof(size_t) * 8 || height > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t i = 0; i < count; ++i) {
        handles[i] = nullptr;
    }
    const size_t extended_height = height << added_bits;
    size_t total_width = 0;
    for (size_t i = 0; i < count; ++i) {
        if (contexts[i] == nullptr || widths[i] == 0 || widths[i] > UINT32_MAX ||
            widths[i] > UINT32_MAX - total_width) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        total_width += widths[i];
    }
    if (!product_fits(extended_height, total_width) ||
        !plan_matches(plan, height, total_width, extended_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const uint64_t* powers = nullptr;
    status = plan_constants(device_id, plan, &powers);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    constexpr size_t STACK_BATCH = 64;
    ResidentLde* inline_ldes[STACK_BATCH];
    MultiStarkLdeGroupItem inline_items[STACK_BATCH];
    ResidentLde** heap_ldes = nullptr;
    MultiStarkLdeGroupItem* heap_items = nullptr;
    ResidentLde** ldes = inline_ldes;
    MultiStarkLdeGroupItem* items = inline_items;
    if (count > STACK_BATCH) {
        heap_ldes = new (std::nothrow) ResidentLde*[count]();
        heap_items = new (std::nothrow) MultiStarkLdeGroupItem[count];
        if (heap_ldes == nullptr || heap_items == nullptr) {
            delete[] heap_ldes;
            delete[] heap_items;
            return static_cast<int>(cudaErrorMemoryAllocation);
        }
        ldes = heap_ldes;
        items = heap_items;
    } else {
        for (size_t i = 0; i < count; ++i) {
            ldes[i] = nullptr;
        }
    }

    const bool prof = s1_profile_enabled();
    uint64_t alloc_ns = 0;
    uint64_t write_ns = 0;
    uint32_t col_prefix = 0;
    for (size_t i = 0; status == cudaSuccess && i < count; ++i) {
        const size_t width = widths[i];
        const uint64_t ta = prof ? monotonic_ns() : 0;
        status = create_resident_lde(&ldes[i]);
        if (status != cudaSuccess) {
            break;
        }
        ldes[i]->trace_context = contexts[i];
        ldes[i]->trace_writer = writer;
        ldes[i]->height = extended_height;
        ldes[i]->width = width;
        const size_t input_elements = height * width;
        const size_t output_elements = extended_height * width;
        status = cudaMalloc(reinterpret_cast<void**>(&ldes[i]->values),
                            output_elements * sizeof(uint64_t));
        if (status == cudaSuccess) {
            status = cudaMalloc(reinterpret_cast<void**>(&ldes[i]->trace_values),
                                input_elements * sizeof(uint64_t));
        }
        const uint64_t tw = prof ? monotonic_ns() : 0;
        if (prof) alloc_ns += tw - ta;
        if (status == cudaSuccess) {
            ldes[i]->trace_height = height;
            status = static_cast<cudaError_t>(
                writer(contexts[i], device_id, ldes[i]->trace_values, 0, height));
        }
        if (prof) write_ns += monotonic_ns() - tw;
        if (status == cudaSuccess) {
            items[i] = {ldes[i]->trace_values, ldes[i]->values,
                        static_cast<uint32_t>(width), col_prefix};
            col_prefix += static_cast<uint32_t>(width);
        }
    }

    const uint64_t tn = prof ? monotonic_ns() : 0;
    if (status == cudaSuccess) {
        status = static_cast<cudaError_t>(multi_stark_sppark_coset_lde_group(
            device_id, items, count, plan, powers));
    }
    const uint64_t ts = prof ? monotonic_ns() : 0;
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = synced;
    }
    if (prof) {
        s1_prof_add(0, alloc_ns);
        s1_prof_add(2, write_ns);
        s1_prof_add(3, ts - tn);
        s1_prof_add(4, monotonic_ns() - ts);
        s1_prof_add(5, 1);
    }

    if (status != cudaSuccess) {
        for (size_t i = 0; i < count; ++i) {
            if (ldes[i] != nullptr) {
                destroy_resident_lde(ldes[i]);
            }
            handles[i] = nullptr;
        }
    } else {
        for (size_t i = 0; i < count; ++i) {
            ldes[i]->trace_destroy = destroy;
            handles[i] = ldes[i];
        }
    }
    delete[] heap_ldes;
    delete[] heap_items;
    return static_cast<int>(status);
}

// Applies an in-place batched coset LDE across `count` existing ResidentLde
// handles sharing `(height, added_bits, plan)`. Each handle must have
// `height == (height << added_bits)` with 1x evaluations in `[0, height * width)`.
extern "C" int multi_stark_cuda_coset_lde_in_place_batch(
    int device_id, void* const* handles, size_t count, size_t height,
    size_t added_bits, const MultiStarkNttPlan* plan) {
    if (handles == nullptr || count == 0 || plan == nullptr ||
        plan->shift_powers == nullptr || !is_power_of_two(height) ||
        added_bits >= sizeof(size_t) * 8 || height > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t extended_height = height << added_bits;
    size_t total_width = 0;
    for (size_t i = 0; i < count; ++i) {
        const auto* lde = static_cast<const ResidentLde*>(handles[i]);
        if (lde == nullptr || lde->values == nullptr ||
            lde->height != extended_height || lde->width == 0 ||
            lde->width > UINT32_MAX || lde->width > UINT32_MAX - total_width) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        total_width += lde->width;
    }
    if (!product_fits(extended_height, total_width) ||
        !plan_matches(plan, height, total_width, extended_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const uint64_t* powers = nullptr;
    status = plan_constants(device_id, plan, &powers);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    constexpr size_t STACK_BATCH = 64;
    MultiStarkLdeGroupItem inline_items[STACK_BATCH];
    MultiStarkLdeGroupItem* heap_items = nullptr;
    MultiStarkLdeGroupItem* items = inline_items;
    if (count > STACK_BATCH) {
        heap_items = new (std::nothrow) MultiStarkLdeGroupItem[count];
        if (heap_items == nullptr) {
            return static_cast<int>(cudaErrorMemoryAllocation);
        }
        items = heap_items;
    }
    uint32_t col_prefix = 0;
    for (size_t i = 0; i < count; ++i) {
        auto* lde = static_cast<ResidentLde*>(handles[i]);
        items[i] = {lde->values, lde->values, static_cast<uint32_t>(lde->width),
                    col_prefix};
        col_prefix += static_cast<uint32_t>(lde->width);
    }
    status = static_cast<cudaError_t>(multi_stark_sppark_coset_lde_group(
        device_id, items, count, plan, powers));
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = synced;
    }
    delete[] heap_items;
    return static_cast<int>(status);
}

// Applies an in-place batched forward NTT across `count` existing ResidentLde
// handles sharing `(height, plan)`.
extern "C" int multi_stark_cuda_forward_in_place_batch(
    int device_id, void* const* handles, size_t count, size_t height,
    const MultiStarkNttPlan* plan) {
    if (handles == nullptr || count == 0 || plan == nullptr ||
        plan->shift_powers != nullptr || !is_power_of_two(height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    size_t total_width = 0;
    for (size_t i = 0; i < count; ++i) {
        const auto* lde = static_cast<const ResidentLde*>(handles[i]);
        if (lde == nullptr || lde->values == nullptr || lde->height != height ||
            lde->width == 0 || lde->width > UINT32_MAX ||
            lde->width > UINT32_MAX - total_width) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        total_width += lde->width;
    }
    if (!product_fits(height, total_width) ||
        !plan_matches(plan, height, total_width, height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    constexpr size_t STACK_BATCH = 64;
    MultiStarkLdeGroupItem inline_items[STACK_BATCH];
    MultiStarkLdeGroupItem* heap_items = nullptr;
    MultiStarkLdeGroupItem* items = inline_items;
    if (count > STACK_BATCH) {
        heap_items = new (std::nothrow) MultiStarkLdeGroupItem[count];
        if (heap_items == nullptr) {
            return static_cast<int>(cudaErrorMemoryAllocation);
        }
        items = heap_items;
    }
    uint32_t col_prefix = 0;
    for (size_t i = 0; i < count; ++i) {
        auto* lde = static_cast<ResidentLde*>(handles[i]);
        items[i] = {lde->values, lde->values, static_cast<uint32_t>(lde->width),
                    col_prefix};
        col_prefix += static_cast<uint32_t>(lde->width);
    }
    status = static_cast<cudaError_t>(
        multi_stark_sppark_forward_group(device_id, items, count, plan));
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = synced;
    }
    delete[] heap_items;
    return static_cast<int>(status);
}

extern "C" bool multi_stark_cuda_lde_has_device_trace(const void* handle) {
    return handle && static_cast<const ResidentLde*>(handle)->trace_values;
}

extern "C" bool multi_stark_cuda_lde_has_generator(const void* handle) {
    return handle && static_cast<const ResidentLde*>(handle)->trace_writer;
}

extern "C" void* multi_stark_cuda_lde_generator_context(const void* handle) {
    if (!handle) return nullptr;
    const auto* lde = static_cast<const ResidentLde*>(handle);
    return lde->trace_writer ? lde->trace_context : nullptr;
}

extern "C" int multi_stark_cuda_prepare_lde_constants(int device_id, const MultiStarkNttPlan* plan) {
    cudaError_t status = cudaSetDevice(device_id);
    const uint64_t* ignored = nullptr;
    if (status == cudaSuccess) status = plan_constants(device_id, plan, &ignored);
    return static_cast<int>(status);
}

// Frees the cached device copy of the coset powers `1, shift, shift^2, ...`
// of LDE plans over `height` input rows. The free is a synchronous
// `cudaFree`, so work already queued against the powers finishes first;
// callers must not launch new work with those powers concurrently.
extern "C" int multi_stark_cuda_release_lde_constants(int device_id, size_t height, uint64_t shift) {
    if (height < 2) return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    ConstantCacheEntry* found = nullptr;
    while (__sync_lock_test_and_set(&constant_cache_lock, 1)) {}
    for (ConstantCacheEntry** link = &constant_cache; *link; link = &(*link)->next) {
        ConstantCacheEntry* entry = *link;
        if (entry->device == device_id && entry->count == height && entry->kind == 3 &&
            entry->key0 == 1 && entry->key1 == shift) {
            *link = entry->next;
            found = entry;
            break;
        }
    }
    __sync_lock_release(&constant_cache_lock);
    if (found) {
        status = persistent_free(found->values);
        delete found;
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_lde_create_from_host(
    int device_id, void** handle, const uint64_t* input, size_t height,
    size_t width) {
    if (handle == nullptr || input == nullptr || !is_power_of_two(height) ||
        width == 0 || !product_fits(height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    ResidentLde* lde = nullptr;
    status = create_resident_lde(&lde);
    if (status != cudaSuccess) return static_cast<int>(status);
    lde->height = height;
    lde->width = width;
    status = cudaMalloc(reinterpret_cast<void**>(&lde->values),
                        height * width * sizeof(uint64_t));
    if (status == cudaSuccess) {
        status = cudaMemcpy(lde->values, input,
                            height * width * sizeof(uint64_t),
                            cudaMemcpyHostToDevice);
    }
    if (status == cudaSuccess) {
        const size_t count = height * width;
        canonicalize_goldilocks<<<blocks_for(count), THREADS>>>(lde->values, count);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    if (status != cudaSuccess) {
        destroy_resident_lde(lde);
        return static_cast<int>(status);
    }
    *handle = lde;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_zero_lde_create(
    int device_id, void** handle, size_t height, size_t width) {
    if (!handle || !is_power_of_two(height) || width == 0 || !product_fits(height,width))
        return static_cast<int>(cudaErrorInvalidValue);
    *handle=nullptr;cudaError_t status=cudaSetDevice(device_id);
    ResidentLde* lde=nullptr;if(status==cudaSuccess)status=create_resident_lde(&lde);
    lde->height=height;lde->width=width;
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&lde->values),height*width*sizeof(uint64_t));
    if(status==cudaSuccess)status=cudaMemset(lde->values,0,height*width*sizeof(uint64_t));
    if(status==cudaSuccess)*handle=lde;else destroy_resident_lde(lde);return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_lde_copy_to_host(int device_id,
                                                  const void* handle,
                                                  uint64_t* output) {
    if (handle == nullptr || output == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const ResidentLde* lde = static_cast<const ResidentLde*>(handle);
    const uint64_t* src = lde->values;
    if (src == nullptr) {
        if (lde->trace_values == nullptr || lde->trace_col_stride != 0 ||
            lde->trace_height != lde->height) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        src = lde->trace_values;
    }
    const size_t bytes = lde->height * lde->width * sizeof(uint64_t);
    if (bytes >= (size_t(8) << 20)) {
        return static_cast<int>(staged_download(output, src, bytes));
    }
    HostRegistration registered_output(
        output, bytes);
    status = cudaMemcpy(output, src,
                        bytes,
                        cudaMemcpyDeviceToHost);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_lde_copy_rows_to_host(int device_id,
                                                       const void* handle,
                                                       uint64_t* output,
                                                       size_t start_row,
                                                       size_t num_rows) {
    if (handle == nullptr || (output == nullptr && num_rows != 0)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const ResidentLde* lde = static_cast<const ResidentLde*>(handle);
    if (start_row > lde->height || num_rows > lde->height - start_row) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (num_rows == 0 || lde->width == 0) {
        return static_cast<int>(cudaSuccess);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const uint64_t* src = lde->values + start_row * lde->width;
    const size_t bytes = num_rows * lde->width * sizeof(uint64_t);
    if (bytes >= (size_t(8) << 20)) {
        return static_cast<int>(staged_download(output, src, bytes));
    }
    status = cudaMemcpyAsync(output, src, bytes, cudaMemcpyDeviceToHost,
                             cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_copy_to_device(int device_id, uint64_t* output,
                                               const uint64_t* input, size_t words) {
    if ((output == nullptr || input == nullptr) && words != 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status == cudaSuccess && words != 0) {
        status = cudaMemcpyAsync(output, input, words * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_lde_copy_row(int device_id,
                                               const void* handle,
                                               size_t row,
                                               uint64_t* output) {
    if (handle == nullptr || output == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const ResidentLde* lde = static_cast<const ResidentLde*>(handle);
    if (row >= lde->height) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    status = cudaMemcpy(output, lde->values + row * lde->width,
                        lde->width * sizeof(uint64_t),
                        cudaMemcpyDeviceToHost);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_lde_copy_rows(
    int device_id, const void* handle, const uint64_t* rows,
    size_t row_count, uint64_t* output) {
    if (handle == nullptr || rows == nullptr || row_count == 0 ||
        output == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const ResidentLde* lde = static_cast<const ResidentLde*>(handle);
    if (!product_fits(row_count, lde->width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t index = 0; index < row_count; ++index) {
        if (rows[index] >= lde->height) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }

    DeviceBuffer device_rows;
    DeviceBuffer device_output;
    status = copy_to_device(device_rows, rows, row_count);
    if (status == cudaSuccess) {
        status = device_output.allocate(row_count * lde->width);
    }
    if (status == cudaSuccess) {
        gather_lde_rows<<<blocks_for(row_count * lde->width), THREADS>>>(
            device_output.get(), lde->values, device_rows.get(), row_count,
            lde->width, lde->col_stride);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(output, device_output.get(),
                            row_count * lde->width * sizeof(uint64_t),
                            cudaMemcpyDeviceToHost);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_mixed_lde_open_row(
    int device_id, uint64_t* output, const void* const* handles,
    size_t handle_count, size_t max_height, size_t index) {
    if (output == nullptr || handles == nullptr || handle_count == 0) return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status=cudaSetDevice(device_id); size_t handles_max_height=0,total=0;
    for(size_t i=0;i<handle_count;++i){const ResidentLde* l=static_cast<const ResidentLde*>(handles[i]);
        if(l==nullptr || l->height==0 || (l->height&(l->height-1))!=0 || l->width>SIZE_MAX-total) return static_cast<int>(cudaErrorInvalidValue);
        if(l->height>handles_max_height)handles_max_height=l->height; total+=l->width;}
    if (!is_power_of_two(max_height) || max_height < handles_max_height || index >= max_height) return static_cast<int>(cudaErrorInvalidValue);
    const uint64_t** hv=new(std::nothrow) const uint64_t*[handle_count]; size_t* hw=new(std::nothrow) size_t[3*handle_count];
    if(hv==nullptr||hw==nullptr){delete[] hv;delete[] hw;return static_cast<int>(cudaErrorMemoryAllocation);} size_t* hr=hw+handle_count;size_t* ho=hr+handle_count;
    size_t off=0;for(size_t i=0;i<handle_count;++i){const ResidentLde* l=static_cast<const ResidentLde*>(handles[i]);hv[i]=l->values;hw[i]=l->width;
        hr[i]=index>>(strict_log2(max_height)-strict_log2(l->height));ho[i]=off;off+=l->width;}
    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    const size_t dv_bytes = handle_count * sizeof(const uint64_t*);
    const size_t dm_bytes = 3 * handle_count * sizeof(size_t);
    const size_t dout_bytes = total * sizeof(uint64_t);
    const size_t o_dm = align64(dv_bytes);
    const size_t o_dout = o_dm + align64(dm_bytes);
    uint8_t* slab = nullptr;
    const uint64_t** dv = nullptr;
    size_t* dm = nullptr;
    uint64_t* dout = nullptr;
    if (status == cudaSuccess) status = cudaMalloc(reinterpret_cast<void**>(&slab), o_dout + dout_bytes);
    if (status == cudaSuccess) {
        dv = reinterpret_cast<const uint64_t**>(slab);
        dm = reinterpret_cast<size_t*>(slab + o_dm);
        dout = reinterpret_cast<uint64_t*>(slab + o_dout);
    }
    if (status == cudaSuccess) status = cudaMemcpyAsync(dv, hv, dv_bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) status = cudaMemcpyAsync(dm, hw, dm_bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) {
        gather_mixed_lde_row<<<static_cast<unsigned int>(handle_count), THREADS, 0, cudaStreamPerThread>>>(
            dout, dv, dm, dm + handle_count, dm + 2 * handle_count, handle_count);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) status = cudaMemcpy(output, dout, dout_bytes, cudaMemcpyDeviceToHost);
    else (void)cudaStreamSynchronize(cudaStreamPerThread);
    cudaFree(slab);
    delete[] hw;
    delete[] hv;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_mixed_lde_open_rows(
    int device_id, uint64_t* output, const void* const* handles,
    size_t handle_count, size_t max_height, const uint64_t* indices,
    size_t query_count) {
    if (output == nullptr || handles == nullptr || handle_count == 0 ||
        indices == nullptr || query_count == 0) return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status=cudaSetDevice(device_id);size_t handles_max_height=0,total=0;
    const uint64_t** hv=new(std::nothrow) const uint64_t*[handle_count];
    size_t* hm=new(std::nothrow) size_t[3*handle_count];
    if(hv==nullptr||hm==nullptr){delete[] hv;delete[] hm;return static_cast<int>(cudaErrorMemoryAllocation);}
    size_t* hw=hm,*hh=hm+handle_count,*ho=hh+handle_count;size_t off=0;
    for(size_t i=0;i<handle_count;++i){const ResidentLde* l=static_cast<const ResidentLde*>(handles[i]);
        if(l==nullptr||l->height==0||(l->height&(l->height-1))!=0||l->width>SIZE_MAX-total){delete[] hm;delete[] hv;return static_cast<int>(cudaErrorInvalidValue);}
        hv[i]=l->values;hw[i]=l->width;hh[i]=l->height;ho[i]=off;off+=l->width;total+=l->width;if(l->height>handles_max_height)handles_max_height=l->height;}
    if(!is_power_of_two(max_height)||max_height<handles_max_height){delete[] hm;delete[] hv;return static_cast<int>(cudaErrorInvalidValue);}
    for(size_t i=0;i<handle_count;++i)hh[i]=strict_log2(max_height)-strict_log2(hh[i]);
    for(size_t q=0;q<query_count;++q)if(indices[q]>=max_height){delete[] hm;delete[] hv;return static_cast<int>(cudaErrorInvalidValue);}
    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    const size_t dv_bytes = handle_count * sizeof(const uint64_t*);
    const size_t dm_bytes = 3 * handle_count * sizeof(size_t);
    const size_t di_bytes = query_count * sizeof(uint64_t);
    const size_t dout_bytes = query_count * total * sizeof(uint64_t);
    const size_t o_dm = align64(dv_bytes);
    const size_t o_di = o_dm + align64(dm_bytes);
    const size_t o_dout = o_di + align64(di_bytes);
    uint8_t* slab = nullptr;
    const uint64_t** dv = nullptr;
    size_t* dm = nullptr;
    uint64_t* di = nullptr;
    uint64_t* dout = nullptr;
    if (status == cudaSuccess) status = cudaMalloc(reinterpret_cast<void**>(&slab), o_dout + dout_bytes);
    if (status == cudaSuccess) {
        dv = reinterpret_cast<const uint64_t**>(slab);
        dm = reinterpret_cast<size_t*>(slab + o_dm);
        di = reinterpret_cast<uint64_t*>(slab + o_di);
        dout = reinterpret_cast<uint64_t*>(slab + o_dout);
    }
    if (status == cudaSuccess) status = cudaMemcpyAsync(dv, hv, dv_bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) status = cudaMemcpyAsync(dm, hm, dm_bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) status = cudaMemcpyAsync(di, indices, di_bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) {
        gather_mixed_lde_rows<<<static_cast<unsigned int>(handle_count * query_count), THREADS, 0, cudaStreamPerThread>>>(
            dout, dv, dm, dm + handle_count, dm + 2 * handle_count, di, handle_count, query_count, max_height, total);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) status = cudaMemcpy(output, dout, dout_bytes, cudaMemcpyDeviceToHost);
    else (void)cudaStreamSynchronize(cudaStreamPerThread);
    cudaFree(slab);
    delete[] hm;
    delete[] hv;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_constraint_graph(
    int device_id, uint64_t* output, const void* nodes, size_t node_count,
    const uint32_t* roots, size_t root_count, const void* preprocessed_handle,
    const void* main_handle, const void* stage2_handle,
    const uint64_t* publics, size_t public_count, const uint64_t* selectors,
    size_t quotient_size, size_t next_step) {
    if (output == nullptr || nodes == nullptr || node_count == 0 ||
        roots == nullptr || root_count == 0 || main_handle == nullptr ||
        stage2_handle == nullptr || publics == nullptr || selectors == nullptr ||
        !is_power_of_two(quotient_size) || !is_power_of_two(next_step) ||
        next_step > quotient_size) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    ConstraintNode* device_nodes = nullptr;
    uint32_t* device_roots = nullptr;
    uint64_t* device_publics = nullptr;
    uint64_t* device_selectors = nullptr;
    uint64_t* device_output = nullptr;
    auto allocate_copy = [&](void** destination, const void* source, size_t bytes) {
        if (status != cudaSuccess) return;
        status = cudaMalloc(destination, bytes);
        if (status == cudaSuccess) {
            status = cudaMemcpy(*destination, source, bytes, cudaMemcpyHostToDevice);
        }
    };
    allocate_copy(reinterpret_cast<void**>(&device_nodes), nodes,
                  node_count * sizeof(ConstraintNode));
    allocate_copy(reinterpret_cast<void**>(&device_roots), roots,
                  root_count * sizeof(uint32_t));
    allocate_copy(reinterpret_cast<void**>(&device_publics), publics,
                  public_count * sizeof(uint64_t));
    allocate_copy(reinterpret_cast<void**>(&device_selectors), selectors,
                  3 * quotient_size * sizeof(uint64_t));
    if (status == cudaSuccess) {
        status = cudaMalloc(reinterpret_cast<void**>(&device_output),
                            quotient_size * root_count * sizeof(uint64_t));
    }
    const size_t shared_budget = 48 * 1024;
    size_t tile = shared_budget / (node_count * sizeof(uint64_t));
    if (tile > 32) tile = 32;
    if (tile == 0) status = cudaErrorInvalidValue;
    if (status == cudaSuccess) {
        const size_t block_count = (quotient_size + tile - 1) / tile;
        evaluate_constraint_graph<<<static_cast<unsigned int>(
                                        block_count < MAX_BLOCKS ? block_count : MAX_BLOCKS),
                                    static_cast<unsigned int>(tile),
                                    node_count * tile * sizeof(uint64_t)>>>(
            device_output, device_nodes, node_count, device_roots, root_count,
            static_cast<const ResidentLde*>(preprocessed_handle),
            static_cast<const ResidentLde*>(main_handle),
            static_cast<const ResidentLde*>(stage2_handle), device_publics,
            device_selectors, quotient_size, next_step);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(output, device_output,
                            quotient_size * root_count * sizeof(uint64_t),
                            cudaMemcpyDeviceToHost);
    }
    cudaFree(device_output);
    cudaFree(device_selectors);
    cudaFree(device_publics);
    cudaFree(device_roots);
    cudaFree(device_nodes);
    return static_cast<int>(status);
}

namespace {
template <typename Ext>
int quotient_values_impl(
    int device_id, uint64_t* output, const void* nodes, size_t node_count,
    size_t slot_count,
    const void* roots, size_t root_count, const void* lookups,
    size_t lookup_count, const uint32_t* lookup_args, size_t lookup_arg_count,
    size_t group_size, const void* preprocessed_handle, const void* main_handle,
    const void* stage2_handle, const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step,
    const uint64_t* alpha, size_t constraint_count,
    const uint64_t* delta, uint64_t ext_w, size_t quotient_size,
    size_t next_step) {
    constexpr size_t D = ExtOps<Ext>::D;
    if (output == nullptr || nodes == nullptr ||
        (root_count != 0 && roots == nullptr) ||
        main_handle == nullptr || stage2_handle == nullptr || publics == nullptr ||
        alpha == nullptr || delta == nullptr ||
        node_count == 0 || slot_count == 0 || group_size == 0 ||
        !is_power_of_two(quotient_size) || !is_power_of_two(next_step) ||
        next_step > quotient_size ||
        (lookup_count != 0 && lookups == nullptr) ||
        (lookup_arg_count != 0 && lookup_args == nullptr)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    PackedQuotientProgram prog{};
    pack_quotient_nodes<D>(
        static_cast<const ConstraintNode*>(nodes), node_count, slot_count,
        static_cast<const QuotientRoot*>(roots), root_count,
        static_cast<const QuotientLookup*>(lookups), lookup_count,
        lookup_args, lookup_arg_count, group_size, alpha, constraint_count, &prog);
    const size_t eff_slots = prog.effective_slot_count;
    const size_t eff_nodes = prog.packed ? prog.packed_node_count : node_count;
    auto align8=[](size_t n){return (n+7)&~size_t(7);}; size_t bytes=0;
    auto reserve=[&](size_t n){size_t at=bytes;bytes+=align8(n);return at;};
    const size_t on = prog.packed
        ? reserve(prog.packed_node_count * sizeof(uint64_t))
        : reserve(node_count * sizeof(ConstraintNode));
    const size_t oc = prog.packed ? reserve(prog.const_count * sizeof(uint64_t)) : 0;
    const size_t ora = prog.packed ? reserve(prog.unique_root_count * D * sizeof(uint64_t)) : 0;
    const size_t ola = prog.packed ? reserve(prog.lookup_alpha_count * sizeof(uint64_t)) : 0;
    const size_t oroot = prog.packed ? 0 : reserve(root_count * sizeof(QuotientRoot));
    const size_t ol=reserve(lookup_count*sizeof(QuotientLookup)), oa=reserve(lookup_arg_count*sizeof(uint32_t));
    const size_t op=reserve(public_count*sizeof(uint64_t)), os=reserve(4*quotient_size*sizeof(uint64_t));
    const size_t oalpha = prog.packed ? 0 : reserve(D * constraint_count * sizeof(uint64_t));
    const size_t od=reserve(D*sizeof(uint64_t));
    const size_t oo=reserve(D*quotient_size*sizeof(uint64_t)); uint8_t* allocation=nullptr;
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&allocation),bytes);
    auto cp=[&](size_t at,const void* src,size_t n){if(status==cudaSuccess&&n!=0)status=cudaMemcpyAsync(allocation+at,src,n,cudaMemcpyHostToDevice,cudaStreamPerThread);};
    if (prog.packed) {
        cp(on, prog.packed_nodes, prog.packed_node_count * sizeof(uint64_t));
        cp(oc, prog.const_pool, prog.const_count * sizeof(uint64_t));
        cp(ora, prog.root_alpha, prog.unique_root_count * D * sizeof(uint64_t));
        cp(ola, prog.lookup_alpha, prog.lookup_alpha_count * sizeof(uint64_t));
        cp(ol, prog.packed_lookups, prog.packed_lookup_count * sizeof(QuotientLookup));
        cp(oa, prog.packed_lookup_args, prog.packed_lookup_arg_count * sizeof(uint32_t));
    } else {
        cp(on, nodes, node_count * sizeof(ConstraintNode));
        cp(oroot, roots, root_count * sizeof(QuotientRoot));
        cp(ol, lookups, lookup_count * sizeof(QuotientLookup));
        cp(oa, lookup_args, lookup_arg_count * sizeof(uint32_t));
        cp(oalpha, alpha, D * constraint_count * sizeof(uint64_t));
    }
    cp(op,publics,public_count*sizeof(uint64_t));
    cp(od,delta,D*sizeof(uint64_t));
    auto* dn_packed = prog.packed ? reinterpret_cast<const uint64_t*>(allocation + on) : nullptr;
    auto* dc_pool = (prog.packed && prog.const_count != 0) ? reinterpret_cast<const uint64_t*>(allocation + oc) : nullptr;
    auto* d_root_alpha = (prog.packed && prog.unique_root_count != 0) ? reinterpret_cast<const uint64_t*>(allocation + ora) : nullptr;
    auto* d_lookup_alpha = prog.packed ? reinterpret_cast<const uint64_t*>(allocation + ola) : nullptr;
    auto* dn_raw = prog.packed ? nullptr : reinterpret_cast<const ConstraintNode*>(allocation + on);
    auto* dr = prog.packed ? nullptr : reinterpret_cast<const QuotientRoot*>(allocation + oroot);
    auto* dl=reinterpret_cast<QuotientLookup*>(allocation+ol);auto* da=reinterpret_cast<uint32_t*>(allocation+oa);
    auto* dp=reinterpret_cast<uint64_t*>(allocation+op);auto* ds=reinterpret_cast<uint64_t*>(allocation+os);
    auto* dal = prog.packed ? nullptr : reinterpret_cast<const uint64_t*>(allocation + oalpha);
    auto* dd=reinterpret_cast<uint64_t*>(allocation+od);
    auto* dout=reinterpret_cast<uint64_t*>(allocation+oo);
    if(status==cudaSuccess)status=generate_coset_selectors(ds,quotient_size,next_step,
        coset_shift,coset_generator,trace_last,vanishing_start,vanishing_step,true);
    const multi_stark_quotient_jit::JitCompiledKernel* jit = nullptr;
    if (status == cudaSuccess) {
        jit = lookup_or_compile_quotient_jit<Ext>(
            device_id, static_cast<const ConstraintNode*>(nodes), node_count, slot_count,
            static_cast<const QuotientRoot*>(roots), root_count,
            static_cast<const QuotientLookup*>(lookups), lookup_count,
            lookup_args, lookup_arg_count, group_size, prog, quotient_size);
    }
    QuotientLaunchConfig launch{};
    size_t blocks = 0;
    size_t scratch_bytes = 0;
    if (status == cudaSuccess) {
        if (jit != nullptr) {
            status = compute_jit_launch(device_id, jit, quotient_size, &blocks, &scratch_bytes);
        } else {
            status = choose_quotient_launch<Ext>(device_id, eff_slots, prog.packed, &launch);
            if (status == cudaSuccess) {
                blocks = (quotient_size + launch.tile - 1) / launch.tile;
                if (blocks > launch.block_cap) blocks = launch.block_cap;
                if (launch.global) {
                    scratch_bytes = blocks * launch.mem_slots * launch.tile * sizeof(uint64_t);
                }
            }
        }
    }
    if (status == cudaSuccess && cuda_memory_log_enabled() &&
        (jit != nullptr || slot_count >= 64 || eff_slots >= 64 || launch.global)) {
        fprintf(
            stderr,
            "[multi-stark cuda] quotient values: rows=%zu nodes=%zu jit=%d packed=%d plan_slots=%zu eff_slots=%zu mem_slots=%zu tile=%zu blocks=%zu global=%d\n",
            quotient_size, node_count, jit != nullptr ? 1 : 0, prog.packed ? 1 : 0,
            slot_count, eff_slots, jit != nullptr ? jit->mem_slots : launch.mem_slots,
            jit != nullptr ? jit->tile : launch.tile, blocks,
            (jit != nullptr ? jit->global : launch.global) ? 1 : 0);
    }
    uint64_t* scratch = nullptr;
    if (status == cudaSuccess && scratch_bytes > 0) {
        status = cudaMalloc(reinterpret_cast<void**>(&scratch), scratch_bytes);
    }
    if (status == cudaSuccess) {
        const auto* prep = static_cast<const ResidentLde*>(preprocessed_handle);
        const auto* main = static_cast<const ResidentLde*>(main_handle);
        const auto* stage2 = static_cast<const ResidentLde*>(stage2_handle);
        if (jit != nullptr) {
            status = launch_quotient_jit(
                jit, blocks, cudaStreamPerThread, dout,
                d_root_alpha, d_lookup_alpha,
                {prep ? prep->values : nullptr, prep ? prep->width : 0, false, false},
                {main->values, main->width, false, false},
                {stage2->values, stage2->width, false, false},
                dp, ds, dd, ext_w, quotient_size, next_step,
                jit->global ? scratch : nullptr, 0, quotient_size);
        } else {
            status = launch_quotient_eval<Ext>(
                launch, blocks, cudaStreamPerThread, prog.packed, dout,
                dn_packed, dc_pool, d_root_alpha, d_lookup_alpha,
                dn_raw, eff_nodes, eff_slots,
                dr, root_count, dl, lookup_count, da, group_size,
                {prep ? prep->values : nullptr, prep ? prep->width : 0, false, false},
                {main->values, main->width, false, false},
                {stage2->values, stage2->width, false, false},
                dp, ds, dal, dd, ext_w, quotient_size, next_step, scratch, 0,
                quotient_size, true);
        }
    }
    if(status==cudaSuccess) status=cudaMemcpy(output,dout,D*quotient_size*sizeof(uint64_t),cudaMemcpyDeviceToHost);
    else (void)cudaStreamSynchronize(cudaStreamPerThread);
    cudaFree(scratch);
    cudaFree(allocation);
    return static_cast<int>(status);
}

template <typename Ext>
int quotient_lde_impl(
    int device_id, void** output_handle, const void* nodes, size_t node_count,
    size_t slot_count, const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size, const void* preprocessed_handle,
    const void* main_handle, const void* stage2_handle, const uint64_t* publics,
    size_t public_count, uint64_t coset_shift, uint64_t coset_generator,
    uint64_t trace_last, uint64_t vanishing_start, uint64_t vanishing_step,
    const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta, uint64_t ext_w,
    size_t quotient_size, size_t next_step, size_t quotient_degree,
    size_t log_blowup, const MultiStarkNttPlan* quotient_plan,
    const MultiStarkNttPlan* lde_plan, const uint64_t* slice_weights) {
    constexpr size_t D = ExtOps<Ext>::D;
    const bool deferred_ntt =
        (quotient_plan == nullptr && lde_plan == nullptr && slice_weights == nullptr);
    const bool immediate_ntt =
        (quotient_plan != nullptr && lde_plan != nullptr && slice_weights != nullptr);
    if (output_handle == nullptr || nodes == nullptr ||
        (root_count != 0 && roots == nullptr) ||
        main_handle == nullptr || stage2_handle == nullptr || publics == nullptr ||
        alpha == nullptr || delta == nullptr ||
        (!deferred_ntt && !immediate_ntt) || (deferred_ntt && log_blowup == 0) ||
        node_count == 0 || slot_count == 0 ||
        group_size == 0 || !is_power_of_two(quotient_size) ||
        !is_power_of_two(quotient_degree) || quotient_degree > quotient_size ||
        quotient_size % quotient_degree != 0 || !is_power_of_two(next_step) ||
        next_step > quotient_size ||
        log_blowup >= sizeof(size_t) * 8 ||
        (lookup_count != 0 && lookups == nullptr) ||
        (lookup_arg_count != 0 && lookup_args == nullptr)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;
    const size_t trace_height = quotient_size / quotient_degree;
    if (trace_height > (SIZE_MAX >> log_blowup)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t lde_height = trace_height << log_blowup;
    const size_t width = D * quotient_degree;
    if (!product_fits(lde_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    PackedQuotientProgram prog{};
    pack_quotient_nodes<D>(
        static_cast<const ConstraintNode*>(nodes), node_count, slot_count,
        static_cast<const QuotientRoot*>(roots), root_count,
        static_cast<const QuotientLookup*>(lookups), lookup_count,
        lookup_args, lookup_arg_count, group_size, alpha, constraint_count, &prog);
    const size_t eff_slots = prog.effective_slot_count;
    const size_t eff_nodes = prog.packed ? prog.packed_node_count : node_count;
    auto align8=[](size_t n){return (n+7)&~size_t(7);}; size_t bytes=0;
    auto reserve=[&](size_t n){size_t at=bytes;bytes+=align8(n);return at;};
    const size_t on = prog.packed
        ? reserve(prog.packed_node_count * sizeof(uint64_t))
        : reserve(node_count * sizeof(ConstraintNode));
    const size_t oc = prog.packed ? reserve(prog.const_count * sizeof(uint64_t)) : 0;
    const size_t ora = prog.packed ? reserve(prog.unique_root_count * D * sizeof(uint64_t)) : 0;
    const size_t ola = prog.packed ? reserve(prog.lookup_alpha_count * sizeof(uint64_t)) : 0;
    const size_t oroot = prog.packed ? 0 : reserve(root_count * sizeof(QuotientRoot));
    const size_t ol=reserve(lookup_count*sizeof(QuotientLookup)), oa=reserve(lookup_arg_count*sizeof(uint32_t));
    const size_t op=reserve(public_count*sizeof(uint64_t)), os=reserve(4*quotient_size*sizeof(uint64_t));
    const size_t oalpha = prog.packed ? 0 : reserve(D * constraint_count * sizeof(uint64_t));
    const size_t od=reserve(D*sizeof(uint64_t));
    const size_t oo=deferred_ntt ? 0 : reserve(D*quotient_size*sizeof(uint64_t));
    uint8_t* allocation=nullptr;
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&allocation),bytes);
    auto cp=[&](size_t at,const void* src,size_t n){if(status==cudaSuccess&&n!=0)status=cudaMemcpyAsync(allocation+at,src,n,cudaMemcpyHostToDevice,cudaStreamPerThread);};
    if (prog.packed) {
        cp(on, prog.packed_nodes, prog.packed_node_count * sizeof(uint64_t));
        cp(oc, prog.const_pool, prog.const_count * sizeof(uint64_t));
        cp(ora, prog.root_alpha, prog.unique_root_count * D * sizeof(uint64_t));
        cp(ola, prog.lookup_alpha, prog.lookup_alpha_count * sizeof(uint64_t));
        cp(ol, prog.packed_lookups, prog.packed_lookup_count * sizeof(QuotientLookup));
        cp(oa, prog.packed_lookup_args, prog.packed_lookup_arg_count * sizeof(uint32_t));
    } else {
        cp(on, nodes, node_count * sizeof(ConstraintNode));
        cp(oroot, roots, root_count * sizeof(QuotientRoot));
        cp(ol, lookups, lookup_count * sizeof(QuotientLookup));
        cp(oa, lookup_args, lookup_arg_count * sizeof(uint32_t));
        cp(oalpha, alpha, D * constraint_count * sizeof(uint64_t));
    }
    cp(op,publics,public_count*sizeof(uint64_t));
    cp(od,delta,D*sizeof(uint64_t));
    auto* dn_packed = prog.packed ? reinterpret_cast<const uint64_t*>(allocation + on) : nullptr;
    auto* dc_pool = (prog.packed && prog.const_count != 0) ? reinterpret_cast<const uint64_t*>(allocation + oc) : nullptr;
    auto* d_root_alpha = (prog.packed && prog.unique_root_count != 0) ? reinterpret_cast<const uint64_t*>(allocation + ora) : nullptr;
    auto* d_lookup_alpha = prog.packed ? reinterpret_cast<const uint64_t*>(allocation + ola) : nullptr;
    auto* dn_raw = prog.packed ? nullptr : reinterpret_cast<const ConstraintNode*>(allocation + on);
    auto* dr = prog.packed ? nullptr : reinterpret_cast<const QuotientRoot*>(allocation + oroot);
    auto* dl=reinterpret_cast<QuotientLookup*>(allocation+ol);auto* da=reinterpret_cast<uint32_t*>(allocation+oa);
    auto* dp=reinterpret_cast<uint64_t*>(allocation+op);auto* ds=reinterpret_cast<uint64_t*>(allocation+os);
    auto* dal = prog.packed ? nullptr : reinterpret_cast<const uint64_t*>(allocation + oalpha);
    auto* dd=reinterpret_cast<uint64_t*>(allocation+od);

    ResidentLde* lde = nullptr;
    uint64_t* quotient = nullptr;
    if (deferred_ntt) {
        if (status == cudaSuccess) status = create_resident_lde(&lde);
        if (status == cudaSuccess) {
            lde->height = lde_height;
            lde->width = width;
            status = cudaMalloc(reinterpret_cast<void**>(&lde->values),
                                lde_height * width * sizeof(uint64_t));
        }
        if (status == cudaSuccess) {
            quotient = lde->values + D * quotient_size;
        }
    } else {
        quotient = reinterpret_cast<uint64_t*>(allocation + oo);
    }

    if(status==cudaSuccess)status=generate_coset_selectors(ds,quotient_size,next_step,
        coset_shift,coset_generator,trace_last,vanishing_start,vanishing_step,true);

    const uint64_t* device_weights=nullptr;
    if(status==cudaSuccess && !deferred_ntt)status=cached_device_constants(device_id,slice_weights,quotient_degree,4,slice_weights[0],quotient_degree>1?slice_weights[1]:0,&device_weights);

    const multi_stark_quotient_jit::JitCompiledKernel* jit = nullptr;
    if (status == cudaSuccess) {
        jit = lookup_or_compile_quotient_jit<Ext>(
            device_id, static_cast<const ConstraintNode*>(nodes), node_count, slot_count,
            static_cast<const QuotientRoot*>(roots), root_count,
            static_cast<const QuotientLookup*>(lookups), lookup_count,
            lookup_args, lookup_arg_count, group_size, prog, quotient_size);
    }
    QuotientLaunchConfig launch{};
    size_t blocks = 0;
    size_t scratch_bytes = 0;
    if (status == cudaSuccess) {
        if (jit != nullptr) {
            status = compute_jit_launch(device_id, jit, quotient_size, &blocks, &scratch_bytes);
        } else {
            status = choose_quotient_launch<Ext>(device_id, eff_slots, prog.packed, &launch);
            if (status == cudaSuccess) {
                blocks = (quotient_size + launch.tile - 1) / launch.tile;
                if (blocks > launch.block_cap) blocks = launch.block_cap;
                if (launch.global) {
                    scratch_bytes = blocks * launch.mem_slots * launch.tile * sizeof(uint64_t);
                }
            }
        }
    }
    if (status == cudaSuccess && cuda_memory_log_enabled() &&
        (jit != nullptr || slot_count >= 64 || eff_slots >= 64 || launch.global)) {
        fprintf(
            stderr,
            "[multi-stark cuda] quotient single: rows=%zu nodes=%zu jit=%d packed=%d plan_slots=%zu eff_slots=%zu mem_slots=%zu tile=%zu blocks=%zu global=%d\n",
            quotient_size, node_count, jit != nullptr ? 1 : 0, prog.packed ? 1 : 0,
            slot_count, eff_slots, jit != nullptr ? jit->mem_slots : launch.mem_slots,
            jit != nullptr ? jit->tile : launch.tile, blocks,
            (jit != nullptr ? jit->global : launch.global) ? 1 : 0);
    }
    uint64_t* scratch = nullptr;
    if (status == cudaSuccess && scratch_bytes > 0) {
        status = cudaMalloc(reinterpret_cast<void**>(&scratch), scratch_bytes);
    }
    if (status == cudaSuccess) {
        const auto* prep = static_cast<const ResidentLde*>(preprocessed_handle);
        const auto* main = static_cast<const ResidentLde*>(main_handle);
        const auto* stage2 = static_cast<const ResidentLde*>(stage2_handle);
        if (jit != nullptr) {
            status = launch_quotient_jit(
                jit, blocks, cudaStreamPerThread, quotient,
                d_root_alpha, d_lookup_alpha,
                {prep ? prep->values : nullptr, prep ? prep->width : 0, false, false},
                {main->values, main->width, false, false},
                {stage2->values, stage2->width, false, false},
                dp, ds, dd, ext_w, quotient_size, next_step,
                jit->global ? scratch : nullptr, 0, quotient_size);
        } else {
            status = launch_quotient_eval<Ext>(
                launch, blocks, cudaStreamPerThread, prog.packed, quotient,
                dn_packed, dc_pool, d_root_alpha, d_lookup_alpha,
                dn_raw, eff_nodes, eff_slots,
                dr, root_count, dl, lookup_count, da, group_size,
                {prep ? prep->values : nullptr, prep ? prep->width : 0, false, false},
                {main->values, main->width, false, false},
                {stage2->values, stage2->width, false, false},
                dp, ds, dal, dd, ext_w, quotient_size, next_step, scratch, 0,
                quotient_size, true);
        }
    }
    if (!deferred_ntt) {
        if(status==cudaSuccess)status=forward_in_place(device_id, quotient,quotient_size,D,quotient_plan);
        if(status==cudaSuccess) {
            status=create_resident_lde(&lde);
        }
        if(status==cudaSuccess) {
            lde->height=lde_height;lde->width=width;
            status=cudaMalloc(reinterpret_cast<void**>(&lde->values),lde_height*width*sizeof(uint64_t));
        }
        const size_t tail_elements = (lde_height - trace_height) * width;
        if(status==cudaSuccess && tail_elements!=0) {
            status=cudaMemsetAsync(lde->values+trace_height*width,0,
                                   tail_elements*sizeof(uint64_t),cudaStreamPerThread);
        }
        if(status==cudaSuccess) {
            gather_shifted_quotient_slices<<<blocks_for(trace_height*width),THREADS,0,cudaStreamPerThread>>>(
                lde->values,quotient,device_weights,quotient_size,trace_height,
                quotient_degree,D);
            status=cudaGetLastError();
        }
        if(status==cudaSuccess)status=forward_in_place(device_id, lde->values,lde_height,width,lde_plan);
    }
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = synced;
    if(status==cudaSuccess) {
        *output_handle=lde;
    } else if(lde) {
        destroy_resident_lde(lde);
    }
    cudaFree(scratch);cudaFree(allocation);
    return static_cast<int>(status);
}

template <typename Ext>
int quotient_lde_mixed_impl(
    int device_id, void** output_handle, const void* nodes, size_t node_count,
    size_t slot_count, const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size,
    const void* preprocessed_handle, const uint64_t* preprocessed_host,
    size_t preprocessed_height, size_t preprocessed_width,
    const void* main_handle, const uint64_t* main_host,
    size_t main_height, size_t main_width,
    const void* stage2_handle, const uint64_t* stage2_host,
    size_t stage2_height, size_t stage2_width,
    const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta, uint64_t ext_w,
    size_t quotient_size, size_t next_step, size_t quotient_degree,
    size_t log_blowup, const MultiStarkNttPlan* quotient_plan,
    const MultiStarkNttPlan* lde_plan, const uint64_t* slice_weights) {
    constexpr size_t D = ExtOps<Ext>::D;
    const bool deferred_ntt =
        (quotient_plan == nullptr && lde_plan == nullptr && slice_weights == nullptr);
    const bool immediate_ntt =
        (quotient_plan != nullptr && lde_plan != nullptr && slice_weights != nullptr);
    const auto one_source = [](const void* handle, const uint64_t* host) {
        return (handle != nullptr) != (host != nullptr);
    };
    if (output_handle == nullptr || nodes == nullptr ||
        (root_count != 0 && roots == nullptr) ||
        !one_source(main_handle, main_host) ||
        !one_source(stage2_handle, stage2_host) || publics == nullptr ||
        alpha == nullptr || delta == nullptr ||
        (!deferred_ntt && !immediate_ntt) || (deferred_ntt && log_blowup == 0) ||
        node_count == 0 ||
        slot_count == 0 || group_size == 0 || !is_power_of_two(quotient_size) ||
        !is_power_of_two(quotient_degree) || quotient_degree > quotient_size ||
        quotient_size % quotient_degree != 0 || !is_power_of_two(next_step) ||
        next_step > quotient_size || log_blowup >= sizeof(size_t) * 8 ||
        main_width == 0 || stage2_width == 0 || main_height < quotient_size ||
        stage2_height < quotient_size ||
        (preprocessed_handle != nullptr && preprocessed_host != nullptr) ||
        (preprocessed_host != nullptr &&
         (preprocessed_width == 0 || preprocessed_height < quotient_size)) ||
        (lookup_count != 0 && lookups == nullptr) ||
        (lookup_arg_count != 0 && lookup_args == nullptr)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;
    const size_t trace_height = quotient_size / quotient_degree;
    if (trace_height > (SIZE_MAX >> log_blowup)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t lde_height = trace_height << log_blowup;
    const size_t width = D * quotient_degree;
    if (!product_fits(lde_height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    PackedQuotientProgram prog{};
    pack_quotient_nodes<D>(
        static_cast<const ConstraintNode*>(nodes), node_count, slot_count,
        static_cast<const QuotientRoot*>(roots), root_count,
        static_cast<const QuotientLookup*>(lookups), lookup_count,
        lookup_args, lookup_arg_count, group_size, alpha, constraint_count, &prog);
    const size_t eff_slots = prog.effective_slot_count;
    const size_t eff_nodes = prog.packed ? prog.packed_node_count : node_count;
    auto align8=[](size_t n){return (n+7)&~size_t(7);}; size_t bytes=0;
    auto reserve=[&](size_t n){size_t at=bytes;bytes+=align8(n);return at;};
    const size_t on = prog.packed
        ? reserve(prog.packed_node_count * sizeof(uint64_t))
        : reserve(node_count * sizeof(ConstraintNode));
    const size_t oc = prog.packed ? reserve(prog.const_count * sizeof(uint64_t)) : 0;
    const size_t ora = prog.packed ? reserve(prog.unique_root_count * D * sizeof(uint64_t)) : 0;
    const size_t ola = prog.packed ? reserve(prog.lookup_alpha_count * sizeof(uint64_t)) : 0;
    const size_t oroot = prog.packed ? 0 : reserve(root_count * sizeof(QuotientRoot));
    const size_t ol=reserve(lookup_count*sizeof(QuotientLookup)), oa=reserve(lookup_arg_count*sizeof(uint32_t));
    const size_t op=reserve(public_count*sizeof(uint64_t)), os=reserve(4*quotient_size*sizeof(uint64_t));
    const size_t oalpha = prog.packed ? 0 : reserve(D * constraint_count * sizeof(uint64_t));
    const size_t od=reserve(D*sizeof(uint64_t));
    const size_t oo=deferred_ntt ? 0 : reserve(D*quotient_size*sizeof(uint64_t));
    uint8_t* allocation=nullptr;
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&allocation),bytes);
    auto cp=[&](size_t at,const void* src,size_t n){if(status==cudaSuccess&&n!=0)status=cudaMemcpyAsync(allocation+at,src,n,cudaMemcpyHostToDevice,cudaStreamPerThread);};
    if (prog.packed) {
        cp(on, prog.packed_nodes, prog.packed_node_count * sizeof(uint64_t));
        cp(oc, prog.const_pool, prog.const_count * sizeof(uint64_t));
        cp(ora, prog.root_alpha, prog.unique_root_count * D * sizeof(uint64_t));
        cp(ola, prog.lookup_alpha, prog.lookup_alpha_count * sizeof(uint64_t));
        cp(ol, prog.packed_lookups, prog.packed_lookup_count * sizeof(QuotientLookup));
        cp(oa, prog.packed_lookup_args, prog.packed_lookup_arg_count * sizeof(uint32_t));
    } else {
        cp(on, nodes, node_count * sizeof(ConstraintNode));
        cp(oroot, roots, root_count * sizeof(QuotientRoot));
        cp(ol, lookups, lookup_count * sizeof(QuotientLookup));
        cp(oa, lookup_args, lookup_arg_count * sizeof(uint32_t));
        cp(oalpha, alpha, D * constraint_count * sizeof(uint64_t));
    }
    cp(op,publics,public_count*sizeof(uint64_t));
    cp(od,delta,D*sizeof(uint64_t));
    auto* dn_packed = prog.packed ? reinterpret_cast<const uint64_t*>(allocation + on) : nullptr;
    auto* dc_pool = (prog.packed && prog.const_count != 0) ? reinterpret_cast<const uint64_t*>(allocation + oc) : nullptr;
    auto* d_root_alpha = (prog.packed && prog.unique_root_count != 0) ? reinterpret_cast<const uint64_t*>(allocation + ora) : nullptr;
    auto* d_lookup_alpha = prog.packed ? reinterpret_cast<const uint64_t*>(allocation + ola) : nullptr;
    auto* dn_raw = prog.packed ? nullptr : reinterpret_cast<const ConstraintNode*>(allocation + on);
    auto* dr = prog.packed ? nullptr : reinterpret_cast<const QuotientRoot*>(allocation + oroot);
    auto* dl=reinterpret_cast<QuotientLookup*>(allocation+ol);auto* da=reinterpret_cast<uint32_t*>(allocation+oa);
    auto* dp=reinterpret_cast<uint64_t*>(allocation+op);auto* ds=reinterpret_cast<uint64_t*>(allocation+os);
    auto* dal = prog.packed ? nullptr : reinterpret_cast<const uint64_t*>(allocation + oalpha);
    auto* dd=reinterpret_cast<uint64_t*>(allocation+od);

    ResidentLde* lde=nullptr;
    uint64_t* quotient=nullptr;
    if (deferred_ntt) {
        if (status == cudaSuccess) status = create_resident_lde(&lde);
        if (status == cudaSuccess) {
            lde->height = lde_height;
            lde->width = width;
            status = cudaMalloc(reinterpret_cast<void**>(&lde->values),
                                lde_height * width * sizeof(uint64_t));
        }
        if (status == cudaSuccess) {
            quotient = lde->values + D * quotient_size;
        }
    } else {
        quotient = reinterpret_cast<uint64_t*>(allocation + oo);
    }
    if(status==cudaSuccess)status=generate_coset_selectors(ds,quotient_size,next_step,
        coset_shift,coset_generator,trace_last,vanishing_start,vanishing_step,true);

    const uint64_t* device_weights=nullptr;
    if(status==cudaSuccess && !deferred_ntt)status=cached_device_constants(device_id,slice_weights,quotient_degree,4,slice_weights[0],quotient_degree>1?slice_weights[1]:0,&device_weights);

    const auto* prep_resident=static_cast<const ResidentLde*>(preprocessed_handle);
    const auto* main_resident=static_cast<const ResidentLde*>(main_handle);
    const auto* stage2_resident=static_cast<const ResidentLde*>(stage2_handle);
    if (status==cudaSuccess &&
        ((prep_resident && prep_resident->height < quotient_size) ||
         (main_resident && main_resident->height < quotient_size) ||
         (stage2_resident && stage2_resident->height < quotient_size))) {
        status=cudaErrorInvalidValue;
    }

    QuotientHostSource host_sources[3];
    size_t host_source_count=0;
    size_t staged_row_width=0;
    bool needs_next[3]={false,false,true};
    const auto* host_nodes=static_cast<const ConstraintNode*>(nodes);
    for(size_t i=0;i<node_count;++i)if(host_nodes[i].op==1&&(host_nodes[i].aux&1U))
        needs_next[host_nodes[i].aux/2]=true;
    const auto add_host=[&](const uint64_t* values,size_t source_width,bool source_needs_next){
        if(values){host_sources[host_source_count++]={values,source_width,0,source_needs_next};
            staged_row_width+=(source_needs_next?2:1)*source_width;}
    };
    add_host(preprocessed_host,preprocessed_width,needs_next[0]);
    add_host(main_host,main_width,needs_next[1]);
    add_host(stage2_host,stage2_width,needs_next[2]);
    if(status==cudaSuccess && staged_row_width==0)status=cudaErrorInvalidValue;
    constexpr size_t STAGING_BUFFER_BYTES=size_t(512)<<20;
    size_t chunk_rows=0;
    if(status==cudaSuccess){
        const size_t row_bytes=staged_row_width*sizeof(uint64_t);
        chunk_rows=STAGING_BUFFER_BYTES/row_bytes;
        if(chunk_rows==0)chunk_rows=1;
        if(chunk_rows>quotient_size)chunk_rows=quotient_size;
        if(chunk_rows>=128)chunk_rows=(chunk_rows/128)*128;
    }
    const size_t staging_elements=chunk_rows*staged_row_width;
    const size_t staging_bytes=staging_elements*sizeof(uint64_t);
    size_t staging_offset=0;
    for(size_t i=0;i<host_source_count;++i){auto& source=host_sources[i];
        source.offset=staging_offset;
        staging_offset+=chunk_rows*source.width*(source.needs_next?2:1);
    }
    PinnedHostBuffer host_staging[2];
    uint64_t* device_staging[2]={nullptr,nullptr};
    cudaStream_t streams[2]={nullptr,nullptr};
    bool stream_busy[2]={false,false};
    for(size_t i=0;i<2&&status==cudaSuccess;++i){
        status=host_staging[i].allocate(staging_bytes);
        if(status==cudaSuccess)status=persistent_malloc(reinterpret_cast<void**>(&device_staging[i]),staging_bytes);
        if(status==cudaSuccess)status=cudaStreamCreateWithFlags(&streams[i],cudaStreamNonBlocking);
    }

    QuotientLaunchConfig launch{};
    if(status==cudaSuccess)status=choose_quotient_launch<Ext>(device_id,eff_slots,prog.packed,&launch);
    uint64_t* scratch[2]={nullptr,nullptr};
    if(status==cudaSuccess&&launch.global){
        const size_t scratch_bytes=launch.block_cap*launch.mem_slots*launch.tile*sizeof(uint64_t);
        status=persistent_malloc(reinterpret_cast<void**>(&scratch[0]),scratch_bytes);
        if(status==cudaSuccess)status=persistent_malloc(reinterpret_cast<void**>(&scratch[1]),scratch_bytes);
    }

    cudaEvent_t inputs_ready=nullptr;
    if(status==cudaSuccess)status=cudaEventCreateWithFlags(&inputs_ready,cudaEventDisableTiming);
    if(status==cudaSuccess)status=cudaEventRecord(inputs_ready,cudaStreamPerThread);
    for(size_t i=0;i<2&&status==cudaSuccess;++i)
        status=cudaStreamWaitEvent(streams[i],inputs_ready,0);

    const unsigned int log_size=static_cast<unsigned int>(__builtin_ctzll(quotient_size));
    const auto pack=[&](uint64_t* destination,size_t storage_start,size_t count){
        const long online=sysconf(_SC_NPROCESSORS_ONLN);
        size_t workers=online>0?static_cast<size_t>(online):1;
        if(workers>64)workers=64;
        const size_t useful=(count+4095)/4096;
        if(workers>useful)workers=useful;
        if(workers==0)workers=1;
        pthread_t threads[64];
        QuotientPackTask tasks[64];
        bool launched[64]={};
        for(size_t worker=0;worker<workers;++worker){
            tasks[worker]={destination,host_sources,host_source_count,storage_start,0,
                count*worker/workers,count*(worker+1)/workers,quotient_size,next_step,log_size};
            if(pthread_create(&threads[worker],nullptr,pack_quotient_rows,&tasks[worker])==0)
                launched[worker]=true;
            else
                pack_quotient_rows(&tasks[worker]);
        }
        for(size_t worker=0;worker<workers;++worker)if(launched[worker])pthread_join(threads[worker],nullptr);
    };

    size_t chunk=0;
    for(size_t storage_start=0;status==cudaSuccess&&storage_start<quotient_size;storage_start+=chunk_rows,++chunk){
        const size_t buffer=chunk&1U;
        const size_t count=std::min(chunk_rows,quotient_size-storage_start);
        if(stream_busy[buffer])status=cudaStreamSynchronize(streams[buffer]);
        if(status!=cudaSuccess)break;
        pack(host_staging[buffer].get(),storage_start,count);
        for(size_t i=0;i<host_source_count;++i){const auto& source=host_sources[i];
            const size_t copy_bytes=count*source.width*(source.needs_next?2:1)*sizeof(uint64_t);
            status=cudaMemcpyAsync(device_staging[buffer]+source.offset,
                host_staging[buffer].get()+source.offset,copy_bytes,cudaMemcpyHostToDevice,streams[buffer]);
            if(status!=cudaSuccess)break;
        }
        if(status!=cudaSuccess)break;
        const auto staged_source=[&](const uint64_t* host,size_t source_width,const ResidentLde* resident){
            if(!host)return QuotientMatrix{resident?resident->values:nullptr,resident?resident->width:0,false,false};
            size_t offset=0;bool source_needs_next=false;
            for(size_t i=0;i<host_source_count;++i){const auto& source=host_sources[i];if(source.values==host){offset=source.offset;source_needs_next=source.needs_next;break;}}
            return QuotientMatrix{device_staging[buffer]+offset,source_width,true,source_needs_next};
        };
        const QuotientMatrix prep=staged_source(preprocessed_host,preprocessed_width,prep_resident);
        const QuotientMatrix main=staged_source(main_host,main_width,main_resident);
        const QuotientMatrix stage2=staged_source(stage2_host,stage2_width,stage2_resident);
        size_t blocks=(count+launch.tile-1)/launch.tile;if(blocks>launch.block_cap)blocks=launch.block_cap;
        status = launch_quotient_eval<Ext>(
            launch, blocks, streams[buffer], prog.packed, quotient,
            dn_packed, dc_pool, d_root_alpha, d_lookup_alpha,
            dn_raw, eff_nodes, eff_slots,
            dr, root_count, dl, lookup_count, da, group_size,
            prep, main, stage2, dp, ds, dal, dd, ext_w, quotient_size, next_step,
            scratch[buffer], storage_start, count, true);
        stream_busy[buffer]=status==cudaSuccess;
    }
    for(size_t i=0;i<2;++i)if(streams[i]){
        const cudaError_t synced=cudaStreamSynchronize(streams[i]);
        if(status==cudaSuccess)status=synced;
    }

    if (!deferred_ntt) {
        if(status==cudaSuccess)status=forward_in_place(device_id, quotient,quotient_size,D,quotient_plan);
        if(status==cudaSuccess)status=create_resident_lde(&lde);
        if(status==cudaSuccess){lde->height=lde_height;lde->width=width;status=cudaMalloc(reinterpret_cast<void**>(&lde->values),lde_height*width*sizeof(uint64_t));}
        const size_t tail_elements = (lde_height - trace_height) * width;
        if(status==cudaSuccess && tail_elements!=0)status=cudaMemsetAsync(lde->values+trace_height*width,0,tail_elements*sizeof(uint64_t),cudaStreamPerThread);
        if(status==cudaSuccess){
            gather_shifted_quotient_slices<<<blocks_for(trace_height*width),THREADS,0,cudaStreamPerThread>>>(
                lde->values,quotient,device_weights,quotient_size,trace_height,quotient_degree,D);
            status=cudaGetLastError();
        }
        if(status==cudaSuccess)status=forward_in_place(device_id, lde->values,lde_height,width,lde_plan);
    }
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = synced;
    if(status==cudaSuccess)*output_handle=lde;else if(lde)destroy_resident_lde(lde);
    for(size_t i=0;i<2;++i){
        if(streams[i])cudaStreamDestroy(streams[i]);
        if(device_staging[i])persistent_free(device_staging[i]);
        if(scratch[i])persistent_free(scratch[i]);
    }
    if(inputs_ready)cudaEventDestroy(inputs_ready);
    cudaFree(allocation);
    return static_cast<int>(status);
}
} // namespace

extern "C" int multi_stark_cuda_quotient_values(
    int device_id, uint64_t* output, const void* nodes, size_t node_count,
    size_t slot_count,
    const void* roots, size_t root_count, const void* lookups,
    size_t lookup_count, const uint32_t* lookup_args, size_t lookup_arg_count,
    size_t group_size, const void* preprocessed_handle, const void* main_handle,
    const void* stage2_handle, const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step,
    const uint64_t* alpha, size_t constraint_count,
    const uint64_t* delta, uint64_t ext_w, size_t quotient_size,
    size_t next_step) {
    return quotient_values_impl<Ext2>(
        device_id, output, nodes, node_count, slot_count, roots, root_count,
        lookups, lookup_count, lookup_args, lookup_arg_count, group_size,
        preprocessed_handle, main_handle, stage2_handle, publics, public_count,
        coset_shift, coset_generator, trace_last, vanishing_start,
        vanishing_step, alpha, constraint_count, delta, ext_w, quotient_size,
        next_step);
}

extern "C" int multi_stark_cuda_quotient_values_ext3(
    int device_id, uint64_t* output, const void* nodes, size_t node_count,
    size_t slot_count,
    const void* roots, size_t root_count, const void* lookups,
    size_t lookup_count, const uint32_t* lookup_args, size_t lookup_arg_count,
    size_t group_size, const void* preprocessed_handle, const void* main_handle,
    const void* stage2_handle, const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step,
    const uint64_t* alpha, size_t constraint_count,
    const uint64_t* delta, size_t quotient_size, size_t next_step) {
    return quotient_values_impl<Ext3>(
        device_id, output, nodes, node_count, slot_count, roots, root_count,
        lookups, lookup_count, lookup_args, lookup_arg_count, group_size,
        preprocessed_handle, main_handle, stage2_handle, publics, public_count,
        coset_shift, coset_generator, trace_last, vanishing_start,
        vanishing_step, alpha, constraint_count, delta, 0, quotient_size,
        next_step);
}

extern "C" int multi_stark_cuda_quotient_values_ext5(
    int device_id, uint64_t* output, const void* nodes, size_t node_count,
    size_t slot_count,
    const void* roots, size_t root_count, const void* lookups,
    size_t lookup_count, const uint32_t* lookup_args, size_t lookup_arg_count,
    size_t group_size, const void* preprocessed_handle, const void* main_handle,
    const void* stage2_handle, const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step,
    const uint64_t* alpha, size_t constraint_count,
    const uint64_t* delta, size_t quotient_size, size_t next_step) {
    return quotient_values_impl<Ext5>(
        device_id, output, nodes, node_count, slot_count, roots, root_count,
        lookups, lookup_count, lookup_args, lookup_arg_count, group_size,
        preprocessed_handle, main_handle, stage2_handle, publics, public_count,
        coset_shift, coset_generator, trace_last, vanishing_start,
        vanishing_step, alpha, constraint_count, delta, 0, quotient_size,
        next_step);
}

extern "C" int multi_stark_cuda_quotient_lde(
    int device_id, void** output_handle, const void* nodes, size_t node_count,
    size_t slot_count, const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size, const void* preprocessed_handle,
    const void* main_handle, const void* stage2_handle, const uint64_t* publics,
    size_t public_count, uint64_t coset_shift, uint64_t coset_generator,
    uint64_t trace_last, uint64_t vanishing_start, uint64_t vanishing_step,
    const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta, uint64_t ext_w,
    size_t quotient_size, size_t next_step, size_t quotient_degree,
    size_t log_blowup, const MultiStarkNttPlan* quotient_plan,
    const MultiStarkNttPlan* lde_plan, const uint64_t* slice_weights) {
    return quotient_lde_impl<Ext2>(
        device_id, output_handle, nodes, node_count, slot_count, roots,
        root_count, lookups, lookup_count, lookup_args, lookup_arg_count,
        group_size, preprocessed_handle, main_handle, stage2_handle, publics,
        public_count, coset_shift, coset_generator, trace_last, vanishing_start,
        vanishing_step, alpha, constraint_count, delta, ext_w, quotient_size,
        next_step, quotient_degree, log_blowup, quotient_plan, lde_plan,
        slice_weights);
}

extern "C" int multi_stark_cuda_quotient_lde_ext3(
    int device_id, void** output_handle, const void* nodes, size_t node_count,
    size_t slot_count, const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size, const void* preprocessed_handle,
    const void* main_handle, const void* stage2_handle, const uint64_t* publics,
    size_t public_count, uint64_t coset_shift, uint64_t coset_generator,
    uint64_t trace_last, uint64_t vanishing_start, uint64_t vanishing_step,
    const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta,
    size_t quotient_size, size_t next_step, size_t quotient_degree,
    size_t log_blowup, const MultiStarkNttPlan* quotient_plan,
    const MultiStarkNttPlan* lde_plan, const uint64_t* slice_weights) {
    return quotient_lde_impl<Ext3>(
        device_id, output_handle, nodes, node_count, slot_count, roots,
        root_count, lookups, lookup_count, lookup_args, lookup_arg_count,
        group_size, preprocessed_handle, main_handle, stage2_handle, publics,
        public_count, coset_shift, coset_generator, trace_last, vanishing_start,
        vanishing_step, alpha, constraint_count, delta, 0, quotient_size,
        next_step, quotient_degree, log_blowup, quotient_plan, lde_plan,
        slice_weights);
}

extern "C" int multi_stark_cuda_quotient_lde_mixed(
    int device_id, void** output_handle, const void* nodes, size_t node_count,
    size_t slot_count, const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size,
    const void* preprocessed_handle, const uint64_t* preprocessed_host,
    size_t preprocessed_height, size_t preprocessed_width,
    const void* main_handle, const uint64_t* main_host,
    size_t main_height, size_t main_width,
    const void* stage2_handle, const uint64_t* stage2_host,
    size_t stage2_height, size_t stage2_width,
    const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta, uint64_t ext_w,
    size_t quotient_size, size_t next_step, size_t quotient_degree,
    size_t log_blowup, const MultiStarkNttPlan* quotient_plan,
    const MultiStarkNttPlan* lde_plan, const uint64_t* slice_weights) {
    return quotient_lde_mixed_impl<Ext2>(
        device_id, output_handle, nodes, node_count, slot_count, roots,
        root_count, lookups, lookup_count, lookup_args, lookup_arg_count,
        group_size, preprocessed_handle, preprocessed_host, preprocessed_height,
        preprocessed_width, main_handle, main_host, main_height, main_width,
        stage2_handle, stage2_host, stage2_height, stage2_width, publics,
        public_count, coset_shift, coset_generator, trace_last, vanishing_start,
        vanishing_step, alpha, constraint_count, delta, ext_w, quotient_size,
        next_step, quotient_degree, log_blowup, quotient_plan, lde_plan,
        slice_weights);
}

extern "C" int multi_stark_cuda_quotient_lde_mixed_ext3(
    int device_id, void** output_handle, const void* nodes, size_t node_count,
    size_t slot_count, const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size,
    const void* preprocessed_handle, const uint64_t* preprocessed_host,
    size_t preprocessed_height, size_t preprocessed_width,
    const void* main_handle, const uint64_t* main_host,
    size_t main_height, size_t main_width,
    const void* stage2_handle, const uint64_t* stage2_host,
    size_t stage2_height, size_t stage2_width,
    const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta,
    size_t quotient_size, size_t next_step, size_t quotient_degree,
    size_t log_blowup, const MultiStarkNttPlan* quotient_plan,
    const MultiStarkNttPlan* lde_plan, const uint64_t* slice_weights) {
    return quotient_lde_mixed_impl<Ext3>(
        device_id, output_handle, nodes, node_count, slot_count, roots,
        root_count, lookups, lookup_count, lookup_args, lookup_arg_count,
        group_size, preprocessed_handle, preprocessed_host, preprocessed_height,
        preprocessed_width, main_handle, main_host, main_height, main_width,
        stage2_handle, stage2_host, stage2_height, stage2_width, publics,
        public_count, coset_shift, coset_generator, trace_last, vanishing_start,
        vanishing_step, alpha, constraint_count, delta, 0, quotient_size,
        next_step, quotient_degree, log_blowup, quotient_plan, lde_plan,
        slice_weights);
}

// Phase B1 of deferred quotient LDE: transforms the staged quotient values at
// `lde->values + ext_degree * quotient_size` (height `quotient_size`, width
// `ext_degree`) in-place across `count` same-size circuits in one batched NTT.
extern "C" int multi_stark_cuda_quotient_forward_batch(
    int device_id, void* const* handles, size_t count, size_t quotient_size,
    size_t ext_degree, const MultiStarkNttPlan* plan) {
    if (handles == nullptr || count == 0 || plan == nullptr ||
        plan->shift_powers != nullptr || !is_power_of_two(quotient_size) ||
        (ext_degree != 2 && ext_degree != 3 && ext_degree != 5)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (count > UINT32_MAX / ext_degree) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t total_width = count * ext_degree;
    const size_t staged_elements = ext_degree * quotient_size;
    if (!product_fits(quotient_size, total_width) ||
        staged_elements > SIZE_MAX / 2 ||
        !plan_matches(plan, quotient_size, total_width, quotient_size)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t i = 0; i < count; ++i) {
        const auto* lde = static_cast<const ResidentLde*>(handles[i]);
        if (lde == nullptr || lde->values == nullptr ||
            !product_fits(lde->height, lde->width) ||
            lde->height * lde->width < 2 * staged_elements) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    constexpr size_t STACK_BATCH = 64;
    MultiStarkLdeGroupItem inline_items[STACK_BATCH];
    MultiStarkLdeGroupItem* heap_items = nullptr;
    MultiStarkLdeGroupItem* items = inline_items;
    if (count > STACK_BATCH) {
        heap_items = new (std::nothrow) MultiStarkLdeGroupItem[count];
        if (heap_items == nullptr) {
            return static_cast<int>(cudaErrorMemoryAllocation);
        }
        items = heap_items;
    }
    uint32_t col_prefix = 0;
    for (size_t i = 0; i < count; ++i) {
        auto* lde = static_cast<ResidentLde*>(handles[i]);
        uint64_t* staged = lde->values + staged_elements;
        items[i] = {staged, staged, static_cast<uint32_t>(ext_degree), col_prefix};
        col_prefix += static_cast<uint32_t>(ext_degree);
    }
    status = static_cast<cudaError_t>(
        multi_stark_sppark_forward_group(device_id, items, count, plan));
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = synced;
    }
    delete[] heap_items;
    return static_cast<int>(status);
}

// Phase B1 (ZK) of deferred quotient LDE: transforms staged quotient values at
// `lde->values + 2 * ext_degree * quotient_size` (height `quotient_size`, width
// `ext_degree`) in-place across `count` same-size circuits in one batched NTT,
// leaving `[0, 2 * ext_degree * quotient_size)` free for telescoping ZK slices.
extern "C" int multi_stark_cuda_quotient_forward_zk_batch(
    int device_id, void* const* handles, size_t count, size_t quotient_size,
    size_t ext_degree, const MultiStarkNttPlan* plan) {
    if (handles == nullptr || count == 0 || plan == nullptr ||
        plan->shift_powers != nullptr || !is_power_of_two(quotient_size) ||
        (ext_degree != 2 && ext_degree != 3 && ext_degree != 5)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (count > UINT32_MAX / ext_degree) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t total_width = count * ext_degree;
    const size_t staged_elements = ext_degree * quotient_size;
    if (!product_fits(quotient_size, total_width) ||
        staged_elements > SIZE_MAX / 3 ||
        !plan_matches(plan, quotient_size, total_width, quotient_size)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t i = 0; i < count; ++i) {
        const auto* lde = static_cast<const ResidentLde*>(handles[i]);
        if (lde == nullptr || lde->values == nullptr ||
            !product_fits(lde->height, lde->width) ||
            lde->height * lde->width < 3 * staged_elements) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    constexpr size_t STACK_BATCH = 64;
    MultiStarkLdeGroupItem inline_items[STACK_BATCH];
    MultiStarkLdeGroupItem* heap_items = nullptr;
    MultiStarkLdeGroupItem* items = inline_items;
    if (count > STACK_BATCH) {
        heap_items = new (std::nothrow) MultiStarkLdeGroupItem[count];
        if (heap_items == nullptr) {
            return static_cast<int>(cudaErrorMemoryAllocation);
        }
        items = heap_items;
    }
    uint32_t col_prefix = 0;
    for (size_t i = 0; i < count; ++i) {
        auto* lde = static_cast<ResidentLde*>(handles[i]);
        uint64_t* staged = lde->values + 2 * staged_elements;
        items[i] = {staged, staged, static_cast<uint32_t>(ext_degree), col_prefix};
        col_prefix += static_cast<uint32_t>(ext_degree);
    }
    status = static_cast<cudaError_t>(
        multi_stark_sppark_forward_group(device_id, items, count, plan));
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = synced;
    }
    delete[] heap_items;
    return static_cast<int>(status);
}

// Phase B2 of deferred quotient LDE: scatters transformed quotient coefficients
// from `lde->values + ext_degree * quotient_size` into `lde->values[0..trace_height*width)`
// and zero-pads the tail `[trace_height*width, lde_height*width)` for `count`
// circuits asynchronously on `cudaStreamPerThread` with one final sync.
extern "C" int multi_stark_cuda_quotient_gather_slices_batch(
    int device_id, void* const* handles, const size_t* quotient_sizes,
    const size_t* quotient_degrees, const uint64_t* const* slice_weights,
    size_t count, size_t ext_degree, size_t log_blowup) {
    if (handles == nullptr || quotient_sizes == nullptr ||
        quotient_degrees == nullptr || slice_weights == nullptr || count == 0 ||
        (ext_degree != 2 && ext_degree != 3 && ext_degree != 5) || log_blowup == 0 ||
        log_blowup >= sizeof(size_t) * 8) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t i = 0; i < count; ++i) {
        const auto* lde = static_cast<const ResidentLde*>(handles[i]);
        const size_t qsize = quotient_sizes[i];
        const size_t qdeg = quotient_degrees[i];
        if (lde == nullptr || lde->values == nullptr ||
            slice_weights[i] == nullptr || !is_power_of_two(qsize) ||
            !is_power_of_two(qdeg) || qdeg > qsize || qsize % qdeg != 0) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        const size_t trace_height = qsize / qdeg;
        if (trace_height > (SIZE_MAX >> log_blowup)) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        const size_t lde_height = trace_height << log_blowup;
        const size_t width = ext_degree * qdeg;
        if (!product_fits(lde_height, width) || lde->height != lde_height ||
            lde->width != width) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    cudaError_t status = cudaSetDevice(device_id);
    for (size_t i = 0; status == cudaSuccess && i < count; ++i) {
        auto* lde = static_cast<ResidentLde*>(handles[i]);
        const size_t qsize = quotient_sizes[i];
        const size_t qdeg = quotient_degrees[i];
        const size_t trace_height = qsize / qdeg;
        const size_t lde_height = trace_height << log_blowup;
        const size_t width = ext_degree * qdeg;
        const uint64_t* device_weights = nullptr;
        status = cached_device_constants(
            device_id, slice_weights[i], qdeg, 4, slice_weights[i][0],
            qdeg > 1 ? slice_weights[i][1] : 0, &device_weights);
        if (status == cudaSuccess) {
            gather_shifted_quotient_slices<<<blocks_for(trace_height * width),
                                             THREADS, 0, cudaStreamPerThread>>>(
                lde->values, lde->values + ext_degree * qsize, device_weights,
                qsize, trace_height, qdeg, ext_degree);
            status = cudaGetLastError();
        }
        if (status == cudaSuccess) {
            const size_t tail_elements = (lde_height - trace_height) * width;
            status = cudaMemsetAsync(lde->values + trace_height * width, 0,
                                     tail_elements * sizeof(uint64_t),
                                     cudaStreamPerThread);
        }
    }
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = synced;
    }
    return static_cast<int>(status);
}

struct QuotientEvalBatchItem {
    const void* nodes;
    size_t node_count;
    size_t slot_count;
    const void* roots;
    size_t root_count;
    const void* lookups;
    size_t lookup_count;
    const uint32_t* lookup_args;
    size_t lookup_arg_count;
    size_t group_size;
    const void* preprocessed_handle;
    const void* main_handle;
    const void* stage2_handle;
    const uint64_t* publics;
    size_t public_count;
    const uint64_t* alpha;
    size_t constraint_count;
    const uint64_t* delta;
    size_t quotient_degree;
};

namespace {
template <typename Ext>
int quotient_eval_batch_impl(
    int device_id, void** output_handles, const QuotientEvalBatchItem* items,
    size_t count, uint64_t coset_shift, uint64_t coset_generator,
    uint64_t trace_last, uint64_t vanishing_start, uint64_t vanishing_step,
    uint64_t ext_w, size_t quotient_size, size_t next_step, size_t log_blowup,
    const void* const* delta_rows_handles = nullptr,
    bool logup_use_first = false, bool is_zk = false) {
    constexpr size_t D = ExtOps<Ext>::D;
    if (output_handles == nullptr || items == nullptr || count == 0 ||
        !is_power_of_two(quotient_size) || !is_power_of_two(next_step) ||
        next_step > quotient_size || log_blowup == 0 ||
        log_blowup >= sizeof(size_t) * 8) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t idx = 0; idx < count; ++idx) {
        output_handles[idx] = nullptr;
    }
    for (size_t idx = 0; idx < count; ++idx) {
        const auto& it = items[idx];
        const size_t num_slices = is_zk ? (2U * it.quotient_degree) : it.quotient_degree;
        if (it.nodes == nullptr || (it.root_count != 0 && it.roots == nullptr) ||
            it.main_handle == nullptr || it.stage2_handle == nullptr ||
            it.publics == nullptr || it.alpha == nullptr || it.delta == nullptr ||
            it.node_count == 0 || it.slot_count == 0 || it.group_size == 0 ||
            !is_power_of_two(it.quotient_degree) ||
            num_slices > quotient_size ||
            quotient_size % num_slices != 0 ||
            (it.lookup_count != 0 && it.lookups == nullptr) ||
            (it.lookup_arg_count != 0 && it.lookup_args == nullptr)) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        const size_t trace_height = quotient_size / num_slices;
        const size_t coeff_height = is_zk ? (2U * trace_height) : trace_height;
        if (coeff_height > (SIZE_MAX >> log_blowup)) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        const size_t lde_height = coeff_height << log_blowup;
        const size_t width = D * num_slices;
        if (!product_fits(lde_height, width)) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        if (delta_rows_handles != nullptr && delta_rows_handles[idx] != nullptr) {
            const auto* dl = static_cast<const ResidentLde*>(delta_rows_handles[idx]);
            if (dl->values == nullptr || dl->width != D || dl->height < quotient_size) {
                return static_cast<int>(cudaErrorInvalidValue);
            }
        }
    }

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    struct ItemOffsets {
        size_t on, oc, ora, ola, oroot, ol, oa, op, oalpha, od;
    };
    auto* progs = new (std::nothrow) PackedQuotientProgram[count];
    auto* offsets = new (std::nothrow) ItemOffsets[count];
    auto* launches = new (std::nothrow) QuotientLaunchConfig[count];
    auto* blocks_arr = new (std::nothrow) size_t[count];
    auto** ldes = new (std::nothrow) ResidentLde*[count]();
    if (!progs || !offsets || !launches || !blocks_arr || !ldes) {
        delete[] progs; delete[] offsets; delete[] launches;
        delete[] blocks_arr; delete[] ldes;
        return static_cast<int>(cudaErrorMemoryAllocation);
    }

    auto align8 = [](size_t n) { return (n + 7) & ~size_t(7); };
    size_t meta_bytes = 0;
    auto reserve = [&](size_t n) { size_t at = meta_bytes; meta_bytes += align8(n); return at; };
    for (size_t idx = 0; idx < count; ++idx) {
        const auto& it = items[idx];
        pack_quotient_nodes<D>(
            static_cast<const ConstraintNode*>(it.nodes), it.node_count, it.slot_count,
            static_cast<const QuotientRoot*>(it.roots), it.root_count,
            static_cast<const QuotientLookup*>(it.lookups), it.lookup_count,
            it.lookup_args, it.lookup_arg_count, it.group_size,
            it.alpha, it.constraint_count, &progs[idx]);
        auto& off = offsets[idx];
        off.on = progs[idx].packed
            ? reserve(progs[idx].packed_node_count * sizeof(uint64_t))
            : reserve(it.node_count * sizeof(ConstraintNode));
        off.oc = progs[idx].packed ? reserve(progs[idx].const_count * sizeof(uint64_t)) : 0;
        off.ora = progs[idx].packed ? reserve(progs[idx].unique_root_count * D * sizeof(uint64_t)) : 0;
        off.ola = progs[idx].packed ? reserve(progs[idx].lookup_alpha_count * sizeof(uint64_t)) : 0;
        off.oroot = progs[idx].packed ? 0 : reserve(it.root_count * sizeof(QuotientRoot));
        off.ol = reserve(it.lookup_count * sizeof(QuotientLookup));
        off.oa = reserve(it.lookup_arg_count * sizeof(uint32_t));
        off.op = reserve(it.public_count * sizeof(uint64_t));
        off.oalpha = progs[idx].packed ? 0 : reserve(D * it.constraint_count * sizeof(uint64_t));
        off.od = reserve(D * sizeof(uint64_t));
    }
    const size_t os = meta_bytes;
    const size_t total_alloc = meta_bytes + align8(4 * quotient_size * sizeof(uint64_t));

    uint8_t* meta_host = meta_bytes > 0 ? new (std::nothrow) uint8_t[meta_bytes] : nullptr;
    if (meta_bytes > 0 && meta_host == nullptr) {
        delete[] progs; delete[] offsets; delete[] launches;
        delete[] blocks_arr; delete[] ldes;
        return static_cast<int>(cudaErrorMemoryAllocation);
    }
    auto cp_host = [&](size_t at, const void* src, size_t n) {
        if (n != 0) std::memcpy(meta_host + at, src, n);
    };
    for (size_t idx = 0; idx < count; ++idx) {
        const auto& it = items[idx];
        const auto& off = offsets[idx];
        if (progs[idx].packed) {
            cp_host(off.on, progs[idx].packed_nodes, progs[idx].packed_node_count * sizeof(uint64_t));
            cp_host(off.oc, progs[idx].const_pool, progs[idx].const_count * sizeof(uint64_t));
            cp_host(off.ora, progs[idx].root_alpha, progs[idx].unique_root_count * D * sizeof(uint64_t));
            cp_host(off.ola, progs[idx].lookup_alpha, progs[idx].lookup_alpha_count * sizeof(uint64_t));
            cp_host(off.ol, progs[idx].packed_lookups, progs[idx].packed_lookup_count * sizeof(QuotientLookup));
            cp_host(off.oa, progs[idx].packed_lookup_args, progs[idx].packed_lookup_arg_count * sizeof(uint32_t));
        } else {
            cp_host(off.on, it.nodes, it.node_count * sizeof(ConstraintNode));
            cp_host(off.oroot, it.roots, it.root_count * sizeof(QuotientRoot));
            cp_host(off.ol, it.lookups, it.lookup_count * sizeof(QuotientLookup));
            cp_host(off.oa, it.lookup_args, it.lookup_arg_count * sizeof(uint32_t));
            cp_host(off.oalpha, it.alpha, D * it.constraint_count * sizeof(uint64_t));
        }
        cp_host(off.op, it.publics, it.public_count * sizeof(uint64_t));
        cp_host(off.od, it.delta, D * sizeof(uint64_t));
    }

    uint8_t* allocation = nullptr;
    if (status == cudaSuccess) {
        status = cudaMalloc(reinterpret_cast<void**>(&allocation), total_alloc);
    }
    if (status == cudaSuccess && meta_bytes > 0) {
        status = cudaMemcpyAsync(allocation, meta_host, meta_bytes,
                                 cudaMemcpyHostToDevice, cudaStreamPerThread);
    }
    uint64_t* ds = reinterpret_cast<uint64_t*>(allocation + os);
    if (status == cudaSuccess) {
        status = generate_coset_selectors(ds, quotient_size, next_step,
            coset_shift, coset_generator, trace_last, vanishing_start, vanishing_step, true);
    }

    auto* jits = new (std::nothrow) const multi_stark_quotient_jit::JitCompiledKernel*[count]();
    if (!jits) {
        cudaFree(allocation);
        delete[] meta_host;
        delete[] ldes;
        delete[] blocks_arr;
        delete[] launches;
        delete[] offsets;
        delete[] progs;
        return static_cast<int>(cudaErrorMemoryAllocation);
    }

    size_t max_scratch_bytes = 0;
    const bool log_launch = cuda_memory_log_enabled();
    for (size_t idx = 0; status == cudaSuccess && idx < count; ++idx) {
        const auto& it = items[idx];
        const size_t eff_slots = progs[idx].effective_slot_count;
        const bool has_delta_rows =
            (delta_rows_handles != nullptr && delta_rows_handles[idx] != nullptr);
        jits[idx] = (!has_delta_rows && !logup_use_first)
            ? lookup_or_compile_quotient_jit<Ext>(
                device_id, static_cast<const ConstraintNode*>(it.nodes), it.node_count, it.slot_count,
                static_cast<const QuotientRoot*>(it.roots), it.root_count,
                static_cast<const QuotientLookup*>(it.lookups), it.lookup_count,
                it.lookup_args, it.lookup_arg_count, it.group_size, progs[idx], quotient_size)
            : nullptr;
        if (jits[idx] != nullptr) {
            size_t sb = 0;
            status = compute_jit_launch(device_id, jits[idx], quotient_size, &blocks_arr[idx], &sb);
            if (status == cudaSuccess && sb > max_scratch_bytes) {
                max_scratch_bytes = sb;
            }
            if (status == cudaSuccess && log_launch) {
                fprintf(
                    stderr,
                    "[multi-stark cuda] quotient batch %zu/%zu: rows=%zu nodes=%zu jit=1 plan_slots=%zu eff_slots=%zu mem_slots=%zu tile=%zu blocks=%zu global=%d\n",
                    idx + 1, count, quotient_size, it.node_count,
                    it.slot_count, eff_slots, jits[idx]->mem_slots,
                    jits[idx]->tile, blocks_arr[idx], jits[idx]->global ? 1 : 0);
            }
        } else {
            status = choose_quotient_launch<Ext>(device_id, eff_slots, progs[idx].packed, &launches[idx]);
            if (status == cudaSuccess) {
                size_t blocks = (quotient_size + launches[idx].tile - 1) / launches[idx].tile;
                if (blocks > launches[idx].block_cap) blocks = launches[idx].block_cap;
                blocks_arr[idx] = blocks;
                if (launches[idx].global) {
                    const size_t sb = blocks * launches[idx].mem_slots * launches[idx].tile * sizeof(uint64_t);
                    if (sb > max_scratch_bytes) max_scratch_bytes = sb;
                }
                if (log_launch && (it.slot_count >= 64 || eff_slots >= 64 || launches[idx].global)) {
                    fprintf(
                        stderr,
                        "[multi-stark cuda] quotient batch %zu/%zu: rows=%zu nodes=%zu jit=0 packed=%d packed_nodes=%zu plan_slots=%zu eff_slots=%zu mem_slots=%zu tile=%zu blocks=%zu global=%d\n",
                        idx + 1, count, quotient_size, it.node_count,
                        progs[idx].packed ? 1 : 0, progs[idx].packed_node_count,
                        it.slot_count, eff_slots, launches[idx].mem_slots,
                        launches[idx].tile, blocks, launches[idx].global ? 1 : 0);
                }
            }
        }
    }
    uint64_t* scratch = nullptr;
    if (status == cudaSuccess && max_scratch_bytes > 0) {
        status = cudaMalloc(reinterpret_cast<void**>(&scratch), max_scratch_bytes);
    }

    for (size_t idx = 0; status == cudaSuccess && idx < count; ++idx) {
        const auto& it = items[idx];
        const auto& off = offsets[idx];
        const size_t eff_slots = progs[idx].effective_slot_count;
        const size_t eff_nodes = progs[idx].packed ? progs[idx].packed_node_count : it.node_count;
        const size_t num_slices = is_zk ? (2U * it.quotient_degree) : it.quotient_degree;
        const size_t trace_height = quotient_size / num_slices;
        const size_t coeff_height = is_zk ? (2U * trace_height) : trace_height;
        const size_t lde_height = coeff_height << log_blowup;
        const size_t width = D * num_slices;
        status = create_resident_lde(&ldes[idx]);
        if (status == cudaSuccess) {
            ldes[idx]->height = lde_height;
            ldes[idx]->width = width;
            status = cudaMalloc(reinterpret_cast<void**>(&ldes[idx]->values),
                                lde_height * width * sizeof(uint64_t));
        }
        if (status == cudaSuccess) {
            uint64_t* quotient = ldes[idx]->values + (is_zk ? 2U : 1U) * D * quotient_size;
            const auto* prep = static_cast<const ResidentLde*>(it.preprocessed_handle);
            const auto* main = static_cast<const ResidentLde*>(it.main_handle);
            const auto* stage2 = static_cast<const ResidentLde*>(it.stage2_handle);
            const uint64_t* delta_rows_ptr =
                (delta_rows_handles != nullptr && delta_rows_handles[idx] != nullptr)
                    ? static_cast<const ResidentLde*>(delta_rows_handles[idx])->values
                    : nullptr;
            const uint64_t* dn_packed = progs[idx].packed
                ? reinterpret_cast<const uint64_t*>(allocation + off.on) : nullptr;
            const uint64_t* dc_pool = (progs[idx].packed && progs[idx].const_count != 0)
                ? reinterpret_cast<const uint64_t*>(allocation + off.oc) : nullptr;
            const uint64_t* d_root_alpha = (progs[idx].packed && progs[idx].unique_root_count != 0)
                ? reinterpret_cast<const uint64_t*>(allocation + off.ora) : nullptr;
            const uint64_t* d_lookup_alpha = progs[idx].packed
                ? reinterpret_cast<const uint64_t*>(allocation + off.ola) : nullptr;
            const ConstraintNode* dn_raw = progs[idx].packed
                ? nullptr : reinterpret_cast<const ConstraintNode*>(allocation + off.on);
            const QuotientRoot* dr = progs[idx].packed
                ? nullptr : reinterpret_cast<const QuotientRoot*>(allocation + off.oroot);
            const uint64_t* dal = progs[idx].packed
                ? nullptr : reinterpret_cast<const uint64_t*>(allocation + off.oalpha);
            if (jits[idx] != nullptr) {
                status = launch_quotient_jit(
                    jits[idx], blocks_arr[idx], cudaStreamPerThread, quotient,
                    d_root_alpha, d_lookup_alpha,
                    {prep ? prep->values : nullptr, prep ? prep->width : 0, false, false},
                    {main->values, main->width, false, false},
                    {stage2->values, stage2->width, false, false},
                    reinterpret_cast<const uint64_t*>(allocation + off.op),
                    ds,
                    reinterpret_cast<const uint64_t*>(allocation + off.od),
                    ext_w, quotient_size, next_step,
                    jits[idx]->global ? scratch : nullptr, 0, quotient_size);
            } else {
                status = launch_quotient_eval<Ext>(
                    launches[idx], blocks_arr[idx], cudaStreamPerThread, progs[idx].packed,
                    quotient, dn_packed, dc_pool, d_root_alpha, d_lookup_alpha,
                    dn_raw, eff_nodes, eff_slots,
                    dr, it.root_count,
                    reinterpret_cast<const QuotientLookup*>(allocation + off.ol), it.lookup_count,
                    reinterpret_cast<const uint32_t*>(allocation + off.oa), it.group_size,
                    {prep ? prep->values : nullptr, prep ? prep->width : 0, false, false},
                    {main->values, main->width, false, false},
                    {stage2->values, stage2->width, false, false},
                    reinterpret_cast<const uint64_t*>(allocation + off.op),
                    ds, dal,
                    reinterpret_cast<const uint64_t*>(allocation + off.od),
                    ext_w, quotient_size, next_step,
                    launches[idx].global ? scratch : nullptr, 0, quotient_size, true,
                    delta_rows_ptr, logup_use_first);
            }
        }
    }

    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        status = synced;
    }
    if (status == cudaSuccess) {
        for (size_t idx = 0; idx < count; ++idx) {
            output_handles[idx] = ldes[idx];
        }
    } else {
        for (size_t idx = 0; idx < count; ++idx) {
            if (ldes[idx] != nullptr) destroy_resident_lde(ldes[idx]);
            output_handles[idx] = nullptr;
        }
    }
    cudaFree(scratch);
    cudaFree(allocation);
    delete[] jits;
    delete[] meta_host;
    delete[] ldes;
    delete[] blocks_arr;
    delete[] launches;
    delete[] offsets;
    delete[] progs;
    return static_cast<int>(status);
}
} // namespace

extern "C" int multi_stark_cuda_quotient_eval_batch_ext2(
    int device_id, void** output_handles, const QuotientEvalBatchItem* items,
    size_t count, uint64_t coset_shift, uint64_t coset_generator,
    uint64_t trace_last, uint64_t vanishing_start, uint64_t vanishing_step,
    uint64_t ext_w, size_t quotient_size, size_t next_step, size_t log_blowup) {
    return quotient_eval_batch_impl<Ext2>(
        device_id, output_handles, items, count, coset_shift, coset_generator,
        trace_last, vanishing_start, vanishing_step, ext_w, quotient_size,
        next_step, log_blowup);
}

extern "C" int multi_stark_cuda_quotient_eval_batch_ext3(
    int device_id, void** output_handles, const QuotientEvalBatchItem* items,
    size_t count, uint64_t coset_shift, uint64_t coset_generator,
    uint64_t trace_last, uint64_t vanishing_start, uint64_t vanishing_step,
    size_t quotient_size, size_t next_step, size_t log_blowup) {
    return quotient_eval_batch_impl<Ext3>(
        device_id, output_handles, items, count, coset_shift, coset_generator,
        trace_last, vanishing_start, vanishing_step, 0, quotient_size,
        next_step, log_blowup);
}

extern "C" int multi_stark_cuda_quotient_eval_batch_ext5(
    int device_id, void** output_handles, const QuotientEvalBatchItem* items,
    size_t count, uint64_t coset_shift, uint64_t coset_generator,
    uint64_t trace_last, uint64_t vanishing_start, uint64_t vanishing_step,
    size_t quotient_size, size_t next_step, size_t log_blowup) {
    return quotient_eval_batch_impl<Ext5>(
        device_id, output_handles, items, count, coset_shift, coset_generator,
        trace_last, vanishing_start, vanishing_step, 0, quotient_size,
        next_step, log_blowup);
}

extern "C" int multi_stark_cuda_quotient_eval_batch_zk_ext5(
    int device_id, void** output_handles, const QuotientEvalBatchItem* items,
    const void* const* delta_rows_handles, bool logup_use_first,
    size_t count, uint64_t coset_shift, uint64_t coset_generator,
    uint64_t trace_last, uint64_t vanishing_start, uint64_t vanishing_step,
    size_t quotient_size, size_t next_step, size_t log_blowup) {
    return quotient_eval_batch_impl<Ext5>(
        device_id, output_handles, items, count, coset_shift, coset_generator,
        trace_last, vanishing_start, vanishing_step, 0, quotient_size,
        next_step, log_blowup, delta_rows_handles, logup_use_first, true);
}

// Non-blocking async pre-warm of PTX JIT compilation for hot quotient circuits
// before Stage-1 Round 0 starts, so `ptxas` compiles in background during
// Stage-1 + pinning instead of stalling or missing early trace shards.
extern "C" int multi_stark_cuda_quotient_jit_prewarm(
    int device_id, size_t ext_degree, const void* nodes, size_t node_count,
    size_t slot_count, const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size, size_t total_quotient_rows) {
    using namespace multi_stark_quotient_jit;
    if (!jit_enabled() || configured_jit_mode() != JitMode::Auto ||
        configured_jit_sync()) {
        return static_cast<int>(cudaSuccess);
    }
    if (!nodes || node_count < 32 || slot_count == 0 || group_size == 0 ||
        total_quotient_rows < configured_jit_min_rows()) {
        return static_cast<int>(cudaSuccess);
    }
    const cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const auto* c_nodes = static_cast<const ConstraintNode*>(nodes);
    const auto* c_roots = static_cast<const QuotientRoot*>(roots);
    const auto* c_lookups = static_cast<const QuotientLookup*>(lookups);
    size_t unique_roots = 0;
    for (size_t r = 0; r < root_count; ++r) {
        if (r == 0 || c_roots[r].node != c_roots[r - 1].node) {
            ++unique_roots;
        }
    }
    PackedQuotientProgram dummy{};
    dummy.packed = true;
    dummy.unique_root_count = unique_roots;
    if (ext_degree == 2) {
        (void)lookup_or_compile_quotient_jit<Ext2>(
            device_id, c_nodes, node_count, slot_count, c_roots, root_count,
            c_lookups, lookup_count, lookup_args, lookup_arg_count, group_size,
            dummy, total_quotient_rows, 0U);
    } else if (ext_degree == 3) {
        (void)lookup_or_compile_quotient_jit<Ext3>(
            device_id, c_nodes, node_count, slot_count, c_roots, root_count,
            c_lookups, lookup_count, lookup_args, lookup_arg_count, group_size,
            dummy, total_quotient_rows, 0U);
    } else if (ext_degree == 5) {
        // Prewarm col-major regenerated `(main + s2)` (mask=6), hybrid
        // `(main col-major + s2 resident)` (mask=2), and resident row-major
        // (mask=0) layouts in parallel during Round 0.
        (void)lookup_or_compile_quotient_jit<Ext5>(
            device_id, c_nodes, node_count, slot_count, c_roots, root_count,
            c_lookups, lookup_count, lookup_args, lookup_arg_count, group_size,
            dummy, total_quotient_rows, 6U);
        (void)lookup_or_compile_quotient_jit<Ext5>(
            device_id, c_nodes, node_count, slot_count, c_roots, root_count,
            c_lookups, lookup_count, lookup_args, lookup_arg_count, group_size,
            dummy, total_quotient_rows, 2U);
        (void)lookup_or_compile_quotient_jit<Ext5>(
            device_id, c_nodes, node_count, slot_count, c_roots, root_count,
            c_lookups, lookup_count, lookup_args, lookup_arg_count, group_size,
            dummy, total_quotient_rows, 0U);
    }
    return static_cast<int>(cudaSuccess);
}

typedef int (*QuotientBlockLoader)(
    void* context, size_t block_index,
    const uint64_t** prep_block, const uint64_t** main_block,
    const uint64_t** stage2_block);

// Supplies, for coset block `block_index` of the quotient domain, a resident
// LDE per source: either the source's whole LDE (at least `quotient_size`
// rows) or just that block's `quotient_size / next_step` rows. A block's
// LDEs may be released once the loader is called for the next block or the
// evaluation returns.
typedef int (*QuotientDeviceBlockLoader)(
    void* context, size_t block_index,
    const void** prep_block, const void** main_block, const void** stage2_block);

// Supplies, for coset block `block_index` of the quotient domain, a resident
// LDE per source plus an optional per-row extension delta matrix (`width == D`)
// for multi-circuit `v6-zk` boundary-mask injection.
typedef int (*QuotientDeviceBlockLoaderZk)(
    void* context, size_t block_index,
    const void** prep_block, const void** main_block,
    const void** stage2_block, const void** delta_rows_block);

namespace {
template <typename Ext>
int quotient_eval_blocks_impl(
    int device_id, void** transformed_handle, uint64_t* host_values_output,
    const void* nodes, size_t node_count, size_t slot_count,
    const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size,
    const void* preprocessed_handle, size_t preprocessed_width, bool preprocessed_callback,
    const void* main_handle, size_t main_width, bool main_callback,
    const void* stage2_handle, size_t stage2_width, bool stage2_callback,
    void* loader_ctx, QuotientBlockLoader loader,
    const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta, uint64_t ext_w,
    size_t quotient_size, size_t next_step, size_t max_staging_bytes,
    const MultiStarkNttPlan* quotient_plan,
    void* device_loader_ctx = nullptr, QuotientDeviceBlockLoader device_loader = nullptr,
    size_t device_block_rows = 0, QuotientDeviceBlockLoaderZk device_loader_zk = nullptr,
    bool logup_use_first = false) {
    constexpr size_t D = ExtOps<Ext>::D;
    const bool want_transformed = (quotient_plan != nullptr);
    const bool device_blocks = (device_loader != nullptr) || (device_loader_zk != nullptr);
    if ((want_transformed && transformed_handle == nullptr) ||
        (!want_transformed && host_values_output == nullptr) ||
        (device_loader != nullptr && device_loader_zk != nullptr) ||
        nodes == nullptr || (root_count != 0 && roots == nullptr) ||
        publics == nullptr || alpha == nullptr || delta == nullptr || node_count == 0 ||
        slot_count == 0 || group_size == 0 || !is_power_of_two(quotient_size) ||
        !is_power_of_two(next_step) || next_step > quotient_size ||
        main_width == 0 || stage2_width == 0 ||
        (device_blocks && (main_handle != nullptr || stage2_handle != nullptr ||
                           preprocessed_handle != nullptr || preprocessed_callback ||
                           main_callback || stage2_callback)) ||
        (!device_blocks && ((main_handle != nullptr) == main_callback)) ||
        (!device_blocks && ((stage2_handle != nullptr) == stage2_callback)) ||
        (preprocessed_handle != nullptr && preprocessed_callback) ||
        (preprocessed_callback && preprocessed_width == 0) ||
        ((preprocessed_callback || main_callback || stage2_callback) && loader == nullptr) ||
        (lookup_count != 0 && lookups == nullptr) ||
        (lookup_arg_count != 0 && lookup_args == nullptr)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t min_device_block_rows = quotient_size / next_step;
    const size_t effective_device_block_rows =
        (device_block_rows != 0) ? device_block_rows : min_device_block_rows;
    if (device_blocks &&
        (!is_power_of_two(effective_device_block_rows) ||
         effective_device_block_rows < min_device_block_rows ||
         effective_device_block_rows > quotient_size ||
         (quotient_size % effective_device_block_rows) != 0)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (want_transformed) *transformed_handle = nullptr;

    const auto* prep_resident = static_cast<const ResidentLde*>(preprocessed_handle);
    const auto* main_resident = static_cast<const ResidentLde*>(main_handle);
    const auto* stage2_resident = static_cast<const ResidentLde*>(stage2_handle);
    if ((prep_resident && prep_resident->height < quotient_size) ||
        (main_resident && main_resident->height < quotient_size) ||
        (stage2_resident && stage2_resident->height < quotient_size)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    PackedQuotientProgram prog{};
    pack_quotient_nodes<D>(
        static_cast<const ConstraintNode*>(nodes), node_count, slot_count,
        static_cast<const QuotientRoot*>(roots), root_count,
        static_cast<const QuotientLookup*>(lookups), lookup_count,
        lookup_args, lookup_arg_count, group_size, alpha, constraint_count, &prog);
    const size_t eff_slots = prog.effective_slot_count;
    const size_t eff_nodes = prog.packed ? prog.packed_node_count : node_count;
    auto align8 = [](size_t n) { return (n + 7) & ~size_t(7); };
    size_t bytes = 0;
    auto reserve = [&](size_t n) { size_t at = bytes; bytes += align8(n); return at; };
    const size_t on = prog.packed
        ? reserve(prog.packed_node_count * sizeof(uint64_t))
        : reserve(node_count * sizeof(ConstraintNode));
    const size_t oc = prog.packed ? reserve(prog.const_count * sizeof(uint64_t)) : 0;
    const size_t ora = prog.packed ? reserve(prog.unique_root_count * D * sizeof(uint64_t)) : 0;
    const size_t ola = prog.packed ? reserve(prog.lookup_alpha_count * sizeof(uint64_t)) : 0;
    const size_t oroot = prog.packed ? 0 : reserve(root_count * sizeof(QuotientRoot));
    const size_t ol = reserve(lookup_count * sizeof(QuotientLookup));
    const size_t oa = reserve(lookup_arg_count * sizeof(uint32_t));
    const size_t op = reserve(public_count * sizeof(uint64_t));
    const size_t os = reserve(4 * quotient_size * sizeof(uint64_t));
    const size_t oalpha = prog.packed ? 0 : reserve(D * constraint_count * sizeof(uint64_t));
    const size_t od = reserve(D * sizeof(uint64_t));
    uint8_t* allocation = nullptr;
    uint64_t* quotient = nullptr;
    if (status == cudaSuccess) status = cudaMalloc(reinterpret_cast<void**>(&allocation), bytes);
    if (status == cudaSuccess) status = cudaMalloc(reinterpret_cast<void**>(&quotient), D * quotient_size * sizeof(uint64_t));
    auto cp = [&](size_t at, const void* src, size_t n) {
        if (status == cudaSuccess && n != 0)
            status = cudaMemcpyAsync(allocation + at, src, n, cudaMemcpyHostToDevice, cudaStreamPerThread);
    };
    if (prog.packed) {
        cp(on, prog.packed_nodes, prog.packed_node_count * sizeof(uint64_t));
        cp(oc, prog.const_pool, prog.const_count * sizeof(uint64_t));
        cp(ora, prog.root_alpha, prog.unique_root_count * D * sizeof(uint64_t));
        cp(ola, prog.lookup_alpha, prog.lookup_alpha_count * sizeof(uint64_t));
        cp(ol, prog.packed_lookups, prog.packed_lookup_count * sizeof(QuotientLookup));
        cp(oa, prog.packed_lookup_args, prog.packed_lookup_arg_count * sizeof(uint32_t));
    } else {
        cp(on, nodes, node_count * sizeof(ConstraintNode));
        cp(oroot, roots, root_count * sizeof(QuotientRoot));
        cp(ol, lookups, lookup_count * sizeof(QuotientLookup));
        cp(oa, lookup_args, lookup_arg_count * sizeof(uint32_t));
        cp(oalpha, alpha, D * constraint_count * sizeof(uint64_t));
    }
    cp(op, publics, public_count * sizeof(uint64_t));
    cp(od, delta, D * sizeof(uint64_t));
    auto* dn_packed = prog.packed ? reinterpret_cast<const uint64_t*>(allocation + on) : nullptr;
    auto* dc_pool = (prog.packed && prog.const_count != 0) ? reinterpret_cast<const uint64_t*>(allocation + oc) : nullptr;
    auto* d_root_alpha = (prog.packed && prog.unique_root_count != 0) ? reinterpret_cast<const uint64_t*>(allocation + ora) : nullptr;
    auto* d_lookup_alpha = prog.packed ? reinterpret_cast<const uint64_t*>(allocation + ola) : nullptr;
    auto* dn_raw = prog.packed ? nullptr : reinterpret_cast<const ConstraintNode*>(allocation + on);
    auto* dr = prog.packed ? nullptr : reinterpret_cast<const QuotientRoot*>(allocation + oroot);
    auto* dl = reinterpret_cast<QuotientLookup*>(allocation + ol);
    auto* da = reinterpret_cast<uint32_t*>(allocation + oa);
    auto* dp = reinterpret_cast<uint64_t*>(allocation + op);
    auto* ds = reinterpret_cast<uint64_t*>(allocation + os);
    auto* dal = prog.packed ? nullptr : reinterpret_cast<const uint64_t*>(allocation + oalpha);
    auto* dd = reinterpret_cast<uint64_t*>(allocation + od);
    if (status == cudaSuccess) {
        status = generate_coset_selectors(ds, quotient_size, next_step,
            coset_shift, coset_generator, trace_last, vanishing_start, vanishing_step, true);
    }

    QuotientLaunchConfig launch{};
    if (status == cudaSuccess) status = choose_quotient_launch<Ext>(device_id, eff_slots, prog.packed, &launch);
    if (status == cudaSuccess && cuda_memory_log_enabled() &&
        (slot_count >= 64 || eff_slots >= 64 || launch.global)) {
        fprintf(
            stderr,
            "[multi-stark cuda] quotient mixed: rows=%zu nodes=%zu packed=%d packed_nodes=%zu plan_slots=%zu eff_slots=%zu mem_slots=%zu tile=%zu global=%d\n",
            quotient_size, node_count, prog.packed ? 1 : 0, prog.packed_node_count,
            slot_count, eff_slots, launch.mem_slots, launch.tile, launch.global ? 1 : 0);
    }

    const bool any_callback = preprocessed_callback || main_callback || stage2_callback;
    if (device_blocks) {
        const size_t block_rows = effective_device_block_rows;
        const size_t num_blocks = quotient_size / block_rows;
        const multi_stark_quotient_jit::JitCompiledKernel* jit = nullptr;
        uint32_t jit_cm_mask = 0U;
        bool launch_initialized = false;
        uint64_t* scratch = nullptr;
        size_t blocks = 0;
        for (size_t block = 0; status == cudaSuccess && block < num_blocks; ++block) {
            // The previous block's LDEs are released by the next loader call.
            status = cudaStreamSynchronize(cudaStreamPerThread);
            if (status != cudaSuccess) break;
            const void* prep_handle_block = nullptr;
            const void* main_handle_block = nullptr;
            const void* stage2_handle_block = nullptr;
            const void* delta_rows_handle_block = nullptr;
            const int load_status = device_loader_zk
                ? device_loader_zk(device_loader_ctx, block,
                    &prep_handle_block, &main_handle_block,
                    &stage2_handle_block, &delta_rows_handle_block)
                : device_loader(device_loader_ctx, block,
                    &prep_handle_block, &main_handle_block, &stage2_handle_block);
            if (load_status != 0) {
                status = static_cast<cudaError_t>(load_status);
                break;
            }
            const size_t block_base = block * block_rows;
            bool valid = true;
            // A block-height LDE is addressed through a base pointer shifted
            // back by the block's first storage row, since the kernel indexes
            // sources by storage row and stays within the block.
            const auto source = [&](const void* handle, size_t width, bool optional) {
                const auto* lde = static_cast<const ResidentLde*>(handle);
                if (lde == nullptr) {
                    if (!optional || width != 0) valid = false;
                    return QuotientMatrix{nullptr, 0, false, false, 0};
                }
                if (lde->width != width || lde->values == nullptr ||
                    (lde->height != block_rows && lde->height < quotient_size)) {
                    valid = false;
                    return QuotientMatrix{nullptr, 0, false, false, 0};
                }
                const size_t col_stride = lde->col_stride;
                const uint64_t* values = lde->values;
                if (lde->height == block_rows && block_base != 0) {
                    const size_t row_step = (col_stride != 0) ? size_t(1) : width;
                    values = reinterpret_cast<const uint64_t*>(
                        reinterpret_cast<uintptr_t>(values) -
                        block_base * row_step * sizeof(uint64_t));
                }
                return QuotientMatrix{values, width, false, false, col_stride};
            };
            const QuotientMatrix prep = source(prep_handle_block, preprocessed_width, true);
            const QuotientMatrix main = source(main_handle_block, main_width, false);
            const QuotientMatrix stage2 = source(stage2_handle_block, stage2_width, false);
            const uint64_t* delta_rows_ptr = nullptr;
            if (delta_rows_handle_block != nullptr) {
                const auto* lde = static_cast<const ResidentLde*>(delta_rows_handle_block);
                if (lde->width != D || lde->values == nullptr ||
                    (lde->height != block_rows && lde->height < quotient_size)) {
                    valid = false;
                } else {
                    delta_rows_ptr = lde->values;
                    if (lde->height == block_rows && block_base != 0) {
                        delta_rows_ptr = reinterpret_cast<const uint64_t*>(
                            reinterpret_cast<uintptr_t>(delta_rows_ptr) -
                            block_base * D * sizeof(uint64_t));
                    }
                }
            }
            if (!valid) {
                status = cudaErrorInvalidValue;
                break;
            }
            const uint32_t block_cm_mask =
                (prep.col_stride ? 1U : 0U) |
                (main.col_stride ? 2U : 0U) |
                (stage2.col_stride ? 4U : 0U);
            const bool cm_stride_u32_ok =
                prep.col_stride < (size_t(1) << 29) &&
                main.col_stride < (size_t(1) << 29) &&
                stage2.col_stride < (size_t(1) << 29);
            if (!launch_initialized) {
                launch_initialized = true;
                jit_cm_mask = block_cm_mask;
                jit = (device_loader != nullptr && !logup_use_first && cm_stride_u32_ok)
                    ? lookup_or_compile_quotient_jit<Ext>(
                          device_id, static_cast<const ConstraintNode*>(nodes), node_count, slot_count,
                          static_cast<const QuotientRoot*>(roots), root_count,
                          static_cast<const QuotientLookup*>(lookups), lookup_count,
                          lookup_args, lookup_arg_count, group_size, prog, quotient_size,
                          jit_cm_mask)
                    : nullptr;
                if (status == cudaSuccess && jit != nullptr) {
                    size_t scratch_bytes = 0;
                    status = compute_jit_launch(device_id, jit, block_rows, &blocks, &scratch_bytes);
                    if (status == cudaSuccess && jit->global && scratch_bytes > 0) {
                        status = cudaMalloc(reinterpret_cast<void**>(&scratch), scratch_bytes);
                    }
                } else {
                    blocks = (block_rows + launch.tile - 1) / launch.tile;
                    if (blocks > launch.block_cap) blocks = launch.block_cap;
                    if (status == cudaSuccess && launch.global)
                        status = cudaMalloc(reinterpret_cast<void**>(&scratch), blocks * launch.mem_slots * launch.tile * sizeof(uint64_t));
                }
                if (status != cudaSuccess) break;
            }
            if (jit != nullptr && block_cm_mask == jit_cm_mask) {
                status = launch_quotient_jit(
                    jit, blocks, cudaStreamPerThread, quotient,
                    d_root_alpha, d_lookup_alpha,
                    prep, main, stage2, dp, ds, dd, ext_w, quotient_size, next_step,
                    jit->global ? scratch : nullptr, block_base, block_rows);
            } else {
                size_t eval_blocks = (block_rows + launch.tile - 1) / launch.tile;
                if (eval_blocks > launch.block_cap) eval_blocks = launch.block_cap;
                uint64_t* eval_scratch = (jit == nullptr) ? scratch : nullptr;
                uint64_t* temp_scratch = nullptr;
                if (jit != nullptr && launch.global) {
                    status = cudaMalloc(
                        reinterpret_cast<void**>(&temp_scratch),
                        eval_blocks * launch.mem_slots * launch.tile * sizeof(uint64_t));
                    eval_scratch = temp_scratch;
                }
                if (status == cudaSuccess) {
                    status = launch_quotient_eval<Ext>(
                        launch, eval_blocks, cudaStreamPerThread, prog.packed, quotient,
                        dn_packed, dc_pool, d_root_alpha, d_lookup_alpha,
                        dn_raw, eff_nodes, eff_slots,
                        dr, root_count, dl, lookup_count, da, group_size,
                        prep, main, stage2, dp, ds, dal, dd, ext_w, quotient_size, next_step,
                        eval_scratch, block_base, block_rows, true, delta_rows_ptr, logup_use_first);
                }
                if (temp_scratch) cudaFree(temp_scratch);
            }
        }
        const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
        if (status == cudaSuccess) status = synced;
        if (scratch) cudaFree(scratch);
    } else if (!any_callback) {
        uint64_t* scratch = nullptr;
        size_t blocks = (quotient_size + launch.tile - 1) / launch.tile;
        if (blocks > launch.block_cap) blocks = launch.block_cap;
        if (status == cudaSuccess && launch.global)
            status = cudaMalloc(reinterpret_cast<void**>(&scratch), blocks * launch.mem_slots * launch.tile * sizeof(uint64_t));
        if (status == cudaSuccess) {
            status = launch_quotient_eval<Ext>(
                launch, blocks, cudaStreamPerThread, prog.packed, quotient,
                dn_packed, dc_pool, d_root_alpha, d_lookup_alpha,
                dn_raw, eff_nodes, eff_slots,
                dr, root_count, dl, lookup_count, da, group_size,
                {prep_resident ? prep_resident->values : nullptr, prep_resident ? prep_resident->width : 0, false, false},
                {main_resident->values, main_resident->width, false, false},
                {stage2_resident->values, stage2_resident->width, false, false},
                dp, ds, dal, dd, ext_w, quotient_size, next_step, scratch, 0,
                quotient_size, true);
        }
        // `scratch` uses stream-ordered `cudaFreeAsync` (`cudaFree` macro) and
        // `cudaStreamPerThread` is drained unconditionally right below.
        if (scratch) cudaFree(scratch);
    } else {
        bool needs_next[3] = {false, false, true};
        const auto* host_nodes = static_cast<const ConstraintNode*>(nodes);
        for (size_t i = 0; i < node_count; ++i)
            if (host_nodes[i].op == 1 && (host_nodes[i].aux & 1U))
                needs_next[host_nodes[i].aux / 2] = true;

        QuotientHostSource host_sources[3];
        size_t host_source_count = 0;
        size_t staged_row_width = 0;
        int prep_src_idx = -1, main_src_idx = -1, stage2_src_idx = -1;
        auto add_cb = [&](bool enabled, size_t w, bool nn, int* out_idx) {
            if (enabled) {
                *out_idx = static_cast<int>(host_source_count);
                host_sources[host_source_count++] = {nullptr, w, 0, nn};
                staged_row_width += (nn ? 2 : 1) * w;
            }
        };
        add_cb(preprocessed_callback, preprocessed_width, needs_next[0], &prep_src_idx);
        add_cb(main_callback, main_width, needs_next[1], &main_src_idx);
        add_cb(stage2_callback, stage2_width, needs_next[2], &stage2_src_idx);

        const size_t num_blocks = next_step;
        const size_t block_rows = quotient_size / next_step;
        const size_t staging_cap = max_staging_bytes >= (size_t(4) << 20)
                                       ? max_staging_bytes
                                       : (size_t(64) << 20);
        size_t chunk_rows = 0;
        if (status == cudaSuccess) {
            const size_t row_bytes = staged_row_width * sizeof(uint64_t);
            chunk_rows = staging_cap / row_bytes;
            if (chunk_rows == 0) chunk_rows = 1;
            if (chunk_rows > block_rows) chunk_rows = block_rows;
            if (chunk_rows >= 128) chunk_rows = (chunk_rows / 128) * 128;
        }
        const size_t staging_bytes = chunk_rows * staged_row_width * sizeof(uint64_t);
        size_t staging_offset = 0;
        for (size_t i = 0; i < host_source_count; ++i) {
            host_sources[i].offset = staging_offset;
            staging_offset += chunk_rows * host_sources[i].width * (host_sources[i].needs_next ? 2 : 1);
        }

        PinnedHostBuffer host_staging[2];
        uint64_t* device_staging[2] = {nullptr, nullptr};
        cudaStream_t streams[2] = {nullptr, nullptr};
        bool stream_busy[2] = {false, false};
        for (size_t i = 0; i < 2 && status == cudaSuccess; ++i) {
            status = host_staging[i].allocate(staging_bytes);
            if (status == cudaSuccess)
                status = persistent_malloc(reinterpret_cast<void**>(&device_staging[i]), staging_bytes);
            if (status == cudaSuccess)
                status = cudaStreamCreateWithFlags(&streams[i], cudaStreamNonBlocking);
        }
        uint64_t* scratch[2] = {nullptr, nullptr};
        if (status == cudaSuccess && launch.global) {
            const size_t scratch_bytes = launch.block_cap * launch.mem_slots * launch.tile * sizeof(uint64_t);
            status = persistent_malloc(reinterpret_cast<void**>(&scratch[0]), scratch_bytes);
            if (status == cudaSuccess)
                status = persistent_malloc(reinterpret_cast<void**>(&scratch[1]), scratch_bytes);
        }

        cudaEvent_t inputs_ready = nullptr;
        if (status == cudaSuccess) status = cudaEventCreateWithFlags(&inputs_ready, cudaEventDisableTiming);
        if (status == cudaSuccess) status = cudaEventRecord(inputs_ready, cudaStreamPerThread);
        for (size_t i = 0; i < 2 && status == cudaSuccess; ++i)
            status = cudaStreamWaitEvent(streams[i], inputs_ready, 0);

        const unsigned int log_size = static_cast<unsigned int>(__builtin_ctzll(quotient_size));
        const auto pack = [&](uint64_t* destination, size_t storage_start, size_t block_base, size_t count) {
            const long online = sysconf(_SC_NPROCESSORS_ONLN);
            size_t workers = online > 0 ? static_cast<size_t>(online) : 1;
            if (workers > 64) workers = 64;
            const size_t useful = (count + 4095) / 4096;
            if (workers > useful) workers = useful;
            if (workers == 0) workers = 1;
            pthread_t threads[64];
            QuotientPackTask tasks[64];
            bool launched[64] = {};
            for (size_t worker = 0; worker < workers; ++worker) {
                tasks[worker] = {destination, host_sources, host_source_count, storage_start, block_base,
                    count * worker / workers, count * (worker + 1) / workers,
                    quotient_size, next_step, log_size};
                if (pthread_create(&threads[worker], nullptr, pack_quotient_rows, &tasks[worker]) == 0)
                    launched[worker] = true;
                else
                    pack_quotient_rows(&tasks[worker]);
            }
            for (size_t worker = 0; worker < workers; ++worker)
                if (launched[worker]) pthread_join(threads[worker], nullptr);
        };

        size_t chunk = 0;
        for (size_t block = 0; status == cudaSuccess && block < num_blocks; ++block) {
            const uint64_t* prep_block = nullptr;
            const uint64_t* main_block = nullptr;
            const uint64_t* stage2_block = nullptr;
            const int load_status = loader(loader_ctx, block, &prep_block, &main_block, &stage2_block);
            if (load_status != 0) {
                status = static_cast<cudaError_t>(load_status);
                break;
            }
            if (prep_src_idx >= 0) {
                if (prep_block == nullptr) { status = cudaErrorInvalidValue; break; }
                host_sources[prep_src_idx].values = prep_block;
            }
            if (main_src_idx >= 0) {
                if (main_block == nullptr) { status = cudaErrorInvalidValue; break; }
                host_sources[main_src_idx].values = main_block;
            }
            if (stage2_src_idx >= 0) {
                if (stage2_block == nullptr) { status = cudaErrorInvalidValue; break; }
                host_sources[stage2_src_idx].values = stage2_block;
            }

            const size_t block_base = block * block_rows;
            const size_t block_end = block_base + block_rows;
            for (size_t storage_start = block_base; status == cudaSuccess && storage_start < block_end;
                 storage_start += chunk_rows, ++chunk) {
                const size_t buffer = chunk & 1U;
                const size_t count = std::min(chunk_rows, block_end - storage_start);
                if (stream_busy[buffer]) status = cudaStreamSynchronize(streams[buffer]);
                if (status != cudaSuccess) break;
                pack(host_staging[buffer].get(), storage_start, block_base, count);
                for (size_t i = 0; i < host_source_count; ++i) {
                    const auto& source = host_sources[i];
                    const size_t copy_bytes = count * source.width * (source.needs_next ? 2 : 1) * sizeof(uint64_t);
                    status = cudaMemcpyAsync(device_staging[buffer] + source.offset,
                        host_staging[buffer].get() + source.offset, copy_bytes,
                        cudaMemcpyHostToDevice, streams[buffer]);
                    if (status != cudaSuccess) break;
                }
                if (status != cudaSuccess) break;
                const auto staged_src = [&](int idx, size_t w, const ResidentLde* resident) {
                    if (idx < 0)
                        return QuotientMatrix{resident ? resident->values : nullptr, resident ? resident->width : 0, false, false};
                    const auto& source = host_sources[idx];
                    return QuotientMatrix{device_staging[buffer] + source.offset, w, true, source.needs_next};
                };
                const QuotientMatrix prep = staged_src(prep_src_idx, preprocessed_width, prep_resident);
                const QuotientMatrix main = staged_src(main_src_idx, main_width, main_resident);
                const QuotientMatrix stage2 = staged_src(stage2_src_idx, stage2_width, stage2_resident);
                size_t blocks = (count + launch.tile - 1) / launch.tile;
                if (blocks > launch.block_cap) blocks = launch.block_cap;
                status = launch_quotient_eval<Ext>(
                    launch, blocks, streams[buffer], prog.packed, quotient,
                    dn_packed, dc_pool, d_root_alpha, d_lookup_alpha,
                    dn_raw, eff_nodes, eff_slots,
                    dr, root_count, dl, lookup_count, da, group_size,
                    prep, main, stage2, dp, ds, dal, dd, ext_w, quotient_size, next_step,
                    scratch[buffer], storage_start, count, true);
                stream_busy[buffer] = (status == cudaSuccess);
            }
        }
        for (size_t i = 0; i < 2; ++i) {
            if (streams[i]) {
                const cudaError_t synced = cudaStreamSynchronize(streams[i]);
                if (status == cudaSuccess) status = synced;
                cudaStreamDestroy(streams[i]);
            }
            if (device_staging[i]) persistent_free(device_staging[i]);
            if (scratch[i]) persistent_free(scratch[i]);
        }
        if (inputs_ready) cudaEventDestroy(inputs_ready);
    }

    // Free constraint graph and selector buffers BEFORE the forward NTT to
    // maximize available VRAM for sppark scratch. Drain cudaStreamPerThread
    // unconditionally so async H2D copies from `prog` finish even on error.
    const cudaError_t synced_setup = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = synced_setup;
    cudaFree(allocation);
    allocation = nullptr;

    if (want_transformed) {
        if (status == cudaSuccess)
            status = forward_in_place(device_id, quotient, quotient_size, D, quotient_plan);
        if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
        ResidentLde* lde = nullptr;
        if (status == cudaSuccess) status = create_resident_lde(&lde);
        if (status == cudaSuccess) {
            lde->values = quotient;
            lde->height = quotient_size;
            lde->width = D;
            quotient = nullptr;
            *transformed_handle = lde;
        } else if (lde) {
            destroy_resident_lde(lde);
        }
    } else {
        if (status == cudaSuccess) {
            const size_t out_bytes = D * quotient_size * sizeof(uint64_t);
            if (out_bytes >= (size_t(8) << 20)) {
                status = staged_download(host_values_output, quotient, out_bytes);
            } else {
                status = cudaMemcpy(host_values_output, quotient, out_bytes, cudaMemcpyDeviceToHost);
            }
        }
    }
    if (quotient) cudaFree(quotient);
    return static_cast<int>(status);
}
} // namespace

extern "C" int multi_stark_cuda_quotient_eval_blocks(
    int device_id, void** transformed_handle, uint64_t* host_values_output,
    const void* nodes, size_t node_count, size_t slot_count,
    const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size,
    const void* preprocessed_handle, size_t preprocessed_width, bool preprocessed_callback,
    const void* main_handle, size_t main_width, bool main_callback,
    const void* stage2_handle, size_t stage2_width, bool stage2_callback,
    void* loader_ctx, QuotientBlockLoader loader,
    const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta, uint64_t ext_w,
    size_t quotient_size, size_t next_step, size_t max_staging_bytes,
    const MultiStarkNttPlan* quotient_plan) {
    return quotient_eval_blocks_impl<Ext2>(
        device_id, transformed_handle, host_values_output, nodes, node_count,
        slot_count, roots, root_count, lookups, lookup_count, lookup_args,
        lookup_arg_count, group_size, preprocessed_handle, preprocessed_width,
        preprocessed_callback, main_handle, main_width, main_callback,
        stage2_handle, stage2_width, stage2_callback, loader_ctx, loader,
        publics, public_count, coset_shift, coset_generator, trace_last,
        vanishing_start, vanishing_step, alpha, constraint_count, delta, ext_w,
        quotient_size, next_step, max_staging_bytes, quotient_plan);
}

extern "C" int multi_stark_cuda_quotient_eval_blocks_ext3(
    int device_id, void** transformed_handle, uint64_t* host_values_output,
    const void* nodes, size_t node_count, size_t slot_count,
    const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size,
    const void* preprocessed_handle, size_t preprocessed_width, bool preprocessed_callback,
    const void* main_handle, size_t main_width, bool main_callback,
    const void* stage2_handle, size_t stage2_width, bool stage2_callback,
    void* loader_ctx, QuotientBlockLoader loader,
    const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta,
    size_t quotient_size, size_t next_step, size_t max_staging_bytes,
    const MultiStarkNttPlan* quotient_plan) {
    return quotient_eval_blocks_impl<Ext3>(
        device_id, transformed_handle, host_values_output, nodes, node_count,
        slot_count, roots, root_count, lookups, lookup_count, lookup_args,
        lookup_arg_count, group_size, preprocessed_handle, preprocessed_width,
        preprocessed_callback, main_handle, main_width, main_callback,
        stage2_handle, stage2_width, stage2_callback, loader_ctx, loader,
        publics, public_count, coset_shift, coset_generator, trace_last,
        vanishing_start, vanishing_step, alpha, constraint_count, delta, 0,
        quotient_size, next_step, max_staging_bytes, quotient_plan);
}

extern "C" int multi_stark_cuda_quotient_eval_device_blocks(
    int device_id, void** transformed_handle, uint64_t* host_values_output,
    const void* nodes, size_t node_count, size_t slot_count,
    const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size, size_t ext_degree,
    size_t preprocessed_width, size_t main_width, size_t stage2_width,
    void* loader_ctx, QuotientDeviceBlockLoader loader,
    const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta, uint64_t ext_w,
    size_t quotient_size, size_t next_step,
    const MultiStarkNttPlan* quotient_plan) {
    if (loader == nullptr) return static_cast<int>(cudaErrorInvalidValue);
    if (ext_degree == 2) {
        return quotient_eval_blocks_impl<Ext2>(
            device_id, transformed_handle, host_values_output, nodes, node_count,
            slot_count, roots, root_count, lookups, lookup_count, lookup_args,
            lookup_arg_count, group_size, nullptr, preprocessed_width, false,
            nullptr, main_width, false, nullptr, stage2_width, false, nullptr, nullptr,
            publics, public_count, coset_shift, coset_generator, trace_last,
            vanishing_start, vanishing_step, alpha, constraint_count, delta, ext_w,
            quotient_size, next_step, 0, quotient_plan, loader_ctx, loader);
    }
    if (ext_degree == 3) {
        return quotient_eval_blocks_impl<Ext3>(
            device_id, transformed_handle, host_values_output, nodes, node_count,
            slot_count, roots, root_count, lookups, lookup_count, lookup_args,
            lookup_arg_count, group_size, nullptr, preprocessed_width, false,
            nullptr, main_width, false, nullptr, stage2_width, false, nullptr, nullptr,
            publics, public_count, coset_shift, coset_generator, trace_last,
            vanishing_start, vanishing_step, alpha, constraint_count, delta, 0,
            quotient_size, next_step, 0, quotient_plan, loader_ctx, loader);
    }
    if (ext_degree == 5) {
        return quotient_eval_blocks_impl<Ext5>(
            device_id, transformed_handle, host_values_output, nodes, node_count,
            slot_count, roots, root_count, lookups, lookup_count, lookup_args,
            lookup_arg_count, group_size, nullptr, preprocessed_width, false,
            nullptr, main_width, false, nullptr, stage2_width, false, nullptr, nullptr,
            publics, public_count, coset_shift, coset_generator, trace_last,
            vanishing_start, vanishing_step, alpha, constraint_count, delta, 0,
            quotient_size, next_step, 0, quotient_plan, loader_ctx, loader);
    }
    return static_cast<int>(cudaErrorInvalidValue);
}

extern "C" int multi_stark_cuda_quotient_eval_device_blocks_zk(
    int device_id, void** transformed_handle, uint64_t* host_values_output,
    const void* nodes, size_t node_count, size_t slot_count,
    const void* roots, size_t root_count,
    const void* lookups, size_t lookup_count, const uint32_t* lookup_args,
    size_t lookup_arg_count, size_t group_size, size_t ext_degree,
    size_t preprocessed_width, size_t main_width, size_t stage2_width,
    void* loader_ctx, QuotientDeviceBlockLoaderZk loader,
    const uint64_t* publics, size_t public_count,
    uint64_t coset_shift, uint64_t coset_generator, uint64_t trace_last,
    uint64_t vanishing_start, uint64_t vanishing_step, const uint64_t* alpha,
    size_t constraint_count, const uint64_t* delta, uint64_t ext_w,
    size_t quotient_size, size_t next_step, size_t device_block_rows,
    bool logup_use_first, const MultiStarkNttPlan* quotient_plan) {
    if (loader == nullptr) return static_cast<int>(cudaErrorInvalidValue);
    if (ext_degree == 2) {
        return quotient_eval_blocks_impl<Ext2>(
            device_id, transformed_handle, host_values_output, nodes, node_count,
            slot_count, roots, root_count, lookups, lookup_count, lookup_args,
            lookup_arg_count, group_size, nullptr, preprocessed_width, false,
            nullptr, main_width, false, nullptr, stage2_width, false, nullptr, nullptr,
            publics, public_count, coset_shift, coset_generator, trace_last,
            vanishing_start, vanishing_step, alpha, constraint_count, delta, ext_w,
            quotient_size, next_step, 0, quotient_plan, loader_ctx, nullptr,
            device_block_rows, loader, logup_use_first);
    }
    if (ext_degree == 3) {
        return quotient_eval_blocks_impl<Ext3>(
            device_id, transformed_handle, host_values_output, nodes, node_count,
            slot_count, roots, root_count, lookups, lookup_count, lookup_args,
            lookup_arg_count, group_size, nullptr, preprocessed_width, false,
            nullptr, main_width, false, nullptr, stage2_width, false, nullptr, nullptr,
            publics, public_count, coset_shift, coset_generator, trace_last,
            vanishing_start, vanishing_step, alpha, constraint_count, delta, 0,
            quotient_size, next_step, 0, quotient_plan, loader_ctx, nullptr,
            device_block_rows, loader, logup_use_first);
    }
    if (ext_degree == 5) {
        return quotient_eval_blocks_impl<Ext5>(
            device_id, transformed_handle, host_values_output, nodes, node_count,
            slot_count, roots, root_count, lookups, lookup_count, lookup_args,
            lookup_arg_count, group_size, nullptr, preprocessed_width, false,
            nullptr, main_width, false, nullptr, stage2_width, false, nullptr, nullptr,
            publics, public_count, coset_shift, coset_generator, trace_last,
            vanishing_start, vanishing_step, alpha, constraint_count, delta, 0,
            quotient_size, next_step, 0, quotient_plan, loader_ctx, nullptr,
            device_block_rows, loader, logup_use_first);
    }
    return static_cast<int>(cudaErrorInvalidValue);
}

extern "C" int multi_stark_cuda_quotient_slice_panel_lde(
    int device_id, void** output_handle, const void* transformed_handle,
    const uint64_t* slice_weights, size_t quotient_degree, size_t trace_height,
    size_t chunk_start, size_t chunk_count, size_t log_blowup,
    const MultiStarkNttPlan* panel_lde_plan) {
    if (output_handle == nullptr || transformed_handle == nullptr ||
        slice_weights == nullptr || panel_lde_plan == nullptr ||
        !is_power_of_two(quotient_degree) || !is_power_of_two(trace_height) ||
        chunk_count == 0 || chunk_start > quotient_degree ||
        chunk_count > quotient_degree - chunk_start ||
        log_blowup >= sizeof(size_t) * 8 || trace_height > (SIZE_MAX >> log_blowup)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;
    const auto* transformed = static_cast<const ResidentLde*>(transformed_handle);
    const size_t ext_degree = transformed->width;
    const size_t quotient_size = trace_height * quotient_degree;
    if ((ext_degree != 2 && ext_degree != 3 && ext_degree != 5) ||
        transformed->height != quotient_size) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t lde_height = trace_height << log_blowup;
    const size_t panel_width = chunk_count * ext_degree;
    if (!product_fits(lde_height, panel_width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    const uint64_t* device_weights = nullptr;
    if (status == cudaSuccess) {
        status = cached_device_constants(
            device_id, slice_weights, quotient_degree, 4, slice_weights[0],
            quotient_degree > 1 ? slice_weights[1] : 0, &device_weights);
    }
    ResidentLde* lde = nullptr;
    if (status == cudaSuccess) status = create_resident_lde(&lde);
    const size_t total_elements = lde_height * panel_width;
    const size_t coeff_elements = trace_height * panel_width;
    if (status == cudaSuccess) {
        lde->height = lde_height;
        lde->width = panel_width;
        status = cudaMalloc(reinterpret_cast<void**>(&lde->values),
                            total_elements * sizeof(uint64_t));
    }
    if (status == cudaSuccess && total_elements > coeff_elements) {
        status = cudaMemsetAsync(lde->values + coeff_elements, 0,
                                 (total_elements - coeff_elements) * sizeof(uint64_t),
                                 cudaStreamPerThread);
    }
    if (status == cudaSuccess) {
        gather_shifted_quotient_slices_panel<<<blocks_for(coeff_elements), THREADS, 0,
                                               cudaStreamPerThread>>>(
            lde->values, transformed->values, device_weights, quotient_size,
            trace_height, chunk_start, chunk_count, ext_degree);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = forward_in_place(device_id, lde->values, lde_height, panel_width,
                                  panel_lde_plan);
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        *output_handle = lde;
    } else if (lde) {
        destroy_resident_lde(lde);
    }
    return static_cast<int>(status);
}

// Extracts all `quotient_degree` shifted-coefficient slices from a forward-
// transformed GPU quotient buffer into a 1x trace-only `ResidentLde` handle
// (`height = trace_height, width = quotient_degree * ext_degree`) without
// allocating an 8x LDE buffer. Consumed by `RecomputeLde::from_device_shifted_coeffs`.
extern "C" int multi_stark_cuda_quotient_shifted_coeffs_from_transformed(
    int device_id, void** output_handle, const void* transformed_handle,
    const uint64_t* slice_weights, size_t quotient_degree, size_t trace_height) {
    if (output_handle == nullptr || transformed_handle == nullptr ||
        slice_weights == nullptr || !is_power_of_two(quotient_degree) ||
        !is_power_of_two(trace_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;
    const auto* transformed = static_cast<const ResidentLde*>(transformed_handle);
    const size_t ext_degree = transformed->width;
    const size_t quotient_size = trace_height * quotient_degree;
    if ((ext_degree != 2 && ext_degree != 3 && ext_degree != 5) ||
        transformed->height != quotient_size) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t panel_width = quotient_degree * ext_degree;
    if (!product_fits(trace_height, panel_width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    const uint64_t* device_weights = nullptr;
    if (status == cudaSuccess) {
        status = cached_device_constants(
            device_id, slice_weights, quotient_degree, 4, slice_weights[0],
            quotient_degree > 1 ? slice_weights[1] : 0, &device_weights);
    }
    ResidentLde* lde = nullptr;
    if (status == cudaSuccess) status = create_resident_lde(&lde);
    const size_t coeff_elements = trace_height * panel_width;
    if (status == cudaSuccess) {
        lde->height = trace_height;
        lde->width = panel_width;
        lde->trace_height = trace_height;
        status = cudaMalloc(reinterpret_cast<void**>(&lde->trace_values),
                            coeff_elements * sizeof(uint64_t));
    }
    if (status == cudaSuccess) {
        gather_shifted_quotient_slices_panel<<<blocks_for(coeff_elements), THREADS, 0,
                                               cudaStreamPerThread>>>(
            lde->trace_values, transformed->values, device_weights, quotient_size,
            trace_height, 0, quotient_degree, ext_degree);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        *output_handle = lde;
    } else if (lde) {
        destroy_resident_lde(lde);
    }
    return static_cast<int>(status);
}

namespace {
template <typename Ext>
int lde_interpolate_impl(int device_id,uint64_t* output,const void* handle,
    size_t height,const uint64_t* inv_denoms,const uint64_t* coset,const uint64_t* scale,uint64_t ext_w){
    if(!output||!handle||!inv_denoms||!coset||!scale)return static_cast<int>(cudaErrorInvalidValue);
    ResidentLde* l=const_cast<ResidentLde*>(static_cast<const ResidentLde*>(handle));if(height==0||height>l->height)return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status=cudaSetDevice(device_id);const size_t ib=height*sizeof(Ext),cb=height*sizeof(uint64_t),ob=l->width*sizeof(Ext),needed=ib+cb+ob;
    if(status==cudaSuccess&&l->interpolation_scratch_bytes<needed){if(l->interpolation_scratch)status=cudaFree(l->interpolation_scratch);l->interpolation_scratch=nullptr;if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&l->interpolation_scratch),needed);if(status==cudaSuccess)l->interpolation_scratch_bytes=needed;}
    uint8_t* mem=l->interpolation_scratch;
    if(status==cudaSuccess)status=cudaMemcpy(mem,inv_denoms,ib,cudaMemcpyHostToDevice);
    if(status==cudaSuccess)status=cudaMemcpy(mem+ib,coset,cb,cudaMemcpyHostToDevice);
    if(status==cudaSuccess){interpolate_lde_columns_t<Ext><<<static_cast<unsigned int>(l->width),THREADS,THREADS*sizeof(Ext)>>>(reinterpret_cast<Ext*>(mem+ib+cb),l,reinterpret_cast<Ext*>(mem),reinterpret_cast<uint64_t*>(mem+ib),height,ExtOps<Ext>::load(scale),ext_w);status=cudaGetLastError();}
    if(status==cudaSuccess)status=cudaMemcpy(output,mem+ib+cb,ob,cudaMemcpyDeviceToHost);return static_cast<int>(status);
}

template <typename Ext>
int fri_workspace_create_impl(int device_id,void** handle,
    const uint64_t* points,const size_t* counts,size_t point_count,
    const uint64_t* coset,size_t coset_count,uint64_t ext_w){
    constexpr size_t D = ExtOps<Ext>::D;
    if(!handle||!points||!counts||!point_count||!coset||!coset_count)
        return static_cast<int>(cudaErrorInvalidValue);*handle=nullptr;
    size_t inv_count=0,max_count=0;
    for(size_t i=0;i<point_count;++i){
        if(!counts[i]||counts[i]>coset_count||inv_count>SIZE_MAX-counts[i])
            return static_cast<int>(cudaErrorInvalidValue);
        inv_count+=counts[i];if(counts[i]>max_count)max_count=counts[i];
    }
    cudaError_t status=cudaSetDevice(device_id);auto* w=new(std::nothrow) ResidentFriWorkspace;if(!w)return static_cast<int>(cudaErrorMemoryAllocation);
    w->inv_count=inv_count;w->coset_count=coset_count;w->ext_degree=D;
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&w->inv_denoms),inv_count*sizeof(Ext));
    if(status==cudaSuccess)status=cached_device_constants(device_id,coset,coset_count,5,coset[0],coset_count>1?coset[1]:0,&w->coset);
    uint64_t *norms=nullptr,*inverses=nullptr;
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&norms),max_count*sizeof(uint64_t));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&inverses),max_count*sizeof(uint64_t));
    size_t offset=0;
    for(size_t i=0;status==cudaSuccess&&i<point_count;++i){
        const Ext point=ExtOps<Ext>::load(points+D*i);
        denominator_norms_t<Ext><<<blocks_for(counts[i]),THREADS>>>(norms,w->coset,counts[i],point,ext_w);status=cudaGetLastError();
        if(status==cudaSuccess)status=batch_inverse_norms(inverses,norms,counts[i]);
        if(status==cudaSuccess){finish_inverse_denominators_t<Ext><<<blocks_for(counts[i]),THREADS>>>(reinterpret_cast<Ext*>(w->inv_denoms)+offset,inverses,w->coset,counts[i],point);status=cudaGetLastError();}
        offset+=counts[i];
    }
    if(inverses)cudaFree(inverses);if(norms)cudaFree(norms);
    if(status!=cudaSuccess){delete w;return static_cast<int>(status);}*handle=w;return static_cast<int>(cudaSuccess);
}

template <typename Ext, typename Task>
int fri_interpolate_batch_impl(int device_id,void* handle,uint64_t* output,
    size_t output_count,const Task* tasks,size_t task_count,uint64_t ext_w){
    constexpr size_t D = ExtOps<Ext>::D;
    if(!handle||!output||!output_count||!tasks||!task_count)return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status=cudaSetDevice(device_id);auto* w=static_cast<ResidentFriWorkspace*>(handle);
    if(w->ext_degree!=D)return static_cast<int>(cudaErrorInvalidValue);
    if(status==cudaSuccess&&w->output_capacity<output_count){if(w->output)status=cudaFree(w->output);w->output=nullptr;if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&w->output),output_count*sizeof(Ext));if(status==cudaSuccess)w->output_capacity=output_count;}
    size_t partial_count=0,block_count=0,finish_count=0;
    for(size_t i=0;status==cudaSuccess&&i<task_count;){const auto& t=tasks[i];auto* l=static_cast<const ResidentLde*>(t.lde);
        if(!l||!t.height||t.height>l->height||t.inv_offset>w->inv_count-t.height||t.output_offset>output_count-l->width){status=cudaErrorInvalidValue;break;}
        const size_t partial_rows=(t.height+INTERPOLATION_ROWS-1)/INTERPOLATION_ROWS;
        const bool pair=i+1<task_count&&tasks[i+1].lde==t.lde&&tasks[i+1].height==t.height&&
            tasks[i+1].inv_offset<=w->inv_count-t.height&&tasks[i+1].output_offset<=output_count-l->width;
        const size_t columns=(l->width+INTERPOLATION_COLUMNS-1)/INTERPOLATION_COLUMNS;
        if(partial_rows>SIZE_MAX/l->width||partial_count>SIZE_MAX-partial_rows*l->width*(pair?2:1)||
           (columns&&partial_rows>SIZE_MAX/columns)||block_count>SIZE_MAX-partial_rows*columns||
           finish_count>SIZE_MAX-l->width*(pair?2:1)){status=cudaErrorInvalidValue;break;}
        partial_count+=partial_rows*l->width*(pair?2:1);block_count+=partial_rows*columns;
        finish_count+=l->width*(pair?2:1);i+=pair?2:1;}
    if(status==cudaSuccess&&w->partial_capacity<partial_count){if(w->interpolation_partials)status=cudaFree(w->interpolation_partials);w->interpolation_partials=nullptr;
        if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&w->interpolation_partials),partial_count*sizeof(Ext));
        if(status==cudaSuccess)w->partial_capacity=partial_count;}
    using BlockDesc = InterpolationBlockDescT<Ext>;
    using FinishDesc = InterpolationFinishDescT<Ext>;
    BlockDesc* host_blocks=status==cudaSuccess?new(std::nothrow) BlockDesc[block_count]:nullptr;
    FinishDesc* host_finishes=status==cudaSuccess?new(std::nothrow) FinishDesc[finish_count]:nullptr;
    if(status==cudaSuccess&&(!host_blocks||!host_finishes))status=cudaErrorMemoryAllocation;
    Ext* dev_partials = reinterpret_cast<Ext*>(w->interpolation_partials);
    const Ext* dev_inv = reinterpret_cast<const Ext*>(w->inv_denoms);
    Ext* dev_out = reinterpret_cast<Ext*>(w->output);
    size_t partial_at=0,block_at=0,finish_at=0;
    for(size_t i=0;status==cudaSuccess&&i<task_count;){const auto& t=tasks[i];auto* l=static_cast<const ResidentLde*>(t.lde);
        const size_t partial_rows=(t.height+INTERPOLATION_ROWS-1)/INTERPOLATION_ROWS;
        const size_t one_count=partial_rows*l->width;
        const bool pair=i+1<task_count&&tasks[i+1].lde==t.lde&&tasks[i+1].height==t.height&&
            tasks[i+1].inv_offset<=w->inv_count-t.height&&tasks[i+1].output_offset<=output_count-l->width;
        Ext* p0=dev_partials+partial_at;Ext* p1=pair?p0+one_count:nullptr;
        for(size_t row=0;row<t.height;row+=INTERPOLATION_ROWS)
            for(size_t column=0;column<l->width;column+=INTERPOLATION_COLUMNS)
                host_blocks[block_at++]={l->values,w->coset,dev_inv+t.inv_offset,
                    pair?dev_inv+tasks[i+1].inv_offset:nullptr,p0,p1,l->width,column,row,
                    row+INTERPOLATION_ROWS<t.height?row+INTERPOLATION_ROWS:t.height};
        for(size_t column=0;column<l->width;++column)
            host_finishes[finish_at++]={dev_out+t.output_offset+column,p0,partial_rows,l->width,column,task_scale(t)};
        if(pair){const auto& u=tasks[i+1];for(size_t column=0;column<l->width;++column)
            host_finishes[finish_at++]={dev_out+u.output_offset+column,p1,partial_rows,l->width,column,task_scale(u)};}
        partial_at+=one_count*(pair?2:1);i+=pair?2:1;}
    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    const size_t blocks_bytes = block_count * sizeof(BlockDesc);
    const size_t finishes_bytes = finish_count * sizeof(FinishDesc);
    const size_t o_finishes = align64(blocks_bytes);
    uint8_t* desc_slab = nullptr;
    BlockDesc* device_blocks = nullptr;
    FinishDesc* device_finishes = nullptr;
    if (status == cudaSuccess) status = cudaMalloc(reinterpret_cast<void**>(&desc_slab), o_finishes + finishes_bytes);
    if (status == cudaSuccess) {
        device_blocks = reinterpret_cast<BlockDesc*>(desc_slab);
        device_finishes = reinterpret_cast<FinishDesc*>(desc_slab + o_finishes);
    }
    if (status == cudaSuccess) status = cudaMemcpyAsync(device_blocks, host_blocks, blocks_bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) status = cudaMemcpyAsync(device_finishes, host_finishes, finishes_bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) {
        const dim3 block(INTERPOLATION_COLUMNS, INTERPOLATION_LANES);
        interpolate_lde_blocks_t<Ext><<<static_cast<unsigned int>(block_count), block>>>(device_blocks, ext_w);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        finish_lde_interpolation_blocks_t<Ext><<<static_cast<unsigned int>(finish_count), THREADS, THREADS * sizeof(Ext)>>>(device_finishes, ext_w);
        status = cudaGetLastError();
    }
    if (desc_slab) cudaFree(desc_slab);
    if (status == cudaSuccess) status = cudaMemcpy(output, w->output, output_count * sizeof(Ext), cudaMemcpyDeviceToHost);
    else (void)cudaStreamSynchronize(cudaStreamPerThread);
    delete[] host_finishes;
    delete[] host_blocks;
    return static_cast<int>(status);
}

template <typename Ext, typename Task>
int fri_reduce_batch_impl(int device_id,void* handle,
    const Task* tasks,size_t task_count,const uint64_t* alpha,size_t alpha_count,uint64_t ext_w){
    constexpr size_t D = ExtOps<Ext>::D;
    if(!handle||!tasks||!task_count||!alpha||!alpha_count)return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status=cudaSetDevice(device_id);auto* w=static_cast<ResidentFriWorkspace*>(handle);
    if(w->ext_degree!=D)return static_cast<int>(cudaErrorInvalidValue);
    if(status==cudaSuccess&&w->alpha_capacity<alpha_count){if(w->alpha)status=cudaFree(w->alpha);w->alpha=nullptr;if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&w->alpha),alpha_count*sizeof(Ext));if(status==cudaSuccess)w->alpha_capacity=alpha_count;}
    const size_t alpha_bytes = alpha_count * sizeof(Ext);
    if (status == cudaSuccess) {
        if (alpha_bytes <= size_t(64) << 10) {
            status = cudaMemcpyAsync(w->alpha, alpha, alpha_bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
        } else {
            status = cudaMemcpy(w->alpha, alpha, alpha_bytes, cudaMemcpyHostToDevice);
        }
    }
    for(size_t i=0;status==cudaSuccess&&i<task_count;++i){const auto& t=tasks[i];auto* r=static_cast<ResidentReducedOpening*>(t.reduced);auto* l=static_cast<const ResidentLde*>(t.lde);
        if(!r||!l||r->ext_degree!=D||t.row_start>r->height||t.height>r->height-t.row_start||t.height>l->height||t.inv_offset+t.row_start+t.height>w->inv_count||l->width>alpha_count){status=cudaErrorInvalidValue;break;}
        accumulate_reduced_opening_t<Ext><<<blocks_for(t.height),THREADS>>>(
            reinterpret_cast<Ext*>(r->values)+t.row_start,l,reinterpret_cast<const Ext*>(w->inv_denoms)+t.inv_offset+t.row_start,
            reinterpret_cast<const Ext*>(w->alpha),t.height,task_y(t),task_offset(t),ext_w);status=cudaGetLastError();}
    return static_cast<int>(status);
}

template <typename Ext>
int fri_fold_resident_impl(int device_id,void** output,const void* input,
    const void* next_reduced,const uint64_t* beta,size_t log_arity,
    Ext beta_power,uint64_t g_inv,uint64_t ext_w){
    constexpr size_t D = ExtOps<Ext>::D;
    if(!output||!input||!beta||log_arity==0||log_arity>=sizeof(size_t)*8)
        return static_cast<int>(cudaErrorInvalidValue);
    *output=nullptr;
    auto* in=static_cast<const ResidentLde*>(input);
    const size_t arity=size_t(1)<<log_arity;
    if(in->width!=D||!is_power_of_two(in->height)||in->height<arity)
        return static_cast<int>(cudaErrorInvalidValue);
    const size_t final_height=in->height>>log_arity;
    auto* next=static_cast<const ResidentReducedOpening*>(next_reduced);
    if(next&&(next->height!=final_height||next->ext_degree!=D))
        return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status=cudaSetDevice(device_id);
    Ext *out_buf=nullptr,*scratch_a=nullptr,*scratch_b=nullptr;
    uint64_t *powers_a=nullptr,*powers_b=nullptr;
    uint8_t* temp_slab=nullptr;
    const size_t first_half=in->height>>1;
    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    size_t temp_bytes = 0;
    auto reserve_temp = [&](size_t n) {
        const size_t at = temp_bytes;
        temp_bytes += align64(n);
        return at;
    };
    const size_t o_pa = reserve_temp(first_half * sizeof(uint64_t));
    const size_t o_sa = log_arity >= 2 ? reserve_temp(first_half * sizeof(Ext)) : 0;
    const size_t o_pb = log_arity >= 2 ? reserve_temp((first_half >> 1) * sizeof(uint64_t)) : 0;
    const size_t o_sb = log_arity >= 3 ? reserve_temp((first_half >> 1) * sizeof(Ext)) : 0;
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&out_buf),final_height*sizeof(Ext));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&temp_slab),temp_bytes);
    if(status==cudaSuccess){
        powers_a = reinterpret_cast<uint64_t*>(temp_slab + o_pa);
        if(log_arity>=2){
            scratch_a = reinterpret_cast<Ext*>(temp_slab + o_sa);
            powers_b = reinterpret_cast<uint64_t*>(temp_slab + o_pb);
        }
        if(log_arity>=3){
            scratch_b = reinterpret_cast<Ext*>(temp_slab + o_sb);
        }
    }
    const Ext* src=reinterpret_cast<const Ext*>(in->values);
    const uint64_t* cur_powers=powers_a;
    size_t half_height=first_half;
    for(size_t step=0;status==cudaSuccess&&step<log_arity;++step){
        if(step==0){
            init_fri_powers<<<blocks_for(half_height),THREADS>>>(powers_a,half_height,g_inv);
            status=cudaGetLastError();
            cur_powers=powers_a;
        }else{
            uint64_t* next_powers=(step&1U)?powers_b:powers_a;
            halve_fri_powers<<<blocks_for(half_height),THREADS>>>(next_powers,cur_powers,half_height);
            status=cudaGetLastError();
            cur_powers=next_powers;
        }
        Ext* dst=(step+1==log_arity)?out_buf:((step&1U)==0?scratch_a:scratch_b);
        if(status==cudaSuccess){
            fold_fri_t<Ext><<<blocks_for(half_height),THREADS>>>(
                dst,src,cur_powers,half_height,ExtOps<Ext>::load(beta+step*D),ext_w);
            status=cudaGetLastError();
        }
        src=dst;
        half_height>>=1;
    }
    if(status==cudaSuccess&&next){
        add_scaled_t<Ext><<<blocks_for(final_height),THREADS>>>(
            out_buf,reinterpret_cast<const Ext*>(next->values),final_height,beta_power,ext_w);
        status=cudaGetLastError();
    }
    ResidentLde* result=nullptr;
    if(status==cudaSuccess)status=create_resident_lde(&result);
    if(status==cudaSuccess){
        result->values=reinterpret_cast<uint64_t*>(out_buf);
        result->height=final_height;
        result->width=D;
        out_buf=nullptr;
        *output=result;
    }else{
        destroy_resident_lde(result);
    }
    cudaFree(temp_slab);cudaFree(out_buf);
    return static_cast<int>(status);
}

template <typename Ext>
int reduced_create_impl(int device_id,void** handle,size_t height){
    constexpr size_t D = ExtOps<Ext>::D;
    if(!handle||!is_power_of_two(height))return static_cast<int>(cudaErrorInvalidValue);*handle=nullptr;cudaError_t status=cudaSetDevice(device_id);
    auto* r=new(std::nothrow) ResidentReducedOpening;if(!r)return static_cast<int>(cudaErrorMemoryAllocation);
    r->height=height;r->ext_degree=D;
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&r->values),height*sizeof(Ext));
    if(status==cudaSuccess)status=cudaMemsetAsync(r->values,0,height*sizeof(Ext),cudaStreamPerThread);
    if(status!=cudaSuccess){delete r;return static_cast<int>(status);}*handle=r;return static_cast<int>(cudaSuccess);
}

template <typename Ext>
int reduced_add_host_impl(int device_id,void* handle,const uint64_t* values,size_t height){
    constexpr size_t D = ExtOps<Ext>::D;
    if(!handle||!values)return static_cast<int>(cudaErrorInvalidValue);
    auto* r=static_cast<ResidentReducedOpening*>(handle);
    if(height!=r->height||r->ext_degree!=D)return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status=cudaSetDevice(device_id);const size_t bytes=height*sizeof(Ext);
    if(status==cudaSuccess&&r->scratch_bytes<bytes){
        if(r->scratch)status=cudaFree(r->scratch);r->scratch=nullptr;r->scratch_bytes=0;
        if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&r->scratch),bytes);
        if(status==cudaSuccess)r->scratch_bytes=bytes;
    }
    if(status==cudaSuccess)status=cudaMemcpy(r->scratch,values,bytes,cudaMemcpyHostToDevice);
    if(status==cudaSuccess){
        Ext one = {};
        one.c0 = 1;
        add_scaled_t<Ext><<<blocks_for(height),THREADS>>>(
            reinterpret_cast<Ext*>(r->values),reinterpret_cast<const Ext*>(r->scratch),height,one,7);
        status=cudaGetLastError();
    }
    return static_cast<int>(status);
}
} // namespace

extern "C" int multi_stark_cuda_lde_interpolate(int device_id,uint64_t* output,const void* handle,
    size_t height,const uint64_t* inv_denoms,const uint64_t* coset,const uint64_t* scale,uint64_t ext_w){
    return lde_interpolate_impl<Ext2>(device_id,output,handle,height,inv_denoms,coset,scale,ext_w);
}

extern "C" int multi_stark_cuda_lde_interpolate_ext3(int device_id,uint64_t* output,const void* handle,
    size_t height,const uint64_t* inv_denoms,const uint64_t* coset,const uint64_t* scale){
    return lde_interpolate_impl<Ext3>(device_id,output,handle,height,inv_denoms,coset,scale,0);
}

extern "C" int multi_stark_cuda_fri_workspace_create(int device_id,void** handle,
    const uint64_t* points,const size_t* counts,size_t point_count,
    const uint64_t* coset,size_t coset_count,uint64_t ext_w){
    return fri_workspace_create_impl<Ext2>(device_id,handle,points,counts,point_count,coset,coset_count,ext_w);
}

extern "C" int multi_stark_cuda_fri_workspace_create_ext3(int device_id,void** handle,
    const uint64_t* points,const size_t* counts,size_t point_count,
    const uint64_t* coset,size_t coset_count){
    return fri_workspace_create_impl<Ext3>(device_id,handle,points,counts,point_count,coset,coset_count,0);
}

extern "C" __attribute__((visibility("default"))) int multi_stark_cuda_fri_interpolate_batch(int device_id,void* handle,uint64_t* output,
    size_t output_count,const InterpolationTask* tasks,size_t task_count,uint64_t ext_w){
    return fri_interpolate_batch_impl<Ext2,InterpolationTask>(device_id,handle,output,output_count,tasks,task_count,ext_w);
}

extern "C" __attribute__((visibility("default"))) int multi_stark_cuda_fri_interpolate_batch_ext3(int device_id,void* handle,uint64_t* output,
    size_t output_count,const InterpolationTaskExt3* tasks,size_t task_count){
    return fri_interpolate_batch_impl<Ext3,InterpolationTaskExt3>(device_id,handle,output,output_count,tasks,task_count,0);
}

extern "C" __attribute__((visibility("default"))) int multi_stark_cuda_fri_reduce_batch(int device_id,void* handle,
    const ReductionTask* tasks,size_t task_count,const uint64_t* alpha,size_t alpha_count,uint64_t ext_w){
    return fri_reduce_batch_impl<Ext2,ReductionTask>(device_id,handle,tasks,task_count,alpha,alpha_count,ext_w);
}

extern "C" __attribute__((visibility("default"))) int multi_stark_cuda_fri_reduce_batch_ext3(int device_id,void* handle,
    const ReductionTaskExt3* tasks,size_t task_count,const uint64_t* alpha,size_t alpha_count){
    return fri_reduce_batch_impl<Ext3,ReductionTaskExt3>(device_id,handle,tasks,task_count,alpha,alpha_count,0);
}

namespace {
cudaError_t ensure_fri_chunk_buf(ResidentFriWorkspace* w, size_t elements) {
    if (w->chunk_capacity >= elements) return cudaSuccess;
    if (w->chunk_buf) {
        cudaError_t s = cudaFree(w->chunk_buf);
        w->chunk_buf = nullptr;
        w->chunk_capacity = 0;
        if (s != cudaSuccess) return s;
    }
    cudaError_t s = cudaMalloc(reinterpret_cast<void**>(&w->chunk_buf),
                               elements * sizeof(uint64_t));
    if (s == cudaSuccess) w->chunk_capacity = elements;
    return s;
}

template <typename Ext>
int fri_chunk_interp_add_impl(
    int device_id, void* handle, const uint64_t* host_chunk,
    size_t width, size_t row_start, size_t row_count,
    const size_t* inv_offsets, size_t num_points) {
    constexpr size_t D = ExtOps<Ext>::D;
    if (!handle || !host_chunk || !inv_offsets || width == 0 ||
        row_count == 0 || num_points == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    auto* w = static_cast<ResidentFriWorkspace*>(handle);
    if (w->ext_degree != D || row_start + row_count > w->coset_count ||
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
    const size_t bytes = elements * sizeof(uint64_t);
    if (status == cudaSuccess) status = ensure_fri_chunk_buf(w, elements);
    if (status == cudaSuccess) {
        if (bytes >= (size_t(8) << 20)) {
            status = staged_upload(w->chunk_buf, host_chunk, bytes);
        } else {
            status = cudaMemcpyAsync(w->chunk_buf, host_chunk, bytes,
                                     cudaMemcpyHostToDevice, cudaStreamPerThread);
        }
    }
    if (status == cudaSuccess) {
        canonicalize_goldilocks<<<blocks_for(elements), THREADS, 0,
                                  cudaStreamPerThread>>>(w->chunk_buf, elements);
        status = cudaGetLastError();
    }
    const size_t row_tiles = (row_count + INTERPOLATION_ROWS - 1) / INTERPOLATION_ROWS;
    const size_t col_tiles = (width + INTERPOLATION_COLUMNS - 1) / INTERPOLATION_COLUMNS;
    const size_t partial_needed = row_tiles * width * (num_points >= 2 ? 2 : 1);
    if (status == cudaSuccess && w->partial_capacity < partial_needed) {
        if (w->interpolation_partials) status = cudaFree(w->interpolation_partials);
        w->interpolation_partials = nullptr;
        w->partial_capacity = 0;
        if (status == cudaSuccess) {
            status = cudaMalloc(reinterpret_cast<void**>(&w->interpolation_partials),
                                partial_needed * sizeof(Ext));
            if (status == cudaSuccess) w->partial_capacity = partial_needed;
        }
    }
    Ext* dev_partials = reinterpret_cast<Ext*>(w->interpolation_partials);
    const Ext* dev_inv = reinterpret_cast<const Ext*>(w->inv_denoms);
    Ext* dev_out = reinterpret_cast<Ext*>(w->output);
    const dim3 grid(static_cast<unsigned int>(row_tiles),
                    static_cast<unsigned int>(col_tiles));
    const dim3 block(INTERPOLATION_COLUMNS, INTERPOLATION_LANES);
    for (size_t p = 0; status == cudaSuccess && p < num_points;) {
        const bool pair = (p + 1 < num_points);
        Ext* p0 = dev_partials;
        Ext* p1 = pair ? dev_partials + row_tiles * width : nullptr;
        interpolate_chunk_tile_t<Ext><<<grid, block, 0, cudaStreamPerThread>>>(
            w->chunk_buf, w->coset, dev_inv + inv_offsets[p],
            pair ? dev_inv + inv_offsets[p + 1] : nullptr,
            p0, p1, width, row_start, row_count);
        status = cudaGetLastError();
        if (status == cudaSuccess) {
            accumulate_chunk_interp_partials_t<Ext>
                <<<static_cast<unsigned int>(width), THREADS,
                   THREADS * sizeof(Ext), cudaStreamPerThread>>>(
                    dev_out + p * width, p0, row_tiles, width);
            status = cudaGetLastError();
        }
        if (status == cudaSuccess && pair) {
            accumulate_chunk_interp_partials_t<Ext>
                <<<static_cast<unsigned int>(width), THREADS,
                   THREADS * sizeof(Ext), cudaStreamPerThread>>>(
                    dev_out + (p + 1) * width, p1, row_tiles, width);
            status = cudaGetLastError();
        }
        p += pair ? 2 : 1;
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    return static_cast<int>(status);
}

template <typename Ext>
int fri_chunk_interp_add_device_impl(
    int device_id, void* handle, size_t width, size_t row_start,
    size_t row_count, const size_t* inv_offsets, size_t num_points) {
    constexpr size_t D = ExtOps<Ext>::D;
    if (!handle || !inv_offsets || width == 0 || row_count == 0 ||
        num_points == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    auto* w = static_cast<ResidentFriWorkspace*>(handle);
    const size_t elements = row_count * width;
    if (w->ext_degree != D || row_start + row_count > w->coset_count ||
        num_points * width > w->output_capacity ||
        elements > w->chunk_capacity || !w->chunk_buf) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t p = 0; p < num_points; ++p) {
        if (inv_offsets[p] > w->inv_count ||
            row_start + row_count > w->inv_count - inv_offsets[p]) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    if (status == cudaSuccess) {
        canonicalize_goldilocks<<<blocks_for(elements), THREADS, 0,
                                  cudaStreamPerThread>>>(w->chunk_buf, elements);
        status = cudaGetLastError();
    }
    const size_t row_tiles = (row_count + INTERPOLATION_ROWS - 1) / INTERPOLATION_ROWS;
    const size_t col_tiles = (width + INTERPOLATION_COLUMNS - 1) / INTERPOLATION_COLUMNS;
    const size_t partial_needed = row_tiles * width * (num_points >= 2 ? 2 : 1);
    if (status == cudaSuccess && w->partial_capacity < partial_needed) {
        if (w->interpolation_partials) status = cudaFree(w->interpolation_partials);
        w->interpolation_partials = nullptr;
        w->partial_capacity = 0;
        if (status == cudaSuccess) {
            status = cudaMalloc(reinterpret_cast<void**>(&w->interpolation_partials),
                                partial_needed * sizeof(Ext));
            if (status == cudaSuccess) w->partial_capacity = partial_needed;
        }
    }
    Ext* dev_partials = reinterpret_cast<Ext*>(w->interpolation_partials);
    const Ext* dev_inv = reinterpret_cast<const Ext*>(w->inv_denoms);
    Ext* dev_out = reinterpret_cast<Ext*>(w->output);
    const dim3 grid(static_cast<unsigned int>(row_tiles),
                    static_cast<unsigned int>(col_tiles));
    const dim3 block(INTERPOLATION_COLUMNS, INTERPOLATION_LANES);
    for (size_t p = 0; status == cudaSuccess && p < num_points;) {
        const bool pair = (p + 1 < num_points);
        Ext* p0 = dev_partials;
        Ext* p1 = pair ? dev_partials + row_tiles * width : nullptr;
        interpolate_chunk_tile_t<Ext><<<grid, block, 0, cudaStreamPerThread>>>(
            w->chunk_buf, w->coset, dev_inv + inv_offsets[p],
            pair ? dev_inv + inv_offsets[p + 1] : nullptr,
            p0, p1, width, row_start, row_count);
        status = cudaGetLastError();
        if (status == cudaSuccess) {
            accumulate_chunk_interp_partials_t<Ext>
                <<<static_cast<unsigned int>(width), THREADS,
                   THREADS * sizeof(Ext), cudaStreamPerThread>>>(
                    dev_out + p * width, p0, row_tiles, width);
            status = cudaGetLastError();
        }
        if (status == cudaSuccess && pair) {
            accumulate_chunk_interp_partials_t<Ext>
                <<<static_cast<unsigned int>(width), THREADS,
                   THREADS * sizeof(Ext), cudaStreamPerThread>>>(
                    dev_out + (p + 1) * width, p1, row_tiles, width);
            status = cudaGetLastError();
        }
        p += pair ? 2 : 1;
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    return static_cast<int>(status);
}

template <typename Ext>
int fri_chunk_interp_finish_impl(
    int device_id, void* handle, uint64_t* host_out,
    size_t width, const uint64_t* scales, size_t num_points, uint64_t ext_w) {
    constexpr size_t D = ExtOps<Ext>::D;
    if (!handle || !host_out || !scales || width == 0 || num_points == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    auto* w = static_cast<ResidentFriWorkspace*>(handle);
    if (w->ext_degree != D || num_points * width > w->output_capacity) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    Ext* dev_out = reinterpret_cast<Ext*>(w->output);
    for (size_t p = 0; status == cudaSuccess && p < num_points; ++p) {
        scale_chunk_interp_outputs_t<Ext>
            <<<blocks_for(width), THREADS, 0, cudaStreamPerThread>>>(
                dev_out + p * width, width, ExtOps<Ext>::load(scales + p * D), ext_w);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(host_out, w->output,
                                 num_points * width * sizeof(Ext),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    return static_cast<int>(status);
}

template <typename Ext>
int fri_reduce_chunk_impl(
    int device_id, void* handle, void* reduced_handle,
    const uint64_t* host_chunk, size_t width, size_t row_start, size_t row_count,
    const size_t* inv_offsets, const uint64_t* reduced_ys,
    const uint64_t* alpha_offsets, size_t num_points,
    const uint64_t* alpha, size_t alpha_count, bool upload_alpha, uint64_t ext_w) {
    constexpr size_t D = ExtOps<Ext>::D;
    if (!handle || !reduced_handle || !host_chunk || !inv_offsets ||
        !reduced_ys || !alpha_offsets || width == 0 || row_count == 0 ||
        num_points == 0 || (upload_alpha && (!alpha || alpha_count < width))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    auto* w = static_cast<ResidentFriWorkspace*>(handle);
    auto* r = static_cast<ResidentReducedOpening*>(reduced_handle);
    if (w->ext_degree != D || r->ext_degree != D ||
        row_start + row_count > r->height ||
        (!upload_alpha && w->alpha_capacity < width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t p = 0; p < num_points; ++p) {
        if (inv_offsets[p] > w->inv_count ||
            row_start + row_count > w->inv_count - inv_offsets[p]) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    if (status == cudaSuccess && upload_alpha) {
        if (w->alpha_capacity < alpha_count) {
            if (w->alpha) status = cudaFree(w->alpha);
            w->alpha = nullptr;
            w->alpha_capacity = 0;
            if (status == cudaSuccess) {
                status = cudaMalloc(reinterpret_cast<void**>(&w->alpha),
                                    alpha_count * sizeof(Ext));
                if (status == cudaSuccess) w->alpha_capacity = alpha_count;
            }
        }
        if (status == cudaSuccess) {
            status = cudaMemcpyAsync(w->alpha, alpha, alpha_count * sizeof(Ext),
                                     cudaMemcpyHostToDevice, cudaStreamPerThread);
        }
    }
    const size_t elements = row_count * width;
    const size_t bytes = elements * sizeof(uint64_t);
    if (status == cudaSuccess) status = ensure_fri_chunk_buf(w, elements);
    if (status == cudaSuccess) {
        if (bytes >= (size_t(8) << 20)) {
            status = staged_upload(w->chunk_buf, host_chunk, bytes);
        } else {
            status = cudaMemcpyAsync(w->chunk_buf, host_chunk, bytes,
                                     cudaMemcpyHostToDevice, cudaStreamPerThread);
        }
    }
    if (status == cudaSuccess) {
        canonicalize_goldilocks<<<blocks_for(elements), THREADS, 0,
                                  cudaStreamPerThread>>>(w->chunk_buf, elements);
        status = cudaGetLastError();
    }
    const Ext* dev_inv = reinterpret_cast<const Ext*>(w->inv_denoms);
    const Ext* dev_alpha = reinterpret_cast<const Ext*>(w->alpha);
    Ext* dev_out = reinterpret_cast<Ext*>(r->values);
    for (size_t p = 0; status == cudaSuccess && p < num_points;) {
        const bool pair = (p + 1 < num_points);
        const Ext y0 = ExtOps<Ext>::load(reduced_ys + p * D);
        const Ext off0 = ExtOps<Ext>::load(alpha_offsets + p * D);
        const Ext y1 = pair ? ExtOps<Ext>::load(reduced_ys + (p + 1) * D) : ExtOps<Ext>::zero();
        const Ext off1 = pair ? ExtOps<Ext>::load(alpha_offsets + (p + 1) * D) : ExtOps<Ext>::zero();
        accumulate_reduced_opening_chunk_t<Ext>
            <<<blocks_for(row_count), THREADS, 0, cudaStreamPerThread>>>(
                dev_out, w->chunk_buf, width, dev_inv, dev_alpha,
                row_start, row_count, inv_offsets[p], y0, off0,
                pair, pair ? inv_offsets[p + 1] : 0, y1, off1, ext_w);
        status = cudaGetLastError();
        p += pair ? 2 : 1;
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    return static_cast<int>(status);
}
} // namespace

extern "C" int multi_stark_cuda_fri_chunk_interp_begin(
    int device_id, void* handle, size_t output_count) {
    if (!handle || output_count == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    auto* w = static_cast<ResidentFriWorkspace*>(handle);
    const size_t elem_bytes = w->ext_degree * sizeof(uint64_t);
    if (status == cudaSuccess && w->output_capacity < output_count) {
        if (w->output) status = cudaFree(w->output);
        w->output = nullptr;
        w->output_capacity = 0;
        if (status == cudaSuccess) {
            status = cudaMalloc(reinterpret_cast<void**>(&w->output),
                                output_count * elem_bytes);
            if (status == cudaSuccess) w->output_capacity = output_count;
        }
    }
    if (status == cudaSuccess) {
        status = cudaMemsetAsync(w->output, 0, output_count * elem_bytes,
                                 cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_fri_chunk_interp_add(
    int device_id, void* handle, const uint64_t* host_chunk,
    size_t width, size_t row_start, size_t row_count,
    const size_t* inv_offsets, size_t num_points) {
    return fri_chunk_interp_add_impl<Ext2>(
        device_id, handle, host_chunk, width, row_start, row_count, inv_offsets, num_points);
}

extern "C" int multi_stark_cuda_fri_chunk_interp_add_ext3(
    int device_id, void* handle, const uint64_t* host_chunk,
    size_t width, size_t row_start, size_t row_count,
    const size_t* inv_offsets, size_t num_points) {
    return fri_chunk_interp_add_impl<Ext3>(
        device_id, handle, host_chunk, width, row_start, row_count, inv_offsets, num_points);
}

extern "C" int multi_stark_cuda_fri_chunk_buf_prepare(
    int device_id, void* handle, size_t elements, uint64_t** out_dev_ptr) {
    if (!handle || !out_dev_ptr || elements == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    auto* w = static_cast<ResidentFriWorkspace*>(handle);
    if (status == cudaSuccess) status = ensure_fri_chunk_buf(w, elements);
    if (status == cudaSuccess) *out_dev_ptr = w->chunk_buf;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_fri_chunk_interp_add_device(
    int device_id, void* handle, size_t width, size_t row_start,
    size_t row_count, const size_t* inv_offsets, size_t num_points) {
    return fri_chunk_interp_add_device_impl<Ext2>(
        device_id, handle, width, row_start, row_count, inv_offsets, num_points);
}

extern "C" int multi_stark_cuda_fri_chunk_interp_add_device_ext3(
    int device_id, void* handle, size_t width, size_t row_start,
    size_t row_count, const size_t* inv_offsets, size_t num_points) {
    return fri_chunk_interp_add_device_impl<Ext3>(
        device_id, handle, width, row_start, row_count, inv_offsets, num_points);
}

extern "C" int multi_stark_cuda_fri_chunk_interp_finish(
    int device_id, void* handle, uint64_t* host_out,
    size_t width, const uint64_t* scales, size_t num_points, uint64_t ext_w) {
    return fri_chunk_interp_finish_impl<Ext2>(
        device_id, handle, host_out, width, scales, num_points, ext_w);
}

extern "C" int multi_stark_cuda_fri_chunk_interp_finish_ext3(
    int device_id, void* handle, uint64_t* host_out,
    size_t width, const uint64_t* scales, size_t num_points) {
    return fri_chunk_interp_finish_impl<Ext3>(
        device_id, handle, host_out, width, scales, num_points, 0);
}

extern "C" int multi_stark_cuda_fri_reduce_chunk(
    int device_id, void* handle, void* reduced_handle,
    const uint64_t* host_chunk, size_t width, size_t row_start, size_t row_count,
    const size_t* inv_offsets, const uint64_t* reduced_ys,
    const uint64_t* alpha_offsets, size_t num_points,
    const uint64_t* alpha, size_t alpha_count, bool upload_alpha, uint64_t ext_w) {
    return fri_reduce_chunk_impl<Ext2>(
        device_id, handle, reduced_handle, host_chunk, width, row_start, row_count,
        inv_offsets, reduced_ys, alpha_offsets, num_points, alpha, alpha_count,
        upload_alpha, ext_w);
}

extern "C" int multi_stark_cuda_fri_reduce_chunk_ext3(
    int device_id, void* handle, void* reduced_handle,
    const uint64_t* host_chunk, size_t width, size_t row_start, size_t row_count,
    const size_t* inv_offsets, const uint64_t* reduced_ys,
    const uint64_t* alpha_offsets, size_t num_points,
    const uint64_t* alpha, size_t alpha_count, bool upload_alpha) {
    return fri_reduce_chunk_impl<Ext3>(
        device_id, handle, reduced_handle, host_chunk, width, row_start, row_count,
        inv_offsets, reduced_ys, alpha_offsets, num_points, alpha, alpha_count,
        upload_alpha, 0);
}

extern "C" int multi_stark_cuda_fri_workspace_destroy(int device_id,void* handle){
    cudaError_t status=cudaSetDevice(device_id);if(status==cudaSuccess)delete static_cast<ResidentFriWorkspace*>(handle);return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_reduced_into_lde(int device_id,void** output,void* reduced){
    if(!output||!reduced)return static_cast<int>(cudaErrorInvalidValue);*output=nullptr;
    auto* r=static_cast<ResidentReducedOpening*>(reduced);cudaError_t status=cudaSetDevice(device_id);
    ResidentLde* l=nullptr;if(status==cudaSuccess)status=create_resident_lde(&l);if(status==cudaSuccess){l->height=r->height;l->width=r->ext_degree;}
    if(status!=cudaSuccess){destroy_resident_lde(l);return static_cast<int>(status);}
    l->values=r->values;r->values=nullptr;*output=l;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_fri_fold_resident(int device_id,void** output,const void* input,
    const void* next_reduced,const uint64_t* beta,size_t log_arity,uint64_t beta_power0,
    uint64_t beta_power1,uint64_t g_inv,uint64_t ext_w){
    return fri_fold_resident_impl<Ext2>(device_id,output,input,next_reduced,beta,log_arity,{beta_power0,beta_power1},g_inv,ext_w);
}

extern "C" int multi_stark_cuda_fri_fold_resident_ext3(int device_id,void** output,const void* input,
    const void* next_reduced,const uint64_t* beta,size_t log_arity,uint64_t beta_power0,
    uint64_t beta_power1,uint64_t beta_power2,uint64_t g_inv){
    return fri_fold_resident_impl<Ext3>(device_id,output,input,next_reduced,beta,log_arity,{beta_power0,beta_power1,beta_power2},g_inv,0);
}

extern "C" int multi_stark_cuda_reduced_create(int device_id,void** handle,size_t height){
    return reduced_create_impl<Ext2>(device_id,handle,height);
}
extern "C" int multi_stark_cuda_reduced_create_ext3(int device_id,void** handle,size_t height){
    return reduced_create_impl<Ext3>(device_id,handle,height);
}
extern "C" int multi_stark_cuda_reduced_add_host(int device_id,void* handle,
    const uint64_t* values,size_t height){
    return reduced_add_host_impl<Ext2>(device_id,handle,values,height);
}
extern "C" int multi_stark_cuda_reduced_add_host_ext3(int device_id,void* handle,
    const uint64_t* values,size_t height){
    return reduced_add_host_impl<Ext3>(device_id,handle,values,height);
}
namespace {
template <typename Ext>
int lookup_trace_impl(int device_id,uint64_t* output,uint64_t* total,
    const uint64_t* multiplicities,const uint64_t* args,const size_t* arg_offsets,
    size_t height,size_t num_lookups,size_t args_width,size_t group_size,
    const uint64_t* beta,const uint64_t* gamma,uint64_t ext_w){
    constexpr size_t D = ExtOps<Ext>::D;
    if(!output||!total||!multiplicities||!arg_offsets||!height||!num_lookups||!group_size||!beta||!gamma||(args_width&& !args))return static_cast<int>(cudaErrorInvalidValue);
    const size_t slots=(num_lookups+group_size-1)/group_size,count=height*slots;cudaError_t status=cudaSetDevice(device_id);
    const size_t message_count=height*num_lookups;uint64_t *dm=nullptr,*da=nullptr,*norms=nullptr,*norm_inverses=nullptr;size_t* offsets=nullptr;Ext *conjugates=nullptr,*deltas=nullptr,*scan=nullptr;
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&dm),height*num_lookups*sizeof(uint64_t));
    if(status==cudaSuccess&&args_width)status=cudaMalloc(reinterpret_cast<void**>(&da),height*args_width*sizeof(uint64_t));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&offsets),(num_lookups+1)*sizeof(size_t));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&deltas),count*sizeof(Ext));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&scan),count*sizeof(Ext));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&conjugates),message_count*sizeof(Ext));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&norms),message_count*sizeof(uint64_t));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&norm_inverses),message_count*sizeof(uint64_t));
    if(status==cudaSuccess)status=cudaMemcpyAsync(dm,multiplicities,height*num_lookups*sizeof(uint64_t),cudaMemcpyHostToDevice,0);
    if(status==cudaSuccess&&args_width)status=cudaMemcpyAsync(da,args,height*args_width*sizeof(uint64_t),cudaMemcpyHostToDevice,0);
    if(status==cudaSuccess)status=cudaMemcpyAsync(offsets,arg_offsets,(num_lookups+1)*sizeof(size_t),cudaMemcpyHostToDevice,0);
    if(status==cudaSuccess){lookup_messages_t<Ext><<<blocks_for(message_count),THREADS>>>(conjugates,norms,dm,da,offsets,height,num_lookups,args_width,ExtOps<Ext>::load(beta),ExtOps<Ext>::load(gamma),ext_w);status=cudaGetLastError();}
    if(status==cudaSuccess)status=batch_inverse_norms(norm_inverses,norms,message_count);
    if(status==cudaSuccess){lookup_group_deltas_batched_t<Ext><<<blocks_for(count),THREADS>>>(deltas,dm,conjugates,norm_inverses,height,num_lookups,group_size);status=cudaGetLastError();}
    if(status==cudaSuccess)status=exclusive_scan_ext_t<Ext>(scan,deltas,count);
    if(status==cudaSuccess)status=cudaMemcpy(output,scan,count*sizeof(Ext),cudaMemcpyDeviceToHost);
    if(status==cudaSuccess)status=cudaMemcpy(total,scan+count-1,sizeof(Ext),cudaMemcpyDeviceToHost);
    if(status==cudaSuccess)status=cudaMemcpy(total+D,deltas+count-1,sizeof(Ext),cudaMemcpyDeviceToHost);
    cudaFree(norm_inverses);cudaFree(norms);cudaFree(conjugates);cudaFree(scan);cudaFree(deltas);cudaFree(offsets);cudaFree(da);cudaFree(dm);return static_cast<int>(status);
}

template <typename Ext>
int lookup_graph_lde_impl(int device_id,void** output_handle,uint64_t* total,
    const void* nodes,size_t node_count,size_t slot_count,const void* lookups,size_t lookup_count,
    const uint32_t* lookup_args,size_t lookup_arg_count,const void* preprocessed_handle,
    const uint64_t* preprocessed_host,const void* main_handle,size_t group_size,const uint64_t* beta,const uint64_t* gamma,
    uint64_t ext_w,size_t added_bits,const MultiStarkNttPlan* plan){
    constexpr size_t D = ExtOps<Ext>::D;
    const bool run_lde = (plan != nullptr);
    auto* main=const_cast<ResidentLde*>(static_cast<const ResidentLde*>(main_handle));
    auto* prep=static_cast<const ResidentLde*>(preprocessed_handle);
    if(!output_handle||!total||!nodes||!node_count||!slot_count||!lookups||!lookup_count||
       (lookup_arg_count&&!lookup_args)||!main||
       (!main->trace_values&&!main->host_trace_values&&!main->trace_writer)||!main->trace_height||
       !group_size||!beta||!gamma||(run_lde && !plan->shift_powers)||
       !is_power_of_two(main->trace_height)||added_bits>=sizeof(size_t)*8||
       main->trace_height>(SIZE_MAX>>added_bits)||
       (prep&&!prep->trace_values&&!preprocessed_host)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle=nullptr;const size_t height=main->trace_height;
    const size_t groups=(lookup_count+group_size-1)/group_size,width=D*groups;
    const size_t count=height*groups,extended_height=height<<added_bits;
    constexpr size_t LOOKUP_ROWS_PER_CHUNK=size_t(1)<<16;
    const size_t chunk_rows=height<LOOKUP_ROWS_PER_CHUNK?height:LOOKUP_ROWS_PER_CHUNK;
    const size_t message_count=chunk_rows*lookup_count;
    if(!product_fits(extended_height,width)||!product_fits(height,lookup_count))return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status=cudaSetDevice(device_id);uint8_t* metadata=nullptr;
    auto align8=[](size_t n){return (n+7)&~size_t(7);};size_t bytes=0;
    auto reserve=[&](size_t n){const size_t at=bytes;bytes+=align8(n);return at;};
    const size_t on=reserve(node_count*sizeof(ConstraintNode));
    const size_t ol=reserve(lookup_count*sizeof(ConstraintLookup));
    const size_t oa=reserve(lookup_arg_count*sizeof(uint32_t));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&metadata),bytes);
    auto cp=[&](size_t at,const void* src,size_t n){if(status==cudaSuccess&&n!=0)status=cudaMemcpyAsync(metadata+at,src,n,cudaMemcpyHostToDevice,cudaStreamPerThread);};
    cp(on,nodes,node_count*sizeof(ConstraintNode));cp(ol,lookups,lookup_count*sizeof(ConstraintLookup));cp(oa,lookup_args,lookup_arg_count*sizeof(uint32_t));
    auto* dn=reinterpret_cast<ConstraintNode*>(metadata+on);auto* dl=reinterpret_cast<ConstraintLookup*>(metadata+ol);auto* da=reinterpret_cast<uint32_t*>(metadata+oa);
    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    size_t work_bytes = 0;
    auto reserve_work = [&](size_t n) {
        const size_t at = work_bytes;
        work_bytes += align64(n);
        return at;
    };
    const size_t o_conj = reserve_work(message_count * sizeof(Ext));
    const size_t o_norms = reserve_work(message_count * sizeof(uint64_t));
    const size_t o_inv = reserve_work(message_count * sizeof(uint64_t));
    const size_t o_mult = reserve_work(message_count * sizeof(uint64_t));
    const size_t o_deltas = reserve_work(count * sizeof(Ext));
    uint8_t* work_slab = nullptr;
    Ext *conjugates = nullptr, *deltas = nullptr;
    uint64_t *norms = nullptr, *norm_inverses = nullptr, *multiplicities = nullptr,
             *scratch = nullptr, *trace_chunk = nullptr, *prep_chunk = nullptr;
    ResidentLde* lde = nullptr;
    if (status == cudaSuccess) status = cudaMalloc(reinterpret_cast<void**>(&work_slab), work_bytes);
    if (status == cudaSuccess) {
        conjugates = reinterpret_cast<Ext*>(work_slab + o_conj);
        norms = reinterpret_cast<uint64_t*>(work_slab + o_norms);
        norm_inverses = reinterpret_cast<uint64_t*>(work_slab + o_inv);
        multiplicities = reinterpret_cast<uint64_t*>(work_slab + o_mult);
        deltas = reinterpret_cast<Ext*>(work_slab + o_deltas);
    }
    if(status==cudaSuccess)status=create_resident_lde(&lde);
    if(status==cudaSuccess){lde->height=extended_height;lde->width=width;status=cudaMalloc(reinterpret_cast<void**>(&lde->values),extended_height*width*sizeof(uint64_t));}
    LookupGraphLaunchConfig lg_launch{};
    if (status == cudaSuccess) {
        status = choose_lookup_graph_launch<Ext>(device_id, slot_count, &lg_launch);
    }
    if (status == cudaSuccess && cuda_memory_log_enabled() &&
        (slot_count >= 64 || lg_launch.global)) {
        fprintf(
            stderr,
            "[multi-stark cuda] lookup graph: rows=%zu nodes=%zu lookups=%zu slots=%zu tile=%zu global=%d\n",
            height, node_count, lookup_count, slot_count, lg_launch.tile, lg_launch.global ? 1 : 0);
    }
    const size_t tile = lg_launch.tile;
    const bool global = lg_launch.global;
    const size_t cap = lg_launch.block_cap;
    size_t blocks = (chunk_rows + tile - 1) / tile;
    if (blocks > cap) blocks = cap;
    if (status == cudaSuccess && global)
        status = cudaMalloc(reinterpret_cast<void**>(&scratch), blocks * slot_count * tile * sizeof(uint64_t));
    const bool generated = !main->trace_values && main->trace_writer;
    const bool tiled = main->host_trace_values || generated;
    if(status==cudaSuccess&&tiled)status=cudaMalloc(reinterpret_cast<void**>(&trace_chunk),(chunk_rows+1)*main->width*sizeof(uint64_t));
    uint64_t beta_canon[D];
    uint64_t gamma_canon[D];
    for (size_t d = 0; d < D; ++d) {
        beta_canon[d] = canonicalize_host(beta[d]);
        gamma_canon[d] = canonicalize_host(gamma[d]);
    }
    const Ext beta_ext = ExtOps<Ext>::load(beta_canon);
    const Ext gamma_ext = ExtOps<Ext>::load(gamma_canon);
    // Preprocessed data is shared across proofs, so a host copy is read in
    // place instead of being attached to the LDE.
    const bool prep_tiled=prep&&!prep->trace_values;
    if(status==cudaSuccess&&prep_tiled)status=cudaMalloc(reinterpret_cast<void**>(&prep_chunk),(chunk_rows+1)*prep->width*sizeof(uint64_t));
    auto upload_rows=[&](uint64_t* chunk,const uint64_t* host,size_t width,size_t row_start,size_t rows){
        cudaError_t result=cudaMemcpyAsync(chunk,host+row_start*width,rows*width*sizeof(uint64_t),cudaMemcpyHostToDevice,cudaStreamPerThread);
        const size_t next_row=(row_start+rows)&(height-1);
        if(result==cudaSuccess)result=cudaMemcpyAsync(chunk+rows*width,host+next_row*width,width*sizeof(uint64_t),cudaMemcpyHostToDevice,cudaStreamPerThread);
        return result;};
    for(size_t row_start=0;status==cudaSuccess&&row_start<height;row_start+=LOOKUP_ROWS_PER_CHUNK){
        const size_t rows=height-row_start<LOOKUP_ROWS_PER_CHUNK?height-row_start:LOOKUP_ROWS_PER_CHUNK;
        const size_t messages=rows*lookup_count;
        const size_t chunk_blocks_raw=(rows+tile-1)/tile;
        const size_t chunk_blocks=chunk_blocks_raw<cap?chunk_blocks_raw:cap;
        const uint64_t* active_trace=main->trace_values;
        if(generated){
            status=static_cast<cudaError_t>(main->trace_writer(main->trace_context,device_id,trace_chunk,row_start,rows+1));
            active_trace=trace_chunk;
        } else if(main->host_trace_values){
            status=upload_rows(trace_chunk,main->host_trace_values,main->width,row_start,rows);
            active_trace=trace_chunk;
        }
        if(status==cudaSuccess&&prep_tiled)status=upload_rows(prep_chunk,preprocessed_host,prep->width,row_start,rows);
        if(status==cudaSuccess){
            if (global) {
                lookup_messages_graph_t<Ext, true><<<static_cast<unsigned int>(chunk_blocks),static_cast<unsigned int>(tile),0,cudaStreamPerThread>>>(
                    conjugates,norms,multiplicities,dn,node_count,slot_count,dl,lookup_count,da,
                    prep_tiled?prep_chunk:(prep?prep->trace_values:nullptr),prep?prep->width:0,prep_tiled,
                    active_trace,main->width,tiled,beta_ext,gamma_ext,ext_w,height,row_start,rows,scratch);
            } else {
                lookup_messages_graph_t<Ext, false><<<static_cast<unsigned int>(chunk_blocks),static_cast<unsigned int>(tile),lg_launch.dynamic_shared,cudaStreamPerThread>>>(
                    conjugates,norms,multiplicities,dn,node_count,slot_count,dl,lookup_count,da,
                    prep_tiled?prep_chunk:(prep?prep->trace_values:nullptr),prep?prep->width:0,prep_tiled,
                    active_trace,main->width,tiled,beta_ext,gamma_ext,ext_w,height,row_start,rows,nullptr);
            }
            status=cudaGetLastError();
        }
        if(status==cudaSuccess)status=batch_inverse_norms(norm_inverses,norms,messages);
        if(status==cudaSuccess){lookup_group_deltas_batched_t<Ext><<<blocks_for(rows*groups),THREADS,0,cudaStreamPerThread>>>(
            deltas+row_start*groups,multiplicities,conjugates,norm_inverses,rows,lookup_count,group_size);status=cudaGetLastError();}
    }
    if(status==cudaSuccess)status=exclusive_scan_ext_t<Ext>(reinterpret_cast<Ext*>(lde->values),deltas,count);
    if(status==cudaSuccess)status=cudaMemcpyAsync(total,lde->values+D*(count-1),sizeof(Ext),cudaMemcpyDeviceToHost,cudaStreamPerThread);
    if(status==cudaSuccess)status=cudaMemcpyAsync(total+D,deltas+count-1,sizeof(Ext),cudaMemcpyDeviceToHost,cudaStreamPerThread);
    if(status==cudaSuccess && run_lde)status=coset_lde(device_id,lde->values,lde->values,height,width,extended_height,plan);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = synced;
    if(status==cudaSuccess)*output_handle=lde;else destroy_resident_lde(lde);
    cudaFree(prep_chunk);cudaFree(trace_chunk);cudaFree(scratch);cudaFree(work_slab);cudaFree(metadata);
    return static_cast<int>(status);
}

template <typename Ext>
int lookup_lde_impl(int device_id,void** output_handle,uint64_t* total,
    const uint64_t* multiplicities,const uint64_t* args,const size_t* arg_offsets,
    size_t height,size_t num_lookups,size_t args_width,size_t group_size,
    const uint64_t* beta,const uint64_t* gamma,uint64_t ext_w,size_t added_bits,
    const MultiStarkNttPlan* plan){
    constexpr size_t D = ExtOps<Ext>::D;
    const bool run_lde = (plan != nullptr);
    if(!output_handle||!total||!multiplicities||!arg_offsets||!height||!num_lookups||
       !group_size||!beta||!gamma||(run_lde && !plan->shift_powers)||
       (args_width&&!args)||!is_power_of_two(height)||
       added_bits>=sizeof(size_t)*8||height>(SIZE_MAX>>added_bits))
        return static_cast<int>(cudaErrorInvalidValue);
    *output_handle=nullptr;const size_t slots=(num_lookups+group_size-1)/group_size;
    const size_t width=D*slots,count=height*slots,extended_height=height<<added_bits;
    if(!product_fits(extended_height,width))return static_cast<int>(cudaErrorInvalidValue);
    const bool profile=getenv("MULTI_STARK_CUDA_MEMORY_LOG")!=nullptr&&
        extended_height*width*sizeof(uint64_t)>=(size_t(1)<<30);
    const auto now=[](){timespec ts{};clock_gettime(CLOCK_MONOTONIC,&ts);
        return static_cast<double>(ts.tv_sec)+static_cast<double>(ts.tv_nsec)*1e-9;};
    const double started=now();double allocated=started,rows_done=started,scan_done=started;
    constexpr size_t LOOKUP_ROWS_PER_CHUNK=size_t(1)<<16;
    const size_t chunk_rows=height<LOOKUP_ROWS_PER_CHUNK?height:LOOKUP_ROWS_PER_CHUNK;
    const size_t message_count=chunk_rows*num_lookups;
    uint64_t *dm=nullptr,*da=nullptr,*norms=nullptr,*norm_inverses=nullptr;size_t* offsets=nullptr;
    Ext *conjugates=nullptr,*deltas=nullptr;ResidentLde* lde=nullptr;uint8_t* work_slab=nullptr;
    cudaError_t status=cudaSetDevice(device_id);
    auto align64 = [](size_t n) { return (n + 63) & ~size_t(63); };
    size_t work_bytes = 0;
    auto reserve_work = [&](size_t n) {
        const size_t at = work_bytes;
        work_bytes += align64(n);
        return at;
    };
    const size_t o_dm = reserve_work(chunk_rows * num_lookups * sizeof(uint64_t));
    const size_t o_da = args_width ? reserve_work(chunk_rows * args_width * sizeof(uint64_t)) : 0;
    const size_t o_off = reserve_work((num_lookups + 1) * sizeof(size_t));
    const size_t o_deltas = reserve_work(count * sizeof(Ext));
    const size_t o_conj = reserve_work(message_count * sizeof(Ext));
    const size_t o_norms = reserve_work(message_count * sizeof(uint64_t));
    const size_t o_inv = reserve_work(message_count * sizeof(uint64_t));
    if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&work_slab),work_bytes);
    if(status==cudaSuccess){
        dm = reinterpret_cast<uint64_t*>(work_slab + o_dm);
        if(args_width) da = reinterpret_cast<uint64_t*>(work_slab + o_da);
        offsets = reinterpret_cast<size_t*>(work_slab + o_off);
        deltas = reinterpret_cast<Ext*>(work_slab + o_deltas);
        conjugates = reinterpret_cast<Ext*>(work_slab + o_conj);
        norms = reinterpret_cast<uint64_t*>(work_slab + o_norms);
        norm_inverses = reinterpret_cast<uint64_t*>(work_slab + o_inv);
    }
    if(status==cudaSuccess)status=create_resident_lde(&lde);
    if(status==cudaSuccess){lde->height=extended_height;lde->width=width;status=cudaMalloc(reinterpret_cast<void**>(&lde->values),extended_height*width*sizeof(uint64_t));}
    if(status==cudaSuccess)status=cudaMemcpyAsync(offsets,arg_offsets,(num_lookups+1)*sizeof(size_t),cudaMemcpyHostToDevice,cudaStreamPerThread);
    allocated=now();
    const Ext beta_ext = ExtOps<Ext>::load(beta);
    const Ext gamma_ext = ExtOps<Ext>::load(gamma);
    for(size_t row_start=0;status==cudaSuccess&&row_start<height;row_start+=LOOKUP_ROWS_PER_CHUNK){
        const size_t rows=height-row_start<LOOKUP_ROWS_PER_CHUNK?height-row_start:LOOKUP_ROWS_PER_CHUNK;
        const size_t messages=rows*num_lookups;
        status=cudaMemcpyAsync(dm,multiplicities+row_start*num_lookups,messages*sizeof(uint64_t),cudaMemcpyHostToDevice,cudaStreamPerThread);
        if(status==cudaSuccess&&args_width)status=cudaMemcpyAsync(da,args+row_start*args_width,rows*args_width*sizeof(uint64_t),cudaMemcpyHostToDevice,cudaStreamPerThread);
        if(status==cudaSuccess){lookup_messages_t<Ext><<<blocks_for(messages),THREADS,0,cudaStreamPerThread>>>(conjugates,norms,dm,da,offsets,rows,num_lookups,args_width,beta_ext,gamma_ext,ext_w);status=cudaGetLastError();}
        if(status==cudaSuccess)status=batch_inverse_norms(norm_inverses,norms,messages);
        if(status==cudaSuccess){lookup_group_deltas_batched_t<Ext><<<blocks_for(rows*slots),THREADS,0,cudaStreamPerThread>>>(deltas+row_start*slots,dm,conjugates,norm_inverses,rows,num_lookups,group_size);status=cudaGetLastError();}
    }
    if(profile&&status==cudaSuccess)status=cudaStreamSynchronize(cudaStreamPerThread);
    rows_done=now();
    if(status==cudaSuccess)status=exclusive_scan_ext_t<Ext>(reinterpret_cast<Ext*>(lde->values),deltas,count);
    if(status==cudaSuccess)status=cudaMemcpyAsync(total,lde->values+D*(count-1),sizeof(Ext),cudaMemcpyDeviceToHost,cudaStreamPerThread);
    if(status==cudaSuccess)status=cudaMemcpyAsync(total+D,deltas+count-1,sizeof(Ext),cudaMemcpyDeviceToHost,cudaStreamPerThread);
    scan_done=now();
    if(status==cudaSuccess && run_lde)status=coset_lde(device_id,lde->values,lde->values,height,width,extended_height,plan);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = synced;
    if(profile){const double finished=now();fprintf(stderr,
        "[multi-stark/cuda] lookup phases: height=%zu lookups=%zu slots=%zu args_width=%zu allocate=%.3fs rows=%.3fs scan=%.3fs dft=%.3fs\n",
        height,num_lookups,slots,args_width,allocated-started,rows_done-allocated,
        scan_done-rows_done,finished-scan_done);}
    if(status==cudaSuccess)*output_handle=lde;else destroy_resident_lde(lde);
    cudaFree(work_slab);return static_cast<int>(status);
}

template <typename Ext>
int lookup_lde_begin_partitioned_impl(
    int device_id, void** pending_handle, const size_t* arg_offsets,
    size_t height, size_t num_lookups, size_t args_width,
    size_t group_size, size_t added_bits) {
    constexpr size_t D = ExtOps<Ext>::D;
    if (!pending_handle || !arg_offsets || !height || !num_lookups ||
        !group_size || group_size > 8 || !is_power_of_two(height) ||
        num_lookups > SIZE_MAX - (group_size - 1) ||
        added_bits >= sizeof(size_t) * 8 || height > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *pending_handle = nullptr;
    const size_t slots = (num_lookups + group_size - 1) / group_size;
    const size_t width = D * slots;
    const size_t extended_height = height << added_bits;
    constexpr size_t LOOKUP_ROWS_PER_CHUNK = size_t(1) << 16;
    const size_t scratch_rows = std::min(height, LOOKUP_ROWS_PER_CHUNK);
    if (!product_fits(extended_height, width) ||
        !product_fits(height, slots) ||
        !product_fits(scratch_rows, num_lookups) ||
        !product_fits(scratch_rows, args_width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    auto* pending = new (std::nothrow) PendingLookupLde;
    if (!pending) return static_cast<int>(cudaErrorMemoryAllocation);
    pending->height = height;
    pending->slots = slots;
    pending->extended_height = extended_height;
    pending->num_lookups = num_lookups;
    pending->args_width = args_width;
    pending->group_size = group_size;
    pending->scratch_rows = scratch_rows;
    pending->ext_degree = D;

    const size_t message_count = scratch_rows * num_lookups;
    cudaError_t status = cudaSetDevice(device_id);
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&pending->multiplicities),
                            message_count * sizeof(uint64_t));
    if (status == cudaSuccess && args_width)
        status = cudaMalloc(reinterpret_cast<void**>(&pending->args),
                            scratch_rows * args_width * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&pending->arg_offsets),
                            (num_lookups + 1) * sizeof(size_t));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&pending->deltas),
                            height * slots * sizeof(Ext));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&pending->conjugates),
                            message_count * sizeof(Ext));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&pending->norms),
                            message_count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&pending->norm_inverses),
                            message_count * sizeof(uint64_t));
    if (status == cudaSuccess) status = create_resident_lde(&pending->lde);
    if (status == cudaSuccess) {
        pending->lde->height = extended_height;
        pending->lde->width = width;
        status = cudaMalloc(reinterpret_cast<void**>(&pending->lde->values),
                            extended_height * width * sizeof(uint64_t));
    }
    if (status == cudaSuccess)
        status = cudaMemsetAsync(pending->lde->values, 0,
                                 extended_height * width * sizeof(uint64_t),
                                 cudaStreamPerThread);
    if (status == cudaSuccess)
        status = cudaMemcpy(pending->arg_offsets, arg_offsets,
                            (num_lookups + 1) * sizeof(size_t),
                            cudaMemcpyHostToDevice);
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        *pending_handle = pending;
    } else {
        delete pending;
    }
    return static_cast<int>(status);
}

template <typename Ext>
int lookup_lde_gpu_rows_partitioned_impl(
    int device_id, void* pending_handle, const uint64_t* multiplicities,
    const uint64_t* args, size_t row_start, size_t rows,
    const uint64_t* beta, const uint64_t* gamma, uint64_t ext_w) {
    constexpr size_t D = ExtOps<Ext>::D;
    auto* pending = static_cast<PendingLookupLde*>(pending_handle);
    if (!pending || pending->ext_degree != D || !multiplicities || !rows ||
        !beta || !gamma || (pending->args_width && !args) ||
        rows > pending->scratch_rows || row_start > pending->height ||
        rows > pending->height - row_start) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t messages = rows * pending->num_lookups;
    cudaError_t status = cudaSetDevice(device_id);
    if (status == cudaSuccess)
        status = cudaMemcpy(pending->multiplicities,
                            multiplicities + row_start * pending->num_lookups,
                            messages * sizeof(uint64_t), cudaMemcpyHostToDevice);
    if (status == cudaSuccess && pending->args_width)
        status = cudaMemcpy(pending->args,
                            args + row_start * pending->args_width,
                            rows * pending->args_width * sizeof(uint64_t),
                            cudaMemcpyHostToDevice);
    if (status == cudaSuccess) {
        lookup_messages_t<Ext><<<blocks_for(messages), THREADS>>>(
            reinterpret_cast<Ext*>(pending->conjugates), pending->norms,
            pending->multiplicities, pending->args, pending->arg_offsets, rows,
            pending->num_lookups, pending->args_width, ExtOps<Ext>::load(beta),
            ExtOps<Ext>::load(gamma), ext_w);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess)
        status = batch_inverse_norms(pending->norm_inverses, pending->norms,
                                     messages);
    if (status == cudaSuccess) {
        lookup_group_deltas_batched_t<Ext><<<blocks_for(rows * pending->slots), THREADS>>>(
            reinterpret_cast<Ext*>(pending->deltas) + row_start * pending->slots,
            pending->multiplicities,
            reinterpret_cast<const Ext*>(pending->conjugates),
            pending->norm_inverses, rows, pending->num_lookups,
            pending->group_size);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    return static_cast<int>(status);
}

template <typename Ext>
int lookup_lde_cpu_rows_partitioned_impl(
    int device_id, void* pending_handle, const uint64_t* deltas,
    size_t row_start, size_t rows) {
    constexpr size_t D = ExtOps<Ext>::D;
    auto* pending = static_cast<PendingLookupLde*>(pending_handle);
    if (!pending || pending->ext_degree != D || !deltas || !rows ||
        row_start > pending->height || rows > pending->height - row_start) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status == cudaSuccess)
        status = cudaMemcpy(
            reinterpret_cast<Ext*>(pending->deltas) + row_start * pending->slots,
            deltas, rows * pending->slots * sizeof(Ext),
            cudaMemcpyHostToDevice);
    return static_cast<int>(status);
}

template <typename Ext>
int lookup_lde_finish_partitioned_impl(
    int device_id, void* pending_handle, void** output_handle, uint64_t* total,
    const MultiStarkNttPlan* plan) {
    constexpr size_t D = ExtOps<Ext>::D;
    auto* pending = static_cast<PendingLookupLde*>(pending_handle);
    if (!pending || pending->ext_degree != D || !output_handle || !total ||
        (!plan || !plan->shift_powers)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *output_handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    const size_t count = pending->height * pending->slots;
    if (status == cudaSuccess)
        status = exclusive_scan_ext_t<Ext>(
            reinterpret_cast<Ext*>(pending->lde->values),
            reinterpret_cast<const Ext*>(pending->deltas), count);
    if (status == cudaSuccess)
        status = cudaMemcpy(total, pending->lde->values + D * (count - 1),
                            sizeof(Ext), cudaMemcpyDeviceToHost);
    if (status == cudaSuccess)
        status = cudaMemcpy(
            total + D,
            reinterpret_cast<const Ext*>(pending->deltas) + (count - 1),
            sizeof(Ext), cudaMemcpyDeviceToHost);

    if (status == cudaSuccess)
        status = coset_lde(device_id, pending->lde->values, pending->lde->values,
                           pending->height, pending->lde->width, pending->lde->height, plan);
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) {
        *output_handle = pending->lde;
        pending->lde = nullptr;
    }
    delete pending;
    return static_cast<int>(status);
}

template <typename Ext>
int reduced_add_impl(int device_id,void* reduced,const void* lde_handle,size_t height,
    const uint64_t* inv_denoms,const uint64_t* alpha_powers,const uint64_t* reduced_y,const uint64_t* alpha_offset,uint64_t ext_w){
    constexpr size_t D = ExtOps<Ext>::D;
    if(!reduced||!lde_handle||!inv_denoms||!alpha_powers||!reduced_y||!alpha_offset)return static_cast<int>(cudaErrorInvalidValue);
    auto* r=static_cast<ResidentReducedOpening*>(reduced);auto* l=static_cast<const ResidentLde*>(lde_handle);
    if(r->ext_degree!=D||height!=r->height||height>l->height)return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status=cudaSetDevice(device_id);size_t ib=height*sizeof(Ext),ab=l->width*sizeof(Ext),needed=ib+ab;
    if(status==cudaSuccess&&r->scratch_bytes<needed){if(r->scratch)status=cudaFree(r->scratch);r->scratch=nullptr;if(status==cudaSuccess)status=cudaMalloc(reinterpret_cast<void**>(&r->scratch),needed);if(status==cudaSuccess)r->scratch_bytes=needed;}
    uint8_t* mem=r->scratch;if(status==cudaSuccess)status=cudaMemcpy(mem,inv_denoms,ib,cudaMemcpyHostToDevice);if(status==cudaSuccess)status=cudaMemcpy(mem+ib,alpha_powers,ab,cudaMemcpyHostToDevice);
    if(status==cudaSuccess){accumulate_reduced_opening_t<Ext><<<blocks_for(height),THREADS>>>(reinterpret_cast<Ext*>(r->values),l,reinterpret_cast<Ext*>(mem),reinterpret_cast<Ext*>(mem+ib),height,ExtOps<Ext>::load(reduced_y),ExtOps<Ext>::load(alpha_offset),ext_w);status=cudaGetLastError();}return static_cast<int>(status);
}
} // namespace

extern "C" int multi_stark_cuda_lookup_trace(int device_id,uint64_t* output,uint64_t* total,
    const uint64_t* multiplicities,const uint64_t* args,const size_t* arg_offsets,
    size_t height,size_t num_lookups,size_t args_width,size_t group_size,
    const uint64_t* beta,const uint64_t* gamma,uint64_t ext_w){
    return lookup_trace_impl<Ext2>(device_id,output,total,multiplicities,args,arg_offsets,height,num_lookups,args_width,group_size,beta,gamma,ext_w);
}

extern "C" int multi_stark_cuda_lookup_trace_ext3(int device_id,uint64_t* output,uint64_t* total,
    const uint64_t* multiplicities,const uint64_t* args,const size_t* arg_offsets,
    size_t height,size_t num_lookups,size_t args_width,size_t group_size,
    const uint64_t* beta,const uint64_t* gamma){
    return lookup_trace_impl<Ext3>(device_id,output,total,multiplicities,args,arg_offsets,height,num_lookups,args_width,group_size,beta,gamma,0);
}

extern "C" int multi_stark_cuda_lookup_graph_lde(int device_id,void** output_handle,uint64_t* total,
    const void* nodes,size_t node_count,size_t slot_count,const void* lookups,size_t lookup_count,
    const uint32_t* lookup_args,size_t lookup_arg_count,const void* preprocessed_handle,
    const uint64_t* preprocessed_host,const void* main_handle,size_t group_size,const uint64_t* beta,const uint64_t* gamma,
    uint64_t ext_w,size_t added_bits,const MultiStarkNttPlan* plan){
    return lookup_graph_lde_impl<Ext2>(device_id,output_handle,total,nodes,node_count,slot_count,lookups,lookup_count,lookup_args,lookup_arg_count,preprocessed_handle,preprocessed_host,main_handle,group_size,beta,gamma,ext_w,added_bits,plan);
}

extern "C" int multi_stark_cuda_lookup_graph_lde_ext3(int device_id,void** output_handle,uint64_t* total,
    const void* nodes,size_t node_count,size_t slot_count,const void* lookups,size_t lookup_count,
    const uint32_t* lookup_args,size_t lookup_arg_count,const void* preprocessed_handle,
    const uint64_t* preprocessed_host,const void* main_handle,size_t group_size,const uint64_t* beta,const uint64_t* gamma,
    size_t added_bits,const MultiStarkNttPlan* plan){
    return lookup_graph_lde_impl<Ext3>(device_id,output_handle,total,nodes,node_count,slot_count,lookups,lookup_count,lookup_args,lookup_arg_count,preprocessed_handle,preprocessed_host,main_handle,group_size,beta,gamma,0,added_bits,plan);
}

extern "C" int multi_stark_cuda_lookup_lde(int device_id,void** output_handle,uint64_t* total,
    const uint64_t* multiplicities,const uint64_t* args,const size_t* arg_offsets,
    size_t height,size_t num_lookups,size_t args_width,size_t group_size,
    const uint64_t* beta,const uint64_t* gamma,uint64_t ext_w,size_t added_bits,
    const MultiStarkNttPlan* plan){
    return lookup_lde_impl<Ext2>(device_id,output_handle,total,multiplicities,args,arg_offsets,height,num_lookups,args_width,group_size,beta,gamma,ext_w,added_bits,plan);
}

extern "C" int multi_stark_cuda_lookup_lde_ext3(int device_id,void** output_handle,uint64_t* total,
    const uint64_t* multiplicities,const uint64_t* args,const size_t* arg_offsets,
    size_t height,size_t num_lookups,size_t args_width,size_t group_size,
    const uint64_t* beta,const uint64_t* gamma,size_t added_bits,
    const MultiStarkNttPlan* plan){
    return lookup_lde_impl<Ext3>(device_id,output_handle,total,multiplicities,args,arg_offsets,height,num_lookups,args_width,group_size,beta,gamma,0,added_bits,plan);
}

extern "C" int multi_stark_cuda_lookup_lde_begin_partitioned(
    int device_id, void** pending_handle, const size_t* arg_offsets,
    size_t height, size_t num_lookups, size_t args_width,
    size_t group_size, size_t added_bits) {
    return lookup_lde_begin_partitioned_impl<Ext2>(
        device_id, pending_handle, arg_offsets, height, num_lookups,
        args_width, group_size, added_bits);
}

extern "C" int multi_stark_cuda_lookup_lde_begin_partitioned_ext3(
    int device_id, void** pending_handle, const size_t* arg_offsets,
    size_t height, size_t num_lookups, size_t args_width,
    size_t group_size, size_t added_bits) {
    return lookup_lde_begin_partitioned_impl<Ext3>(
        device_id, pending_handle, arg_offsets, height, num_lookups,
        args_width, group_size, added_bits);
}

extern "C" int multi_stark_cuda_lookup_lde_gpu_rows_partitioned(
    int device_id, void* pending_handle, const uint64_t* multiplicities,
    const uint64_t* args, size_t row_start, size_t rows,
    const uint64_t* beta, const uint64_t* gamma, uint64_t ext_w) {
    return lookup_lde_gpu_rows_partitioned_impl<Ext2>(
        device_id, pending_handle, multiplicities, args, row_start, rows,
        beta, gamma, ext_w);
}

extern "C" int multi_stark_cuda_lookup_lde_gpu_rows_partitioned_ext3(
    int device_id, void* pending_handle, const uint64_t* multiplicities,
    const uint64_t* args, size_t row_start, size_t rows,
    const uint64_t* beta, const uint64_t* gamma) {
    return lookup_lde_gpu_rows_partitioned_impl<Ext3>(
        device_id, pending_handle, multiplicities, args, row_start, rows,
        beta, gamma, 0);
}

extern "C" int multi_stark_cuda_lookup_lde_cpu_rows_partitioned(
    int device_id, void* pending_handle, const uint64_t* deltas,
    size_t row_start, size_t rows) {
    return lookup_lde_cpu_rows_partitioned_impl<Ext2>(
        device_id, pending_handle, deltas, row_start, rows);
}

extern "C" int multi_stark_cuda_lookup_lde_cpu_rows_partitioned_ext3(
    int device_id, void* pending_handle, const uint64_t* deltas,
    size_t row_start, size_t rows) {
    return lookup_lde_cpu_rows_partitioned_impl<Ext3>(
        device_id, pending_handle, deltas, row_start, rows);
}

extern "C" int multi_stark_cuda_lookup_lde_finish_partitioned(
    int device_id, void* pending_handle, void** output_handle, uint64_t* total,
    const MultiStarkNttPlan* plan) {
    return lookup_lde_finish_partitioned_impl<Ext2>(
        device_id, pending_handle, output_handle, total, plan);
}

extern "C" int multi_stark_cuda_lookup_lde_finish_partitioned_ext3(
    int device_id, void* pending_handle, void** output_handle, uint64_t* total,
    const MultiStarkNttPlan* plan) {
    return lookup_lde_finish_partitioned_impl<Ext3>(
        device_id, pending_handle, output_handle, total, plan);
}

extern "C" int multi_stark_cuda_lookup_lde_cancel_partitioned(
    int device_id, void* pending_handle) {
    const cudaError_t status = cudaSetDevice(device_id);
    if (status == cudaSuccess) delete static_cast<PendingLookupLde*>(pending_handle);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_reduced_add(int device_id,void* reduced,const void* lde_handle,size_t height,
    const uint64_t* inv_denoms,const uint64_t* alpha_powers,const uint64_t* reduced_y,const uint64_t* alpha_offset,uint64_t ext_w){
    return reduced_add_impl<Ext2>(device_id,reduced,lde_handle,height,inv_denoms,alpha_powers,reduced_y,alpha_offset,ext_w);
}

extern "C" int multi_stark_cuda_reduced_add_ext3(int device_id,void* reduced,const void* lde_handle,size_t height,
    const uint64_t* inv_denoms,const uint64_t* alpha_powers,const uint64_t* reduced_y,const uint64_t* alpha_offset){
    return reduced_add_impl<Ext3>(device_id,reduced,lde_handle,height,inv_denoms,alpha_powers,reduced_y,alpha_offset,0);
}

extern "C" int multi_stark_cuda_reduced_copy(int device_id,const void* handle,uint64_t* output){
    if(!handle||!output)return static_cast<int>(cudaErrorInvalidValue);
    auto* r=static_cast<const ResidentReducedOpening*>(handle);
    cudaError_t status=cudaSetDevice(device_id);
    if(status==cudaSuccess)status=cudaMemcpy(output,r->values,r->height*r->ext_degree*sizeof(uint64_t),cudaMemcpyDeviceToHost);
    return static_cast<int>(status);
}
extern "C" int multi_stark_cuda_reduced_destroy(int device_id,void* handle){cudaError_t status=cudaSetDevice(device_id);if(status==cudaSuccess)delete static_cast<ResidentReducedOpening*>(handle);return static_cast<int>(status);}

extern "C" int multi_stark_cuda_ext3_ops(
    int device_id, uint64_t* sums, uint64_t* differences, uint64_t* products,
    uint64_t* inverses, const uint64_t* left, const uint64_t* right,
    size_t len) {
    if (sums == nullptr || differences == nullptr || products == nullptr ||
        inverses == nullptr || left == nullptr || right == nullptr || len == 0 ||
        !product_fits(len, static_cast<size_t>(3))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const size_t words = len * 3;
    DeviceBuffer device_left, device_right, device_sums, device_differences,
        device_products, device_inverses;
    status = copy_to_device(device_left, left, words);
    if (status == cudaSuccess) status = copy_to_device(device_right, right, words);
    if (status == cudaSuccess) status = device_sums.allocate(words);
    if (status == cudaSuccess) status = device_differences.allocate(words);
    if (status == cudaSuccess) status = device_products.allocate(words);
    if (status == cudaSuccess) status = device_inverses.allocate(words);
    if (status == cudaSuccess) {
        ext3_ops_kernel<<<blocks_for(len), THREADS>>>(
            reinterpret_cast<Ext3*>(device_sums.get()),
            reinterpret_cast<Ext3*>(device_differences.get()),
            reinterpret_cast<Ext3*>(device_products.get()),
            reinterpret_cast<Ext3*>(device_inverses.get()),
            reinterpret_cast<const Ext3*>(device_left.get()),
            reinterpret_cast<const Ext3*>(device_right.get()), len);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) status = copy_to_host(sums, device_sums, words);
    if (status == cudaSuccess) status = copy_to_host(differences, device_differences, words);
    if (status == cudaSuccess) status = copy_to_host(products, device_products, words);
    if (status == cudaSuccess) status = copy_to_host(inverses, device_inverses, words);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_lde_destroy(int device_id, void* handle) {
    if (handle == nullptr) {
        return static_cast<int>(cudaSuccess);
    }
    const cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    return static_cast<int>(destroy_resident_lde(static_cast<ResidentLde*>(handle)));
}

extern "C" int multi_stark_cuda_lde_inspect(const void* handle,
                                            const uint64_t** values_out,
                                            size_t* height_out,
                                            size_t* width_out) {
    if (handle == nullptr || values_out == nullptr || height_out == nullptr ||
        width_out == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const auto* lde = static_cast<const ResidentLde*>(handle);
    *values_out = lde->values;
    *height_out = lde->height;
    *width_out = lde->width;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_lde_inspect_layout(const void* handle,
                                                   const uint64_t** values_out,
                                                   size_t* height_out,
                                                   size_t* width_out,
                                                   size_t* col_stride_out) {
    if (handle == nullptr || values_out == nullptr || height_out == nullptr ||
        width_out == nullptr || col_stride_out == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const auto* lde = static_cast<const ResidentLde*>(handle);
    *values_out = lde->values;
    *height_out = lde->height;
    *width_out = lde->width;
    *col_stride_out = lde->col_stride;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_lde_inspect_trace(
    const void* handle, const uint64_t** trace_values_out,
    size_t* trace_height_out, size_t* width_out) {
    if (handle == nullptr || trace_values_out == nullptr ||
        trace_height_out == nullptr || width_out == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const auto* lde = static_cast<const ResidentLde*>(handle);
    *trace_values_out = lde->trace_values;
    *trace_height_out = lde->trace_height;
    *width_out = lde->width;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_lde_inspect_trace_layout(
    const void* handle, const uint64_t** trace_values_out,
    size_t* trace_height_out, size_t* width_out, size_t* trace_col_stride_out) {
    if (handle == nullptr || trace_values_out == nullptr ||
        trace_height_out == nullptr || width_out == nullptr ||
        trace_col_stride_out == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const auto* lde = static_cast<const ResidentLde*>(handle);
    *trace_values_out = lde->trace_values;
    *trace_height_out = lde->trace_height;
    *width_out = lde->width;
    *trace_col_stride_out = lde->trace_col_stride;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_lde_wrap_device_buffer(int device_id,
                                                       void** handle_out,
                                                       uint64_t* values,
                                                       size_t height,
                                                       size_t width) {
    if (handle_out == nullptr || values == nullptr || height == 0 ||
        width == 0 || !product_fits(height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle_out = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    ResidentLde* lde = nullptr;
    if (status == cudaSuccess) {
        status = create_resident_lde(&lde);
    }
    if (status == cudaSuccess) {
        lde->values = values;
        lde->height = height;
        lde->width = width;
        *handle_out = lde;
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_lde_wrap_device_buffer_with_trace(
    int device_id, void** handle_out, uint64_t* values, size_t height,
    size_t width, uint64_t* trace_values, size_t trace_height) {
    if (handle_out == nullptr || values == nullptr || height == 0 ||
        width == 0 || !product_fits(height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle_out = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    ResidentLde* lde = nullptr;
    if (status == cudaSuccess) {
        status = create_resident_lde(&lde);
    }
    if (status == cudaSuccess) {
        lde->values = values;
        lde->height = height;
        lde->width = width;
        lde->trace_values = trace_values;
        lde->trace_height = trace_values != nullptr ? trace_height : 0;
        *handle_out = lde;
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_lde_release_trace(int device_id,void* handle){
    if(!handle)return static_cast<int>(cudaSuccess);cudaError_t status=cudaSetDevice(device_id);
    auto* lde=static_cast<ResidentLde*>(handle);if(status==cudaSuccess&&lde->trace_values){status=cudaFree(lde->trace_values);lde->trace_values=nullptr;}
    if(status==cudaSuccess&&lde->host_trace_registered){status=cudaHostUnregister(const_cast<uint64_t*>(lde->host_trace_values));lde->host_trace_registered=false;}
    if(status==cudaSuccess){lde->host_trace_values=nullptr;if(!lde->trace_writer)lde->trace_height=0;}
    return static_cast<int>(status);
}

// Detaches ownership of `lde->trace_values` without freeing or copying it.
extern "C" int multi_stark_cuda_lde_take_trace(int device_id, void* handle, uint64_t** trace_out) {
    if (trace_out == nullptr) return static_cast<int>(cudaErrorInvalidValue);
    *trace_out = nullptr;
    if (handle == nullptr) return static_cast<int>(cudaSuccess);
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    auto* lde = static_cast<ResidentLde*>(handle);
    *trace_out = lde->trace_values;
    lde->trace_values = nullptr;
    if (!lde->trace_writer) lde->trace_height = 0;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_free_device_ptr(int device_id, uint64_t* ptr) {
    if (ptr == nullptr) return static_cast<int>(cudaSuccess);
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    return static_cast<int>(cudaFree(ptr));
}

extern "C" int multi_stark_cuda_lde_release_values(int device_id, void* handle) {
    if (!handle) return static_cast<int>(cudaSuccess);
    cudaError_t status = cudaSetDevice(device_id);
    auto* lde = static_cast<ResidentLde*>(handle);
    bool release_queued = false;
    if (status == cudaSuccess && lde->values) {
        // Async allocations must return through cudaFreeAsync: legacy
        // cudaFree can leave the pool's used-byte counter charged even after
        // device synchronization, preventing admission from seeing capacity.
        status = stream_free(lde->values);
        if (status == cudaSuccess) {
            lde->values = nullptr;
            release_queued = true;
        }
    }
    if (status == cudaSuccess && lde->interpolation_scratch) {
        status = stream_free(lde->interpolation_scratch);
        if (status == cudaSuccess) {
            lde->interpolation_scratch = nullptr;
            lde->interpolation_scratch_bytes = 0;
            release_queued = true;
        }
    }
    if (status == cudaSuccess && lde->trace_values) {
        status = stream_free(lde->trace_values);
        if (status == cudaSuccess) {
            lde->trace_values = nullptr;
            release_queued = true;
        }
    }
    if (release_queued) {
        // Admission and replacement uploads can run on another Rayon stream.
        // Observe every queued release before exposing its bytes as reusable.
        const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
        if (status == cudaSuccess) status = synced;
    }
    if (status == cudaSuccess && lde->host_trace_registered) {
        status = cudaHostUnregister(const_cast<uint64_t*>(lde->host_trace_values));
        lde->host_trace_registered = false;
    }
    if (status == cudaSuccess) {
        lde->host_trace_values = nullptr;
        if (!lde->trace_writer) lde->trace_height = 0;
    }
    return static_cast<int>(status);
}

// A handle with no LDE values, describing an LDE of `lde_height` rows and
// `width` columns, for kernels that read only the trace attached to it.
extern "C" int multi_stark_cuda_lde_create_trace_view(
    int device_id, void** handle, size_t lde_height, size_t width) {
    if (!handle || lde_height == 0 || width == 0) return static_cast<int>(cudaErrorInvalidValue);
    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    ResidentLde* lde = nullptr;
    if (status == cudaSuccess) status = create_resident_lde(&lde);
    if (status == cudaSuccess) {
        lde->height = lde_height;
        lde->width = width;
        *handle = lde;
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_lde_attach_trace(
    int device_id, void* handle, const uint64_t* trace, size_t height,
    size_t width) {
    if (!handle || !trace || height == 0 || width == 0 ||
        !product_fits(height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    auto* lde = static_cast<ResidentLde*>(handle);
    if (status != cudaSuccess || lde->width != width) {
        return status == cudaSuccess ? static_cast<int>(cudaErrorInvalidValue)
                                     : static_cast<int>(status);
    }
    if (lde->trace_values != nullptr) return static_cast<int>(cudaSuccess);
    if (status == cudaSuccess) {
        lde->host_trace_values = trace;
        lde->trace_height = height;
        const size_t bytes=height*width*sizeof(uint64_t);
        if(bytes>=(size_t(8)<<20)){
            const cudaError_t registration=cudaHostRegister(
                const_cast<uint64_t*>(trace),bytes,cudaHostRegisterDefault);
            if(registration==cudaSuccess)lde->host_trace_registered=true;
            else cudaGetLastError();
        }
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_goldilocks_ops(
    int device_id, uint64_t* sums, uint64_t* differences, uint64_t* products,
    uint64_t* inverses, const uint64_t* left, const uint64_t* right,
    size_t len) {
    if (sums == nullptr || differences == nullptr || products == nullptr ||
        inverses == nullptr || left == nullptr || right == nullptr || len == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    DeviceBuffer device_left;
    DeviceBuffer device_right;
    DeviceBuffer device_sums;
    DeviceBuffer device_differences;
    DeviceBuffer device_products;
    DeviceBuffer device_inverses;
    status = copy_to_device(device_left, left, len);
    if (status == cudaSuccess) {
        status = copy_to_device(device_right, right, len);
    }
    if (status == cudaSuccess) {
        status = device_sums.allocate(len);
    }
    if (status == cudaSuccess) {
        status = device_differences.allocate(len);
    }
    if (status == cudaSuccess) {
        status = device_products.allocate(len);
    }
    if (status == cudaSuccess) {
        status = device_inverses.allocate(len);
    }
    if (status == cudaSuccess) {
        goldilocks_ops_kernel<<<blocks_for(len), THREADS>>>(
            device_sums.get(), device_differences.get(), device_products.get(),
            device_inverses.get(), device_left.get(), device_right.get(), len);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) {
        status = copy_to_host(sums, device_sums, len);
    }
    if (status == cudaSuccess) {
        status = copy_to_host(differences, device_differences, len);
    }
    if (status == cudaSuccess) {
        status = copy_to_host(products, device_products, len);
    }
    if (status == cudaSuccess) {
        status = copy_to_host(inverses, device_inverses, len);
    }
    return static_cast<int>(status);
}

namespace {
int blake3_hash_rows_impl(
    int device_id, uint8_t* digests, const uint8_t* messages,
    size_t message_bytes, size_t message_count, Blake3DomainMode domain) {
    if (digests == nullptr || messages == nullptr || message_count == 0 ||
        message_bytes == 0 || message_bytes > MAX_DEVICE_LEAF_ROW_BYTES ||
        !product_fits(message_bytes, message_count) ||
        !product_fits(static_cast<size_t>(32), message_count)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    const size_t input_bytes = message_bytes * message_count;
    const size_t output_bytes = 32 * message_count;
    DeviceBuffer device_messages;
    DeviceBuffer device_digests;
    status = device_messages.allocate((input_bytes + 7) / 8);
    if (status == cudaSuccess) {
        status = device_digests.allocate((output_bytes + 7) / 8);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(device_messages.get(), messages, input_bytes,
                            cudaMemcpyHostToDevice);
    }
    if (status == cudaSuccess) {
        status = launch_blake3_rows(
            reinterpret_cast<uint8_t*>(device_digests.get()),
            reinterpret_cast<const uint8_t*>(device_messages.get()),
            message_bytes, message_count, domain);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(digests, device_digests.get(), output_bytes,
                            cudaMemcpyDeviceToHost);
    }
    return static_cast<int>(status);
}
} // namespace

extern "C" int multi_stark_cuda_blake3_hash_rows(
    int device_id, uint8_t* digests, const uint8_t* messages,
    size_t message_bytes, size_t message_count) {
    return blake3_hash_rows_impl(device_id, digests, messages, message_bytes,
                                 message_count, Blake3DomainMode::Plain);
}

extern "C" int multi_stark_cuda_blake3_hash_rows_v6(
    int device_id, uint8_t* digests, const uint8_t* messages,
    size_t message_bytes, size_t message_count) {
    return blake3_hash_rows_impl(device_id, digests, messages, message_bytes,
                                 message_count, Blake3DomainMode::V6);
}

extern "C" int multi_stark_cuda_blake3_merkle_root(
    int device_id, uint8_t* root, const uint8_t* rows, size_t row_bytes,
    size_t row_count) {
    if (root == nullptr || rows == nullptr || row_bytes == 0 ||
        row_bytes > MAX_DEVICE_LEAF_ROW_BYTES || !is_power_of_two(row_count) ||
        !product_fits(row_bytes, row_count)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    const size_t input_bytes = row_bytes * row_count;
    DeviceBuffer device_rows;
    DeviceBuffer layer_a;
    DeviceBuffer layer_b;
    status = device_rows.allocate((input_bytes + 7) / 8);
    if (status == cudaSuccess) {
        status = layer_a.allocate(4 * row_count);
    }
    if (status == cudaSuccess && row_count > 1) {
        status = layer_b.allocate(4 * (row_count / 2));
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(device_rows.get(), rows, input_bytes,
                            cudaMemcpyHostToDevice);
    }
    if (status == cudaSuccess) {
        status = launch_blake3_rows(
            reinterpret_cast<uint8_t*>(layer_a.get()),
            reinterpret_cast<const uint8_t*>(device_rows.get()), row_bytes,
            row_count);
    }

    size_t count = row_count;
    uint8_t* current = reinterpret_cast<uint8_t*>(layer_a.get());
    uint8_t* next = reinterpret_cast<uint8_t*>(layer_b.get());
    while (status == cudaSuccess && count > 1) {
        status = launch_blake3_digest_pairs(next, current, current, count / 2,
                                            true);
        count /= 2;
        uint8_t* swap = current;
        current = next;
        next = swap;
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(root, current, 32, cudaMemcpyDeviceToHost);
    }
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_merkle_create(
    int device_id, void** handle, uint8_t* root, const uint8_t* rows,
    size_t row_bytes, size_t row_count) {
    if (handle == nullptr || root == nullptr || rows == nullptr ||
        row_bytes == 0 || row_bytes > MAX_DEVICE_LEAF_ROW_BYTES ||
        !is_power_of_two(row_count) || !product_fits(row_bytes, row_count) ||
        row_count > SIZE_MAX / 64) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    ResidentMerkleTree* tree = new (std::nothrow) ResidentMerkleTree;
    if (tree == nullptr) {
        return static_cast<int>(cudaErrorMemoryAllocation);
    }
    tree->row_bytes = row_bytes;
    tree->row_count = row_count;
    const size_t rows_bytes = row_bytes * row_count;
    status = cudaMalloc(reinterpret_cast<void**>(&tree->rows), rows_bytes);
    if (status == cudaSuccess) {
        // A full binary tree has fewer than 2*n digests. Keeping all layers in
        // one allocation makes the prover-data handle compact and openings
        // independent of host-side allocation lifetimes.
        status = cudaMalloc(reinterpret_cast<void**>(&tree->digests),
                            64 * row_count);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(tree->rows, rows, rows_bytes,
                            cudaMemcpyHostToDevice);
    }
    if (status == cudaSuccess) {
        status = launch_blake3_rows(tree->digests, tree->rows, row_bytes,
                                    row_count);
    }

    size_t count = row_count;
    size_t offset = 0;
    while (status == cudaSuccess && count > 1) {
        uint8_t* current = tree->digests + offset;
        offset += count * 32;
        status = launch_blake3_digest_pairs(tree->digests + offset, current,
                                            current, count / 2, true);
        count /= 2;
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(root, tree->digests + offset, 32,
                            cudaMemcpyDeviceToHost);
    }
    if (status != cudaSuccess) {
        delete tree;
        return static_cast<int>(status);
    }
    *handle = tree;
    return static_cast<int>(cudaSuccess);
}

__global__ void gather_merkle_siblings(uint8_t* output,const uint8_t* digests,
    size_t row_count,size_t index,size_t levels){
    const size_t byte=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;
    if(byte>=levels*32)return;const size_t level=byte/32,within=byte%32;
    const size_t count=row_count>>level;
    const size_t offset=(2*row_count-2*count)*32;
    const size_t sibling=(index>>level)^1U;
    output[byte]=digests[offset+sibling*32+within];
}

__global__ void gather_merkle_siblings_batch(uint8_t* output,const uint8_t* digests,
    size_t row_count,const uint64_t* indices,size_t query_count,size_t levels){
    const size_t byte=static_cast<size_t>(blockIdx.x)*blockDim.x+threadIdx.x;
    const size_t path_bytes=levels*32;if(byte>=query_count*path_bytes)return;
    const size_t query=byte/path_bytes,path_byte=byte-query*path_bytes;
    const size_t level=path_byte/32,within=path_byte%32,count=row_count>>level;
    const size_t offset=(2*row_count-2*count)*32;
    const size_t sibling=(static_cast<size_t>(indices[query])>>level)^1U;
    output[byte]=digests[offset+sibling*32+within];
}

cudaError_t copy_merkle_siblings(uint8_t* output,const uint8_t* digests,
    size_t row_count,size_t index){
    const size_t levels=strict_log2(row_count),bytes=levels*32;
    if(levels==0)return cudaSuccess;
    uint8_t* gathered=nullptr;cudaError_t status=cudaMalloc(
        reinterpret_cast<void**>(&gathered),bytes);
    if(status==cudaSuccess){gather_merkle_siblings<<<blocks_for(bytes),THREADS>>>(
        gathered,digests,row_count,index,levels);status=cudaGetLastError();}
    if(status==cudaSuccess)status=cudaMemcpy(output,gathered,bytes,cudaMemcpyDeviceToHost);
    if(gathered)cudaFree(gathered);return status;
}

cudaError_t copy_merkle_siblings_batch(uint8_t* output,const uint8_t* digests,
    size_t row_count,const uint64_t* indices,size_t query_count){
    const size_t levels=strict_log2(row_count),bytes=query_count*levels*32;
    if (levels == 0 || query_count == 0) return cudaSuccess;
    const size_t idx_bytes = query_count * sizeof(uint64_t);
    const size_t o_gath = (idx_bytes + 63) & ~size_t(63);
    uint8_t* slab = nullptr;
    uint64_t* device_indices = nullptr;
    uint8_t* gathered = nullptr;
    cudaError_t status = cudaMalloc(reinterpret_cast<void**>(&slab), o_gath + bytes);
    if (status == cudaSuccess) {
        device_indices = reinterpret_cast<uint64_t*>(slab);
        gathered = slab + o_gath;
    }
    if (status == cudaSuccess) status = cudaMemcpyAsync(device_indices, indices, idx_bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) {
        gather_merkle_siblings_batch<<<blocks_for(bytes), THREADS, 0, cudaStreamPerThread>>>(
            gathered, digests, row_count, device_indices, query_count, levels);
        status = cudaGetLastError();
    }
    if (status == cudaSuccess) status = cudaMemcpy(output, gathered, bytes, cudaMemcpyDeviceToHost);
    else (void)cudaStreamSynchronize(cudaStreamPerThread);
    cudaFree(slab);
    return status;
}

extern "C" int multi_stark_cuda_merkle_open(
    int device_id, const void* handle, size_t index, uint8_t* row,
    uint8_t* siblings) {
    if (handle == nullptr || row == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const ResidentMerkleTree* tree =
        static_cast<const ResidentMerkleTree*>(handle);
    if (index >= tree->row_count || (tree->row_count > 1 && siblings == nullptr)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    status = cudaMemcpy(row, tree->rows + index * tree->row_bytes,
                        tree->row_bytes, cudaMemcpyDeviceToHost);
    if(status==cudaSuccess)status=copy_merkle_siblings(
        siblings,tree->digests,tree->row_count,index);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_merkle_destroy(int device_id, void* handle) {
    if (handle == nullptr) {
        return static_cast<int>(cudaSuccess);
    }
    const cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    delete static_cast<ResidentMerkleTree*>(handle);
    return static_cast<int>(cudaGetLastError());
}

extern "C" int multi_stark_cuda_mixed_merkle_create(
    int device_id, void** handle, uint8_t* root,
    const uint8_t* const* level_rows, const size_t* level_row_bytes,
    const size_t* level_heights, size_t level_count) {
    if (handle == nullptr || root == nullptr || level_rows == nullptr ||
        level_row_bytes == nullptr || level_heights == nullptr ||
        level_count == 0 || !is_power_of_two(level_heights[0])) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t level = 0; level < level_count; ++level) {
        if (level_rows[level] == nullptr || level_row_bytes[level] == 0 ||
            level_row_bytes[level] > MAX_DEVICE_LEAF_ROW_BYTES ||
            !is_power_of_two(level_heights[level]) ||
            (level > 0 && level_heights[level] >= level_heights[level - 1]) ||
            !product_fits(level_row_bytes[level], level_heights[level])) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    ResidentMixedMerkleTree* tree =
        new (std::nothrow) ResidentMixedMerkleTree;
    if (tree == nullptr) {
        return static_cast<int>(cudaErrorMemoryAllocation);
    }
    tree->row_count = level_heights[0];
    status = cudaMalloc(reinterpret_cast<void**>(&tree->digests),
                        64 * tree->row_count);

    DeviceBuffer device_rows;
    DeviceBuffer injected_digests;
    const size_t first_bytes = level_row_bytes[0] * level_heights[0];
    if (status == cudaSuccess) {
        status = device_rows.allocate((first_bytes + 7) / 8);
    }
    if (status == cudaSuccess) {
        status = injected_digests.allocate(4 * tree->row_count);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(device_rows.get(), level_rows[0], first_bytes,
                            cudaMemcpyHostToDevice);
    }
    if (status == cudaSuccess) {
        status = launch_blake3_rows(
            tree->digests,
            reinterpret_cast<const uint8_t*>(device_rows.get()),
            level_row_bytes[0], level_heights[0]);
    }

    size_t group = 1;
    size_t count = tree->row_count;
    size_t offset = 0;
    while (status == cudaSuccess && count > 1) {
        uint8_t* current = tree->digests + offset;
        offset += count * 32;
        count /= 2;
        uint8_t* next = tree->digests + offset;
        status = launch_blake3_digest_pairs(next, current, current, count,
                                            true);

        if (status == cudaSuccess && group < level_count &&
            level_heights[group] == count) {
            const size_t bytes = level_row_bytes[group] * count;
            DeviceBuffer injected_rows;
            status = injected_rows.allocate((bytes + 7) / 8);
            if (status == cudaSuccess) {
                status = cudaMemcpy(injected_rows.get(), level_rows[group],
                                    bytes, cudaMemcpyHostToDevice);
            }
            if (status == cudaSuccess) {
                status = launch_blake3_rows(
                    reinterpret_cast<uint8_t*>(injected_digests.get()),
                    reinterpret_cast<const uint8_t*>(injected_rows.get()),
                    level_row_bytes[group], count);
            }
            if (status == cudaSuccess) {
                status = launch_blake3_digest_pairs(
                    next, next,
                    reinterpret_cast<const uint8_t*>(injected_digests.get()),
                    count, false);
            }
            ++group;
        }
    }
    if (status == cudaSuccess && group != level_count) {
        status = cudaErrorInvalidValue;
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(root, tree->digests + offset, 32,
                            cudaMemcpyDeviceToHost);
    }
    if (status != cudaSuccess) {
        delete tree;
        return static_cast<int>(status);
    }
    *handle = tree;
    return static_cast<int>(cudaSuccess);
}

extern "C" int multi_stark_cuda_mixed_merkle_open(
    int device_id, const void* handle, size_t index, uint8_t* siblings) {
    if (handle == nullptr || siblings == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const ResidentMixedMerkleTree* tree =
        static_cast<const ResidentMixedMerkleTree*>(handle);
    if (index >= tree->row_count) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    status=copy_merkle_siblings(siblings,tree->digests,tree->row_count,index);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_mixed_merkle_open_batch(
    int device_id, const void* handle, const uint64_t* indices,
    size_t query_count, uint8_t* siblings) {
    if(handle==nullptr||indices==nullptr||query_count==0||siblings==nullptr)return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status=cudaSetDevice(device_id);if(status!=cudaSuccess)return static_cast<int>(status);
    const ResidentMixedMerkleTree* tree=static_cast<const ResidentMixedMerkleTree*>(handle);
    for(size_t q=0;q<query_count;++q)if(indices[q]>=tree->row_count)return static_cast<int>(cudaErrorInvalidValue);
    return static_cast<int>(copy_merkle_siblings_batch(siblings,tree->digests,tree->row_count,indices,query_count));
}

extern "C" int multi_stark_cuda_mixed_merkle_copy_upper(
    int device_id, const void* handle, size_t drop_levels, uint8_t* dst,
    size_t dst_digest_count) {
    if (handle == nullptr || dst == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const ResidentMixedMerkleTree* tree =
        static_cast<const ResidentMixedMerkleTree*>(handle);
    if (tree->row_count == 0 || !is_power_of_two(tree->row_count)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    size_t levels = 0;
    for (size_t h = tree->row_count; h > 1; h >>= 1) {
        ++levels;
    }
    if (drop_levels > levels) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t base_count = tree->row_count >> drop_levels;
    const size_t expected_digests = 2 * base_count - 1;
    if (dst_digest_count != expected_digests) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t skipped_digests = 2 * tree->row_count - 2 * base_count;
    return static_cast<int>(cudaMemcpy(
        dst, tree->digests + skipped_digests * 32, expected_digests * 32,
        cudaMemcpyDeviceToHost));
}

extern "C" int multi_stark_cuda_mixed_merkle_destroy(int device_id,
                                                       void* handle) {
    if (handle == nullptr) {
        return static_cast<int>(cudaSuccess);
    }
    const cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    delete static_cast<ResidentMixedMerkleTree*>(handle);
    return static_cast<int>(cudaGetLastError());
}

namespace {
int mixed_merkle_create_hybrid_impl(
    int device_id, void** handle, uint8_t* root,
    const void* const* lde_handles, const uint64_t* const* host_values,
    const size_t* widths, const size_t* heights, size_t matrix_count,
    const uint8_t* const* host_digest_groups,
    const size_t* host_digest_heights, size_t host_digest_group_count,
    Blake3DomainMode domain, const uint8_t* salt_seed = nullptr) {
    if (handle == nullptr || root == nullptr ||
        matrix_count == 0 || lde_handles == nullptr || host_values == nullptr ||
        widths == nullptr || heights == nullptr ||
        (host_digest_group_count != 0 &&
         (host_digest_groups == nullptr || host_digest_heights == nullptr)) ||
        (domain == Blake3DomainMode::V6Zk && salt_seed == nullptr)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    size_t max_height = 0;
    for (size_t index = 0; index < matrix_count; ++index) {
        const ResidentLde* lde =
            static_cast<const ResidentLde*>(lde_handles[index]);
        bool prehashed = false;
        for (size_t group = 0; group < host_digest_group_count; ++group) {
            prehashed = prehashed || host_digest_heights[group] == heights[index];
        }
        if ((lde != nullptr && host_values[index] != nullptr) ||
            (lde == nullptr && host_values[index] == nullptr && !prehashed) ||
            !is_power_of_two(heights[index]) || widths[index] == 0 ||
            !product_fits(heights[index], widths[index]) ||
            (lde != nullptr &&
             (lde->height != heights[index] || lde->width != widths[index]))) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        if (heights[index] > max_height) {
            max_height = heights[index];
        }
    }
    for (size_t group = 0; group < host_digest_group_count; ++group) {
        if (host_digest_groups[group] == nullptr ||
            !is_power_of_two(host_digest_heights[group])) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        for (size_t previous = 0; previous < group; ++previous) {
            if (host_digest_heights[previous] == host_digest_heights[group]) {
                return static_cast<int>(cudaErrorInvalidValue);
            }
        }
        bool found_height = false;
        for (size_t index = 0; index < matrix_count; ++index) {
            found_height = found_height ||
                           heights[index] == host_digest_heights[group];
        }
        if (!found_height) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
    }
    if (max_height > SIZE_MAX / 64) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    ResidentMixedMerkleTree* tree =
        new (std::nothrow) ResidentMixedMerkleTree;
    if (tree == nullptr) {
        return static_cast<int>(cudaErrorMemoryAllocation);
    }
    tree->row_count = max_height;
    status = cudaMalloc(reinterpret_cast<void**>(&tree->digests),
                        64 * max_height);
    size_t max_injected_height = 0;
    for (size_t index = 0; index < matrix_count; ++index) {
        if (heights[index] < max_height && heights[index] > max_injected_height) {
            max_injected_height = heights[index];
        }
    }
    for (size_t group = 0; group < host_digest_group_count; ++group) {
        const size_t height = host_digest_heights[group];
        if (height < max_height && height > max_injected_height) {
            max_injected_height = height;
        }
    }
    DeviceBuffer injected_digests;
    if (status == cudaSuccess && max_injected_height != 0) {
        status = injected_digests.allocate(4 * max_injected_height);
    }
    const auto hash_group = [&](uint8_t* output, size_t height) {
        for (size_t group = 0; group < host_digest_group_count; ++group) {
            if (host_digest_heights[group] == height) {
                return cudaMemcpy(output, host_digest_groups[group], height * 32,
                                  cudaMemcpyHostToDevice);
            }
        }
        return hash_partitioned_lde_group(output, lde_handles, host_values,
                                          widths, heights, matrix_count, height,
                                          domain, salt_seed);
    };
    if (status == cudaSuccess) {
        status = hash_group(tree->digests, max_height);
    }

    size_t count = max_height;
    size_t offset = 0;
    while (status == cudaSuccess && count > 1) {
        uint8_t* current = tree->digests + offset;
        offset += count * 32;
        count /= 2;
        uint8_t* next = tree->digests + offset;
        status = launch_blake3_digest_pairs(next, current, current, count,
                                            true, domain);

        bool inject = false;
        for (size_t index = 0; index < matrix_count; ++index) {
            inject = inject || heights[index] == count;
        }
        if (status == cudaSuccess && inject) {
            status = hash_group(
                reinterpret_cast<uint8_t*>(injected_digests.get()), count);
        }
        if (status == cudaSuccess && inject) {
            status = launch_blake3_digest_pairs(
                next, next,
                reinterpret_cast<const uint8_t*>(injected_digests.get()),
                count, false, domain);
        }
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(root, tree->digests + offset, 32,
                            cudaMemcpyDeviceToHost);
    }
    if (status != cudaSuccess) {
        delete tree;
        return static_cast<int>(status);
    }
    *handle = tree;
    return static_cast<int>(cudaSuccess);
}

int hash_hybrid_height_group_impl(
    int device_id, uint8_t* host_digests, const void* const* lde_handles,
    const uint64_t* const* host_values, const size_t* widths,
    const size_t* heights, size_t matrix_count, size_t height,
    Blake3DomainMode domain, const uint8_t* salt_seed = nullptr,
    size_t salt_height = 0, size_t salt_row_offset = 0) {
    if (device_id < 0 || host_digests == nullptr || lde_handles == nullptr ||
        host_values == nullptr || widths == nullptr || heights == nullptr ||
        matrix_count == 0 || !is_power_of_two(height) || height > SIZE_MAX / 4 ||
        (domain == Blake3DomainMode::V6Zk && salt_seed == nullptr) ||
        (salt_height != 0 &&
         (salt_height < height || salt_row_offset > salt_height - height))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    bool has_resident = false;
    for (size_t index = 0; index < matrix_count; ++index) {
        const ResidentLde* lde =
            static_cast<const ResidentLde*>(lde_handles[index]);
        if ((lde == nullptr) == (host_values[index] == nullptr) ||
            widths[index] == 0 || heights[index] != height ||
            (lde != nullptr &&
             (lde->width != widths[index] || lde->height != height))) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        has_resident = has_resident || lde != nullptr;
    }
    if (!has_resident) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    DeviceBuffer device_digests;
    if (status == cudaSuccess) {
        status = device_digests.allocate(height * 4);
    }
    if (status == cudaSuccess) {
        status = hash_partitioned_lde_group(
            reinterpret_cast<uint8_t*>(device_digests.get()), lde_handles,
            host_values, widths, heights, matrix_count, height, domain,
            salt_seed, salt_height, salt_row_offset);
    }
    if (status == cudaSuccess) {
        status = cudaMemcpy(host_digests, device_digests.get(), height * 32,
                            cudaMemcpyDeviceToHost);
    }
    return static_cast<int>(status);
}

int mixed_merkle_create_from_ldes_impl(
    int device_id, void** handle, uint8_t* root,
    const void* const* lde_handles, size_t lde_count, Blake3DomainMode domain,
    const uint8_t* salt_seed = nullptr) {
    if (lde_handles == nullptr || lde_count == 0 ||
        (domain == Blake3DomainMode::V6Zk && salt_seed == nullptr)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const uint64_t** host_values =
        new (std::nothrow) const uint64_t*[lde_count]();
    size_t* widths = new (std::nothrow) size_t[lde_count];
    size_t* heights = new (std::nothrow) size_t[lde_count];
    if (host_values == nullptr || widths == nullptr || heights == nullptr) {
        delete[] host_values;
        delete[] widths;
        delete[] heights;
        return static_cast<int>(cudaErrorMemoryAllocation);
    }
    for (size_t index = 0; index < lde_count; ++index) {
        const ResidentLde* lde =
            static_cast<const ResidentLde*>(lde_handles[index]);
        if (lde == nullptr) {
            delete[] host_values;
            delete[] widths;
            delete[] heights;
            return static_cast<int>(cudaErrorInvalidValue);
        }
        widths[index] = lde->width;
        heights[index] = lde->height;
    }
    const int status = mixed_merkle_create_hybrid_impl(
        device_id, handle, root, lde_handles, host_values, widths, heights,
        lde_count, nullptr, nullptr, 0, domain, salt_seed);
    delete[] host_values;
    delete[] widths;
    delete[] heights;
    return status;
}

int fri_merkle_create_impl(
    int device_id, void** handle, uint8_t* root, const void* codeword_handle,
    size_t arity, Blake3DomainMode domain,
    const uint8_t* salt_seed = nullptr) {
    if (!codeword_handle || !is_power_of_two(arity) ||
        (domain == Blake3DomainMode::V6Zk && salt_seed == nullptr)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const auto* codeword = static_cast<const ResidentLde*>(codeword_handle);
    if ((codeword->width != 2 && codeword->width != 3) ||
        !is_power_of_two(codeword->height) || codeword->height < arity) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    ResidentLde view;
    view.values = codeword->values;
    view.height = codeword->height / arity;
    view.width = codeword->width * arity;
    const void* views[1] = {&view};
    const int status = mixed_merkle_create_from_ldes_impl(
        device_id, handle, root, views, 1, domain, salt_seed);
    view.values = nullptr;
    return status;
}
} // namespace

extern "C" int multi_stark_cuda_mixed_merkle_create_hybrid(
    int device_id, void** handle, uint8_t* root,
    const void* const* lde_handles, const uint64_t* const* host_values,
    const size_t* widths, const size_t* heights, size_t matrix_count,
    const uint8_t* const* host_digest_groups,
    const size_t* host_digest_heights, size_t host_digest_group_count) {
    return mixed_merkle_create_hybrid_impl(
        device_id, handle, root, lde_handles, host_values, widths, heights,
        matrix_count, host_digest_groups, host_digest_heights,
        host_digest_group_count, Blake3DomainMode::Plain);
}

extern "C" int multi_stark_cuda_mixed_merkle_create_hybrid_v6(
    int device_id, void** handle, uint8_t* root,
    const void* const* lde_handles, const uint64_t* const* host_values,
    const size_t* widths, const size_t* heights, size_t matrix_count,
    const uint8_t* const* host_digest_groups,
    const size_t* host_digest_heights, size_t host_digest_group_count) {
    return mixed_merkle_create_hybrid_impl(
        device_id, handle, root, lde_handles, host_values, widths, heights,
        matrix_count, host_digest_groups, host_digest_heights,
        host_digest_group_count, Blake3DomainMode::V6);
}

extern "C" size_t multi_stark_cuda_zk_leaf_salt_bytes() {
    return ZK_LEAF_SALT_BYTES;
}

extern "C" int multi_stark_cuda_mixed_merkle_create_hybrid_v6zk(
    int device_id, void** handle, uint8_t* root,
    const void* const* lde_handles, const uint64_t* const* host_values,
    const size_t* widths, const size_t* heights, size_t matrix_count,
    const uint8_t* const* host_digest_groups,
    const size_t* host_digest_heights, size_t host_digest_group_count,
    const uint8_t* salt_seed) {
    return mixed_merkle_create_hybrid_impl(
        device_id, handle, root, lde_handles, host_values, widths, heights,
        matrix_count, host_digest_groups, host_digest_heights,
        host_digest_group_count, Blake3DomainMode::V6Zk, salt_seed);
}

extern "C" int multi_stark_cuda_hash_hybrid_height_group(
    int device_id, uint8_t* host_digests, const void* const* lde_handles,
    const uint64_t* const* host_values, const size_t* widths,
    const size_t* heights, size_t matrix_count, size_t height) {
    return hash_hybrid_height_group_impl(
        device_id, host_digests, lde_handles, host_values, widths, heights,
        matrix_count, height, Blake3DomainMode::Plain);
}

extern "C" int multi_stark_cuda_hash_hybrid_height_group_v6(
    int device_id, uint8_t* host_digests, const void* const* lde_handles,
    const uint64_t* const* host_values, const size_t* widths,
    const size_t* heights, size_t matrix_count, size_t height) {
    return hash_hybrid_height_group_impl(
        device_id, host_digests, lde_handles, host_values, widths, heights,
        matrix_count, height, Blake3DomainMode::V6);
}

extern "C" int multi_stark_cuda_hash_hybrid_height_group_v6zk(
    int device_id, uint8_t* host_digests, const void* const* lde_handles,
    const uint64_t* const* host_values, const size_t* widths,
    const size_t* heights, size_t matrix_count, size_t height,
    const uint8_t* salt_seed) {
    return hash_hybrid_height_group_impl(
        device_id, host_digests, lde_handles, host_values, widths, heights,
        matrix_count, height, Blake3DomainMode::V6Zk, salt_seed);
}

extern "C" int multi_stark_cuda_hash_hybrid_height_group_v6zk_range(
    int device_id, uint8_t* host_digests, const void* const* lde_handles,
    const uint64_t* const* host_values, const size_t* widths,
    const size_t* heights, size_t matrix_count, size_t height,
    const uint8_t* salt_seed, size_t total_height, size_t start_row) {
    if (total_height == 0 || total_height < height ||
        start_row > total_height - height) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    return hash_hybrid_height_group_impl(
        device_id, host_digests, lde_handles, host_values, widths, heights,
        matrix_count, height, Blake3DomainMode::V6Zk, salt_seed, total_height,
        start_row);
}

extern "C" int multi_stark_cuda_mixed_merkle_create_from_ldes(
    int device_id, void** handle, uint8_t* root,
    const void* const* lde_handles, size_t lde_count) {
    return mixed_merkle_create_from_ldes_impl(
        device_id, handle, root, lde_handles, lde_count,
        Blake3DomainMode::Plain);
}

extern "C" int multi_stark_cuda_mixed_merkle_create_from_ldes_v6(
    int device_id, void** handle, uint8_t* root,
    const void* const* lde_handles, size_t lde_count) {
    return mixed_merkle_create_from_ldes_impl(
        device_id, handle, root, lde_handles, lde_count, Blake3DomainMode::V6);
}

extern "C" int multi_stark_cuda_mixed_merkle_create_from_ldes_v6zk(
    int device_id, void** handle, uint8_t* root,
    const void* const* lde_handles, size_t lde_count,
    const uint8_t* salt_seed) {
    return mixed_merkle_create_from_ldes_impl(
        device_id, handle, root, lde_handles, lde_count,
        Blake3DomainMode::V6Zk, salt_seed);
}

extern "C" int multi_stark_cuda_fri_merkle_create(
    int device_id, void** handle, uint8_t* root, const void* codeword_handle,
    size_t arity) {
    return fri_merkle_create_impl(device_id, handle, root, codeword_handle,
                                  arity, Blake3DomainMode::Plain);
}

extern "C" int multi_stark_cuda_fri_merkle_create_v6(
    int device_id, void** handle, uint8_t* root, const void* codeword_handle,
    size_t arity) {
    return fri_merkle_create_impl(device_id, handle, root, codeword_handle,
                                  arity, Blake3DomainMode::V6);
}

extern "C" int multi_stark_cuda_fri_merkle_create_v6zk(
    int device_id, void** handle, uint8_t* root, const void* codeword_handle,
    size_t arity, const uint8_t* salt_seed) {
    return fri_merkle_create_impl(device_id, handle, root, codeword_handle,
                                  arity, Blake3DomainMode::V6Zk, salt_seed);
}

extern "C" int multi_stark_cuda_mixed_merkle_create_from_host_matrices(
    int device_id, void** handle, uint8_t* root,
    const uint64_t* const* matrix_values, const size_t* heights,
    const size_t* widths, size_t matrix_count) {
    if (handle == nullptr || root == nullptr || matrix_values == nullptr ||
        heights == nullptr || widths == nullptr || matrix_count == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }

    void** lde_handles = new (std::nothrow) void*[matrix_count];
    if (lde_handles == nullptr) {
        return static_cast<int>(cudaErrorMemoryAllocation);
    }
    for (size_t index = 0; index < matrix_count; ++index) {
        lde_handles[index] = nullptr;
    }
    size_t created = 0;
    for (; status == cudaSuccess && created < matrix_count; ++created) {
        if (matrix_values[created] == nullptr ||
            !is_power_of_two(heights[created]) || widths[created] == 0 ||
            !product_fits(heights[created], widths[created])) {
            status = cudaErrorInvalidValue;
            break;
        }
        ResidentLde* matrix = nullptr;
        status = create_resident_lde(&matrix);
        if (status != cudaSuccess) break;
        matrix->height = heights[created];
        matrix->width = widths[created];
        status = cudaMalloc(reinterpret_cast<void**>(&matrix->values),
                            matrix->height * matrix->width * sizeof(uint64_t));
        if (status == cudaSuccess) {
            status = cudaMemcpy(matrix->values, matrix_values[created],
                                matrix->height * matrix->width * sizeof(uint64_t),
                                cudaMemcpyHostToDevice);
        }
        if (status != cudaSuccess) {
            destroy_resident_lde(matrix);
            break;
        }
        lde_handles[created] = matrix;
    }
    if (status == cudaSuccess) {
        status = static_cast<cudaError_t>(
            multi_stark_cuda_mixed_merkle_create_from_ldes(
                device_id, handle, root,
                const_cast<const void* const*>(lde_handles), matrix_count));
    }
    for (size_t index = 0; index < created; ++index) {
        destroy_resident_lde(static_cast<ResidentLde*>(lde_handles[index]));
    }
    delete[] lde_handles;
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_get_device(int* device) {
    if (device == nullptr) return static_cast<int>(cudaErrorInvalidValue);
    return static_cast<int>(cudaGetDevice(device));
}

extern "C" int multi_stark_cuda_set_device(int device) {
    return static_cast<int>(cudaSetDevice(device));
}

extern "C" int multi_stark_cuda_synchronize() {
    return static_cast<int>(cudaDeviceSynchronize());
}

extern "C" int multi_stark_cuda_stream_synchronize(int device_id) {
    cudaError_t status = cudaSetDevice(device_id);
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    return static_cast<int>(status);
}

extern "C" const char* multi_stark_cuda_error_string(int status) {
    return cudaGetErrorString(static_cast<cudaError_t>(status));
}

// The stream-ordered pool releases unused memory to the driver at every
// synchronization unless told otherwise, so each stage's buffers would be
// mapped afresh; keep everything the pool has ever held.
void retain_default_pool(int device_id) {
    constexpr int MAX_DEVICES = 64;
    static volatile int configured[MAX_DEVICES] = {0};
    if (device_id < 0 || device_id >= MAX_DEVICES || configured[device_id]) return;
    cudaMemPool_t pool = nullptr;
    if (cudaDeviceGetDefaultMemPool(&pool, device_id) == cudaSuccess) {
        size_t free_b = 0, total_b = 0;
        uint64_t threshold = UINT64_MAX;
        if (cudaMemGetInfo(&free_b, &total_b) == cudaSuccess && total_b > 0) {
            // Retain up to 90% of VRAM in the fast async pool (`~86 GiB` on
            // 96 GiB Blackwell) so large `r1` / `r2` / `ld=22..24` shards reuse
            // pool pages without OS VM teardown/re-map stalls.
            threshold = (static_cast<uint64_t>(total_b) / 10U) * 9U;
        }
        cudaMemPoolSetAttribute(pool, cudaMemPoolAttrReleaseThreshold, &threshold);
    }
    configured[device_id] = 1;
}

extern "C" int multi_stark_cuda_memory_info(int device_id, size_t* free_bytes,
                                              size_t* total_bytes) {
    if (free_bytes == nullptr || total_bytes == nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status == cudaSuccess) retain_default_pool(device_id);
    if (status == cudaSuccess) status = cudaMemGetInfo(free_bytes, total_bytes);
    // cudaMemGetInfo excludes pages retained by cudaMallocAsync's default
    // pool, even though subsequent stream allocations can reuse them. Treat
    // the unused part of that pool as available for admission decisions; using
    // raw driver-free bytes alone causes needless spills after a large stage.
    if (status == cudaSuccess) {
        cudaMemPool_t pool = nullptr;
        uint64_t reserved = 0;
        uint64_t used = 0;
        const cudaError_t pool_status = cudaDeviceGetDefaultMemPool(&pool, device_id);
        if (pool_status == cudaSuccess &&
            cudaMemPoolGetAttribute(pool, cudaMemPoolAttrReservedMemCurrent,
                                    &reserved) == cudaSuccess &&
            cudaMemPoolGetAttribute(pool, cudaMemPoolAttrUsedMemCurrent, &used) ==
                cudaSuccess &&
            reserved > used) {
            const uint64_t reusable = reserved - used;
            *free_bytes = reusable > SIZE_MAX - *free_bytes
                              ? SIZE_MAX
                              : *free_bytes + static_cast<size_t>(reusable);
        }
    }
    return static_cast<int>(status);
}

constexpr uint32_t BLAKE3_GRIND_MAX_STACK = 54U;

struct Blake3GrindParams {
    uint64_t chunk_counter;
    uint32_t key_words[8];
    uint32_t mid_cv[8];
    uint32_t tail_words[16];
    uint32_t domain_flags;
    uint32_t tail_len;
    uint32_t full_blocks;
    uint32_t stack_len;
    uint32_t stack_cvs[BLAKE3_GRIND_MAX_STACK][8];
};

namespace {

__device__ __forceinline__ void blake3_parent_custom(
    const uint32_t key_words[8], uint32_t domain_flags,
    const uint32_t left[8], const uint32_t right[8], bool root,
    uint32_t output[8]) {
    uint32_t block[16];
#pragma unroll
    for (unsigned int i = 0; i < 8; ++i) {
        block[i] = left[i];
        block[i + 8] = right[i];
    }
    uint32_t compressed[16];
    const uint32_t flags =
        BLAKE3_PARENT | (root ? BLAKE3_ROOT : 0U) | domain_flags;
    blake3_compress(key_words, block, 0ULL, 64U, flags, compressed);
#pragma unroll
    for (unsigned int i = 0; i < 8; ++i) {
        output[i] = compressed[i];
    }
}

__device__ __forceinline__ void blake3_grind_assemble_blocks(
    const uint32_t tail_words[16], uint32_t tail_len, uint64_t idx,
    bool fast_aligned, uint32_t block0[16], uint32_t block1[16]) {
#pragma unroll
    for (unsigned int i = 0; i < 16; ++i) {
        block0[i] = tail_words[i];
    }
    if (fast_aligned) {
        const uint32_t w = tail_len >> 2;
        block0[w] = static_cast<uint32_t>(idx);
        block0[w + 1U] = static_cast<uint32_t>(idx >> 32);
        return;
    }
#pragma unroll
    for (unsigned int i = 0; i < 16; ++i) {
        block1[i] = 0U;
    }
#pragma unroll
    for (unsigned int b = 0; b < 8; ++b) {
        const uint32_t byte_val =
            static_cast<uint32_t>((idx >> (8U * b)) & 0xFFULL);
        const uint32_t pos = tail_len + b;
        if (pos < 64U) {
            block0[pos >> 2] |= byte_val << ((pos & 3U) * 8U);
        } else {
            const uint32_t p1 = pos - 64U;
            block1[p1 >> 2] |= byte_val << ((p1 & 3U) * 8U);
        }
    }
}

__device__ __forceinline__ bool blake3_grind_matches(const uint32_t cv[8],
                                                     uint64_t mask) {
    const uint64_t word =
        (static_cast<uint64_t>(__byte_perm(cv[6], 0U, 0x0123U)) << 32) |
        static_cast<uint64_t>(__byte_perm(cv[7], 0U, 0x0123U));
    return (word & mask) == 0ULL;
}

// Fast path: `(input_len % 1024) + 8 <= 1024` (100% of 8-byte-aligned
// transcripts). Zero per-thread local stack memory for full SM occupancy.
__global__ void blake3_grind_fast_kernel(
    Blake3GrindParams params, uint64_t base, uint64_t count, uint64_t mask,
    unsigned long long* __restrict__ d_min_witness) {
    const uint64_t tid =
        static_cast<uint64_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const uint64_t stride =
        static_cast<uint64_t>(gridDim.x) * static_cast<uint64_t>(blockDim.x);
    const bool one_block = params.tail_len <= 56U;
    const bool fast_aligned = one_block && ((params.tail_len & 3U) == 0U);
    const uint32_t start_flag =
        params.full_blocks == 0U ? BLAKE3_CHUNK_START : 0U;
    const uint32_t root_flag = params.stack_len == 0U ? BLAKE3_ROOT : 0U;

    for (uint64_t offset = tid; offset < count; offset += stride) {
        const uint64_t idx = base + offset;
        if (idx >=
            *reinterpret_cast<const volatile unsigned long long*>(d_min_witness)) {
            break;
        }
        uint32_t block0[16];
        uint32_t block1[16];
        blake3_grind_assemble_blocks(params.tail_words, params.tail_len, idx,
                                     fast_aligned, block0, block1);
        uint32_t cv[8];
        if (one_block) {
            uint32_t comp[16];
            const uint32_t flags =
                params.domain_flags | start_flag | BLAKE3_CHUNK_END | root_flag;
            blake3_compress(params.mid_cv, block0, params.chunk_counter,
                            params.tail_len + 8U, flags, comp);
#pragma unroll
            for (unsigned int i = 0; i < 8; ++i) {
                cv[i] = comp[i];
            }
        } else {
            uint32_t comp0[16];
            uint32_t comp1[16];
            const uint32_t flags0 = params.domain_flags | start_flag;
            blake3_compress(params.mid_cv, block0, params.chunk_counter, 64U,
                            flags0, comp0);
            const uint32_t flags1 =
                params.domain_flags | BLAKE3_CHUNK_END | root_flag;
            blake3_compress(comp0, block1, params.chunk_counter,
                            params.tail_len - 56U, flags1, comp1);
#pragma unroll
            for (unsigned int i = 0; i < 8; ++i) {
                cv[i] = comp1[i];
            }
        }
        if (params.stack_len > 0U) {
            for (uint32_t s = params.stack_len; s > 0U; --s) {
                blake3_parent_custom(params.key_words, params.domain_flags,
                                     params.stack_cvs[s - 1U], cv, s == 1U, cv);
            }
        }
        if (blake3_grind_matches(cv, mask)) {
            atomicMin(d_min_witness, static_cast<unsigned long long>(idx));
            break;
        }
    }
}

// General path for unaligned transcripts where `(input_len % 1024) in 1017..1023`
// and the 8-byte witness straddles a 1024-byte BLAKE3 chunk boundary.
__global__ void blake3_grind_straddle_kernel(
    Blake3GrindParams params, uint64_t base, uint64_t count, uint64_t mask,
    unsigned long long* __restrict__ d_min_witness) {
    const uint64_t tid =
        static_cast<uint64_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    const uint64_t stride =
        static_cast<uint64_t>(gridDim.x) * static_cast<uint64_t>(blockDim.x);

    for (uint64_t offset = tid; offset < count; offset += stride) {
        const uint64_t idx = base + offset;
        if (idx >=
            *reinterpret_cast<const volatile unsigned long long*>(d_min_witness)) {
            break;
        }
        uint32_t block0[16];
        uint32_t block1[16];
        blake3_grind_assemble_blocks(params.tail_words, params.tail_len, idx,
                                     false, block0, block1);
        uint32_t comp0[16];
        blake3_compress(params.mid_cv, block0, params.chunk_counter, 64U,
                        params.domain_flags | BLAKE3_CHUNK_END, comp0);
        uint32_t cv0[8];
#pragma unroll
        for (unsigned int i = 0; i < 8; ++i) {
            cv0[i] = comp0[i];
        }

        uint32_t local_stack[BLAKE3_GRIND_MAX_STACK + 1U][8];
        uint32_t sp = params.stack_len;
        for (uint32_t s = 0; s < sp; ++s) {
#pragma unroll
            for (unsigned int k = 0; k < 8; ++k) {
                local_stack[s][k] = params.stack_cvs[s][k];
            }
        }
        uint64_t tc = params.chunk_counter + 1ULL;
        while ((tc & 1ULL) == 0ULL) {
            --sp;
            blake3_parent_custom(params.key_words, params.domain_flags,
                                 local_stack[sp], cv0, false, cv0);
            tc >>= 1;
        }
#pragma unroll
        for (unsigned int k = 0; k < 8; ++k) {
            local_stack[sp][k] = cv0[k];
        }
        ++sp;

        uint32_t comp1[16];
        blake3_compress(
            params.key_words, block1, params.chunk_counter + 1ULL,
            params.tail_len - 56U,
            params.domain_flags | BLAKE3_CHUNK_START | BLAKE3_CHUNK_END, comp1);
        uint32_t cv[8];
#pragma unroll
        for (unsigned int i = 0; i < 8; ++i) {
            cv[i] = comp1[i];
        }
        for (uint32_t s = sp; s > 0U; --s) {
            blake3_parent_custom(params.key_words, params.domain_flags,
                                 local_stack[s - 1U], cv, s == 1U, cv);
        }
        if (blake3_grind_matches(cv, mask)) {
            atomicMin(d_min_witness, static_cast<unsigned long long>(idx));
            break;
        }
    }
}

}  // namespace

extern "C" int multi_stark_cuda_has_device(int device_id) {
    if (device_id < 0) return 0;
    int count = 0;
    const cudaError_t status = cudaGetDeviceCount(&count);
    if (status != cudaSuccess) {
        (void)cudaGetLastError();
        return 0;
    }
    return device_id < count ? 1 : 0;
}

extern "C" int multi_stark_cuda_blake3_grind(
    int device_id, const Blake3GrindParams* params, uint64_t base,
    uint64_t count, uint64_t mask, uint64_t* found_witness) {
    static_assert(sizeof(unsigned long long) == sizeof(uint64_t),
                  "BLAKE3 grind requires 64-bit unsigned long long");
    if (params == nullptr || found_witness == nullptr ||
        params->tail_len >= 64U || params->full_blocks >= 16U ||
        params->stack_len > BLAKE3_GRIND_MAX_STACK) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *found_witness = UINT64_MAX;
    if (count == 0ULL) {
        return static_cast<int>(cudaSuccess);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    unsigned long long* d_min = nullptr;
    status = cudaMalloc(reinterpret_cast<void**>(&d_min),
                        sizeof(unsigned long long));
    if (status != cudaSuccess) {
        return static_cast<int>(status);
    }
    const unsigned long long init_min = UINT64_MAX;
    status = cudaMemcpyAsync(d_min, &init_min, sizeof(unsigned long long),
                             cudaMemcpyHostToDevice, cudaStreamPerThread);
    if (status == cudaSuccess) {
        const uint64_t blocks_needed = (count + THREADS - 1ULL) / THREADS;
        const unsigned int grid = static_cast<unsigned int>(
            blocks_needed > 65536ULL ? 65536ULL : blocks_needed);
        if (params->full_blocks == 15U && params->tail_len > 56U) {
            blake3_grind_straddle_kernel<<<grid, THREADS, 0,
                                           cudaStreamPerThread>>>(
                *params, base, count, mask, d_min);
        } else {
            blake3_grind_fast_kernel<<<grid, THREADS, 0, cudaStreamPerThread>>>(
                *params, base, count, mask, d_min);
        }
        status = cudaGetLastError();
    }
    unsigned long long host_min = UINT64_MAX;
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(&host_min, d_min, sizeof(unsigned long long),
                                 cudaMemcpyDeviceToHost, cudaStreamPerThread);
    }
    const cudaError_t freed = cudaFree(d_min);
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = freed;
    if (status == cudaSuccess) status = synced;
    if (status == cudaSuccess) {
        *found_witness = static_cast<uint64_t>(host_min);
    }
    return static_cast<int>(status);
}

// Return what the default pool retains (see `retain_default_pool`) on every
// visible device to the driver, once each device's queued work completes, so
// another process or a later stage can allocate it. Live allocations stay.
// Skips the global `cudaDeviceSynchronize()` + `cudaMemPoolTrimTo(0)` on any
// device whose default pool currently has zero reclaimable idle bytes.
extern "C" int multi_stark_cuda_release_memory() {
    int count = 0;
    cudaError_t status = cudaGetDeviceCount(&count);
    for (int device_id = 0; status == cudaSuccess && device_id < count; ++device_id) {
        cudaMemPool_t pool = nullptr;
        status = cudaSetDevice(device_id);
        if (status == cudaSuccess) status = cudaDeviceGetDefaultMemPool(&pool, device_id);
        if (status == cudaSuccess && pool != nullptr) {
            uint64_t reserved = 0;
            uint64_t used = 0;
            const cudaError_t r1 = cudaMemPoolGetAttribute(
                pool, cudaMemPoolAttrReservedMemCurrent, &reserved);
            const cudaError_t r2 = cudaMemPoolGetAttribute(
                pool, cudaMemPoolAttrUsedMemCurrent, &used);
            if (r1 == cudaSuccess && r2 == cudaSuccess && reserved <= used) {
                continue;
            }
            status = cudaDeviceSynchronize();
            if (status == cudaSuccess) status = cudaMemPoolTrimTo(pool, 0);
        }
    }
    return static_cast<int>(status);
}

// Trim excess idle pages from `device_id`'s default async mempool down to
// `keep_bytes` without disturbing other devices or tearing down the warm pool
// when headroom is already comfortable.
extern "C" int multi_stark_cuda_trim_device_memory(int device_id, size_t keep_bytes) {
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    cudaMemPool_t pool = nullptr;
    status = cudaDeviceGetDefaultMemPool(&pool, device_id);
    if (status != cudaSuccess || pool == nullptr) return static_cast<int>(status);
    uint64_t reserved = 0;
    uint64_t used = 0;
    const cudaError_t r1 = cudaMemPoolGetAttribute(
        pool, cudaMemPoolAttrReservedMemCurrent, &reserved);
    const cudaError_t r2 = cudaMemPoolGetAttribute(
        pool, cudaMemPoolAttrUsedMemCurrent, &used);
    if (r1 == cudaSuccess && r2 == cudaSuccess) {
        const uint64_t idle = reserved > used ? (reserved - used) : 0ULL;
        if (idle <= static_cast<uint64_t>(keep_bytes)) {
            return static_cast<int>(cudaSuccess);
        }
    }
    status = cudaStreamSynchronize(cudaStreamPerThread);
    if (status == cudaSuccess) status = cudaMemPoolTrimTo(pool, keep_bytes);
    return static_cast<int>(status);
}

// Rows of a coset LDE evaluated directly from its 1x trace by barycentric
// interpolation over the trace subgroup H = <omega>, |H| = height:
//   p(x) = (x^n - 1) / n * sum_j T[j] * omega^j / (x - omega^j).
// The device computes the sums; the caller applies the (x^n - 1) / n factor
// and guarantees x^n != 1 for every point.
namespace {

constexpr unsigned int BARYCENTRIC_SEGMENT = 32;
constexpr unsigned int BARYCENTRIC_QUERY_GROUP = 8;

// Optimal 73-mul addition chain for Goldilocks inversion `x^(p - 2)` where
// `p - 2 = 2^64 - 2^32 - 1 = 0xfffffffe_ffffffff` (nearly 2x fewer muls than
// generic square-and-multiply, with zero loop branches).
__device__ __forceinline__ uint64_t goldilocks_inv_fast(uint64_t x) {
    auto sq_n = [](uint64_t v, int n) {
#pragma unroll
        for (int i = 0; i < n; ++i) v = goldilocks_mul(v, v);
        return v;
    };
    const uint64_t t2 = goldilocks_mul(goldilocks_mul(x, x), x);
    const uint64_t t3 = goldilocks_mul(goldilocks_mul(t2, t2), x);
    const uint64_t t6 = goldilocks_mul(sq_n(t3, 3), t3);
    const uint64_t t12 = goldilocks_mul(sq_n(t6, 6), t6);
    const uint64_t t24 = goldilocks_mul(sq_n(t12, 12), t12);
    const uint64_t t30 = goldilocks_mul(sq_n(t24, 6), t6);
    const uint64_t t31 = goldilocks_mul(goldilocks_mul(t30, t30), x);
    const uint64_t top = goldilocks_mul(t31, t31);
    const uint64_t t32 = goldilocks_mul(top, x);
    return goldilocks_mul(sq_n(top, 32), t32);
}

// weights[q * rows + j] = omega^(row_start + j) / (points[q] - omega^(row_start + j)),
// inverted in segments of BARYCENTRIC_SEGMENT denominators with one
// addition-chain inversion each (reconstructing `power = x - denom` to avoid
// a 3rd stack array).
__global__ void barycentric_weights_kernel(const uint64_t* points, size_t query_count,
                                           size_t row_start, size_t rows, uint64_t omega,
                                           uint64_t* weights) {
    const size_t segments = (rows + BARYCENTRIC_SEGMENT - 1) / BARYCENTRIC_SEGMENT;
    const size_t total = segments * query_count;
    for (size_t item = blockIdx.x * size_t(blockDim.x) + threadIdx.x; item < total;
         item += size_t(gridDim.x) * blockDim.x) {
        const size_t query = item / segments;
        const size_t first = (item % segments) * BARYCENTRIC_SEGMENT;
        const unsigned int len = static_cast<unsigned int>(
            rows - first < BARYCENTRIC_SEGMENT ? rows - first : BARYCENTRIC_SEGMENT);
        const uint64_t x = points[query];
        uint64_t power = goldilocks_pow(omega, row_start + first);
        uint64_t denominators[BARYCENTRIC_SEGMENT];
        uint64_t prefixes[BARYCENTRIC_SEGMENT];
        uint64_t product = 1;
        for (unsigned int k = 0; k < len; ++k) {
            const uint64_t denom = goldilocks_sub(x, power);
            denominators[k] = denom;
            prefixes[k] = product;
            product = goldilocks_mul(product, denom);
            power = goldilocks_mul(power, omega);
        }
        uint64_t inverse = goldilocks_inv_fast(product);
        uint64_t* out = weights + query * rows + first;
        for (unsigned int k = len; k-- > 0;) {
            const uint64_t denom = denominators[k];
            const uint64_t single = goldilocks_mul(inverse, prefixes[k]);
            inverse = goldilocks_mul(inverse, denom);
            out[k] = goldilocks_mul(goldilocks_sub(x, denom), single);
        }
    }
}

// partial[(lane * query_count + q) * width + c] = sum over rows j = lane mod
// lanes of weights[q * rows + j] * trace[j * width + c]. Consecutive threads
// take consecutive (lane, column) pairs, so each step reads a contiguous run
// of the row-major trace.
__global__ void barycentric_accumulate_kernel(const uint64_t* trace, size_t rows, size_t width,
                                              const uint64_t* weights, size_t query_count,
                                              size_t lanes, uint64_t* partial) {
    const size_t groups = (query_count + BARYCENTRIC_QUERY_GROUP - 1) / BARYCENTRIC_QUERY_GROUP;
    const size_t per_group = lanes * width;
    const size_t total = per_group * groups;
    for (size_t item = blockIdx.x * size_t(blockDim.x) + threadIdx.x; item < total;
         item += size_t(gridDim.x) * blockDim.x) {
        const size_t group = item / per_group;
        const size_t lane = (item % per_group) / width;
        const size_t column = item % width;
        const size_t first_query = group * BARYCENTRIC_QUERY_GROUP;
        const size_t queries = query_count - first_query < BARYCENTRIC_QUERY_GROUP
                                   ? query_count - first_query
                                   : BARYCENTRIC_QUERY_GROUP;
        Acc160 acc[BARYCENTRIC_QUERY_GROUP];
        for (unsigned int k = 0; k < BARYCENTRIC_QUERY_GROUP; ++k) acc[k] = Acc160{0, 0, 0};
        const uint64_t* group_weights = weights + first_query * rows;
        for (size_t row = lane; row < rows; row += lanes) {
            const uint64_t value = trace[row * width + column];
#pragma unroll
            for (unsigned int k = 0; k < BARYCENTRIC_QUERY_GROUP; ++k) {
                if (k < queries) acc160_madd(acc[k], group_weights[k * rows + row], value);
            }
        }
        for (unsigned int k = 0; k < queries; ++k) {
            partial[(lane * query_count + first_query + k) * width + column] =
                acc160_reduce(acc[k]);
        }
    }
}

// 2D shared-memory tiled barycentric accumulator: each (32, 8) block loads a
// 32-row x 32-column trace tile ONCE into SMEM and reuses it across 64 queries
// (8 queries per warp, 8x less HBM traffic on wide high-query openings such as
// 187-query v7 FRI on 2M x 656 `b2_round1_m1`).
__global__ void barycentric_accumulate_tiled_kernel(const uint64_t* trace, size_t rows,
                                                    size_t width, const uint64_t* weights,
                                                    size_t query_count, size_t lanes,
                                                    uint64_t* partial) {
    constexpr unsigned int TILE_C = 32;
    constexpr unsigned int TILE_Q = 64;
    constexpr unsigned int TILE_R = 32;
    const size_t col_base = static_cast<size_t>(blockIdx.x) * TILE_C;
    const size_t q_base = static_cast<size_t>(blockIdx.y) * TILE_Q;
    const size_t lane = static_cast<size_t>(blockIdx.z);
    const unsigned int tx = threadIdx.x;
    const unsigned int ty = threadIdx.y;
    const size_t col = col_base + tx;
    const unsigned int q_local_base = ty * 8U;

    __shared__ uint64_t s_trace[TILE_R][TILE_C + 1];
    __shared__ uint64_t s_weights[TILE_Q][TILE_R + 1];

    Acc160 acc[8];
#pragma unroll
    for (unsigned int k = 0; k < 8; ++k) acc[k] = Acc160{0, 0, 0};

    const size_t row_stride = lanes * TILE_R;
    for (size_t row_base = lane * TILE_R; row_base < rows; row_base += row_stride) {
        const unsigned int r_len =
            rows - row_base < TILE_R ? static_cast<unsigned int>(rows - row_base) : TILE_R;
#pragma unroll
        for (unsigned int r = ty; r < TILE_R; r += 8U) {
            s_trace[r][tx] =
                (r < r_len && col < width) ? trace[(row_base + r) * width + col] : 0ULL;
        }
#pragma unroll
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            s_weights[q_local_base + k][tx] =
                (q < query_count && tx < r_len) ? weights[q * rows + row_base + tx] : 0ULL;
        }
        __syncthreads();
        if (col < width) {
            for (unsigned int r = 0; r < r_len; ++r) {
                const uint64_t val = s_trace[r][tx];
#pragma unroll
                for (unsigned int k = 0; k < 8U; ++k) {
                    acc160_madd(acc[k], s_weights[q_local_base + k][r], val);
                }
            }
        }
        __syncthreads();
    }
    if (col < width) {
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            if (q < query_count) {
                partial[(lane * query_count + q) * width + col] = acc160_reduce(acc[k]);
            }
        }
    }
}

__global__ void barycentric_reduce_kernel(const uint64_t* partial, size_t lanes, size_t count,
                                          uint64_t* result) {
    for (size_t item = blockIdx.x * size_t(blockDim.x) + threadIdx.x; item < count;
         item += size_t(gridDim.x) * blockDim.x) {
        uint64_t sum = result[item];
        for (size_t lane = 0; lane < lanes; ++lane) {
            sum = goldilocks_add(sum, partial[lane * count + item]);
        }
        result[item] = sum;
    }
}

}  // namespace

// out[q * width + c] = sum_j trace[j * width + c] * omega^j / (points[q] - omega^j)
// over the `height` rows of the host trace, which is streamed to the device
// in chunks; copies of the next chunk overlap the arithmetic on the current.
extern "C" int multi_stark_cuda_barycentric_sums(int device_id, const uint64_t* trace,
                                                 size_t height, size_t width,
                                                 const uint64_t* points, size_t query_count,
                                                 uint64_t omega, uint64_t* out) {
    if (trace == nullptr || points == nullptr || out == nullptr || width == 0 ||
        query_count == 0 || !is_power_of_two(height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    constexpr size_t CHUNK_BYTES = size_t(256) << 20;
    size_t chunk_rows = height;
    while (chunk_rows > 1 && (chunk_rows * width * sizeof(uint64_t) > CHUNK_BYTES ||
                              chunk_rows * query_count * sizeof(uint64_t) > CHUNK_BYTES)) {
        chunk_rows >>= 1;
    }
    const bool use_tiled = (width >= 16 && query_count >= 16);
    const size_t col_tiles = (width + 31) / 32;
    const size_t q_tiles = (query_count + 63) / 64;
    const size_t groups = (query_count + BARYCENTRIC_QUERY_GROUP - 1) / BARYCENTRIC_QUERY_GROUP;
    const size_t count = query_count * width;
    size_t lanes = 1;
    if (use_tiled) {
        const size_t row_tiles = (chunk_rows + 31) / 32;
        const size_t max_mem_lanes =
            std::max<size_t>(1, (size_t(64) << 20) / (count * sizeof(uint64_t)));
        lanes = std::max<size_t>(1, size_t(2048) / (col_tiles * q_tiles));
        if (lanes > row_tiles) lanes = row_tiles;
        if (lanes > max_mem_lanes) lanes = max_mem_lanes;
        if (lanes > 65535) lanes = 65535;
    } else {
        lanes = (size_t(1) << 17) / (width * groups);
        if (lanes == 0) lanes = 1;
        if (lanes > chunk_rows) lanes = chunk_rows;
    }

    cudaStream_t copy_stream = nullptr;
    cudaEvent_t copied[2] = {nullptr, nullptr};
    cudaEvent_t consumed[2] = {nullptr, nullptr};
    uint64_t* d_trace[2] = {nullptr, nullptr};
    uint64_t* d_points = nullptr;
    uint64_t* d_weights = nullptr;
    uint64_t* d_partial = nullptr;
    uint64_t* d_result = nullptr;
    const cudaStream_t stream = cudaStreamPerThread;
    status = cudaStreamCreateWithFlags(&copy_stream, cudaStreamNonBlocking);
    for (int i = 0; i < 2 && status == cudaSuccess; ++i) {
        status = cudaEventCreateWithFlags(&copied[i], cudaEventDisableTiming);
        if (status == cudaSuccess)
            status = cudaEventCreateWithFlags(&consumed[i], cudaEventDisableTiming);
        if (status == cudaSuccess)
            status = cudaMalloc(reinterpret_cast<void**>(&d_trace[i]),
                                chunk_rows * width * sizeof(uint64_t));
    }
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_points), query_count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_weights),
                            chunk_rows * query_count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_partial), lanes * count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_result), count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_points, points, query_count * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess)
        status = cudaMemsetAsync(d_result, 0, count * sizeof(uint64_t), stream);

    const size_t chunks = height / chunk_rows;
    auto upload = [&](size_t chunk) -> cudaError_t {
        const int slot = static_cast<int>(chunk & 1);
        cudaError_t s = cudaStreamWaitEvent(copy_stream, consumed[slot], 0);
        if (s == cudaSuccess)
            s = cudaMemcpyAsync(d_trace[slot], trace + chunk * chunk_rows * width,
                                chunk_rows * width * sizeof(uint64_t), cudaMemcpyHostToDevice,
                                copy_stream);
        if (s == cudaSuccess) s = cudaEventRecord(copied[slot], copy_stream);
        return s;
    };
    // Both slots start free.
    for (int i = 0; i < 2 && status == cudaSuccess; ++i) status = cudaEventRecord(consumed[i], stream);
    if (status == cudaSuccess) status = upload(0);
    for (size_t chunk = 0; status == cudaSuccess && chunk < chunks; ++chunk) {
        const int slot = static_cast<int>(chunk & 1);
        if (chunk + 1 < chunks) status = upload(chunk + 1);
        if (status == cudaSuccess)
            barycentric_weights_kernel<<<blocks_for(query_count * ((chunk_rows + BARYCENTRIC_SEGMENT - 1) /
                                                                   BARYCENTRIC_SEGMENT)),
                                         THREADS, 0, stream>>>(d_points, query_count,
                                                               chunk * chunk_rows, chunk_rows,
                                                               omega, d_weights);
        if (status == cudaSuccess) status = cudaGetLastError();
        if (status == cudaSuccess) status = cudaStreamWaitEvent(stream, copied[slot], 0);
        if (status == cudaSuccess) {
            if (use_tiled) {
                dim3 grid(static_cast<unsigned int>(col_tiles),
                          static_cast<unsigned int>(q_tiles),
                          static_cast<unsigned int>(lanes));
                dim3 block(32, 8);
                barycentric_accumulate_tiled_kernel<<<grid, block, 0, stream>>>(
                    d_trace[slot], chunk_rows, width, d_weights, query_count, lanes, d_partial);
            } else {
                barycentric_accumulate_kernel<<<blocks_for(lanes * width * groups), THREADS, 0,
                                                stream>>>(d_trace[slot], chunk_rows, width, d_weights,
                                                          query_count, lanes, d_partial);
            }
        }
        if (status == cudaSuccess) status = cudaGetLastError();
        if (status == cudaSuccess) status = cudaEventRecord(consumed[slot], stream);
        if (status == cudaSuccess)
            barycentric_reduce_kernel<<<blocks_for(count), THREADS, 0, stream>>>(
                d_partial, lanes, count, d_result);
        if (status == cudaSuccess) status = cudaGetLastError();
    }
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(out, d_result, count * sizeof(uint64_t), cudaMemcpyDeviceToHost,
                                 stream);
    const cudaError_t sync = cudaStreamSynchronize(stream);
    if (status == cudaSuccess) status = sync;
    if (copy_stream != nullptr) {
        const cudaError_t copy_sync = cudaStreamSynchronize(copy_stream);
        if (status == cudaSuccess) status = copy_sync;
        cudaStreamDestroy(copy_stream);
    }
    for (int i = 0; i < 2; ++i) {
        cudaFree(d_trace[i]);
        if (copied[i] != nullptr) cudaEventDestroy(copied[i]);
        if (consumed[i] != nullptr) cudaEventDestroy(consumed[i]);
    }
    cudaFree(d_points);
    cudaFree(d_weights);
    cudaFree(d_partial);
    cudaFree(d_result);
    return static_cast<int>(status);
}

// Identical to `multi_stark_cuda_barycentric_sums`, reading directly from a
// device-resident 1x trace held by `trace_handle` with zero PCIe upload.
extern "C" int multi_stark_cuda_barycentric_device_sums(
    int device_id, const void* trace_handle, const uint64_t* points,
    size_t query_count, uint64_t omega, uint64_t* out) {
    const auto* source = static_cast<const ResidentLde*>(trace_handle);
    if (source == nullptr || source->trace_values == nullptr || points == nullptr ||
        out == nullptr || source->width == 0 || query_count == 0 ||
        !is_power_of_two(source->trace_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t height = source->trace_height;
    const size_t width = source->width;
    if (!product_fits(query_count, width) ||
        !product_fits(query_count * width, sizeof(uint64_t)) ||
        !product_fits(query_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    constexpr size_t CHUNK_BYTES = size_t(256) << 20;
    size_t chunk_rows = height;
    while (chunk_rows > 1 && (!product_fits(chunk_rows, query_count) ||
                              !product_fits(chunk_rows * query_count, sizeof(uint64_t)) ||
                              chunk_rows * query_count * sizeof(uint64_t) > CHUNK_BYTES)) {
        chunk_rows >>= 1;
    }
    if (!product_fits(chunk_rows, query_count) ||
        !product_fits(chunk_rows * query_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const bool use_tiled = (width >= 16 && query_count >= 16);
    const size_t col_tiles = (width + 31) / 32;
    const size_t q_tiles = (query_count + 63) / 64;
    const size_t groups = (query_count + BARYCENTRIC_QUERY_GROUP - 1) / BARYCENTRIC_QUERY_GROUP;
    const size_t count = query_count * width;
    size_t lanes = 1;
    if (use_tiled) {
        const size_t row_tiles = (chunk_rows + 31) / 32;
        const size_t max_mem_lanes =
            std::max<size_t>(1, (size_t(64) << 20) / (count * sizeof(uint64_t)));
        lanes = std::max<size_t>(1, size_t(2048) / (col_tiles * q_tiles));
        if (lanes > row_tiles) lanes = row_tiles;
        if (lanes > max_mem_lanes) lanes = max_mem_lanes;
        if (lanes > 65535) lanes = 65535;
    } else {
        lanes = (size_t(1) << 17) / (width * groups);
        if (lanes == 0) lanes = 1;
        if (lanes > chunk_rows) lanes = chunk_rows;
    }
    if (!product_fits(lanes, count) || !product_fits(lanes * count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    uint64_t* d_points = nullptr;
    uint64_t* d_weights = nullptr;
    uint64_t* d_partial = nullptr;
    uint64_t* d_result = nullptr;
    const cudaStream_t stream = cudaStreamPerThread;
    status = cudaMallocAsync(reinterpret_cast<void**>(&d_points), query_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_weights),
                                 chunk_rows * query_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_partial),
                                 lanes * count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_result),
                                 count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_points, points, query_count * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess)
        status = cudaMemsetAsync(d_result, 0, count * sizeof(uint64_t), stream);

    const size_t chunks = height / chunk_rows;
    for (size_t chunk = 0; status == cudaSuccess && chunk < chunks; ++chunk) {
        barycentric_weights_kernel<<<blocks_for(query_count * ((chunk_rows + BARYCENTRIC_SEGMENT - 1) /
                                                               BARYCENTRIC_SEGMENT)),
                                     THREADS, 0, stream>>>(d_points, query_count,
                                                           chunk * chunk_rows, chunk_rows,
                                                           omega, d_weights);
        status = cudaGetLastError();
        if (status == cudaSuccess) {
            if (use_tiled) {
                dim3 grid(static_cast<unsigned int>(col_tiles),
                          static_cast<unsigned int>(q_tiles),
                          static_cast<unsigned int>(lanes));
                dim3 block(32, 8);
                barycentric_accumulate_tiled_kernel<<<grid, block, 0, stream>>>(
                    source->trace_values + chunk * chunk_rows * width,
                    chunk_rows, width, d_weights, query_count, lanes, d_partial);
            } else {
                barycentric_accumulate_kernel<<<blocks_for(lanes * width * groups), THREADS, 0,
                                                stream>>>(
                    source->trace_values + chunk * chunk_rows * width,
                    chunk_rows, width, d_weights, query_count, lanes, d_partial);
            }
        }
        if (status == cudaSuccess) status = cudaGetLastError();
        if (status == cudaSuccess)
            barycentric_reduce_kernel<<<blocks_for(count), THREADS, 0, stream>>>(
                d_partial, lanes, count, d_result);
        if (status == cudaSuccess) status = cudaGetLastError();
    }
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(out, d_result, count * sizeof(uint64_t), cudaMemcpyDeviceToHost,
                                 stream);
    if (d_points) (void)cudaFreeAsync(d_points, stream);
    if (d_weights) (void)cudaFreeAsync(d_weights, stream);
    if (d_partial) (void)cudaFreeAsync(d_partial, stream);
    if (d_result) (void)cudaFreeAsync(d_result, stream);
    const cudaError_t sync = cudaStreamSynchronize(stream);
    if (status == cudaSuccess) status = sync;
    return static_cast<int>(status);
}

namespace {

// weights[q * rows + j] = points[q]^(row_start + j), for direct Vandermonde
// evaluation of shifted polynomial coefficients `sum_r c[r] * u_q^r` without
// any modular inversions or NTTs.
__global__ void vandermonde_weights_kernel(const uint64_t* points, size_t query_count,
                                           size_t row_start, size_t rows,
                                           uint64_t* weights) {
    const size_t segments = (rows + BARYCENTRIC_SEGMENT - 1) / BARYCENTRIC_SEGMENT;
    const size_t total = segments * query_count;
    for (size_t item = blockIdx.x * size_t(blockDim.x) + threadIdx.x; item < total;
         item += size_t(gridDim.x) * blockDim.x) {
        const size_t query = item / segments;
        const size_t first = (item % segments) * BARYCENTRIC_SEGMENT;
        const unsigned int len = static_cast<unsigned int>(
            rows - first < BARYCENTRIC_SEGMENT ? rows - first : BARYCENTRIC_SEGMENT);
        const uint64_t u = points[query];
        uint64_t p = goldilocks_pow(u, row_start + first);
        uint64_t* out = weights + query * rows + first;
        for (unsigned int k = 0; k < len; ++k) {
            out[k] = p;
            p = goldilocks_mul(p, u);
        }
    }
}

}  // namespace

// Direct Vandermonde evaluation `out[q * width + c] = sum_r coeffs[r * width + c] * u[q]^r`
// on a host-resident 1x shifted-coefficient matrix.
extern "C" int multi_stark_cuda_vandermonde_sums(
    int device_id, const uint64_t* coeffs, size_t height, size_t width,
    const uint64_t* u_points, size_t query_count, uint64_t* out) {
    if (coeffs == nullptr || u_points == nullptr || out == nullptr || width == 0 ||
        query_count == 0 || !is_power_of_two(height) ||
        !product_fits(query_count, width) ||
        !product_fits(query_count * width, sizeof(uint64_t)) ||
        !product_fits(query_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    constexpr size_t CHUNK_BYTES = size_t(256) << 20;
    size_t chunk_rows = height;
    while (chunk_rows > 1 && (!product_fits(chunk_rows, width) ||
                              !product_fits(chunk_rows * width, sizeof(uint64_t)) ||
                              chunk_rows * width * sizeof(uint64_t) > CHUNK_BYTES ||
                              !product_fits(chunk_rows, query_count) ||
                              !product_fits(chunk_rows * query_count, sizeof(uint64_t)) ||
                              chunk_rows * query_count * sizeof(uint64_t) > CHUNK_BYTES)) {
        chunk_rows >>= 1;
    }
    if (!product_fits(chunk_rows, width) || !product_fits(chunk_rows * width, sizeof(uint64_t)) ||
        !product_fits(chunk_rows, query_count) ||
        !product_fits(chunk_rows * query_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const bool use_tiled = (width >= 16 && query_count >= 16);
    const size_t col_tiles = (width + 31) / 32;
    const size_t q_tiles = (query_count + 63) / 64;
    const size_t groups = (query_count + BARYCENTRIC_QUERY_GROUP - 1) / BARYCENTRIC_QUERY_GROUP;
    const size_t count = query_count * width;
    size_t lanes = 1;
    if (use_tiled) {
        const size_t row_tiles = (chunk_rows + 31) / 32;
        const size_t max_mem_lanes =
            std::max<size_t>(1, (size_t(64) << 20) / (count * sizeof(uint64_t)));
        lanes = std::max<size_t>(1, size_t(2048) / (col_tiles * q_tiles));
        if (lanes > row_tiles) lanes = row_tiles;
        if (lanes > max_mem_lanes) lanes = max_mem_lanes;
        if (lanes > 65535) lanes = 65535;
    } else {
        lanes = (size_t(1) << 17) / (width * groups);
        if (lanes == 0) lanes = 1;
        if (lanes > chunk_rows) lanes = chunk_rows;
    }

    cudaStream_t copy_stream = nullptr;
    cudaEvent_t copied[2] = {nullptr, nullptr};
    cudaEvent_t consumed[2] = {nullptr, nullptr};
    uint64_t* d_trace[2] = {nullptr, nullptr};
    uint64_t* d_points = nullptr;
    uint64_t* d_weights = nullptr;
    uint64_t* d_partial = nullptr;
    uint64_t* d_result = nullptr;
    const cudaStream_t stream = cudaStreamPerThread;
    status = cudaStreamCreateWithFlags(&copy_stream, cudaStreamNonBlocking);
    for (int i = 0; i < 2 && status == cudaSuccess; ++i) {
        status = cudaEventCreateWithFlags(&copied[i], cudaEventDisableTiming);
        if (status == cudaSuccess)
            status = cudaEventCreateWithFlags(&consumed[i], cudaEventDisableTiming);
        if (status == cudaSuccess)
            status = cudaMalloc(reinterpret_cast<void**>(&d_trace[i]),
                                chunk_rows * width * sizeof(uint64_t));
    }
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_points), query_count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_weights),
                            chunk_rows * query_count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_partial), lanes * count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_result), count * sizeof(uint64_t));
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_points, u_points, query_count * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess)
        status = cudaMemsetAsync(d_result, 0, count * sizeof(uint64_t), stream);

    const size_t chunks = height / chunk_rows;
    auto upload = [&](size_t chunk) -> cudaError_t {
        const int slot = static_cast<int>(chunk & 1);
        cudaError_t s = cudaStreamWaitEvent(copy_stream, consumed[slot], 0);
        if (s == cudaSuccess)
            s = cudaMemcpyAsync(d_trace[slot], coeffs + chunk * chunk_rows * width,
                                chunk_rows * width * sizeof(uint64_t), cudaMemcpyHostToDevice,
                                copy_stream);
        if (s == cudaSuccess) s = cudaEventRecord(copied[slot], copy_stream);
        return s;
    };
    for (int i = 0; i < 2 && status == cudaSuccess; ++i) status = cudaEventRecord(consumed[i], stream);
    if (status == cudaSuccess) status = upload(0);
    for (size_t chunk = 0; status == cudaSuccess && chunk < chunks; ++chunk) {
        const int slot = static_cast<int>(chunk & 1);
        if (chunk + 1 < chunks) status = upload(chunk + 1);
        if (status == cudaSuccess)
            vandermonde_weights_kernel<<<blocks_for(query_count * ((chunk_rows + BARYCENTRIC_SEGMENT - 1) /
                                                                   BARYCENTRIC_SEGMENT)),
                                         THREADS, 0, stream>>>(d_points, query_count,
                                                               chunk * chunk_rows, chunk_rows,
                                                               d_weights);
        if (status == cudaSuccess) status = cudaGetLastError();
        if (status == cudaSuccess) status = cudaStreamWaitEvent(stream, copied[slot], 0);
        if (status == cudaSuccess) {
            if (use_tiled) {
                dim3 grid(static_cast<unsigned int>(col_tiles),
                          static_cast<unsigned int>(q_tiles),
                          static_cast<unsigned int>(lanes));
                dim3 block(32, 8);
                barycentric_accumulate_tiled_kernel<<<grid, block, 0, stream>>>(
                    d_trace[slot], chunk_rows, width, d_weights, query_count, lanes, d_partial);
            } else {
                barycentric_accumulate_kernel<<<blocks_for(lanes * width * groups), THREADS, 0,
                                                stream>>>(d_trace[slot], chunk_rows, width, d_weights,
                                                          query_count, lanes, d_partial);
            }
        }
        if (status == cudaSuccess) status = cudaGetLastError();
        if (status == cudaSuccess) status = cudaEventRecord(consumed[slot], stream);
        if (status == cudaSuccess)
            barycentric_reduce_kernel<<<blocks_for(count), THREADS, 0, stream>>>(
                d_partial, lanes, count, d_result);
        if (status == cudaSuccess) status = cudaGetLastError();
    }
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(out, d_result, count * sizeof(uint64_t), cudaMemcpyDeviceToHost,
                                 stream);
    const cudaError_t sync = cudaStreamSynchronize(stream);
    if (status == cudaSuccess) status = sync;
    if (copy_stream != nullptr) {
        const cudaError_t copy_sync = cudaStreamSynchronize(copy_stream);
        if (status == cudaSuccess) status = copy_sync;
        cudaStreamDestroy(copy_stream);
    }
    for (int i = 0; i < 2; ++i) {
        cudaFree(d_trace[i]);
        if (copied[i] != nullptr) cudaEventDestroy(copied[i]);
        if (consumed[i] != nullptr) cudaEventDestroy(consumed[i]);
    }
    cudaFree(d_points);
    cudaFree(d_weights);
    cudaFree(d_partial);
    cudaFree(d_result);
    return static_cast<int>(status);
}

extern "C" int multi_stark_cuda_vandermonde_device_sums_batch(
    int device_id, const void* const* trace_handles, size_t matrix_count,
    const uint64_t* u_points, size_t query_count, uint64_t* const* outs);

// Direct Vandermonde evaluation on a device-resident 1x shifted-coefficient handle.
extern "C" int multi_stark_cuda_vandermonde_device_sums(
    int device_id, const void* trace_handle, const uint64_t* u_points,
    size_t query_count, uint64_t* out) {
    const auto* source = static_cast<const ResidentLde*>(trace_handle);
    if (source == nullptr || source->trace_values == nullptr || u_points == nullptr ||
        out == nullptr || source->width == 0 || query_count == 0 ||
        !is_power_of_two(source->trace_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (source->trace_col_stride != 0) {
        return multi_stark_cuda_vandermonde_device_sums_batch(
            device_id, &trace_handle, 1, u_points, query_count, &out);
    }
    const size_t height = source->trace_height;
    const size_t width = source->width;
    if (!product_fits(query_count, width) ||
        !product_fits(query_count * width, sizeof(uint64_t)) ||
        !product_fits(query_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    constexpr size_t CHUNK_BYTES = size_t(256) << 20;
    size_t chunk_rows = height;
    while (chunk_rows > 1 && (!product_fits(chunk_rows, query_count) ||
                              !product_fits(chunk_rows * query_count, sizeof(uint64_t)) ||
                              chunk_rows * query_count * sizeof(uint64_t) > CHUNK_BYTES)) {
        chunk_rows >>= 1;
    }
    if (!product_fits(chunk_rows, query_count) ||
        !product_fits(chunk_rows * query_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const bool use_tiled = (width >= 16 && query_count >= 16);
    const size_t col_tiles = (width + 31) / 32;
    const size_t q_tiles = (query_count + 63) / 64;
    const size_t groups = (query_count + BARYCENTRIC_QUERY_GROUP - 1) / BARYCENTRIC_QUERY_GROUP;
    const size_t count = query_count * width;
    size_t lanes = 1;
    if (use_tiled) {
        const size_t row_tiles = (chunk_rows + 31) / 32;
        const size_t max_mem_lanes =
            std::max<size_t>(1, (size_t(64) << 20) / (count * sizeof(uint64_t)));
        lanes = std::max<size_t>(1, size_t(2048) / (col_tiles * q_tiles));
        if (lanes > row_tiles) lanes = row_tiles;
        if (lanes > max_mem_lanes) lanes = max_mem_lanes;
        if (lanes > 65535) lanes = 65535;
    } else {
        lanes = (size_t(1) << 17) / (width * groups);
        if (lanes == 0) lanes = 1;
        if (lanes > chunk_rows) lanes = chunk_rows;
    }

    uint64_t* d_points = nullptr;
    uint64_t* d_weights = nullptr;
    uint64_t* d_partial = nullptr;
    uint64_t* d_result = nullptr;
    const cudaStream_t stream = cudaStreamPerThread;
    status = cudaMallocAsync(reinterpret_cast<void**>(&d_points), query_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_weights),
                                 chunk_rows * query_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_partial), lanes * count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_result), count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_points, u_points, query_count * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess)
        status = cudaMemsetAsync(d_result, 0, count * sizeof(uint64_t), stream);

    const size_t chunks = height / chunk_rows;
    for (size_t chunk = 0; status == cudaSuccess && chunk < chunks; ++chunk) {
        vandermonde_weights_kernel<<<blocks_for(query_count * ((chunk_rows + BARYCENTRIC_SEGMENT - 1) /
                                                               BARYCENTRIC_SEGMENT)),
                                     THREADS, 0, stream>>>(d_points, query_count,
                                                           chunk * chunk_rows, chunk_rows,
                                                           d_weights);
        status = cudaGetLastError();
        if (status == cudaSuccess) {
            if (use_tiled) {
                dim3 grid(static_cast<unsigned int>(col_tiles),
                          static_cast<unsigned int>(q_tiles),
                          static_cast<unsigned int>(lanes));
                dim3 block(32, 8);
                barycentric_accumulate_tiled_kernel<<<grid, block, 0, stream>>>(
                    source->trace_values + chunk * chunk_rows * width,
                    chunk_rows, width, d_weights, query_count, lanes, d_partial);
            } else {
                barycentric_accumulate_kernel<<<blocks_for(lanes * width * groups), THREADS, 0,
                                                stream>>>(
                    source->trace_values + chunk * chunk_rows * width,
                    chunk_rows, width, d_weights, query_count, lanes, d_partial);
            }
        }
        if (status == cudaSuccess) status = cudaGetLastError();
        if (status == cudaSuccess)
            barycentric_reduce_kernel<<<blocks_for(count), THREADS, 0, stream>>>(
                d_partial, lanes, count, d_result);
        if (status == cudaSuccess) status = cudaGetLastError();
    }
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(out, d_result, count * sizeof(uint64_t), cudaMemcpyDeviceToHost,
                                 stream);
    if (d_points) (void)cudaFreeAsync(d_points, stream);
    if (d_weights) (void)cudaFreeAsync(d_weights, stream);
    if (d_partial) (void)cudaFreeAsync(d_partial, stream);
    if (d_result) (void)cudaFreeAsync(d_result, stream);
    const cudaError_t sync = cudaStreamSynchronize(stream);
    if (status == cudaSuccess) status = sync;
    return static_cast<int>(status);
}

namespace {

struct BatchColDesc {
    // Pointer to row 0 of this column:
    //   row-major (`row_stride = width`): `src->trace_values + local_col`
    //   col-major (`row_stride = 1`):     `src->trace_values + local_col * src->trace_col_stride`
    const uint64_t* col_base;
    size_t row_stride;
};

// Multi-matrix 2D shared-memory tiled barycentric/Vandermonde accumulator
// (register-blocked 2 cols x 8 queries per thread, TILE_C=64, TILE_Q=64, TILE_R=32)
// supporting row-major or mixed layouts.
__global__ void barycentric_accumulate_batch_tiled_kernel(
    const BatchColDesc* __restrict__ col_descs, size_t total_width, size_t chunk_row_offset,
    size_t rows, const uint64_t* __restrict__ weights, size_t query_count, size_t lanes,
    uint64_t* __restrict__ partial) {
    constexpr unsigned int TILE_C = 64;
    constexpr unsigned int TILE_Q = 64;
    constexpr unsigned int TILE_R = 32;
    const size_t col_base = static_cast<size_t>(blockIdx.x) * TILE_C;
    const size_t q_base = static_cast<size_t>(blockIdx.y) * TILE_Q;
    const size_t lane = static_cast<size_t>(blockIdx.z);
    const unsigned int tx = threadIdx.x;
    const unsigned int ty = threadIdx.y;
    const size_t col0 = col_base + tx;
    const size_t col1 = col_base + tx + 32U;
    const unsigned int q_local_base = ty * 8U;

    const uint64_t* ptr0 = nullptr;
    size_t stride0 = 0;
    if (col0 < total_width) {
        const BatchColDesc d = col_descs[col0];
        stride0 = d.row_stride;
        ptr0 = d.col_base + chunk_row_offset * stride0;
    }
    const uint64_t* ptr1 = nullptr;
    size_t stride1 = 0;
    if (col1 < total_width) {
        const BatchColDesc d = col_descs[col1];
        stride1 = d.row_stride;
        ptr1 = d.col_base + chunk_row_offset * stride1;
    }

    __shared__ uint64_t s_trace[TILE_R][TILE_C + 1];
    __shared__ uint64_t s_weights[TILE_Q][TILE_R + 1];

    Acc160 acc0[8];
    Acc160 acc1[8];
#pragma unroll
    for (unsigned int k = 0; k < 8; ++k) {
        acc0[k] = Acc160{0, 0, 0};
        acc1[k] = Acc160{0, 0, 0};
    }

    const size_t row_stride = lanes * TILE_R;
    for (size_t row_base = lane * TILE_R; row_base < rows; row_base += row_stride) {
        const unsigned int r_len =
            rows - row_base < TILE_R ? static_cast<unsigned int>(rows - row_base) : TILE_R;
#pragma unroll
        for (unsigned int r = ty; r < TILE_R; r += 8U) {
            s_trace[r][tx] =
                (r < r_len && col0 < total_width) ? __ldg(ptr0 + (row_base + r) * stride0) : 0ULL;
            s_trace[r][tx + 32U] =
                (r < r_len && col1 < total_width) ? __ldg(ptr1 + (row_base + r) * stride1) : 0ULL;
        }
#pragma unroll
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            s_weights[q_local_base + k][tx] =
                (q < query_count && tx < r_len) ? __ldg(weights + q * rows + row_base + tx) : 0ULL;
        }
        __syncthreads();
        if (col0 < total_width) {
            if (col1 < total_width) {
                for (unsigned int r = 0; r < r_len; ++r) {
                    const uint64_t v0 = s_trace[r][tx];
                    const uint64_t v1 = s_trace[r][tx + 32U];
#pragma unroll
                    for (unsigned int k = 0; k < 8U; ++k) {
                        const uint64_t w = s_weights[q_local_base + k][r];
                        acc160_madd(acc0[k], w, v0);
                        acc160_madd(acc1[k], w, v1);
                    }
                }
            } else {
                for (unsigned int r = 0; r < r_len; ++r) {
                    const uint64_t v0 = s_trace[r][tx];
#pragma unroll
                    for (unsigned int k = 0; k < 8U; ++k) {
                        acc160_madd(acc0[k], s_weights[q_local_base + k][r], v0);
                    }
                }
            }
        }
        __syncthreads();
    }
    if (col0 < total_width) {
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            if (q < query_count) {
                partial[(lane * query_count + q) * total_width + col0] = acc160_reduce(acc0[k]);
            }
        }
    }
    if (col1 < total_width) {
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            if (q < query_count) {
                partial[(lane * query_count + q) * total_width + col1] = acc160_reduce(acc1[k]);
            }
        }
    }
}

// Column-major coalesced variant: `tx` reads 32 consecutive rows per column
// (`col_base + chunk_row_offset + row_base + tx`) for 100% coalesced 256-byte
// global loads, then register-blocks 2 cols x 8 queries per thread!
__global__ void barycentric_accumulate_batch_tiled_colmajor_kernel(
    const BatchColDesc* __restrict__ col_descs, size_t total_width, size_t chunk_row_offset,
    size_t rows, const uint64_t* __restrict__ weights, size_t query_count, size_t lanes,
    uint64_t* __restrict__ partial) {
    constexpr unsigned int TILE_C = 64;
    constexpr unsigned int TILE_Q = 64;
    constexpr unsigned int TILE_R = 32;
    const size_t col_base = static_cast<size_t>(blockIdx.x) * TILE_C;
    const size_t q_base = static_cast<size_t>(blockIdx.y) * TILE_Q;
    const size_t lane = static_cast<size_t>(blockIdx.z);
    const unsigned int tx = threadIdx.x;
    const unsigned int ty = threadIdx.y;
    const unsigned int tid = ty * 32U + tx;
    const size_t col0 = col_base + tx;
    const size_t col1 = col_base + tx + 32U;
    const unsigned int q_local_base = ty * 8U;

    __shared__ const uint64_t* s_col_ptr[TILE_C];
    __shared__ uint64_t s_trace[TILE_R][TILE_C + 1];
    __shared__ uint64_t s_weights[TILE_Q][TILE_R + 1];

    if (tid < TILE_C) {
        const size_t gc = col_base + tid;
        s_col_ptr[tid] = (gc < total_width) ? (col_descs[gc].col_base + chunk_row_offset) : nullptr;
    }
    __syncthreads();

    Acc160 acc0[8];
    Acc160 acc1[8];
#pragma unroll
    for (unsigned int k = 0; k < 8; ++k) {
        acc0[k] = Acc160{0, 0, 0};
        acc1[k] = Acc160{0, 0, 0};
    }

    const size_t row_stride = lanes * TILE_R;
    for (size_t row_base = lane * TILE_R; row_base < rows; row_base += row_stride) {
        const unsigned int r_len =
            rows - row_base < TILE_R ? static_cast<unsigned int>(rows - row_base) : TILE_R;
        // 100% coalesced: warp `ty` reads 32 consecutive rows (`tx = 0..31`) of
        // each of its 8 assigned columns (`c = ty, ty+8, ..., ty+56`).
#pragma unroll
        for (unsigned int c = ty; c < TILE_C; c += 8U) {
            const uint64_t* cp = s_col_ptr[c];
            s_trace[tx][c] = (cp != nullptr && tx < r_len) ? __ldg(cp + row_base + tx) : 0ULL;
        }
#pragma unroll
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            s_weights[q_local_base + k][tx] =
                (q < query_count && tx < r_len) ? __ldg(weights + q * rows + row_base + tx) : 0ULL;
        }
        __syncthreads();
        if (col0 < total_width) {
            if (col1 < total_width) {
                for (unsigned int r = 0; r < r_len; ++r) {
                    const uint64_t v0 = s_trace[r][tx];
                    const uint64_t v1 = s_trace[r][tx + 32U];
#pragma unroll
                    for (unsigned int k = 0; k < 8U; ++k) {
                        const uint64_t w = s_weights[q_local_base + k][r];
                        acc160_madd(acc0[k], w, v0);
                        acc160_madd(acc1[k], w, v1);
                    }
                }
            } else {
                for (unsigned int r = 0; r < r_len; ++r) {
                    const uint64_t v0 = s_trace[r][tx];
#pragma unroll
                    for (unsigned int k = 0; k < 8U; ++k) {
                        acc160_madd(acc0[k], s_weights[q_local_base + k][r], v0);
                    }
                }
            }
        }
        __syncthreads();
    }
    if (col0 < total_width) {
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            if (q < query_count) {
                partial[(lane * query_count + q) * total_width + col0] = acc160_reduce(acc0[k]);
            }
        }
    }
    if (col1 < total_width) {
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            if (q < query_count) {
                partial[(lane * query_count + q) * total_width + col1] = acc160_reduce(acc1[k]);
            }
        }
    }
}

// Evaluates a batch of same-height device-resident 1x trace (or shifted-coeff)
// matrices at identical `points`, computing `d_weights` ONCE per row chunk and
// accumulating ALL columns across all matrices in ONE coalesced 2D tiled pass.
int eval_device_sums_batch_impl(
    bool is_vandermonde, int device_id,
    const void* const* trace_handles, size_t matrix_count,
    const uint64_t* points, size_t query_count, uint64_t omega,
    uint64_t* const* outs) {
    if (matrix_count == 0 || trace_handles == nullptr || points == nullptr ||
        outs == nullptr || query_count == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const auto* first = static_cast<const ResidentLde*>(trace_handles[0]);
    if (first == nullptr || first->trace_values == nullptr || first->width == 0 ||
        !is_power_of_two(first->trace_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t height = first->trace_height;

    constexpr size_t CHUNK_BYTES = size_t(1) << 30;
    size_t chunk_rows = height;
    while (chunk_rows > 1 && (!product_fits(chunk_rows, query_count) ||
                              !product_fits(chunk_rows * query_count, sizeof(uint64_t)) ||
                              chunk_rows * query_count * sizeof(uint64_t) > CHUNK_BYTES)) {
        chunk_rows >>= 1;
    }
    if (!product_fits(chunk_rows, query_count) ||
        !product_fits(chunk_rows * query_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    struct MatrixSpan {
        uint64_t* out;
        size_t width;
        size_t col_offset;
    };
    std::vector<MatrixSpan> spans;
    spans.reserve(matrix_count);
    size_t total_width = 0;
    bool all_col_major = true;
    for (size_t m = 0; m < matrix_count; ++m) {
        const auto* src = static_cast<const ResidentLde*>(trace_handles[m]);
        if (src == nullptr || src->trace_values == nullptr || outs[m] == nullptr ||
            src->width == 0 || src->trace_height != height) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        if (src->trace_col_stride == 0) all_col_major = false;
        if (total_width > SIZE_MAX - src->width) return static_cast<int>(cudaErrorInvalidValue);
        spans.push_back(MatrixSpan{outs[m], src->width, total_width});
        total_width += src->width;
    }
    if (!product_fits(query_count, total_width) ||
        !product_fits(query_count * total_width, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    std::vector<BatchColDesc> h_descs;
    h_descs.reserve(total_width);
    for (size_t m = 0; m < matrix_count; ++m) {
        const auto* src = static_cast<const ResidentLde*>(trace_handles[m]);
        const size_t tcs = src->trace_col_stride;
        for (size_t c = 0; c < src->width; ++c) {
            if (tcs != 0) {
                h_descs.push_back(BatchColDesc{src->trace_values + c * tcs, size_t(1)});
            } else {
                h_descs.push_back(BatchColDesc{src->trace_values + c, src->width});
            }
        }
    }

    const size_t total_count = query_count * total_width;
    const size_t col_tiles = (total_width + 63) / 64;
    const size_t q_tiles = (query_count + 63) / 64;
    const size_t row_tiles = (chunk_rows + 31) / 32;
    const size_t max_mem_lanes =
        std::max<size_t>(1, (size_t(128) << 20) / (total_count * sizeof(uint64_t)));
    size_t lanes = std::max<size_t>(1, size_t(2048) / (col_tiles * q_tiles));
    if (lanes > row_tiles) lanes = row_tiles;
    if (lanes > max_mem_lanes) lanes = max_mem_lanes;
    if (lanes > 65535) lanes = 65535;
    if (!product_fits(lanes, total_count) || !product_fits(lanes * total_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);

    BatchColDesc* d_descs = nullptr;
    uint64_t* d_points = nullptr;
    uint64_t* d_weights = nullptr;
    uint64_t* d_partial = nullptr;
    uint64_t* d_results = nullptr;
    const cudaStream_t stream = cudaStreamPerThread;
    status = cudaMallocAsync(reinterpret_cast<void**>(&d_descs),
                             total_width * sizeof(BatchColDesc), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_points),
                                 query_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_weights),
                                 chunk_rows * query_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_partial),
                                 lanes * total_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_results),
                                 total_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_descs, h_descs.data(), total_width * sizeof(BatchColDesc),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_points, points, query_count * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess)
        status = cudaMemsetAsync(d_results, 0, total_count * sizeof(uint64_t), stream);

    const size_t chunks = height / chunk_rows;
    const size_t w_blocks =
        blocks_for(query_count * ((chunk_rows + BARYCENTRIC_SEGMENT - 1) / BARYCENTRIC_SEGMENT));
    for (size_t chunk = 0; status == cudaSuccess && chunk < chunks; ++chunk) {
        if (is_vandermonde) {
            vandermonde_weights_kernel<<<w_blocks, THREADS, 0, stream>>>(
                d_points, query_count, chunk * chunk_rows, chunk_rows, d_weights);
        } else {
            barycentric_weights_kernel<<<w_blocks, THREADS, 0, stream>>>(
                d_points, query_count, chunk * chunk_rows, chunk_rows, omega, d_weights);
        }
        status = cudaGetLastError();
        if (status == cudaSuccess) {
            dim3 grid(static_cast<unsigned int>(col_tiles),
                      static_cast<unsigned int>(q_tiles),
                      static_cast<unsigned int>(lanes));
            dim3 block(32, 8);
            if (all_col_major) {
                barycentric_accumulate_batch_tiled_colmajor_kernel<<<grid, block, 0, stream>>>(
                    d_descs, total_width, chunk * chunk_rows, chunk_rows, d_weights, query_count,
                    lanes, d_partial);
            } else {
                barycentric_accumulate_batch_tiled_kernel<<<grid, block, 0, stream>>>(
                    d_descs, total_width, chunk * chunk_rows, chunk_rows, d_weights, query_count,
                    lanes, d_partial);
            }
            status = cudaGetLastError();
        }
        if (status == cudaSuccess) {
            barycentric_reduce_kernel<<<blocks_for(total_count), THREADS, 0, stream>>>(
                d_partial, lanes, total_count, d_results);
            status = cudaGetLastError();
        }
    }
    std::vector<uint64_t> h_results(total_count);
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(h_results.data(), d_results, total_count * sizeof(uint64_t),
                                 cudaMemcpyDeviceToHost, stream);
    }
    if (d_descs) (void)cudaFreeAsync(d_descs, stream);
    if (d_points) (void)cudaFreeAsync(d_points, stream);
    if (d_weights) (void)cudaFreeAsync(d_weights, stream);
    if (d_partial) (void)cudaFreeAsync(d_partial, stream);
    if (d_results) (void)cudaFreeAsync(d_results, stream);
    const cudaError_t sync = cudaStreamSynchronize(stream);
    if (status == cudaSuccess) status = sync;
    if (status == cudaSuccess) {
        for (size_t m = 0; m < matrix_count; ++m) {
            const MatrixSpan& sp = spans[m];
            for (size_t q = 0; q < query_count; ++q) {
                memcpy(sp.out + q * sp.width,
                       h_results.data() + q * total_width + sp.col_offset,
                       sp.width * sizeof(uint64_t));
            }
        }
    }
    return static_cast<int>(status);
}

}  // namespace

extern "C" int multi_stark_cuda_barycentric_device_sums_batch(
    int device_id, const void* const* trace_handles, size_t matrix_count,
    const uint64_t* points, size_t query_count, uint64_t omega, uint64_t* const* outs) {
    return eval_device_sums_batch_impl(
        false, device_id, trace_handles, matrix_count, points, query_count, omega, outs);
}

extern "C" int multi_stark_cuda_vandermonde_device_sums_batch(
    int device_id, const void* const* trace_handles, size_t matrix_count,
    const uint64_t* u_points, size_t query_count, uint64_t* const* outs) {
    return eval_device_sums_batch_impl(
        true, device_id, trace_handles, matrix_count, u_points, query_count, 0, outs);
}

namespace {

// Coset-factored Vandermonde accumulator for bit-reversed truncated-Merkle
// subtrees of size M in {2, 4, 8}.
//
// Given col-major 1x shifted-coefficient columns c[0..height-1] (height = M * sub_rows),
// evaluates for each subtree q in [0, subtree_count) and phase s in [0, M):
//     S[q, col, s] = sum_{m=0}^{sub_rows - 1} c[M * m + s] * (u0(q)^M)^{chunk_sub_offset + m}
// where `weights[q * sub_rows + m] = (u0(q)^M)^{chunk_sub_offset + m}`.
//
// Each block processes REAL_C = 64 / M real columns = TILE_VC = 64 virtual
// (real_col, phase) columns, loading 32 * M consecutive words per real column
// with 100% coalesced 256-byte warp transactions, then executing the same
// 2 virtual cols x 8 subtrees register-blocked Acc160 inner loop.
template <unsigned int M>
__global__ void vandermonde_coset_batch_colmajor_kernel(
    const BatchColDesc* __restrict__ col_descs, size_t total_width, size_t chunk_sub_offset,
    size_t sub_rows, const uint64_t* __restrict__ weights, size_t subtree_count, size_t lanes,
    uint64_t* __restrict__ partial) {
    static_assert(M == 2U || M == 4U || M == 8U, "coset size M must be 2, 4, or 8");
    constexpr unsigned int TILE_VC = 64;
    constexpr unsigned int REAL_C = TILE_VC / M;
    constexpr unsigned int TILE_Q = 64;
    constexpr unsigned int TILE_R = 32;
    const size_t real_col_base = static_cast<size_t>(blockIdx.x) * REAL_C;
    const size_t vc_base = real_col_base * M;
    const size_t total_virtual_width = total_width * M;
    const size_t q_base = static_cast<size_t>(blockIdx.y) * TILE_Q;
    const size_t lane = static_cast<size_t>(blockIdx.z);
    const unsigned int tx = threadIdx.x;
    const unsigned int ty = threadIdx.y;
    const unsigned int tid = ty * 32U + tx;
    const size_t vc0 = vc_base + tx;
    const size_t vc1 = vc_base + tx + 32U;
    const unsigned int q_local_base = ty * 8U;

    __shared__ const uint64_t* s_col_ptr[REAL_C];
    __shared__ uint64_t s_trace[TILE_R][TILE_VC + 1];
    __shared__ uint64_t s_weights[TILE_Q][TILE_R + 1];

    if (tid < REAL_C) {
        const size_t rc = real_col_base + tid;
        s_col_ptr[tid] =
            (rc < total_width) ? (col_descs[rc].col_base + chunk_sub_offset * M) : nullptr;
    }
    __syncthreads();

    Acc160 acc0[8];
    Acc160 acc1[8];
#pragma unroll
    for (unsigned int k = 0; k < 8U; ++k) {
        acc0[k] = Acc160{0, 0, 0};
        acc1[k] = Acc160{0, 0, 0};
    }

    const size_t row_stride = lanes * TILE_R;
    for (size_t row_base = lane * TILE_R; row_base < sub_rows; row_base += row_stride) {
        const unsigned int m_len =
            sub_rows - row_base < TILE_R ? static_cast<unsigned int>(sub_rows - row_base) : TILE_R;
        // 64 coalesced 32-word warp loads across `REAL_C` real columns x `M`
        // consecutive 32-word stripes (`32 * M` consecutive elements per column).
#pragma unroll
        for (unsigned int chunk_idx = ty; chunk_idx < TILE_VC; chunk_idx += 8U) {
            const unsigned int rc_local = chunk_idx / M;
            const unsigned int part = chunk_idx % M;
            const unsigned int elem = part * 32U + tx;
            const unsigned int m = elem / M;
            const unsigned int s = elem % M;
            const uint64_t* cp = s_col_ptr[rc_local];
            s_trace[m][rc_local * M + s] =
                (cp != nullptr && m < m_len) ? __ldg(cp + row_base * M + elem) : 0ULL;
        }
#pragma unroll
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            s_weights[q_local_base + k][tx] = (q < subtree_count && tx < m_len)
                                                  ? __ldg(weights + q * sub_rows + row_base + tx)
                                                  : 0ULL;
        }
        __syncthreads();
        if (vc0 < total_virtual_width) {
            if (vc1 < total_virtual_width) {
                for (unsigned int r = 0; r < m_len; ++r) {
                    const uint64_t v0 = s_trace[r][tx];
                    const uint64_t v1 = s_trace[r][tx + 32U];
#pragma unroll
                    for (unsigned int k = 0; k < 8U; ++k) {
                        const uint64_t w = s_weights[q_local_base + k][r];
                        acc160_madd(acc0[k], w, v0);
                        acc160_madd(acc1[k], w, v1);
                    }
                }
            } else {
                for (unsigned int r = 0; r < m_len; ++r) {
                    const uint64_t v0 = s_trace[r][tx];
#pragma unroll
                    for (unsigned int k = 0; k < 8U; ++k) {
                        acc160_madd(acc0[k], s_weights[q_local_base + k][r], v0);
                    }
                }
            }
        }
        __syncthreads();
    }
    if (vc0 < total_virtual_width) {
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            if (q < subtree_count) {
                partial[(lane * subtree_count + q) * total_virtual_width + vc0] =
                    acc160_reduce(acc0[k]);
            }
        }
    }
    if (vc1 < total_virtual_width) {
        for (unsigned int k = 0; k < 8U; ++k) {
            const size_t q = q_base + q_local_base + k;
            if (q < subtree_count) {
                partial[(lane * subtree_count + q) * total_virtual_width + vc1] =
                    acc160_reduce(acc1[k]);
            }
        }
    }
}

}  // namespace

extern "C" int multi_stark_cuda_vandermonde_coset_device_sums_batch(
    int device_id, const void* const* trace_handles, size_t matrix_count,
    const uint64_t* u0_pow_m, size_t subtree_count, size_t coset_size,
    uint64_t* const* outs, int* supported_out) {
    if (supported_out == nullptr) return static_cast<int>(cudaErrorInvalidValue);
    *supported_out = 0;
    if (matrix_count == 0 || trace_handles == nullptr || u0_pow_m == nullptr ||
        outs == nullptr || subtree_count == 0 ||
        (coset_size != 2 && coset_size != 4 && coset_size != 8)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const auto* first = static_cast<const ResidentLde*>(trace_handles[0]);
    if (first == nullptr || first->trace_values == nullptr || first->width == 0 ||
        !is_power_of_two(first->trace_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t height = first->trace_height;
    if (height < coset_size || (height % coset_size) != 0) {
        return static_cast<int>(cudaSuccess);
    }
    const size_t sub_height = height / coset_size;

    struct MatrixSpan {
        uint64_t* out;
        size_t width;
        size_t col_offset;
    };
    std::vector<MatrixSpan> spans;
    spans.reserve(matrix_count);
    size_t total_width = 0;
    for (size_t m = 0; m < matrix_count; ++m) {
        const auto* src = static_cast<const ResidentLde*>(trace_handles[m]);
        if (src == nullptr || src->trace_values == nullptr || outs[m] == nullptr ||
            src->width == 0 || src->trace_height != height) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        if (src->trace_col_stride == 0) {
            // Row-major fallback handled cleanly by the caller.
            return static_cast<int>(cudaSuccess);
        }
        if (total_width > SIZE_MAX - src->width) return static_cast<int>(cudaErrorInvalidValue);
        spans.push_back(MatrixSpan{outs[m], src->width, total_width});
        total_width += src->width;
    }
    if (!product_fits(total_width, coset_size)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t total_virtual_width = total_width * coset_size;
    if (!product_fits(subtree_count, total_virtual_width) ||
        !product_fits(subtree_count * total_virtual_width, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    constexpr size_t CHUNK_BYTES = size_t(1) << 30;
    size_t chunk_sub_rows = sub_height;
    while (chunk_sub_rows > 1 && (!product_fits(chunk_sub_rows, subtree_count) ||
                                  !product_fits(chunk_sub_rows * subtree_count, sizeof(uint64_t)) ||
                                  chunk_sub_rows * subtree_count * sizeof(uint64_t) > CHUNK_BYTES)) {
        chunk_sub_rows >>= 1;
    }
    if (!product_fits(chunk_sub_rows, subtree_count) ||
        !product_fits(chunk_sub_rows * subtree_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    std::vector<BatchColDesc> h_descs;
    h_descs.reserve(total_width);
    for (size_t m = 0; m < matrix_count; ++m) {
        const auto* src = static_cast<const ResidentLde*>(trace_handles[m]);
        const size_t tcs = src->trace_col_stride;
        for (size_t c = 0; c < src->width; ++c) {
            h_descs.push_back(BatchColDesc{src->trace_values + c * tcs, size_t(1)});
        }
    }

    const size_t total_count = subtree_count * total_virtual_width;
    const size_t col_tiles = (total_virtual_width + 63) / 64;
    const size_t q_tiles = (subtree_count + 63) / 64;
    const size_t row_tiles = (chunk_sub_rows + 31) / 32;
    const size_t max_mem_lanes =
        std::max<size_t>(1, (size_t(128) << 20) / (total_count * sizeof(uint64_t)));
    size_t lanes = std::max<size_t>(1, size_t(2048) / (col_tiles * q_tiles));
    if (lanes > row_tiles) lanes = row_tiles;
    if (lanes > max_mem_lanes) lanes = max_mem_lanes;
    if (lanes > 65535) lanes = 65535;
    if (!product_fits(lanes, total_count) || !product_fits(lanes * total_count, sizeof(uint64_t))) {
        return static_cast<int>(cudaErrorInvalidValue);
    }

    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    *supported_out = 1;

    BatchColDesc* d_descs = nullptr;
    uint64_t* d_points = nullptr;
    uint64_t* d_weights = nullptr;
    uint64_t* d_partial = nullptr;
    uint64_t* d_results = nullptr;
    const cudaStream_t stream = cudaStreamPerThread;
    status = cudaMallocAsync(reinterpret_cast<void**>(&d_descs),
                             total_width * sizeof(BatchColDesc), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_points),
                                 subtree_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_weights),
                                 chunk_sub_rows * subtree_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_partial),
                                 lanes * total_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMallocAsync(reinterpret_cast<void**>(&d_results),
                                 total_count * sizeof(uint64_t), stream);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_descs, h_descs.data(), total_width * sizeof(BatchColDesc),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_points, u0_pow_m, subtree_count * sizeof(uint64_t),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess)
        status = cudaMemsetAsync(d_results, 0, total_count * sizeof(uint64_t), stream);

    const size_t chunks = sub_height / chunk_sub_rows;
    const size_t w_blocks =
        blocks_for(subtree_count * ((chunk_sub_rows + BARYCENTRIC_SEGMENT - 1) / BARYCENTRIC_SEGMENT));
    for (size_t chunk = 0; status == cudaSuccess && chunk < chunks; ++chunk) {
        vandermonde_weights_kernel<<<w_blocks, THREADS, 0, stream>>>(
            d_points, subtree_count, chunk * chunk_sub_rows, chunk_sub_rows, d_weights);
        status = cudaGetLastError();
        if (status == cudaSuccess) {
            dim3 grid(static_cast<unsigned int>(col_tiles),
                      static_cast<unsigned int>(q_tiles),
                      static_cast<unsigned int>(lanes));
            dim3 block(32, 8);
            if (coset_size == 8) {
                vandermonde_coset_batch_colmajor_kernel<8U><<<grid, block, 0, stream>>>(
                    d_descs, total_width, chunk * chunk_sub_rows, chunk_sub_rows, d_weights,
                    subtree_count, lanes, d_partial);
            } else if (coset_size == 4) {
                vandermonde_coset_batch_colmajor_kernel<4U><<<grid, block, 0, stream>>>(
                    d_descs, total_width, chunk * chunk_sub_rows, chunk_sub_rows, d_weights,
                    subtree_count, lanes, d_partial);
            } else {
                vandermonde_coset_batch_colmajor_kernel<2U><<<grid, block, 0, stream>>>(
                    d_descs, total_width, chunk * chunk_sub_rows, chunk_sub_rows, d_weights,
                    subtree_count, lanes, d_partial);
            }
            status = cudaGetLastError();
        }
        if (status == cudaSuccess) {
            barycentric_reduce_kernel<<<blocks_for(total_count), THREADS, 0, stream>>>(
                d_partial, lanes, total_count, d_results);
            status = cudaGetLastError();
        }
    }
    std::vector<uint64_t> h_results(total_count);
    if (status == cudaSuccess) {
        status = cudaMemcpyAsync(h_results.data(), d_results, total_count * sizeof(uint64_t),
                                 cudaMemcpyDeviceToHost, stream);
    }
    if (d_descs) (void)cudaFreeAsync(d_descs, stream);
    if (d_points) (void)cudaFreeAsync(d_points, stream);
    if (d_weights) (void)cudaFreeAsync(d_weights, stream);
    if (d_partial) (void)cudaFreeAsync(d_partial, stream);
    if (d_results) (void)cudaFreeAsync(d_results, stream);
    const cudaError_t sync = cudaStreamSynchronize(stream);
    if (status == cudaSuccess) status = sync;
    if (status == cudaSuccess) {
        for (size_t m = 0; m < matrix_count; ++m) {
            const MatrixSpan& sp = spans[m];
            const size_t row_words = sp.width * coset_size;
            const size_t vc_offset = sp.col_offset * coset_size;
            for (size_t q = 0; q < subtree_count; ++q) {
                memcpy(sp.out + q * row_words,
                       h_results.data() + q * total_virtual_width + vc_offset,
                       row_words * sizeof(uint64_t));
            }
        }
    }
    return static_cast<int>(status);
}

// Alpha-combined 1x traces for the FRI reduction of regenerated LDEs. A
// reduction adds offset * (y - sum_c w_c M_c(X)) / (X - z) for each matrix M
// opened at z; the LDE is linear and maps a constant column to itself, so
// sum over the matrices opened at z of offset * (sum_c w_c M_c - y) is the
// LDE of the same combination of 1x traces, and one transform of that
// extension column per point replaces a transform of every column.
namespace {

template <typename Ext>
__global__ void fri_combine_trace_kernel(const uint64_t* __restrict__ trace, size_t rows,
                                         size_t width, size_t col_stride,
                                         const Ext* __restrict__ weights,
                                         const Ext* __restrict__ offsets,
                                         const Ext* __restrict__ ys,
                                         const size_t* __restrict__ slots, size_t terms,
                                         Ext* __restrict__ combined,
                                         size_t height, size_t row_start, uint64_t ext_w) {
    using Ops = ExtOps<Ext>;
    for (size_t row = blockIdx.x * size_t(blockDim.x) + threadIdx.x; row < rows;
         row += size_t(gridDim.x) * blockDim.x) {
        Ext g = Ops::zero();
        if (col_stride != 0) {
            for (size_t column = 0; column < width; ++column) {
                g = Ops::fmadd_base(g, weights[column], __ldg(trace + column * col_stride + row));
            }
        } else {
            const uint64_t* values = trace + row * width;
            for (size_t column = 0; column < width; ++column) {
                g = Ops::fmadd_base(g, weights[column], __ldg(values + column));
            }
        }
        for (size_t term = 0; term < terms; ++term) {
            Ext* out = combined + slots[term] * height + row_start + row;
            *out = Ops::add(*out, Ops::mul(offsets[term], Ops::sub(g, ys[term]), ext_w));
        }
    }
}

template <typename Ext>
int fri_combine_traces_impl(int device_id, uint64_t ext_w, size_t height, size_t matrix_count,
                            const uint64_t* const* traces, const size_t* widths,
                            const uint64_t* weights, size_t weight_count,
                            const size_t* term_counts, const size_t* term_slots,
                            const uint64_t* term_offsets, const uint64_t* term_ys,
                            size_t slot_count, uint64_t* out) {
    constexpr size_t D = ExtOps<Ext>::D;
    if (!is_power_of_two(height) || matrix_count == 0 || slot_count == 0 || !traces ||
        !widths || !weights || !term_counts || !term_slots || !term_offsets || !term_ys || !out) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    size_t total_terms = 0;
    size_t max_width = 0;
    for (size_t m = 0; m < matrix_count; ++m) {
        if (widths[m] == 0 || widths[m] > weight_count || traces[m] == nullptr)
            return static_cast<int>(cudaErrorInvalidValue);
        total_terms += term_counts[m];
        if (widths[m] > max_width) max_width = widths[m];
    }
    for (size_t t = 0; t < total_terms; ++t) {
        if (term_slots[t] >= slot_count) return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    constexpr size_t CHUNK_BYTES = size_t(256) << 20;
    size_t chunk_rows = height;
    while (chunk_rows > 1 && chunk_rows * max_width * sizeof(uint64_t) > CHUNK_BYTES) chunk_rows >>= 1;

    const cudaStream_t stream = cudaStreamPerThread;
    cudaStream_t copy_stream = nullptr;
    cudaEvent_t copied[2] = {nullptr, nullptr};
    cudaEvent_t consumed[2] = {nullptr, nullptr};
    uint64_t* d_trace[2] = {nullptr, nullptr};
    Ext* d_weights = nullptr;
    Ext* d_offsets = nullptr;
    Ext* d_ys = nullptr;
    size_t* d_slots = nullptr;
    Ext* d_combined = nullptr;
    status = cudaStreamCreateWithFlags(&copy_stream, cudaStreamNonBlocking);
    for (int i = 0; i < 2 && status == cudaSuccess; ++i) {
        status = cudaEventCreateWithFlags(&copied[i], cudaEventDisableTiming);
        if (status == cudaSuccess)
            status = cudaEventCreateWithFlags(&consumed[i], cudaEventDisableTiming);
        if (status == cudaSuccess)
            status = cudaMalloc(reinterpret_cast<void**>(&d_trace[i]),
                                chunk_rows * max_width * sizeof(uint64_t));
    }
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_weights), weight_count * sizeof(Ext));
    if (status == cudaSuccess && total_terms) {
        status = cudaMalloc(reinterpret_cast<void**>(&d_offsets), total_terms * sizeof(Ext));
        if (status == cudaSuccess)
            status = cudaMalloc(reinterpret_cast<void**>(&d_ys), total_terms * sizeof(Ext));
        if (status == cudaSuccess)
            status = cudaMalloc(reinterpret_cast<void**>(&d_slots), total_terms * sizeof(size_t));
    }
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_combined), slot_count * height * sizeof(Ext));
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_weights, weights, weight_count * sizeof(Ext),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess && total_terms) {
        status = cudaMemcpyAsync(d_offsets, term_offsets, total_terms * sizeof(Ext),
                                 cudaMemcpyHostToDevice, stream);
        if (status == cudaSuccess)
            status = cudaMemcpyAsync(d_ys, term_ys, total_terms * sizeof(Ext),
                                     cudaMemcpyHostToDevice, stream);
        if (status == cudaSuccess)
            status = cudaMemcpyAsync(d_slots, term_slots, total_terms * sizeof(size_t),
                                     cudaMemcpyHostToDevice, stream);
    }
    if (status == cudaSuccess)
        status = cudaMemsetAsync(d_combined, 0, slot_count * height * sizeof(Ext), stream);
    for (int i = 0; i < 2 && status == cudaSuccess; ++i) status = cudaEventRecord(consumed[i], stream);

    // Every (matrix, chunk) pair in order; the copy of the next pair overlaps
    // the arithmetic on the current one.
    const size_t chunks = height / chunk_rows;
    const size_t steps = matrix_count * chunks;
    auto upload = [&](size_t step) -> cudaError_t {
        const size_t m = step / chunks, chunk = step % chunks;
        const int slot = static_cast<int>(step & 1);
        cudaError_t s = cudaStreamWaitEvent(copy_stream, consumed[slot], 0);
        if (s == cudaSuccess)
            s = cudaMemcpyAsync(d_trace[slot], traces[m] + chunk * chunk_rows * widths[m],
                                chunk_rows * widths[m] * sizeof(uint64_t), cudaMemcpyHostToDevice,
                                copy_stream);
        if (s == cudaSuccess) s = cudaEventRecord(copied[slot], copy_stream);
        return s;
    };
    size_t first_term = 0;
    if (status == cudaSuccess && steps) status = upload(0);
    for (size_t step = 0; status == cudaSuccess && step < steps; ++step) {
        const size_t m = step / chunks, chunk = step % chunks;
        const int slot = static_cast<int>(step & 1);
        if (step + 1 < steps) status = upload(step + 1);
        if (status == cudaSuccess) status = cudaStreamWaitEvent(stream, copied[slot], 0);
        if (status == cudaSuccess && term_counts[m]) {
            fri_combine_trace_kernel<Ext><<<blocks_for(chunk_rows), THREADS, 0, stream>>>(
                d_trace[slot], chunk_rows, widths[m], 0, d_weights, d_offsets + first_term,
                d_ys + first_term, d_slots + first_term, term_counts[m], d_combined, height,
                chunk * chunk_rows, ext_w);
            status = cudaGetLastError();
        }
        if (status == cudaSuccess) status = cudaEventRecord(consumed[slot], stream);
        if (chunk + 1 == chunks) first_term += term_counts[m];
    }
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(out, d_combined, slot_count * height * sizeof(Ext),
                                 cudaMemcpyDeviceToHost, stream);
    const cudaError_t sync = cudaStreamSynchronize(stream);
    if (status == cudaSuccess) status = sync;
    if (copy_stream != nullptr) {
        const cudaError_t copy_sync = cudaStreamSynchronize(copy_stream);
        if (status == cudaSuccess) status = copy_sync;
        cudaStreamDestroy(copy_stream);
    }
    for (int i = 0; i < 2; ++i) {
        cudaFree(d_trace[i]);
        if (copied[i] != nullptr) cudaEventDestroy(copied[i]);
        if (consumed[i] != nullptr) cudaEventDestroy(consumed[i]);
    }
    cudaFree(d_weights);
    cudaFree(d_offsets);
    cudaFree(d_ys);
    cudaFree(d_slots);
    cudaFree(d_combined);
    (void)D;
    return static_cast<int>(status);
}

template <typename Ext>
int fri_combine_device_traces_impl(
    int device_id, uint64_t ext_w, size_t height, size_t matrix_count,
    const void* const* trace_handles, const uint64_t* weights, size_t weight_count,
    const size_t* term_counts, const size_t* term_slots, const uint64_t* term_offsets,
    const uint64_t* term_ys, size_t slot_count, uint64_t* out) {
    constexpr size_t D = ExtOps<Ext>::D;
    if (!is_power_of_two(height) || matrix_count == 0 || slot_count == 0 || !trace_handles ||
        !weights || !term_counts || !term_slots || !term_offsets || !term_ys || !out) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    size_t total_terms = 0;
    for (size_t m = 0; m < matrix_count; ++m) {
        const auto* src = static_cast<const ResidentLde*>(trace_handles[m]);
        if (src == nullptr || src->trace_values == nullptr || src->trace_height != height ||
            src->width == 0 || src->width > weight_count) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        total_terms += term_counts[m];
    }
    for (size_t t = 0; t < total_terms; ++t) {
        if (term_slots[t] >= slot_count) return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    const cudaStream_t stream = cudaStreamPerThread;
    Ext* d_weights = nullptr;
    Ext* d_offsets = nullptr;
    Ext* d_ys = nullptr;
    size_t* d_slots = nullptr;
    Ext* d_combined = nullptr;
    status = cudaMalloc(reinterpret_cast<void**>(&d_weights), weight_count * sizeof(Ext));
    if (status == cudaSuccess && total_terms) {
        status = cudaMalloc(reinterpret_cast<void**>(&d_offsets), total_terms * sizeof(Ext));
        if (status == cudaSuccess)
            status = cudaMalloc(reinterpret_cast<void**>(&d_ys), total_terms * sizeof(Ext));
        if (status == cudaSuccess)
            status = cudaMalloc(reinterpret_cast<void**>(&d_slots), total_terms * sizeof(size_t));
    }
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_combined), slot_count * height * sizeof(Ext));
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_weights, weights, weight_count * sizeof(Ext),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess && total_terms) {
        status = cudaMemcpyAsync(d_offsets, term_offsets, total_terms * sizeof(Ext),
                                 cudaMemcpyHostToDevice, stream);
        if (status == cudaSuccess)
            status = cudaMemcpyAsync(d_ys, term_ys, total_terms * sizeof(Ext),
                                     cudaMemcpyHostToDevice, stream);
        if (status == cudaSuccess)
            status = cudaMemcpyAsync(d_slots, term_slots, total_terms * sizeof(size_t),
                                     cudaMemcpyHostToDevice, stream);
    }
    if (status == cudaSuccess)
        status = cudaMemsetAsync(d_combined, 0, slot_count * height * sizeof(Ext), stream);

    size_t first_term = 0;
    for (size_t m = 0; status == cudaSuccess && m < matrix_count; ++m) {
        const auto* src = static_cast<const ResidentLde*>(trace_handles[m]);
        if (term_counts[m]) {
            fri_combine_trace_kernel<Ext><<<blocks_for(height), THREADS, 0, stream>>>(
                src->trace_values, height, src->width, src->trace_col_stride, d_weights,
                d_offsets + first_term, d_ys + first_term, d_slots + first_term, term_counts[m],
                d_combined, height, 0, ext_w);
            status = cudaGetLastError();
            first_term += term_counts[m];
        }
    }
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(out, d_combined, slot_count * height * sizeof(Ext),
                                 cudaMemcpyDeviceToHost, stream);
    const cudaError_t sync = cudaStreamSynchronize(stream);
    if (status == cudaSuccess) status = sync;
    cudaFree(d_weights);
    cudaFree(d_offsets);
    cudaFree(d_ys);
    cudaFree(d_slots);
    cudaFree(d_combined);
    (void)D;
    return static_cast<int>(status);
}

}  // namespace

// For matrices of one height and one LDE shift, writes slot_count combined
// extension columns: out[(s * height + row) * D + i] is coordinate i of
// sum over the terms t with term_slots[t] == s of
//   term_offsets[t] * (sum_c weights[c] * trace_m[row][c] - term_ys[t]),
// where term t belongs to the matrix whose term_counts range holds it.
extern "C" int multi_stark_cuda_fri_combine_traces(
    int device_id, size_t ext_degree, uint64_t ext_w, size_t height, size_t matrix_count,
    const uint64_t* const* traces, const size_t* widths, const uint64_t* weights,
    size_t weight_count, const size_t* term_counts, const size_t* term_slots,
    const uint64_t* term_offsets, const uint64_t* term_ys, size_t slot_count, uint64_t* out) {
    switch (ext_degree) {
    case 2:
        return fri_combine_traces_impl<Ext2>(device_id, ext_w, height, matrix_count, traces,
                                             widths, weights, weight_count, term_counts,
                                             term_slots, term_offsets, term_ys, slot_count, out);
    case 3:
        return fri_combine_traces_impl<Ext3>(device_id, ext_w, height, matrix_count, traces,
                                             widths, weights, weight_count, term_counts,
                                             term_slots, term_offsets, term_ys, slot_count, out);
    case 5:
        return fri_combine_traces_impl<Ext5>(device_id, ext_w, height, matrix_count, traces,
                                             widths, weights, weight_count, term_counts,
                                             term_slots, term_offsets, term_ys, slot_count, out);
    default:
        return static_cast<int>(cudaErrorInvalidValue);
    }
}

extern "C" int multi_stark_cuda_fri_combine_device_traces(
    int device_id, size_t ext_degree, uint64_t ext_w, size_t height, size_t matrix_count,
    const void* const* trace_handles, const uint64_t* weights, size_t weight_count,
    const size_t* term_counts, const size_t* term_slots, const uint64_t* term_offsets,
    const uint64_t* term_ys, size_t slot_count, uint64_t* out) {
    switch (ext_degree) {
    case 2:
        return fri_combine_device_traces_impl<Ext2>(
            device_id, ext_w, height, matrix_count, trace_handles, weights, weight_count,
            term_counts, term_slots, term_offsets, term_ys, slot_count, out);
    case 3:
        return fri_combine_device_traces_impl<Ext3>(
            device_id, ext_w, height, matrix_count, trace_handles, weights, weight_count,
            term_counts, term_slots, term_offsets, term_ys, slot_count, out);
    case 5:
        return fri_combine_device_traces_impl<Ext5>(
            device_id, ext_w, height, matrix_count, trace_handles, weights, weight_count,
            term_counts, term_slots, term_offsets, term_ys, slot_count, out);
    default:
        return static_cast<int>(cudaErrorInvalidValue);
    }
}

namespace {

template <typename Ext>
__global__ void fri_sub_row0_kernel(Ext* slot_base, Ext sub_val) {
    using Ops = ExtOps<Ext>;
    if (blockIdx.x == 0 && threadIdx.x == 0) {
        slot_base[0] = Ops::sub(slot_base[0], sub_val);
    }
}

template <typename Ext>
int fri_combine_device_traces_resident_impl(
    int device_id, uint64_t ext_w, size_t height, size_t matrix_count,
    const void* const* trace_handles, const uint64_t* weights, size_t weight_count,
    const size_t* term_counts, const size_t* term_slots, const uint64_t* term_offsets,
    const uint64_t* term_ys, const uint64_t* row0_sub, size_t slot_count,
    void** out_handles) {
    constexpr size_t D = ExtOps<Ext>::D;
    if (!is_power_of_two(height) || matrix_count == 0 || slot_count == 0 || !trace_handles ||
        !weights || !term_counts || !term_slots || !term_offsets || !term_ys || !out_handles) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    size_t total_terms = 0;
    for (size_t m = 0; m < matrix_count; ++m) {
        const auto* src = static_cast<const ResidentLde*>(trace_handles[m]);
        if (src == nullptr || src->trace_values == nullptr || src->trace_height != height ||
            src->width == 0 || src->width > weight_count) {
            return static_cast<int>(cudaErrorInvalidValue);
        }
        total_terms += term_counts[m];
    }
    for (size_t t = 0; t < total_terms; ++t) {
        if (term_slots[t] >= slot_count) return static_cast<int>(cudaErrorInvalidValue);
    }
    for (size_t s = 0; s < slot_count; ++s) out_handles[s] = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    const cudaStream_t stream = cudaStreamPerThread;
    Ext* d_weights = nullptr;
    Ext* d_offsets = nullptr;
    Ext* d_ys = nullptr;
    size_t* d_slots = nullptr;
    Ext* d_combined = nullptr;
    status = cudaMalloc(reinterpret_cast<void**>(&d_weights), weight_count * sizeof(Ext));
    if (status == cudaSuccess && total_terms) {
        status = cudaMalloc(reinterpret_cast<void**>(&d_offsets), total_terms * sizeof(Ext));
        if (status == cudaSuccess)
            status = cudaMalloc(reinterpret_cast<void**>(&d_ys), total_terms * sizeof(Ext));
        if (status == cudaSuccess)
            status = cudaMalloc(reinterpret_cast<void**>(&d_slots), total_terms * sizeof(size_t));
    }
    if (status == cudaSuccess)
        status = cudaMalloc(reinterpret_cast<void**>(&d_combined), slot_count * height * sizeof(Ext));
    if (status == cudaSuccess)
        status = cudaMemcpyAsync(d_weights, weights, weight_count * sizeof(Ext),
                                 cudaMemcpyHostToDevice, stream);
    if (status == cudaSuccess && total_terms) {
        status = cudaMemcpyAsync(d_offsets, term_offsets, total_terms * sizeof(Ext),
                                 cudaMemcpyHostToDevice, stream);
        if (status == cudaSuccess)
            status = cudaMemcpyAsync(d_ys, term_ys, total_terms * sizeof(Ext),
                                     cudaMemcpyHostToDevice, stream);
        if (status == cudaSuccess)
            status = cudaMemcpyAsync(d_slots, term_slots, total_terms * sizeof(size_t),
                                     cudaMemcpyHostToDevice, stream);
    }
    if (status == cudaSuccess)
        status = cudaMemsetAsync(d_combined, 0, slot_count * height * sizeof(Ext), stream);

    size_t first_term = 0;
    for (size_t m = 0; status == cudaSuccess && m < matrix_count; ++m) {
        const auto* src = static_cast<const ResidentLde*>(trace_handles[m]);
        if (term_counts[m]) {
            fri_combine_trace_kernel<Ext><<<blocks_for(height), THREADS, 0, stream>>>(
                src->trace_values, height, src->width, src->trace_col_stride, d_weights,
                d_offsets + first_term, d_ys + first_term, d_slots + first_term, term_counts[m],
                d_combined, height, 0, ext_w);
            status = cudaGetLastError();
            first_term += term_counts[m];
        }
    }
    std::vector<ResidentLde*> created(slot_count, nullptr);
    const size_t slot_bytes = height * sizeof(Ext);
    for (size_t s = 0; status == cudaSuccess && s < slot_count; ++s) {
        if (row0_sub != nullptr) {
            Ext sub{};
            memcpy(&sub, row0_sub + s * D, sizeof(Ext));
            fri_sub_row0_kernel<Ext><<<1, 1, 0, stream>>>(d_combined + s * height, sub);
            status = cudaGetLastError();
        }
        ResidentLde* lde = nullptr;
        if (status == cudaSuccess) status = create_resident_lde(&lde);
        if (status == cudaSuccess) {
            lde->height = height;
            lde->width = D;
            lde->trace_height = height;
            status = cuda_malloc_retry_trim(
                device_id, reinterpret_cast<void**>(&lde->trace_values), slot_bytes);
            if (status == cudaSuccess) {
                status = cudaMemcpyAsync(lde->trace_values, d_combined + s * height, slot_bytes,
                                         cudaMemcpyDeviceToDevice, stream);
            }
            created[s] = lde;
        }
    }
    const cudaError_t sync = cudaStreamSynchronize(stream);
    if (status == cudaSuccess) status = sync;
    cudaFree(d_weights);
    cudaFree(d_offsets);
    cudaFree(d_ys);
    cudaFree(d_slots);
    cudaFree(d_combined);
    if (status != cudaSuccess) {
        for (auto* lde : created) {
            if (lde != nullptr) destroy_resident_lde(lde);
        }
        return static_cast<int>(status);
    }
    for (size_t s = 0; s < slot_count; ++s) {
        out_handles[s] = created[s];
    }
    return static_cast<int>(cudaSuccess);
}

}  // namespace

// Device-resident variant of `multi_stark_cuda_fri_combine_device_traces`:
// returns `slot_count` trace-only `ResidentLde` handles directly on GPU (zero D2H/H2D).
extern "C" int multi_stark_cuda_fri_combine_device_traces_resident(
    int device_id, size_t ext_degree, uint64_t ext_w, size_t height, size_t matrix_count,
    const void* const* trace_handles, const uint64_t* weights, size_t weight_count,
    const size_t* term_counts, const size_t* term_slots, const uint64_t* term_offsets,
    const uint64_t* term_ys, const uint64_t* row0_sub, size_t slot_count,
    void** out_handles) {
    switch (ext_degree) {
    case 2:
        return fri_combine_device_traces_resident_impl<Ext2>(
            device_id, ext_w, height, matrix_count, trace_handles, weights, weight_count,
            term_counts, term_slots, term_offsets, term_ys, row0_sub, slot_count, out_handles);
    case 3:
        return fri_combine_device_traces_resident_impl<Ext3>(
            device_id, ext_w, height, matrix_count, trace_handles, weights, weight_count,
            term_counts, term_slots, term_offsets, term_ys, row0_sub, slot_count, out_handles);
    case 5:
        return fri_combine_device_traces_resident_impl<Ext5>(
            device_id, ext_w, height, matrix_count, trace_handles, weights, weight_count,
            term_counts, term_slots, term_offsets, term_ys, row0_sub, slot_count, out_handles);
    default:
        return static_cast<int>(cudaErrorInvalidValue);
    }
}

namespace {

__global__ void gather_trace_columns_kernel(
    const uint64_t* __restrict__ trace, uint64_t* __restrict__ out,
    size_t rows, size_t width, size_t column_start, size_t columns) {
    const size_t total = rows * columns;
    for (size_t index = blockIdx.x * size_t(blockDim.x) + threadIdx.x; index < total;
         index += size_t(gridDim.x) * blockDim.x) {
        const size_t row = index / columns;
        const size_t column = index - row * columns;
        out[index] = trace[row * width + column_start + column];
    }
}

}  // namespace

// Uploads a row-major trace into a handle that holds only the trace, for
// regenerating LDE row blocks from it without uploading it again.
extern "C" int multi_stark_cuda_trace_upload(
    int device_id, void** handle, const uint64_t* host, size_t height, size_t width) {
    if (handle == nullptr || host == nullptr || height == 0 || width == 0 ||
        !product_fits(height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    ResidentLde* lde = nullptr;
    status = create_resident_lde(&lde);
    if (status != cudaSuccess) return static_cast<int>(status);
    lde->height = height;
    lde->width = width;
    const size_t bytes = height * width * sizeof(uint64_t);
    status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&lde->trace_values), bytes);
    if (status == cudaSuccess) {
        lde->trace_height = height;
        status = staged_upload(lde->trace_values, host, bytes);
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    if (status != cudaSuccess) {
        destroy_resident_lde(lde);
        return static_cast<int>(status);
    }
    *handle = lde;
    return static_cast<int>(cudaSuccess);
}

// Generates a 1x row-major trace directly into GPU memory via `writer` into a
// trace-only `ResidentLde` handle (zero host allocation and zero PCIe upload).
extern "C" int multi_stark_cuda_trace_generate(
    int device_id, void** handle, size_t height, size_t width,
    void* context, TraceWriter writer) {
    if (handle == nullptr || context == nullptr || writer == nullptr ||
        !is_power_of_two(height) || width == 0 || !product_fits(height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    ResidentLde* lde = nullptr;
    status = create_resident_lde(&lde);
    if (status != cudaSuccess) return static_cast<int>(status);
    lde->height = height;
    lde->width = width;
    const size_t bytes = height * width * sizeof(uint64_t);
    status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&lde->trace_values), bytes);
    if (status == cudaSuccess) {
        lde->trace_height = height;
        status = static_cast<cudaError_t>(
            writer(context, device_id, lde->trace_values, 0, height));
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    if (status != cudaSuccess) {
        destroy_resident_lde(lde);
        return static_cast<int>(status);
    }
    *handle = lde;
    return static_cast<int>(cudaSuccess);
}

// Takes ownership of an existing 1x device allocation (`dev_ptr`) and wraps it
// into a trace-only `ResidentLde` handle with zero copy. On error, `dev_ptr`
// remains owned by the caller.
extern "C" int multi_stark_cuda_trace_from_device_1x(
    int device_id, void** handle, uint64_t* dev_ptr, size_t height, size_t width) {
    if (handle == nullptr || dev_ptr == nullptr || !is_power_of_two(height) ||
        width == 0 || !product_fits(height, width)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    ResidentLde* lde = nullptr;
    status = create_resident_lde(&lde);
    if (status != cudaSuccess) return static_cast<int>(status);
    lde->height = height;
    lde->width = width;
    lde->trace_height = height;
    lde->trace_values = dev_ptr;
    *handle = lde;
    return static_cast<int>(cudaSuccess);
}

// The coset LDE of columns `column_start .. column_start + columns` of a
// trace held by `trace_handle` (from `multi_stark_cuda_trace_upload`),
// identical to `multi_stark_cuda_coset_lde_create` over those columns of the
// host trace, without a retained trace.
extern "C" int multi_stark_cuda_coset_lde_from_trace(
    int device_id, void** handle, const void* trace_handle, size_t column_start,
    size_t columns, size_t added_bits, const MultiStarkNttPlan* plan) {
    const auto* source = static_cast<const ResidentLde*>(trace_handle);
    if (handle == nullptr || source == nullptr || source->trace_values == nullptr ||
        plan == nullptr || plan->shift_powers == nullptr || columns == 0 ||
        column_start > source->width || columns > source->width - column_start ||
        added_bits >= sizeof(size_t) * 8) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    const size_t height = source->trace_height;
    if (!is_power_of_two(height) || height > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t extended_height = height << added_bits;
    if (!product_fits(extended_height, columns)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    ResidentLde* lde = nullptr;
    status = create_resident_lde(&lde);
    if (status != cudaSuccess) return static_cast<int>(status);
    lde->height = extended_height;
    lde->width = columns;
    status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&lde->values),
                                    extended_height * columns * sizeof(uint64_t));
    const uint64_t* input = source->trace_values;
    uint64_t* gathered = nullptr;
    if (status == cudaSuccess && columns != source->width) {
        status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&gathered),
                                        height * columns * sizeof(uint64_t));
        if (status == cudaSuccess) {
            const size_t total = height * columns;
            const unsigned threads = 256;
            const size_t blocks = std::min<size_t>((total + threads - 1) / threads, 65535 * 8);
            gather_trace_columns_kernel<<<static_cast<unsigned>(blocks), threads, 0,
                                          cudaStreamPerThread>>>(
                source->trace_values, gathered, height, source->width, column_start, columns);
            status = cudaGetLastError();
            input = gathered;
        }
    }
    if (status == cudaSuccess) {
        status = coset_lde(device_id, input, lde->values, height, columns, extended_height, plan);
    }
    if (status == cudaSuccess) status = cudaStreamSynchronize(cudaStreamPerThread);
    if (gathered != nullptr) {
        if (status != cudaSuccess) (void)cudaStreamSynchronize(cudaStreamPerThread);
        cudaFree(gathered);
    }
    if (status != cudaSuccess) {
        destroy_resident_lde(lde);
        return static_cast<int>(status);
    }
    *handle = lde;
    return static_cast<int>(cudaSuccess);
}

// Converts a 1x evaluation-basis trace handle into a new 1x shifted-coefficient
// trace handle (`row r = shift^r * IDFT(trace)[r]`) in ONE IDFT pass so
// multi-block `RecomputeLde` runs forward-only shifted NTTs across all blocks.
extern "C" int multi_stark_cuda_trace_to_shifted_coeffs(
    int device_id, void** handle, const void* trace_handle,
    const MultiStarkNttPlan* plan) {
    const auto* source = static_cast<const ResidentLde*>(trace_handle);
    if (handle == nullptr || source == nullptr || source->trace_values == nullptr ||
        plan == nullptr || plan->shift_powers == nullptr ||
        !plan_matches(plan, source->trace_height, source->width, source->trace_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    const size_t height = source->trace_height;
    const size_t width = source->width;
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    const uint64_t* powers = nullptr;
    status = plan_constants(device_id, plan, &powers);
    if (status != cudaSuccess) return static_cast<int>(status);
    ResidentLde* out = nullptr;
    status = create_resident_lde(&out);
    if (status != cudaSuccess) return static_cast<int>(status);
    out->height = height;
    out->width = width;
    out->trace_height = height;
    out->trace_col_stride = height;
    status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&out->trace_values),
                                    height * width * sizeof(uint64_t));
    if (status == cudaSuccess) {
        status = static_cast<cudaError_t>(multi_stark_sppark_idft_shift_colmajor(
            device_id, source->trace_values, out->trace_values, plan, powers));
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    if (status != cudaSuccess) {
        destroy_resident_lde(out);
        return static_cast<int>(status);
    }
    *handle = out;
    return static_cast<int>(cudaSuccess);
}

// In-place variant of `multi_stark_cuda_trace_to_shifted_coeffs`: prefers
// allocating a fresh column-major buffer and freeing the old row-major trace
// (eliminating `scatter_panel` AND future `gather_scale_zero_tiles` across all
// 8 coset blocks!), falling back to true zero-extra-VRAM row-major in-place on
// tight VRAM.
extern "C" int multi_stark_cuda_trace_to_shifted_coeffs_in_place(
    int device_id, void* trace_handle, const MultiStarkNttPlan* plan) {
    auto* source = static_cast<ResidentLde*>(trace_handle);
    if (source == nullptr || source->trace_values == nullptr || plan == nullptr ||
        plan->shift_powers == nullptr ||
        !plan_matches(plan, source->trace_height, source->width, source->trace_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (source->trace_col_stride != 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    const uint64_t* powers = nullptr;
    status = plan_constants(device_id, plan, &powers);
    if (status == cudaSuccess) {
        const size_t height = source->trace_height;
        const size_t bytes = height * source->width * sizeof(uint64_t);
        uint64_t* cm_buf = nullptr;
        if (cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&cm_buf), bytes) ==
                cudaSuccess) {
            status = static_cast<cudaError_t>(multi_stark_sppark_idft_shift_colmajor(
                device_id, source->trace_values, cm_buf, plan, powers));
            if (status == cudaSuccess) {
                uint64_t* old_buf = source->trace_values;
                source->trace_values = cm_buf;
                source->trace_col_stride = height;
                cm_buf = nullptr;
                const cudaError_t freed = cudaFree(old_buf);
                if (status == cudaSuccess) status = freed;
            } else {
                (void)cudaFree(cm_buf);
                cm_buf = nullptr;
                // Clear transient OOM and retry true in-place row-major path.
                (void)cudaGetLastError();
                status = static_cast<cudaError_t>(multi_stark_sppark_idft_shift(
                    device_id, source->trace_values, source->trace_values, plan, powers));
            }
        } else {
            (void)cudaGetLastError();
            status = static_cast<cudaError_t>(multi_stark_sppark_idft_shift(
                device_id, source->trace_values, source->trace_values, plan, powers));
        }
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    return static_cast<int>(status);
}

// Forward-only coset-block LDE of columns `column_start .. column_start + columns`
// of shifted polynomial coefficients held by `trace_handle` (from
// `multi_stark_cuda_trace_upload` or `multi_stark_cuda_trace_to_shifted_coeffs`).
// Fuses column gather, precomputed `relative_shift^r` row scaling, zero-padding,
// forward NTT, and scatter into a single column-panel pass.
extern "C" int multi_stark_cuda_shifted_coeffs_from_trace(
    int device_id, void** handle, const void* trace_handle, size_t column_start,
    size_t columns, size_t added_bits, uint64_t relative_shift,
    const MultiStarkNttPlan* lde_plan) {
    const auto* source = static_cast<const ResidentLde*>(trace_handle);
    if (handle == nullptr || source == nullptr || source->trace_values == nullptr ||
        lde_plan == nullptr || columns == 0 ||
        column_start > source->width || columns > source->width - column_start ||
        added_bits >= sizeof(size_t) * 8) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    const size_t coeff_height = source->trace_height;
    if (!is_power_of_two(coeff_height) || coeff_height > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t lde_height = coeff_height << added_bits;
    if (!product_fits(lde_height, columns) ||
        !plan_matches(lde_plan, lde_height, columns, lde_height) ||
        lde_plan->shift_powers != nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    ResidentLde* lde = nullptr;
    status = create_resident_lde(&lde);
    if (status != cudaSuccess) return static_cast<int>(status);
    lde->height = lde_height;
    lde->width = columns;
    status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&lde->values),
                                    lde_height * columns * sizeof(uint64_t));
    uint64_t* d_powers = nullptr;
    if (status == cudaSuccess) {
        status = build_relative_shift_powers(coeff_height, relative_shift, &d_powers);
    }
    if (status == cudaSuccess) {
        status = static_cast<cudaError_t>(multi_stark_sppark_shifted_forward_ex(
            device_id, source->trace_values, coeff_height, source->width,
            source->trace_col_stride, column_start, lde->values, lde_plan, d_powers));
    }
    if (d_powers != nullptr) {
        const cudaError_t freed = cudaFree(d_powers);
        if (status == cudaSuccess) status = freed;
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    if (status != cudaSuccess) {
        destroy_resident_lde(lde);
        return static_cast<int>(status);
    }
    *handle = lde;
    return static_cast<int>(cudaSuccess);
}

// Column-major output variant of `multi_stark_cuda_shifted_coeffs_from_trace`:
// computes the forward NTT directly in-place inside `lde->values` (`columns * p_stride`
// elements, `lde->col_stride = p_stride`), eliminating `panel` scratch allocation,
// `scatter_tiles`, and (when `source->trace_col_stride != 0`) `gather_scale_zero_tiles`!
extern "C" int multi_stark_cuda_shifted_coeffs_from_trace_colmajor(
    int device_id, void** handle, const void* trace_handle, size_t column_start,
    size_t columns, size_t added_bits, uint64_t relative_shift,
    const MultiStarkNttPlan* lde_plan) {
    const auto* source = static_cast<const ResidentLde*>(trace_handle);
    if (handle == nullptr || source == nullptr || source->trace_values == nullptr ||
        lde_plan == nullptr || columns == 0 ||
        column_start > source->width || columns > source->width - column_start ||
        added_bits >= sizeof(size_t) * 8) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    *handle = nullptr;
    const size_t coeff_height = source->trace_height;
    if (!is_power_of_two(coeff_height) || coeff_height > (SIZE_MAX >> added_bits)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t lde_height = coeff_height << added_bits;
    const size_t p_stride = multi_stark_sppark_padded_column_stride(lde_height);
    if (!product_fits(p_stride, columns) ||
        !plan_matches(lde_plan, lde_height, columns, lde_height) ||
        lde_plan->shift_powers != nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device_id);
    if (status != cudaSuccess) return static_cast<int>(status);
    ResidentLde* lde = nullptr;
    status = create_resident_lde(&lde);
    if (status != cudaSuccess) return static_cast<int>(status);
    lde->height = lde_height;
    lde->width = columns;
    lde->col_stride = p_stride;
    status = cuda_malloc_retry_trim(device_id, reinterpret_cast<void**>(&lde->values),
                                    p_stride * columns * sizeof(uint64_t));
    uint64_t* d_powers = nullptr;
    if (status == cudaSuccess) {
        status = build_relative_shift_powers(coeff_height, relative_shift, &d_powers);
    }
    if (status == cudaSuccess) {
        status = static_cast<cudaError_t>(multi_stark_sppark_shifted_forward_colmajor(
            device_id, source->trace_values, coeff_height, source->width,
            source->trace_col_stride, column_start, lde->values, lde_plan, d_powers));
    }
    if (d_powers != nullptr) {
        const cudaError_t freed = cudaFree(d_powers);
        if (status == cudaSuccess) status = freed;
    }
    if (status == cudaSuccess) {
        status = cudaStreamSynchronize(cudaStreamPerThread);
    }
    if (status != cudaSuccess) {
        destroy_resident_lde(lde);
        return static_cast<int>(status);
    }
    *handle = lde;
    return static_cast<int>(cudaSuccess);
}

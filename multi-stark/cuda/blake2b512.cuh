// SPDX-License-Identifier: MIT OR Apache-2.0
#pragma once

// Exact RFC 7693 `BLAKE2b-512` device & host implementation for Protocol `v7`
// (`F9 00`) and `v7-zk` (`F9 02`).
//
// Matches `multi_stark::p3_adapter::domain_blake2b`,
// `multi_stark::p3_adapter::v7_zk`, and `Cryptix/CertiFRI/P3/{Blake2b,V7Transcript}.lean`
// bit-for-bit:
//   - 64-bit word state `h[8]` (512-bit internal state, 64-byte `[u64; 8]` digests).
//   - 12 rounds with exact RFC 7693 §2.7 `SIGMA` and rotations `(32, 24, 16, 63)`.
//   - RFC 7693 §2.5 `personal[16]` parameter block XORed into `IV[6..7]` (and
//     `p0 = 0x01010040 | (key_len << 8)` XORed into `IV[0]`) for all 15
//     `Blake2bDomain` tags (Plain + 14 `v7`/`v7-zk` domains) + `v7-zk` salt tags.
//   - Single-block 128-byte 2-to-1 Merkle node compression (`left[64] || right[64]`).
//   - Keyed 64-byte `v7-zk` leaf salt derivation (`V7_ZK_LEAF_SALT_BYTES = 64`,
//     `key = salt_seed[32]`, `personal = "ix/v7zk/salt\0\0\0\0"`,
//     `msg = height_u64_le || row_index_u64_le`) with precomputed 1-compression
//     keyed state so every GPU leaf salt costs only a single BLAKE2b compression!
//
// Compiles cleanly under both `nvcc` (device + host passes) and standard C++17
// host compilers (`g++`, `clang++`) for CPU-side KAT parity verification.

#include <stddef.h>
#include <stdint.h>

#if defined(__CUDACC__) || defined(__CUDA__)
#include <cuda_runtime.h>
#define MULTI_STARK_B2B_HD __host__ __device__ __forceinline__
#else
#define MULTI_STARK_B2B_HD inline
#endif

namespace multi_stark_cuda {
namespace v7 {

constexpr size_t V7_DIGEST_WORDS = 8;
constexpr size_t V7_DIGEST_BYTES = 64;
constexpr size_t V7_BLOCK_WORDS = 16;
constexpr size_t V7_BLOCK_BYTES = 128;
constexpr size_t V7_ZK_LEAF_SALT_BYTES = 64;
constexpr size_t V7_ZK_LEAF_SALT_WORDS = 8;
static_assert(V7_ZK_LEAF_SALT_BYTES == 64, "v7-zk leaf salt must be 64 bytes");
static_assert(V7_ZK_LEAF_SALT_WORDS * 8 == V7_ZK_LEAF_SALT_BYTES,
              "v7-zk leaf salt must be an exact multiple of 8 bytes");

// Exact enum matching `multi_stark::p3_adapter::domain_blake2b::Blake2bDomain`
// and `multi_stark::v7_cuda_plan::V7CudaDomain`.
enum class V7Blake2bDomain : uint32_t {
    Plain = 0,
    V7MerkleLeaf = 1,
    V7MerkleCompress = 2,
    V7TranscriptAbsorbSingle = 3,
    V7TranscriptSqueezeSingle = 4,
    V7TranscriptAbsorbBatch = 5,
    V7TranscriptSqueezeBatch = 6,
    V7VerifyingKey = 7,
    V7ZkMerkleLeaf = 8,
    V7ZkMerkleCompress = 9,
    V7ZkTranscriptAbsorbSingle = 10,
    V7ZkTranscriptSqueezeSingle = 11,
    V7ZkTranscriptAbsorbBatch = 12,
    V7ZkTranscriptSqueezeBatch = 13,
    V7ZkVerifyingKey = 14,
    V7Claim = 15,
};

constexpr uint32_t V7_BLAKE2B_DOMAIN_COUNT = 16U;

// RFC 7693 §2.6 initialization vector IV[0..7] as scalar constexprs (usable in
// both host and CUDA device code without ODR-using a host array) plus array
// views for host code and `__device__ __constant__` tables for dynamic device indexing.
constexpr uint64_t BLAKE2B_IV0 = 0x6a09e667f3bcc908ULL;
constexpr uint64_t BLAKE2B_IV1 = 0xbb67ae8584caa73bULL;
constexpr uint64_t BLAKE2B_IV2 = 0x3c6ef372fe94f82bULL;
constexpr uint64_t BLAKE2B_IV3 = 0xa54ff53a5f1d36f1ULL;
constexpr uint64_t BLAKE2B_IV4 = 0x510e527fade682d1ULL;
constexpr uint64_t BLAKE2B_IV5 = 0x9b05688c2b3e6c1fULL;
constexpr uint64_t BLAKE2B_IV6 = 0x1f83d9abfb41bd6bULL;
constexpr uint64_t BLAKE2B_IV7 = 0x5be0cd19137e2179ULL;

constexpr uint64_t BLAKE2B_IV[8] = {
    BLAKE2B_IV0, BLAKE2B_IV1, BLAKE2B_IV2, BLAKE2B_IV3,
    BLAKE2B_IV4, BLAKE2B_IV5, BLAKE2B_IV6, BLAKE2B_IV7,
};

#if defined(__CUDACC__) || defined(__CUDA__)
static __device__ __constant__ uint64_t BLAKE2B_IV_DEV[8] = {
    BLAKE2B_IV0, BLAKE2B_IV1, BLAKE2B_IV2, BLAKE2B_IV3,
    BLAKE2B_IV4, BLAKE2B_IV5, BLAKE2B_IV6, BLAKE2B_IV7,
};

static __device__ __constant__ uint8_t BLAKE2B_SIGMA_DEV[12][16] = {
    { 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15},
    {14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3},
    {11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4},
    { 7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8},
    { 9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13},
    { 2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9},
    {12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11},
    {13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10},
    { 6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5},
    {10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0},
    { 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15},
    {14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3},
};

static __device__ __constant__ uint8_t V7_DOMAIN_PERSONAL_DEV[V7_BLAKE2B_DOMAIN_COUNT][16] = {
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {'i','x','/','v','7','/','m','e','r','k','l','e','/','l','f',0},
    {'i','x','/','v','7','/','m','e','r','k','l','e','/','n','d',0},
    {'i','x','/','v','7','/','f','s','/','a','b','s','/','s','g',0},
    {'i','x','/','v','7','/','f','s','/','s','q','z','/','s','g',0},
    {'i','x','/','v','7','/','f','s','/','a','b','s','/','b','t',0},
    {'i','x','/','v','7','/','f','s','/','s','q','z','/','b','t',0},
    {'i','x','/','v','7','/','v','k','/','d','i','g','e','s','t',0},
    {'i','x','/','v','7','z','k','/','m','r','k','/','l','f',0,0},
    {'i','x','/','v','7','z','k','/','m','r','k','/','n','d',0,0},
    {'i','x','/','v','7','z','k','/','a','b','s','/','s','g',0,0},
    {'i','x','/','v','7','z','k','/','s','q','z','/','s','g',0,0},
    {'i','x','/','v','7','z','k','/','a','b','s','/','b','t',0,0},
    {'i','x','/','v','7','z','k','/','s','q','z','/','b','t',0,0},
    {'i','x','/','v','7','z','k','/','v','k','/','d','i','g','s',0},
    {'i','x','/','v','7','/','c','l','a','i','m','/','d','i','g',0},
};

static __device__ __constant__ uint8_t V7_ZK_SALT_PERSONAL_DEV[16] = {
    'i','x','/','v','7','z','k','/','s','a','l','t',0,0,0,0
};

static __device__ __constant__ uint8_t V7_ZK_CSPRNG_PERSONAL_DEV[16] = {
    'i','x','/','v','7','z','k','/','c','s','p','r','n','g',0,0
};
#endif

// RFC 7693 §2.7 message word permutation schedule SIGMA[0..11][0..15].
constexpr uint8_t BLAKE2B_SIGMA[12][16] = {
    { 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15},
    {14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3},
    {11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4},
    { 7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8},
    { 9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13},
    { 2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9},
    {12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11},
    {13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10},
    { 6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5},
    {10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0},
    { 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15},
    {14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3},
};

// Exact 16-byte RFC 7693 `personal` tags for all 16 `V7Blake2bDomain` values,
// matching `domain_blake2b.rs:Blake2bDomain::personal` byte-for-byte.
constexpr uint8_t V7_DOMAIN_PERSONAL[V7_BLAKE2B_DOMAIN_COUNT][16] = {
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {'i','x','/','v','7','/','m','e','r','k','l','e','/','l','f',0},
    {'i','x','/','v','7','/','m','e','r','k','l','e','/','n','d',0},
    {'i','x','/','v','7','/','f','s','/','a','b','s','/','s','g',0},
    {'i','x','/','v','7','/','f','s','/','s','q','z','/','s','g',0},
    {'i','x','/','v','7','/','f','s','/','a','b','s','/','b','t',0},
    {'i','x','/','v','7','/','f','s','/','s','q','z','/','b','t',0},
    {'i','x','/','v','7','/','v','k','/','d','i','g','e','s','t',0},
    {'i','x','/','v','7','z','k','/','m','r','k','/','l','f',0,0},
    {'i','x','/','v','7','z','k','/','m','r','k','/','n','d',0,0},
    {'i','x','/','v','7','z','k','/','a','b','s','/','s','g',0,0},
    {'i','x','/','v','7','z','k','/','s','q','z','/','s','g',0,0},
    {'i','x','/','v','7','z','k','/','a','b','s','/','b','t',0,0},
    {'i','x','/','v','7','z','k','/','s','q','z','/','b','t',0,0},
    {'i','x','/','v','7','z','k','/','v','k','/','d','i','g','s',0},
    {'i','x','/','v','7','/','c','l','a','i','m','/','d','i','g',0},
};

// Exact 16-byte RFC 7693 `personal` tag for keyed `v7-zk` leaf-salt derivation
// (`v7_zk.rs:V7_ZK_SALT_PERSONAL = *b"ix/v7zk/salt\0\0\0\0"`).
constexpr uint8_t V7_ZK_SALT_PERSONAL[16] = {
    'i','x','/','v','7','z','k','/','s','a','l','t',0,0,0,0
};

// Exact 16-byte RFC 7693 `personal` tag for deterministic public preprocessed
// salt seed (`v7_zk.rs:V7_ZK_PREP_SALT_PERSONAL = *b"ix/v7zk/prepsalt"`).
constexpr uint8_t V7_ZK_PREP_SALT_PERSONAL[16] = {
    'i','x','/','v','7','z','k','/','p','r','e','p','s','a','l','t'
};

// Exact 16-byte RFC 7693 `personal` tag for `v7-zk` CSPRNG expansion
// (`v7_zk.rs:V7_ZK_CSPRNG_PERSONAL = *b"ix/v7zk/csprng\0\0"`).
constexpr uint8_t V7_ZK_CSPRNG_PERSONAL[16] = {
    'i','x','/','v','7','z','k','/','c','s','p','r','n','g',0,0
};

MULTI_STARK_B2B_HD uint64_t b2b_load_le64(const uint8_t* p) {
    return static_cast<uint64_t>(p[0]) |
           (static_cast<uint64_t>(p[1]) << 8) |
           (static_cast<uint64_t>(p[2]) << 16) |
           (static_cast<uint64_t>(p[3]) << 24) |
           (static_cast<uint64_t>(p[4]) << 32) |
           (static_cast<uint64_t>(p[5]) << 40) |
           (static_cast<uint64_t>(p[6]) << 48) |
           (static_cast<uint64_t>(p[7]) << 56);
}

MULTI_STARK_B2B_HD uint64_t b2b_load_le64_partial(const uint8_t* bytes,
                                                  size_t available,
                                                  size_t offset) {
    uint64_t v = 0ULL;
    for (unsigned int b = 0; b < 8; ++b) {
        if (offset + b < available) {
            v |= static_cast<uint64_t>(bytes[offset + b]) << (8U * b);
        }
    }
    return v;
}

MULTI_STARK_B2B_HD void b2b_store_le64(uint8_t* p, uint64_t v) {
    p[0] = static_cast<uint8_t>(v);
    p[1] = static_cast<uint8_t>(v >> 8);
    p[2] = static_cast<uint8_t>(v >> 16);
    p[3] = static_cast<uint8_t>(v >> 24);
    p[4] = static_cast<uint8_t>(v >> 32);
    p[5] = static_cast<uint8_t>(v >> 40);
    p[6] = static_cast<uint8_t>(v >> 48);
    p[7] = static_cast<uint8_t>(v >> 56);
}

MULTI_STARK_B2B_HD uint64_t b2b_rotr64(uint64_t x, unsigned int n) {
    return (x >> n) | (x << (64U - n));
}

// Architecture-tuned 64-bit constant-amount right rotations for BLAKE2b-512
// (`N ∈ {32, 24, 16, 63}`):
//   - N == 32: 0-cost 32-bit register swap `(hi, lo)`
//   - N == 24: 2x PTX `PRMT` (`__byte_perm`)
//   - N == 16: 2x PTX `PRMT` (`__byte_perm`)
//   - N == 63 (= rotl 1): 2x PTX `SHF.L.W` (`__funnelshift_l`)
template <unsigned int N>
MULTI_STARK_B2B_HD uint64_t b2b_rotr64_const(uint64_t x) {
#ifdef __CUDA_ARCH__
    uint32_t lo, hi;
    asm("mov.b64 {%0, %1}, %2;" : "=r"(lo), "=r"(hi) : "l"(x));
    uint32_t nlo, nhi;
    if constexpr (N == 32U) {
        nlo = hi;
        nhi = lo;
    } else if constexpr (N == 24U) {
        nlo = __byte_perm(lo, hi, 0x6543U);
        nhi = __byte_perm(lo, hi, 0x2107U);
    } else if constexpr (N == 16U) {
        nlo = __byte_perm(lo, hi, 0x5432U);
        nhi = __byte_perm(lo, hi, 0x1076U);
    } else if constexpr (N == 63U) {
        nlo = __funnelshift_l(hi, lo, 1U);
        nhi = __funnelshift_l(lo, hi, 1U);
    } else {
        return b2b_rotr64(x, N);
    }
    uint64_t res;
    asm("mov.b64 %0, {%1, %2};" : "=l"(res) : "r"(nlo), "r"(nhi));
    return res;
#else
    return (x >> N) | (x << (64U - N));
#endif
}

// RFC 7693 §3.1 quarter-round G(v, a, b, c, d, x, y).
MULTI_STARK_B2B_HD void b2b_g(uint64_t& a, uint64_t& b, uint64_t& c,
                              uint64_t& d, uint64_t x, uint64_t y) {
    a = a + b + x;
    d = b2b_rotr64_const<32U>(d ^ a);
    c = c + d;
    b = b2b_rotr64_const<24U>(b ^ c);
    a = a + b + y;
    d = b2b_rotr64_const<16U>(d ^ a);
    c = c + d;
    b = b2b_rotr64_const<63U>(b ^ c);
}

// Specialized quarter-round where `x == 0` and/or `y == 0` at compile time
// (used by `blake2b512_compress_squeeze80_w0` for PoW grinding).
MULTI_STARK_B2B_HD void b2b_g_zero_xy(uint64_t& a, uint64_t& b, uint64_t& c,
                                      uint64_t& d) {
    a = a + b;
    d = b2b_rotr64_const<32U>(d ^ a);
    c = c + d;
    b = b2b_rotr64_const<24U>(b ^ c);
    a = a + b;
    d = b2b_rotr64_const<16U>(d ^ a);
    c = c + d;
    b = b2b_rotr64_const<63U>(b ^ c);
}

// RFC 7693 §2.5 parameter-block initialization for sequential BLAKE2b-512
// (`out_len = 64, fanout = 1, depth = 1, key_len ∈ 0..64, personal[16]`).
MULTI_STARK_B2B_HD void blake2b512_init_personal(uint64_t h[8],
                                                 const uint8_t personal[16],
                                                 uint8_t key_len = 0U) {
    const uint64_t p0 = 0x01010040ULL | (static_cast<uint64_t>(key_len) << 8);
    h[0] = BLAKE2B_IV0 ^ p0;
    h[1] = BLAKE2B_IV1;
    h[2] = BLAKE2B_IV2;
    h[3] = BLAKE2B_IV3;
    h[4] = BLAKE2B_IV4;
    h[5] = BLAKE2B_IV5;
    h[6] = BLAKE2B_IV6 ^ b2b_load_le64(personal);
    h[7] = BLAKE2B_IV7 ^ b2b_load_le64(personal + 8);
}

// Initializes `h[8]` for an unkeyed `V7Blake2bDomain` (out_len = 64, key_len = 0).
MULTI_STARK_B2B_HD void blake2b512_init_domain(uint64_t h[8],
                                               uint32_t domain_id) {
    const uint32_t clamped =
        domain_id < V7_BLAKE2B_DOMAIN_COUNT ? domain_id : 0U;
#ifdef __CUDA_ARCH__
    blake2b512_init_personal(h, V7_DOMAIN_PERSONAL_DEV[clamped], 0U);
#else
    blake2b512_init_personal(h, V7_DOMAIN_PERSONAL[clamped], 0U);
#endif
}

// Precomputed 8-word initial chaining state passed by value into GPU kernels
// (avoids repeated parameter-block setup in inner loops).
struct Blake2bInitState {
    uint64_t h[8];
};

MULTI_STARK_B2B_HD Blake2bInitState blake2b512_make_domain_state(
    uint32_t domain_id) {
    Blake2bInitState st{};
    blake2b512_init_domain(st.h, domain_id);
    return st;
}

// RFC 7693 §3.2 compression function F(h, m, t, f) updating `h[0..7]` in place.
MULTI_STARK_B2B_HD void blake2b512_compress(uint64_t h[8],
                                            const uint64_t m[16],
                                            uint64_t t_lo, uint64_t t_hi,
                                            bool is_last) {
    uint64_t v0 = h[0], v1 = h[1], v2 = h[2], v3 = h[3];
    uint64_t v4 = h[4], v5 = h[5], v6 = h[6], v7 = h[7];
    uint64_t v8 = BLAKE2B_IV0;
    uint64_t v9 = BLAKE2B_IV1;
    uint64_t v10 = BLAKE2B_IV2;
    uint64_t v11 = BLAKE2B_IV3;
    uint64_t v12 = BLAKE2B_IV4 ^ t_lo;
    uint64_t v13 = BLAKE2B_IV5 ^ t_hi;
    uint64_t v14 = BLAKE2B_IV6 ^ (is_last ? 0xffffffffffffffffULL : 0ULL);
    uint64_t v15 = BLAKE2B_IV7;

#define MULTI_STARK_B2B_ROUND(s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15) \
    do {                                                                                             \
        b2b_g(v0, v4, v8,  v12, m[s0],  m[s1]);                                                      \
        b2b_g(v1, v5, v9,  v13, m[s2],  m[s3]);                                                      \
        b2b_g(v2, v6, v10, v14, m[s4],  m[s5]);                                                      \
        b2b_g(v3, v7, v11, v15, m[s6],  m[s7]);                                                      \
        b2b_g(v0, v5, v10, v15, m[s8],  m[s9]);                                                      \
        b2b_g(v1, v6, v11, v12, m[s10], m[s11]);                                                     \
        b2b_g(v2, v7, v8,  v13, m[s12], m[s13]);                                                     \
        b2b_g(v3, v4, v9,  v14, m[s14], m[s15]);                                                     \
    } while (0)

    MULTI_STARK_B2B_ROUND( 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15);
    MULTI_STARK_B2B_ROUND(14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3);
    MULTI_STARK_B2B_ROUND(11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4);
    MULTI_STARK_B2B_ROUND( 7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8);
    MULTI_STARK_B2B_ROUND( 9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13);
    MULTI_STARK_B2B_ROUND( 2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9);
    MULTI_STARK_B2B_ROUND(12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11);
    MULTI_STARK_B2B_ROUND(13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10);
    MULTI_STARK_B2B_ROUND( 6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5);
    MULTI_STARK_B2B_ROUND(10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0);
    MULTI_STARK_B2B_ROUND( 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15);
    MULTI_STARK_B2B_ROUND(14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3);

#undef MULTI_STARK_B2B_ROUND

    h[0] ^= v0 ^ v8;
    h[1] ^= v1 ^ v9;
    h[2] ^= v2 ^ v10;
    h[3] ^= v3 ^ v11;
    h[4] ^= v4 ^ v12;
    h[5] ^= v5 ^ v13;
    h[6] ^= v6 ^ v14;
    h[7] ^= v7 ^ v15;
}

// Specialized register-only 80-byte BLAKE2b-512 compression for Protocol `v7`
// PoW squeeze (`m[0] = next_round_id`, `m[1..8] = state[0..7]`, `m[9..15] = 0`,
// `t_lo = 80`, `t_hi = 0`, `is_last = true`) returning ONLY `h[0]` (word 0).
// Every message word is passed in scalar registers with compile-time zero elision!
MULTI_STARK_B2B_HD uint64_t blake2b512_compress_squeeze80_w0(
    const Blake2bInitState& squeeze_init, uint64_t m0,
    const uint64_t s[8]) {
    const uint64_t m[16] = {
        m0, s[0], s[1], s[2], s[3], s[4], s[5], s[6],
        s[7], 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    };
    uint64_t v0 = squeeze_init.h[0], v1 = squeeze_init.h[1];
    uint64_t v2 = squeeze_init.h[2], v3 = squeeze_init.h[3];
    uint64_t v4 = squeeze_init.h[4], v5 = squeeze_init.h[5];
    uint64_t v6 = squeeze_init.h[6], v7 = squeeze_init.h[7];
    uint64_t v8 = BLAKE2B_IV0;
    uint64_t v9 = BLAKE2B_IV1;
    uint64_t v10 = BLAKE2B_IV2;
    uint64_t v11 = BLAKE2B_IV3;
    uint64_t v12 = BLAKE2B_IV4 ^ 80ULL;
    uint64_t v13 = BLAKE2B_IV5;
    uint64_t v14 = BLAKE2B_IV6 ^ 0xffffffffffffffffULL;
    uint64_t v15 = BLAKE2B_IV7;

#define MULTI_STARK_B2B_SQ_G(a, b, c, d, sx, sy) \
    do {                                         \
        if constexpr ((sx) >= 9 && (sy) >= 9) {  \
            b2b_g_zero_xy((a), (b), (c), (d));   \
        } else {                                 \
            b2b_g((a), (b), (c), (d),            \
                  (sx) < 9 ? m[sx] : 0ULL,       \
                  (sy) < 9 ? m[sy] : 0ULL);      \
        }                                        \
    } while (0)

#define MULTI_STARK_B2B_SQ_ROUND(s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15) \
    do {                                                                                                \
        MULTI_STARK_B2B_SQ_G(v0, v4, v8,  v12, s0,  s1);                                                \
        MULTI_STARK_B2B_SQ_G(v1, v5, v9,  v13, s2,  s3);                                                \
        MULTI_STARK_B2B_SQ_G(v2, v6, v10, v14, s4,  s5);                                                \
        MULTI_STARK_B2B_SQ_G(v3, v7, v11, v15, s6,  s7);                                                \
        MULTI_STARK_B2B_SQ_G(v0, v5, v10, v15, s8,  s9);                                                \
        MULTI_STARK_B2B_SQ_G(v1, v6, v11, v12, s10, s11);                                               \
        MULTI_STARK_B2B_SQ_G(v2, v7, v8,  v13, s12, s13);                                               \
        MULTI_STARK_B2B_SQ_G(v3, v4, v9,  v14, s14, s15);                                               \
    } while (0)

    MULTI_STARK_B2B_SQ_ROUND( 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15);
    MULTI_STARK_B2B_SQ_ROUND(14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3);
    MULTI_STARK_B2B_SQ_ROUND(11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4);
    MULTI_STARK_B2B_SQ_ROUND( 7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8);
    MULTI_STARK_B2B_SQ_ROUND( 9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13);
    MULTI_STARK_B2B_SQ_ROUND( 2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9);
    MULTI_STARK_B2B_SQ_ROUND(12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11);
    MULTI_STARK_B2B_SQ_ROUND(13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10);
    MULTI_STARK_B2B_SQ_ROUND( 6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5);
    MULTI_STARK_B2B_SQ_ROUND(10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0);
    MULTI_STARK_B2B_SQ_ROUND( 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15);
    MULTI_STARK_B2B_SQ_ROUND(14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3);

#undef MULTI_STARK_B2B_SQ_ROUND
#undef MULTI_STARK_B2B_SQ_G

    return squeeze_init.h[0] ^ v0 ^ v8;
}

#if defined(__CUDACC__) || defined(__CUDA__)
// 4-lane warp-shuffle parallel BLAKE2b-512 compression (`m[16]` in shared or
// uniform memory). All 32 warp lanes execute identically (`mask = 0xffffffffU`,
// grouped into 4-lane sub-warps `lane & ~3`), with `sub = lane & 3` owning
// `(h[sub], h[sub + 4])` and computing one column / diagonal quarter-round in
// parallel across the 4 sub-lanes!
__device__ __forceinline__ void blake2b512_compress_warp4(
    uint64_t& h_lo, uint64_t& h_hi, const uint64_t m[16],
    uint64_t t_lo, uint64_t t_hi, bool is_last, unsigned int lane) {
    const unsigned int group = lane & ~3U;
    const unsigned int sub = lane & 3U;

    uint64_t a = h_lo;
    uint64_t b = h_hi;
    uint64_t c = BLAKE2B_IV_DEV[sub];
    uint64_t d = BLAKE2B_IV_DEV[sub + 4U];
    if (sub == 0U) d ^= t_lo;
    if (sub == 1U) d ^= t_hi;
    if (sub == 2U && is_last) d ^= 0xffffffffffffffffULL;

#pragma unroll
    for (unsigned int r = 0; r < 12; ++r) {
        // Column half-round: lane sub runs column sub.
        const uint64_t mx0 = m[BLAKE2B_SIGMA_DEV[r][2U * sub]];
        const uint64_t my0 = m[BLAKE2B_SIGMA_DEV[r][2U * sub + 1U]];
        b2b_g(a, b, c, d, mx0, my0);

        // Rotate rows b, c, d left by 1, 2, 3 within the 4-lane sub-warp.
        b = __shfl_sync(0xffffffffU, b, group | ((sub + 1U) & 3U));
        c = __shfl_sync(0xffffffffU, c, group | ((sub + 2U) & 3U));
        d = __shfl_sync(0xffffffffU, d, group | ((sub + 3U) & 3U));

        // Diagonal half-round: lane sub runs diagonal sub.
        const uint64_t mx1 = m[BLAKE2B_SIGMA_DEV[r][8U + 2U * sub]];
        const uint64_t my1 = m[BLAKE2B_SIGMA_DEV[r][8U + 2U * sub + 1U]];
        b2b_g(a, b, c, d, mx1, my1);

        // Un-rotate rows b, c, d right by 1, 2, 3 back to column alignment.
        b = __shfl_sync(0xffffffffU, b, group | ((sub + 3U) & 3U));
        c = __shfl_sync(0xffffffffU, c, group | ((sub + 2U) & 3U));
        d = __shfl_sync(0xffffffffU, d, group | ((sub + 1U) & 3U));
    }

    h_lo ^= a ^ c;
    h_hi ^= b ^ d;
}
#endif

// Single-block 128-byte 2-to-1 Merkle internal node compression:
//   out = BLAKE2b-512(compress_state, left[0..8] || right[0..8])
// Executes exactly ONE BLAKE2b compression (`t_lo = 128, t_hi = 0, is_last = true`).
MULTI_STARK_B2B_HD void blake2b512_compress_node(
    const Blake2bInitState& compress_init, const uint64_t left[8],
    const uint64_t right[8], uint64_t out[8]) {
    uint64_t m[16];
    for (unsigned int i = 0; i < 8; ++i) {
        m[i] = left[i];
        m[i + 8] = right[i];
    }
    uint64_t h[8];
    for (unsigned int i = 0; i < 8; ++i) {
        h[i] = compress_init.h[i];
    }
    blake2b512_compress(h, m, 128ULL, 0ULL, true);
    for (unsigned int i = 0; i < 8; ++i) {
        out[i] = h[i];
    }
}

// Precomputed post-key-block state for Protocol `v7-zk` 64-byte leaf salt
// derivation (`key = salt_seed[32]`, `personal = "ix/v7zk/salt\0\0\0\0"`).
// Precomputing the key block once cuts per-leaf GPU salt derivation from 2
// compressions down to 1 single compression (`t_lo = 144, is_last = true`)!
struct V7ZkSaltKeyState {
    uint64_t h[8];
};

MULTI_STARK_B2B_HD V7ZkSaltKeyState blake2b512_prepare_v7_zk_salt_key(
    const uint8_t salt_seed[32]) {
    V7ZkSaltKeyState st{};
#ifdef __CUDA_ARCH__
    blake2b512_init_personal(st.h, V7_ZK_SALT_PERSONAL_DEV, 32U);
#else
    blake2b512_init_personal(st.h, V7_ZK_SALT_PERSONAL, 32U);
#endif
    uint64_t key_block[16];
    key_block[0] = b2b_load_le64(salt_seed);
    key_block[1] = b2b_load_le64(salt_seed + 8);
    key_block[2] = b2b_load_le64(salt_seed + 16);
    key_block[3] = b2b_load_le64(salt_seed + 24);
    for (unsigned int i = 4; i < 16; ++i) {
        key_block[i] = 0ULL;
    }
    // Message is always 16 bytes (height_le || row_le), so key block is non-final.
    blake2b512_compress(st.h, key_block, 128ULL, 0ULL, false);
    return st;
}

// Single-compression 64-byte `v7-zk` leaf salt derivation from precomputed key
// state: exact bit-for-bit match with `v7_zk::derive_v7_leaf_salt`.
MULTI_STARK_B2B_HD void blake2b512_derive_v7_zk_salt_keyed(
    const V7ZkSaltKeyState& key_state, uint64_t height, uint64_t row_index,
    uint64_t out_salt[8]) {
    uint64_t h[8];
    for (unsigned int i = 0; i < 8; ++i) {
        h[i] = key_state.h[i];
    }
    uint64_t msg_block[16];
    msg_block[0] = height;
    msg_block[1] = row_index;
    for (unsigned int i = 2; i < 16; ++i) {
        msg_block[i] = 0ULL;
    }
    // Byte counter after 128-byte padded key block + 16-byte message = 144.
    blake2b512_compress(h, msg_block, 144ULL, 0ULL, true);
    for (unsigned int i = 0; i < 8; ++i) {
        out_salt[i] = h[i];
    }
}

#if defined(__CUDACC__) || defined(__CUDA__)
// 4-lane warp-shuffle parallel derivation of the 64-byte `v7-zk` leaf salt for
// `(height, row_index)` from precomputed `salt_key` (message `{height, row_index,
// 0..0}`, `t_lo = 144, t_hi = 0, is_last = true`). Returns `salt[sub]` in `s_lo`
// and `salt[sub + 4]` in `s_hi` with zero shared memory and 100% lane utilization
// across all 8 4-lane sub-warps in a warp!
__device__ __forceinline__ void blake2b512_derive_v7_zk_salt_warp4(
    uint64_t& s_lo, uint64_t& s_hi, const V7ZkSaltKeyState& salt_key,
    uint64_t height, uint64_t row_index, unsigned int lane) {
    const unsigned int group = lane & ~3U;
    const unsigned int sub = lane & 3U;

    const uint64_t h_lo = salt_key.h[sub];
    const uint64_t h_hi = salt_key.h[sub + 4U];
    uint64_t a = h_lo;
    uint64_t b = h_hi;
    uint64_t c = BLAKE2B_IV_DEV[sub];
    uint64_t d = BLAKE2B_IV_DEV[sub + 4U];
    if (sub == 0U) d ^= 144ULL;
    if (sub == 2U) d ^= 0xffffffffffffffffULL;

#pragma unroll
    for (unsigned int r = 0; r < 12; ++r) {
        const uint8_t ix0 = BLAKE2B_SIGMA_DEV[r][2U * sub];
        const uint8_t iy0 = BLAKE2B_SIGMA_DEV[r][2U * sub + 1U];
        const uint64_t mx0 =
            (ix0 == 0U) ? height : ((ix0 == 1U) ? row_index : 0ULL);
        const uint64_t my0 =
            (iy0 == 0U) ? height : ((iy0 == 1U) ? row_index : 0ULL);
        b2b_g(a, b, c, d, mx0, my0);

        b = __shfl_sync(0xffffffffU, b, group | ((sub + 1U) & 3U));
        c = __shfl_sync(0xffffffffU, c, group | ((sub + 2U) & 3U));
        d = __shfl_sync(0xffffffffU, d, group | ((sub + 3U) & 3U));

        const uint8_t ix1 = BLAKE2B_SIGMA_DEV[r][8U + 2U * sub];
        const uint8_t iy1 = BLAKE2B_SIGMA_DEV[r][8U + 2U * sub + 1U];
        const uint64_t mx1 =
            (ix1 == 0U) ? height : ((ix1 == 1U) ? row_index : 0ULL);
        const uint64_t my1 =
            (iy1 == 0U) ? height : ((iy1 == 1U) ? row_index : 0ULL);
        b2b_g(a, b, c, d, mx1, my1);

        b = __shfl_sync(0xffffffffU, b, group | ((sub + 3U) & 3U));
        c = __shfl_sync(0xffffffffU, c, group | ((sub + 2U) & 3U));
        d = __shfl_sync(0xffffffffU, d, group | ((sub + 1U) & 3U));
    }

    s_lo = h_lo ^ a ^ c;
    s_hi = h_hi ^ b ^ d;
}
#endif

// Standalone 2-compression 64-byte `v7-zk` leaf salt derivation directly from
// the 32-byte `salt_seed`.
MULTI_STARK_B2B_HD void blake2b512_derive_v7_zk_salt(
    const uint8_t salt_seed[32], uint64_t height, uint64_t row_index,
    uint64_t out_salt[8]) {
    const V7ZkSaltKeyState key_state = blake2b512_prepare_v7_zk_salt_key(salt_seed);
    blake2b512_derive_v7_zk_salt_keyed(key_state, height, row_index, out_salt);
}

// Precomputed post-key-block state for Protocol `v7-zk` CSPRNG expansion
// (`key = seed[32]`, `personal = "ix/v7zk/csprng\0\0"`).
struct V7ZkCsprngKeyState {
    uint64_t h[8];
};

MULTI_STARK_B2B_HD V7ZkCsprngKeyState blake2b512_prepare_v7_zk_csprng_key(
    const uint8_t seed[32]) {
    V7ZkCsprngKeyState st{};
#ifdef __CUDA_ARCH__
    blake2b512_init_personal(st.h, V7_ZK_CSPRNG_PERSONAL_DEV, 32U);
#else
    blake2b512_init_personal(st.h, V7_ZK_CSPRNG_PERSONAL, 32U);
#endif
    uint64_t key_block[16];
    key_block[0] = b2b_load_le64(seed);
    key_block[1] = b2b_load_le64(seed + 8);
    key_block[2] = b2b_load_le64(seed + 16);
    key_block[3] = b2b_load_le64(seed + 24);
    for (unsigned int i = 4; i < 16; ++i) {
        key_block[i] = 0ULL;
    }
    blake2b512_compress(st.h, key_block, 128ULL, 0ULL, false);
    return st;
}

// Single-compression 64-byte CSPRNG block from `(tag, idx, ctr)` (24 bytes):
// counter after 128-byte padded key block + 24-byte message = 152.
MULTI_STARK_B2B_HD void blake2b512_csprng_block(
    const V7ZkCsprngKeyState& key_state, uint64_t tag, uint64_t idx,
    uint64_t ctr, uint64_t out[8]) {
    uint64_t h[8];
    for (unsigned int i = 0; i < 8; ++i) {
        h[i] = key_state.h[i];
    }
    uint64_t m[16];
    m[0] = tag;
    m[1] = idx;
    m[2] = ctr;
    for (unsigned int i = 3; i < 16; ++i) {
        m[i] = 0ULL;
    }
    blake2b512_compress(h, m, 152ULL, 0ULL, true);
    for (unsigned int i = 0; i < 8; ++i) {
        out[i] = h[i];
    }
}

// Hashes an arbitrary-length byte buffer under `init_state` into 8 LE `u64`
// digest words (`Digest64`). Matches RFC 7693 §3.3 for all lengths including
// `0`, exact multiples of `128`, and multi-block messages.
MULTI_STARK_B2B_HD void blake2b512_hash_bytes(
    const Blake2bInitState& init_state, const uint8_t* data, size_t len,
    uint64_t out[8]) {
    uint64_t h[8];
    for (unsigned int i = 0; i < 8; ++i) {
        h[i] = init_state.h[i];
    }
    uint64_t m[16];
    if (len == 0) {
        for (unsigned int i = 0; i < 16; ++i) m[i] = 0ULL;
        blake2b512_compress(h, m, 0ULL, 0ULL, true);
    } else {
        const size_t full_blocks = (len - 1) / 128;
        uint64_t t_lo = 0ULL;
        uint64_t t_hi = 0ULL;
        for (size_t blk = 0; blk < full_blocks; ++blk) {
            const uint8_t* ptr = data + blk * 128;
            for (unsigned int i = 0; i < 16; ++i) {
                m[i] = b2b_load_le64(ptr + static_cast<size_t>(i) * 8);
            }
            t_lo += 128ULL;
            if (t_lo < 128ULL) ++t_hi;
            blake2b512_compress(h, m, t_lo, t_hi, false);
        }
        const size_t offset = full_blocks * 128;
        const size_t rem = len - offset;
        const uint8_t* tail = data + offset;
        for (unsigned int i = 0; i < 16; ++i) {
            m[i] = b2b_load_le64_partial(tail, rem, static_cast<size_t>(i) * 8);
        }
        t_lo += static_cast<uint64_t>(rem);
        if (t_lo < static_cast<uint64_t>(rem)) ++t_hi;
        blake2b512_compress(h, m, t_lo, t_hi, true);
    }
    for (unsigned int i = 0; i < 8; ++i) {
        out[i] = h[i];
    }
}

// Streaming 64-bit word-aligned BLAKE2b-512 hasher for Merkle leaves (each
// Goldilocks field element contributes 8 LE bytes, and an optional `v7-zk` salt
// appends 8 LE `u64` words = 64 bytes).
struct Blake2b512WordHasher {
    uint64_t h[8];
    uint64_t buf[16];
    unsigned int buf_words;
    uint64_t t_lo;
    uint64_t t_hi;

    MULTI_STARK_B2B_HD void init(const Blake2bInitState& init_state) {
        for (unsigned int i = 0; i < 8; ++i) {
            h[i] = init_state.h[i];
        }
        buf_words = 0U;
        t_lo = 0ULL;
        t_hi = 0ULL;
    }

    MULTI_STARK_B2B_HD void push_word(uint64_t word) {
        if (buf_words == 16U) {
            t_lo += 128ULL;
            if (t_lo < 128ULL) ++t_hi;
            blake2b512_compress(h, buf, t_lo, t_hi, false);
            buf_words = 0U;
        }
        buf[buf_words++] = word;
    }

    MULTI_STARK_B2B_HD void finalize(uint64_t out[8]) {
        for (unsigned int i = buf_words; i < 16U; ++i) {
            buf[i] = 0ULL;
        }
        const uint64_t tail_bytes = static_cast<uint64_t>(buf_words) * 8ULL;
        t_lo += tail_bytes;
        if (t_lo < tail_bytes) ++t_hi;
        blake2b512_compress(h, buf, t_lo, t_hi, true);
        for (unsigned int i = 0; i < 8; ++i) {
            out[i] = h[i];
        }
    }
};

} // namespace v7
} // namespace multi_stark_cuda

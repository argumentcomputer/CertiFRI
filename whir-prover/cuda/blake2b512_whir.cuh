// SPDX-License-Identifier: MIT OR Apache-2.0
//
// Exact RFC 7693 BLAKE2b-512 (`__host__ __device__`) for `whir-prover` CUDA kernels,
// matching `src/transcript.rs` (`WhirDomain` 16-byte `personal` tags), `src/merkle.rs`
// (`64 B` keyed `BLAKE2b-512` leaf salts, transparent & ZK leaves, 2-to-1 nodes),
// and `WHIR_POW` PoW grinding bit-for-bit.
#pragma once

#include <cstddef>
#include <cstdint>

#if defined(__CUDACC__) || defined(__CUDA__)
#ifndef WHIR_HD
#define WHIR_HD __host__ __device__ __forceinline__
#endif
#ifndef WHIR_HD_CONSTEXPR
#define WHIR_HD_CONSTEXPR __host__ __device__ constexpr
#endif
#else
#ifndef WHIR_HD
#define WHIR_HD inline
#endif
#ifndef WHIR_HD_CONSTEXPR
#define WHIR_HD_CONSTEXPR constexpr
#endif
#endif

namespace whir_cuda {

// RFC 7693 BLAKE2b-512 initialization vector as scalar constexprs (safe in
// both host and CUDA device code) plus array view for host callers.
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

// Little-endian 64-bit word pack from 8 raw bytes (handles embedded NULs cleanly).
WHIR_HD_CONSTEXPR uint64_t pack_le64_bytes(
    uint8_t b0, uint8_t b1, uint8_t b2, uint8_t b3,
    uint8_t b4, uint8_t b5, uint8_t b6, uint8_t b7) {
    return static_cast<uint64_t>(b0)
        | (static_cast<uint64_t>(b1) << 8)
        | (static_cast<uint64_t>(b2) << 16)
        | (static_cast<uint64_t>(b3) << 24)
        | (static_cast<uint64_t>(b4) << 32)
        | (static_cast<uint64_t>(b5) << 40)
        | (static_cast<uint64_t>(b6) << 48)
        | (static_cast<uint64_t>(b7) << 56);
}

// 16-byte RFC 7693 `personal` tag represented as `(lo, hi)` LE `uint64_t` words.
struct PersonalTag {
    uint64_t lo;
    uint64_t hi;
};

WHIR_HD_CONSTEXPR PersonalTag make_personal(const char s[16]) {
    return PersonalTag{
        pack_le64_bytes(
            static_cast<uint8_t>(s[0]), static_cast<uint8_t>(s[1]),
            static_cast<uint8_t>(s[2]), static_cast<uint8_t>(s[3]),
            static_cast<uint8_t>(s[4]), static_cast<uint8_t>(s[5]),
            static_cast<uint8_t>(s[6]), static_cast<uint8_t>(s[7])),
        pack_le64_bytes(
            static_cast<uint8_t>(s[8]),  static_cast<uint8_t>(s[9]),
            static_cast<uint8_t>(s[10]), static_cast<uint8_t>(s[11]),
            static_cast<uint8_t>(s[12]), static_cast<uint8_t>(s[13]),
            static_cast<uint8_t>(s[14]), static_cast<uint8_t>(s[15])),
    };
}

// Device-safe prvalue constructors for the 10 `WhirDomain` 16-byte personal tags
// + `ZK_SALT_PERSONAL` (avoids ODR-using host constexpr structs in device code).
WHIR_HD_CONSTEXPR PersonalTag personal_whir_tx_init()  { return make_personal("ix/whir/txinit00"); }
WHIR_HD_CONSTEXPR PersonalTag personal_whir_absorb()   { return make_personal("ix/whir/absorb00"); }
WHIR_HD_CONSTEXPR PersonalTag personal_whir_squeeze()  { return make_personal("ix/whir/squeez00"); }
WHIR_HD_CONSTEXPR PersonalTag personal_whir_leaf()     { return make_personal("ix/whir/leaf0000"); }
WHIR_HD_CONSTEXPR PersonalTag personal_whir_zk_leaf()  { return make_personal("ix/whir/zkleaf00"); }
WHIR_HD_CONSTEXPR PersonalTag personal_whir_node()     { return make_personal("ix/whir/node0000"); }
WHIR_HD_CONSTEXPR PersonalTag personal_whir_pow()      { return make_personal("ix/whir/pow00000"); }
WHIR_HD_CONSTEXPR PersonalTag personal_whir_ood()      { return make_personal("ix/whir/ood00000"); }
WHIR_HD_CONSTEXPR PersonalTag personal_whir_sumcheck() { return make_personal("ix/whir/sumchk00"); }
WHIR_HD_CONSTEXPR PersonalTag personal_whir_shift()    { return make_personal("ix/whir/shift000"); }
WHIR_HD_CONSTEXPR PersonalTag personal_v7zk_salt() {
    return PersonalTag{
        pack_le64_bytes('i', 'x', '/', 'v', '7', 'z', 'k', '/'),
        pack_le64_bytes('s', 'a', 'l', 't', 0,   0,   0,   0),
    };
}

// Host constexpr aliases matching `src/transcript.rs` & `host_kat_test.cpp`.
constexpr PersonalTag PERSONAL_WHIR_TX_INIT   = personal_whir_tx_init();
constexpr PersonalTag PERSONAL_WHIR_ABSORB    = personal_whir_absorb();
constexpr PersonalTag PERSONAL_WHIR_SQUEEZE   = personal_whir_squeeze();
constexpr PersonalTag PERSONAL_WHIR_LEAF      = personal_whir_leaf();
constexpr PersonalTag PERSONAL_WHIR_ZK_LEAF   = personal_whir_zk_leaf();
constexpr PersonalTag PERSONAL_WHIR_NODE      = personal_whir_node();
constexpr PersonalTag PERSONAL_WHIR_POW       = personal_whir_pow();
constexpr PersonalTag PERSONAL_WHIR_OOD       = personal_whir_ood();
constexpr PersonalTag PERSONAL_WHIR_SUMCHECK  = personal_whir_sumcheck();
constexpr PersonalTag PERSONAL_WHIR_SHIFT     = personal_whir_shift();
constexpr PersonalTag PERSONAL_V7ZK_SALT      = personal_v7zk_salt();

// 64-byte BLAKE2b-512 digest matching Rust `Digest64 = [u64; 8]`.
struct Digest64 {
    uint64_t w[8];
};

WHIR_HD uint64_t rotr64(uint64_t x, unsigned n) {
    return (x >> n) | (x << (64U - n));
}

WHIR_HD void blake2b_g(
    uint64_t& a, uint64_t& b, uint64_t& c, uint64_t& d,
    uint64_t x, uint64_t y) {
    a = a + b + x;
    d = rotr64(d ^ a, 32U);
    c = c + d;
    b = rotr64(b ^ c, 24U);
    a = a + b + y;
    d = rotr64(d ^ a, 16U);
    c = c + d;
    b = rotr64(b ^ c, 63U);
}

#define WHIR_B2B_ROUND(s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15) \
    do {                                                                                      \
        blake2b_g(v0, v4, v8,  v12, m[s0],  m[s1]);                                           \
        blake2b_g(v1, v5, v9,  v13, m[s2],  m[s3]);                                           \
        blake2b_g(v2, v6, v10, v14, m[s4],  m[s5]);                                           \
        blake2b_g(v3, v7, v11, v15, m[s6],  m[s7]);                                           \
        blake2b_g(v0, v5, v10, v15, m[s8],  m[s9]);                                           \
        blake2b_g(v1, v6, v11, v12, m[s10], m[s11]);                                          \
        blake2b_g(v2, v7, v8,  v13, m[s12], m[s13]);                                          \
        blake2b_g(v3, v4, v9,  v14, m[s14], m[s15]);                                          \
    } while (0)

// Full 12-round RFC 7693 BLAKE2b compression function (fully unrolled in registers).
WHIR_HD void blake2b512_compress(
    uint64_t h[8],
    const uint64_t m[16],
    uint64_t t_lo,
    uint64_t t_hi,
    bool is_last) {
    uint64_t v0  = h[0];
    uint64_t v1  = h[1];
    uint64_t v2  = h[2];
    uint64_t v3  = h[3];
    uint64_t v4  = h[4];
    uint64_t v5  = h[5];
    uint64_t v6  = h[6];
    uint64_t v7  = h[7];
    uint64_t v8  = BLAKE2B_IV0;
    uint64_t v9  = BLAKE2B_IV1;
    uint64_t v10 = BLAKE2B_IV2;
    uint64_t v11 = BLAKE2B_IV3;
    uint64_t v12 = BLAKE2B_IV4 ^ t_lo;
    uint64_t v13 = BLAKE2B_IV5 ^ t_hi;
    uint64_t v14 = is_last ? ~BLAKE2B_IV6 : BLAKE2B_IV6;
    uint64_t v15 = BLAKE2B_IV7;

    WHIR_B2B_ROUND( 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15);
    WHIR_B2B_ROUND(14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3);
    WHIR_B2B_ROUND(11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4);
    WHIR_B2B_ROUND( 7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8);
    WHIR_B2B_ROUND( 9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13);
    WHIR_B2B_ROUND( 2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9);
    WHIR_B2B_ROUND(12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11);
    WHIR_B2B_ROUND(13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10);
    WHIR_B2B_ROUND( 6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5);
    WHIR_B2B_ROUND(10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0);
    WHIR_B2B_ROUND( 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15);
    WHIR_B2B_ROUND(14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3);

    h[0] ^= v0 ^ v8;
    h[1] ^= v1 ^ v9;
    h[2] ^= v2 ^ v10;
    h[3] ^= v3 ^ v11;
    h[4] ^= v4 ^ v12;
    h[5] ^= v5 ^ v13;
    h[6] ^= v6 ^ v14;
    h[7] ^= v7 ^ v15;
}

#undef WHIR_B2B_ROUND

// Initializes `h[0..7]` with RFC 7693 parameter block (`outlen = 64`, `fanout = 1`,
// `depth = 1`, `keylen` in `0..64`, 16-byte `personal` tag).
WHIR_HD void blake2b512_init_state(uint64_t h[8], uint8_t keylen, PersonalTag personal) {
    const uint64_t p0 = 0x0000000001010040ULL | (static_cast<uint64_t>(keylen) << 8);
    h[0] = BLAKE2B_IV0 ^ p0;
    h[1] = BLAKE2B_IV1;
    h[2] = BLAKE2B_IV2;
    h[3] = BLAKE2B_IV3;
    h[4] = BLAKE2B_IV4;
    h[5] = BLAKE2B_IV5;
    h[6] = BLAKE2B_IV6 ^ personal.lo;
    h[7] = BLAKE2B_IV7 ^ personal.hi;
}

// Precomputes the post-key-block BLAKE2b-512 state for `derive_zk_leaf_salt`
// (32-byte key in `key_words[0..3]`, personal = `"ix/v7zk/salt\0\0\0\0"`).
// Sharing this precomputed state across all leaves halves per-leaf salt work!
WHIR_HD void blake2b512_prepare_zk_salt_key_state(
    const uint64_t key_words[4],
    uint64_t h_keyed_out[8]) {
    blake2b512_init_state(h_keyed_out, 32U, personal_v7zk_salt());
    uint64_t m[16] = {
        key_words[0], key_words[1], key_words[2], key_words[3],
        0ULL, 0ULL, 0ULL, 0ULL,
        0ULL, 0ULL, 0ULL, 0ULL,
        0ULL, 0ULL, 0ULL, 0ULL,
    };
    blake2b512_compress(h_keyed_out, m, 128ULL, 0ULL, false);
}

// Derives the exact 64-byte leaf salt for `(num_leaves, leaf_idx)` from a
// precomputed keyed state `h_keyed`, matching `merkle::derive_zk_leaf_salt` bit-for-bit.
WHIR_HD void blake2b512_derive_zk_salt_from_key_state(
    const uint64_t h_keyed[8],
    uint64_t num_leaves,
    uint64_t leaf_idx,
    uint64_t salt_out[8]) {
    uint64_t h[8];
    for (int i = 0; i < 8; ++i) {
        h[i] = h_keyed[i];
    }
    uint64_t m[16] = {
        num_leaves, leaf_idx, 0ULL, 0ULL,
        0ULL, 0ULL, 0ULL, 0ULL,
        0ULL, 0ULL, 0ULL, 0ULL,
        0ULL, 0ULL, 0ULL, 0ULL,
    };
    blake2b512_compress(h, m, 144ULL, 0ULL, true);
    for (int i = 0; i < 8; ++i) {
        salt_out[i] = h[i];
    }
}

// Direct single-shot `derive_zk_leaf_salt` from raw 32-byte key words.
WHIR_HD void blake2b512_derive_zk_salt(
    const uint64_t key_words[4],
    uint64_t num_leaves,
    uint64_t leaf_idx,
    uint64_t salt_out[8]) {
    uint64_t h_keyed[8];
    blake2b512_prepare_zk_salt_key_state(key_words, h_keyed);
    blake2b512_derive_zk_salt_from_key_state(h_keyed, num_leaves, leaf_idx, salt_out);
}

// Single-block 128-byte 2-to-1 Merkle node compression (`left || right`) under `WHIR_NODE`.
WHIR_HD Digest64 blake2b512_hash_node(const Digest64& left, const Digest64& right) {
    uint64_t h[8];
    blake2b512_init_state(h, 0U, personal_whir_node());
    uint64_t m[16];
    for (int i = 0; i < 8; ++i) {
        m[i] = left.w[i];
        m[8 + i] = right.w[i];
    }
    blake2b512_compress(h, m, 128ULL, 0ULL, true);
    Digest64 out;
    for (int i = 0; i < 8; ++i) {
        out.w[i] = h[i];
    }
    return out;
}

// Single-block 72-byte PoW hash (`nonce_le || state_64B`) under `WHIR_POW`.
// Returns full Digest64 (word 0 is checked against `(1ULL << bits) - 1`).
WHIR_HD Digest64 blake2b512_pow_hash(const uint64_t state_words[8], uint64_t nonce) {
    uint64_t h[8];
    blake2b512_init_state(h, 0U, personal_whir_pow());
    uint64_t m[16] = {
        nonce,
        state_words[0], state_words[1], state_words[2], state_words[3],
        state_words[4], state_words[5], state_words[6], state_words[7],
        0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    };
    blake2b512_compress(h, m, 72ULL, 0ULL, true);
    Digest64 out;
    for (int i = 0; i < 8; ++i) {
        out.w[i] = h[i];
    }
    return out;
}

// Streaming 64-bit word-aligned BLAKE2b-512 hasher for field-element Merkle leaves
// (exact RFC 7693 framing for any word count `>= 0`, including optional trailing `64 B` salt).
struct Blake2b512WordHasher {
    uint64_t h[8];
    uint64_t buf[16];
    uint64_t t_lo;
    uint64_t t_hi;
    uint32_t count;

    WHIR_HD void init(PersonalTag personal) {
        blake2b512_init_state(h, 0U, personal);
        t_lo = 0ULL;
        t_hi = 0ULL;
        count = 0U;
    }

    WHIR_HD void push_word(uint64_t word) {
        if (count == 16U) {
            t_lo += 128ULL;
            if (t_lo < 128ULL) {
                t_hi += 1ULL;
            }
            blake2b512_compress(h, buf, t_lo, t_hi, false);
            count = 0U;
        }
        buf[count++] = word;
    }

    WHIR_HD void push_words8(const uint64_t words[8]) {
        for (int i = 0; i < 8; ++i) {
            push_word(words[i]);
        }
    }

    WHIR_HD Digest64 finalize() {
        for (uint32_t i = count; i < 16U; ++i) {
            buf[i] = 0ULL;
        }
        const uint64_t rem_bytes = static_cast<uint64_t>(count) * 8ULL;
        t_lo += rem_bytes;
        if (t_lo < rem_bytes) {
            t_hi += 1ULL;
        }
        blake2b512_compress(h, buf, t_lo, t_hi, true);
        Digest64 out;
        for (int i = 0; i < 8; ++i) {
            out.w[i] = h[i];
        }
        return out;
    }
};

// General byte-oriented RFC 7693 BLAKE2b-512 hasher (useful for arbitrary byte payloads
// and host KAT verification against every `WhirDomain`).
struct Blake2b512ByteHasher {
    uint64_t h[8];
    uint8_t buf[128];
    uint64_t t_lo;
    uint64_t t_hi;
    uint32_t buflen;

    WHIR_HD void init(PersonalTag personal, const uint8_t* key = nullptr, uint8_t keylen = 0U) {
        blake2b512_init_state(h, keylen, personal);
        t_lo = 0ULL;
        t_hi = 0ULL;
        buflen = 0U;
        if (keylen > 0U && key != nullptr) {
            for (uint32_t i = 0U; i < keylen; ++i) {
                buf[i] = key[i];
            }
            for (uint32_t i = keylen; i < 128U; ++i) {
                buf[i] = 0U;
            }
            buflen = 128U;
        }
    }

    WHIR_HD void compress_buf(bool is_last) {
        uint64_t m[16];
        for (int i = 0; i < 16; ++i) {
            const int o = i * 8;
            m[i] = pack_le64_bytes(
                buf[o + 0], buf[o + 1], buf[o + 2], buf[o + 3],
                buf[o + 4], buf[o + 5], buf[o + 6], buf[o + 7]);
        }
        blake2b512_compress(h, m, t_lo, t_hi, is_last);
    }

    WHIR_HD void update(const uint8_t* data, size_t len) {
        for (size_t i = 0; i < len; ++i) {
            if (buflen == 128U) {
                t_lo += 128ULL;
                if (t_lo < 128ULL) {
                    t_hi += 1ULL;
                }
                compress_buf(false);
                buflen = 0U;
            }
            buf[buflen++] = data[i];
        }
    }

    WHIR_HD Digest64 finalize() {
        for (uint32_t i = buflen; i < 128U; ++i) {
            buf[i] = 0U;
        }
        t_lo += buflen;
        if (t_lo < buflen) {
            t_hi += 1ULL;
        }
        compress_buf(true);
        Digest64 out;
        for (int i = 0; i < 8; ++i) {
            out.w[i] = h[i];
        }
        return out;
    }
};

} // namespace whir_cuda

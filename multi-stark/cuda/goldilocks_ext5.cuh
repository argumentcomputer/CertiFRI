// SPDX-License-Identifier: MIT OR Apache-2.0
#pragma once

// Exact quintic binomial extension field Fp^5 = Fp[X] / (X^5 - 3) over the
// Goldilocks prime p = 2^64 - 2^32 + 1.
//
// Matches Plonky3 `BinomialExtensionField<Goldilocks, 5>` (`p3_adapter/field.rs`)
// and Lean `Cryptix.CertiFRI.P3.GoldilocksExt5` bit-for-bit:
//   - Elements are `c0 + c1*X + c2*X^2 + c3*X^3 + c4*X^4` (40 bytes, 8-byte aligned).
//   - Multiplication reduces `X^(5 + k) = 3 * X^k`.
//   - Inversion uses the Galois/Frobenius adjugate `adj(a) = σ_1(a)*σ_2(a)*σ_3(a)*σ_4(a)`
//     with primitive 5th root of unity `ζ = 3^((p - 1) / 5) mod p`, so
//     `a * adj(a) = embed(norm(a))` identically, and `inv(0) = 0`.
//   - All outputs are canonical field representatives in `[0, p)`.
//
// Compiles cleanly under both `nvcc` (device + host passes) and standard C++17
// host compilers (`g++`, `clang++`) for CPU-side KAT verification.

#include <stddef.h>
#include <stdint.h>

#if defined(__CUDACC__) || defined(__CUDA__)
#include <cuda_runtime.h>
#define MULTI_STARK_V7_HD __host__ __device__ __forceinline__
#else
#define MULTI_STARK_V7_HD inline
#endif

namespace multi_stark_cuda {
namespace v7 {

constexpr uint64_t GL_P = 0xffffffff00000001ULL;
constexpr uint64_t GL_EPS = 0x00000000ffffffffULL;
// 2^128 mod p = (2^32 - 1)^2 = 2^64 - 2^33 + 1 < p.
constexpr uint64_t GL_EPS2 = 0xfffffffe00000001ULL;
// 2^-1 mod (2^64 - 2^32 + 1) = (P + 1) / 2.
constexpr uint64_t GL_TWO_INV = 0x7fffffff80000001ULL;

// Binomial non-residue W = 3 for X^5 - 3.
constexpr uint64_t EXT5_W = 3ULL;

// Primitive 5th root of unity ζ = 3^((p - 1) / 5) mod p and its powers,
// matching `Cryptix/CertiFRI/P3/GoldilocksExt5.lean`.
constexpr uint64_t EXT5_ZETA1 = 1041288259238279555ULL;   // 0x0e736627a0aeb983
constexpr uint64_t EXT5_ZETA2 = 15820824984080659046ULL;  // ζ^2 mod p
constexpr uint64_t EXT5_ZETA3 = 211587555138949697ULL;    // ζ^3 mod p
constexpr uint64_t EXT5_ZETA4 = 1373043270956696022ULL;   // ζ^4 mod p

// ---- Base Goldilocks (__host__ __device__) ----

MULTI_STARK_V7_HD uint64_t gl_canonicalize(uint64_t value) {
    return value >= GL_P ? value - GL_P : value;
}

MULTI_STARK_V7_HD uint64_t gl_canonical_add(uint64_t a, uint64_t b) {
    const uint64_t sum = a + b;
    if (sum < a) {
        return sum + GL_EPS;
    }
    return sum >= GL_P ? sum - GL_P : sum;
}

MULTI_STARK_V7_HD uint64_t gl_canonical_sub(uint64_t a, uint64_t b) {
    return a >= b ? a - b : GL_P - (b - a);
}

MULTI_STARK_V7_HD uint64_t gl_canonical_neg(uint64_t a) {
    return a == 0ULL ? 0ULL : GL_P - a;
}

MULTI_STARK_V7_HD uint64_t gl_add(uint64_t left, uint64_t right) {
    return gl_canonical_add(gl_canonicalize(left), gl_canonicalize(right));
}

MULTI_STARK_V7_HD uint64_t gl_sub(uint64_t left, uint64_t right) {
    return gl_canonical_sub(gl_canonicalize(left), gl_canonicalize(right));
}

MULTI_STARK_V7_HD uint64_t gl_neg(uint64_t value) {
    return gl_canonical_neg(gl_canonicalize(value));
}

MULTI_STARK_V7_HD uint64_t gl_reduce128(uint64_t low, uint64_t high) {
    const uint64_t high_high = high >> 32;
    uint64_t reduced_low = low - high_high;
    if (low < high_high) {
        reduced_low -= GL_EPS;
    }
    const uint64_t reduced_high = (high & GL_EPS) * GL_EPS;
    const uint64_t sum = reduced_low + reduced_high;
    if (sum < reduced_low) {
        return sum + GL_EPS;
    }
    return sum >= GL_P ? sum - GL_P : sum;
}

MULTI_STARK_V7_HD uint64_t gl_mul(uint64_t left, uint64_t right) {
#ifdef __CUDA_ARCH__
    return gl_reduce128(left * right, __umul64hi(left, right));
#else
    // Portable 64x64->128 split multiplication for C++17 host compilation.
    const uint64_t a0 = left & 0xffffffffULL;
    const uint64_t a1 = left >> 32;
    const uint64_t b0 = right & 0xffffffffULL;
    const uint64_t b1 = right >> 32;
    const uint64_t p00 = a0 * b0;
    const uint64_t p01 = a0 * b1;
    const uint64_t p10 = a1 * b0;
    const uint64_t p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (p01 & 0xffffffffULL) + (p10 & 0xffffffffULL);
    const uint64_t low = (p00 & 0xffffffffULL) | (mid << 32);
    const uint64_t high = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    return gl_reduce128(low, high);
#endif
}

MULTI_STARK_V7_HD uint64_t gl_mul3(uint64_t x) {
    const uint64_t c = gl_canonicalize(x);
    return gl_canonical_add(gl_canonical_add(c, c), c);
}

MULTI_STARK_V7_HD uint64_t gl_pow(uint64_t base, uint64_t exponent) {
    uint64_t result = 1ULL;
    base = gl_canonicalize(base);
    while (exponent != 0ULL) {
        if ((exponent & 1ULL) != 0ULL) {
            result = gl_mul(result, base);
        }
        base = gl_mul(base, base);
        exponent >>= 1;
    }
    return result;
}

// Exact multiplicative inverse in Goldilocks via optimal addition chain for
// p - 2 = 0xfffffffeffffffff (64 squarings + 11 multiplications), mapping 0 -> 0.
MULTI_STARK_V7_HD uint64_t gl_inv(uint64_t x) {
    x = gl_canonicalize(x);
    if (x == 0ULL) {
        return 0ULL;
    }
    // t2 = x^(2^2 - 1)
    const uint64_t t2 = gl_mul(gl_mul(x, x), x);
    // t3 = x^(2^3 - 1)
    const uint64_t t3 = gl_mul(gl_mul(t2, t2), x);
    // t6 = x^(2^6 - 1)
    uint64_t t6 = t3;
    for (int i = 0; i < 3; ++i) t6 = gl_mul(t6, t6);
    t6 = gl_mul(t6, t3);
    // t12 = x^(2^12 - 1)
    uint64_t t12 = t6;
    for (int i = 0; i < 6; ++i) t12 = gl_mul(t12, t12);
    t12 = gl_mul(t12, t6);
    // t24 = x^(2^24 - 1)
    uint64_t t24 = t12;
    for (int i = 0; i < 12; ++i) t24 = gl_mul(t24, t24);
    t24 = gl_mul(t24, t12);
    // t30 = x^(2^30 - 1)
    uint64_t t30 = t24;
    for (int i = 0; i < 6; ++i) t30 = gl_mul(t30, t30);
    t30 = gl_mul(t30, t6);
    // t31 = x^(2^31 - 1)
    const uint64_t t31 = gl_mul(gl_mul(t30, t30), x);
    // t32 = x^(2^32 - 1)
    const uint64_t t32 = gl_mul(gl_mul(t31, t31), x);
    // Shift t31 left by 33 bits: x^((2^31 - 1) * 2^33) = x^(2^64 - 2^33)
    uint64_t hi = t31;
    for (int i = 0; i < 33; ++i) hi = gl_mul(hi, hi);
    // (2^64 - 2^33) + (2^32 - 1) = 2^64 - 2^32 - 1 = p - 2.
    return gl_mul(hi, t32);
}

// ---- Quintic Extension Field Fp^5 = Fp[X] / (X^5 - 3) ----

struct alignas(8) Ext5 {
    uint64_t c0;
    uint64_t c1;
    uint64_t c2;
    uint64_t c3;
    uint64_t c4;
};

static_assert(sizeof(Ext5) == 40, "Ext5 must be exactly 5 x u64 (40 bytes)");
static_assert(alignof(Ext5) == 8, "Ext5 must be 8-byte aligned");

MULTI_STARK_V7_HD Ext5 ext5_zero() {
    return {0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
}

MULTI_STARK_V7_HD Ext5 ext5_one() {
    return {1ULL, 0ULL, 0ULL, 0ULL, 0ULL};
}

MULTI_STARK_V7_HD Ext5 ext5_from_base(uint64_t x) {
    return {gl_canonicalize(x), 0ULL, 0ULL, 0ULL, 0ULL};
}

MULTI_STARK_V7_HD Ext5 ext5_canonicalize(Ext5 a) {
    return {
        gl_canonicalize(a.c0),
        gl_canonicalize(a.c1),
        gl_canonicalize(a.c2),
        gl_canonicalize(a.c3),
        gl_canonicalize(a.c4),
    };
}

MULTI_STARK_V7_HD Ext5 ext5_load(const uint64_t* p) {
    return {
        gl_canonicalize(p[0]),
        gl_canonicalize(p[1]),
        gl_canonicalize(p[2]),
        gl_canonicalize(p[3]),
        gl_canonicalize(p[4]),
    };
}

MULTI_STARK_V7_HD void ext5_store(uint64_t* p, Ext5 v) {
    p[0] = v.c0;
    p[1] = v.c1;
    p[2] = v.c2;
    p[3] = v.c3;
    p[4] = v.c4;
}

MULTI_STARK_V7_HD bool ext5_is_zero(Ext5 a) {
    a = ext5_canonicalize(a);
    return (a.c0 | a.c1 | a.c2 | a.c3 | a.c4) == 0ULL;
}

MULTI_STARK_V7_HD Ext5 ext5_add(Ext5 a, Ext5 b) {
    return {
        gl_add(a.c0, b.c0),
        gl_add(a.c1, b.c1),
        gl_add(a.c2, b.c2),
        gl_add(a.c3, b.c3),
        gl_add(a.c4, b.c4),
    };
}

MULTI_STARK_V7_HD Ext5 ext5_sub(Ext5 a, Ext5 b) {
    return {
        gl_sub(a.c0, b.c0),
        gl_sub(a.c1, b.c1),
        gl_sub(a.c2, b.c2),
        gl_sub(a.c3, b.c3),
        gl_sub(a.c4, b.c4),
    };
}

MULTI_STARK_V7_HD Ext5 ext5_neg(Ext5 a) {
    return {
        gl_neg(a.c0),
        gl_neg(a.c1),
        gl_neg(a.c2),
        gl_neg(a.c3),
        gl_neg(a.c4),
    };
}

MULTI_STARK_V7_HD Ext5 ext5_mul_base(Ext5 a, uint64_t s) {
    return {
        gl_mul(a.c0, s),
        gl_mul(a.c1, s),
        gl_mul(a.c2, s),
        gl_mul(a.c3, s),
        gl_mul(a.c4, s),
    };
}

MULTI_STARK_V7_HD Ext5 ext5_add_base(Ext5 a, uint64_t s) {
    return {
        gl_add(a.c0, s),
        gl_canonicalize(a.c1),
        gl_canonicalize(a.c2),
        gl_canonicalize(a.c3),
        gl_canonicalize(a.c4),
    };
}

MULTI_STARK_V7_HD Ext5 ext5_fmadd_base(Ext5 acc, Ext5 w, uint64_t s) {
    return {
        gl_add(acc.c0, gl_mul(w.c0, s)),
        gl_add(acc.c1, gl_mul(w.c1, s)),
        gl_add(acc.c2, gl_mul(w.c2, s)),
        gl_add(acc.c3, gl_mul(w.c3, s)),
        gl_add(acc.c4, gl_mul(w.c4, s)),
    };
}

// Exact 192-bit deferred Goldilocks multiply-accumulator `lo + hi*2^64 + ov*2^128`.
// Accumulates up to `2^64 - 1` unreduced 64x64 products with only a single final
// reduction modulo `p = 2^64 - 2^32 + 1`.
struct GlAcc192 {
    uint64_t lo;
    uint64_t hi;
    uint64_t ov;
};

MULTI_STARK_V7_HD GlAcc192 gl_acc192_zero() {
    return {0ULL, 0ULL, 0ULL};
}

MULTI_STARK_V7_HD void gl_acc192_madd(GlAcc192& acc, uint64_t a, uint64_t b) {
#ifdef __CUDA_ARCH__
    const uint64_t p_lo = a * b;
    const uint64_t p_hi = __umul64hi(a, b);
    asm("add.cc.u64 %0, %0, %3;\n\t"
        "addc.cc.u64 %1, %1, %4;\n\t"
        "addc.u64 %2, %2, 0;\n\t"
        : "+l"(acc.lo), "+l"(acc.hi), "+l"(acc.ov)
        : "l"(p_lo), "l"(p_hi));
#else
    const uint64_t a0 = a & 0xffffffffULL;
    const uint64_t a1 = a >> 32;
    const uint64_t b0 = b & 0xffffffffULL;
    const uint64_t b1 = b >> 32;
    const uint64_t p00 = a0 * b0;
    const uint64_t p01 = a0 * b1;
    const uint64_t p10 = a1 * b0;
    const uint64_t p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (p01 & 0xffffffffULL) + (p10 & 0xffffffffULL);
    const uint64_t p_lo = (p00 & 0xffffffffULL) | (mid << 32);
    const uint64_t p_hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    const uint64_t new_lo = acc.lo + p_lo;
    const uint64_t c0 = new_lo < acc.lo ? 1ULL : 0ULL;
    const uint64_t hi1 = acc.hi + p_hi;
    const uint64_t c1 = hi1 < acc.hi ? 1ULL : 0ULL;
    const uint64_t new_hi = hi1 + c0;
    const uint64_t c2 = new_hi < hi1 ? 1ULL : 0ULL;
    acc.lo = new_lo;
    acc.hi = new_hi;
    acc.ov += c1 + c2;
#endif
}

MULTI_STARK_V7_HD uint64_t gl_acc192_reduce(GlAcc192 acc) {
    const uint64_t r01 = gl_reduce128(acc.lo, acc.hi);
    if (acc.ov == 0ULL) {
        return r01;
    }
    // 2^128 == -2^32 (mod p), and for all ov <= 0xffffffff, (ov << 32) <= p - 1 < p.
    if (acc.ov <= 0xffffffffULL) {
        return gl_canonical_sub(r01, acc.ov << 32);
    }
    return gl_canonical_add(r01, gl_mul(acc.ov, GL_EPS2));
}

// Product in Fp[X] / (X^5 - 3). Works for arbitrary (possibly non-canonical) u64 inputs
// and always returns canonical representatives in `[0, p)` using 192-bit deferred
// accumulation (5 reductions instead of 25).
MULTI_STARK_V7_HD Ext5 ext5_mul(Ext5 a, Ext5 b) {
    const uint64_t b1_3 = gl_mul3(b.c1);
    const uint64_t b2_3 = gl_mul3(b.c2);
    const uint64_t b3_3 = gl_mul3(b.c3);
    const uint64_t b4_3 = gl_mul3(b.c4);

    GlAcc192 r0 = gl_acc192_zero();
    gl_acc192_madd(r0, a.c0, b.c0);
    gl_acc192_madd(r0, a.c1, b4_3);
    gl_acc192_madd(r0, a.c2, b3_3);
    gl_acc192_madd(r0, a.c3, b2_3);
    gl_acc192_madd(r0, a.c4, b1_3);

    GlAcc192 r1 = gl_acc192_zero();
    gl_acc192_madd(r1, a.c0, b.c1);
    gl_acc192_madd(r1, a.c1, b.c0);
    gl_acc192_madd(r1, a.c2, b4_3);
    gl_acc192_madd(r1, a.c3, b3_3);
    gl_acc192_madd(r1, a.c4, b2_3);

    GlAcc192 r2 = gl_acc192_zero();
    gl_acc192_madd(r2, a.c0, b.c2);
    gl_acc192_madd(r2, a.c1, b.c1);
    gl_acc192_madd(r2, a.c2, b.c0);
    gl_acc192_madd(r2, a.c3, b4_3);
    gl_acc192_madd(r2, a.c4, b3_3);

    GlAcc192 r3 = gl_acc192_zero();
    gl_acc192_madd(r3, a.c0, b.c3);
    gl_acc192_madd(r3, a.c1, b.c2);
    gl_acc192_madd(r3, a.c2, b.c1);
    gl_acc192_madd(r3, a.c3, b.c0);
    gl_acc192_madd(r3, a.c4, b4_3);

    GlAcc192 r4 = gl_acc192_zero();
    gl_acc192_madd(r4, a.c0, b.c4);
    gl_acc192_madd(r4, a.c1, b.c3);
    gl_acc192_madd(r4, a.c2, b.c2);
    gl_acc192_madd(r4, a.c3, b.c1);
    gl_acc192_madd(r4, a.c4, b.c0);

    return {
        gl_acc192_reduce(r0),
        gl_acc192_reduce(r1),
        gl_acc192_reduce(r2),
        gl_acc192_reduce(r3),
        gl_acc192_reduce(r4),
    };
}

// Squaring in Fp[X] / (X^5 - 3) using 15 base multiplications.
MULTI_STARK_V7_HD Ext5 ext5_square(Ext5 a) {
    const uint64_t a00 = gl_mul(a.c0, a.c0);
    const uint64_t a11 = gl_mul(a.c1, a.c1);
    const uint64_t a22 = gl_mul(a.c2, a.c2);
    const uint64_t a33 = gl_mul(a.c3, a.c3);
    const uint64_t a44 = gl_mul(a.c4, a.c4);

    const uint64_t p01 = gl_mul(a.c0, a.c1);
    const uint64_t p02 = gl_mul(a.c0, a.c2);
    const uint64_t p03 = gl_mul(a.c0, a.c3);
    const uint64_t p04 = gl_mul(a.c0, a.c4);
    const uint64_t p12 = gl_mul(a.c1, a.c2);
    const uint64_t p13 = gl_mul(a.c1, a.c3);
    const uint64_t p14 = gl_mul(a.c1, a.c4);
    const uint64_t p23 = gl_mul(a.c2, a.c3);
    const uint64_t p24 = gl_mul(a.c2, a.c4);
    const uint64_t p34 = gl_mul(a.c3, a.c4);

    const uint64_t d01 = gl_canonical_add(p01, p01);
    const uint64_t d02 = gl_canonical_add(p02, p02);
    const uint64_t d03 = gl_canonical_add(p03, p03);
    const uint64_t d04 = gl_canonical_add(p04, p04);
    const uint64_t d12 = gl_canonical_add(p12, p12);
    const uint64_t d13 = gl_canonical_add(p13, p13);
    const uint64_t d14 = gl_canonical_add(p14, p14);
    const uint64_t d23 = gl_canonical_add(p23, p23);
    const uint64_t d24 = gl_canonical_add(p24, p24);
    const uint64_t d34 = gl_canonical_add(p34, p34);

    const uint64_t s0 = a00;
    const uint64_t s1 = d01;
    const uint64_t s2 = gl_canonical_add(d02, a11);
    const uint64_t s3 = gl_canonical_add(d03, d12);
    const uint64_t s4 = gl_canonical_add(gl_canonical_add(d04, d13), a22);
    const uint64_t s5 = gl_canonical_add(d14, d23);
    const uint64_t s6 = gl_canonical_add(d24, a33);
    const uint64_t s7 = d34;
    const uint64_t s8 = a44;

    return {
        gl_canonical_add(s0, gl_mul3(s5)),
        gl_canonical_add(s1, gl_mul3(s6)),
        gl_canonical_add(s2, gl_mul3(s7)),
        gl_canonical_add(s3, gl_mul3(s8)),
        s4,
    };
}

// Frobenius automorphisms σ_k(a) = a^(p^k), mapping X -> ζ^k * X.
MULTI_STARK_V7_HD Ext5 ext5_frob1(Ext5 a) {
    return {
        gl_canonicalize(a.c0),
        gl_mul(a.c1, EXT5_ZETA1),
        gl_mul(a.c2, EXT5_ZETA2),
        gl_mul(a.c3, EXT5_ZETA3),
        gl_mul(a.c4, EXT5_ZETA4),
    };
}

MULTI_STARK_V7_HD Ext5 ext5_frob2(Ext5 a) {
    return {
        gl_canonicalize(a.c0),
        gl_mul(a.c1, EXT5_ZETA2),
        gl_mul(a.c2, EXT5_ZETA4),
        gl_mul(a.c3, EXT5_ZETA1),
        gl_mul(a.c4, EXT5_ZETA3),
    };
}

MULTI_STARK_V7_HD Ext5 ext5_frob3(Ext5 a) {
    return {
        gl_canonicalize(a.c0),
        gl_mul(a.c1, EXT5_ZETA3),
        gl_mul(a.c2, EXT5_ZETA1),
        gl_mul(a.c3, EXT5_ZETA4),
        gl_mul(a.c4, EXT5_ZETA2),
    };
}

MULTI_STARK_V7_HD Ext5 ext5_frob4(Ext5 a) {
    return {
        gl_canonicalize(a.c0),
        gl_mul(a.c1, EXT5_ZETA4),
        gl_mul(a.c2, EXT5_ZETA3),
        gl_mul(a.c3, EXT5_ZETA2),
        gl_mul(a.c4, EXT5_ZETA1),
    };
}

// Galois adjugate `adj = σ_1(a) * σ_2(a) * σ_3(a) * σ_4(a)` and base-field norm
// `norm = (a * adj).c0 ∈ GF(p)` satisfying `a * adj = embed(norm)`.
// Uses `σ_3(a) * σ_4(a) = σ_2(σ_1(a) * σ_2(a)) = σ_2(f12)` to cut 1 full ext5_mul
// and 2 Frobenius maps (~30% fewer base multiplications).
MULTI_STARK_V7_HD void ext5_adjugate_and_norm(Ext5 a, Ext5& adj, uint64_t& norm) {
    a = ext5_canonicalize(a);
    const Ext5 f12 = ext5_mul(ext5_frob1(a), ext5_frob2(a));
    const Ext5 f34 = ext5_frob2(f12);
    adj = ext5_mul(f12, f34);
    const uint64_t s5 = gl_canonical_add(
        gl_canonical_add(gl_mul(a.c1, adj.c4), gl_mul(a.c2, adj.c3)),
        gl_canonical_add(gl_mul(a.c3, adj.c2), gl_mul(a.c4, adj.c1)));
    norm = gl_canonical_add(gl_mul(a.c0, adj.c0), gl_mul3(s5));
}

// Exact inverse in Fp^5, mapping zero to zero (matching `GoldilocksExt5.inv`).
MULTI_STARK_V7_HD Ext5 ext5_inv(Ext5 a) {
    Ext5 adj;
    uint64_t norm = 0ULL;
    ext5_adjugate_and_norm(a, adj, norm);
    if (norm == 0ULL) {
        return ext5_zero();
    }
    return ext5_mul_base(adj, gl_inv(norm));
}

// Binary exponentiation `base^exponent` in Fp^5.
MULTI_STARK_V7_HD Ext5 ext5_pow(Ext5 base, uint64_t exponent) {
    Ext5 result = ext5_one();
    base = ext5_canonicalize(base);
    while (exponent != 0ULL) {
        if ((exponent & 1ULL) != 0ULL) {
            result = ext5_mul(result, base);
        }
        base = ext5_square(base);
        exponent >>= 1;
    }
    return result;
}

// Helpers for batch-inverting denominators `1 / (point - x)` over a base-field coset `x`:
// compute `norm(point - x)` in pass 1, batch-invert base-field norms in pass 2,
// then multiply `adj(point - x) * inv_norm` in pass 3.
MULTI_STARK_V7_HD uint64_t ext5_denom_norm(Ext5 point, uint64_t x) {
    const Ext5 diff = {
        gl_sub(point.c0, x),
        gl_canonicalize(point.c1),
        gl_canonicalize(point.c2),
        gl_canonicalize(point.c3),
        gl_canonicalize(point.c4),
    };
    Ext5 adj;
    uint64_t norm = 0ULL;
    ext5_adjugate_and_norm(diff, adj, norm);
    return norm;
}

MULTI_STARK_V7_HD Ext5 ext5_denom_adjugate_scaled(Ext5 point, uint64_t x, uint64_t inv_norm) {
    const Ext5 diff = {
        gl_sub(point.c0, x),
        gl_canonicalize(point.c1),
        gl_canonicalize(point.c2),
        gl_canonicalize(point.c3),
        gl_canonicalize(point.c4),
    };
    Ext5 adj;
    uint64_t norm = 0ULL;
    ext5_adjugate_and_norm(diff, adj, norm);
    return ext5_mul_base(adj, inv_norm);
}

// FRI even-odd binary fold step over Fp^5:
//   even = (lo + hi) * 2^-1
//   odd  = ((lo - hi) * beta) * power
//   out  = even + odd
// where `power = 2^-1 * g_inv^rev(row)`.
MULTI_STARK_V7_HD Ext5 ext5_fri_fold_even_odd(Ext5 lo, Ext5 hi, Ext5 beta, uint64_t power) {
    const Ext5 even = ext5_mul_base(ext5_add(lo, hi), GL_TWO_INV);
    const Ext5 odd = ext5_mul_base(ext5_mul(ext5_sub(lo, hi), beta), power);
    return ext5_add(even, odd);
}

} // namespace v7
} // namespace multi_stark_cuda

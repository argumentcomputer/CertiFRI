// SPDX-License-Identifier: MIT OR Apache-2.0
//
// Goldilocks base field (`p = 2^64 - 2^32 + 1`) and quintic binomial extension
// `GoldilocksExt5 = Fp[X] / (X^5 - 3)` (`__host__ __device__`), matching
// `whir-prover/src/field_ext5.rs` and `Cryptix/CertiFRI/P3/GoldilocksExt5.lean`
// bit-for-bit.
#pragma once

#include <cstdint>

#if defined(__CUDACC__) || defined(__CUDA__)
#ifndef WHIR_HD
#define WHIR_HD __host__ __device__ __forceinline__
#endif
#else
#ifndef WHIR_HD
#define WHIR_HD inline
#endif
#endif

namespace whir_cuda {

// Canonical Goldilocks prime modulus `p = 2^64 - 2^32 + 1`.
constexpr uint64_t GOLDILOCKS_P = 0xFFFFFFFF00000001ULL;
// `2^64 - p = 2^32 - 1`.
constexpr uint64_t GOLDILOCKS_EPSILON = 0x00000000FFFFFFFFULL;
// Multiplicative generator `g = 7` (coset shift in Plonky3 / WHIR).
constexpr uint64_t GOLDILOCKS_GENERATOR = 7ULL;
// `2^{-1} mod p = (p + 1) / 2`.
constexpr uint64_t GOLDILOCKS_INV2 = 0x7FFFFFFF80000001ULL;
// Binomial non-residue `W = 3` in `Fp[X] / (X^5 - 3)`.
constexpr uint64_t EXT5_W = 3ULL;
// Primitive 5th root of unity `zeta1 = 3^((p-1)/5) mod p`.
constexpr uint64_t EXT5_ZETA1 = 1041288259238279555ULL;

// Exact primitive 2^k-th roots of unity matching `p3_goldilocks::Goldilocks::TWO_ADIC_GENERATORS`.
constexpr uint64_t GOLDILOCKS_TWO_ADIC_GENS[33] = {
    0x0000000000000001ULL, 0xffffffff00000000ULL, 0x0001000000000000ULL,
    0xfffffffeff000001ULL, 0xefffffff00000001ULL, 0x00003fffffffc000ULL,
    0x0000008000000000ULL, 0xf80007ff08000001ULL, 0xbf79143ce60ca966ULL,
    0x1905d02a5c411f4eULL, 0x9d8f2ad78bfed972ULL, 0x0653b4801da1c8cfULL,
    0xf2c35199959dfcb6ULL, 0x1544ef2335d17997ULL, 0xe0ee099310bba1e2ULL,
    0xf6b2cffe2306baacULL, 0x54df9630bf79450eULL, 0xabd0a6e8aa3d8a0eULL,
    0x81281a7b05f9beacULL, 0xfbd41c6b8caa3302ULL, 0x30ba2ecd5e93e76dULL,
    0xf502aef532322654ULL, 0x4b2a18ade67246b5ULL, 0xea9d5a1336fbc98bULL,
    0x86cdcc31c307e171ULL, 0x4bbaf5976ecfefd8ULL, 0xed41d05b78d6e286ULL,
    0x10d78dd8915a171dULL, 0x59049500004a4485ULL, 0xdfa8c93ba46d2666ULL,
    0x7e9bd009b86a0845ULL, 0x400a7f755588e659ULL, 0x185629dcda58878cULL,
};

// Reduces any `u64` to its canonical representative in `[0, p - 1]`.
WHIR_HD uint64_t gl_canon(uint64_t x) {
    return x >= GOLDILOCKS_P ? x - GOLDILOCKS_P : x;
}

// Canonical addition for canonical inputs `< p`.
WHIR_HD uint64_t gl_add(uint64_t a, uint64_t b) {
    const uint64_t sum = a + b;
    if (sum < a) {
        return sum + GOLDILOCKS_EPSILON;
    }
    return sum >= GOLDILOCKS_P ? sum - GOLDILOCKS_P : sum;
}

// Canonical subtraction for canonical inputs `< p`.
WHIR_HD uint64_t gl_sub(uint64_t a, uint64_t b) {
    return a >= b ? a - b : GOLDILOCKS_P - (b - a);
}

// Canonical negation for canonical input `< p`.
WHIR_HD uint64_t gl_neg(uint64_t a) {
    return a == 0ULL ? 0ULL : GOLDILOCKS_P - a;
}

// Canonical multiplication by 2 for canonical input `< p`.
WHIR_HD uint64_t gl_double(uint64_t a) {
    return gl_add(a, a);
}

// Canonical multiplication by 3 (`EXT5_W`) for canonical input `< p`.
WHIR_HD uint64_t gl_mul3(uint64_t a) {
    return gl_add(gl_add(a, a), a);
}

// Exact 128-bit reduction `(low + high * 2^64) mod p`, always returning canonical `< p`.
WHIR_HD uint64_t gl_reduce128(uint64_t low, uint64_t high) {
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

// Exact Goldilocks multiplication for all `u64` inputs (returns canonical `< p`).
WHIR_HD uint64_t gl_mul(uint64_t a, uint64_t b) {
#ifdef __CUDA_ARCH__
    return gl_reduce128(a * b, __umul64hi(a, b));
#else
    const unsigned __int128 prod =
        static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b);
    return gl_reduce128(static_cast<uint64_t>(prod), static_cast<uint64_t>(prod >> 64));
#endif
}

WHIR_HD uint64_t gl_sq(uint64_t a) {
    return gl_mul(a, a);
}

WHIR_HD uint64_t gl_pow(uint64_t base, uint64_t exp) {
    uint64_t res = 1ULL;
    uint64_t cur = gl_canon(base);
    while (exp != 0ULL) {
        if ((exp & 1ULL) != 0ULL) {
            res = gl_mul(res, cur);
        }
        cur = gl_mul(cur, cur);
        exp >>= 1;
    }
    return res;
}

// Multiplicative inverse `a^(p - 2) mod p` (`0` maps to `0`).
// `p - 2 = 0xFFFFFFFEFFFFFFFF = (2^32 - 1) * 2^32 + (2^32 - 1) - 1`.
WHIR_HD uint64_t gl_inv(uint64_t a) {
    return gl_pow(a, GOLDILOCKS_P - 2ULL);
}

// 160-bit unsigned accumulator (`lo + hi * 2^64 + carry * 2^128`) for deferred
// reduction of dot products (exact for up to `2^32 - 1` arbitrary 64x64 products).
struct Acc160 {
    uint64_t lo;
    uint64_t hi;
    uint32_t carry;
};

WHIR_HD Acc160 acc160_zero() {
    return Acc160{0ULL, 0ULL, 0U};
}

WHIR_HD void acc160_madd(Acc160& acc, uint64_t a, uint64_t b) {
#ifdef __CUDA_ARCH__
    const uint64_t p_lo = a * b;
    const uint64_t p_hi = __umul64hi(a, b);
    asm("add.cc.u64  %0, %0, %3;\n\t"
        "addc.cc.u64 %1, %1, %4;\n\t"
        "addc.u32    %2, %2, 0;"
        : "+l"(acc.lo), "+l"(acc.hi), "+r"(acc.carry)
        : "l"(p_lo), "l"(p_hi));
#else
    const unsigned __int128 prod =
        static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b);
    const unsigned __int128 cur =
        (static_cast<unsigned __int128>(acc.hi) << 64) | static_cast<unsigned __int128>(acc.lo);
    const unsigned __int128 sum = cur + prod;
    if (sum < cur) {
        acc.carry += 1U;
    }
    acc.lo = static_cast<uint64_t>(sum);
    acc.hi = static_cast<uint64_t>(sum >> 64);
#endif
}

WHIR_HD uint64_t acc160_reduce(const Acc160& acc) {
    // `2^128 == -2^32 (mod p)`, and `(uint64_t(carry) << 32) <= p - 1 < p`.
    const uint64_t r0 = gl_reduce128(acc.lo, acc.hi);
    return gl_sub(r0, static_cast<uint64_t>(acc.carry) << 32);
}

// Quintic extension element `c[0] + c[1]*X + c[2]*X^2 + c[3]*X^3 + c[4]*X^4`
// in `Fp[X] / (X^5 - 3)`, matching Rust `Ext5` canonical 5x`u64` layout (`40 B`).
struct Ext5 {
    uint64_t c[5];
};

static_assert(sizeof(Ext5) == 40, "Ext5 must be 40 bytes (5 x u64)");
static_assert(alignof(Ext5) == 8, "Ext5 must be 8-byte aligned");

WHIR_HD Ext5 ext5_zero() {
    return Ext5{{0ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
}

WHIR_HD Ext5 ext5_one() {
    return Ext5{{1ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
}

WHIR_HD Ext5 ext5_from_base(uint64_t x) {
    return Ext5{{gl_canon(x), 0ULL, 0ULL, 0ULL, 0ULL}};
}

WHIR_HD Ext5 ext5_canon(Ext5 x) {
    Ext5 out;
    for (int i = 0; i < 5; ++i) {
        out.c[i] = gl_canon(x.c[i]);
    }
    return out;
}

WHIR_HD bool ext5_eq(Ext5 a, Ext5 b) {
    return a.c[0] == b.c[0] && a.c[1] == b.c[1] && a.c[2] == b.c[2]
        && a.c[3] == b.c[3] && a.c[4] == b.c[4];
}

WHIR_HD Ext5 ext5_add(Ext5 a, Ext5 b) {
    Ext5 out;
    for (int i = 0; i < 5; ++i) {
        out.c[i] = gl_add(a.c[i], b.c[i]);
    }
    return out;
}

WHIR_HD Ext5 ext5_sub(Ext5 a, Ext5 b) {
    Ext5 out;
    for (int i = 0; i < 5; ++i) {
        out.c[i] = gl_sub(a.c[i], b.c[i]);
    }
    return out;
}

WHIR_HD Ext5 ext5_neg(Ext5 a) {
    Ext5 out;
    for (int i = 0; i < 5; ++i) {
        out.c[i] = gl_neg(a.c[i]);
    }
    return out;
}

WHIR_HD Ext5 ext5_double(Ext5 a) {
    Ext5 out;
    for (int i = 0; i < 5; ++i) {
        out.c[i] = gl_double(a.c[i]);
    }
    return out;
}

WHIR_HD Ext5 ext5_mul_base(Ext5 a, uint64_t s) {
    Ext5 out;
    for (int i = 0; i < 5; ++i) {
        out.c[i] = gl_mul(a.c[i], s);
    }
    return out;
}

// Exact multiplication in `Fp[X] / (X^5 - 3)` with deferred 160-bit accumulation.
WHIR_HD Ext5 ext5_mul(Ext5 a, Ext5 b) {
    const uint64_t b0 = b.c[0];
    const uint64_t b1 = b.c[1];
    const uint64_t b2 = b.c[2];
    const uint64_t b3 = b.c[3];
    const uint64_t b4 = b.c[4];

    const uint64_t b1_3 = gl_mul3(b1);
    const uint64_t b2_3 = gl_mul3(b2);
    const uint64_t b3_3 = gl_mul3(b3);
    const uint64_t b4_3 = gl_mul3(b4);

    Ext5 out;

    Acc160 acc0 = acc160_zero();
    acc160_madd(acc0, a.c[0], b0);
    acc160_madd(acc0, a.c[1], b4_3);
    acc160_madd(acc0, a.c[2], b3_3);
    acc160_madd(acc0, a.c[3], b2_3);
    acc160_madd(acc0, a.c[4], b1_3);
    out.c[0] = acc160_reduce(acc0);

    Acc160 acc1 = acc160_zero();
    acc160_madd(acc1, a.c[0], b1);
    acc160_madd(acc1, a.c[1], b0);
    acc160_madd(acc1, a.c[2], b4_3);
    acc160_madd(acc1, a.c[3], b3_3);
    acc160_madd(acc1, a.c[4], b2_3);
    out.c[1] = acc160_reduce(acc1);

    Acc160 acc2 = acc160_zero();
    acc160_madd(acc2, a.c[0], b2);
    acc160_madd(acc2, a.c[1], b1);
    acc160_madd(acc2, a.c[2], b0);
    acc160_madd(acc2, a.c[3], b4_3);
    acc160_madd(acc2, a.c[4], b3_3);
    out.c[2] = acc160_reduce(acc2);

    Acc160 acc3 = acc160_zero();
    acc160_madd(acc3, a.c[0], b3);
    acc160_madd(acc3, a.c[1], b2);
    acc160_madd(acc3, a.c[2], b1);
    acc160_madd(acc3, a.c[3], b0);
    acc160_madd(acc3, a.c[4], b4_3);
    out.c[3] = acc160_reduce(acc3);

    Acc160 acc4 = acc160_zero();
    acc160_madd(acc4, a.c[0], b4);
    acc160_madd(acc4, a.c[1], b3);
    acc160_madd(acc4, a.c[2], b2);
    acc160_madd(acc4, a.c[3], b1);
    acc160_madd(acc4, a.c[4], b0);
    out.c[4] = acc160_reduce(acc4);

    return out;
}

// Fast squaring in `Fp[X] / (X^5 - 3)` (15 base-field products instead of 25).
WHIR_HD Ext5 ext5_sq(Ext5 a) {
    const uint64_t a0 = a.c[0];
    const uint64_t a1 = a.c[1];
    const uint64_t a2 = a.c[2];
    const uint64_t a3 = a.c[3];
    const uint64_t a4 = a.c[4];

    const uint64_t two_a0 = gl_double(a0);
    const uint64_t two_a1 = gl_double(a1);
    const uint64_t six_a1 = gl_mul3(two_a1);
    const uint64_t six_a2 = gl_mul3(gl_double(a2));
    const uint64_t three_a3 = gl_mul3(a3);
    const uint64_t six_a3 = gl_double(three_a3);
    const uint64_t three_a4 = gl_mul3(a4);

    Ext5 out;

    Acc160 acc0 = acc160_zero();
    acc160_madd(acc0, a0, a0);
    acc160_madd(acc0, six_a1, a4);
    acc160_madd(acc0, six_a2, a3);
    out.c[0] = acc160_reduce(acc0);

    Acc160 acc1 = acc160_zero();
    acc160_madd(acc1, two_a0, a1);
    acc160_madd(acc1, six_a2, a4);
    acc160_madd(acc1, three_a3, a3);
    out.c[1] = acc160_reduce(acc1);

    Acc160 acc2 = acc160_zero();
    acc160_madd(acc2, two_a0, a2);
    acc160_madd(acc2, a1, a1);
    acc160_madd(acc2, six_a3, a4);
    out.c[2] = acc160_reduce(acc2);

    Acc160 acc3 = acc160_zero();
    acc160_madd(acc3, two_a0, a3);
    acc160_madd(acc3, two_a1, a2);
    acc160_madd(acc3, three_a4, a4);
    out.c[3] = acc160_reduce(acc3);

    Acc160 acc4 = acc160_zero();
    acc160_madd(acc4, two_a0, a4);
    acc160_madd(acc4, two_a1, a3);
    acc160_madd(acc4, a2, a2);
    out.c[4] = acc160_reduce(acc4);

    return out;
}

WHIR_HD Ext5 ext5_pow(Ext5 base, uint64_t exp) {
    Ext5 res = ext5_one();
    Ext5 cur = base;
    while (exp != 0ULL) {
        if ((exp & 1ULL) != 0ULL) {
            res = ext5_mul(res, cur);
        }
        cur = ext5_sq(cur);
        exp >>= 1;
    }
    return res;
}

// Frobenius endomorphism `sigma(x) = x^p` in `Fp[X] / (X^5 - 3)`:
// `sigma(sum c_i X^i) = sum (c_i * zeta1^i) X^i`.
WHIR_HD Ext5 ext5_frobenius(Ext5 a) {
    const uint64_t z1 = EXT5_ZETA1;
    const uint64_t z2 = gl_mul(z1, z1);
    const uint64_t z3 = gl_mul(z2, z1);
    const uint64_t z4 = gl_mul(z3, z1);
    return Ext5{{
        a.c[0],
        gl_mul(a.c[1], z1),
        gl_mul(a.c[2], z2),
        gl_mul(a.c[3], z3),
        gl_mul(a.c[4], z4),
    }};
}

// Multiplicative inverse in `Fp^5` via Frobenius norm:
// `x^{-1} = (sigma(x) * sigma^2(x) * sigma^3(x) * sigma^4(x)) * Norm(x)^{-1}`.
WHIR_HD Ext5 ext5_inv(Ext5 a) {
    const Ext5 f1 = ext5_frobenius(a);
    const Ext5 f2 = ext5_frobenius(f1);
    const Ext5 f3 = ext5_frobenius(f2);
    const Ext5 f4 = ext5_frobenius(f3);
    const Ext5 adj = ext5_mul(ext5_mul(f1, f2), ext5_mul(f3, f4));
    const Ext5 norm_el = ext5_mul(a, adj);
    const uint64_t inv_norm = gl_inv(norm_el.c[0]);
    return ext5_mul_base(adj, inv_norm);
}

// Odd-characteristic multilinear fold `(1 - alpha) * a + alpha * b = a + alpha * (b - a)`,
// matching `sumcheck::fold_pair` bit-for-bit.
WHIR_HD Ext5 ext5_fold_pair(Ext5 a, Ext5 b, Ext5 alpha) {
    return ext5_add(a, ext5_mul(alpha, ext5_sub(b, a)));
}

} // namespace whir_cuda

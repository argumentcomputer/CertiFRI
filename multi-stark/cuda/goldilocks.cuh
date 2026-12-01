// SPDX-License-Identifier: MIT OR Apache-2.0
#pragma once

#include <cuda_runtime.h>
#include <stdint.h>

namespace multi_stark_cuda {

constexpr uint64_t GOLDILOCKS_P = 0xffffffff00000001ULL;
constexpr uint64_t GOLDILOCKS_EPSILON = 0x00000000ffffffffULL;

__device__ __forceinline__ uint64_t canonicalize(uint64_t value) {
    return value >= GOLDILOCKS_P ? value - GOLDILOCKS_P : value;
}

__device__ __forceinline__ uint64_t goldilocks_add(uint64_t left, uint64_t right) {
    left = canonicalize(left);
    right = canonicalize(right);
    // Written this way to avoid relying on overflow behavior in the source
    // language. `GOLDILOCKS_P - right` is always representable.
    const uint64_t gap = GOLDILOCKS_P - right;
    return left >= gap ? left - gap : left + right;
}

__device__ __forceinline__ uint64_t goldilocks_sub(uint64_t left, uint64_t right) {
    left = canonicalize(left);
    right = canonicalize(right);
    return left >= right ? left - right : GOLDILOCKS_P - (right - left);
}

__device__ __forceinline__ uint64_t goldilocks_mul(uint64_t left, uint64_t right) {
    // Exact for all u64 inputs (including lazy non-canonical representatives)
    // and returns a canonical representative < GOLDILOCKS_P:
    //   left * right = (hi_hi * 2^32 + hi_lo) * 2^64 + low
    //                == low - hi_hi + hi_lo * EPS (mod P)
    // since 2^64 == EPS and 2^96 == -1 (mod P).
    // If low < hi_hi: (2^64 + low - hi_hi) - EPS = P + low - hi_hi in [P - EPS, P - 1].
    // reduced_high = hi_lo * EPS <= EPS^2 = 2^64 - 2*2^32 + 1 = P - 2^32.
    // Hence reduced_low + reduced_high <= 2*2^64 - 2*2^32; on 64-bit wrap,
    // sum <= 2^64 - 2*2^32 so sum + EPS <= P - 2 < P without a second wrap.
    const uint64_t low = left * right;
    const uint64_t high = __umul64hi(left, right);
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

__device__ __forceinline__ uint64_t goldilocks_pow(uint64_t base, uint64_t exponent) {
    uint64_t result = 1;
    while (exponent != 0) {
        if ((exponent & 1U) != 0) {
            result = goldilocks_mul(result, base);
        }
        base = goldilocks_mul(base, base);
        exponent >>= 1;
    }
    return result;
}

// The resident PCS canonicalizes every committed LDE, and interpolation
// tables are serialized with `as_canonical_u64`. Restrict the faster
// canonical-input arithmetic to this boundary instead of weakening the
// representation guarantees of lookup/quotient code, whose host inputs may
// legitimately use lazy representatives.
__device__ __forceinline__ uint64_t canonical_add(uint64_t a,uint64_t b){
    const uint64_t sum=a+b;
    if(sum<a)return sum+GOLDILOCKS_EPSILON;
    return sum>=GOLDILOCKS_P?sum-GOLDILOCKS_P:sum;
}
__device__ __forceinline__ uint64_t canonical_sub(uint64_t a,uint64_t b){
    return a>=b?a-b:GOLDILOCKS_P-(b-a);
}
__device__ __forceinline__ uint64_t canonical_neg(uint64_t a){
    return a==0?0:GOLDILOCKS_P-a;
}
__device__ __forceinline__ uint64_t canonical_mul(uint64_t a,uint64_t b){
    return goldilocks_mul(a,b);
}

} // namespace multi_stark_cuda

#pragma once

#include <stdint.h>

#ifdef AKITA_Q2_HOST_ONLY
#define AKITA_FP128_FN inline
#else
#define AKITA_FP128_FN __device__ __forceinline__
#endif

// Little-endian field elements, p = 2^128 - c. The operations only accept
// canonical inputs. Every reduction folds the high word using 2^128 = c.
namespace akita_sc {

using U = uint32_t;
using W = uint64_t;
constexpr U gap = 0x6a23801f;

struct alignas(16) F {
    U w[4];

    AKITA_FP128_FN static F small(U x) { return {{x,0,0,0}}; }

    AKITA_FP128_FN F canonical() const {
        if ((w[1] & w[2] & w[3]) == UINT32_MAX && w[0] >= 0u - gap)
            return small(w[0]+gap);
        return *this;
    }

    // A product's first fold has carry <= c, so the next addition is
    // bounded by c^2. If it overflows, one more addition of c suffices.
    AKITA_FP128_FN F finish(W high) const {
        F r;
        W carry = high*gap;
        #pragma unroll
        for (int i=0; i<4; ++i) {
            carry += w[i];
            r.w[i] = U(carry);
            carry >>= 32;
        }
        if (carry) {
            carry = gap;
            #pragma unroll
            for (int i=0; i<4; ++i) {
                carry += r.w[i];
                r.w[i] = U(carry);
                carry >>= 32;
            }
        }
        return r.canonical();
    }

    AKITA_FP128_FN F operator+(F b) const {
        F r;
        W carry = 0;
        #pragma unroll
        for (int i=0; i<4; ++i) {
            carry += W(w[i])+b.w[i];
            r.w[i] = U(carry);
            carry >>= 32;
        }
        return r.finish(carry);
    }

    AKITA_FP128_FN F operator-(F b) const {
        F r;
        W borrow = 0;
        #pragma unroll
        for (int i=0; i<4; ++i) {
            W d = W(w[i])-b.w[i]-borrow;
            r.w[i] = U(d);
            borrow = d >> 63;
        }
        borrow *= gap;
        #pragma unroll
        for (int i=0; i<4; ++i) {
            W d = W(r.w[i])-borrow;
            r.w[i] = U(d);
            borrow = d >> 63;
        }
        return r;
    }

    AKITA_FP128_FN F operator*(F b) const {
        U prod[8]{};
        #pragma unroll
        for (int i=0; i<4; ++i) {
            W carry = 0;
            #pragma unroll
            for (int j=0; j<4; ++j) {
                // (2^32-1)^2 plus two 32-bit addends fits in 64 bits.
                carry += W(w[i])*b.w[j] + prod[i+j];
                prod[i+j] = U(carry);
                carry >>= 32;
            }
            prod[i+4] = U(carry);
        }
        F r;
        W carry = 0;
        #pragma unroll
        for (int i=0; i<4; ++i) {
            carry += W(prod[i+4])*gap + prod[i];
            r.w[i] = U(carry);
            carry >>= 32;
        }
        return r.finish(carry);
    }
};

static_assert(sizeof(F) == 16);

AKITA_FP128_FN F fold(F a, F b, F r) { return a + (b-a)*r; }

} // namespace akita_sc

#undef AKITA_FP128_FN

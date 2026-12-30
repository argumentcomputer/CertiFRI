#pragma once

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

#ifdef __CUDACC__
#define AK_HD __host__ __device__ __forceinline__
#else
#define AK_HD inline
#endif

namespace akita {

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using i64 = std::int64_t;
using Digit = std::int16_t;
using Clock = std::chrono::steady_clock;

// Canonical fp128 scalars. q = 2^128 - gap. No floating-point arithmetic.
constexpr u32 gap = 0x6a23801fu;
struct alignas(16) Field {
    u32 x[4];
    AK_HD bool canonical() const {
        return x[0] < (0u - gap) || (x[1] & x[2] & x[3]) != UINT32_MAX;
    }
    AK_HD bool operator==(const Field &b) const {
        return x[0] == b.x[0] && x[1] == b.x[1] && x[2] == b.x[2] && x[3] == b.x[3];
    }
};
static_assert(sizeof(Field) == 16);

template<int Dimension, int Inputs, int Bits, int Planes, int Rows>
struct Pass {
    static constexpr int d = Dimension;
    static constexpr int inputs = Inputs;
    static constexpr int bits = Bits;
    static constexpr int planes = Planes;
    static constexpr int rows = Rows; // independent row products per commitment
    static constexpr int len = inputs * planes;
    static_assert(len % 512 == 0 && inputs % d == 0 && 512 % d == 0);
    static_assert(len <= 65536 && len * (1 << (bits-1)) < (1 << 24));
};
using A  = Pass<512, 2048, 10,  13, 8>;
using B  = Pass< 64,  512,  3,  43, 8>;
using F1 = Pass< 32,  512,  1, 128, 1>;
using F2 = Pass< 16,   32,  1, 128, 1>;

// Shift by q where appropriate. For binary compression take (-x mod q)
// and negate each bit. For A/B recenter the signed lift x with a carry.
template<class S> AK_HD void decompose(Field f, int index, Digit *out) {
    u32 sign = 0;
    if constexpr (S::bits == 1) {
        if (!(f == Field{})) {
            u64 carry = 1;
            for (int j = 0; j < 4; ++j) {
                const u32 modulus = j == 0 ? 0u - gap : UINT32_MAX;
                carry += u64(modulus) + u32(~f.x[j]);
                f.x[j] = u32(carry);
                carry >>= 32;
            }
        }
    } else {
        const u32 low_half = (0u - gap) >> 1;
        const bool neg = f.x[3] > 0x7fffffffu ||
            (f.x[3] == 0x7fffffffu && f.x[2] == UINT32_MAX &&
             f.x[1] == UINT32_MAX && f.x[0] > (low_half | 0x80000000u));
        if (neg) {
            sign = UINT32_MAX;
            u64 carry = gap;
            for (auto &limb : f.x) {
                carry += limb;
                limb = u32(carry);
                carry >>= 32;
            }
        }
    }
    constexpr int half = 1 << (S::bits - 1);
    int carry = 0;
    for (int k = 0; k < S::planes; ++k) {
        const int bit = S::bits * k;
        const int limb = bit / 32;
        const u32 high = limb < 3 ? f.x[limb + 1] : sign;
        const u64 pair = (u64(high) << 32) | f.x[limb];
        const int v = int((pair >> (bit % 32)) & (2*half - 1));
        if constexpr (S::bits == 1) {
            out[k * S::inputs + index] = Digit(-v);
        } else {
            const int y = v + carry;
            carry = y >= half;
            const int col = (index / S::d) * S::planes + k;
            out[col * S::d + index % S::d] = Digit(y - 2*half*carry);
        }
    }
}

// The products contain a normal coefficient and a Montgomery factor.
// p < 2^31 keeps the added correction below 2^64.
template<u32 P, u32 G> struct Prime {
    static constexpr u32 p = P;
    static constexpr u32 generator = G;
    static constexpr u32 inverse() {
        u32 x = 1;
        for (int i = 0; i < 5; ++i) x *= 2u - p*x;
        return 0u - x;
    }
    static constexpr u32 power(u32 x, u32 n) {
        u64 a = 1;
        for (; n; n >>= 1) {
            if (n & 1) a = a*x % p;
            x = u32(u64(x)*x % p);
        }
        return u32(a);
    }
    static constexpr u32 mont(u32 a) { return u32((u64(a) << 32) % p); }
    AK_HD static u32 reduce(u32 a) { return a >= p ? a - p : a; }
    AK_HD static u32 add(u32 a, u32 b) { return reduce(a + b); }
    AK_HD static u32 sub(u32 a, u32 b) { return reduce(a + p - b); }
    AK_HD static u32 mul(u32 a, u32 b) {
        const u64 z = u64(a) * b;
        const u32 k = u32(z) * inverse();
        return reduce(u32((z + u64(k)*p) >> 32));
    }
    AK_HD static u32 lift(Digit a) { return a < 0 ? u32(a) + p : u32(a); }
};
using P0 = Prime<2013265921u, 31u>;
using P1 = Prime<1811939329u, 13u>;
constexpr i64 modulus = i64(P0::p) * P1::p;
static_assert(modulus / 2 > (i64(1) << 56));

// Each output word before carrying is a signed sum of at most len terms
// of magnitude < 2^32 * 2^(bits-1). Thus the centered CRT value is exact.
AK_HD i64 crt(u32 a, u32 b) {
    constexpr u32 inv = P1::power(P0::p % P1::p, P1::p-2);
    static_assert(u64(inv) * P0::p % P1::p == 1);
    const u32 k = P1::mul(P1::sub(b, P1::reduce(a)), P1::mont(inv));
    const i64 x = a + i64(P0::p)*k;
    return x > modulus/2 ? x - modulus : x;
}

AK_HD i64 carryWord(i64 x, u32 &word) {
    word = u32(x);
    return (x - i64(word)) / (i64(1) << 32);
}

AK_HD Field reconstruct(const u32 *a, const u32 *b, int stride) {
    Field x;
    i64 carry = 0;
    for (int j = 0; j < 4; ++j)
        carry = carryWord(crt(a[j*stride], b[j*stride]) + carry, x.x[j]);
    // Fold 2^128 = gap (mod q). The first fold leaves carry 0 or ±1.
    // If nonzero, the residue is within 2^56 of the opposite endpoint.
    for (int i = 0; i < 2; ++i) {
        carry *= gap;
        for (auto &word : x.x) carry = carryWord(carry + word, word);
    }
    if (!x.canonical()) x = Field{{x.x[0] + gap, 0, 0, 0}};
    return x;
}

template<class S> struct Factors {
    u32 twist[S::d], fwd[S::d], rev[S::d], untwist[S::d];
};

template<class S, class P> Factors<S> factors() {
    constexpr int d = S::d;
    constexpr u32 psi = P::power(P::generator, (P::p-1)/(2*d));
    static_assert((P::p-1) % (2*d) == 0 && P::power(psi,d) == P::p-1);
    Factors<S> w{};
    for (int i = 0; i < d; ++i) {
        w.twist[i] = P::mont(P::power(psi,i));
        w.untwist[i] = P::mont(u32(u64(P::power(psi,2*d-i)) * P::power(d,P::p-2) % P::p));
    }
    for (int h = 1; h < d; h *= 2)
        for (int i = 0; i < h; ++i) {
            const int exp = i * (d/h);
            w.fwd[h+i] = P::mont(P::power(psi, exp));
            w.rev[h+i] = P::mont(P::power(psi, 2*d-exp));
        }
    return w;
}

// DIF leaves frequencies in bit-reversed order. The DIT inverse consumes
// that order directly. GPU threads own disjoint pairs within each round.
template<bool Inverse, class P>
AK_HD void butterfly(u32 *x, int lane, int h, const u32 *factors) {
    const int j = lane % h;
    const int i = 2*lane - j;
    const u32 a = x[i], b = x[i+h], w = factors[h+j];
    const u32 y = Inverse ? P::mul(b,w) : b;
    x[i] = P::add(a,y);
    x[i+h] = Inverse ? P::sub(a,y) : P::mul(P::sub(a,b),w);
}

template<class S, class P> void forward(u32 *a, const Factors<S> &w) {
    for (int i = 0; i < S::d; ++i) a[i] = P::mul(a[i], w.twist[i]);
    for (int h = S::d/2; h > 0; h /= 2)
        for (int i = 0; i < S::d/2; ++i) butterfly<false,P>(a, i, h, w.fwd);
}

template<class S, class P> struct Plan {
    Factors<S> w = factors<S,P>();
    std::vector<u32> matrix;

    explicit Plan(const Field *seed) : matrix(4*S::len) {
        for (int limb = 0; limb < 4; ++limb) {
            for (int j = 0; j < S::len; j += S::d) {
                u32 *a = matrix.data() + limb*S::len + j;
                for (int k = 0; k < S::d; ++k) a[k] = seed[j+k].x[limb] % P::p;
                forward<S,P>(a, w);
                for (int k = 0; k < S::d; ++k) a[k] = P::mont(a[k]);
            }
        }
    }
};

template<class S> struct Setup {
    Plan<S,P0> p0;
    Plan<S,P1> p1;
    explicit Setup(const Field *s) : p0(s), p1(s) {}
};

struct Trace {
    Field input[16384], inner[4096], outer[512], first[32], last[16];
};
static_assert(sizeof(Trace) == 21040 * sizeof(Field));
struct Corpus { Field setup[65536]; Trace trace[3]; };
static_assert(sizeof(Corpus) == 2058496);

inline void readCorpus(const char *path, Corpus &data) {
    const u32 one = 1;
    if (*reinterpret_cast<const unsigned char *>(&one) != 1) throw std::runtime_error("little-endian only");
    std::ifstream in(path, std::ios::binary);
    char tag[8];
    if (!in.read(tag, sizeof(tag)) || std::string(tag,sizeof(tag)) != "AK14GPU1" ||
        !in.read(reinterpret_cast<char *>(&data), sizeof(data)) || in.peek() != EOF)
        throw std::runtime_error("invalid or truncated AK14GPU1 fixture");
    for (const auto &v : data.setup)
        if (!v.canonical()) throw std::runtime_error("invalid setup field element");
    for (const auto &t : data.trace)
        for (const auto &v : t.input)
            if (!v.canonical()) throw std::runtime_error("invalid input field element");
}

inline int number(const char *s, int maximum) {
    size_t end{};
    const int count = std::stoi(s, &end);
    if (end != std::string(s).size() || count < 1 || count > maximum)
        throw std::runtime_error("count out of range");
    return count;
}

inline void check(const Field *actual, const Field *expected, int n, const char *name) {
    for (int i = 0; i < n; ++i) {
        if (!(actual[i] == expected[i]))
            throw std::runtime_error(std::string(name) + " mismatch at coefficient " + std::to_string(i));
    }
}

inline void stats(const char *label, std::vector<double> ms, int batch) {
    std::sort(ms.begin(), ms.end());
    const double median = ms[ms.size()/2];
    std::printf("%s batch=%d median_ms=%.6f p95_ms=%.6f per_commit_us=%.3f\n",
                label,batch,median,ms[(95*ms.size()+99)/100-1],median*1000/batch);
}

} // namespace akita

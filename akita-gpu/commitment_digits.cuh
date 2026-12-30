#pragma once
#include "commit.hpp"

namespace akita {

// Private host handle. One immutable dense polynomial owns these
// device digits until its opening takes them or it is dropped.
struct RetainedDigits {
    Digit *data;
    u32 d, positions, planes, bits, blocks;
};

// Eight radix-65536 digits span exactly 128 bits. The largest positive
// balanced representative is 0x7fff in each digit. Larger field elements
// must use the lift x-q even when x is below floor(q/2).
AK_HD void decompose16(Field f, int index, Digit *out) {
    constexpr u32 high = 0x7fff7fffu;
    bool negative = false;
    for (int j = 0; j < 4; ++j)
        if (f.x[j] != high) negative = f.x[j] > high;

    u64 add = negative ? gap : 0;
    for (auto &word : f.x) {
        add += word;
        word = u32(add);
        add >>= 32;
    }
    // Each position holds 1024 coefficients, followed by its next plane.
    int carry = 0;
    for (int j = 0; j < 8; ++j) {
        const int v = int((f.x[j / 2] >> (16 * (j % 2))) & 65535u) + carry;
        carry = v >= 32768;
        out[((index / 1024) * 8 + j) * 1024 + index % 1024] = Digit(v - 65536 * carry);
    }
}

// The maximum A row has 2^22 signed digits of magnitude at most 2^15.
// Six limbs of 22 bits give a signed coefficient bound below 2^59.
// This fits in the centered interval of the two-prime CRT; four 32-bit
// limbs would overflow on the same schedule.
constexpr int limbCount = 6;
static_assert(modulus / 2 > (i64(1) << 59));

AK_HD u32 limb22(const Field &f, int k) {
    const int bit = 22*k, j = bit/32;
    const u64 pair = f.x[j] | (u64(j < 3 ? f.x[j+1] : 0u) << 32);
    return u32(pair >> (bit % 32)) & 0x3fffffu;
}

AK_HD Field reconstruct22(const u32 *a, const u32 *b, int stride) {
    Field x{};
    i64 carry = 0;
    for (int k = 0; k < limbCount; ++k) {
        const int bits = k == 5 ? 18 : 22;
        const int bit = 22*k, j = bit/32, off = bit%32;
        const i64 value = crt(a[k*stride],b[k*stride]) + carry;
        const u32 low = u32(value) & ((1u << bits)-1);
        carry = (value - low) / (i64(1) << bits);
        x.x[j] |= low << off;
        if (off + bits > 32) x.x[j+1] |= low >> (32-off);
    }
    // The top limb uses only 18 bits. The remaining signed carry fits in
    // 38 bits. Multiply it by gap in two pieces to keep every sum in i64.
    const i64 upper = (carry - i64(u32(carry))) / (i64(1) << 32);
    carry = carryWord(i64(u32(carry))*gap + x.x[0],x.x[0]);
    carry += upper*gap;
    for (int j = 1; j < 4; ++j) carry = carryWord(carry + x.x[j],x.x[j]);
    // One final fold suffices after the carry has shrunk to -1, 0 or 1.
    carry *= gap;
    for (auto &word : x.x) carry = carryWord(carry + word,word);
    if (!x.canonical()) x = Field{{x.x[0] + gap,0,0,0}};
    return x;
}

} // namespace akita

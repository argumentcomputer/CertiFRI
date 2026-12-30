// Differential tests for the sparse CUDA fold. This reference uses signed
// magnitudes and direct scatter, independent of the kernel's word slicing.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <vector>
#include "fold.h"

using std::uint32_t;
using std::int32_t;
using U128 = unsigned __int128;
constexpr U128 q = U128(0)-0x6a23801fu;

static void require(bool ok, const char *message) {
    if (!ok) throw std::runtime_error(message);
}

static void test(int d, int bits, int planes) {
    constexpr int blocks = 7, positions = 3;
    const int n = blocks*positions*d - d - 3; // implicit partial final block
    const int radix = 1 << bits;
    const U128 threshold = bits == 16 ? (~U128(0)/65535)*32767 : q/2;
    std::vector<U128> src(n);
    std::vector<int8_t> tight(n);
    for (int i=0; i<n; ++i) {
        src[i] = ((U128(i)*0x9e3779b97f4a7c15ULL << 64)
                  | (uint64_t(i+1)*0x85ebca6b27d4eb2fULL)) % q;
        tight[i] = int8_t(i%256 - 128);
    }
    const U128 cases[] = {0,1,511,512,32767,32768,65535,threshold,threshold+1,
                           q/2,q/2+1,q-32768,q-1};
    std::copy(std::begin(cases),std::end(cases),src.begin());
    std::vector<int32_t> expected(positions*planes*d), got(expected.size());
    std::vector<uint32_t> offsets{0}, terms;
    for (int b=0; b<blocks; ++b) {
        for (int t=0; t<41; ++t) {
            const int c = t % 4 < 2 ? 1 + t%2 : -1 - t%2;
            terms.push_back(uint32_t((b*11+t*17)%d) | (uint32_t(128+c)<<16));
        }
        offsets.push_back(terms.size());
    }
    for (int i=0; i<n; ++i) {
        const int b = i/(positions*d), p = i/d%positions;
        const bool neg = src[i] > threshold;
        U128 mag = neg ? q-src[i] : src[i];
        for (int k=0; k<planes; ++k) {
            int x = tight[i];
            if (bits) {
                x = int(mag%radix);
                mag /= radix;
                if (x > radix/2 || (!neg && x == radix/2)) {
                    x -= radix;
                    ++mag;
                }
                if (neg) x = -x;
            }
            for (uint32_t t=offsets[b]; t<offsets[b+1]; ++t) {
                const int shift = int(terms[t]&65535u), c = int(terms[t]>>16) - 128;
                const int j = i%d+shift;
                expected[(p*planes+k)*d+j%d] += (j >= d ? -1 : 1)*x*c;
            }
        }
        require(!bits || !mag, "residue cannot be represented by the selected digits");
    }
    float ms = 0;
    const void *in = bits ? static_cast<const void *>(src.data())
                          : static_cast<const void *>(tight.data());
    auto run = [&](size_t length) {
        return akita_fold_fp128(in,length,d,positions,planes,bits,offsets.data(),
                                terms.data(),blocks,got.data(),&ms,nullptr);
    };
    require(run(n)==0 && got==expected, "sparse CUDA fold mismatch");
    std::printf("fold d=%d bits=%d planes=%d checked=%zu kernel_ms=%.5f\n",
                d,bits,planes,got.size(),ms);
    require(run(0)==0 && got==std::vector<int32_t>(got.size()), "nonzero empty source");
    terms[0] = uint32_t(d) | (129u<<16);
    require(run(n)==-1, "out-of-range shift accepted");
    terms[0] = terms[1];
    require(run(n)==-1, "duplicate shift accepted");
    terms[0] = 128u<<16;
    require(run(n)==-1, "zero coefficient accepted");
    offsets.back() = 0;
    require(akita_fold_fp128(in,n,d,positions,planes,bits,offsets.data(),
                              nullptr,blocks,got.data(),&ms,nullptr)==-1,
            "offset beyond term array accepted");
    if (bits == 16) {
        // This bound is exactly 2^31, one past the permitted signed maximum.
        terms.resize(512);
        for (uint32_t j=0; j<512; ++j) terms[j]=j; // coefficients -128
        std::fill(offsets.begin()+1,offsets.end(),512);
        require(run(n)==-2, "excessive accumulator bound accepted");
    }
}

int main() try {
    test(512,10,13);
    test(512,9,15);
    test(1024,16,8);
    for (int d : {64,128,256,512,1024,2048}) test(d,0,1);
    return 0;
} catch (const std::exception &e) {
    std::fprintf(stderr,"failed: %s\n",e.what());
    return 1;
}

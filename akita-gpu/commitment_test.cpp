#include "commitment.h"
#include "fold.h"
#include "commitment_digits.cuh"

#include <numeric>
#include <random>

using namespace akita;
using U = unsigned __int128;
constexpr U q = U(0) - gap;
constexpr U threshold = (~U(0) / 65535) * 32767;
constexpr U inputs[] = {threshold,threshold+1,threshold-1,q/2,q/2+1,
                        0,1,q-1,q-32768,32768,32767,U(1)<<64};

static Field encode(U x) {
    return Field{{u32(x),u32(x>>32),u32(x>>64),u32(x>>96)}};
}

static void expect(bool success, const char *what) {
    if (!success) throw std::runtime_error(what);
}

// Reference digits via successive signed magnitude divisions. The
// radix-65536 upper endpoint is below q/2 despite full field coverage.
static std::vector<int> digits(U x, int bits, int planes) {
    std::vector<int> out;
    if (bits == 1) {
        for (int k = 0; k < planes; ++k)
            out.push_back(-int((((q-x)%q)>>k)&1));
        return out;
    }
    const int base = 1 << bits;
    const bool neg = x > (bits == 16 ? threshold : q/2);
    U v = neg ? q-x : x;
    for (int k = 0; k < planes; ++k) {
        int z = int(v % base);
        if (neg) z = -z;
        if (z >= base/2) z -= base;
        if (z < -base/2) z += base;
        out.push_back(z);
        v = (neg ? v + U(z) : v - U(z)) / base;
    }
    expect(!v,"unrepresentable digit");
    return out;
}

static void checkArithmetic() {
    std::mt19937_64 random(7);
    std::vector<Digit> out(8192);
    auto residue = [](i64 n, u32 p) { return u32((n % p + p) % p); };
    for (int i = 0; i < 5000; ++i) {
        U x = i < int(std::size(inputs)) ? inputs[i] : ((U(random())<<64) | random()) % q;
        Field f = encode(x);
        decompose16(f,0,out.data());
        auto expected = digits(x,16,8);
        for (int j = 0; j < 8; ++j) expect(out[j*1024] == expected[j],"digit mismatch");
        // Include extreme signed multipliers and products well beyond 64 bits.
        const i64 scale = i % 3 == 0 ? -(i64(1)<<37) :
                          i % 3 == 1 ? (i64(1)<<37)-1 : i64(random() >> 28);
        u32 a[6], b[6];
        for (int j = 0; j < 6; ++j) {
            i64 v = scale * limb22(f,j);
            a[j] = residue(v,P0::p);
            b[j] = residue(v,P1::p);
        }
        // Compute x*scale modulo q with only modular additions.
        U acc = 0;
        auto add = [](U l, U r) { return l >= q-r ? l-(q-r) : l+r; };
        for (u64 k = u64(scale < 0 ? -scale : scale); k; k >>= 1) {
            if (k&1) acc = add(acc,x);
            x = add(x,x);
        }
        if (scale < 0 && acc) acc = q-acc;
        expect(reconstruct22(a,b,1) == encode(acc),"CRT reconstruction mismatch");
    }
    std::puts("arithmetic: 5000 cases passed");
}

#ifndef AKITA_HOST_ONLY
// Structured dense oracle. For each column c, use constant -w_c at all
// coefficients and one extra -1 at X^(d-1). Negacyclic convolution is then
// a prefix sum plus a signed shift. No NTT or CRT is used by this oracle.
static void checkStage(int d, int cols, int bits, int planes, int batch = 3) {
    const int len = cols*d, width = len/planes;
    std::vector<Field> matrix(len), src(width*batch), result(d*batch), ref(d*batch);
    for (int c = 0; c < cols; ++c)
        for (int k = 0; k < d; ++k)
            matrix[c*d+k] = encode(q - (1+c%257) - (k==d-1));
    std::vector<std::vector<int>> vectors;
    for (auto x : inputs) vectors.push_back(digits(x,bits,planes));
    for (int r = 0; r < batch; ++r) {
        std::vector<i64> total(d), next(d);
        for (int i = 0; i < width; ++i) {
            int choice = r < 2 ? r : int((r+i) % std::size(inputs));
            src[r*width+i] = encode(inputs[choice]);
            for (int k = 0; k < planes; ++k) {
                int c = bits == 1 ? k*(width/d) + i/d : (i/d)*planes+k;
                int v = vectors[choice][k];
                total[i%d] += i64(1+c%257) * v;
                next[i%d] += v;
            }
        }
        i64 value = std::accumulate(total.begin(),total.end(),i64(0));
        for (int k = 0; k < d; ++k) {
            value -= 2*total[k];
            i64 y = value + (k == d-1 ? -next[0] : next[k+1]);
            ref[r*d+k] = encode(y < 0 ? q-U(-y) : U(y));
        }
    }
    auto invoke = [&](size_t size, void **save = nullptr) {
        return akita_commit_stage(matrix.data(),matrix.size(),src.data(),size,result.data(),
                                  result.size(),d,cols,1,batch,bits,planes,bits==1,save);
    };
    void *cache = nullptr;
    expect(invoke(src.size(),d >= 512 ? &cache : nullptr) == 0,"valid stage rejected");
    check(result.data(),ref.data(),d*batch,"dense stage");
    if (d >= 512) {
        expect(cache != nullptr,"no retained A digits");
        std::vector<u32> offsets(batch+1),terms(batch);
        for (int i = 0; i < batch; ++i) {
            offsets[i+1] = i+1;
            terms[i] = u32((23*i)%d) | (u32(i%2 ? 127 : 129)<<16);
        }
        std::vector<int32_t> cached(len), streamed(len);
        auto fold = [&](void *handle, int32_t *out, int positions) {
            float ms;
            return akita_fold_fp128(src.data(),src.size(),d,positions,planes,bits,
                                    offsets.data(),terms.data(),batch,out,&ms,handle);
        };
        expect(fold(cache,cached.data(),cols/planes+1)==-1,"wrong cache geometry accepted");
        expect(fold(cache,cached.data(),cols/planes)==0,"cached fold failed");
        akita_drop_digits(cache);
        expect(fold(nullptr,streamed.data(),cols/planes)==0 && streamed==cached,
               "cached and streamed folds differ");
    }
    expect(invoke(src.size()-1) == 1,"truncated input passed");
    if (d == 16) {
        src[0] = encode(q);
        expect(invoke(src.size()) == 2,"noncanonical input passed");
        src[0] = encode(0);
        matrix.back() = encode(q);
        expect(invoke(src.size()) == 2,"noncanonical setup passed");
    }
    std::printf("verified d=%d cols=%d bits=%d planes=%d batch=%d\n",d,cols,bits,planes,batch);
}
#endif

int main() try {
    checkArithmetic();
#ifndef AKITA_HOST_ONLY
    checkStage(512,52,10,13);
    checkStage(512,480,9,15);
    checkStage(1024,1024,16,8);
    checkStage(1024,2048,16,8);
    // The largest row fits 16 input vectors per device tile. Exercise
    // the first tail vector as well.
    checkStage(1024,4096,16,8,17);
    for (int cols : {344,2752,11008,22016,44032}) checkStage(64,cols,3,43);
    checkStage(32,2048,1,128);
    checkStage(16,256,1,128);
#endif
    return 0;
} catch (const std::exception &e) {
    std::fprintf(stderr,"%s\n",e.what());
    return 1;
}

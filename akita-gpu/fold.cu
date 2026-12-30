// Sparse negacyclic challenge folds for the fp128 benchmark.
// An unchunked fold has one output vector per (position, digit) pair.
#include "commitment_digits.cuh"
#include "fold.h"
#include <cuda_runtime.h>
#include <limits>

namespace {
using namespace akita;
using I32 = std::int32_t;

template<class T> struct Buffer {
    T *p = nullptr;
    ~Buffer() { if (p) cudaFree(p); }
};

struct Event {
    cudaEvent_t event = nullptr;
    ~Event() { if (event) cudaEventDestroy(event); }
};

// Shared with the benchmark's commitment path. The 9- and 10-bit
// decompositions have spare bits, whereas 16 x 8 uses the exact-width
// centering threshold, which differs from floor(q/2).
template<int Bits, int Planes>
__global__ void split(const Field *src, Digit *out, int n) {
    const int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    if constexpr (Bits == 16)
        decompose16(src[i],i,out);
    else
        decompose<Pass<512,512,Bits,Planes,1>>(src[i],i,out);
}

// Share one ring across threads, with the negated copy shifted left by D.
// Each term at X^p adds c * digit[(j-p) mod D] to position j, negated
// precisely for j < p since X^D = -1. Adjacent lanes read adjacent words.
template<int D, class T>
__global__ void sparse(const T *digits, const u32 *offsets, const u32 *terms,
                       int first, int count, int rows, int groups, I32 *out) {
    constexpr int threads = D < 128 ? D : 128;
    constexpr int perThread = D / threads;
    const int lane = threadIdx.x;
    const int row = blockIdx.x % rows;
    const int group = blockIdx.x / rows;
    __shared__ I32 anti[2 * D];
    I32 sum[perThread]{};
    for (int b = group; b < count; b += groups) {
        const T *ring = digits + (b*rows + row)*D;
        #pragma unroll
        for (int i=0; i<perThread; ++i) {
            const int j = i*threads + lane;
            const I32 v = ring[j];
            anti[j] = -v;
            anti[D+j] = v;
        }
        __syncthreads();
        for (u32 k=offsets[first+b]; k<offsets[first+b+1]; ++k) {
            const u32 term = terms[k];
            const I32 coeff = I32(term >> 16) - 128;
            const int base = D + lane - int(term & 65535u);
            #pragma unroll
            for (int i=0; i<perThread; ++i)
                sum[i] += coeff * anti[base + i*threads];
        }
        __syncthreads();
    }
    #pragma unroll
    for (int i=0; i<perThread; ++i)
        atomicAdd(out + row*D + i*threads + lane, sum[i]);
}

template<class T>
void launch(const T *digits, const u32 *offsets, const u32 *terms,
            int d, int first, int count, int rows, I32 *out) {
    const int groups = std::min(count, (8192+rows-1)/rows);
    const int threads = std::min(128, d);
    const int grid = rows * groups;
    switch (d) {
#define LAUNCH(D) case D: sparse<D><<<grid,threads>>>(digits,offsets,terms,first,count,rows,groups,out); break
        LAUNCH(64);
        LAUNCH(128);
        LAUNCH(256);
        LAUNCH(512);
        LAUNCH(1024);
        LAUNCH(2048);
#undef LAUNCH
    }
}
} // namespace

// Host buffers. src contains scalars canonical fp128 residues, or scalars
// signed bytes for the tight witness path (bits=0, planes=1). Missing tail
// coefficients are zero. offsets contains blocks+1 entries indexing terms.
// The caller allocates positions*planes*d signed 32-bit output coefficients.
extern "C" int akita_fold_fp128(const void *src, size_t scalars, u32 d, u32 positions,
                                 u32 planes, u32 bits, const u32 *offsets, const u32 *terms,
                                 u32 blocks, I32 *out, float *elapsed_ms, const void *retained) {
    constexpr size_t tileBytes = 256u << 20;
    if (!offsets || !out || !elapsed_ms || (!src && scalars) || !positions || !blocks ||
        offsets[0] != 0 || blocks > (1u<<20) || positions > (1u<<20)) return -1;
    const bool tight = bits == 0 && planes == 1 && d >= 64 && d <= 2048 && !(d & (d-1));
    const auto *cache = static_cast<const RetainedDigits *>(retained);
    if (cache && (tight || cache->d != d || cache->positions != positions ||
                  cache->planes != planes || cache->bits != bits || cache->blocks != blocks))
        return -1;
    if (!(tight || (d == 1024 && bits == 16 && planes == 8) ||
          (d == 512 && ((bits == 10 && planes == 13) || (bits == 9 && planes == 15))))) return -1;
    const size_t width = size_t(positions) * d;
    const size_t bytes = tight ? 1 : sizeof(Field);
    const size_t tileBlocks = tileBytes / (width*bytes);
    if (!tileBlocks || scalars > width*blocks || width*planes > (1u<<25)) return -1;
    if (offsets[blocks] != 0 && !terms) return -1;
    // Check the signed bound before any accumulation. It bounds every
    // partial sum too, independently of the atomic reduction order.
    const u64 digitMax = tight ? 128u : (1u << (bits-1));
    u64 mass = 0;
    for (u32 i=0; i<blocks; ++i) {
        if (offsets[i+1] < offsets[i] || offsets[i+1] > offsets[blocks] ||
            offsets[i+1]-offsets[i] > d) return -1;
        u64 seen[2048/64]{};
        for (u32 j=offsets[i]; j<offsets[i+1]; ++j) {
            const u32 word = terms[j];
            const u32 p = word & 65535u;
            const int v = int(word >> 16) - 128;
            if (p >= d || !v || v > 127) return -1;
            const u64 mask = u64(1) << (p % 64);
            if (seen[p/64] & mask) return -1;
            seen[p/64] |= mask;
            mass += v < 0 ? -v : v;
        }
    }
    if (digitMax*mass > u64(std::numeric_limits<I32>::max())) return -2;
    *elapsed_ms = 0;
    if (!scalars || !mass) {
        std::fill_n(out,width*planes,0);
        return 0;
    }
    const size_t liveBlocks = (scalars+width-1) / width;
    const size_t tile = std::min(liveBlocks,tileBlocks);
    const int rows = int(positions*planes);
    Buffer<unsigned char> data;
    Buffer<Digit> digits;
    Buffer<u32> idx, packed;
    Buffer<I32> result;
    Event start,stop;
#define CHECK(expr) do { const auto rc = (expr); if (rc != cudaSuccess) return int(rc); } while (0)
    if (!cache) CHECK(cudaMalloc(&data.p,tile*width*bytes));
    if (!cache && !tight) CHECK(cudaMalloc(&digits.p,tile*width*planes*sizeof(Digit)));
    CHECK(cudaMalloc(&idx.p,(blocks+1)*sizeof(u32)));
    CHECK(cudaMalloc(&packed.p,size_t(offsets[blocks])*sizeof(u32)));
    CHECK(cudaMalloc(&result.p,width*planes*sizeof(I32)));
    CHECK(cudaMemcpy(idx.p,offsets,(blocks+1)*sizeof(u32),cudaMemcpyHostToDevice));
    CHECK(cudaMemcpy(packed.p,terms,size_t(offsets[blocks])*sizeof(u32),cudaMemcpyHostToDevice));
    CHECK(cudaMemset(result.p,0,width*planes*sizeof(I32)));
    CHECK(cudaEventCreate(&start.event));
    CHECK(cudaEventCreate(&stop.event));
    for (size_t first=0; first<liveBlocks; first+=tile) {
        const int count = int(std::min(tile,liveBlocks-first));
        const int n = int(count*width);
        const size_t live = std::min<size_t>(n,scalars-first*width);
        if (!cache) {
            CHECK(cudaMemcpy(data.p,static_cast<const unsigned char *>(src)+first*width*bytes,
                             live*bytes,cudaMemcpyHostToDevice));
            if (live < size_t(n)) CHECK(cudaMemset(data.p+live*bytes,0,(n-live)*bytes));
        }
        CHECK(cudaEventRecord(start.event));
        if (cache) {
            launch(cache->data+first*width*planes,idx.p,packed.p,d,int(first),count,rows,result.p);
        } else if (tight) {
            launch(reinterpret_cast<const std::int8_t *>(data.p),idx.p,packed.p,d,
                   int(first),count,rows,result.p);
        } else {
            const Field *values = reinterpret_cast<const Field *>(data.p);
            const int grid = (n+255)/256;
            if (bits == 16) split<16,8><<<grid,256>>>(values,digits.p,n);
            if (bits == 10) split<10,13><<<grid,256>>>(values,digits.p,n);
            if (bits == 9) split<9,15><<<grid,256>>>(values,digits.p,n);
            CHECK(cudaGetLastError());
            launch(digits.p,idx.p,packed.p,d,int(first),count,rows,result.p);
        }
        CHECK(cudaGetLastError());
        CHECK(cudaEventRecord(stop.event));
        CHECK(cudaEventSynchronize(stop.event));
        float elapsed = 0;
        CHECK(cudaEventElapsedTime(&elapsed,start.event,stop.event));
        *elapsed_ms += elapsed;
    }
    CHECK(cudaMemcpy(out,result.p,width*planes*sizeof(I32),cudaMemcpyDeviceToHost));
#undef CHECK
    return 0;
}

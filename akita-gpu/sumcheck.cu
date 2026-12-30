// Prover-only fp128 sum-check primitives for the pinned Akita schedules.
// The Rust transcript determines every challenge and omitted coefficient.
#include <cuda_runtime.h>
#include <algorithm>
#include <cstdio>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <utility>
#include "fp128.cuh"

namespace akita_sc {

constexpr int threads = 128;
constexpr size_t max_cells = size_t{1} << 28;
constexpr int max_blocks = 4096;

static void checked(cudaError_t status) {
    if (status != cudaSuccess) throw std::runtime_error(cudaGetErrorString(status));
}

static void require(bool ok) {
    if (!ok) throw std::invalid_argument("invalid sum-check geometry or state transition");
}

template<class T> struct Device {
    T *ptr = nullptr;
    size_t size = 0;
    Device(const Device &) = delete;
    Device &operator=(const Device &) = delete;
    explicit Device(size_t n) : size(n) {
        if (n) checked(cudaMalloc(&ptr, n*sizeof(T)));
    }
    ~Device() { if (ptr) cudaFree(ptr); }
    void upload(const void *src, size_t n) {
        require(n <= size && (n == 0 || src));
        if (n) checked(cudaMemcpy(ptr,src,n*sizeof(T),cudaMemcpyHostToDevice));
    }
};

static int blocks(size_t n) {
    return int(std::min<size_t>(max_blocks, (n+threads-1)/threads));
}

__device__ F warp_sum(F a) {
    #pragma unroll
    for (int width=16; width; width/=2) {
        F other;
        #pragma unroll
        for (int j=0; j<4; ++j)
            other.w[j] = __shfl_down_sync(0xffffffffu,a.w[j],width);
        a = a + other;
    }
    return a;
}

template<int N>
__device__ void block_sum(F (&v)[N], F *out) {
    __shared__ F part[N][threads/32];
    int warp = threadIdx.x/32, lane = threadIdx.x%32;
    #pragma unroll
    for (int j=0; j<N; ++j) {
        F a = warp_sum(v[j]);
        if (!lane) part[j][warp] = a;
    }
    __syncthreads();
    if (!warp) {
        #pragma unroll
        for (int j=0; j<N; ++j) {
            F a = warp_sum(lane < threads/32 ? part[j][lane] : F{});
            if (!lane) out[blockIdx.x*N+j] = a;
        }
    }
}

template<int N> __global__ void finish_sum(const F *in, int n, F *out) {
    F a[N]{};
    for (int i=threadIdx.x; i<n; i+=threads) {
        #pragma unroll
        for (int j=0; j<N; ++j) a[j] = a[j] + in[N*i+j];
    }
    block_sum(a,out);
}

struct Reduction {
    Device<F> partial{max_blocks*5}, total{5};
    template<int N> void finish(int n, void *out) {
        checked(cudaGetLastError());
        finish_sum<N><<<1,threads>>>(partial.ptr,n,total.ptr);
        checked(cudaGetLastError());
        checked(cudaMemcpy(out,total.ptr,N*sizeof(F),cudaMemcpyDeviceToHost));
    }
};

// Rust's GruenSplitEq stores two short suffix tables. The current
// coordinate has been factored out and must not be included here.
struct Weights {
    const F *low, *high;
    unsigned split;
    __device__ F get(unsigned j) const {
        return low[j & (split-1)] * high[j/split];
    }
};

static Weights weights(Device<F> &buf, const void *low, size_t n, const void *high, size_t m,
                       size_t pairs) {
    require(n && m && low && high && n<=max_cells && m<=max_cells &&
            (n & (n-1)) == 0 && (m & (m-1)) == 0 && n*m >= pairs && n+m <= buf.size);
    buf.upload(low,n);
    checked(cudaMemcpy(buf.ptr+n,high,m*sizeof(F),cudaMemcpyHostToDevice));
    return {buf.ptr,buf.ptr+n,unsigned(n)};
}

// Consume Akita's packed, little-endian two's-complement digits in place.
__global__ void make_image(const uint8_t *digits, unsigned width, unsigned live, F *image) {
    for (unsigned i=blockIdx.x*threads+threadIdx.x; i<live; i+=threads*gridDim.x) {
        const unsigned bit=i*width, pos=bit/8, shift=bit%8;
        unsigned word=digits[pos];
        if (shift+width>8) word |= unsigned(digits[pos+1])<<8;
        const int sign=1<<(width-1);
        const int raw=int((word>>shift)&((1u<<width)-1));
        const int d=(raw^sign)-sign;
        image[i] = F::small(d*(d+1));
    }
}

__device__ F at(const F *x, unsigned n, unsigned i) { return i < n ? x[i] : F{}; }

__global__ void fold_pairs(const F *x, unsigned n, F r, F *y, unsigned out_n) {
    for (unsigned i=blockIdx.x*threads+threadIdx.x; i<out_n; i+=threads*gridDim.x)
        y[i] = fold(at(x,n,2*i),at(x,n,2*i+1),r);
}

// Accumulate the nonconstant coefficients of Q(a + X*d), weighted by
// the remaining equality polynomial. Q has roots 0,2 (and 6,12 for b=8).
template<int D>
__global__ void range_round(const F *x, unsigned live, Weights eq, F *out) {
    F sums[D]{};
    for (unsigned i=blockIdx.x*threads+threadIdx.x; 2*i<live; i+=threads*gridDim.x) {
        F a=x[2*i], d=at(x,live,2*i+1)-a;
        F wd=eq.get(i)*d;
        if constexpr (D == 2) {
            sums[0]=sums[0]+(a+a-F::small(2))*wd;
            sums[1]=sums[1]+wd*d;
        } else {
            F b=a-F::small(5), b2=b*b, wd2=wd*d, wd3=wd2*d;
            F m=wd*((b2-F::small(21))*b-F::small(16));
            F n=wd2*(b2-F::small(7));
            F k=wd3*b;
            sums[0]=sums[0]+(m+m)+(m+m);
            F triple=n+n+n;
            sums[1]=sums[1]+triple+triple;
            sums[2]=sums[2]+(k+k)+(k+k);
            sums[3]=sums[3]+wd3*d;
        }
    }
    block_sum(sums,out);
}

struct Range {
    Device<F> a,b,eq;
    Reduction red;
    F *src, *dst;
    unsigned live, domain, degree;
    bool pending = false;

    Range(const uint8_t *digits, size_t bytes, unsigned width, unsigned n, unsigned size, unsigned d)
        : a(n), b((n+1)/2), eq(2u << ((__builtin_ctz(size)+1)/2)),
          src(a.ptr), dst(b.ptr), live(n), domain(size), degree(d) {
        Device<uint8_t> data(bytes);
        data.upload(digits,bytes);
        make_image<<<blocks(n),threads>>>(data.ptr,width,n,src);
        checked(cudaGetLastError());
        checked(cudaDeviceSynchronize());
    }
    void round(const void *lo, size_t n, const void *hi, size_t m, void *out) {
        require(domain>1 && !pending && out && n<=domain && m<=domain && n*m==domain/2);
        auto w=weights(eq,lo,n,hi,m,(live+1)/2);
        int count=blocks((live+1)/2);
        if (degree==2) {
            range_round<2><<<count,threads>>>(src,live,w,red.partial.ptr);
            red.finish<2>(count,out);
        } else {
            range_round<4><<<count,threads>>>(src,live,w,red.partial.ptr);
            red.finish<4>(count,out);
        }
        pending=true;
    }
    void bind(F r, void *final) {
        require(domain>1 && pending && ((domain==2) == (final!=nullptr)));
        unsigned next=(live+1)/2;
        fold_pairs<<<blocks(next),threads>>>(src,live,r,dst,next);
        checked(cudaGetLastError());
        std::swap(src,dst);
        live=next;
        domain/=2;
        pending=false;
        if (final) checked(cudaMemcpy(final,src,sizeof(F),cudaMemcpyDeviceToHost));
    }
};

// The fused lane message consists of the three equality-weighted
// coefficients of w(X)(w(X)+1), and the at-one and quadratic terms of w(X)q(X).
__global__ void lane_round(const F *w, unsigned live, const F *q, unsigned width,
                           Weights eq, F *out) {
    F sums[5]{};
    for (unsigned i=blockIdx.x*threads+threadIdx.x; 2*i<live; i+=threads*gridDim.x) {
        F a=w[2*i], b=at(w,live,2*i+1), d=b-a;
        F lo=at(q,width,2*i), hi=at(q,width,2*i+1), e=eq.get(i);
        sums[0]=sums[0]+e*(a*a+a);
        sums[1]=sums[1]+e*(d*(a+a+F::small(1)));
        sums[2]=sums[2]+e*(d*d);
        sums[3]=sums[3]+b*hi;
        sums[4]=sums[4]+d*(hi-lo);
    }
    block_sum(sums,out);
}

static F read_scalar(const void *x) {
    F f;
    std::memcpy(&f,x,sizeof(F));
    return f;
}

} // namespace akita_sc

// C ABI. All lengths are element counts. No device pointer is dereferenced by Rust.
using namespace akita_sc;
#define SC_FAIL(error) catch (const std::exception &e) { \
    std::fprintf(stderr,"Akita CUDA sumcheck: %s\n",e.what()); return error; }

extern "C" void *akita_range_start_packed(const uint8_t *digits, size_t bytes, unsigned width,
                                          size_t n, size_t size, unsigned degree) {
    try {
        require(digits && n && n<=size && size>=2 && size<=max_cells &&
                (size & (size-1))==0 && (degree==2 || degree==4));
        require(width>=1 && width<=8 && bytes==(n*width+7)/8);
        return new Range(digits,bytes,width,n,size,degree);
    } SC_FAIL(nullptr)
}
extern "C" int akita_range_round(void *ctx, const void *low, size_t n,
                                 const void *high, size_t m, void *out) {
    try {
        require(ctx);
        static_cast<Range*>(ctx)->round(low,n,high,m,out);
        return 0;
    } SC_FAIL(1)
}
extern "C" int akita_range_bind(void *ctx, const void *r, void *final) {
    try {
        require(ctx && r);
        static_cast<Range*>(ctx)->bind(read_scalar(r),final);
        return 0;
    } SC_FAIL(1)
}
extern "C" void akita_range_drop(void *ctx) { delete static_cast<Range*>(ctx); }

extern "C" int akita_lane_round(const void *w, size_t n, const void *q, size_t m, const void *r,
                                const void *lo, size_t nl, const void *hi, size_t nh,
                                void *wf, size_t nw, void *qf, size_t nq, void *out) {
    try {
        require(n && n<=max_cells && m<=max_cells && nl && nh && nl+nh<=2*max_cells &&
                nl<=max_cells && nh<=max_cells && out && w && (m==0 || q));
        size_t live=r ? (n+1)/2 : n, pairs=(live+1)/2;
        require(r ? (wf && qf && nw==live && nq==std::max((m+1)/2,2*pairs))
                  : (!wf && !qf && !nw && !nq));
        Device<F> a(n), b(m), next_w(nw), next_q(nq), eq(nl+nh);
        a.upload(w,n);
        b.upload(q,m);
        auto weights_ab=weights(eq,lo,nl,hi,nh,pairs);
        if (r) {
            F x=read_scalar(r);
            fold_pairs<<<blocks(nw),threads>>>(a.ptr,n,x,next_w.ptr,nw);
            checked(cudaGetLastError());
            fold_pairs<<<blocks(nq),threads>>>(b.ptr,m,x,next_q.ptr,nq);
            checked(cudaGetLastError());
        }
        int count=blocks(pairs);
        Reduction red;
        lane_round<<<count,threads>>>(r ? next_w.ptr : a.ptr,live,r ? next_q.ptr : b.ptr,
                                     r ? nq : m,weights_ab,red.partial.ptr);
        red.finish<5>(count,out);
        if (r) {
            checked(cudaMemcpy(wf,next_w.ptr,nw*sizeof(F),cudaMemcpyDeviceToHost));
            checked(cudaMemcpy(qf,next_q.ptr,nq*sizeof(F),cudaMemcpyDeviceToHost));
        }
        return 0;
    } SC_FAIL(1)
}

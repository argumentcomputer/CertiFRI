// Tiled root commitment for the fp128 prover, including the nv=28 schedule.
#include "commitment.h"
#include "commitment_digits.cuh"
#include <cuda_runtime.h>

namespace {
using namespace akita;

constexpr int threads = 256;
constexpr int tileDigits = 1 << 26;
constexpr int productSteps = 32;

void checked(cudaError_t status) {
    if (status != cudaSuccess) throw std::runtime_error(cudaGetErrorString(status));
}

template<class T> struct Device {
    T *p;
    explicit Device(size_t count) { checked(cudaMalloc(&p,count*sizeof(T))); }
    ~Device() { if (p) cudaFree(p); }
    Device(const Device &) = delete;
    Device &operator=(const Device &) = delete;
    void upload(const void *src, size_t count) {
        checked(cudaMemcpy(p,src,count*sizeof(T),cudaMemcpyHostToDevice));
    }
    void download(void *dst, size_t count) const {
        checked(cudaMemcpy(dst,p,count*sizeof(T),cudaMemcpyDeviceToHost));
    }
};

template<int D> struct Geometry { static constexpr int d = D; };

// A balanced vector is in position, digit, coefficient order. F1/F2
// use negative binary planes spanning the entire incoming vector.
template<int D, int Bits, int Planes> struct Shape {
    static constexpr int d = D, bits = Bits, planes = Planes;
};
template<int D> struct Shape<D,1,128> {
    static constexpr int d = D, bits = 1, planes = 128;
    static constexpr int inputs = D == 32 ? 512 : 32;
};

template<class S> __global__ void expand(const Field *src, Digit *digits,
                                        int inputs, int total, u32 *failure) {
    const int i = blockIdx.x * threads + threadIdx.x;
    if (i >= total) return;
    const Field f = src[i];
    if (!f.canonical()) atomicExch(failure, 1u);
    Digit *out = digits + (i / inputs) * inputs * S::planes;
    if constexpr (S::bits == 16) decompose16(f,i % inputs,out);
    else decompose<S>(f,i % inputs,out);
}

// DIF over 512 or 1024 values in a block. No transform crosses a ring
// boundary. Matrix coefficients are converted to Montgomery form once,
// whereas input frequencies and output residues use normal form.
template<int D, class P, bool Matrix> __global__ void forwardRows(
        const Field *matrix, const Digit *digits, const Factors<Geometry<D>> *w,
        int len, u32 *out, u32 *failure) {
    constexpr int tile = D > 512 ? D : 512;
    __shared__ u32 a[tile];
    const int t = threadIdx.x, off = blockIdx.x * tile;
    const int k = blockIdx.y;
    for (int j = t; j < tile; j += threads) {
        u32 coeff;
        if constexpr (Matrix) {
            Field f = matrix[off+j];
            if (k == 0 && !f.canonical()) atomicExch(failure, 1u);
            coeff = limb22(f,k);
        } else {
            coeff = P::lift(digits[off+j]);
        }
        a[j] = P::mul(coeff,w->twist[j%D]);
    }
    __syncthreads();
    #pragma unroll
    for (int h = D/2; h > 0; h /= 2) {
        for (int i = t; i < tile/2; i += threads)
            butterfly<false,P>(a,i,h,w->fwd);
        __syncthreads();
    }
    constexpr u32 r2 = P::mont(P::mont(1));
    for (int j = t; j < tile; j += threads)
        out[k*len + off+j] = Matrix ? P::mul(a[j],r2) : a[j];
}

// Split long rows into parallel chunks. Each thread handles one frequency
// in one limb and streams up to productSteps coalesced input reads.
template<int D, class P> __global__ void partialRows(
        const u32 *matrix, const u32 *f, int len, int chunks, u32 *out) {
    constexpr int tile = D > threads ? D : threads;
    __shared__ u32 a[tile];
    const int t = threadIdx.x, k = blockIdx.y;
    const int row = blockIdx.x/chunks, chunk = blockIdx.x % chunks;
    const int base = chunk * productSteps * tile;
    const int end = min(len,base + productSteps * tile);
    for (int i = t; i < tile; i += threads) {
        u32 acc = 0;
        #pragma unroll 4
        for (int j = base+i; j < end; j += tile)
            acc = P::add(acc, P::mul(matrix[k*len+j],f[row*len+j]));
        a[i] = acc;
    }
    __syncthreads();
    #pragma unroll
    for (int h = tile/2; h >= D; h /= 2) {
        if (t < h) a[t] = P::add(a[t],a[t+h]);
        __syncthreads();
    }
    const int offset = ((row*limbCount+k)*chunks + chunk)*D;
    for (int i = t; i < D; i += threads) out[offset+i] = a[i];
}

template<int D, class P> __global__ void inverseRows(
        const u32 *partial, const Factors<Geometry<D>> *w, int chunks, u32 *out) {
    constexpr int tile = D > threads ? D : threads;
    __shared__ u32 a[tile];
    const int t = threadIdx.x;
    const int start = blockIdx.x * D * chunks;
    for (int i = t; i < tile; i += threads) {
        u32 acc = 0;
        for (int j = i; j < chunks*D; j += tile)
            acc = P::add(acc,partial[start+j]);
        a[i] = acc;
    }
    __syncthreads();
    #pragma unroll
    for (int h = tile/2; h >= D; h /= 2) {
        if (t < h) a[t] = P::add(a[t],a[t+h]);
        __syncthreads();
    }
    #pragma unroll
    for (int h = 1; h < D; h *= 2) {
        for (int i = t; i < D/2; i += threads)
            butterfly<true,P>(a,i,h,w->rev);
        __syncthreads();
    }
    for (int i = t; i < D; i += threads)
        out[blockIdx.x*D+i] = P::mul(a[i],w->untwist[i]);
}

template<int D> __global__ void combine(const u32 *a, const u32 *b, Field *out, int n) {
    const int i = blockIdx.x * threads + threadIdx.x;
    if (i >= n) return;
    const int j = (i/D)*limbCount*D + i%D;
    out[i] = reconstruct22(a+j,b+j,D);
}

template<int D, class P> struct Plan {
    Device<Factors<Geometry<D>>> w;
    Device<u32> matrix;
    Device<u32> residue;
    static constexpr int tile = D > 512 ? D : 512;

    Plan(int len, int batch, const Field *a, u32 *failure)
        : w(1), matrix(len*limbCount), residue(batch*D*limbCount) {
        const auto twiddles = factors<Geometry<D>,P>();
        w.upload(&twiddles,1);
        forwardRows<D,P,true><<<dim3(len/tile,limbCount),threads>>>(
            a,nullptr,w.p,len,matrix.p,failure);
        checked(cudaGetLastError());
    }
    void run(const Digit *digits, int n, int len, int chunks, u32 *freq, u32 *partial) {
        forwardRows<D,P,false><<<n*len/tile,threads>>>(
            nullptr,digits,w.p,len,freq,nullptr);
        checked(cudaGetLastError());
        partialRows<D,P><<<dim3(n*chunks,limbCount),threads>>>(
            matrix.p,freq,len,chunks,partial);
        checked(cudaGetLastError());
        inverseRows<D,P><<<n*limbCount,threads>>>(partial,w.p,chunks,residue.p);
        checked(cudaGetLastError());
    }
};

template<class S> int stage(const void *matrix, const void *input, void *output,
                            int cols, int batch, void **retain = nullptr) {
    constexpr int d = S::d;
    constexpr int tile = d > 512 ? d : 512;
    constexpr int chunkLen = productSteps * (d > threads ? d : threads);
    const int len = cols * d;
    if (len % tile != 0 || cols % S::planes != 0) return 1;
    const int inputs = len / S::planes;
    const int chunks = (len + chunkLen - 1) / chunkLen;
    const int rows = std::min(batch,tileDigits/len);
    Device<u32> failure(1);
    checked(cudaMemset(failure.p,0,sizeof(u32)));
    Device<Field> a(len), src(rows*inputs), dst(rows*d);
    Device<Digit> digits(size_t(retain ? batch : rows)*len);
    Device<u32> freq(rows*len), partial(rows*limbCount*chunks*d);
    a.upload(matrix,len);
    Plan<d,P0> p0(len,rows,a.p,failure.p);
    Plan<d,P1> p1(len,rows,a.p,failure.p);
    for (int i = 0; i < batch; i += rows) {
        const int n = std::min(batch-i,rows);
        src.upload(static_cast<const unsigned char *>(input) + size_t(i)*inputs*16,n*inputs);
        Digit *tile_start = digits.p + (retain ? size_t(i)*len : 0);
        expand<S><<<(n*inputs+threads-1)/threads,threads>>>(
            src.p,tile_start,inputs,n*inputs,failure.p);
        checked(cudaGetLastError());
        p0.run(tile_start,n,len,chunks,freq.p,partial.p);
        p1.run(tile_start,n,len,chunks,freq.p,partial.p);
        combine<d><<<(n*d+threads-1)/threads,threads>>>(p0.residue.p,p1.residue.p,dst.p,n*d);
        checked(cudaGetLastError());
        u32 invalid;
        failure.download(&invalid,1);
        if (invalid) return 2;
        dst.download(static_cast<unsigned char *>(output) + size_t(i)*d*16,n*d);
    }
    if (retain) {
        *retain = new RetainedDigits{digits.p, d, u32(inputs/d), S::planes, S::bits, u32(batch)};
        digits.p = nullptr;
    }
    return 0;
}
} // namespace

extern "C" void akita_drop_digits(void *handle) {
    auto *p = static_cast<RetainedDigits *>(handle);
    if (p) {
        cudaFree(p->data);
        delete p;
    }
}

extern "C" int akita_commit_stage(const void *matrix, size_t matrix_len,
                                  const void *input, size_t input_len,
                                  void *output, size_t output_len,
                                  u32 d, u32 cols, u32 rows, u32 batch,
                                  u32 bits, u32 planes, u32 mode, void **retain) try {
    if (retain) *retain = nullptr;
    if (!matrix || !input || !output || rows != 1 || !batch || batch > 8192 ||
        d > 1024 || !d || cols > (1u<<22)/d || !cols || !planes ||
        matrix_len < size_t(d)*cols || input_len != size_t(batch)*(d*cols/planes) ||
        output_len != size_t(batch)*d) return 1;
    if (mode == 0) {
        if (d == 1024 && (cols == 1024 || cols == 2048 || cols == 4096) &&
            bits == 16 && planes == 8)
            return stage<Shape<1024,16,8>>(matrix,input,output,cols,batch,retain);
        if (d == 512 && cols == 480 && bits == 9 && planes == 15)
            return stage<Shape<512,9,15>>(matrix,input,output,cols,batch,retain);
        if (d == 512 && cols == 52 && bits == 10 && planes == 13)
            return stage<Shape<512,10,13>>(matrix,input,output,cols,batch,retain);
        if (!retain && d == 64 && (cols == 344 || cols == 2752 || cols == 11008 || cols == 22016 ||
                        cols == 44032) && bits == 3 && planes == 43)
            return stage<Shape<64,3,43>>(matrix,input,output,cols,batch);
    }
    if (!retain && mode == 1 && bits == 1 && planes == 128) {
        if (d == 32 && cols == 2048)
            return stage<Shape<32,1,128>>(matrix,input,output,cols,batch);
        if (d == 16 && cols == 256)
            return stage<Shape<16,1,128>>(matrix,input,output,cols,batch);
    }
    return 1;
} catch (const std::exception &e) {
    std::fprintf(stderr,"Akita commitment CUDA failure: %s\n",e.what());
    return 3;
}

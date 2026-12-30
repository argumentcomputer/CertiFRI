// Original nv=14 public-payload microbenchmark. See gpu.cu for the prover.
#include <cuda_runtime.h>
#include "commit.hpp"
#include <memory>

using namespace akita;

static void require(cudaError_t rc, const char *expr) {
    if (rc != cudaSuccess)
        throw std::runtime_error(std::string(expr) + " failed: " + cudaGetErrorString(rc));
}
#define CUDA(op) require((op), #op)

template<class T> struct Buffer {
    T *ptr;
    explicit Buffer(size_t count) { CUDA(cudaMalloc(&ptr,count*sizeof(T))); }
    Buffer(const T *src, size_t count) : Buffer(count) { upload(src,count); }
    ~Buffer() { cudaFree(ptr); }
    Buffer(const Buffer &) = delete;
    Buffer &operator=(const Buffer &) = delete;
    void upload(const T *src, size_t count) {
        CUDA(cudaMemcpy(ptr,src,count*sizeof(T),cudaMemcpyHostToDevice));
    }
    void download(T *dst, size_t count) const {
        CUDA(cudaMemcpy(dst,ptr,count*sizeof(T),cudaMemcpyDeviceToHost));
    }
};

template<class S> struct GpuPlan {
    Buffer<Factors<S>> w;
    Buffer<u32> matrix;
    template<class P> explicit GpuPlan(const Plan<S,P> &p)
        : w(&p.w,1), matrix(p.matrix.data(),p.matrix.size()) {}
};

template<class S> struct GpuSetup {
    GpuPlan<S> p0, p1;
    explicit GpuSetup(const Setup<S> &s) : p0(s.p0), p1(s.p1) {}
};

// Every pass reuses this space. Output vectors remain on device between stages.
struct Scratch {
    Buffer<Digit> digits;
    Buffer<u32> transformed, r0, r1;
    explicit Scratch(int batch)
        : digits(batch*A::rows*A::len), transformed(batch*A::rows*A::len),
          r0(batch*4*A::rows*A::d), r1(batch*4*A::rows*A::d) {}
};

constexpr int threads = 256;
template<class S> __global__ void makeDigits(const Field *src, Digit *dst, int n) {
    const int i = blockIdx.x * threads + threadIdx.x;
    if (i < n) decompose<S>(src[i],i % S::inputs,dst + (i/S::inputs)*S::len);
}

// Each block consists of one or more entire polynomials. Every round
// pairs positions within a polynomial because d is a power of two.
template<class S, class P> __global__ void transform(
        const Digit *digits, const Factors<S> *w, u32 *frequencies) {
    constexpr int d = S::d;
    __shared__ u32 a[2*threads];
    const int base = blockIdx.x * (2*threads);
    const int t = threadIdx.x;
    for (int i = t; i < 2*threads; i += threads)
        a[i] = P::mul(P::lift(digits[base+i]),w->twist[i % d]);
    __syncthreads();
    #pragma unroll
    for (int h = d/2; h > 0; h /= 2) {
        butterfly<false,P>(a,t,h,w->fwd);
        __syncthreads();
    }
    frequencies[base+t] = a[t];
    frequencies[base+t+threads] = a[t+threads];
}

// Process one matrix limb and one row per block. Tiling across columns
// keeps the low-dimension B and F rows coalesced. Sums are reduced in
// the auxiliary field after each product, before the inverse transform.
template<class S, class P> __global__ void multiplyInverse(
        const u32 *frequencies, const u32 *matrix, const Factors<S> *w, u32 *residue) {
    constexpr int d = S::d;
    constexpr int tile = d > threads ? d : threads;
    __shared__ u32 a[tile];
    const int t = threadIdx.x;
    const int row = blockIdx.x / 4, limb = blockIdx.x % 4;
    for (int i = t; i < tile; i += threads) {
        u32 acc = 0;
        #pragma unroll 4
        for (int j = i; j < S::len; j += tile)
            acc = P::add(acc,P::mul(frequencies[row*S::len+j],matrix[limb*S::len+j]));
        a[i] = acc;
    }
    __syncthreads();
    #pragma unroll
    for (int h = tile/2; h >= d; h /= 2) {
        if (t < h) a[t] = P::add(a[t],a[t+h]);
        __syncthreads();
    }
    #pragma unroll
    for (int h = 1; h < d; h *= 2) {
        if (t < d/2) butterfly<true,P>(a,t,h,w->rev);
        __syncthreads();
    }
    for (int i = t; i < d; i += threads)
        residue[blockIdx.x*d+i] = P::mul(a[i],w->untwist[i]);
}

template<class S> __global__ void merge(const u32 *a, const u32 *b, Field *dst, int n) {
    const int i = blockIdx.x * threads + threadIdx.x;
    if (i >= n) return;
    const int j = (i/S::d)*4*S::d + i%S::d;
    dst[i] = reconstruct(a+j,b+j,S::d);
}

template<class S, class P>
void product(const GpuPlan<S> &p, Scratch &scratch, u32 *residue, int rows) {
    transform<S,P><<<rows*S::len/512,threads>>>(scratch.digits.ptr,p.w.ptr,scratch.transformed.ptr);
    CUDA(cudaGetLastError());
    multiplyInverse<S,P><<<rows*4,threads>>>(scratch.transformed.ptr,p.matrix.ptr,p.w.ptr,residue);
    CUDA(cudaGetLastError());
}

template<class S> void runPass(const GpuSetup<S> &s, const Buffer<Field> &src,
                               Buffer<Field> &dst, Scratch &scratch, int batch) {
    static_assert(S::len * S::rows <= A::len * A::rows);
    static_assert(S::d * S::rows <= A::d * A::rows);
    const int rows = batch*S::rows;
    makeDigits<S><<<(rows*S::inputs+threads-1)/threads,threads>>>(
        src.ptr,scratch.digits.ptr,rows*S::inputs);
    CUDA(cudaGetLastError());
    product<S,P0>(s.p0,scratch,scratch.r0.ptr,rows);
    product<S,P1>(s.p1,scratch,scratch.r1.ptr,rows);
    merge<S><<<(rows*S::d+threads-1)/threads,threads>>>(
        scratch.r0.ptr,scratch.r1.ptr,dst.ptr,rows*S::d);
    CUDA(cudaGetLastError());
}

struct Events {
    cudaEvent_t e[5]{};
    Events() { for (auto &event : e) CUDA(cudaEventCreate(&event)); }
    ~Events() { for (auto event : e) cudaEventDestroy(event); }
    void mark(int i) { CUDA(cudaEventRecord(e[i])); }
    float ms(int i, int j) const {
        float time = 0;
        CUDA(cudaEventElapsedTime(&time,e[i],e[j]));
        return time;
    }
};

int main(int argc, char **argv) try {
    if (argc != 4) throw std::runtime_error("usage: akita_gpu_bench CORPUS BATCH REPETITIONS");
    const int batch = number(argv[2],256), reps = number(argv[3],1000);
    const auto data = std::make_unique<Corpus>();
    readCorpus(argv[1],*data);
    cudaDeviceProp device{};
    CUDA(cudaGetDeviceProperties(&device,0));
    std::printf("device=%s sm=%d%d batch=%d iterations=%d\n",device.name,device.major,device.minor,batch,reps);
    CUDA(cudaSetDevice(0));
    const auto setupStart = Clock::now();
    const GpuSetup<A> a{Setup<A>(data->setup)};
    const GpuSetup<B> b{Setup<B>(data->setup)};
    const GpuSetup<F1> first{Setup<F1>(data->setup)};
    const GpuSetup<F2> last{Setup<F2>(data->setup)};
    Scratch scratch(batch);
    Buffer<Field> src(batch*16384), inner(batch*4096), outer(batch*512), f1(batch*32), cm(batch*16);
    Events times;
    CUDA(cudaDeviceSynchronize());
    std::printf("setup_and_allocation_ms=%.3f h2d_bytes=%d d2h_bytes=%d\n",
        std::chrono::duration<double,std::milli>(Clock::now()-setupStart).count(),
        batch*16384*16,batch*16*16);
    auto run = [&](int count) {
        times.mark(0);
        runPass(a,src,inner,scratch,count);
        times.mark(1);
        runPass(b,inner,outer,scratch,count);
        times.mark(2);
        runPass(first,outer,f1,scratch,count);
        times.mark(3);
        runPass(last,f1,cm,scratch,count);
        times.mark(4);
    };
    auto trace = std::make_unique<Trace>();
    for (const Trace &test : data->trace) {
        src.upload(test.input,16384);
        run(1);
        inner.download(trace->inner,4096);
        outer.download(trace->outer,512);
        f1.download(trace->first,32);
        cm.download(trace->last,16);
        check(trace->inner,test.inner,4096,"A");
        check(trace->outer,test.outer,512,"B");
        check(trace->first,test.first,32,"F1");
        check(trace->last,test.last,16,"F2");
    }
    std::puts("checked_cases=3 checked_coefficients=13968");
    std::vector<Field> input(batch*16384), output(batch*16);
    for (int j = 0; j < batch; ++j)
        std::copy_n(data->trace[j%3].input,16384,input.data()+j*16384);
    std::vector<double> wall, gpu, stages[4];
    for (int i = 0; i <= reps; ++i) {
        const auto start = Clock::now();
        src.upload(input.data(),input.size());
        run(batch);
        cm.download(output.data(),output.size());
        const auto end = Clock::now();
        if (i) {
            wall.push_back(std::chrono::duration<double,std::milli>(end-start).count());
            gpu.push_back(times.ms(0,4));
            for (int j = 0; j < 4; ++j) stages[j].push_back(times.ms(j,j+1));
        }
        for (int j = 0; j < batch; ++j)
            check(output.data()+16*j,data->trace[j%3].last,16,"timed F2");
    }
    const char *names[]{"gpu_A","gpu_B","gpu_F1","gpu_F2"};
    for (int i = 0; i < 4; ++i) stats(names[i],stages[i],batch);
    stats("gpu_commit",gpu,batch);
    stats("including_copies",wall,batch);
    return 0;
} catch (const std::exception &e) {
    std::fprintf(stderr,"failed: %s\n",e.what());
    return 1;
}

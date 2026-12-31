// Opt-in fp128 quadratic sum-check operations and unfiltered signed shells.
// The host test target runs the same per-item functions without CUDA.
#include <cstring>
#ifdef AKITA_Q2_HOST_ONLY
#include <vector>
#define Q2_FN inline
#else
#include <cuda_runtime.h>
#define Q2_FN __device__ __forceinline__
#endif
#include "fp128.cuh"

namespace akita_q2 {
using namespace akita_sc;

// Two canonical little-endian residues in the basis (1,u), u^2 = 7.
struct Ext {
    F re, im;
    Q2_FN static bool valid(F x) {
        return (x.w[3] & x.w[2] & x.w[1]) != UINT32_MAX || x.w[0] < 0u-gap;
    }
    Q2_FN bool valid() const { return valid(re) && valid(im); }
    Q2_FN Ext operator+(Ext b) const { return {re+b.re, im+b.im}; }
    Q2_FN Ext operator-(Ext b) const { return {re-b.re, im-b.im}; }
    Q2_FN Ext operator*(Ext b) const {
        F ac=re*b.re, bd=im*b.im, three=bd+bd+bd;
        return {ac+three+three+bd, (re+im)*(b.re+b.im)-ac-bd};
    }
};
static_assert(sizeof(Ext) == 32);

struct Fold {
    Ext r;
    U live;
    Q2_FN bool operator()(const Ext *in, Ext *out, U i) const {
        Ext a=in[2*i], b=(2*i+1<live ? in[2*i+1] : Ext{});
        if (!r.valid() || !a.valid() || !b.valid()) return false;
        out[i]=a+(b-a)*r;
        return true;
    }
};

// OuterRound.Message.next. Record order is claim, r, c0, c2, ..., cd.
struct Next {
    U degree;
    Q2_FN bool operator()(const Ext *in, Ext *out, U i) const {
        const Ext *p=in+(degree+2)*i;
        for (U j=0; j<degree+2; ++j) if (!p[j].valid()) return false;
        Ext linear=p[0]-p[2]-p[2], high{};
        for (U j=degree+1; j>2; --j) {
            linear=linear-p[j];
            high=p[j]+p[1]*high;
        }
        out[i]=p[2]+p[1]*(linear+p[1]*high);
        return true;
    }
};

// All four pinned binomial coefficients and their intermediate products
// by a position or weight fit in 256 bits (largest rank width is 233).
struct Rank {
    U limb[8];
    Q2_FN bool less(const Rank &b) const {
        for (int j=7; j>=0; --j)
            if (limb[j]!=b.limb[j]) return limb[j]<b.limb[j];
        return false;
    }
    Q2_FN Rank operator-(const Rank &b) const {
        Rank z;
        W borrow=0;
        for (int j=0; j<8; ++j) {
            W diff=W(limb[j])-b.limb[j]-borrow;
            z.limb[j]=U(diff);
            borrow=diff>>63;
        }
        return z;
    }
    Q2_FN Rank ratio(U mul, U div) const {
        Rank z;
        W carry=0;
        for (int j=0; j<8; ++j) {
            carry+=W(limb[j])*mul;
            z.limb[j]=U(carry);
            carry>>=32;
        }
        for (int j=7; j>=0; --j) {
            W cur=(carry<<32)|z.limb[j];
            z.limb[j]=U(cur/div);
            carry=cur%div;
        }
        return z;
    }
};

struct Digest { W w[8]; };
struct Shell {
    U d, weight, high;
    Q2_FN bool operator()(const Digest *in, int8_t *out, U i) const {
        const W *x=in[i].w;
        Rank rank, total{{1}};
        for (int j=0; j<4; ++j) {
            W next=x[j+1];
            if (j==3) next&=(W(1)<<high)-1;
            W chunk=weight==64 ? next : (x[j]>>weight)|(next<<(64-weight));
            rank.limb[2*j]=U(chunk);
            rank.limb[2*j+1]=U(chunk>>32);
        }
        for (U j=1; j<=weight; ++j) total=total.ratio(d+1-j,j);
        if (!rank.less(total)) return false;
        U left=weight;
        for (U n=d; n>0; --n) {
            int8_t coeff=0;
            if (left) {
                Rank yes=total.ratio(left,n), no=total-yes;
                if (rank.less(no)) total=no;
                else {
                    rank=rank-no;
                    total=yes;
                    --left;
                    coeff=((x[0]>>left)&1) ? -1 : 1;
                }
            }
            out[i*d+n-1]=coeff;
        }
        return left==0;
    }
};

#ifndef AKITA_Q2_HOST_ONLY
template<class T> struct Device {
    T *p=nullptr;
    ~Device() { if (p) cudaFree(p); }
};
template<class A, class B, class Op>
__global__ void batch(const A *in, B *out, U n, Op op, U *bad) {
    U i=blockIdx.x*blockDim.x+threadIdx.x;
    if (i<n && !op(in,out,i)) atomicExch(bad,1u);
}
#endif

constexpr size_t limit=size_t{1}<<28;
template<class A, class B, class Op>
int run(const void *src, size_t n, void *dst, size_t m, size_t count, Op op) {
    if (!src || !dst || !count || n>limit || m>limit || count>limit) return 1;
#ifdef AKITA_Q2_HOST_ONLY
    try {
        std::vector<A> in(n);
        std::vector<B> out(m);
        std::memcpy(in.data(),src,n*sizeof(A));
        for (U i=0; i<count; ++i) if (!op(in.data(),out.data(),i)) return 2;
        std::memcpy(dst,out.data(),m*sizeof(B));
    } catch (...) { return 3; }
#else
    Device<A> in;
    Device<B> out;
    Device<U> bad;
    if (cudaMalloc(&in.p,n*sizeof(A)) || cudaMalloc(&out.p,m*sizeof(B)) ||
        cudaMalloc(&bad.p,sizeof(U)) || cudaMemset(bad.p,0,sizeof(U)) ||
        cudaMemcpy(in.p,src,n*sizeof(A),cudaMemcpyHostToDevice)) return 3;
    batch<<<(count+127)/128,128>>>(in.p,out.p,U(count),op,bad.p);
    U invalid=0;
    if (cudaGetLastError() || cudaMemcpy(&invalid,bad.p,sizeof(U),cudaMemcpyDeviceToHost)) return 3;
    if (invalid) return 2;
    if (cudaMemcpy(dst,out.p,m*sizeof(B),cudaMemcpyDeviceToHost)) return 3;
#endif
    return 0;
}
} // namespace akita_q2

// Synchronous C ABI. Counts are input/output elements, except shell output
// which is d signed bytes per digest. Use the output only on success.
using namespace akita_q2;
extern "C" int akita_q2_fold(const void *x, size_t n, const void *r, void *out, size_t m) {
    if (!r || n>limit || m!=(n+1)/2) return 1;
    Fold op{};
    std::memcpy(&op.r,r,sizeof(Ext));
    op.live=U(n);
    return run<Ext,Ext>(x,n,out,m,m,op);
}
extern "C" int akita_q2_next(const void *x, size_t n, U degree, void *out, size_t m) {
    if ((degree!=2 && degree!=3 && degree!=5) || m>limit || n!=m*(degree+2)) return 1;
    return run<Ext,Ext>(x,n,out,m,m,Next{degree});
}
extern "C" int akita_q2_shell(const void *x, size_t n, U d, void *out, size_t m) {
    if (n>limit || m!=n*d) return 1;
    Shell op;
    switch (d) {
        case 256:  op={d,64,11}; break;
        case 512:  op={d,46,9}; break;
        case 1024: op={d,38,12}; break;
        case 2048: op={d,32,9}; break;
        default: return 1;
    }
    return run<Digest,int8_t>(x,n,out,m,n,op);
}

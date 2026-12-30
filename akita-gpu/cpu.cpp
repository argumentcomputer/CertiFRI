#include "commit.hpp"
#include <memory>
#include <omp.h>

using namespace akita;

template<class S, class P> void row(const Plan<S,P> &plan, const Digit *x, u32 *out) {
    constexpr int d = S::d;
    std::fill_n(out,4*d,0u);
    for (int offset = 0; offset < S::len; offset += d) {
        u32 a[d];
        for (int j = 0; j < d; ++j) a[j] = P::lift(x[offset+j]);
        forward<S,P>(a,plan.w);
        for (int limb = 0; limb < 4; ++limb) {
            const u32 *m = plan.matrix.data() + S::len*limb + offset;
            for (int j = 0; j < d; ++j) {
                u32 &v = out[limb*d+j];
                v = P::add(v, P::mul(m[j],a[j]));
            }
        }
    }
    for (int limb = 0; limb < 4; ++limb) {
        u32 *r = out + d*limb;
        for (int h = 1; h < d; h *= 2)
            for (int j = 0; j < d/2; ++j)
                butterfly<true,P>(r,j,h,plan.w.rev);
        for (int j = 0; j < d; ++j) r[j] = P::mul(r[j],plan.w.untwist[j]);
    }
}

template<class S> void runPass(const Setup<S> &setup, const Field *x, Field *out) {
    for (int r = 0; r < S::rows; ++r) {
        Digit digits[S::len];
        for (int j = 0; j < S::inputs; ++j)
            decompose<S>(x[r*S::inputs+j],j,digits);
        u32 a[4*S::d], b[4*S::d];
        row(setup.p0,digits,a);
        row(setup.p1,digits,b);
        for (int j = 0; j < S::d; ++j)
            out[r*S::d+j] = reconstruct(a+j,b+j,S::d);
    }
}

int main(int argc, char **argv) try {
    if (argc != 4) throw std::runtime_error("usage: akita_cpu_bench CORPUS BATCH REPETITIONS");
    const int batch = number(argv[2],256), reps = number(argv[3],1000);
    const auto data = std::make_unique<Corpus>();
    readCorpus(argv[1],*data);
    const auto begin = Clock::now();
    const Setup<A> a(data->setup);
    const Setup<B> b(data->setup);
    const Setup<F1> first(data->setup);
    const Setup<F2> last(data->setup);
    std::printf("matrix_setup_ms=%.6f threads=%d\n",
        std::chrono::duration<double,std::milli>(Clock::now()-begin).count(),
        std::min(omp_get_max_threads(),batch));
    auto run = [&](const Trace &input, Trace &t) {
        runPass(a,input.input,t.inner);
        runPass(b,t.inner,t.outer);
        runPass(first,t.outer,t.first);
        runPass(last,t.first,t.last);
    };
    auto output = std::make_unique<Trace[]>(batch);
    for (const Trace &test : data->trace) {
        run(test,output[0]);
        check(output[0].inner,test.inner,4096,"A");
        check(output[0].outer,test.outer,512,"B");
        check(output[0].first,test.first,32,"F1");
        check(output[0].last,test.last,16,"F2");
    }
    std::puts("checked_cases=3 checked_coefficients=13968");
    std::vector<double> timings;
    const int threads = std::min(omp_get_max_threads(),batch);
    for (int i = 0; i <= reps; ++i) {
        const auto start = Clock::now();
        #pragma omp parallel for num_threads(threads) schedule(static)
        for (int j = 0; j < batch; ++j)
            run(data->trace[j%3],output[j]);
        const auto end = Clock::now();
        if (i) timings.push_back(std::chrono::duration<double,std::milli>(end-start).count());
        for (int j = 0; j < batch; ++j)
            check(output[j].last,data->trace[j%3].last,16,"timed F2");
    }
    stats("cpu_commit",timings,batch);
    return 0;
} catch (const std::exception &e) {
    std::fprintf(stderr,"failed: %s\n",e.what());
    return 1;
}

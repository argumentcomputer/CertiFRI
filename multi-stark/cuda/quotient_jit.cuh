// SPDX-License-Identifier: MIT OR Apache-2.0
#pragma once

// Direct PTX JIT compiler for `multi-stark` GPU quotient evaluation.
//
// Compiles hot packed `ConstraintGraph` programs straight from our SSA IR into
// branchless PTX (`sm_70+`, forward-compiled to native SASS by `libcuda.so.1`
// `cuModuleLoadDataEx`), eliminating bytecode fetch/decode/switch overhead,
// keeping up to `JIT_REG_SLOTS` liveness-recycled 64-bit hardware registers,
// rematerializing low-fanout column loads inline instead of spilling to scratch
// memory, and caching compiled `CUmodule`s per `(device_id, ext_degree, graph)`.
//
// Zero build-time driver dependency: resolves `libcuda.so.1` via `dlopen` at
// runtime and falls back cleanly to `evaluate_quotient_packed_t` on any error
// or when `MULTI_STARK_QUOTIENT_JIT=0`.

#include <dlfcn.h>
#include <pthread.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <algorithm>
#include <string>
#include <vector>

namespace multi_stark_quotient_jit {

using CUresult = int;
using CUmodule = void*;
using CUfunction = void*;
using CUstream = void*;

constexpr CUresult CUDA_DRV_SUCCESS = 0;
constexpr int CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES = 1;
constexpr int CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES = 3;
constexpr int CU_FUNC_ATTRIBUTE_NUM_REGS = 4;
constexpr int CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES = 8;
constexpr int CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT = 9;
constexpr int CU_JIT_MAX_REGISTERS = 0;
constexpr int CU_JIT_ERROR_LOG_BUFFER = 5;
constexpr int CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES = 6;
constexpr int CU_JIT_OPTIMIZATION_LEVEL = 7;

struct CudaDriverApi {
    using FnModuleLoadDataEx = CUresult (*)(CUmodule*, const void*, unsigned int, int*, void**);
    using FnModuleUnload = CUresult (*)(CUmodule);
    using FnModuleGetFunction = CUresult (*)(CUfunction*, CUmodule, const char*);
    using FnFuncGetAttribute = CUresult (*)(int*, int, CUfunction);
    using FnFuncSetAttribute = CUresult (*)(CUfunction, int, int);
    using FnOccMaxActiveBlocks = CUresult (*)(int*, CUfunction, int, size_t);
    using FnLaunchKernel = CUresult (*)(
        CUfunction, unsigned int, unsigned int, unsigned int,
        unsigned int, unsigned int, unsigned int,
        unsigned int, CUstream, void**, void**);

    void* handle = nullptr;
    FnModuleLoadDataEx module_load_data_ex = nullptr;
    FnModuleUnload module_unload = nullptr;
    FnModuleGetFunction module_get_function = nullptr;
    FnFuncGetAttribute func_get_attribute = nullptr;
    FnFuncSetAttribute func_set_attribute = nullptr;
    FnOccMaxActiveBlocks occ_max_active_blocks = nullptr;
    FnLaunchKernel launch_kernel = nullptr;
    bool ready = false;
};

inline const CudaDriverApi& driver_api() {
    static const CudaDriverApi api = []() {
        CudaDriverApi a{};
        a.handle = dlopen("libcuda.so.1", RTLD_LAZY | RTLD_LOCAL);
        if (a.handle == nullptr) {
            a.handle = dlopen("libcuda.so", RTLD_LAZY | RTLD_LOCAL);
        }
        if (a.handle == nullptr) {
            return a;
        }
        a.module_load_data_ex = reinterpret_cast<CudaDriverApi::FnModuleLoadDataEx>(
            dlsym(a.handle, "cuModuleLoadDataEx"));
        a.module_unload = reinterpret_cast<CudaDriverApi::FnModuleUnload>(
            dlsym(a.handle, "cuModuleUnload"));
        a.module_get_function = reinterpret_cast<CudaDriverApi::FnModuleGetFunction>(
            dlsym(a.handle, "cuModuleGetFunction"));
        a.func_get_attribute = reinterpret_cast<CudaDriverApi::FnFuncGetAttribute>(
            dlsym(a.handle, "cuFuncGetAttribute"));
        a.func_set_attribute = reinterpret_cast<CudaDriverApi::FnFuncSetAttribute>(
            dlsym(a.handle, "cuFuncSetAttribute"));
        a.occ_max_active_blocks = reinterpret_cast<CudaDriverApi::FnOccMaxActiveBlocks>(
            dlsym(a.handle, "cuOccupancyMaxActiveBlocksPerMultiprocessor"));
        a.launch_kernel = reinterpret_cast<CudaDriverApi::FnLaunchKernel>(
            dlsym(a.handle, "cuLaunchKernel"));
        a.ready = a.module_load_data_ex && a.module_unload && a.module_get_function &&
                  a.func_get_attribute && a.func_set_attribute &&
                  a.occ_max_active_blocks && a.launch_kernel;
        return a;
    }();
    return api;
}

enum class JitMode : int {
    Off = 0,
    Auto = 1,
    Force = 2,
};

inline JitMode configured_jit_mode() {
    static const JitMode mode = []() {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT");
        if (raw == nullptr || raw[0] == '\0') {
            return JitMode::Auto;
        }
        if (strcmp(raw, "0") == 0 || strcmp(raw, "off") == 0 || strcmp(raw, "false") == 0) {
            return JitMode::Off;
        }
        if (strcmp(raw, "force") == 0 || strcmp(raw, "all") == 0) {
            return JitMode::Force;
        }
        return JitMode::Auto;
    }();
    return mode;
}

inline size_t configured_jit_min_rows() {
    static const size_t val = []() -> size_t {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_MIN_ROWS");
        if (raw == nullptr || raw[0] == '\0') {
            return 524288ULL;
        }
        char* end = nullptr;
        const unsigned long long parsed = strtoull(raw, &end, 10);
        return end == raw ? 524288ULL : static_cast<size_t>(parsed);
    }();
    return val;
}

inline uint64_t configured_jit_cum_work() {
    static const uint64_t val = []() -> uint64_t {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_CUM_WORK");
        if (raw == nullptr || raw[0] == '\0') {
            return 4000000000ULL;
        }
        char* end = nullptr;
        const unsigned long long parsed = strtoull(raw, &end, 10);
        return end == raw ? 4000000000ULL : static_cast<uint64_t>(parsed);
    }();
    return val;
}

inline size_t configured_jit_chunk_nodes() {
    static const size_t val = []() -> size_t {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_CHUNK_NODES");
        if (raw == nullptr || raw[0] == '\0') {
            return 1024;
        }
        char* end = nullptr;
        const unsigned long parsed = strtoul(raw, &end, 10);
        if (end == raw) return 1024;
        return static_cast<size_t>(parsed);
    }();
    return val;
}

inline size_t configured_jit_reg_slots() {
    static const size_t val = []() -> size_t {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_REGS");
        if (raw == nullptr || raw[0] == '\0') {
            return 16;
        }
        char* end = nullptr;
        const unsigned long parsed = strtoul(raw, &end, 10);
        if (end == raw) return 16;
        if (parsed < 8) return 8;
        if (parsed > 36) return 36;
        return static_cast<size_t>(parsed);
    }();
    return val;
}

inline unsigned int configured_jit_opt_level() {
    static const unsigned int val = []() -> unsigned int {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_OPT");
        if (raw == nullptr || raw[0] == '\0') {
            return 1U;
        }
        char* end = nullptr;
        const unsigned long parsed = strtoul(raw, &end, 10);
        if (end == raw || parsed < 1) return 1U;
        if (parsed > 4) return 4U;
        return static_cast<unsigned int>(parsed);
    }();
    return val;
}

inline unsigned int configured_jit_max_regs() {
    static const unsigned int val = []() -> unsigned int {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_MAX_REGS");
        if (raw == nullptr || raw[0] == '\0') {
            return 128U;
        }
        char* end = nullptr;
        const unsigned long parsed = strtoul(raw, &end, 10);
        if (end == raw) return 128U;
        if (parsed == 0) return 0U;
        if (parsed < 32) return 32U;
        if (parsed > 255) return 255U;
        return static_cast<unsigned int>(parsed);
    }();
    return val;
}

inline bool jit_enabled() {
    return configured_jit_mode() != JitMode::Off && driver_api().ready;
}

inline uint64_t mix64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

inline void hash_bytes(uint64_t& h0, uint64_t& h1, const void* data, size_t len) {
    const uint8_t* p = static_cast<const uint8_t*>(data);
    size_t i = 0;
    for (; i + 8 <= len; i += 8) {
        uint64_t w = 0;
        memcpy(&w, p + i, 8);
        h0 = mix64(h0 ^ w);
        h1 = mix64(h1 + w * 0x9e3779b97f4a7c15ULL);
    }
    if (i < len) {
        uint64_t tail = 0;
        memcpy(&tail, p + i, len - i);
        h0 = mix64(h0 ^ tail ^ static_cast<uint64_t>(len));
        h1 = mix64(h1 + tail);
    }
}

constexpr size_t JIT_TILE = 128;
constexpr size_t JIT_MAX_CACHE_ENTRIES = 256;
constexpr int32_t LOC_INLINE = -1;

// Compact string builder with reserve to keep PTX generation <1ms even for 20K nodes.
struct PtxBuf {
    std::string s;

    void reserve(size_t n) { s.reserve(n); }
    void raw(const char* txt) { s.append(txt); }
    void line(const char* txt) {
        s.append(txt);
        s.push_back('\n');
    }
    void fmt(const char* format, ...) __attribute__((format(printf, 2, 3))) {
        char stack_buf[512];
        va_list args;
        va_start(args, format);
        const int n = vsnprintf(stack_buf, sizeof(stack_buf), format, args);
        va_end(args);
        if (n > 0) {
            if (static_cast<size_t>(n) < sizeof(stack_buf)) {
                s.append(stack_buf, static_cast<size_t>(n));
            } else {
                std::string big(static_cast<size_t>(n) + 1, '\0');
                va_list args2;
                va_start(args2, format);
                vsnprintf(&big[0], big.size(), format, args2);
                va_end(args2);
                s.append(big.data(), static_cast<size_t>(n));
            }
        }
    }
};

// Emit exact Goldilocks arithmetic sequences matching `goldilocks.cuh`.
// Caller keeps `%kp = 0xffffffff00000001U` and `%ke = 0x00000000ffffffffU`.
inline void emit_canonicalize(PtxBuf& b, const char* r, const char* kp) {
    b.fmt("  setp.ge.u64 %%p0, %s, %s;\n", r, kp);
    b.fmt("  @%%p0 sub.u64 %s, %s, %s;\n", r, r, kp);
}

inline void emit_canonical_add(
    PtxBuf& b, const char* dst, const char* a, const char* b_op,
    const char* tmp, const char* kp, const char* ke) {
    // Use `tmp` when `dst` might alias `a` so `setp.lt` sees original `a`.
    const bool alias_a = (strcmp(dst, a) == 0);
    const char* r = alias_a ? tmp : dst;
    b.fmt("  add.u64 %s, %s, %s;\n", r, a, b_op);
    b.fmt("  setp.lt.u64 %%p0, %s, %s;\n", r, a);
    b.fmt("  @%%p0 add.u64 %s, %s, %s;\n", r, r, ke);
    b.fmt("  setp.ge.u64 %%p1, %s, %s;\n", r, kp);
    b.fmt("  @%%p1 sub.u64 %s, %s, %s;\n", r, r, kp);
    if (alias_a) {
        b.fmt("  mov.u64 %s, %s;\n", dst, r);
    }
}

inline void emit_canonical_sub(
    PtxBuf& b, const char* dst, const char* a, const char* b_op,
    const char* ke) {
    b.fmt("  setp.lt.u64 %%p0, %s, %s;\n", a, b_op);
    b.fmt("  sub.u64 %s, %s, %s;\n", dst, a, b_op);
    b.fmt("  @%%p0 sub.u64 %s, %s, %s;\n", dst, dst, ke);
}

inline void emit_canonical_neg(
    PtxBuf& b, const char* dst, const char* a, const char* kp) {
    b.fmt("  setp.eq.u64 %%p0, %s, 0;\n", a);
    b.fmt("  sub.u64 %s, %s, %s;\n", dst, kp, a);
    b.fmt("  @%%p0 mov.u64 %s, 0;\n", dst);
}

// Exact `goldilocks_reduce128(lo, hi)` using `(hi_lo << 32) - hi_lo` for `hi_lo * EPS`.
// Clobbers `t0`, `t1`, `t2`, `%p0`, `%p1`. Safe if `dst` aliases `lo` or `hi`.
inline void emit_reduce128(
    PtxBuf& b, const char* dst, const char* lo, const char* hi,
    const char* t0, const char* t1, const char* t2,
    const char* kp, const char* ke) {
    b.fmt("  shr.u64 %s, %s, 32;\n", t0, hi);
    b.fmt("  setp.lt.u64 %%p0, %s, %s;\n", lo, t0);
    b.fmt("  sub.u64 %s, %s, %s;\n", t1, lo, t0);
    b.fmt("  @%%p0 sub.u64 %s, %s, %s;\n", t1, t1, ke);
    b.fmt("  and.b64 %s, %s, %s;\n", t2, hi, ke);
    b.fmt("  shl.b64 %s, %s, 32;\n", t0, t2);
    b.fmt("  sub.u64 %s, %s, %s;\n", t2, t0, t2);
    b.fmt("  add.u64 %s, %s, %s;\n", dst, t1, t2);
    b.fmt("  setp.lt.u64 %%p0, %s, %s;\n", dst, t1);
    b.fmt("  @%%p0 add.u64 %s, %s, %s;\n", dst, dst, ke);
    b.fmt("  setp.ge.u64 %%p1, %s, %s;\n", dst, kp);
    b.fmt("  @%%p1 sub.u64 %s, %s, %s;\n", dst, dst, kp);
}

inline void emit_canonical_mul(
    PtxBuf& b, const char* dst, const char* a, const char* b_op,
    const char* t_lo, const char* t_hi,
    const char* t0, const char* t1, const char* t2,
    const char* kp, const char* ke) {
    b.fmt("  mul.lo.u64 %s, %s, %s;\n", t_lo, a, b_op);
    b.fmt("  mul.hi.u64 %s, %s, %s;\n", t_hi, a, b_op);
    emit_reduce128(b, dst, t_lo, t_hi, t0, t1, t2, kp, ke);
}

inline void emit_acc160_madd(
    PtxBuf& b, int coord, const char* a, const char* b_op) {
    b.fmt("  mul.lo.u64 %%t0, %s, %s;\n", a, b_op);
    b.fmt("  mul.hi.u64 %%t1, %s, %s;\n", a, b_op);
    b.fmt("  add.cc.u64 %%acc%d_lo, %%acc%d_lo, %%t0;\n", coord, coord);
    b.fmt("  addc.cc.u64 %%acc%d_hi, %%acc%d_hi, %%t1;\n", coord, coord);
    b.fmt("  addc.u32 %%acc%d_c, %%acc%d_c, 0;\n", coord, coord);
}

// Standard PTX ABI `.param` helper functions for Ext2 / Ext3 multiplication.
// Outlining extension multiplies shrinks lookup-heavy PTX modules ~15x and
// prevents register/compile-time spikes in `ptxas`.
inline void emit_ext2_mul_func(PtxBuf& b) {
    b.line(".func (.param .align 8 .b8 fo[16]) ext2_mul(");
    b.line("    .param .b64 fa0, .param .b64 fa1,");
    b.line("    .param .b64 fb0, .param .b64 fb1, .param .b64 fw) {");
    b.line("  .reg .pred %p0, %p1;");
    b.line("  .reg .u64 %a0, %a1, %b0, %b1, %w, %o0, %o1;");
    b.line("  .reg .u64 %kp, %ke, %ev0, %ev1, %em0, %em1, %em2, %tl, %th, %t0, %t1, %t2;");
    b.line("  ld.param.u64 %a0, [fa0];");
    b.line("  ld.param.u64 %a1, [fa1];");
    b.line("  ld.param.u64 %b0, [fb0];");
    b.line("  ld.param.u64 %b1, [fb1];");
    b.line("  ld.param.u64 %w, [fw];");
    b.line("  mov.u64 %kp, 0xffffffff00000001U;");
    b.line("  mov.u64 %ke, 0x00000000ffffffffU;");
    emit_canonical_mul(b, "%ev0", "%a0", "%b0", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    emit_canonical_mul(b, "%ev1", "%a1", "%b1", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    emit_canonical_mul(b, "%em0", "%w", "%ev1", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    emit_canonical_mul(b, "%em1", "%a0", "%b1", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    emit_canonical_mul(b, "%em2", "%a1", "%b0", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    emit_canonical_add(b, "%o0", "%ev0", "%em0", "%t0", "%kp", "%ke");
    emit_canonical_add(b, "%o1", "%em1", "%em2", "%t0", "%kp", "%ke");
    b.line("  st.param.u64 [fo], %o0;");
    b.line("  st.param.u64 [fo+8], %o1;");
    b.line("  ret;");
    b.line("}");
}

inline void emit_ext3_mul_func(PtxBuf& b) {
    b.line(".func (.param .align 8 .b8 fo[24]) ext3_mul(");
    b.line("    .param .b64 fa0, .param .b64 fa1, .param .b64 fa2,");
    b.line("    .param .b64 fb0, .param .b64 fb1, .param .b64 fb2) {");
    b.line("  .reg .pred %p0, %p1;");
    b.line("  .reg .u64 %a0, %a1, %a2, %b0, %b1, %b2, %o0, %o1, %o2;");
    b.line("  .reg .u64 %kp, %ke, %ev0, %ev1, %ev2, %em0, %em1, %em2, %va, %vb, %vv, %tl, %th, %t0, %t1, %t2;");
    b.line("  ld.param.u64 %a0, [fa0];");
    b.line("  ld.param.u64 %a1, [fa1];");
    b.line("  ld.param.u64 %a2, [fa2];");
    b.line("  ld.param.u64 %b0, [fb0];");
    b.line("  ld.param.u64 %b1, [fb1];");
    b.line("  ld.param.u64 %b2, [fb2];");
    b.line("  mov.u64 %kp, 0xffffffff00000001U;");
    b.line("  mov.u64 %ke, 0x00000000ffffffffU;");
    emit_canonical_mul(b, "%ev0", "%a0", "%b0", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    emit_canonical_mul(b, "%ev1", "%a1", "%b1", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    emit_canonical_mul(b, "%ev2", "%a2", "%b2", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    // em0 = (a0+a1)*(b0+b1) - ev0 - ev1
    emit_canonical_add(b, "%va", "%a0", "%a1", "%t0", "%kp", "%ke");
    emit_canonical_add(b, "%vb", "%b0", "%b1", "%t0", "%kp", "%ke");
    emit_canonical_mul(b, "%vv", "%va", "%vb", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    emit_canonical_sub(b, "%vv", "%vv", "%ev0", "%ke");
    emit_canonical_sub(b, "%em0", "%vv", "%ev1", "%ke");
    // em1 = (a0+a2)*(b0+b2) - ev0 - ev2
    emit_canonical_add(b, "%va", "%a0", "%a2", "%t0", "%kp", "%ke");
    emit_canonical_add(b, "%vb", "%b0", "%b2", "%t0", "%kp", "%ke");
    emit_canonical_mul(b, "%vv", "%va", "%vb", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    emit_canonical_sub(b, "%vv", "%vv", "%ev0", "%ke");
    emit_canonical_sub(b, "%em1", "%vv", "%ev2", "%ke");
    // em2 = (a1+a2)*(b1+b2) - ev1 - ev2
    emit_canonical_add(b, "%va", "%a1", "%a2", "%t0", "%kp", "%ke");
    emit_canonical_add(b, "%vb", "%b1", "%b2", "%t0", "%kp", "%ke");
    emit_canonical_mul(b, "%vv", "%va", "%vb", "%tl", "%th", "%t0", "%t1", "%t2", "%kp", "%ke");
    emit_canonical_sub(b, "%vv", "%vv", "%ev1", "%ke");
    emit_canonical_sub(b, "%em2", "%vv", "%ev2", "%ke");
    // o0 = ev0 + em2; o1 = em0 + em2 + ev2; o2 = em1 + ev1 + ev2
    emit_canonical_add(b, "%o0", "%ev0", "%em2", "%t0", "%kp", "%ke");
    emit_canonical_add(b, "%va", "%em0", "%em2", "%t0", "%kp", "%ke");
    emit_canonical_add(b, "%o1", "%va", "%ev2", "%t0", "%kp", "%ke");
    emit_canonical_add(b, "%vb", "%em1", "%ev1", "%t0", "%kp", "%ke");
    emit_canonical_add(b, "%o2", "%vb", "%ev2", "%t0", "%kp", "%ke");
    b.line("  st.param.u64 [fo], %o0;");
    b.line("  st.param.u64 [fo+8], %o1;");
    b.line("  st.param.u64 [fo+16], %o2;");
    b.line("  ret;");
    b.line("}");
}

inline void emit_ext2_mul_call_abi(
    PtxBuf& b, const char* o0, const char* o1,
    const char* a0, const char* a1, const char* b0, const char* b1,
    const char* w) {
    b.line("  {");
    b.line("    .param .b64 pa0;");
    b.line("    .param .b64 pa1;");
    b.line("    .param .b64 pb0;");
    b.line("    .param .b64 pb1;");
    b.line("    .param .b64 pw;");
    b.line("    .param .align 8 .b8 po[16];");
    b.fmt("    st.param.u64 [pa0], %s;\n", a0);
    b.fmt("    st.param.u64 [pa1], %s;\n", a1);
    b.fmt("    st.param.u64 [pb0], %s;\n", b0);
    b.fmt("    st.param.u64 [pb1], %s;\n", b1);
    b.fmt("    st.param.u64 [pw], %s;\n", w);
    b.line("    call.uni (po), ext2_mul, (pa0, pa1, pb0, pb1, pw);");
    b.fmt("    ld.param.u64 %s, [po];\n", o0);
    b.fmt("    ld.param.u64 %s, [po+8];\n", o1);
    b.line("  }");
}

inline void emit_ext3_mul_call_abi(
    PtxBuf& b, const char* o0, const char* o1, const char* o2,
    const char* a0, const char* a1, const char* a2,
    const char* b0, const char* b1, const char* b2) {
    b.line("  {");
    b.line("    .param .b64 pa0;");
    b.line("    .param .b64 pa1;");
    b.line("    .param .b64 pa2;");
    b.line("    .param .b64 pb0;");
    b.line("    .param .b64 pb1;");
    b.line("    .param .b64 pb2;");
    b.line("    .param .align 8 .b8 po[24];");
    b.fmt("    st.param.u64 [pa0], %s;\n", a0);
    b.fmt("    st.param.u64 [pa1], %s;\n", a1);
    b.fmt("    st.param.u64 [pa2], %s;\n", a2);
    b.fmt("    st.param.u64 [pb0], %s;\n", b0);
    b.fmt("    st.param.u64 [pb1], %s;\n", b1);
    b.fmt("    st.param.u64 [pb2], %s;\n", b2);
    b.line("    call.uni (po), ext3_mul, (pa0, pa1, pa2, pb0, pb1, pb2);");
    b.fmt("    ld.param.u64 %s, [po];\n", o0);
    b.fmt("    ld.param.u64 %s, [po+8];\n", o1);
    b.fmt("    ld.param.u64 %s, [po+16];\n", o2);
    b.line("  }");
}

inline void format_offset_addr(char* out, size_t out_sz, const char* base, size_t byte_off) {
    if (byte_off == 0) {
        snprintf(out, out_sz, "[%s]", base);
    } else {
        snprintf(out, out_sz, "[%s+%zu]", base, byte_off);
    }
}

struct JitCompiledKernel {
    int device_id = -1;
    uint32_t ext_degree = 0;
    uint32_t group_size = 0;
    uint64_t hash0 = 0;
    uint64_t hash1 = 0;
    // Exact structural key for collision-free lookup:
    std::vector<uint8_t> nodes_bytes;
    std::vector<uint32_t> root_nodes;
    std::vector<uint8_t> lookups_bytes;
    std::vector<uint32_t> lookup_args;

    CUmodule module = nullptr;
    CUfunction func = nullptr;
    size_t mem_slots = 0;
    size_t dynamic_shared = 0;
    size_t tile = JIT_TILE;
    bool global = false;
    int max_active_blocks_per_sm = 1;
    int num_regs = 0;
    int local_bytes = 0;
    bool failed = false;
};

struct JitWorkCounter {
    int device_id = -1;
    uint32_t ext_degree = 0;
    uint32_t group_size = 0;
    uint64_t hash0 = 0;
    uint64_t hash1 = 0;
    uint64_t cumulative_work = 0;
};

struct JitCacheState {
    pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    std::vector<JitCompiledKernel*> entries;
    std::vector<JitWorkCounter> counters;
};

inline JitCacheState& jit_cache() {
    static JitCacheState state;
    return state;
}

} // namespace multi_stark_quotient_jit

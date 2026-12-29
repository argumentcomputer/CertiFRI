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
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <spawn.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include <algorithm>
#include <string>
#include <vector>

extern char** environ;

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
            return 65536ULL;
        }
        char* end = nullptr;
        const unsigned long long parsed = strtoull(raw, &end, 10);
        return end == raw ? 65536ULL : static_cast<size_t>(parsed);
    }();
    return val;
}

inline uint64_t configured_jit_cum_work() {
    static const uint64_t val = []() -> uint64_t {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_CUM_WORK");
        if (raw == nullptr || raw[0] == '\0') {
            return 500000000ULL;
        }
        char* end = nullptr;
        const unsigned long long parsed = strtoull(raw, &end, 10);
        return end == raw ? 500000000ULL : static_cast<uint64_t>(parsed);
    }();
    return val;
}

inline size_t configured_jit_chunk_nodes() {
    static const size_t val = []() -> size_t {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_CHUNK_NODES");
        if (raw == nullptr || raw[0] == '\0') {
            return 512;
        }
        char* end = nullptr;
        const unsigned long parsed = strtoul(raw, &end, 10);
        if (end == raw) return 512;
        return static_cast<size_t>(parsed);
    }();
    return val;
}

inline bool configured_jit_sync() {
    static const bool val = []() -> bool {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_SYNC");
        if (raw == nullptr || raw[0] == '\0') return false;
        return strcmp(raw, "1") == 0 || strcmp(raw, "true") == 0;
    }();
    return val;
}

inline size_t configured_jit_workers() {
    static const size_t val = []() -> size_t {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_WORKERS");
        if (raw != nullptr && raw[0] != '\0') {
            char* end = nullptr;
            const unsigned long parsed = strtoul(raw, &end, 10);
            if (end != raw && parsed >= 1) {
                return parsed > 16 ? 16 : static_cast<size_t>(parsed);
            }
        }
        // Keep background compilation lean (`nice +15` workers) while allowing
        // all top hot circuits (typically 3-4 circuits) to compile in parallel
        // during Stage-1 Round 0 without stealing CPU from foreground threads.
        return 4;
    }();
    return val;
}

inline void jit_mkdir_p(const std::string& path) {
    if (path.empty()) return;
    std::string cur;
    cur.reserve(path.size());
    size_t i = 0;
    if (path[0] == '/') {
        cur.push_back('/');
        i = 1;
    }
    while (i < path.size()) {
        const size_t slash = path.find('/', i);
        const size_t end = (slash == std::string::npos) ? path.size() : slash;
        if (end > i) {
            if (!cur.empty() && cur.back() != '/') cur.push_back('/');
            cur.append(path, i, end - i);
            (void)mkdir(cur.c_str(), 0755);
        }
        if (slash == std::string::npos) break;
        i = slash + 1;
    }
}

inline const std::string& configured_jit_cache_dir() {
    static const std::string* dir = []() {
        auto* s = new std::string();
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_CACHE_DIR");
        if (raw != nullptr && raw[0] != '\0') {
            if (strcmp(raw, "0") == 0 || strcmp(raw, "off") == 0 ||
                strcmp(raw, "OFF") == 0 || strcmp(raw, "none") == 0 ||
                strcmp(raw, "false") == 0) {
                return s;
            }
            *s = raw;
            jit_mkdir_p(*s);
            return s;
        }
        auto try_dir = [&](const std::string& cand) -> bool {
            if (cand.empty()) return false;
            jit_mkdir_p(cand);
            if (access(cand.c_str(), W_OK | X_OK) == 0) {
                *s = cand;
                return true;
            }
            return false;
        };
        if (const char* xdg = getenv("XDG_CACHE_HOME"); xdg != nullptr && xdg[0] != '\0') {
            if (try_dir(std::string(xdg) + "/ix-qjit")) return s;
        }
        if (const char* home = getenv("HOME"); home != nullptr && home[0] != '\0') {
            if (try_dir(std::string(home) + "/.cache/ix-qjit")) return s;
        }
        char fallback[96];
        snprintf(fallback, sizeof(fallback), "/tmp/ix-qjit-cache-%lu",
                 static_cast<unsigned long>(getuid()));
        (void)try_dir(std::string(fallback));
        return s;
    }();
    return *dir;
}

inline const std::string& find_ptxas_path() {
    static const std::string* path = []() {
        auto* s = new std::string();
        auto try_path = [&](const std::string& cand) -> bool {
            if (!cand.empty() && access(cand.c_str(), X_OK) == 0) {
                *s = cand;
                return true;
            }
            return false;
        };
        if (const char* env_p = getenv("MULTI_STARK_QUOTIENT_PTXAS")) {
            if (try_path(env_p)) return s;
        }
        if (const char* cuda_home = getenv("CUDA_HOME")) {
            if (try_path(std::string(cuda_home) + "/bin/ptxas")) return s;
        }
        if (const char* cuda_path = getenv("CUDA_PATH")) {
            if (try_path(std::string(cuda_path) + "/bin/ptxas")) return s;
        }
        if (try_path("/usr/local/cuda/bin/ptxas")) return s;
        if (const char* path_env = getenv("PATH")) {
            const char* cur = path_env;
            while (*cur != '\0') {
                const char* sep = strchr(cur, ':');
                const size_t len = sep ? static_cast<size_t>(sep - cur) : strlen(cur);
                if (len > 0) {
                    if (try_path(std::string(cur, len) + "/ptxas")) return s;
                }
                if (!sep) break;
                cur = sep + 1;
            }
        }
        return s;
    }();
    return *path;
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

inline unsigned int configured_jit_max_regs(unsigned int ext_degree) {
    static const int env_override = []() -> int {
        const char* raw = getenv("MULTI_STARK_QUOTIENT_JIT_MAX_REGS");
        if (raw == nullptr || raw[0] == '\0') {
            return -1;
        }
        char* end = nullptr;
        const unsigned long parsed = strtoul(raw, &end, 10);
        if (end == raw) return -1;
        if (parsed == 0) return 0;
        if (parsed < 32) return 32;
        if (parsed > 255) return 255;
        return static_cast<int>(parsed);
    }();
    if (env_override >= 0) {
        return static_cast<unsigned int>(env_override);
    }
    // Ext5 (Protocol v7) registers live 5 limbs per extension element; capping
    // at 128 regs forces 1-2 KB/thread of local-memory spills and slows ptxas
    // by ~24%, whereas uncapped allocation eliminates spills cleanly on SM 80+.
    return ext_degree >= 5U ? 0U : 128U;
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

// Outlined PTX ABI helper for Goldilocks^5 = Fp[X] / (X^5 - 3) multiplication
// using 160-bit deferred accumulation (only 5 Goldilocks reductions instead of 25).
inline void emit_ext5_mul_func(PtxBuf& b) {
    b.line(".func (.param .align 8 .b8 fo[40]) ext5_mul(");
    b.line("    .param .b64 fa0, .param .b64 fa1, .param .b64 fa2, .param .b64 fa3, .param .b64 fa4,");
    b.line("    .param .b64 fb0, .param .b64 fb1, .param .b64 fb2, .param .b64 fb3, .param .b64 fb4) {");
    b.line("  .reg .pred %p0, %p1;");
    b.line("  .reg .u64 %a0, %a1, %a2, %a3, %a4, %b0, %b1, %b2, %b3, %b4;");
    b.line("  .reg .u64 %w1, %w2, %w3, %w4;");
    b.line("  .reg .u64 %kp, %ke, %lo, %hi, %tl, %th, %t0, %t1, %t2, %out;");
    b.line("  .reg .u32 %c;");
    b.line("  ld.param.u64 %a0, [fa0];");
    b.line("  ld.param.u64 %a1, [fa1];");
    b.line("  ld.param.u64 %a2, [fa2];");
    b.line("  ld.param.u64 %a3, [fa3];");
    b.line("  ld.param.u64 %a4, [fa4];");
    b.line("  ld.param.u64 %b0, [fb0];");
    b.line("  ld.param.u64 %b1, [fb1];");
    b.line("  ld.param.u64 %b2, [fb2];");
    b.line("  ld.param.u64 %b3, [fb3];");
    b.line("  ld.param.u64 %b4, [fb4];");
    b.line("  mov.u64 %kp, 0xffffffff00000001U;");
    b.line("  mov.u64 %ke, 0x00000000ffffffffU;");
    auto emit_mul3 = [&](const char* dst, const char* src) {
        emit_canonical_add(b, "%t1", src, src, "%t0", "%kp", "%ke");
        emit_canonical_add(b, dst, "%t1", src, "%t0", "%kp", "%ke");
    };
    emit_mul3("%w1", "%b1");
    emit_mul3("%w2", "%b2");
    emit_mul3("%w3", "%b3");
    emit_mul3("%w4", "%b4");

    auto emit_coord = [&](size_t byte_off, const char* k0, const char* k1,
                          const char* k2, const char* k3, const char* k4) {
        const char* ks[5] = {k0, k1, k2, k3, k4};
        const char* as[5] = {"%a0", "%a1", "%a2", "%a3", "%a4"};
        b.fmt("  mul.lo.u64 %%lo, %%a0, %s;\n", ks[0]);
        b.fmt("  mul.hi.u64 %%hi, %%a0, %s;\n", ks[0]);
        b.line("  mov.u32 %c, 0;");
        for (int i = 1; i < 5; ++i) {
            b.fmt("  mul.lo.u64 %%tl, %s, %s;\n", as[i], ks[i]);
            b.fmt("  mul.hi.u64 %%th, %s, %s;\n", as[i], ks[i]);
            b.line("  add.cc.u64 %lo, %lo, %tl;");
            b.line("  addc.cc.u64 %hi, %hi, %th;");
            b.line("  addc.u32 %c, %c, 0;");
        }
        emit_reduce128(b, "%out", "%lo", "%hi", "%t0", "%t1", "%t2", "%kp", "%ke");
        b.line("  cvt.u64.u32 %t0, %c;");
        b.line("  shl.b64 %t0, %t0, 32;");
        emit_canonical_sub(b, "%out", "%out", "%t0", "%ke");
        if (byte_off == 0) {
            b.line("  st.param.u64 [fo], %out;");
        } else {
            b.fmt("  st.param.u64 [fo+%zu], %%out;\n", byte_off);
        }
    };
    emit_coord(0,  "%b0", "%w4", "%w3", "%w2", "%w1");
    emit_coord(8,  "%b1", "%b0", "%w4", "%w3", "%w2");
    emit_coord(16, "%b2", "%b1", "%b0", "%w4", "%w3");
    emit_coord(24, "%b3", "%b2", "%b1", "%b0", "%w4");
    emit_coord(32, "%b4", "%b3", "%b2", "%b1", "%b0");
    b.line("  ret;");
    b.line("}");
}

inline void emit_ext5_mul_call_abi(
    PtxBuf& b, const char* const o[5],
    const char* const a[5], const char* const b_op[5]) {
    b.line("  {");
    b.line("    .param .b64 pa0, pa1, pa2, pa3, pa4;");
    b.line("    .param .b64 pb0, pb1, pb2, pb3, pb4;");
    b.line("    .param .align 8 .b8 po[40];");
    for (int i = 0; i < 5; ++i) {
        b.fmt("    st.param.u64 [pa%d], %s;\n", i, a[i]);
    }
    for (int i = 0; i < 5; ++i) {
        b.fmt("    st.param.u64 [pb%d], %s;\n", i, b_op[i]);
    }
    b.line("    call.uni (po), ext5_mul, (pa0, pa1, pa2, pa3, pa4, pb0, pb1, pb2, pb3, pb4);");
    b.fmt("    ld.param.u64 %s, [po];\n", o[0]);
    for (int i = 1; i < 5; ++i) {
        b.fmt("    ld.param.u64 %s, [po+%d];\n", o[i], i * 8);
    }
    b.line("  }");
}

inline void format_offset_addr(char* out, size_t out_sz, const char* base, size_t byte_off) {
    if (byte_off == 0) {
        snprintf(out, out_sz, "[%s]", base);
    } else {
        snprintf(out, out_sz, "[%s+%zu]", base, byte_off);
    }
}

enum class JitState : int {
    Pending = 0,
    CubinReady = 1,
    Loaded = 2,
    Failed = 3,
};

struct JitCompiledKernel {
    int device_id = -1;
    int sm_major = 0;
    int sm_minor = 0;
    uint32_t ext_degree = 0;
    uint32_t group_size = 0;
    uint32_t col_major_mask = 0;
    uint64_t hash0 = 0;
    uint64_t hash1 = 0;
    uint64_t ptx_hash0 = 0;
    uint64_t ptx_hash1 = 0;
    // Exact structural key for collision-free lookup:
    std::vector<uint8_t> nodes_bytes;
    std::vector<uint32_t> root_nodes;
    std::vector<uint8_t> lookups_bytes;
    std::vector<uint32_t> lookup_args;

    // Compilation payload (cleared once compiled / loaded):
    std::string ptx_source;
    std::vector<uint8_t> cubin_bytes;
    // Multi-stage compilation for mega-circuits (`active_chunks > 16`):
    // each stage holds <=12 chunks as an independent PTX module sharing
    // `global_scratch`, compiling in parallel in ~3s instead of blowing up
    // `ptxas -O1` superlinearly on one giant 50 MB PTX module.
    std::vector<std::string> stage_ptx_sources;
    std::vector<std::vector<uint8_t>> stage_cubins;
    std::vector<uint64_t> stage_ptx_hash0;
    std::vector<uint64_t> stage_ptx_hash1;
    uint64_t priority_work = 0;
    size_t node_count = 0;
    size_t comp_count = 0;
    size_t chunk_count = 1;
    size_t plan_slots = 0;
    size_t max_reg_used = 0;
    size_t smem_budget = 0;
    double compile_ms = 0.0;

    CUmodule module = nullptr;
    CUfunction func = nullptr;
    std::vector<CUmodule> stage_modules;
    std::vector<CUfunction> stage_funcs;
    size_t mem_slots = 0;
    size_t dynamic_shared = 0;
    size_t tile = JIT_TILE;
    bool global = false;
    int max_active_blocks_per_sm = 1;
    int num_regs = 0;
    int local_bytes = 0;
    JitState state = JitState::Pending;
};

struct JitWorkCounter {
    int device_id = -1;
    uint32_t ext_degree = 0;
    uint32_t group_size = 0;
    uint32_t col_major_mask = 0;
    uint64_t hash0 = 0;
    uint64_t hash1 = 0;
    uint64_t ptx_hash0 = 0;
    uint64_t ptx_hash1 = 0;
    uint64_t cumulative_work = 0;
};

inline uint64_t jit_monotonic_ns() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return static_cast<uint64_t>(ts.tv_sec) * 1000000000ULL + static_cast<uint64_t>(ts.tv_nsec);
}

inline bool jit_read_file(const char* path, std::vector<uint8_t>* out) {
    FILE* f = fopen(path, "rb");
    if (!f) return false;
    if (fseek(f, 0, SEEK_END) != 0) {
        fclose(f);
        return false;
    }
    const long sz = ftell(f);
    if (sz <= 0 || fseek(f, 0, SEEK_SET) != 0) {
        fclose(f);
        return false;
    }
    out->resize(static_cast<size_t>(sz));
    const size_t n = fread(out->data(), 1, out->size(), f);
    fclose(f);
    if (n != out->size()) {
        out->clear();
        return false;
    }
    return true;
}

inline bool jit_write_file(const char* path, const void* data, size_t len) {
    FILE* f = fopen(path, "wb");
    if (!f) return false;
    const size_t n = fwrite(data, 1, len, f);
    const int rc = fclose(f);
    return n == len && rc == 0;
}

inline std::string jit_disk_cache_path(const JitCompiledKernel* e,
                                       unsigned int opt_level, unsigned int max_regs) {
    const std::string& dir = configured_jit_cache_dir();
    if (dir.empty()) return std::string();
    char buf[320];
    snprintf(buf, sizeof(buf),
             "%s/qjit_v7_sm%d%d_e%u_o%u_r%u_c%zu_%016llx_%016llx_%016llx.cubin",
             dir.c_str(), e->sm_major, e->sm_minor, e->ext_degree,
             opt_level, max_regs, configured_jit_chunk_nodes(),
             static_cast<unsigned long long>(e->hash0),
             static_cast<unsigned long long>(e->hash1),
             static_cast<unsigned long long>(e->ptx_hash0 ^ e->ptx_hash1));
    return std::string(buf);
}

inline std::string jit_stage_disk_cache_path(const JitCompiledKernel* e,
                                             size_t stage_idx, size_t stage_count,
                                             unsigned int opt_level, unsigned int max_regs) {
    const std::string& dir = configured_jit_cache_dir();
    if (dir.empty()) return std::string();
    const uint64_t sh = e->stage_ptx_hash0[stage_idx] ^ e->stage_ptx_hash1[stage_idx];
    char buf[352];
    snprintf(buf, sizeof(buf),
             "%s/qjit_v7_sm%d%d_e%u_o%u_r%u_c%zu_s%zuof%zu_%016llx_%016llx_%016llx.cubin",
             dir.c_str(), e->sm_major, e->sm_minor, e->ext_degree,
             opt_level, max_regs, configured_jit_chunk_nodes(),
             stage_idx, stage_count,
             static_cast<unsigned long long>(e->hash0),
             static_cast<unsigned long long>(e->hash1),
             static_cast<unsigned long long>(sh));
    return std::string(buf);
}

inline bool compile_one_ptx_via_ptxas(
    const std::string& ptxas, int sm_major, int sm_minor,
    unsigned int opt_level, unsigned int max_regs,
    std::string& ptx_source, const std::string& cache_path,
    std::vector<uint8_t>* cubin_out, bool log_errors,
    size_t node_count, size_t chunk_count) {
    if (!cache_path.empty() && jit_read_file(cache_path.c_str(), cubin_out)) {
        std::string().swap(ptx_source);
        return true;
    }

    static uint64_t tmp_seq = 0;
    const uint64_t seq = __atomic_add_fetch(&tmp_seq, 1, __ATOMIC_RELAXED);
    const unsigned long pid_ul = static_cast<unsigned long>(getpid());
    char ptx_path[128], cubin_path[128], err_path[128];
    snprintf(ptx_path, sizeof(ptx_path), "/tmp/ms_qjit_%lu_%llu.ptx",
             pid_ul, static_cast<unsigned long long>(seq));
    snprintf(cubin_path, sizeof(cubin_path), "/tmp/ms_qjit_%lu_%llu.cubin",
             pid_ul, static_cast<unsigned long long>(seq));
    snprintf(err_path, sizeof(err_path), "/tmp/ms_qjit_%lu_%llu.err",
             pid_ul, static_cast<unsigned long long>(seq));

    if (!jit_write_file(ptx_path, ptx_source.data(), ptx_source.size())) {
        unlink(ptx_path);
        return false;
    }
    std::string().swap(ptx_source);

    char arch_val[32], opt_arg[16], maxr_val[16];
    snprintf(arch_val, sizeof(arch_val), "sm_%d%d", sm_major, sm_minor);
    snprintf(opt_arg, sizeof(opt_arg), "-O%u", opt_level);
    snprintf(maxr_val, sizeof(maxr_val), "%u", max_regs);

    char* argv[12] = {};
    int argc = 0;
    argv[argc++] = const_cast<char*>(ptxas.c_str());
    argv[argc++] = const_cast<char*>("-arch");
    argv[argc++] = arch_val;
    argv[argc++] = opt_arg;
    if (max_regs > 0) {
        argv[argc++] = const_cast<char*>("-maxrregcount");
        argv[argc++] = maxr_val;
    }
    argv[argc++] = const_cast<char*>("-o");
    argv[argc++] = cubin_path;
    argv[argc++] = ptx_path;
    argv[argc] = nullptr;

    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    const char* err_target = log_errors ? err_path : "/dev/null";
    posix_spawn_file_actions_addopen(
        &actions, STDERR_FILENO, err_target, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    posix_spawn_file_actions_addopen(&actions, STDOUT_FILENO, "/dev/null", O_WRONLY, 0);

    pid_t child = -1;
    const int sp_rc = posix_spawn(&child, ptxas.c_str(), &actions, nullptr, argv, environ);
    posix_spawn_file_actions_destroy(&actions);

    bool ok = false;
    if (sp_rc == 0 && child > 0) {
        // Yield CPU to foreground `nice 0` Stage-1/ROM threads during Round 0
        // so background `ptxas` does not slow `s1_r1` while still finishing
        // well before mega-graph shards run late in Round 2.
        (void)setpriority(PRIO_PROCESS, static_cast<id_t>(child), 10);
        int wstatus = 0;
        while (waitpid(child, &wstatus, 0) < 0 && errno == EINTR) {}
        if (WIFEXITED(wstatus) && WEXITSTATUS(wstatus) == 0) {
            ok = jit_read_file(cubin_path, cubin_out);
            if (ok && !cache_path.empty()) {
                std::string tmp_cache = cache_path + ".tmp." + std::to_string(seq);
                if (jit_write_file(tmp_cache.c_str(), cubin_out->data(), cubin_out->size())) {
                    if (rename(tmp_cache.c_str(), cache_path.c_str()) != 0) {
                        unlink(tmp_cache.c_str());
                    }
                } else {
                    unlink(tmp_cache.c_str());
                }
            }
        } else if (log_errors) {
            std::vector<uint8_t> err_bytes;
            if (jit_read_file(err_path, &err_bytes)) {
                err_bytes.push_back(0);
                fprintf(stderr,
                        "[multi-stark cuda] quotient jit ptxas FAILED (rc=%d nodes=%zu chunks=%zu): %s\n",
                        WIFEXITED(wstatus) ? WEXITSTATUS(wstatus) : -1,
                        node_count, chunk_count,
                        reinterpret_cast<const char*>(err_bytes.data()));
            }
        }
    }
    unlink(ptx_path);
    unlink(cubin_path);
    if (log_errors) unlink(err_path);
    return ok;
}

struct StageCompilePool {
    const std::string* ptxas = nullptr;
    JitCompiledKernel* entry = nullptr;
    size_t stage_count = 0;
    unsigned int opt_level = 1;
    unsigned int max_regs = 0;
    bool log_errors = false;
    size_t next_stage = 0;
    int all_ok = 1;
};

inline void* stage_compile_worker_main(void* arg) {
    auto* p = static_cast<StageCompilePool*>(arg);
    for (;;) {
        const size_t s = __atomic_fetch_add(&p->next_stage, 1, __ATOMIC_RELAXED);
        if (s >= p->stage_count) break;
        const std::string cpath = jit_stage_disk_cache_path(
            p->entry, s, p->stage_count, p->opt_level, p->max_regs);
        const bool ok = compile_one_ptx_via_ptxas(
            *p->ptxas, p->entry->sm_major, p->entry->sm_minor,
            p->opt_level, p->max_regs,
            p->entry->stage_ptx_sources[s],
            cpath, &p->entry->stage_cubins[s],
            p->log_errors, p->entry->node_count, p->entry->chunk_count);
        if (!ok) {
            __atomic_store_n(&p->all_ok, 0, __ATOMIC_RELAXED);
        }
    }
    return nullptr;
}

// Lock-free out-of-process PTX -> CUBIN compilation via `posix_spawn(ptxas)`.
// Never touches CUDA driver locks or `fork()` page tables, so GPU execution
// proceeds at 100% utilization while multiple background threads compile in parallel.
inline bool compile_ptx_via_ptxas(JitCompiledKernel* e, bool log_errors) {
    const std::string& ptxas = find_ptxas_path();
    if (ptxas.empty() || e->sm_major <= 0) {
        return false;
    }
    const unsigned int opt_level = configured_jit_opt_level();
    const unsigned int max_regs = configured_jit_max_regs(e->ext_degree);
    const uint64_t t0 = jit_monotonic_ns();

    if (!e->stage_ptx_sources.empty()) {
        const size_t n = e->stage_ptx_sources.size();
        e->stage_cubins.assign(n, {});
        StageCompilePool pool{&ptxas, e, n, opt_level, max_regs, log_errors, 0, 1};
        const size_t workers = n < 8 ? n : 8;
        std::vector<pthread_t> tids(workers);
        std::vector<bool> spawned(workers, false);
        for (size_t w = 0; w < workers; ++w) {
            if (pthread_create(&tids[w], nullptr, stage_compile_worker_main, &pool) == 0) {
                spawned[w] = true;
            } else {
                stage_compile_worker_main(&pool);
                break;
            }
        }
        for (size_t w = 0; w < workers; ++w) {
            if (spawned[w]) {
                (void)pthread_join(tids[w], nullptr);
            }
        }
        const bool all_ok = (__atomic_load_n(&pool.all_ok, __ATOMIC_RELAXED) != 0);
        std::vector<std::string>().swap(e->stage_ptx_sources);
        if (!all_ok) {
            std::vector<std::vector<uint8_t>>().swap(e->stage_cubins);
        }
        e->compile_ms = static_cast<double>(jit_monotonic_ns() - t0) / 1e6;
        return all_ok;
    }

    const std::string cache_path = jit_disk_cache_path(e, opt_level, max_regs);
    const bool ok = compile_one_ptx_via_ptxas(
        ptxas, e->sm_major, e->sm_minor, opt_level, max_regs,
        e->ptx_source, cache_path, &e->cubin_bytes,
        log_errors, e->node_count, e->chunk_count);
    e->compile_ms = static_cast<double>(jit_monotonic_ns() - t0) / 1e6;
    return ok;
}

struct JitCacheState {
    pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    pthread_cond_t queue_cv = PTHREAD_COND_INITIALIZER;
    std::vector<JitCompiledKernel*> entries;
    std::vector<JitWorkCounter> counters;
    std::vector<JitCompiledKernel*> pending_queue;
    bool workers_started = false;
    bool log_errors = false;
};

// Immortal heap singleton so detached background `ptxas` workers never race with
// C++ static destructors at process exit.
inline JitCacheState& jit_cache() {
    static JitCacheState* state = new JitCacheState();
    return *state;
}

inline void* jit_worker_thread_main(void* arg) {
    auto* state = static_cast<JitCacheState*>(arg);
    (void)setpriority(PRIO_PROCESS, 0, 10);
    for (;;) {
        pthread_mutex_lock(&state->lock);
        while (state->pending_queue.empty()) {
            pthread_cond_wait(&state->queue_cv, &state->lock);
        }
        // Pop highest priority_work circuit first so mega-circuits start immediately
        // alongside medium circuits across the worker pool.
        size_t best_idx = 0;
        for (size_t i = 1; i < state->pending_queue.size(); ++i) {
            if (state->pending_queue[i]->priority_work > state->pending_queue[best_idx]->priority_work) {
                best_idx = i;
            }
        }
        JitCompiledKernel* job = state->pending_queue[best_idx];
        state->pending_queue[best_idx] = state->pending_queue.back();
        state->pending_queue.pop_back();
        const bool log_err = state->log_errors;
        pthread_mutex_unlock(&state->lock);

        const bool ok = compile_ptx_via_ptxas(job, log_err);

        pthread_mutex_lock(&state->lock);
        job->state = ok ? JitState::CubinReady : JitState::Failed;
        pthread_mutex_unlock(&state->lock);
    }
    return nullptr;
}

inline void ensure_jit_workers_locked(JitCacheState& state, bool log_errors) {
    state.log_errors = log_errors;
    if (state.workers_started) return;
    state.workers_started = true;
    const size_t n = configured_jit_workers();
    for (size_t i = 0; i < n; ++i) {
        pthread_t tid;
        pthread_attr_t attr;
        pthread_attr_init(&attr);
        pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
        (void)pthread_create(&tid, &attr, jit_worker_thread_main, &state);
        pthread_attr_destroy(&attr);
    }
}

} // namespace multi_stark_quotient_jit

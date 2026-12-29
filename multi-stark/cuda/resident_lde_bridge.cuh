// SPDX-License-Identifier: MIT OR Apache-2.0
#pragma once

#include <stddef.h>
#include <stdint.h>

// Minimal C-ABI bridge between `kernels.cu` (which owns the managed
// `ResidentLde` slab allocator and sppark NTT entrypoints) and `v7_kernels.cu`
// (Protocol `v7` / `v7-zk` BLAKE2b-512 MMCS + Fp^5 FRI/quotient kernels).

extern "C" {

// Inspects a `ResidentLde` handle created by `kernels.cu`, returning its
// device-resident row-major `values` pointer, `height`, and `width`.
int multi_stark_cuda_lde_inspect(const void* handle, const uint64_t** values_out,
                                 size_t* height_out, size_t* width_out);

// Layout-aware variant of `multi_stark_cuda_lde_inspect`: `col_stride_out` is
// 0 for row-major storage (`values[row * width + col]`) or >= `height` for
// column-major storage (`values[col * col_stride + row]`).
int multi_stark_cuda_lde_inspect_layout(const void* handle, const uint64_t** values_out,
                                        size_t* height_out, size_t* width_out,
                                        size_t* col_stride_out);

// Inspects a `ResidentLde` handle's retained 1x device trace (`trace_values`,
// `trace_height`, and `width`). `trace_values_out` is set to nullptr when no
// device trace is retained.
int multi_stark_cuda_lde_inspect_trace(const void* handle,
                                       const uint64_t** trace_values_out,
                                       size_t* trace_height_out,
                                       size_t* width_out);

// Layout-aware variant of `multi_stark_cuda_lde_inspect_trace`:
// `trace_col_stride_out` is 0 for row-major or >= `trace_height` for col-major.
int multi_stark_cuda_lde_inspect_trace_layout(const void* handle,
                                              const uint64_t** trace_values_out,
                                              size_t* trace_height_out,
                                              size_t* width_out,
                                              size_t* trace_col_stride_out);

// Wraps a stream-allocated (`cudaMallocAsync` on `cudaStreamPerThread`)
// `uint64_t*` device buffer into a `ResidentLde` handle owned by `kernels.cu`.
// On success (return 0), ownership of `values` transfers to `*handle_out`.
// On failure, the caller retains ownership of `values`.
int multi_stark_cuda_lde_wrap_device_buffer(int device_id, void** handle_out,
                                            uint64_t* values, size_t height,
                                            size_t width);

// Wraps a stream-allocated LDE buffer plus an optional stream-allocated 1x
// device trace buffer into a `ResidentLde` handle owned by `kernels.cu`.
int multi_stark_cuda_lde_wrap_device_buffer_with_trace(
    int device_id, void** handle_out, uint64_t* values, size_t height,
    size_t width, uint64_t* trace_values, size_t trace_height);

// Wraps a stream-allocated 1x device buffer into a trace-only `ResidentLde`
// handle owned by `kernels.cu` (`values == nullptr, trace_values = dev_ptr`).
int multi_stark_cuda_trace_from_device_1x(int device_id, void** handle,
                                          uint64_t* dev_ptr, size_t height,
                                          size_t width);

} // extern "C"

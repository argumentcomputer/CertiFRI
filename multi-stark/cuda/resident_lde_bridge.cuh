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

// Wraps a stream-allocated (`cudaMallocAsync` on `cudaStreamPerThread`)
// `uint64_t*` device buffer into a `ResidentLde` handle owned by `kernels.cu`.
// On success (return 0), ownership of `values` transfers to `*handle_out`.
// On failure, the caller retains ownership of `values`.
int multi_stark_cuda_lde_wrap_device_buffer(int device_id, void** handle_out,
                                            uint64_t* values, size_t height,
                                            size_t width);

} // extern "C"

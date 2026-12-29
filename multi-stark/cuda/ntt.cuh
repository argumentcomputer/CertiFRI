// SPDX-License-Identifier: MIT OR Apache-2.0
#pragma once
#include <cstddef>
#include <cstdint>

// Borrowed from the Rust plan; its host constants outlive the synchronous
// prover entry that uploads them. All sizes and groups are fixed at admission.
struct MultiStarkNttPlan {
    size_t height;
    size_t width;
    size_t extended_height;
    size_t columns;
    size_t inverse_group;
    size_t forward_group;
    size_t scratch_bytes;
    const uint64_t* shift_powers;
};

// One matrix participating in a same-height batched coset LDE.
// All items share `plan->height`, `plan->extended_height`, and `shift_powers`,
// with `col_prefix` increasing monotonically and summing to `plan->width`.
struct MultiStarkLdeGroupItem {
    const uint64_t* trace;
    uint64_t* values;
    uint32_t width;
    uint32_t col_prefix;
};

extern "C" int multi_stark_sppark_forward(int device, uint64_t* values,
                                          const MultiStarkNttPlan* plan) noexcept;
// Applies an in-place forward NTT across a group of same-height matrices in
// batched column panels on `cudaStreamPerThread`. When `item_count > 64`,
// `host_items` must stay live until the caller synchronizes `cudaStreamPerThread`.
extern "C" int multi_stark_sppark_forward_group(int device,
                                                const MultiStarkLdeGroupItem* host_items,
                                                size_t item_count,
                                                const MultiStarkNttPlan* plan) noexcept;
extern "C" int multi_stark_sppark_coset_lde(int device, const uint64_t* trace,
                                            uint64_t* values, const MultiStarkNttPlan* plan,
                                            const uint64_t* device_shift_powers) noexcept;
// Transforms a group of same-height matrices in batched column panels on
// `cudaStreamPerThread`. When `item_count > 64`, `host_items` must stay live
// until the caller synchronizes `cudaStreamPerThread`.
extern "C" int multi_stark_sppark_coset_lde_group(int device,
                                                  const MultiStarkLdeGroupItem* host_items,
                                                  size_t item_count,
                                                  const MultiStarkNttPlan* plan,
                                                  const uint64_t* device_shift_powers) noexcept;
// Computes 1x shifted polynomial coefficients `out[r, c] = shift^r * IDFT(trace)[r, c]`
// in natural coefficient order (single IDFT + shift, zero expansion). Supports in-place
// (`out == trace`) when `plan->height == plan->extended_height`.
extern "C" int multi_stark_sppark_idft_shift(int device, const uint64_t* trace,
                                             uint64_t* out, const MultiStarkNttPlan* plan,
                                             const uint64_t* device_shift_powers) noexcept;
// Column-major variant of `multi_stark_sppark_idft_shift` (`out != trace`):
// writes shifted polynomial coefficients directly into column-major `out`
// (`out[c * height + r]`, zero `scatter_panel` and 2x less NTT scratch).
extern "C" int multi_stark_sppark_idft_shift_colmajor(int device, const uint64_t* trace,
                                                      uint64_t* out, const MultiStarkNttPlan* plan,
                                                      const uint64_t* device_shift_powers) noexcept;
// Computes a bit-reversed forward NTT coset block of columns
// `[column_start, column_start + columns)` from row-major shifted coefficients
// (`coeff_height x source_width`) directly into row-major `values`
// (`lde_height x columns`), fusing gather, optional row scaling by
// `row_powers[r]` (nullptr when relative_shift == 1), zero-padding, forward NTT,
// and scatter in a single column-panel pass.
extern "C" int multi_stark_sppark_shifted_forward(
    int device, const uint64_t* source, size_t coeff_height, size_t source_width,
    size_t column_start, uint64_t* values, const MultiStarkNttPlan* lde_plan,
    const uint64_t* row_powers) noexcept;
// Generalized variant of `multi_stark_sppark_shifted_forward` supporting either
// row-major (`source_col_stride == 0`) or column-major (`source_col_stride >= coeff_height`)
// shifted-coefficient input, outputting row-major `values`.
extern "C" int multi_stark_sppark_shifted_forward_ex(
    int device, const uint64_t* source, size_t coeff_height, size_t source_width,
    size_t source_col_stride, size_t column_start, uint64_t* values,
    const MultiStarkNttPlan* lde_plan, const uint64_t* row_powers) noexcept;
// Column-major output variant of `multi_stark_sppark_shifted_forward_ex`:
// writes the bit-reversed forward NTT directly into pre-allocated column-major
// `values` (`columns * padded_column_stride(lde_height)` elements, stride
// `padded_column_stride(lde_height)`), eliminating `panel` scratch allocation
// AND `scatter_tiles` completely!
extern "C" int multi_stark_sppark_shifted_forward_colmajor(
    int device, const uint64_t* source, size_t coeff_height, size_t source_width,
    size_t source_col_stride, size_t column_start, uint64_t* values,
    const MultiStarkNttPlan* lde_plan, const uint64_t* row_powers) noexcept;
extern "C" size_t multi_stark_sppark_padded_column_stride(size_t rows) noexcept;
extern "C" int multi_stark_sppark_parallel_memcpy(int device, void* destination,
                                                 const void* source, size_t bytes) noexcept;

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
extern "C" int multi_stark_sppark_shifted_coeffs(int device, uint64_t* values,
                                                 const MultiStarkNttPlan* plan,
                                                 const uint64_t* device_shift_powers) noexcept;
// Transforms a group of same-height matrices in batched column panels on
// `cudaStreamPerThread`. When `item_count > 64`, `host_items` must stay live
// until the caller synchronizes `cudaStreamPerThread`.
extern "C" int multi_stark_sppark_coset_lde_group(int device,
                                                  const MultiStarkLdeGroupItem* host_items,
                                                  size_t item_count,
                                                  const MultiStarkNttPlan* plan,
                                                  const uint64_t* device_shift_powers) noexcept;
extern "C" int multi_stark_sppark_parallel_memcpy(int device, void* destination,
                                                 const void* source, size_t bytes) noexcept;

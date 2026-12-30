//! First-party CUDA acceleration for the Goldilocks/BLAKE3 prover pipeline.
//!
//! [`CudaDft`] implements Plonky3's host-oriented [`TwoAdicSubgroupDft`]
//! contract, while the resident types in this module keep LDEs, Merkle trees,
//! lookup traces, quotient evaluations, and FRI codewords on the selected GPU.
//! All public protocol types and serialized proofs remain unchanged.

#[doc(hidden)]
pub mod hiding_mmcs;
#[doc(hidden)]
pub mod hiding_pcs;
pub(crate) mod mmcs;
mod offload;
#[doc(hidden)]
pub mod pcs;
pub(crate) mod recompute;
pub use recompute::LdeStorage;
pub(crate) mod sppark;
#[doc(hidden)]
pub mod v7_hiding_mmcs;
#[doc(hidden)]
pub mod v7_hiding_pcs;
#[doc(hidden)]
pub mod v7_mmcs;
#[doc(hidden)]
pub mod v7_pcs;
pub use crate::v7_cuda_plan as v7_plan;
pub use v7_hiding_pcs::CudaGoldilocksV7ZkConfig;
pub use v7_pcs::CudaGoldilocksV7Config;
pub(crate) mod witness;

use core::ffi::{CStr, c_char, c_void};
use core::mem::{align_of, size_of};
use core::ptr::NonNull;
use sppark::{RawPlan, TransformPlan};
use std::sync::Arc;

use crate::expr::{RowOffset, Source};
use crate::graph::{ConstraintGraph, Node, NodeId};
use crate::lookup::Lookup;
use crate::p3_adapter::domain_blake3::Blake3Domain;
use crate::p3_adapter::spill::{MerkleDigests, SpillPackWriter, SpillPanel, SpilledMatrix};
use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use p3_goldilocks::Goldilocks;
use p3_matrix::bitrev::{BitReversalPerm, BitReversedMatrixView, BitReversibleMatrix};
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::{Dimensions, Matrix};
use p3_maybe_rayon::prelude::*;
use p3_merkle_tree::PrunedMerklePaths;
use p3_util::log2_strict_usize;

const _: () = assert!(size_of::<Goldilocks>() == size_of::<u64>());
const _: () = assert!(align_of::<Goldilocks>() == align_of::<u64>());
const _: () = assert!(size_of::<Option<NonNull<c_void>>>() == size_of::<*mut c_void>());
const _: () = assert!(align_of::<Option<NonNull<c_void>>>() == align_of::<*mut c_void>());

/// CUDA-backed batched DFT for the Goldilocks field.
///
/// Clones share immutable transform plans and their host coset powers.
#[derive(Clone, Debug)]
pub struct CudaDft {
    device_id: i32,
    cpu: Radix2DitParallel<Goldilocks>,
    planner: sppark::Planner,
    host_lde_devices: offload::HostLdeDevices,
}

impl Default for CudaDft {
    fn default() -> Self {
        Self::new(configured_device())
    }
}

/// The device a prover uses when none is requested:
/// `MULTI_STARK_CUDA_DEVICE`, otherwise zero.
pub fn configured_device() -> i32 {
    std::env::var("MULTI_STARK_CUDA_DEVICE").map_or(0, |value| {
        value
            .parse()
            .expect("MULTI_STARK_CUDA_DEVICE must be a non-negative integer")
    })
}

impl CudaDft {
    /// Selects the zero-based CUDA device used by subsequent transforms.
    /// `MULTI_STARK_CUDA_AUX_DEVICES` optionally reserves comma-separated CUDA
    /// ordinals for host-backed LDEs that do not remain on the primary device.
    #[must_use]
    pub fn new(device_id: i32) -> Self {
        let devices = offload::configured_devices(device_id);
        Self::without_auxiliary_devices(device_id).with_auxiliary_devices(&devices)
    }

    fn without_auxiliary_devices(device_id: i32) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        let _ = device_memory_info(device_id);
        Self {
            device_id,
            cpu: Radix2DitParallel::default(),
            planner: sppark::Planner::new(device_id),
            host_lde_devices: offload::HostLdeDevices::default(),
        }
    }

    /// Reserves auxiliary CUDA ordinals for host-backed LDE computation.
    ///
    /// These devices must be distinct from the primary device and reserved by
    /// the caller. Ordinals follow `CUDA_VISIBLE_DEVICES`. Clones and other
    /// auxiliary pools serialize transforms that target the same device.
    #[must_use]
    pub fn with_auxiliary_devices(mut self, devices: &[i32]) -> Self {
        self.host_lde_devices = offload::HostLdeDevices::new(self.device_id, devices);
        self
    }

    pub(crate) fn try_auxiliary_coset_lde(
        &self,
        matrix: &RowMajorMatrix<Goldilocks>,
        added_bits: usize,
        shift: Goldilocks,
    ) -> Option<RowMajorMatrix<Goldilocks>> {
        self.host_lde_devices
            .try_coset_lde(matrix, added_bits, shift)
    }

    /// Returns the selected CUDA device id.
    #[must_use]
    pub const fn device_id(&self) -> i32 {
        self.device_id
    }

    pub(crate) fn forward_plan(&self, height: usize, width: usize) -> Arc<TransformPlan> {
        self.planner.plan(height, width, 0, None)
    }

    pub(crate) fn lde_plan(
        &self,
        height: usize,
        width: usize,
        added_bits: usize,
        shift: Goldilocks,
    ) -> Arc<TransformPlan> {
        self.planner.plan(height, width, added_bits, Some(shift))
    }

    fn validate_dimensions(height: usize, width: usize) {
        assert!(
            height.is_power_of_two(),
            "DFT height must be a power of two"
        );
        let log_height = log2_strict_usize(height);
        assert!(
            log_height <= Goldilocks::TWO_ADICITY,
            "DFT height exceeds Goldilocks two-adicity"
        );
        height
            .checked_mul(width)
            .expect("DFT matrix element count overflows usize");
    }

    #[inline]
    fn use_cuda_dft(height: usize, width: usize) -> bool {
        height.saturating_mul(width) >= (1 << 15)
    }

    #[inline]
    fn use_cuda_coset_lde(extended_height: usize, width: usize) -> bool {
        extended_height >= (1 << 15) && width <= 2
    }

    /// Reports whether `dft_batch` will execute on CUDA for this shape.
    #[must_use]
    pub fn uses_cuda_dft(height: usize, width: usize) -> bool {
        height.saturating_mul(width) >= (1 << 15)
    }

    /// Reports whether `coset_lde_batch` will execute on CUDA for this shape.
    #[must_use]
    pub fn uses_cuda_coset_lde(height: usize, width: usize, added_bits: usize) -> bool {
        let Ok(added_bits) = u32::try_from(added_bits) else {
            return false;
        };
        let Some(extended_height) = height.checked_shl(added_bits) else {
            return false;
        };
        extended_height >= (1 << 15) && width <= 2
    }

    /// Reports whether resident / streamed GPU `coset_lde` (`sppark`) supports
    /// this shape (any positive width, power-of-two height, and extended height
    /// within `sppark::max_log_domain()`).
    #[must_use]
    pub(crate) fn supports_cuda_coset_lde(height: usize, width: usize, added_bits: usize) -> bool {
        if width == 0 || !height.is_power_of_two() {
            return false;
        }
        let Ok(added_bits_u32) = u32::try_from(added_bits) else {
            return false;
        };
        let Some(extended_height) = height.checked_shl(added_bits_u32) else {
            return false;
        };
        extended_height >= 2
            && (extended_height.trailing_zeros() as usize) <= sppark::max_log_domain()
            && extended_height
                .checked_mul(width)
                .and_then(|n| n.checked_mul(size_of::<Goldilocks>()))
                .is_some()
    }

    /// Reports whether resident / streamed GPU forward NTT from shifted
    /// polynomial coefficients (`sppark`) supports this shape.
    #[must_use]
    pub(crate) fn supports_cuda_shifted_coeffs_lde(
        coeff_height: usize,
        width: usize,
        added_bits: usize,
    ) -> bool {
        if width == 0 || !coeff_height.is_power_of_two() {
            return false;
        }
        let Ok(added_bits_u32) = u32::try_from(added_bits) else {
            return false;
        };
        let Some(lde_height) = coeff_height.checked_shl(added_bits_u32) else {
            return false;
        };
        lde_height >= 2
            && (lde_height.trailing_zeros() as usize) <= sppark::max_log_domain()
            && lde_height
                .checked_mul(width)
                .and_then(|n| n.checked_mul(size_of::<Goldilocks>()))
                .is_some()
    }

    /// Reports whether `RecomputeLde` block regeneration (`1x` sppark NTTs of
    /// height `height`) supports this shape (allows `ld = 22..24` even when
    /// `height << added_bits` reaches `2^27..2^28`).
    #[must_use]
    pub(crate) fn supports_cuda_recompute_lde(
        height: usize,
        width: usize,
        added_bits: usize,
    ) -> bool {
        if width == 0 || !height.is_power_of_two() || height < 2 {
            return false;
        }
        let Ok(added_bits_u32) = u32::try_from(added_bits) else {
            return false;
        };
        let Some(extended_height) = height.checked_shl(added_bits_u32) else {
            return false;
        };
        (height.trailing_zeros() as usize) <= sppark::max_log_domain()
            && extended_height
                .checked_mul(width)
                .and_then(|n| n.checked_mul(size_of::<Goldilocks>()))
                .is_some()
    }

    /// Computes a coset LDE whose bit-reversed storage remains on the GPU.
    #[must_use]
    /// `trace` held on the device, for regenerating LDE row blocks from it
    /// without uploading it each time.
    pub(crate) fn upload_trace(&self, trace: &RowMajorMatrix<Goldilocks>) -> CudaLde {
        let mut handle = core::ptr::null_mut();
        // SAFETY: `trace` is a valid host buffer of the given dimensions, read
        // before the call returns; success transfers the allocation.
        let status = unsafe {
            multi_stark_cuda_trace_upload(
                self.device_id,
                &mut handle,
                trace.values.as_ptr().cast(),
                trace.height(),
                trace.width(),
            )
        };
        check_cuda(status, "trace upload");
        CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned a null trace handle"),
            trace.height(),
            trace.width(),
        )
    }

    /// Generates a 1× trace directly into GPU memory via `generator` into a
    /// trace-only [`CudaLde`] handle (zero host allocation and zero PCIe).
    pub(crate) fn generate_trace(&self, generator: Generator) -> CudaLde {
        let height = generator.height();
        let width = generator.width();
        Self::validate_dimensions(height, width);
        let mut context = Box::new(generator);
        let mut handle = core::ptr::null_mut();
        // SAFETY: `context` stays pinned on the heap and live across the
        // synchronous `multi_stark_cuda_trace_generate` call, after which it is
        // dropped normally.
        let status = unsafe {
            multi_stark_cuda_trace_generate(
                self.device_id,
                &mut handle,
                height,
                width,
                (&mut *context as *mut Generator).cast(),
                write_generated_trace,
            )
        };
        drop(context);
        check_cuda(status, "generated 1x device trace");
        CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned a null generated trace handle"),
            height,
            width,
        )
    }

    /// Wraps an already-resident [`Device1xTrace`] into a trace-only
    /// [`CudaLde`] handle with zero copy, transferring ownership of its buffer.
    pub(crate) fn trace_from_device_1x(&self, trace: Device1xTrace) -> CudaLde {
        assert_eq!(trace.device_id(), self.device_id);
        let height = trace.height();
        let width = trace.width();
        let mut handle = core::ptr::null_mut();
        let status = unsafe {
            multi_stark_cuda_trace_from_device_1x(
                self.device_id,
                &mut handle,
                trace.as_ptr(),
                height,
                width,
            )
        };
        if status == 0 {
            core::mem::forget(trace);
        }
        check_cuda(status, "wrap Device1xTrace into trace handle");
        CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned a null Device1xTrace handle"),
            height,
            width,
        )
    }

    /// [`Self::coset_lde_batch_resident`] over columns `columns` of a trace
    /// from [`Self::upload_trace`]: the same values, without a retained trace.
    pub(crate) fn coset_lde_from_device_trace(
        &self,
        trace: &CudaLde,
        columns: core::ops::Range<usize>,
        added_bits: usize,
        shift: Goldilocks,
    ) -> CudaLde {
        assert!(columns.start < columns.end && columns.end <= trace.width);
        let height = trace.height;
        let extended_height = height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        Self::validate_dimensions(extended_height, columns.len());
        let plan = self.lde_plan(height, columns.len(), added_bits, shift);
        let mut handle = core::ptr::null_mut();
        // SAFETY: `trace` holds a device trace of its dimensions, alive for
        // the call; success transfers the new allocation.
        let status = unsafe {
            multi_stark_cuda_coset_lde_from_trace(
                self.device_id,
                &mut handle,
                trace.raw_handle(),
                columns.start,
                columns.len(),
                added_bits,
                plan.raw(),
            )
        };
        check_cuda(status, "coset LDE from device trace");
        CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned a null LDE handle"),
            extended_height,
            columns.len(),
        )
    }

    /// Fallible resident bit-reversed coset LDE: retries once after trimming
    /// idle async CUDA mempool pages on `cudaErrorMemoryAllocation (2)`, and
    /// returns `Err(2)` instead of panicking if VRAM is still exhausted so
    /// callers can fall back to `RecomputeLde` streaming cleanly.
    pub(crate) fn try_coset_lde_batch_resident(
        &self,
        matrix: &RowMajorMatrix<Goldilocks>,
        added_bits: usize,
        shift: Goldilocks,
    ) -> Result<CudaLde, i32> {
        const CUDA_ERROR_MEMORY_ALLOCATION: i32 = 2;
        let height = matrix.height();
        let width = matrix.width();
        let _span = tracing::info_span!(
            "cuda/lde",
            kind = "host",
            device = self.device_id,
            height,
            width,
            added_bits
        )
        .entered();
        Self::validate_dimensions(height, width);
        assert!(width > 0, "resident CUDA LDE requires at least one column");
        let extended_height = height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        Self::validate_dimensions(extended_height, width);

        let plan = self.lde_plan(height, width, added_bits, shift);
        let mut handle = core::ptr::null_mut();
        // SAFETY: every host buffer has the exact dimensions validated above;
        // successful creation transfers the device allocation to `CudaLde`.
        let mut status = unsafe {
            multi_stark_cuda_coset_lde_create(
                self.device_id,
                &mut handle,
                matrix.values.as_ptr().cast(),
                height,
                width,
                added_bits,
                plan.raw(),
            )
        };
        if status == CUDA_ERROR_MEMORY_ALLOCATION {
            release_device_memory();
            handle = core::ptr::null_mut();
            status = unsafe {
                multi_stark_cuda_coset_lde_create(
                    self.device_id,
                    &mut handle,
                    matrix.values.as_ptr().cast(),
                    height,
                    width,
                    added_bits,
                    plan.raw(),
                )
            };
        }
        if status == CUDA_ERROR_MEMORY_ALLOCATION {
            return Err(status);
        }
        check_cuda(status, "resident coset LDE");
        Ok(CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned a null LDE handle"),
            extended_height,
            width,
        ))
    }

    pub(crate) fn coset_lde_batch_resident(
        &self,
        matrix: &RowMajorMatrix<Goldilocks>,
        added_bits: usize,
        shift: Goldilocks,
    ) -> CudaLde {
        match self.try_coset_lde_batch_resident(matrix, added_bits, shift) {
            Ok(lde) => lde,
            Err(status) => {
                check_cuda(status, "resident coset LDE");
                unreachable!()
            }
        }
    }

    /// Fallible variant of [`Self::coset_lde_batch_resident_many`]: trims the
    /// CUDA async mempool and retries (falling back to single-matrix launches
    /// if a multi-matrix batch OOMs), returning `Err(2)` if device VRAM is
    /// still exhausted so callers can switch cleanly to `RecomputeLde`.
    pub(crate) fn try_coset_lde_batch_resident_many(
        &self,
        matrices: &[&RowMajorMatrix<Goldilocks>],
        added_bits: usize,
        shift: Goldilocks,
        release_traces: bool,
        max_batch_temp_bytes: usize,
    ) -> Result<Vec<CudaLde>, i32> {
        const CUDA_ERROR_MEMORY_ALLOCATION: i32 = 2;
        if matrices.is_empty() {
            return Ok(Vec::new());
        }
        let height = matrices[0].height();
        let extended_height = height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        let column_temp_bytes = sppark::padded_column_stride(extended_height)
            .saturating_add(sppark::padded_column_stride(height))
            .saturating_add(if release_traces { height } else { 0 })
            .saturating_mul(size_of::<Goldilocks>());

        let mut out = Vec::with_capacity(matrices.len());
        let mut start = 0usize;
        while start < matrices.len() {
            let mut end = start + 1;
            let mut total_width = matrices[start].width();
            while end < matrices.len() {
                let next_width = total_width.saturating_add(matrices[end].width());
                if next_width > 65535
                    || next_width.saturating_mul(column_temp_bytes) > max_batch_temp_bytes
                {
                    break;
                }
                total_width = next_width;
                end += 1;
            }
            let slice = &matrices[start..end];
            if slice.len() == 1 {
                let lde = self.try_coset_lde_batch_resident(slice[0], added_bits, shift)?;
                if release_traces {
                    // SAFETY: `try_coset_lde_batch_resident` completed synchronously.
                    unsafe { lde.release_trace() };
                }
                out.push(lde);
            } else {
                let _span = tracing::info_span!(
                    "cuda/lde_batch",
                    device = self.device_id,
                    count = slice.len(),
                    height,
                    total_width,
                    added_bits,
                    release_traces
                )
                .entered();
                for matrix in slice {
                    assert_eq!(
                        matrix.height(),
                        height,
                        "batched resident CUDA LDE requires uniform height"
                    );
                    assert!(
                        matrix.width() > 0,
                        "batched resident CUDA LDE requires positive width"
                    );
                    Self::validate_dimensions(height, matrix.width());
                    Self::validate_dimensions(extended_height, matrix.width());
                }
                Self::validate_dimensions(extended_height, total_width);
                let plan = self.lde_plan(height, total_width, added_bits, shift);
                let inputs: Vec<*const u64> =
                    slice.iter().map(|m| m.values.as_ptr().cast()).collect();
                let widths: Vec<usize> = slice.iter().map(|m| m.width()).collect();
                let mut handles: Vec<Option<NonNull<c_void>>> = vec![None; slice.len()];
                // SAFETY: every host matrix has validated dimensions and stays
                // live across the synchronous batch call; `Option<NonNull<c_void>>`
                // has the exact layout of `*mut c_void` (checked by const asserts).
                let mut status = unsafe {
                    multi_stark_cuda_coset_lde_create_batch(
                        self.device_id,
                        handles.as_mut_ptr().cast(),
                        inputs.as_ptr(),
                        widths.as_ptr(),
                        slice.len(),
                        height,
                        added_bits,
                        plan.raw(),
                        release_traces,
                    )
                };
                if status == CUDA_ERROR_MEMORY_ALLOCATION {
                    release_device_memory();
                    handles.fill(None);
                    status = unsafe {
                        multi_stark_cuda_coset_lde_create_batch(
                            self.device_id,
                            handles.as_mut_ptr().cast(),
                            inputs.as_ptr(),
                            widths.as_ptr(),
                            slice.len(),
                            height,
                            added_bits,
                            plan.raw(),
                            release_traces,
                        )
                    };
                }
                if status == CUDA_ERROR_MEMORY_ALLOCATION {
                    for matrix in slice {
                        let lde = self.try_coset_lde_batch_resident(matrix, added_bits, shift)?;
                        if release_traces {
                            // SAFETY: `try_coset_lde_batch_resident` completed synchronously.
                            unsafe { lde.release_trace() };
                        }
                        out.push(lde);
                    }
                } else {
                    check_cuda(status, "batched resident coset LDE");
                    for (handle, matrix) in handles.into_iter().zip(slice.iter()) {
                        out.push(CudaLde::from_raw(
                            self.device_id,
                            handle.expect("CUDA returned a null LDE handle"),
                            extended_height,
                            matrix.width(),
                        ));
                    }
                }
            }
            start = end;
        }
        Ok(out)
    }

    /// Computes resident bit-reversed coset LDEs for a batch of same-height
    /// host matrices sharing `(added_bits, shift)` in minimal GPU batches.
    ///
    /// When `release_traces` is true, returned [`CudaLde`] handles hold no
    /// retained 1× device trace allocation. `max_batch_temp_bytes` bounds
    /// multi-matrix sub-batch temporary workspace + upload buffers; any single
    /// matrix that exceeds the cap runs individually.
    #[must_use]
    pub(crate) fn coset_lde_batch_resident_many(
        &self,
        matrices: &[&RowMajorMatrix<Goldilocks>],
        added_bits: usize,
        shift: Goldilocks,
        release_traces: bool,
        max_batch_temp_bytes: usize,
    ) -> Vec<CudaLde> {
        match self.try_coset_lde_batch_resident_many(
            matrices,
            added_bits,
            shift,
            release_traces,
            max_batch_temp_bytes,
        ) {
            Ok(out) => out,
            Err(status) => {
                check_cuda(status, "batched resident coset LDE");
                unreachable!()
            }
        }
    }

    /// Applies an in-place coset LDE across same-height resident handles whose
    /// leading `height * width` words hold 1× row-major evaluations and whose
    /// buffers are already sized to `(height << added_bits) * width`.
    pub(crate) fn coset_lde_in_place_batch(
        &self,
        ldes: &[&CudaLde],
        height: usize,
        added_bits: usize,
        shift: Goldilocks,
        max_batch_temp_bytes: usize,
    ) {
        if ldes.is_empty() {
            return;
        }
        Self::validate_dimensions(height, 1);
        let extended_height = height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        let column_temp_bytes = sppark::padded_column_stride(extended_height)
            .saturating_add(sppark::padded_column_stride(height))
            .saturating_mul(size_of::<Goldilocks>());
        let mut start = 0usize;
        while start < ldes.len() {
            let mut end = start + 1;
            let mut total_width = ldes[start].width;
            while end < ldes.len() {
                let next_width = total_width.saturating_add(ldes[end].width);
                if next_width > 65535
                    || next_width.saturating_mul(column_temp_bytes) > max_batch_temp_bytes
                {
                    break;
                }
                total_width = next_width;
                end += 1;
            }
            let slice = &ldes[start..end];
            let _span = tracing::info_span!(
                "cuda/lde_in_place_batch",
                device = self.device_id,
                count = slice.len(),
                height,
                total_width,
                added_bits
            )
            .entered();
            for lde in slice {
                assert_eq!(
                    lde.device_id, self.device_id,
                    "batched in-place LDE device mismatch"
                );
                assert_eq!(
                    lde.height, extended_height,
                    "batched in-place LDE extended height mismatch"
                );
                assert!(
                    lde.width > 0,
                    "batched in-place LDE requires positive width"
                );
            }
            Self::validate_dimensions(height, total_width);
            Self::validate_dimensions(extended_height, total_width);
            let plan = self.lde_plan(height, total_width, added_bits, shift);
            let handles: Vec<*mut c_void> = slice.iter().map(|lde| lde.handle.as_ptr()).collect();
            // SAFETY: every handle belongs to `self.device_id`, has validated
            // extended dimensions, and stays live across the synchronous call.
            let status = unsafe {
                multi_stark_cuda_coset_lde_in_place_batch(
                    self.device_id,
                    handles.as_ptr(),
                    slice.len(),
                    height,
                    added_bits,
                    plan.raw(),
                )
            };
            check_cuda(status, "batched in-place resident coset LDE");
            start = end;
        }
    }

    /// Applies an in-place forward NTT across same-height resident handles in
    /// bounded column-width batches.
    pub(crate) fn forward_in_place_batch(
        &self,
        ldes: &[&CudaLde],
        height: usize,
        max_batch_temp_bytes: usize,
    ) {
        if ldes.is_empty() {
            return;
        }
        Self::validate_dimensions(height, 1);
        let column_temp_bytes =
            sppark::padded_column_stride(height).saturating_mul(size_of::<Goldilocks>());
        let mut start = 0usize;
        while start < ldes.len() {
            let mut end = start + 1;
            let mut total_width = ldes[start].width;
            while end < ldes.len() {
                let next_width = total_width.saturating_add(ldes[end].width);
                if next_width > 65535
                    || next_width.saturating_mul(column_temp_bytes) > max_batch_temp_bytes
                {
                    break;
                }
                total_width = next_width;
                end += 1;
            }
            let slice = &ldes[start..end];
            let _span = tracing::info_span!(
                "cuda/forward_in_place_batch",
                device = self.device_id,
                count = slice.len(),
                height,
                total_width
            )
            .entered();
            for lde in slice {
                assert_eq!(
                    lde.device_id, self.device_id,
                    "batched forward NTT device mismatch"
                );
                assert_eq!(lde.height, height, "batched forward NTT height mismatch");
                assert!(lde.width > 0, "batched forward NTT requires positive width");
            }
            Self::validate_dimensions(height, total_width);
            let plan = self.forward_plan(height, total_width);
            let handles: Vec<*mut c_void> = slice.iter().map(|lde| lde.handle.as_ptr()).collect();
            // SAFETY: every handle belongs to `self.device_id`, has validated
            // height, and stays live across the synchronous call.
            let status = unsafe {
                multi_stark_cuda_forward_in_place_batch(
                    self.device_id,
                    handles.as_ptr(),
                    slice.len(),
                    height,
                    plan.raw(),
                )
            };
            check_cuda(status, "batched in-place forward NTT");
            start = end;
        }
    }

    /// Phase B1 of deferred quotient LDE: transforms staged quotient buffers at
    /// `values + ext_degree * quotient_size` (height `quotient_size`, width
    /// `ext_degree`) in-place across same-`quotient_size` handles.
    pub(crate) fn quotient_forward_batch(
        &self,
        ldes: &[&CudaLde],
        quotient_size: usize,
        ext_degree: usize,
        max_batch_temp_bytes: usize,
    ) {
        if ldes.is_empty() {
            return;
        }
        assert!(ext_degree == 2 || ext_degree == 3 || ext_degree == 5);
        Self::validate_dimensions(quotient_size, ext_degree);
        let column_temp_bytes =
            sppark::padded_column_stride(quotient_size).saturating_mul(size_of::<Goldilocks>());
        let mut start = 0usize;
        while start < ldes.len() {
            let mut end = start + 1;
            let mut total_width = ext_degree;
            while end < ldes.len() {
                let next_width = total_width.saturating_add(ext_degree);
                if next_width > 65535
                    || next_width.saturating_mul(column_temp_bytes) > max_batch_temp_bytes
                {
                    break;
                }
                total_width = next_width;
                end += 1;
            }
            let slice = &ldes[start..end];
            let _span = tracing::info_span!(
                "cuda/quotient_forward_batch",
                device = self.device_id,
                count = slice.len(),
                quotient_size,
                total_width
            )
            .entered();
            for lde in slice {
                assert_eq!(
                    lde.device_id, self.device_id,
                    "batched quotient forward NTT device mismatch"
                );
            }
            Self::validate_dimensions(quotient_size, total_width);
            let plan = self.forward_plan(quotient_size, total_width);
            let handles: Vec<*mut c_void> = slice.iter().map(|lde| lde.handle.as_ptr()).collect();
            // SAFETY: every handle holds staged quotient evaluations at
            // `values + ext_degree * quotient_size` and stays live synchronously.
            let status = unsafe {
                multi_stark_cuda_quotient_forward_batch(
                    self.device_id,
                    handles.as_ptr(),
                    slice.len(),
                    quotient_size,
                    ext_degree,
                    plan.raw(),
                )
            };
            check_cuda(status, "batched quotient forward NTT");
            start = end;
        }
    }

    /// Phase B1 (ZK) of deferred quotient LDE: transforms staged quotient buffers
    /// at `values + 2 * ext_degree * quotient_size` (height `quotient_size`,
    /// width `ext_degree`) in-place across same-`quotient_size` handles.
    pub(crate) fn quotient_forward_zk_batch(
        &self,
        ldes: &[&CudaLde],
        quotient_size: usize,
        ext_degree: usize,
        max_batch_temp_bytes: usize,
    ) {
        if ldes.is_empty() {
            return;
        }
        assert!(ext_degree == 2 || ext_degree == 3 || ext_degree == 5);
        Self::validate_dimensions(quotient_size, ext_degree);
        let column_temp_bytes =
            sppark::padded_column_stride(quotient_size).saturating_mul(size_of::<Goldilocks>());
        let mut start = 0usize;
        while start < ldes.len() {
            let mut end = start + 1;
            let mut total_width = ext_degree;
            while end < ldes.len() {
                let next_width = total_width.saturating_add(ext_degree);
                if next_width > 65535
                    || next_width.saturating_mul(column_temp_bytes) > max_batch_temp_bytes
                {
                    break;
                }
                total_width = next_width;
                end += 1;
            }
            let slice = &ldes[start..end];
            let _span = tracing::info_span!(
                "cuda/quotient_forward_zk_batch",
                device = self.device_id,
                count = slice.len(),
                quotient_size,
                total_width
            )
            .entered();
            for lde in slice {
                assert_eq!(
                    lde.device_id, self.device_id,
                    "batched ZK quotient forward NTT device mismatch"
                );
            }
            Self::validate_dimensions(quotient_size, total_width);
            let plan = self.forward_plan(quotient_size, total_width);
            let handles: Vec<*mut c_void> = slice.iter().map(|lde| lde.handle.as_ptr()).collect();
            // SAFETY: every handle holds staged ZK quotient evaluations at
            // `values + 2 * ext_degree * quotient_size` and stays live synchronously.
            let status = unsafe {
                multi_stark_cuda_quotient_forward_zk_batch(
                    self.device_id,
                    handles.as_ptr(),
                    slice.len(),
                    quotient_size,
                    ext_degree,
                    plan.raw(),
                )
            };
            check_cuda(status, "batched ZK quotient forward NTT");
            start = end;
        }
    }

    /// Uploads the coset powers before taking a device-memory snapshot.
    pub(crate) fn prepare_coset_lde_constants(
        &self,
        height: usize,
        added_bits: usize,
        shift: Goldilocks,
    ) {
        let extended_height = height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        Self::validate_dimensions(height, 1);
        Self::validate_dimensions(extended_height, 1);
        let plan = self.lde_plan(height, 1, added_bits, shift);
        let status = unsafe { multi_stark_cuda_prepare_lde_constants(self.device_id, plan.raw()) };
        check_cuda(status, "prepare resident LDE constants");
    }

    /// Frees the device and host coset powers cached for LDEs of `height`
    /// rows with `shift`. Must not race another transform with the same
    /// `(height, shift)`.
    pub(crate) fn forget_coset_shift(&self, height: usize, shift: Goldilocks) {
        if height <= 1 {
            return;
        }
        let Some(key) = self.planner.forget_shift(height, shift) else {
            return;
        };
        // SAFETY: the call only reads its scalar arguments.
        let status = unsafe { multi_stark_cuda_release_lde_constants(self.device_id, height, key) };
        check_cuda(status, "release resident LDE constants");
    }

    /// Computes a resident bit-reversed LDE directly from shifted polynomial
    /// coefficients (zero-padded forward NTT of `coeff_height << log_blowup`).
    #[must_use]
    pub(crate) fn shifted_coeffs_to_lde_resident(
        &self,
        shifted_coeffs: &RowMajorMatrix<Goldilocks>,
        log_blowup: usize,
    ) -> CudaLde {
        self.shifted_coeffs_to_lde_resident_shifted(shifted_coeffs, log_blowup, Goldilocks::ONE)
    }

    /// Computes a resident bit-reversed LDE block directly from shifted
    /// polynomial coefficients, scaling row `r` by `relative_shift^r` before
    /// zero-padding to `coeff_height << added_bits` and running a forward NTT.
    #[must_use]
    pub(crate) fn shifted_coeffs_to_lde_resident_shifted(
        &self,
        shifted_coeffs: &RowMajorMatrix<Goldilocks>,
        added_bits: usize,
        relative_shift: Goldilocks,
    ) -> CudaLde {
        let coeff_height = shifted_coeffs.height();
        let width = shifted_coeffs.width();
        let _span = tracing::info_span!(
            "cuda/shifted_coeffs_lde",
            device = self.device_id,
            coeff_height,
            width,
            added_bits
        )
        .entered();
        Self::validate_dimensions(coeff_height, width);
        assert!(
            width > 0,
            "shifted-coeffs CUDA LDE requires at least one column"
        );
        let lde_height = coeff_height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        Self::validate_dimensions(lde_height, width);
        let plan = self.forward_plan(lde_height, width);
        let mut handle = core::ptr::null_mut();
        // SAFETY: `shifted_coeffs` is contiguous and live for the synchronous call.
        let status = unsafe {
            multi_stark_cuda_shifted_coeffs_to_lde_shifted(
                self.device_id,
                &mut handle,
                shifted_coeffs.values.as_ptr().cast(),
                coeff_height,
                width,
                added_bits,
                raw_u64(relative_shift),
                plan.raw(),
            )
        };
        check_cuda(status, "resident shifted-coefficients LDE");
        CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned a null LDE handle"),
            lde_height,
            width,
        )
    }

    /// [`Self::shifted_coeffs_to_lde_resident_shifted`] over columns `columns`
    /// of shifted coefficients held on the device by [`Self::upload_trace`].
    #[must_use]
    pub(crate) fn shifted_coeffs_from_device_trace(
        &self,
        trace: &CudaLde,
        columns: core::ops::Range<usize>,
        added_bits: usize,
        relative_shift: Goldilocks,
    ) -> CudaLde {
        assert!(columns.start < columns.end && columns.end <= trace.width);
        let coeff_height = trace.height;
        let lde_height = coeff_height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        Self::validate_dimensions(lde_height, columns.len());
        let plan = self.forward_plan(lde_height, columns.len());
        let mut handle = core::ptr::null_mut();
        // SAFETY: `trace` holds device shifted coefficients of its dimensions,
        // alive for the synchronous call; success transfers the new allocation.
        let status = unsafe {
            multi_stark_cuda_shifted_coeffs_from_trace(
                self.device_id,
                &mut handle,
                trace.raw_handle(),
                columns.start,
                columns.len(),
                added_bits,
                raw_u64(relative_shift),
                plan.raw(),
            )
        };
        check_cuda(status, "shifted-coefficients LDE from device trace");
        CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned a null LDE handle"),
            lde_height,
            columns.len(),
        )
    }

    /// Fallible variant of [`Self::shifted_coeffs_from_device_trace_colmajor`]
    /// returning `Err(status)` (e.g. `cudaErrorMemoryAllocation == 2`) so
    /// callers such as `hash_height_group_v7_device` can fall back cleanly to
    /// bounded Lever-3C column-panel streaming instead of panicking on tight VRAM.
    pub(crate) fn try_shifted_coeffs_from_device_trace_colmajor(
        &self,
        trace: &CudaLde,
        columns: core::ops::Range<usize>,
        added_bits: usize,
        relative_shift: Goldilocks,
    ) -> Result<CudaLde, i32> {
        assert!(columns.start < columns.end && columns.end <= trace.width);
        let coeff_height = trace.height;
        let lde_height = coeff_height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        Self::validate_dimensions(lde_height, columns.len());
        let plan = self.forward_plan(lde_height, columns.len());
        let mut handle = core::ptr::null_mut();
        // SAFETY: `trace` holds device shifted coefficients of its dimensions,
        // alive for the synchronous call; success transfers the new allocation.
        let status = unsafe {
            multi_stark_cuda_shifted_coeffs_from_trace_colmajor(
                self.device_id,
                &mut handle,
                trace.raw_handle(),
                columns.start,
                columns.len(),
                added_bits,
                raw_u64(relative_shift),
                plan.raw(),
            )
        };
        if status != 0 {
            return Err(status);
        }
        Ok(CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned a null col-major LDE handle"),
            lde_height,
            columns.len(),
        ))
    }

    /// Computes `1x` shifted polynomial coefficients (`c[r] = IDFT(trace)[r] * shift^r`)
    /// from a device-resident `1x` trace handle, returning a new trace-only `CudaLde`
    /// so coset blocks `0..B` can be generated via forward NTTs alone (eliminating
    /// redundant IDFTs across coset blocks!).
    #[must_use]
    pub(crate) fn trace_to_shifted_coeffs(&self, trace: &CudaLde, shift: Goldilocks) -> CudaLde {
        let height = trace.height;
        let width = trace.width;
        Self::validate_dimensions(height, width);
        let plan = self.lde_plan(height, width, 0, shift);
        let mut handle = core::ptr::null_mut();
        // SAFETY: `trace` holds a live device 1x trace of its dimensions; on
        // success ownership of the new trace-only handle transfers to `CudaLde`.
        let status = unsafe {
            multi_stark_cuda_trace_to_shifted_coeffs(
                self.device_id,
                &mut handle,
                trace.raw_handle(),
                plan.raw(),
            )
        };
        check_cuda(status, "trace to shifted coefficients");
        CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned a null shifted-coeffs handle"),
            height,
            width,
        )
    }

    /// In-place variant of [`Self::trace_to_shifted_coeffs`]: converts `trace`'s
    /// `1x` device buffer into shifted polynomial coefficients with ZERO extra
    /// matrix allocation (ideal for Round-1 `header_only` where 1× evaluations
    /// are not needed after Merkle commitment!).
    pub(crate) fn trace_to_shifted_coeffs_in_place(&self, trace: &CudaLde, shift: Goldilocks) {
        let height = trace.height;
        let width = trace.width;
        Self::validate_dimensions(height, width);
        let plan = self.lde_plan(height, width, 0, shift);
        // SAFETY: `trace` holds a live mutable device 1x trace buffer.
        let status = unsafe {
            multi_stark_cuda_trace_to_shifted_coeffs_in_place(
                self.device_id,
                trace.raw_handle().cast_mut(),
                plan.raw(),
            )
        };
        check_cuda(status, "in-place trace to shifted coefficients");
    }

    /// Computes a bit-reversed coset LDE and spills it directly into `pack`:
    /// - Fast path: computes the full LDE on GPU when it fits in free VRAM,
    ///   optionally hashing leaves directly on GPU when `unique_leaf_hash` is
    ///   provided and row width fits the device BLAKE3 kernel, then streams the
    ///   LDE to `pack` in 64 MiB chunks (zero full-matrix host RAM allocation).
    /// - Panel path: when a single matrix's LDE exceeds free VRAM (e.g., `2^28 × 50`
    ///   = 100 GiB on a 96 GiB GPU), streams GPU column panels into a multi-panel
    ///   [`SpilledMatrix`] without a second disk-transpose pass.
    /// - CPU fallback: when even 1 column exceeds available VRAM (e.g., under a
    ///   strict [`DeviceMemoryReservation`]) or exceeds `sppark`'s domain limit.
    pub(crate) fn coset_lde_spilled(
        &self,
        matrix: &RowMajorMatrix<Goldilocks>,
        added_bits: usize,
        shift: Goldilocks,
        pack: &mut SpillPackWriter,
        unique_leaf_hash: Option<(Blake3Domain, Option<&[u8; 32]>)>,
    ) -> (SpilledMatrix, Option<Vec<[u8; 32]>>) {
        let height = matrix.height();
        let width = matrix.width();
        assert!(
            height.is_power_of_two(),
            "LDE height must be a power of two"
        );
        let lde_height = height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        if width == 0 {
            let empty = RowMajorMatrix::new(Vec::new(), 0);
            return (pack.append_matrix(&empty), None);
        }
        let can_use_sppark = Self::supports_cuda_coset_lde(height, width, added_bits);
        let reserve = minimum_free_bytes().saturating_add(128 << 20);
        if can_use_sppark {
            self.prepare_coset_lde_constants(height, added_bits, shift);
            let plan = self.lde_plan(height, width, added_bits, shift);
            let lde_bytes = lde_height
                .saturating_mul(width)
                .saturating_mul(size_of::<Goldilocks>());
            let trace_bytes = height
                .saturating_mul(width)
                .saturating_mul(size_of::<Goldilocks>());
            let full_needed = lde_bytes
                .saturating_add(trace_bytes)
                .saturating_add(plan.scratch_bytes())
                .saturating_add(plan.constant_bytes())
                .saturating_add(reserve);
            let (free_bytes, _) = device_memory_info(self.device_id);
            if full_needed <= free_bytes
                && let Ok(lde) = self.try_coset_lde_batch_resident(matrix, added_bits, shift)
            {
                // SAFETY: `try_coset_lde_batch_resident` is synchronous.
                unsafe { lde.release_trace() };
                let digests = unique_leaf_hash.and_then(|(domain, salt_seed)| {
                    hash_single_resident_lde_if_admitted(&lde, domain, salt_seed)
                });
                let spilled = lde.spill_to_pack(pack);
                drop(lde);
                return (spilled, digests);
            }
            // Single matrix exceeds free VRAM: compute on GPU in column panels!
            let (free_bytes, _) = device_memory_info(self.device_id);
            let one_col_plan = self.lde_plan(height, 1, added_bits, shift);
            let col_bytes = lde_height
                .saturating_add(height)
                .saturating_mul(size_of::<Goldilocks>());
            let panel_overhead = one_col_plan
                .scratch_bytes()
                .saturating_add(one_col_plan.constant_bytes())
                .saturating_add(reserve);
            if free_bytes >= panel_overhead.saturating_add(col_bytes) {
                let usable = free_bytes.saturating_sub(panel_overhead);
                // Leave headroom for sppark's multi-column panel scratch (up to 4 GiB).
                let max_cols_by_vram = (usable / col_bytes).clamp(1, width);
                let mut panel_cols = max_cols_by_vram;
                while panel_cols > 1 {
                    let p_plan = self.lde_plan(height, panel_cols, added_bits, shift);
                    let needed = panel_cols
                        .saturating_mul(col_bytes)
                        .saturating_add(p_plan.scratch_bytes())
                        .saturating_add(p_plan.constant_bytes())
                        .saturating_add(reserve);
                    if needed <= free_bytes {
                        break;
                    }
                    panel_cols /= 2;
                }
                let p_plan = self.lde_plan(height, panel_cols, added_bits, shift);
                let needed = panel_cols
                    .saturating_mul(col_bytes)
                    .saturating_add(p_plan.scratch_bytes())
                    .saturating_add(p_plan.constant_bytes())
                    .saturating_add(reserve);
                if needed <= free_bytes {
                    if memory_diagnostics_enabled() {
                        eprintln!(
                            "[multi-stark/cuda] panel-streamed coset LDE: height={height}->{lde_height} width={width} panel_cols={panel_cols} free={free_bytes}"
                        );
                    }
                    let mut panels = Vec::with_capacity(width.div_ceil(panel_cols));
                    let mut panel_ok = true;
                    for col_start in (0..width).step_by(panel_cols) {
                        let count = (width - col_start).min(panel_cols);
                        let sub = extract_column_panel(matrix, col_start, count);
                        let Ok(lde) = self.try_coset_lde_batch_resident(&sub, added_bits, shift)
                        else {
                            panel_ok = false;
                            break;
                        };
                        // SAFETY: `try_coset_lde_batch_resident` is synchronous.
                        unsafe { lde.release_trace() };
                        panels.push(lde.spill_panel_to_pack(pack));
                        drop(lde);
                    }
                    if panel_ok {
                        return (SpilledMatrix::from_panels(lde_height, panels), None);
                    }
                }
            }
        }
        // CPU fallback (small matrices, >2^28 domains, or fully reserved VRAM).
        let cpu = Radix2DitParallel::<Goldilocks>::default();
        let lde = cpu
            .coset_lde_batch(matrix.clone(), added_bits, shift)
            .bit_reverse_rows()
            .to_row_major_matrix();
        match unique_leaf_hash {
            Some((domain, Some(salt_seed))) => {
                let (spilled, digests) =
                    pack.append_matrix_and_hash_salted(&lde, domain, salt_seed);
                (spilled, Some(digests))
            }
            Some((domain, None)) => {
                let (spilled, digests) = pack.append_matrix_and_hash(&lde, domain);
                (spilled, Some(digests))
            }
            None => (pack.append_matrix(&lde), None),
        }
    }

    /// Computes a bit-reversed LDE from shifted polynomial coefficients and
    /// spills it directly into `pack`, using full GPU NTT, GPU column-panel
    /// streaming, or CPU fallback depending on free VRAM.
    pub(crate) fn shifted_coeffs_to_lde_spilled(
        &self,
        shifted_coeffs: &RowMajorMatrix<Goldilocks>,
        log_blowup: usize,
        pack: &mut SpillPackWriter,
        unique_leaf_hash: Option<(Blake3Domain, Option<&[u8; 32]>)>,
    ) -> (SpilledMatrix, Option<Vec<[u8; 32]>>) {
        let coeff_height = shifted_coeffs.height();
        let width = shifted_coeffs.width();
        let lde_height = coeff_height
            .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        if width == 0 {
            let empty = RowMajorMatrix::new(Vec::new(), 0);
            return (pack.append_matrix(&empty), None);
        }
        let log_lde = lde_height.trailing_zeros() as usize;
        let can_use_sppark =
            Self::uses_cuda_dft(lde_height, width) && log_lde <= sppark::max_log_domain();
        let reserve = minimum_free_bytes().saturating_add(128 << 20);
        if can_use_sppark {
            let plan = self.forward_plan(lde_height, width);
            let lde_bytes = lde_height
                .saturating_mul(width)
                .saturating_mul(size_of::<Goldilocks>());
            let full_needed = lde_bytes
                .saturating_add(plan.scratch_bytes())
                .saturating_add(reserve);
            let (free_bytes, _) = device_memory_info(self.device_id);
            if full_needed <= free_bytes {
                let lde = self.shifted_coeffs_to_lde_resident(shifted_coeffs, log_blowup);
                let digests = unique_leaf_hash.and_then(|(domain, salt_seed)| {
                    hash_single_resident_lde_if_admitted(&lde, domain, salt_seed)
                });
                let spilled = lde.spill_to_pack(pack);
                drop(lde);
                return (spilled, digests);
            }
            let one_col_plan = self.forward_plan(lde_height, 1);
            let col_bytes = lde_height.saturating_mul(size_of::<Goldilocks>());
            let panel_overhead = one_col_plan.scratch_bytes().saturating_add(reserve);
            if free_bytes >= panel_overhead.saturating_add(col_bytes) {
                let usable = free_bytes.saturating_sub(panel_overhead);
                let mut panel_cols = (usable / col_bytes).clamp(1, width);
                while panel_cols > 1 {
                    let p_plan = self.forward_plan(lde_height, panel_cols);
                    let needed = panel_cols
                        .saturating_mul(col_bytes)
                        .saturating_add(p_plan.scratch_bytes())
                        .saturating_add(reserve);
                    if needed <= free_bytes {
                        break;
                    }
                    panel_cols /= 2;
                }
                let p_plan = self.forward_plan(lde_height, panel_cols);
                let needed = panel_cols
                    .saturating_mul(col_bytes)
                    .saturating_add(p_plan.scratch_bytes())
                    .saturating_add(reserve);
                if needed <= free_bytes {
                    if memory_diagnostics_enabled() {
                        eprintln!(
                            "[multi-stark/cuda] panel-streamed shifted-coeff LDE: height={coeff_height}->{lde_height} width={width} panel_cols={panel_cols} free={free_bytes}"
                        );
                    }
                    let mut panels = Vec::with_capacity(width.div_ceil(panel_cols));
                    for col_start in (0..width).step_by(panel_cols) {
                        let count = (width - col_start).min(panel_cols);
                        let sub = extract_column_panel(shifted_coeffs, col_start, count);
                        let lde = self.shifted_coeffs_to_lde_resident(&sub, log_blowup);
                        panels.push(lde.spill_panel_to_pack(pack));
                        drop(lde);
                    }
                    return (SpilledMatrix::from_panels(lde_height, panels), None);
                }
            }
        }
        let cpu = Radix2DitParallel::<Goldilocks>::default();
        let mut padded = shifted_coeffs.clone();
        crate::hugepage::pad_matrix_to_height(&mut padded, lde_height, Goldilocks::ZERO);
        let lde = cpu
            .dft_batch(padded)
            .bit_reverse_rows()
            .to_row_major_matrix();
        match unique_leaf_hash {
            Some((domain, Some(salt_seed))) => {
                let (spilled, digests) =
                    pack.append_matrix_and_hash_salted(&lde, domain, salt_seed);
                (spilled, Some(digests))
            }
            Some((domain, None)) => {
                let (spilled, digests) = pack.append_matrix_and_hash(&lde, domain);
                (spilled, Some(digests))
            }
            None => (pack.append_matrix(&lde), None),
        }
    }
    /// Minimum free device bytes required to stream a single column panel in
    /// [`Self::coset_lde_to_host`], or `None` when GPU coset LDE is unsupported
    /// for `(height, added_bits)`.
    pub(crate) fn min_panel_host_lde_bytes(
        &self,
        height: usize,
        added_bits: usize,
        shift: Goldilocks,
    ) -> Option<usize> {
        if !Self::supports_cuda_coset_lde(height, 1, added_bits) {
            return None;
        }
        let lde_height = height.checked_shl(u32::try_from(added_bits).ok()?)?;
        let reserve = minimum_free_bytes().saturating_add(128 << 20);
        let one_col_plan = self.lde_plan(height, 1, added_bits, shift);
        let col_bytes = lde_height
            .saturating_add(height)
            .saturating_mul(size_of::<Goldilocks>());
        let panel_overhead = one_col_plan
            .scratch_bytes()
            .saturating_add(one_col_plan.constant_bytes())
            .saturating_add(reserve);
        Some(panel_overhead.saturating_add(col_bytes))
    }

    /// Computes a bit-reversed coset LDE on GPU (1-shot or column-panel
    /// streamed) and returns it in host RAM (`Tier 2`), falling back to CPU
    /// only when even a 1-column GPU panel does not fit in free VRAM.
    pub(crate) fn coset_lde_to_host(
        &self,
        matrix: &RowMajorMatrix<Goldilocks>,
        added_bits: usize,
        shift: Goldilocks,
        unique_leaf_hash: Option<(Blake3Domain, Option<&[u8; 32]>)>,
    ) -> (RowMajorMatrix<Goldilocks>, Option<Vec<[u8; 32]>>) {
        let height = matrix.height();
        let width = matrix.width();
        assert!(
            height.is_power_of_two(),
            "LDE height must be a power of two"
        );
        let lde_height = height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        if width == 0 {
            return (RowMajorMatrix::new(Vec::new(), 0), None);
        }
        let can_use_sppark = Self::supports_cuda_coset_lde(height, width, added_bits);
        let reserve = minimum_free_bytes().saturating_add(128 << 20);
        if can_use_sppark {
            self.prepare_coset_lde_constants(height, added_bits, shift);
            let plan = self.lde_plan(height, width, added_bits, shift);
            let lde_bytes = lde_height
                .saturating_mul(width)
                .saturating_mul(size_of::<Goldilocks>());
            let trace_bytes = height
                .saturating_mul(width)
                .saturating_mul(size_of::<Goldilocks>());
            let full_needed = lde_bytes
                .saturating_add(trace_bytes)
                .saturating_add(plan.scratch_bytes())
                .saturating_add(plan.constant_bytes())
                .saturating_add(reserve);
            let (free_bytes, _) = device_memory_info(self.device_id);
            if full_needed <= free_bytes
                && let Ok(lde) = self.try_coset_lde_batch_resident(matrix, added_bits, shift)
            {
                // SAFETY: `try_coset_lde_batch_resident` is synchronous.
                unsafe { lde.release_trace() };
                let digests = unique_leaf_hash.and_then(|(domain, salt_seed)| {
                    hash_single_resident_lde_if_admitted(&lde, domain, salt_seed)
                });
                let host = lde.to_row_major_matrix();
                drop(lde);
                return (host, digests);
            }
            let (free_bytes, _) = device_memory_info(self.device_id);
            let one_col_plan = self.lde_plan(height, 1, added_bits, shift);
            let col_bytes = lde_height
                .saturating_add(height)
                .saturating_mul(size_of::<Goldilocks>());
            let panel_overhead = one_col_plan
                .scratch_bytes()
                .saturating_add(one_col_plan.constant_bytes())
                .saturating_add(reserve);
            if free_bytes >= panel_overhead.saturating_add(col_bytes) {
                let usable = free_bytes.saturating_sub(panel_overhead);
                let mut panel_cols = (usable / col_bytes).clamp(1, width);
                while panel_cols > 1 {
                    let p_plan = self.lde_plan(height, panel_cols, added_bits, shift);
                    let needed = panel_cols
                        .saturating_mul(col_bytes)
                        .saturating_add(p_plan.scratch_bytes())
                        .saturating_add(p_plan.constant_bytes())
                        .saturating_add(reserve);
                    if needed <= free_bytes {
                        break;
                    }
                    panel_cols /= 2;
                }
                let p_plan = self.lde_plan(height, panel_cols, added_bits, shift);
                let needed = panel_cols
                    .saturating_mul(col_bytes)
                    .saturating_add(p_plan.scratch_bytes())
                    .saturating_add(p_plan.constant_bytes())
                    .saturating_add(reserve);
                if needed <= free_bytes {
                    if memory_diagnostics_enabled() {
                        eprintln!(
                            "[multi-stark/cuda] panel-streamed coset LDE -> host RAM: height={height}->{lde_height} width={width} panel_cols={panel_cols} free={free_bytes}"
                        );
                    }
                    let mut out = RowMajorMatrix::new(
                        crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(
                            lde_height * width,
                        ),
                        width,
                    );
                    let mut panel_ok = true;
                    for col_start in (0..width).step_by(panel_cols) {
                        let count = (width - col_start).min(panel_cols);
                        let sub = extract_column_panel(matrix, col_start, count);
                        let Ok(lde) = self.try_coset_lde_batch_resident(&sub, added_bits, shift)
                        else {
                            panel_ok = false;
                            break;
                        };
                        // SAFETY: `try_coset_lde_batch_resident` is synchronous.
                        unsafe { lde.release_trace() };
                        scatter_lde_panel(&mut out, &lde, col_start);
                        drop(lde);
                    }
                    if panel_ok {
                        return (out, None);
                    }
                }
            }
        }
        let cpu = Radix2DitParallel::<Goldilocks>::default();
        let mut lde = cpu
            .coset_lde_batch(matrix.clone(), added_bits, shift)
            .bit_reverse_rows()
            .to_row_major_matrix();
        lde.values.par_iter_mut().for_each(|v| {
            *v = Goldilocks::from_u64(v.as_canonical_u64());
        });
        (lde, None)
    }

    /// Computes a bit-reversed LDE from shifted polynomial coefficients on GPU
    /// (1-shot or column-panel streamed) and returns it in host RAM (`Tier 2`).
    pub(crate) fn shifted_coeffs_to_lde_to_host(
        &self,
        shifted_coeffs: &RowMajorMatrix<Goldilocks>,
        log_blowup: usize,
        unique_leaf_hash: Option<(Blake3Domain, Option<&[u8; 32]>)>,
    ) -> (RowMajorMatrix<Goldilocks>, Option<Vec<[u8; 32]>>) {
        let coeff_height = shifted_coeffs.height();
        let width = shifted_coeffs.width();
        let lde_height = coeff_height
            .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        if width == 0 {
            return (RowMajorMatrix::new(Vec::new(), 0), None);
        }
        let log_lde = lde_height.trailing_zeros() as usize;
        let can_use_sppark =
            Self::uses_cuda_dft(lde_height, width) && log_lde <= sppark::max_log_domain();
        let reserve = minimum_free_bytes().saturating_add(128 << 20);
        if can_use_sppark {
            let plan = self.forward_plan(lde_height, width);
            let lde_bytes = lde_height
                .saturating_mul(width)
                .saturating_mul(size_of::<Goldilocks>());
            let full_needed = lde_bytes
                .saturating_add(plan.scratch_bytes())
                .saturating_add(reserve);
            let (free_bytes, _) = device_memory_info(self.device_id);
            if full_needed <= free_bytes {
                let lde = self.shifted_coeffs_to_lde_resident(shifted_coeffs, log_blowup);
                let digests = unique_leaf_hash.and_then(|(domain, salt_seed)| {
                    hash_single_resident_lde_if_admitted(&lde, domain, salt_seed)
                });
                let host = lde.to_row_major_matrix();
                drop(lde);
                return (host, digests);
            }
            let one_col_plan = self.forward_plan(lde_height, 1);
            let col_bytes = lde_height.saturating_mul(size_of::<Goldilocks>());
            let panel_overhead = one_col_plan.scratch_bytes().saturating_add(reserve);
            if free_bytes >= panel_overhead.saturating_add(col_bytes) {
                let usable = free_bytes.saturating_sub(panel_overhead);
                let mut panel_cols = (usable / col_bytes).clamp(1, width);
                while panel_cols > 1 {
                    let p_plan = self.forward_plan(lde_height, panel_cols);
                    let needed = panel_cols
                        .saturating_mul(col_bytes)
                        .saturating_add(p_plan.scratch_bytes())
                        .saturating_add(reserve);
                    if needed <= free_bytes {
                        break;
                    }
                    panel_cols /= 2;
                }
                let p_plan = self.forward_plan(lde_height, panel_cols);
                let needed = panel_cols
                    .saturating_mul(col_bytes)
                    .saturating_add(p_plan.scratch_bytes())
                    .saturating_add(reserve);
                if needed <= free_bytes {
                    if memory_diagnostics_enabled() {
                        eprintln!(
                            "[multi-stark/cuda] panel-streamed shifted-coeff LDE -> host RAM: height={coeff_height}->{lde_height} width={width} panel_cols={panel_cols} free={free_bytes}"
                        );
                    }
                    let mut out = RowMajorMatrix::new(
                        crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(
                            lde_height * width,
                        ),
                        width,
                    );
                    for col_start in (0..width).step_by(panel_cols) {
                        let count = (width - col_start).min(panel_cols);
                        let sub = extract_column_panel(shifted_coeffs, col_start, count);
                        let lde = self.shifted_coeffs_to_lde_resident(&sub, log_blowup);
                        scatter_lde_panel(&mut out, &lde, col_start);
                        drop(lde);
                    }
                    return (out, None);
                }
            }
        }
        let cpu = Radix2DitParallel::<Goldilocks>::default();
        let mut padded = shifted_coeffs.clone();
        crate::hugepage::pad_matrix_to_height(&mut padded, lde_height, Goldilocks::ZERO);
        let mut lde = cpu
            .dft_batch(padded)
            .bit_reverse_rows()
            .to_row_major_matrix();
        lde.values.par_iter_mut().for_each(|v| {
            *v = Goldilocks::from_u64(v.as_canonical_u64());
        });
        (lde, None)
    }
}

/// Streams a resident column-panel `CudaLde` directly into columns
/// `col_start..col_start + lde.width()` of `dst` in bounded 128 MiB row chunks
/// without allocating a full temporary host copy of the panel.
pub(crate) fn scatter_lde_panel(
    dst: &mut RowMajorMatrix<Goldilocks>,
    lde: &CudaLde,
    col_start: usize,
) {
    let total_width = dst.width();
    scatter_lde_panel_rows(&mut dst.values, total_width, lde, col_start);
}

/// [`scatter_lde_panel`] into the rows of a `total_width`-wide row-major
/// matrix that `dst` holds.
pub(crate) fn scatter_lde_panel_rows(
    dst: &mut [Goldilocks],
    total_width: usize,
    lde: &CudaLde,
    col_start: usize,
) {
    const CHUNK_BYTES: usize = 128 << 20;
    let height = dst.len() / total_width.max(1);
    let count = lde.width();
    assert_eq!(dst.len(), height * total_width);
    assert_eq!(lde.height(), height);
    assert!(col_start + count <= total_width);
    if count == 0 || height == 0 {
        return;
    }
    let row_bytes = count.saturating_mul(size_of::<u64>()).max(size_of::<u64>());
    let chunk_rows = (CHUNK_BYTES / row_bytes).clamp(1, height);
    let mut chunk_buf = crate::hugepage::alloc_hugepage_zeroed_u64(chunk_rows * count);
    for row_start in (0..height).step_by(chunk_rows) {
        let n_rows = (height - row_start).min(chunk_rows);
        let slice = &mut chunk_buf[..n_rows * count];
        lde.copy_rows_to_host(row_start, n_rows, slice);
        let dst_slice = &mut dst[row_start * total_width..(row_start + n_rows) * total_width];
        if n_rows >= 1024 {
            dst_slice
                .par_chunks_exact_mut(total_width)
                .zip(slice.par_chunks_exact(count))
                .for_each(|(out_row, in_row)| {
                    for (slot, &raw) in out_row[col_start..col_start + count].iter_mut().zip(in_row)
                    {
                        *slot = Goldilocks::from_u64(Goldilocks::new(raw).as_canonical_u64());
                    }
                });
        } else {
            for (out_row, in_row) in dst_slice
                .chunks_exact_mut(total_width)
                .zip(slice.chunks_exact(count))
            {
                for (slot, &raw) in out_row[col_start..col_start + count].iter_mut().zip(in_row) {
                    *slot = Goldilocks::from_u64(Goldilocks::new(raw).as_canonical_u64());
                }
            }
        }
    }
}

pub(crate) fn extract_column_panel(
    matrix: &RowMajorMatrix<Goldilocks>,
    col_start: usize,
    count: usize,
) -> RowMajorMatrix<Goldilocks> {
    let height = matrix.height();
    let width = matrix.width();
    let mut values = crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(height * count);
    if height >= 1024 {
        values
            .par_chunks_exact_mut(count)
            .zip(matrix.values.par_chunks_exact(width))
            .for_each(|(dst, src)| {
                dst.copy_from_slice(&src[col_start..col_start + count]);
            });
    } else {
        for (dst, src) in values
            .chunks_exact_mut(count)
            .zip(matrix.values.chunks_exact(width))
        {
            dst.copy_from_slice(&src[col_start..col_start + count]);
        }
    }
    RowMajorMatrix::new(values, count)
}

pub(crate) fn hash_single_resident_lde_if_admitted(
    lde: &CudaLde,
    domain: Blake3Domain,
    salt_seed: Option<&[u8; 32]>,
) -> Option<Vec<[u8; 32]>> {
    let row_bytes = lde.width().saturating_mul(size_of::<Goldilocks>());
    let max_row_bytes = match domain {
        Blake3Domain::ZkMerkleLeaf => hiding_mmcs::MAX_DEVICE_LEAF_ROW_BYTES_ZK,
        Blake3Domain::Plain | Blake3Domain::MerkleLeaf => mmcs::MAX_DEVICE_LEAF_ROW_BYTES,
        _ => return None,
    };
    if row_bytes > max_row_bytes {
        return None;
    }
    let digest_bytes = lde.height().saturating_mul(32);
    let (free_bytes, _) = device_memory_info(lde.device_id);
    if digest_bytes.saturating_add(minimum_free_bytes()) > free_bytes {
        return None;
    }
    let resident_refs = [Some(lde)];
    let host_refs: [Option<&RowMajorMatrix<Goldilocks>>; 1] = [None];
    match domain {
        Blake3Domain::Plain => Some(CudaMixedMerkleTree::hash_hybrid_height_group_with_domain(
            lde.device_id,
            &resident_refs,
            &host_refs,
            false,
        )),
        Blake3Domain::MerkleLeaf => {
            Some(CudaMixedMerkleTree::hash_hybrid_height_group_with_domain(
                lde.device_id,
                &resident_refs,
                &host_refs,
                true,
            ))
        }
        Blake3Domain::ZkMerkleLeaf => {
            let seed = salt_seed?;
            Some(CudaMixedMerkleTree::hash_hybrid_height_group_v6zk(
                lde.device_id,
                &resident_refs,
                &host_refs,
                seed,
            ))
        }
        _ => None,
    }
}

/// A borrowed output tile on the selected CUDA device. The writer must finish
/// using it before returning; rows wrap at the source's padded height.
pub struct DeviceTraceView<'a> {
    device_id: i32,
    output: *mut u64,
    first: usize,
    rows: usize,
    width: usize,
    _borrow: core::marker::PhantomData<&'a mut [u64]>,
}

impl DeviceTraceView<'_> {
    pub fn device_id(&self) -> i32 {
        self.device_id
    }
    pub fn as_mut_ptr(&self) -> *mut u64 {
        self.output
    }
    pub fn first_row(&self) -> usize {
        self.first
    }
    pub fn rows(&self) -> usize {
        self.rows
    }
    pub fn width(&self) -> usize {
        self.width
    }

    /// Uploads `src` into this device tile starting at cell offset `dst_cell_offset`.
    pub fn copy_from_host_slice(
        &self,
        dst_cell_offset: usize,
        src: &[Goldilocks],
    ) -> Result<(), String> {
        let total_cells = self
            .rows
            .checked_mul(self.width)
            .ok_or_else(|| "device trace tile size overflow".to_string())?;
        let end = dst_cell_offset
            .checked_add(src.len())
            .ok_or_else(|| "device trace tile offset overflow".to_string())?;
        if end > total_cells {
            return Err(format!(
                "device trace upload out of bounds: {dst_cell_offset} + {} > {total_cells}",
                src.len()
            ));
        }
        if src.is_empty() {
            return Ok(());
        }
        // SAFETY: `Goldilocks` has the layout of `u64`, `self.output` spans
        // `total_cells` device `u64` elements on `self.device_id`, and the
        // copy synchronizes on the calling thread's stream before returning.
        let status = unsafe {
            multi_stark_cuda_copy_to_device(
                self.device_id,
                self.output.wrapping_add(dst_cell_offset),
                src.as_ptr().cast::<u64>(),
                src.len(),
            )
        };
        if status == 0 {
            Ok(())
        } else {
            Err(format!(
                "CUDA host-to-device trace tile upload failed ({status})"
            ))
        }
    }
}

type Generator = Arc<dyn crate::witness::TraceGenerator<Goldilocks>>;

unsafe extern "C" fn write_generated_trace(
    context: *mut c_void,
    device_id: i32,
    output: *mut u64,
    first: usize,
    rows: usize,
) -> i32 {
    let generator = unsafe { &*context.cast::<Generator>() };
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        generator.write_device_rows(DeviceTraceView {
            device_id,
            output,
            first,
            rows,
            width: generator.width(),
            _borrow: core::marker::PhantomData,
        })
    }));
    match result {
        Ok(Ok(())) => 0,
        Ok(Err(error)) => {
            eprintln!("[multi-stark/cuda] trace generation failed: {error}");
            999
        }
        Err(_) => 999,
    }
}

unsafe extern "C" fn destroy_generated_trace(context: *mut c_void) {
    drop(unsafe { Box::from_raw(context.cast::<Generator>()) });
}

impl CudaDft {
    pub(crate) fn generate_coset_lde(
        &self,
        generator: Generator,
        added_bits: usize,
        shift: Goldilocks,
    ) -> CudaLde {
        let height = generator.height();
        let width = generator.width();
        let _span = tracing::info_span!(
            "cuda/lde",
            kind = "generated",
            device = self.device_id,
            height,
            width,
            added_bits
        )
        .entered();
        Self::validate_dimensions(height, width);
        let extended_height = height
            .checked_shl(added_bits.try_into().unwrap())
            .expect("LDE height overflow");
        Self::validate_dimensions(extended_height, width);
        let plan = self.lde_plan(height, width, added_bits, shift);
        let mut context = Box::new(generator);
        let mut handle = core::ptr::null_mut();
        let status = unsafe {
            multi_stark_cuda_coset_lde_generate(
                self.device_id,
                &mut handle,
                height,
                width,
                added_bits,
                plan.raw(),
                (&mut *context as *mut Generator).cast(),
                write_generated_trace,
                destroy_generated_trace,
            )
        };
        check_cuda(status, "generated trace LDE");
        let _ = Box::into_raw(context);
        CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).expect("null generated LDE"),
            extended_height,
            width,
        )
    }

    /// Generates resident bit-reversed coset LDEs for a batch of same-height
    /// trace generators sharing `(added_bits, shift)` in minimal GPU batches.
    #[must_use]
    pub(crate) fn generate_coset_lde_many(
        &self,
        generators: &[Generator],
        added_bits: usize,
        shift: Goldilocks,
        max_batch_temp_bytes: usize,
    ) -> Vec<CudaLde> {
        if generators.is_empty() {
            return Vec::new();
        }
        let height = generators[0].height();
        let extended_height = height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        let column_temp_bytes = sppark::padded_column_stride(extended_height)
            .saturating_add(sppark::padded_column_stride(height))
            .saturating_mul(size_of::<Goldilocks>());

        let mut out = Vec::with_capacity(generators.len());
        let mut start = 0usize;
        while start < generators.len() {
            let mut end = start + 1;
            let mut total_width = generators[start].width();
            while end < generators.len() {
                let next_width = total_width.saturating_add(generators[end].width());
                if next_width > 65535
                    || next_width.saturating_mul(column_temp_bytes) > max_batch_temp_bytes
                {
                    break;
                }
                total_width = next_width;
                end += 1;
            }
            let slice = &generators[start..end];
            if slice.len() == 1 {
                out.push(self.generate_coset_lde(Arc::clone(&slice[0]), added_bits, shift));
            } else {
                let _span = tracing::info_span!(
                    "cuda/lde_generate_batch",
                    device = self.device_id,
                    count = slice.len(),
                    height,
                    total_width,
                    added_bits
                )
                .entered();
                for generator in slice {
                    assert_eq!(
                        generator.height(),
                        height,
                        "batched generated CUDA LDE requires uniform height"
                    );
                    assert!(
                        generator.width() > 0,
                        "batched generated CUDA LDE requires positive width"
                    );
                    Self::validate_dimensions(height, generator.width());
                    Self::validate_dimensions(extended_height, generator.width());
                }
                Self::validate_dimensions(extended_height, total_width);
                let plan = self.lde_plan(height, total_width, added_bits, shift);
                let mut contexts: Vec<Box<Generator>> = slice
                    .iter()
                    .map(|generator| Box::new(Arc::clone(generator)))
                    .collect();
                let context_ptrs: Vec<*mut c_void> = contexts
                    .iter_mut()
                    .map(|boxed| core::ptr::from_mut::<Generator>(boxed.as_mut()).cast())
                    .collect();
                let widths: Vec<usize> = slice.iter().map(|generator| generator.width()).collect();
                let mut handles: Vec<Option<NonNull<c_void>>> = vec![None; slice.len()];
                // SAFETY: each `context_ptrs[i]` points to `contexts[i]` which stays
                // pinned on the heap and live across the synchronous batch call, and
                // `Option<NonNull<c_void>>` has the exact layout of `*mut c_void`.
                // C++ sets `trace_destroy` only when the entire batch returns `0`,
                // so on error Rust drops `contexts` cleanly without double-free.
                let status = unsafe {
                    multi_stark_cuda_coset_lde_generate_batch(
                        self.device_id,
                        handles.as_mut_ptr().cast(),
                        context_ptrs.as_ptr(),
                        widths.as_ptr(),
                        slice.len(),
                        height,
                        added_bits,
                        plan.raw(),
                        write_generated_trace,
                        destroy_generated_trace,
                    )
                };
                check_cuda(status, "batched generated trace LDE");
                for context in contexts {
                    let _ = Box::into_raw(context);
                }
                for (handle, generator) in handles.into_iter().zip(slice.iter()) {
                    out.push(CudaLde::from_raw(
                        self.device_id,
                        handle.expect("null generated LDE"),
                        extended_height,
                        generator.width(),
                    ));
                }
            }
            start = end;
        }
        out
    }
}

unsafe extern "C" {
    fn multi_stark_cuda_coset_lde_generate(
        device: i32,
        output: *mut *mut c_void,
        height: usize,
        width: usize,
        added_bits: usize,
        plan: *const RawPlan,
        context: *mut c_void,
        writer: unsafe extern "C" fn(*mut c_void, i32, *mut u64, usize, usize) -> i32,
        destroy: unsafe extern "C" fn(*mut c_void),
    ) -> i32;
    fn multi_stark_cuda_coset_lde_generate_batch(
        device_id: i32,
        handles: *mut *mut c_void,
        contexts: *const *mut c_void,
        widths: *const usize,
        count: usize,
        height: usize,
        added_bits: usize,
        plan: *const RawPlan,
        writer: unsafe extern "C" fn(*mut c_void, i32, *mut u64, usize, usize) -> i32,
        destroy: unsafe extern "C" fn(*mut c_void),
    ) -> i32;
    fn multi_stark_cuda_lde_has_device_trace(handle: *const c_void) -> bool;
    fn multi_stark_cuda_lde_has_generator(handle: *const c_void) -> bool;
    fn multi_stark_cuda_lde_generator_context(handle: *const c_void) -> *mut c_void;
}

struct CudaLdeHandle {
    device_id: i32,
    handle: NonNull<c_void>,
}

impl CudaLdeHandle {
    #[inline]
    fn as_ptr(&self) -> *mut c_void {
        self.handle.as_ptr()
    }
}

unsafe impl Send for CudaLdeHandle {}
unsafe impl Sync for CudaLdeHandle {}

impl Drop for CudaLdeHandle {
    fn drop(&mut self) {
        // SAFETY: the Arc owns the handle and destroys it once when the last clone drops.
        unsafe {
            let _ = multi_stark_cuda_lde_destroy(self.device_id, self.handle.as_ptr());
        }
    }
}

/// Bit-reversed coset-LDE storage owned by a CUDA device allocation.
///
/// Cloning is O(1) via `Arc`, allowing identical preprocessed matrices (such as
/// identical tiled shard fixed tables) to share one device allocation.
#[doc(hidden)]
#[derive(Clone)]
pub struct CudaLde {
    device_id: i32,
    handle: Arc<CudaLdeHandle>,
    height: usize,
    width: usize,
}

unsafe impl Send for CudaLde {}
unsafe impl Sync for CudaLde {}

impl CudaLde {
    pub(crate) fn from_raw(
        device_id: i32,
        handle: NonNull<c_void>,
        height: usize,
        width: usize,
    ) -> Self {
        Self {
            device_id,
            handle: Arc::new(CudaLdeHandle { device_id, handle }),
            height,
            width,
        }
    }

    pub(crate) fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.handle, &other.handle)
    }

    pub(crate) fn is_shared(&self) -> bool {
        Arc::strong_count(&self.handle) > 1
    }

    /// Whether the original trace is still resident on the device.
    pub(crate) fn has_device_trace(&self) -> bool {
        unsafe { multi_stark_cuda_lde_has_device_trace(self.raw_handle()) }
    }

    pub(crate) fn has_generator(&self) -> bool {
        unsafe { multi_stark_cuda_lde_has_generator(self.raw_handle()) }
    }

    /// Frees what the trace generator, if any, caches on this device. The
    /// generator stays attached and keeps serving tiles from the host.
    pub(crate) fn release_generator_device(&self) {
        if let Some(generator) = self.generator() {
            generator.release_device(self.device_id);
        }
    }

    /// Device bytes regenerating this LDE's trace will allocate now: one write
    /// workspace plus the generator's releasable state when that state is not
    /// currently resident on the device. Zero while the trace is on the device
    /// or without a generator.
    pub(crate) fn regeneration_bytes(&self) -> usize {
        if self.has_device_trace() {
            return 0;
        }
        self.generator().map_or(0, |generator| {
            crate::witness::generator_regeneration_bytes(
                false,
                generator.device_state_resident(),
                generator.device_state_bytes(),
                generator.device_workspace_bytes(),
            )
        })
    }

    /// Whether the attached generator currently holds releasable device state.
    pub(crate) fn has_releasable_resident_generator(&self) -> bool {
        self.generator()
            .is_some_and(|g| g.device_state_bytes() > 0 && g.device_state_resident())
    }

    /// The generator this LDE's trace is regenerated from, if any.
    pub(crate) fn trace_generator(&self) -> Option<Generator> {
        self.generator().cloned()
    }

    fn generator(&self) -> Option<&Generator> {
        let context = unsafe { multi_stark_cuda_lde_generator_context(self.raw_handle()) };
        // SAFETY: the handle owns the boxed generator until it is destroyed,
        // and the box holds exactly the `Generator` the LDE was created with.
        (!context.is_null()).then(|| unsafe { &*context.cast::<Generator>() })
    }

    pub(crate) fn raw_handle(&self) -> *const c_void {
        self.handle.as_ptr()
    }

    /// # Safety
    ///
    /// The caller must serialize attachment changes with all CUDA operations
    /// that can read the attached trace.
    pub(crate) unsafe fn release_trace(&self) {
        let status =
            unsafe { multi_stark_cuda_lde_release_trace(self.device_id, self.handle.as_ptr()) };
        check_cuda(status, "resident trace release");
    }

    /// Detaches ownership of this LDE's 1× device trace buffer (if resident)
    /// without freeing or copying it.
    ///
    /// # Safety
    ///
    /// The caller must serialize this transition with all CUDA operations that
    /// can read the attached trace.
    pub(crate) unsafe fn take_device_trace(&self, trace_height: usize) -> Option<Device1xTrace> {
        let mut ptr: *mut u64 = core::ptr::null_mut();
        let status = unsafe {
            multi_stark_cuda_lde_take_trace(self.device_id, self.handle.as_ptr(), &mut ptr)
        };
        check_cuda(status, "resident trace detach");
        NonNull::new(ptr).map(|ptr| Device1xTrace {
            device_id: self.device_id,
            ptr,
            height: trace_height,
            width: self.width,
        })
    }

    /// Releases the device values after they have been materialized on the
    /// host. The handle remains valid for dimensions and eventual destruction.
    ///
    /// # Safety
    ///
    /// The caller must serialize this transition with every operation which
    /// can access the LDE or its attached trace.
    pub(crate) unsafe fn release_values(&self) {
        let status =
            unsafe { multi_stark_cuda_lde_release_values(self.device_id, self.handle.as_ptr()) };
        check_cuda(status, "resident LDE value release");
    }

    /// A handle without values for an LDE of `trace` with `added_bits`
    /// added bits, serving `trace` to kernels that read only the trace.
    ///
    /// # Safety
    ///
    /// `trace` must outlive the returned handle.
    pub(crate) unsafe fn trace_view(
        device_id: i32,
        trace: &RowMajorMatrix<Goldilocks>,
        added_bits: usize,
    ) -> Self {
        let lde_height = trace.height() << added_bits;
        let mut handle = core::ptr::null_mut();
        // SAFETY: `handle` is a valid output pointer.
        let status = unsafe {
            multi_stark_cuda_lde_create_trace_view(
                device_id,
                &mut handle,
                lde_height,
                trace.width(),
            )
        };
        check_cuda(status, "trace view creation");
        let view = Self::from_raw(
            device_id,
            NonNull::new(handle).expect("CUDA returned a null trace view"),
            lde_height,
            trace.width(),
        );
        // SAFETY: the caller keeps `trace` alive for the handle's lifetime.
        unsafe { view.attach_trace(trace) };
        view
    }

    /// # Safety
    ///
    /// `trace` must outlive this handle or an earlier `release_trace` call,
    /// and the caller must serialize attachment changes with CUDA trace use.
    pub(crate) unsafe fn attach_trace(&self, trace: &RowMajorMatrix<Goldilocks>) {
        assert_eq!(trace.width(), self.width);
        let status = unsafe {
            multi_stark_cuda_lde_attach_trace(
                self.device_id,
                self.handle.as_ptr(),
                trace.values.as_ptr().cast(),
                trace.height(),
                trace.width(),
            )
        };
        check_cuda(status, "resident trace attachment");
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fri_fold(
        &self,
        next: Option<&CudaReducedOpening>,
        betas: &[Goldilocks],
        log_arity: usize,
        beta_power: &[Goldilocks],
        g_inv: Goldilocks,
        ext_w: Goldilocks,
        ext_degree: usize,
    ) -> Self {
        let _span = tracing::info_span!("cuda/fri_fold").entered();
        assert!(ext_degree == 2 || ext_degree == 3);
        assert!(
            log_arity > 0 && log_arity < usize::BITS as usize,
            "invalid FRI log_arity {log_arity}"
        );
        assert!(
            self.height.is_power_of_two() && self.height >= (1usize << log_arity),
            "codeword height {} incompatible with log_arity {log_arity}",
            self.height
        );
        assert_eq!(self.width, ext_degree);
        assert_eq!(betas.len(), log_arity * ext_degree);
        assert_eq!(beta_power.len(), ext_degree);
        let mut handle = core::ptr::null_mut();
        let next_ptr = next.map_or(core::ptr::null(), |value| {
            assert_eq!(value.ext_degree, ext_degree);
            value.handle.as_ptr()
        });
        let status = match ext_degree {
            2 => unsafe {
                multi_stark_cuda_fri_fold_resident(
                    self.device_id,
                    &mut handle,
                    self.raw_handle(),
                    next_ptr,
                    betas.as_ptr().cast(),
                    log_arity,
                    raw_u64(beta_power[0]),
                    raw_u64(beta_power[1]),
                    raw_u64(g_inv),
                    raw_u64(ext_w),
                )
            },
            3 => unsafe {
                multi_stark_cuda_fri_fold_resident_ext3(
                    self.device_id,
                    &mut handle,
                    self.raw_handle(),
                    next_ptr,
                    betas.as_ptr().cast(),
                    log_arity,
                    raw_u64(beta_power[0]),
                    raw_u64(beta_power[1]),
                    raw_u64(beta_power[2]),
                    raw_u64(g_inv),
                )
            },
            _ => unreachable!(),
        };
        check_cuda(status, "resident CUDA FRI fold");
        Self::from_raw(
            self.device_id,
            NonNull::new(handle).expect("CUDA returned a null folded codeword"),
            self.height >> log_arity,
            ext_degree,
        )
    }
    /// Uploads an already bit-reversed LDE matrix into resident storage.
    #[must_use]
    pub(crate) fn from_row_major_matrix(
        device_id: i32,
        matrix: &RowMajorMatrix<Goldilocks>,
    ) -> Self {
        assert!(
            matrix.height().is_power_of_two(),
            "LDE height is not a power of two"
        );
        assert!(matrix.width() > 0, "LDE width is zero");
        let mut handle = core::ptr::null_mut();
        // SAFETY: the matrix is contiguous and remains live for the synchronous upload.
        let status = unsafe {
            multi_stark_cuda_lde_create_from_host(
                device_id,
                &mut handle,
                matrix.values.as_ptr().cast(),
                matrix.height(),
                matrix.width(),
            )
        };
        check_cuda(status, "resident LDE upload");
        Self::from_raw(
            device_id,
            NonNull::new(handle).expect("CUDA returned a null LDE handle"),
            matrix.height(),
            matrix.width(),
        )
    }

    #[must_use]
    pub(crate) const fn device_id(&self) -> i32 {
        self.device_id
    }

    #[must_use]
    pub(crate) const fn height(&self) -> usize {
        self.height
    }

    #[must_use]
    pub(crate) const fn width(&self) -> usize {
        self.width
    }

    /// Copies the bit-reversed committed storage to a host matrix when the
    /// matrix cannot remain resident, or for comparison with a CPU reference.
    #[must_use]
    pub(crate) fn to_row_major_matrix(&self) -> RowMajorMatrix<Goldilocks> {
        let len = self.height * self.width;
        let mut storage = crate::hugepage::alloc_hugepage_vec_with_capacity::<
            core::mem::MaybeUninit<Goldilocks>,
        >(len);
        // SAFETY: the CUDA copy below initializes every byte before the storage
        // is converted to `Vec<Goldilocks>`. On failure it remains a safely
        // droppable vector of `MaybeUninit` values.
        unsafe { storage.set_len(len) };
        // SAFETY: the output allocation matches the immutable resident LDE.
        let status = unsafe {
            multi_stark_cuda_lde_copy_to_host(
                self.device_id,
                self.handle.as_ptr(),
                storage.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "resident LDE host copy");
        let mut storage = core::mem::ManuallyDrop::new(storage);
        // SAFETY: the successful FFI call initialized all elements, Goldilocks
        // has the same layout inside `MaybeUninit`, and ownership moves exactly
        // once into the returned vector.
        let values = unsafe {
            Vec::from_raw_parts(
                storage.as_mut_ptr().cast::<Goldilocks>(),
                storage.len(),
                storage.capacity(),
            )
        };
        RowMajorMatrix::new(values, self.width)
    }

    /// Copies contiguous rows `[start_row .. start_row + num_rows)` from this
    /// resident LDE into `output` (`output.len() == num_rows * self.width`).
    pub(crate) fn copy_rows_to_host(&self, start_row: usize, num_rows: usize, output: &mut [u64]) {
        assert!(
            start_row.saturating_add(num_rows) <= self.height,
            "resident LDE row range {start_row}..{} exceeds height {}",
            start_row.saturating_add(num_rows),
            self.height
        );
        assert_eq!(
            output.len(),
            num_rows
                .checked_mul(self.width)
                .expect("resident LDE copy length overflow")
        );
        if output.is_empty() {
            return;
        }
        // SAFETY: `output` has exact element length `num_rows * self.width` and
        // remains live for this synchronous CUDA copy.
        let status = unsafe {
            multi_stark_cuda_lde_copy_rows_to_host(
                self.device_id,
                self.handle.as_ptr(),
                output.as_mut_ptr(),
                start_row,
                num_rows,
            )
        };
        check_cuda(status, "resident LDE chunked host copy");
    }

    /// Streams this resident LDE from GPU VRAM into a single [`SpillPanel`] in
    /// double-buffered 128 MiB chunks, overlapping GPU→host transfers with
    /// canonicalization and NVMe writes.
    pub(crate) fn spill_panel_to_pack(&self, pack: &mut SpillPackWriter) -> SpillPanel {
        const CUDA_SPILL_CHUNK_BYTES: usize = 128 << 20;
        let row_bytes = self
            .width
            .saturating_mul(size_of::<u64>())
            .max(size_of::<u64>());
        let chunk_rows = (CUDA_SPILL_CHUNK_BYTES / row_bytes).clamp(1, self.height.max(1));
        let width = self.width;
        let height = self.height;
        pack.append_streamed_panel(height, width, |sink| {
            let mut cur_buf = crate::hugepage::alloc_hugepage_zeroed_u64(chunk_rows * width);
            let mut next_buf = crate::hugepage::alloc_hugepage_zeroed_u64(chunk_rows * width);
            let first_rows = height.min(chunk_rows);
            if first_rows == 0 {
                return;
            }
            self.copy_rows_to_host(0, first_rows, &mut cur_buf[..first_rows * width]);
            let mut cur_rows = first_rows;
            let mut next_start = first_rows;
            while cur_rows > 0 {
                let cur_elems = cur_rows * width;
                let upcoming_rows = height.saturating_sub(next_start).min(chunk_rows);
                std::thread::scope(|s| {
                    let write_handle = s.spawn(|| {
                        let slice = &mut cur_buf[..cur_elems];
                        #[allow(clippy::needless_for_each)]
                        if cur_elems >= 4096 {
                            slice.par_iter_mut().for_each(|v| {
                                *v = Goldilocks::new(*v).as_canonical_u64();
                            });
                        } else {
                            for v in slice.iter_mut() {
                                *v = Goldilocks::new(*v).as_canonical_u64();
                            }
                        }
                        sink.write_canonical_u64s(slice);
                    });
                    if upcoming_rows > 0 {
                        self.copy_rows_to_host(
                            next_start,
                            upcoming_rows,
                            &mut next_buf[..upcoming_rows * width],
                        );
                    }
                    write_handle.join().expect("spill writer thread panicked");
                });
                core::mem::swap(&mut cur_buf, &mut next_buf);
                cur_rows = upcoming_rows;
                next_start = next_start.saturating_add(upcoming_rows);
            }
        })
    }

    /// Streams this resident LDE from GPU VRAM directly into `pack` in bounded
    /// 64 MiB chunks without allocating the full matrix in host RAM.
    pub(crate) fn spill_to_pack(&self, pack: &mut SpillPackWriter) -> SpilledMatrix {
        let panel = self.spill_panel_to_pack(pack);
        SpilledMatrix::from_panels(self.height, vec![panel])
    }

    /// Copies one sampled row from the resident bit-reversed LDE.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn row(&self, row: usize) -> Vec<Goldilocks> {
        assert!(row < self.height, "resident LDE row index out of bounds");
        let mut values = Goldilocks::zero_vec(self.width);
        // SAFETY: `row` is in bounds and the output has exactly `width`
        // elements, matching the contiguous device row.
        let status = unsafe {
            multi_stark_cuda_lde_copy_row(
                self.device_id,
                self.handle.as_ptr(),
                row,
                values.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "resident LDE row copy");
        values
    }

    /// Gathers sampled rows with one device kernel and one host transfer.
    #[must_use]
    pub(crate) fn rows(&self, rows: &[usize]) -> Vec<Vec<Goldilocks>> {
        assert!(!rows.is_empty(), "resident LDE row batch is empty");
        assert!(
            rows.iter().all(|&row| row < self.height),
            "resident LDE row index out of bounds"
        );
        let device_rows: Vec<u64> = rows
            .iter()
            .map(|&row| u64::try_from(row).expect("row index exceeds u64"))
            .collect();
        let mut values = Goldilocks::zero_vec(rows.len() * self.width);
        // SAFETY: all row indices are in bounds and `values` holds one full
        // output row for every requested index.
        let status = unsafe {
            multi_stark_cuda_lde_copy_rows(
                self.device_id,
                self.handle.as_ptr(),
                device_rows.as_ptr(),
                device_rows.len(),
                values.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "resident LDE row batch copy");
        values
            .chunks_exact(self.width)
            .map(<[Goldilocks]>::to_vec)
            .collect()
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct CudaConstraintNode {
    value: u64,
    a: u32,
    b: u32,
    op: u32,
    aux: u32,
    out: u32,
    _pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct CudaConstraintLookup {
    pub(crate) multiplicity: u32,
    pub(crate) arg_start: u32,
    pub(crate) arg_count: u32,
    pub(crate) emit_after: u32,
    pub(crate) output: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CudaQuotientRoot {
    node: u32,
    constraint: u32,
}

const QUOTIENT_LOOKUP_FIRST: u32 = 1 << 0;
const QUOTIENT_LOOKUP_LAST: u32 = 1 << 1;
const QUOTIENT_NO_SLOT: u32 = u32::MAX;

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CudaQuotientLookup {
    multiplicity: u32,
    arg_start: u32,
    arg_count: u32,
    emit_after: u32,
    group: u32,
    state_slot: u32,
    flags: u32,
}

const GLOBAL_QUOTIENT_TILE: usize = 128;
const GLOBAL_QUOTIENT_MIN_BLOCKS: usize = 256;
const GLOBAL_QUOTIENT_MAX_BLOCKS: usize = 512;
const GLOBAL_QUOTIENT_SCRATCH_TARGET_BYTES: usize = 256usize << 20;

struct EncodedQuotientPlan {
    nodes: Vec<CudaConstraintNode>,
    slot_count: usize,
    roots: Vec<CudaQuotientRoot>,
    lookups: Vec<CudaQuotientLookup>,
    args: Vec<u32>,
}

struct ScheduledQuotientSlots {
    node_slots: Vec<u32>,
    group_state_slots: Vec<u32>,
    slot_count: usize,
    open_groups: usize,
}

pub(crate) struct EncodedLookupGraph {
    pub(crate) nodes: Vec<CudaConstraintNode>,
    pub(crate) slot_count: usize,
    pub(crate) lookups: Vec<CudaConstraintLookup>,
    pub(crate) args: Vec<u32>,
}

const DEFAULT_QUOTIENT_REMAT_TARGET: usize = 192;
/// Maximum live-slot count that still fits in opt-in shared memory on modern
/// GPUs (`99 KiB / 28 threads / 8B + 16 reg slots = 468` for packed quotient;
/// `99 KiB / 32 threads / 8B = 396` for lookup graph). Rematerialization is
/// only accepted if it promotes a global-scratch circuit into shared memory
/// (or boosts occupancy within shared memory without excessive node bloat),
/// avoiding 3× instruction inflation on circuits that remain in global scratch.
const QUOTIENT_SMEM_SLOT_CEILING: usize = 450;
const LOOKUP_SMEM_SLOT_CEILING: usize = 384;
const PLAN_CACHE_MAX_ENTRIES: usize = 2048;

#[allow(clippy::too_many_arguments)]
fn remat_improves_plan(
    baseline_slots: usize,
    baseline_nodes: usize,
    best_slots: usize,
    best_nodes: usize,
    trial_slots: usize,
    trial_nodes: usize,
    target: usize,
    smem_ceiling: usize,
) -> bool {
    let smem_cap = smem_ceiling.max(target);
    // Never accept a rematerialized plan that still spills to global scratch:
    // duplicating nodes without leaving the global tier only adds instructions.
    if trial_slots > smem_cap {
        return false;
    }
    // If the baseline already fit in shared memory, only accept remat when it
    // reaches the higher-occupancy target without excessive instruction bloat
    // (or enters the 16-slot register-only tier).
    if baseline_slots <= smem_cap
        && (trial_slots > target
            || (trial_slots > 16 && trial_nodes > baseline_nodes.saturating_mul(3) / 2))
    {
        return false;
    }
    if best_slots > smem_cap {
        return true;
    }
    (trial_slots > target, trial_slots, trial_nodes) < (best_slots > target, best_slots, best_nodes)
}

/// Sweep order of `(max_tree_size, reuse_window)` pairs for rematerialization.
///
/// Tries leaf-only rematerialization (`max_tree_size == 1`) from the largest
/// reuse window down to zero first so wide rows retain L2 locality whenever
/// possible, and falls back to shallow arithmetic subtrees (`3`, then `7`
/// nodes) only if leaf-only rematerialization still exceeds the slot target.
const REMAT_CANDIDATES: &[(usize, usize)] =
    &[(1, 256), (1, 64), (1, 16), (1, 0), (3, 16), (3, 0), (7, 0)];

/// Target live-slot ceiling for quotient/lookup graph rematerialization.
///
/// Defaults to `None` (`off`) because on large-L2 GPUs (e.g. 96 MB L2
/// Blackwell), wide verifier/BLAKE3 circuits run faster in high-occupancy
/// L2-cached global scratch (`128–256` threads/block, `1×` nodes) than in
/// 1-warp/SM rematerialized shared memory (`tile = 32`, `~3×` nodes).
/// Set `MULTI_STARK_QUOTIENT_REMAT_TARGET=on` (uses `192`) or `<N>` to opt in
/// on smaller-L2 GPUs, or `off`/`0` to disable explicitly.
fn configured_remat_target() -> Option<usize> {
    match std::env::var("MULTI_STARK_QUOTIENT_REMAT_TARGET") {
        Ok(value) => {
            let trimmed = value.trim();
            if trimmed.is_empty()
                || trimmed.eq_ignore_ascii_case("off")
                || trimmed.eq_ignore_ascii_case("none")
                || trimmed == "0"
            {
                None
            } else if trimmed.eq_ignore_ascii_case("on") || trimmed.eq_ignore_ascii_case("auto") {
                Some(DEFAULT_QUOTIENT_REMAT_TARGET)
            } else {
                Some(trimmed.parse::<usize>().expect(
                    "MULTI_STARK_QUOTIENT_REMAT_TARGET must be a positive integer, 'on', or 'off'",
                ))
            }
        }
        Err(_) => None,
    }
}

struct RematBuilder<'a> {
    orig_nodes: &'a [Node<Goldilocks>],
    is_remat: &'a [bool],
    window: usize,
    nodes: Vec<Node<Goldilocks>>,
    pinned: Vec<Option<NodeId>>,
    last_emit: Vec<Option<NodeId>>,
}

impl RematBuilder<'_> {
    fn materialize(&mut self, orig: NodeId, batch_start: usize) -> NodeId {
        let idx = orig.index();
        if !self.is_remat[idx] {
            return self.pinned[idx].expect("non-remat node must be emitted before use");
        }
        if let Some(prev) = self.last_emit[idx] {
            let prev_idx = prev.index();
            if prev_idx >= batch_start
                || (self.window > 0 && self.nodes.len().saturating_sub(prev_idx) <= self.window)
            {
                return prev;
            }
        }
        let node = match self.orig_nodes[idx] {
            Node::Const(c) => Node::Const(c),
            Node::Var(col) => Node::Var(col),
            Node::Public(p) => Node::Public(p),
            Node::IsFirstRow => Node::IsFirstRow,
            Node::IsLastRow => Node::IsLastRow,
            Node::IsTransition => Node::IsTransition,
            Node::Neg(a) => {
                let na = self.materialize(a, batch_start);
                Node::Neg(na)
            }
            Node::Add(a, b) => {
                let na = self.materialize(a, batch_start);
                let nb = self.materialize(b, batch_start);
                Node::Add(na, nb)
            }
            Node::Sub(a, b) => {
                let na = self.materialize(a, batch_start);
                let nb = self.materialize(b, batch_start);
                Node::Sub(na, nb)
            }
            Node::Mul(a, b) => {
                let na = self.materialize(a, batch_start);
                let nb = self.materialize(b, batch_start);
                Node::Mul(na, nb)
            }
        };
        let id = NodeId(checked_u32(self.nodes.len(), "rematerialized node index"));
        self.nodes.push(node);
        self.last_emit[idx] = Some(id);
        id
    }
}

/// Rewrites `(orig_nodes, zeros, lookups)` into an equivalent graph whose
/// small subtrees (`tree_size <= max_tree_size`, with `1` = leaves only) are
/// rematerialized near their uses whenever their previous emission is older
/// than `window` nodes.
///
/// Preserves the exact order and indices of `zeros` and `lookups` (so root
/// constraint indices and `j / group_size` lookup groups are invariant) while
/// eliminating dead nodes and breaking cross-graph live ranges of interned
/// witness loads.
type RematGraphParts = (Vec<Node<Goldilocks>>, Vec<NodeId>, Vec<Lookup<NodeId>>);

fn rematerialize_graph(
    orig_nodes: &[Node<Goldilocks>],
    zeros: &[NodeId],
    lookups: &[Lookup<NodeId>],
    group_size: usize,
    window: usize,
    max_tree_size: usize,
) -> Option<RematGraphParts> {
    let n = orig_nodes.len();
    if n == 0 || max_tree_size == 0 {
        return None;
    }

    let mut reachable = vec![false; n];
    let mut pending: Vec<usize> = Vec::with_capacity(zeros.len() + lookups.len() * 4);
    pending.extend(zeros.iter().map(|id| id.index()));
    for lookup in lookups {
        pending.push(lookup.multiplicity.index());
        pending.extend(lookup.args.iter().map(|id| id.index()));
    }
    while let Some(idx) = pending.pop() {
        if idx >= n || reachable[idx] {
            continue;
        }
        reachable[idx] = true;
        match orig_nodes[idx] {
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                pending.push(a.index());
                pending.push(b.index());
            }
            Node::Neg(a) => pending.push(a.index()),
            _ => {}
        }
    }

    let mut tree_size = vec![1usize; n];
    let mut is_remat = vec![false; n];
    let mut any_reachable_remat = false;
    for (i, node) in orig_nodes.iter().enumerate() {
        let size = match *node {
            Node::Neg(a) => 1usize
                .saturating_add(tree_size[a.index()])
                .min(max_tree_size + 1),
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => 1usize
                .saturating_add(tree_size[a.index()])
                .saturating_add(tree_size[b.index()])
                .min(max_tree_size + 1),
            _ => 1,
        };
        tree_size[i] = size;
        let remat = size <= max_tree_size;
        is_remat[i] = remat;
        if reachable[i] && remat {
            any_reachable_remat = true;
        }
    }
    if !any_reachable_remat {
        return None;
    }

    let lookup_count = lookups.len();
    let gs = group_size.max(1);
    let groups = lookup_count.div_ceil(gs);
    let raw_anchor: Vec<Option<usize>> = lookups
        .iter()
        .map(|lookup| {
            core::iter::once(lookup.multiplicity.index())
                .chain(lookup.args.iter().map(|id| id.index()))
                .filter(|&idx| !is_remat[idx])
                .max()
        })
        .collect();
    let mut group_max_anchor = vec![None::<usize>; groups];
    for (j, &anchor) in raw_anchor.iter().enumerate() {
        if let Some(p) = anchor {
            let g = j / gs;
            group_max_anchor[g] = Some(group_max_anchor[g].map_or(p, |cur| cur.max(p)));
        }
    }

    let mut early_lookups = Vec::new();
    let mut anchored_lookups: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (j, &anchor) in raw_anchor.iter().enumerate() {
        let g = j / gs;
        if let Some(p) = anchor {
            anchored_lookups[p].push(j);
        } else if let Some(gp) = group_max_anchor[g] {
            anchored_lookups[gp].push(j);
        } else {
            early_lookups.push(j);
        }
    }
    for bucket in &mut anchored_lookups {
        if bucket.len() > 1 {
            bucket.sort_unstable_by_key(|&j| (j / gs, j));
        }
    }

    let mut builder = RematBuilder {
        orig_nodes,
        is_remat: &is_remat,
        window,
        nodes: Vec::with_capacity(n),
        pinned: vec![None; n],
        last_emit: vec![None; n],
    };
    let mut new_lookups: Vec<Option<Lookup<NodeId>>> = vec![None; lookup_count];

    for &j in &early_lookups {
        let batch_start = builder.nodes.len();
        let lookup = &lookups[j];
        let multiplicity = builder.materialize(lookup.multiplicity, batch_start);
        let args = lookup
            .args
            .iter()
            .map(|&arg| builder.materialize(arg, batch_start))
            .collect();
        new_lookups[j] = Some(Lookup { multiplicity, args });
    }

    for i in 0..n {
        if !reachable[i] || is_remat[i] {
            continue;
        }
        let batch_start = builder.nodes.len();
        let node = match orig_nodes[i] {
            Node::Neg(a) => {
                let na = builder.materialize(a, batch_start);
                Node::Neg(na)
            }
            Node::Add(a, b) => {
                let na = builder.materialize(a, batch_start);
                let nb = builder.materialize(b, batch_start);
                Node::Add(na, nb)
            }
            Node::Sub(a, b) => {
                let na = builder.materialize(a, batch_start);
                let nb = builder.materialize(b, batch_start);
                Node::Sub(na, nb)
            }
            Node::Mul(a, b) => {
                let na = builder.materialize(a, batch_start);
                let nb = builder.materialize(b, batch_start);
                Node::Mul(na, nb)
            }
            _ => unreachable!("leaves are always rematerializable when max_tree_size >= 1"),
        };
        let id = NodeId(checked_u32(
            builder.nodes.len(),
            "rematerialized node index",
        ));
        builder.nodes.push(node);
        builder.pinned[i] = Some(id);

        for &j in &anchored_lookups[i] {
            let batch_start = builder.nodes.len();
            let lookup = &lookups[j];
            let multiplicity = builder.materialize(lookup.multiplicity, batch_start);
            let args = lookup
                .args
                .iter()
                .map(|&arg| builder.materialize(arg, batch_start))
                .collect();
            new_lookups[j] = Some(Lookup { multiplicity, args });
        }
    }

    let mut new_zeros = Vec::with_capacity(zeros.len());
    for &root in zeros {
        let idx = root.index();
        let id = if !is_remat[idx] {
            builder.pinned[idx].expect("reachable non-remat root must be emitted")
        } else {
            let batch_start = builder.nodes.len();
            builder.materialize(root, batch_start)
        };
        new_zeros.push(id);
    }

    if builder.nodes.is_empty() {
        return None;
    }

    let lookups_out = new_lookups
        .into_iter()
        .map(|entry| entry.expect("every lookup must be emitted"))
        .collect();
    Some((builder.nodes, new_zeros, lookups_out))
}

fn hash_nodes_and_lookups(
    hasher: &mut blake3::Hasher,
    nodes: &[Node<Goldilocks>],
    zeros: &[NodeId],
    lookups: &[Lookup<NodeId>],
) {
    hasher.update(&u64::try_from(nodes.len()).unwrap_or(u64::MAX).to_le_bytes());
    for node in nodes {
        match *node {
            Node::Const(c) => {
                hasher.update(&[0u8]);
                hasher.update(&raw_u64(c).to_le_bytes());
            }
            Node::Var(col) => {
                let src = match col.source {
                    Source::Preprocessed => 0u8,
                    Source::Main => 1u8,
                    Source::Stage2 => 2u8,
                };
                let off = u8::from(matches!(col.offset, RowOffset::Next));
                hasher.update(&[1u8, src, off]);
                hasher.update(&col.index.to_le_bytes());
            }
            Node::Public(i) => {
                hasher.update(&[2u8]);
                hasher.update(&i.to_le_bytes());
            }
            Node::IsFirstRow => {
                hasher.update(&[3u8]);
            }
            Node::IsLastRow => {
                hasher.update(&[4u8]);
            }
            Node::IsTransition => {
                hasher.update(&[5u8]);
            }
            Node::Add(a, b) => {
                hasher.update(&[6u8]);
                hasher.update(&a.0.to_le_bytes());
                hasher.update(&b.0.to_le_bytes());
            }
            Node::Sub(a, b) => {
                hasher.update(&[7u8]);
                hasher.update(&a.0.to_le_bytes());
                hasher.update(&b.0.to_le_bytes());
            }
            Node::Mul(a, b) => {
                hasher.update(&[8u8]);
                hasher.update(&a.0.to_le_bytes());
                hasher.update(&b.0.to_le_bytes());
            }
            Node::Neg(a) => {
                hasher.update(&[9u8]);
                hasher.update(&a.0.to_le_bytes());
            }
        }
    }
    hasher.update(&u64::try_from(zeros.len()).unwrap_or(u64::MAX).to_le_bytes());
    for root in zeros {
        hasher.update(&root.0.to_le_bytes());
    }
    hasher.update(
        &u64::try_from(lookups.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    for lookup in lookups {
        hasher.update(&lookup.multiplicity.0.to_le_bytes());
        hasher.update(
            &u64::try_from(lookup.args.len())
                .unwrap_or(u64::MAX)
                .to_le_bytes(),
        );
        for arg in &lookup.args {
            hasher.update(&arg.0.to_le_bytes());
        }
    }
}

fn quotient_plan_cache()
-> &'static std::sync::Mutex<std::collections::HashMap<[u8; 32], Arc<EncodedQuotientPlan>>> {
    static CACHE: std::sync::OnceLock<
        std::sync::Mutex<std::collections::HashMap<[u8; 32], Arc<EncodedQuotientPlan>>>,
    > = std::sync::OnceLock::new();
    CACHE.get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()))
}

fn lookup_plan_cache()
-> &'static std::sync::Mutex<std::collections::HashMap<[u8; 32], Arc<EncodedLookupGraph>>> {
    static CACHE: std::sync::OnceLock<
        std::sync::Mutex<std::collections::HashMap<[u8; 32], Arc<EncodedLookupGraph>>>,
    > = std::sync::OnceLock::new();
    CACHE.get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()))
}

fn checked_u32(value: usize, what: &str) -> u32 {
    u32::try_from(value).unwrap_or_else(|_| panic!("{what} exceeds the CUDA ABI limit"))
}

fn encode_constraint_node_slice(nodes: &[Node<Goldilocks>]) -> Vec<CudaConstraintNode> {
    nodes
        .iter()
        .enumerate()
        .map(|(index, node)| {
            let mut out = CudaConstraintNode {
                value: 0,
                a: u32::MAX,
                b: u32::MAX,
                op: 0,
                aux: 0,
                out: checked_u32(index, "constraint node index"),
                _pad: 0,
            };
            match *node {
                Node::Const(value) => out.value = raw_u64(value),
                Node::Var(col) => {
                    out.op = 1;
                    out.a = col.index;
                    out.aux = match col.source {
                        Source::Preprocessed => 0,
                        Source::Main => 2,
                        Source::Stage2 => 4,
                    } + u32::from(matches!(col.offset, RowOffset::Next));
                }
                Node::Public(i) => {
                    out.op = 2;
                    out.a = i
                }
                Node::IsFirstRow => out.op = 3,
                Node::IsLastRow => out.op = 4,
                Node::IsTransition => out.op = 5,
                Node::Add(a, b) => {
                    out.op = 6;
                    out.a = a.0;
                    out.b = b.0
                }
                Node::Sub(a, b) => {
                    out.op = 7;
                    out.a = a.0;
                    out.b = b.0
                }
                Node::Mul(a, b) => {
                    out.op = 8;
                    out.a = a.0;
                    out.b = b.0
                }
                Node::Neg(a) => {
                    out.op = 9;
                    out.a = a.0
                }
            }
            out
        })
        .collect()
}

fn find_contiguous_free(in_use: &mut Vec<bool>, width: usize) -> usize {
    let mut run = 0usize;
    for (idx, &occupied) in in_use.iter().enumerate() {
        if !occupied {
            run += 1;
            if run == width {
                return idx + 1 - width;
            }
        } else {
            run = 0;
        }
    }
    let start = in_use.len() - run;
    in_use.resize(start + width, false);
    start
}

fn allocate_quotient_schedule(
    node_count: usize,
    lookups: &[Lookup<NodeId>],
    dag_used: &[bool],
    dag_last: &[usize],
    emit_after: &[usize],
    group_size: usize,
    ext_degree: usize,
) -> ScheduledQuotientSlots {
    let n = node_count;
    let mut used = dag_used.to_vec();
    let mut last = dag_last.to_vec();
    for (lookup, &emit) in lookups.iter().zip(emit_after) {
        for id in core::iter::once(lookup.multiplicity).chain(lookup.args.iter().copied()) {
            let idx = id.index();
            used[idx] = true;
            if emit > last[idx] {
                last[idx] = emit;
            }
        }
    }

    let lookup_count = lookups.len();
    let groups = lookup_count.div_ceil(group_size);
    let mut group_first = vec![usize::MAX; groups];
    let mut group_last = vec![0usize; groups];
    for (j, &emit) in emit_after.iter().enumerate() {
        let g = j / group_size;
        group_first[g] = group_first[g].min(emit);
        group_last[g] = group_last[g].max(emit);
    }
    let mut opens_at = vec![Vec::new(); n];
    let mut open_groups = 0usize;
    for g in 0..groups {
        if group_first[g] < group_last[g] {
            opens_at[group_first[g]].push(g);
            open_groups += 1;
        }
    }

    let state_width = 2 * ext_degree;
    let mut node_slots = vec![QUOTIENT_NO_SLOT; n];
    let mut group_state_slots = vec![QUOTIENT_NO_SLOT; groups];
    let mut in_use: Vec<bool> = Vec::new();
    let mut free_single: Vec<u32> = Vec::new();
    let mut retire: Vec<Vec<u32>> = vec![Vec::new(); n + 1];

    for i in 0..n {
        for slot in retire[i].drain(..) {
            debug_assert!(in_use[slot as usize]);
            in_use[slot as usize] = false;
            free_single.push(slot);
        }

        if used[i] {
            let slot = loop {
                let Some(s) = free_single.pop() else {
                    let s = checked_u32(in_use.len(), "quotient scratch slot");
                    in_use.push(true);
                    break s;
                };
                if !in_use[s as usize] {
                    in_use[s as usize] = true;
                    break s;
                }
            };
            node_slots[i] = slot;
            debug_assert!(last[i] >= i && last[i] < n);
            retire[last[i] + 1].push(slot);
        }

        for &g in &opens_at[i] {
            let base = find_contiguous_free(&mut in_use, state_width);
            for offset in 0..state_width {
                in_use[base + offset] = true;
                retire[group_last[g] + 1]
                    .push(checked_u32(base + offset, "quotient lookup state slot"));
            }
            group_state_slots[g] = checked_u32(base, "quotient lookup state slot");
        }
    }

    ScheduledQuotientSlots {
        node_slots,
        group_state_slots,
        slot_count: in_use.len().max(1),
        open_groups,
    }
}

fn encode_quotient_plan_direct(
    orig_nodes: &[Node<Goldilocks>],
    orig_zeros: &[NodeId],
    orig_lookups: &[Lookup<NodeId>],
    group_size: usize,
    ext_degree: usize,
) -> EncodedQuotientPlan {
    assert!(matches!(ext_degree, 2 | 3 | 5));
    assert!(group_size >= 1);
    let n = orig_nodes.len();
    if n == 0 {
        return EncodedQuotientPlan {
            nodes: Vec::new(),
            slot_count: 0,
            roots: Vec::new(),
            lookups: Vec::new(),
            args: Vec::new(),
        };
    }

    let mut roots: Vec<CudaQuotientRoot> = orig_zeros
        .iter()
        .enumerate()
        .map(|(constraint, root)| CudaQuotientRoot {
            node: checked_u32(root.index(), "quotient root node"),
            constraint: checked_u32(constraint, "quotient root constraint"),
        })
        .collect();
    roots.sort_unstable_by_key(|root| (root.node, root.constraint));

    let mut dag_used = vec![false; n];
    let mut dag_last = vec![0usize; n];
    for (i, node) in orig_nodes.iter().enumerate() {
        match *node {
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                dag_used[a.index()] = true;
                dag_used[b.index()] = true;
                dag_last[a.index()] = i;
                dag_last[b.index()] = i;
            }
            Node::Neg(a) => {
                dag_used[a.index()] = true;
                dag_last[a.index()] = i;
            }
            _ => {}
        }
    }

    let lookup_count = orig_lookups.len();
    let earliest: Vec<usize> = orig_lookups
        .iter()
        .map(|lookup| {
            core::iter::once(lookup.multiplicity.index())
                .chain(lookup.args.iter().map(|id| id.index()))
                .max()
                .expect("lookup has a multiplicity")
        })
        .collect();
    let groups = lookup_count.div_ceil(group_size);
    let mut group_first_earliest = vec![usize::MAX; groups];
    let mut group_last_earliest = vec![0usize; groups];
    for (j, &e) in earliest.iter().enumerate() {
        let g = j / group_size;
        group_first_earliest[g] = group_first_earliest[g].min(e);
        group_last_earliest[g] = group_last_earliest[g].max(e);
    }

    // Candidate A: group-atomic emission (0 group-state slots).
    let emit_atomic: Vec<usize> = (0..lookup_count)
        .map(|j| group_last_earliest[j / group_size])
        .collect();
    let mut best_emit = emit_atomic;
    let mut best = allocate_quotient_schedule(
        n,
        orig_lookups,
        &dag_used,
        &dag_last,
        &best_emit,
        group_size,
        ext_degree,
    );

    let has_split_group = group_size > 1
        && group_first_earliest
            .iter()
            .zip(&group_last_earliest)
            .any(|(&first, &last)| first < last);
    if has_split_group {
        // Candidate B: sequential-group delayed-open streaming (at most 1 group open at a time).
        let mut group_order: Vec<usize> = (0..groups).collect();
        group_order.sort_unstable_by_key(|&g| (group_last_earliest[g], g));
        let mut emit_seq = vec![0usize; lookup_count];
        let mut prev_last: Option<usize> = None;
        for &g in &group_order {
            let begin = g * group_size;
            let end = (begin + group_size).min(lookup_count);
            let open =
                prev_last.map_or(0, |prev| prev.saturating_add(1).min(group_last_earliest[g]));
            for (slot, &e) in emit_seq[begin..end].iter_mut().zip(&earliest[begin..end]) {
                *slot = e.max(open);
            }
            prev_last = Some(group_last_earliest[g]);
        }
        if emit_seq != best_emit {
            let trial = allocate_quotient_schedule(
                n,
                orig_lookups,
                &dag_used,
                &dag_last,
                &emit_seq,
                group_size,
                ext_degree,
            );
            if (trial.slot_count, trial.open_groups) < (best.slot_count, best.open_groups) {
                best = trial;
                best_emit = emit_seq.clone();
            }
        }

        // Candidate C: immediate per-lookup streaming at `earliest[j]`.
        if earliest != best_emit && earliest != emit_seq {
            let trial = allocate_quotient_schedule(
                n,
                orig_lookups,
                &dag_used,
                &dag_last,
                &earliest,
                group_size,
                ext_degree,
            );
            if (trial.slot_count, trial.open_groups) < (best.slot_count, best.open_groups) {
                best = trial;
                best_emit = earliest;
            }
        }
    }

    let mut nodes = encode_constraint_node_slice(orig_nodes);
    for (i, (encoded, node)) in nodes.iter_mut().zip(orig_nodes).enumerate() {
        encoded.out = best.node_slots[i];
        match *node {
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                encoded.a = best.node_slots[a.index()];
                encoded.b = best.node_slots[b.index()];
                debug_assert_ne!(encoded.a, QUOTIENT_NO_SLOT);
                debug_assert_ne!(encoded.b, QUOTIENT_NO_SLOT);
            }
            Node::Neg(a) => {
                encoded.a = best.node_slots[a.index()];
                debug_assert_ne!(encoded.a, QUOTIENT_NO_SLOT);
            }
            _ => {}
        }
    }

    let mut lookup_order: Vec<usize> = (0..lookup_count).collect();
    lookup_order.sort_unstable_by_key(|&j| (best_emit[j], j / group_size, j));
    let mut group_first_pos = vec![usize::MAX; groups];
    let mut group_last_pos = vec![0usize; groups];
    for (pos, &j) in lookup_order.iter().enumerate() {
        let g = j / group_size;
        if group_first_pos[g] == usize::MAX {
            group_first_pos[g] = pos;
        }
        group_last_pos[g] = pos;
    }

    let mut args = Vec::new();
    let lookups: Vec<CudaQuotientLookup> = lookup_order
        .iter()
        .enumerate()
        .map(|(pos, &j)| {
            let lookup = &orig_lookups[j];
            let g = j / group_size;
            let arg_start = checked_u32(args.len(), "lookup argument offset");
            for arg in &lookup.args {
                let slot = best.node_slots[arg.index()];
                debug_assert_ne!(slot, QUOTIENT_NO_SLOT);
                args.push(slot);
            }
            let multiplicity = best.node_slots[lookup.multiplicity.index()];
            debug_assert_ne!(multiplicity, QUOTIENT_NO_SLOT);
            let mut flags = 0u32;
            if pos == group_first_pos[g] {
                flags |= QUOTIENT_LOOKUP_FIRST;
            }
            if pos == group_last_pos[g] {
                flags |= QUOTIENT_LOOKUP_LAST;
            }
            CudaQuotientLookup {
                multiplicity,
                arg_start,
                arg_count: checked_u32(lookup.args.len(), "lookup argument count"),
                emit_after: checked_u32(best_emit[j], "quotient lookup emission index"),
                group: checked_u32(g, "quotient lookup group"),
                state_slot: best.group_state_slots[g],
                flags,
            }
        })
        .collect();

    EncodedQuotientPlan {
        nodes,
        slot_count: best.slot_count,
        roots,
        lookups,
        args,
    }
}

fn encode_quotient_plan_with_target(
    graph: &ConstraintGraph<Goldilocks>,
    group_size: usize,
    ext_degree: usize,
    remat_target: Option<usize>,
) -> Arc<EncodedQuotientPlan> {
    assert!(matches!(ext_degree, 2 | 3 | 5));
    assert!(group_size >= 1);
    if graph.nodes.is_empty() {
        return Arc::new(EncodedQuotientPlan {
            nodes: Vec::new(),
            slot_count: 0,
            roots: Vec::new(),
            lookups: Vec::new(),
            args: Vec::new(),
        });
    }

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"multi-stark-quotient-plan-v1");
    hasher.update(&u64::try_from(group_size).unwrap_or(u64::MAX).to_le_bytes());
    hasher.update(&u64::try_from(ext_degree).unwrap_or(u64::MAX).to_le_bytes());
    hasher.update(
        &remat_target
            .map_or(u64::MAX, |t| u64::try_from(t).unwrap_or(u64::MAX))
            .to_le_bytes(),
    );
    hash_nodes_and_lookups(&mut hasher, &graph.nodes, &graph.zeros, &graph.lookups);
    let key: [u8; 32] = hasher.finalize().into();

    {
        let cache = quotient_plan_cache()
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(cached) = cache.get(&key) {
            return Arc::clone(cached);
        }
    }

    let mut best = encode_quotient_plan_direct(
        &graph.nodes,
        &graph.zeros,
        &graph.lookups,
        group_size,
        ext_degree,
    );
    let baseline_slots = best.slot_count;
    let baseline_nodes = best.nodes.len();
    if let Some(target) = remat_target
        && best.slot_count > target
    {
        for &(max_tree_size, window) in REMAT_CANDIDATES {
            let Some((remat_nodes, remat_zeros, remat_lookups)) = rematerialize_graph(
                &graph.nodes,
                &graph.zeros,
                &graph.lookups,
                group_size,
                window,
                max_tree_size,
            ) else {
                continue;
            };
            let trial = encode_quotient_plan_direct(
                &remat_nodes,
                &remat_zeros,
                &remat_lookups,
                group_size,
                ext_degree,
            );
            if remat_improves_plan(
                baseline_slots,
                baseline_nodes,
                best.slot_count,
                best.nodes.len(),
                trial.slot_count,
                trial.nodes.len(),
                target,
                QUOTIENT_SMEM_SLOT_CEILING,
            ) {
                best = trial;
            }
            if best.slot_count <= target {
                break;
            }
        }
    }

    let plan = Arc::new(best);
    let mut cache = quotient_plan_cache()
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if cache.len() >= PLAN_CACHE_MAX_ENTRIES {
        cache.clear();
    }
    cache.insert(key, Arc::clone(&plan));
    plan
}

fn encode_quotient_plan(
    graph: &ConstraintGraph<Goldilocks>,
    group_size: usize,
    ext_degree: usize,
) -> Arc<EncodedQuotientPlan> {
    encode_quotient_plan_with_target(graph, group_size, ext_degree, configured_remat_target())
}

fn quotient_global_block_cap(slot_count: usize) -> usize {
    if slot_count == 0 {
        return GLOBAL_QUOTIENT_MIN_BLOCKS;
    }
    let per_block = slot_count
        .saturating_mul(GLOBAL_QUOTIENT_TILE)
        .saturating_mul(size_of::<Goldilocks>());
    (GLOBAL_QUOTIENT_SCRATCH_TARGET_BYTES / per_block.max(1))
        .clamp(GLOBAL_QUOTIENT_MIN_BLOCKS, GLOBAL_QUOTIENT_MAX_BLOCKS)
}

/// Whether the device quotient evaluators accept `graph`.
///
/// The kernels size their slot scratch from the encoded node table and
/// reject an empty one, so a circuit with neither constraints nor lookups
/// has no device evaluation. Its quotient consists of the implicit
/// accumulator constraints alone, which the portable evaluator produces
/// without a node table.
pub(crate) fn quotient_graph_supported(graph: &ConstraintGraph<Goldilocks>) -> bool {
    !graph.nodes.is_empty()
}

/// Conservative device-memory requirement for one fused quotient job.
///
/// The graph evaluator streams zero roots and lookup groups on the fly and
/// reuses slots as soon as their final consumer has run, so `graph.nodes.len()`
/// can be orders of magnitude larger than the live device scratch. Keep this
/// estimate beside the encoder so admission and the kernel use the same
/// liveness calculation. The scratch term assumes the global-memory path;
/// devices able to fit the slots in shared memory need less than this bound.
#[allow(clippy::too_many_arguments)]
pub(crate) fn quotient_lde_memory_upper_bound(
    graph: &ConstraintGraph<Goldilocks>,
    public_count: usize,
    constraint_count: usize,
    quotient_size: usize,
    quotient_degree: usize,
    log_blowup: usize,
    ext_degree: usize,
    group_size: usize,
) -> (usize, usize) {
    assert!(ext_degree == 2 || ext_degree == 3 || ext_degree == 5);
    let plan = encode_quotient_plan(graph, group_size.max(1), ext_degree);
    let slot_count = plan.slot_count;
    let align8 = |bytes: usize| bytes.saturating_add(7) & !7;
    let allocation_bytes = [
        plan.nodes
            .len()
            .saturating_mul(size_of::<CudaConstraintNode>()),
        plan.roots
            .len()
            .saturating_mul(size_of::<CudaQuotientRoot>()),
        plan.lookups
            .len()
            .saturating_mul(size_of::<CudaQuotientLookup>()),
        plan.args.len().saturating_mul(size_of::<u32>()),
        public_count.saturating_mul(size_of::<Goldilocks>()),
        4usize
            .saturating_mul(quotient_size)
            .saturating_mul(size_of::<Goldilocks>()),
        ext_degree
            .saturating_mul(constraint_count)
            .saturating_mul(size_of::<Goldilocks>()),
        ext_degree.saturating_mul(size_of::<Goldilocks>()),
        ext_degree
            .saturating_mul(quotient_size)
            .saturating_mul(size_of::<Goldilocks>()),
    ]
    .into_iter()
    .map(align8)
    .sum::<usize>();
    let global_block_cap = if slot_count
        .saturating_mul(28)
        .saturating_mul(size_of::<Goldilocks>())
        <= 48 * 1024
    {
        GLOBAL_QUOTIENT_MIN_BLOCKS
    } else {
        quotient_global_block_cap(slot_count)
    };
    let global_blocks = quotient_size
        .div_ceil(GLOBAL_QUOTIENT_TILE)
        .min(global_block_cap);
    let raw_scratch_bytes = global_blocks
        .saturating_mul(slot_count)
        .saturating_mul(GLOBAL_QUOTIENT_TILE)
        .saturating_mul(size_of::<Goldilocks>());
    // Circuits with >64 live slots can promote out of low-occupancy SMEM into
    // L2-sized global scratch up to `GLOBAL_QUOTIENT_SCRATCH_TARGET_BYTES`.
    let scratch_bytes = if slot_count > 64 {
        raw_scratch_bytes.max(
            GLOBAL_QUOTIENT_SCRATCH_TARGET_BYTES.min(
                quotient_size
                    .saturating_mul(slot_count)
                    .saturating_mul(size_of::<Goldilocks>()),
            ),
        )
    } else {
        raw_scratch_bytes
    };
    let trace_height = quotient_size / quotient_degree;
    let lde_height = trace_height
        .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
        .unwrap_or(usize::MAX);
    let output_bytes = lde_height
        .saturating_mul(ext_degree)
        .saturating_mul(quotient_degree)
        .saturating_mul(size_of::<Goldilocks>());
    (output_bytes, allocation_bytes.saturating_add(scratch_bytes))
}

fn encode_lookup_nodes_direct(
    prefix_nodes: &[Node<Goldilocks>],
    orig_lookups: &[Lookup<NodeId>],
) -> Option<EncodedLookupGraph> {
    let n = prefix_nodes.len();
    if n == 0 || orig_lookups.is_empty() {
        return None;
    }
    let mut reachable = vec![false; n];
    let mut pending: Vec<usize> = orig_lookups
        .iter()
        .flat_map(|lookup| {
            core::iter::once(lookup.multiplicity.index())
                .chain(lookup.args.iter().map(|id| id.index()))
        })
        .collect();
    while let Some(index) = pending.pop() {
        if index >= n || reachable[index] {
            continue;
        }
        reachable[index] = true;
        match prefix_nodes[index] {
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                pending.push(a.index());
                pending.push(b.index());
            }
            Node::Neg(a) => pending.push(a.index()),
            _ => {}
        }
    }
    let order: Vec<_> = reachable
        .iter()
        .enumerate()
        .filter_map(|(index, &used)| used.then_some(index))
        .collect();
    let mut compact = vec![usize::MAX; n];
    for (position, &index) in order.iter().enumerate() {
        compact[index] = position;
    }
    let node_count = order.len();
    // Lookup witness expressions are base-trace expressions. Public values
    // are the logUp challenges sampled only after stage 1, and stage 2 does
    // not exist yet, so neither can legally occur in this prefix.
    if order.iter().map(|&index| &prefix_nodes[index]).any(|node| {
        matches!(node, Node::Public(_))
            || matches!(node, Node::Var(col) if col.source == Source::Stage2)
    }) {
        return None;
    }
    let mut last: Vec<usize> = (0..node_count).collect();
    for (position, &index) in order.iter().enumerate() {
        let node = &prefix_nodes[index];
        match *node {
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                last[compact[a.index()]] = last[compact[a.index()]].max(position);
                last[compact[b.index()]] = last[compact[b.index()]].max(position);
            }
            Node::Neg(a) => last[compact[a.index()]] = last[compact[a.index()]].max(position),
            _ => {}
        }
    }
    let emit_after = orig_lookups
        .iter()
        .map(|lookup| {
            core::iter::once(&lookup.multiplicity)
                .chain(lookup.args.iter())
                .map(|id| compact[id.index()])
                .max()
                .expect("lookup has a multiplicity")
        })
        .collect::<Vec<_>>();
    for (lookup, &emit) in orig_lookups.iter().zip(&emit_after) {
        for id in core::iter::once(&lookup.multiplicity).chain(lookup.args.iter()) {
            last[compact[id.index()]] = last[compact[id.index()]].max(emit);
        }
    }
    let mut slots = vec![0u32; node_count];
    let mut free = Vec::new();
    let mut retire = vec![Vec::new(); node_count + 1];
    let mut slot_count = 0u32;
    for i in 0..node_count {
        free.append(&mut retire[i]);
        let slot = free.pop().unwrap_or_else(|| {
            let result = slot_count;
            slot_count += 1;
            result
        });
        slots[i] = slot;
        if last[i] < node_count {
            retire[last[i] + 1].push(slot);
        }
    }
    let encoded_all = encode_constraint_node_slice(prefix_nodes);
    let mut nodes: Vec<_> = order.iter().map(|&index| encoded_all[index]).collect();
    for (position, (&index, encoded)) in order.iter().zip(&mut nodes).enumerate() {
        let node = &prefix_nodes[index];
        encoded.out = slots[position];
        match *node {
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                encoded.a = slots[compact[a.index()]];
                encoded.b = slots[compact[b.index()]];
            }
            Node::Neg(a) => encoded.a = slots[compact[a.index()]],
            _ => {}
        }
    }
    let mut args = Vec::new();
    let mut lookups = orig_lookups
        .iter()
        .zip(emit_after)
        .enumerate()
        .map(|(output, (lookup, emit_after))| {
            let arg_start = checked_u32(args.len(), "lookup argument offset");
            args.extend(lookup.args.iter().map(|id| slots[compact[id.index()]]));
            CudaConstraintLookup {
                multiplicity: slots[compact[lookup.multiplicity.index()]],
                arg_start,
                arg_count: checked_u32(lookup.args.len(), "lookup argument count"),
                emit_after: checked_u32(emit_after, "lookup emission index"),
                output: checked_u32(output, "lookup output index"),
            }
        })
        .collect::<Vec<_>>();
    lookups.sort_unstable_by_key(|lookup| lookup.emit_after);
    Some(EncodedLookupGraph {
        nodes,
        slot_count: slot_count as usize,
        lookups,
        args,
    })
}

fn encode_lookup_nodes_with_target(
    graph: &ConstraintGraph<Goldilocks>,
    remat_target: Option<usize>,
) -> Option<Arc<EncodedLookupGraph>> {
    let n = graph.lookup_prefix_len;
    if n == 0 || graph.lookups.is_empty() {
        return None;
    }
    let prefix = &graph.nodes[..n];

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"multi-stark-lookup-plan-v1");
    hasher.update(
        &remat_target
            .map_or(u64::MAX, |t| u64::try_from(t).unwrap_or(u64::MAX))
            .to_le_bytes(),
    );
    hash_nodes_and_lookups(&mut hasher, prefix, &[], &graph.lookups);
    let key: [u8; 32] = hasher.finalize().into();

    {
        let cache = lookup_plan_cache()
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(cached) = cache.get(&key) {
            return Some(Arc::clone(cached));
        }
    }

    let mut best = encode_lookup_nodes_direct(prefix, &graph.lookups)?;
    let baseline_slots = best.slot_count;
    let baseline_nodes = best.nodes.len();
    if let Some(target) = remat_target
        && best.slot_count > target
    {
        for &(max_tree_size, window) in REMAT_CANDIDATES {
            let Some((remat_nodes, _, remat_lookups)) =
                rematerialize_graph(prefix, &[], &graph.lookups, 1, window, max_tree_size)
            else {
                continue;
            };
            let Some(trial) = encode_lookup_nodes_direct(&remat_nodes, &remat_lookups) else {
                continue;
            };
            if remat_improves_plan(
                baseline_slots,
                baseline_nodes,
                best.slot_count,
                best.nodes.len(),
                trial.slot_count,
                trial.nodes.len(),
                target,
                LOOKUP_SMEM_SLOT_CEILING,
            ) {
                best = trial;
            }
            if best.slot_count <= target {
                break;
            }
        }
    }

    let encoded = Arc::new(best);
    let mut cache = lookup_plan_cache()
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if cache.len() >= PLAN_CACHE_MAX_ENTRIES {
        cache.clear();
    }
    cache.insert(key, Arc::clone(&encoded));
    Some(encoded)
}

pub(crate) fn encode_lookup_nodes(
    graph: &ConstraintGraph<Goldilocks>,
) -> Option<Arc<EncodedLookupGraph>> {
    encode_lookup_nodes_with_target(graph, configured_remat_target())
}

/// Conservative device-memory requirement for one graph-based lookup job.
///
/// Keep this calculation beside [`encode_lookup_nodes`]: the CUDA entry point
/// evaluates lookup expressions directly from the retained trace in bounded
/// row chunks. In particular, it never materializes the full concrete lookup
/// argument matrix used by the host fallback.
pub(crate) fn lookup_graph_lde_memory_upper_bound(
    graph: &ConstraintGraph<Goldilocks>,
    height: usize,
    main_width: usize,
    preprocessed_width: usize,
    group_size: usize,
    log_blowup: usize,
    ext_degree: usize,
) -> Option<(usize, usize)> {
    assert!(ext_degree == 2 || ext_degree == 3 || ext_degree == 5);
    let encoded = encode_lookup_nodes(graph)?;
    let slot_count = encoded.slot_count;
    let lookup_count = encoded.lookups.len();
    let groups = lookup_count.div_ceil(group_size.max(1));
    let extended_height = height
        .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
        .unwrap_or(usize::MAX);
    let output_bytes = extended_height
        .saturating_mul(groups)
        .saturating_mul(ext_degree * size_of::<Goldilocks>());

    const LOOKUP_ROWS_PER_CHUNK: usize = 1 << 16;
    let chunk_rows = height.min(LOOKUP_ROWS_PER_CHUNK);
    let message_count = chunk_rows.saturating_mul(lookup_count);
    let align8 = |bytes: usize| bytes.saturating_add(7) & !7;
    let metadata_bytes = [
        encoded
            .nodes
            .len()
            .saturating_mul(size_of::<CudaConstraintNode>()),
        encoded
            .lookups
            .len()
            .saturating_mul(size_of::<CudaConstraintLookup>()),
        encoded.args.len().saturating_mul(size_of::<u32>()),
    ]
    .into_iter()
    .map(align8)
    .sum::<usize>();
    // Per message: adjugate (ext_degree words), norm, inverse norm, multiplicity.
    let message_bytes = message_count.saturating_mul((ext_degree + 3) * size_of::<Goldilocks>());
    let delta_bytes = height
        .saturating_mul(groups)
        .saturating_mul(ext_degree * size_of::<Goldilocks>());
    let shared_tile = (48 * 1024) / slot_count.saturating_mul(size_of::<Goldilocks>()).max(1);
    let scratch_bytes = if shared_tile < 32 {
        chunk_rows
            .div_ceil(128)
            .min(256)
            .saturating_mul(slot_count)
            .saturating_mul(128 * size_of::<Goldilocks>())
    } else {
        0
    };
    // Some commitment policies retain the original preprocessed and stage-1
    // traces only in host memory. Charge one bounded staging chunk for each
    // even when the LDE still owns a device trace, keeping admission safe
    // across both representations.
    let trace_chunk_bytes = chunk_rows
        .saturating_add(1)
        .saturating_mul(main_width.saturating_add(preprocessed_width))
        .saturating_mul(size_of::<Goldilocks>());
    Some((
        output_bytes,
        metadata_bytes
            .saturating_add(message_bytes)
            .saturating_add(delta_bytes)
            .saturating_add(scratch_bytes)
            .saturating_add(trace_chunk_bytes),
    ))
}

/// Evaluates the compiled base-field constraint roots directly against
/// resident trace LDEs. This is the protocol-independent core used by the
/// CUDA quotient path; selectors and public values remain caller supplied.
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn constraint_graph_roots(
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<&CudaLde>,
    main: &CudaLde,
    stage2: &CudaLde,
    publics: &[Goldilocks],
    selectors: &[Goldilocks],
    quotient_size: usize,
    next_step: usize,
) -> RowMajorMatrix<Goldilocks> {
    assert_eq!(selectors.len(), 3 * quotient_size);
    assert!(next_step <= quotient_size);
    let nodes = encode_constraint_node_slice(&graph.nodes);
    let roots: Vec<u32> = graph.zeros.iter().map(|root| root.0).collect();
    let mut output =
        crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(quotient_size * roots.len());
    let status = unsafe {
        multi_stark_cuda_constraint_graph(
            main.device_id,
            output.as_mut_ptr().cast(),
            nodes.as_ptr().cast(),
            nodes.len(),
            roots.as_ptr().cast(),
            roots.len(),
            preprocessed.map_or(core::ptr::null(), CudaLde::raw_handle),
            main.raw_handle(),
            stage2.raw_handle(),
            publics.as_ptr().cast(),
            publics.len(),
            selectors.as_ptr().cast(),
            quotient_size,
            next_step,
        )
    };
    check_cuda(status, "constraint graph evaluation");
    RowMajorMatrix::new(output, roots.len())
}

/// Compact description of the four Lagrange-selector columns used on a
/// two-adic quotient coset. CUDA expands these geometric sequences directly
/// into device memory instead of receiving four full host vectors.
#[derive(Clone, Copy)]
pub(crate) struct CudaCosetSelectors {
    pub(crate) coset_shift: Goldilocks,
    pub(crate) coset_generator: Goldilocks,
    pub(crate) trace_last: Goldilocks,
    pub(crate) vanishing_start: Goldilocks,
    pub(crate) vanishing_step: Goldilocks,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn quotient_values_resident(
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<&CudaLde>,
    main: &CudaLde,
    stage2: &CudaLde,
    publics: &[Goldilocks],
    selectors: CudaCosetSelectors,
    alpha: &[Goldilocks],
    delta: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    quotient_size: usize,
    next_step: usize,
    group_size: usize,
) -> RowMajorMatrix<Goldilocks> {
    assert!(
        quotient_graph_supported(graph),
        "the CUDA quotient evaluator needs a constraint graph with at least one node"
    );
    assert!(ext_degree == 2 || ext_degree == 3);
    assert!((1..=8).contains(&group_size));
    assert!(publics.len() >= 2 * ext_degree);
    assert_eq!(delta.len(), ext_degree);
    assert!(next_step.is_power_of_two());
    assert!(next_step <= quotient_size);
    let plan = encode_quotient_plan(graph, group_size, ext_degree);
    let constraint_count = alpha.len() / ext_degree;
    let expected_constraints = plan.roots.len()
        + if plan.lookups.is_empty() {
            ext_degree
        } else {
            ext_degree * plan.lookups.len().div_ceil(group_size)
        };
    assert_eq!(alpha.len(), ext_degree * expected_constraints);
    let mut output =
        crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(ext_degree * quotient_size);
    let preprocessed_ptr = preprocessed.map_or(core::ptr::null(), CudaLde::raw_handle);
    let status = match ext_degree {
        2 => unsafe {
            multi_stark_cuda_quotient_values(
                main.device_id,
                output.as_mut_ptr().cast(),
                plan.nodes.as_ptr().cast(),
                plan.nodes.len(),
                plan.slot_count,
                plan.roots.as_ptr().cast(),
                plan.roots.len(),
                plan.lookups.as_ptr().cast(),
                plan.lookups.len(),
                plan.args.as_ptr(),
                plan.args.len(),
                group_size,
                preprocessed_ptr,
                main.raw_handle(),
                stage2.raw_handle(),
                publics.as_ptr().cast(),
                publics.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                alpha.as_ptr().cast(),
                constraint_count,
                delta.as_ptr().cast(),
                raw_u64(ext_w),
                quotient_size,
                next_step,
            )
        },
        3 => unsafe {
            multi_stark_cuda_quotient_values_ext3(
                main.device_id,
                output.as_mut_ptr().cast(),
                plan.nodes.as_ptr().cast(),
                plan.nodes.len(),
                plan.slot_count,
                plan.roots.as_ptr().cast(),
                plan.roots.len(),
                plan.lookups.as_ptr().cast(),
                plan.lookups.len(),
                plan.args.as_ptr(),
                plan.args.len(),
                group_size,
                preprocessed_ptr,
                main.raw_handle(),
                stage2.raw_handle(),
                publics.as_ptr().cast(),
                publics.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                alpha.as_ptr().cast(),
                constraint_count,
                delta.as_ptr().cast(),
                quotient_size,
                next_step,
            )
        },
        _ => unreachable!(),
    };
    check_cuda(status, "resident quotient evaluation");
    RowMajorMatrix::new(output, ext_degree)
}

/// Evaluate a quotient and carry it through coefficient slicing and the
/// committed low-degree extension without materializing an intermediate host
/// matrix.  The returned storage has exactly the bit-reversed layout expected
/// by `Pcs::commit_ldes`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn quotient_lde_mixed(
    dft: &CudaDft,
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<mmcs::CudaMatrixSource<'_>>,
    main: mmcs::CudaMatrixSource<'_>,
    stage2: mmcs::CudaMatrixSource<'_>,
    publics: &[Goldilocks],
    selectors: CudaCosetSelectors,
    alpha: &[Goldilocks],
    delta: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    quotient_size: usize,
    next_step: usize,
    group_size: usize,
    quotient_degree: usize,
    log_blowup: usize,
) -> CudaLde {
    let _span = tracing::info_span!(
        "cuda/quotient_lde",
        device = dft.device_id,
        quotient_size,
        quotient_degree,
        added_bits = log_blowup
    )
    .entered();
    quotient_lde_sources(
        dft,
        graph,
        preprocessed,
        main,
        stage2,
        publics,
        selectors,
        alpha,
        delta,
        ext_w,
        ext_degree,
        quotient_size,
        next_step,
        group_size,
        quotient_degree,
        log_blowup,
        false,
    )
}

/// Phase A of deferred batched quotient LDE: evaluates quotient values into
/// `lde->values + ext_degree * quotient_size` without running the two forward
/// NTTs or slice gather. Requires `log_blowup >= 1`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn quotient_eval_mixed(
    dft: &CudaDft,
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<mmcs::CudaMatrixSource<'_>>,
    main: mmcs::CudaMatrixSource<'_>,
    stage2: mmcs::CudaMatrixSource<'_>,
    publics: &[Goldilocks],
    selectors: CudaCosetSelectors,
    alpha: &[Goldilocks],
    delta: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    quotient_size: usize,
    next_step: usize,
    group_size: usize,
    quotient_degree: usize,
    log_blowup: usize,
) -> CudaLde {
    let _span = tracing::info_span!(
        "cuda/quotient_eval",
        device = dft.device_id,
        quotient_size,
        quotient_degree,
        added_bits = log_blowup
    )
    .entered();
    quotient_lde_sources(
        dft,
        graph,
        preprocessed,
        main,
        stage2,
        publics,
        selectors,
        alpha,
        delta,
        ext_w,
        ext_degree,
        quotient_size,
        next_step,
        group_size,
        quotient_degree,
        log_blowup,
        true,
    )
}

#[repr(C)]
struct CudaQuotientEvalBatchItem {
    nodes: *const c_void,
    node_count: usize,
    slot_count: usize,
    roots: *const c_void,
    root_count: usize,
    lookups: *const c_void,
    lookup_count: usize,
    lookup_args: *const u32,
    lookup_arg_count: usize,
    group_size: usize,
    preprocessed_handle: *const c_void,
    main_handle: *const c_void,
    stage2_handle: *const c_void,
    publics: *const u64,
    public_count: usize,
    alpha: *const u64,
    constraint_count: usize,
    delta: *const u64,
    quotient_degree: usize,
}

/// Borrowed inputs for one all-resident circuit in [`quotient_eval_batch_resident`].
pub(crate) struct CudaQuotientEvalItem<'a> {
    pub(crate) graph: &'a ConstraintGraph<Goldilocks>,
    pub(crate) preprocessed: Option<&'a CudaLde>,
    pub(crate) main: &'a CudaLde,
    pub(crate) stage2: &'a CudaLde,
    pub(crate) publics: &'a [Goldilocks],
    pub(crate) alpha: &'a [Goldilocks],
    pub(crate) delta: &'a [Goldilocks],
    pub(crate) group_size: usize,
    pub(crate) quotient_degree: usize,
}

/// Phase A (batched) of deferred quotient LDE: evaluates all GPU-resident
/// circuits sharing `(quotient_size, next_step, selectors)` in one H2D
/// metadata upload, one coset selector generation, and one stream sync.
/// Requires `log_blowup >= 1`.
#[allow(clippy::too_many_arguments)]
/// Enqueues non-blocking background PTX JIT compilation for a hot quotient
/// constraint graph before Stage-1 Round 0 begins (no-op when JIT is disabled
/// or in forced/synchronous modes).
pub fn prewarm_quotient_jit(
    device_id: i32,
    graph: &ConstraintGraph<Goldilocks>,
    group_size: usize,
    ext_degree: usize,
    total_quotient_rows: usize,
) {
    if !quotient_graph_supported(graph)
        || !(1..=8).contains(&group_size)
        || !(ext_degree == 2 || ext_degree == 3 || ext_degree == 5)
        || total_quotient_rows == 0
    {
        return;
    }
    let plan = encode_quotient_plan(graph, group_size, ext_degree);
    let _ = unsafe {
        multi_stark_cuda_quotient_jit_prewarm(
            device_id,
            ext_degree,
            plan.nodes.as_ptr().cast(),
            plan.nodes.len(),
            plan.slot_count,
            plan.roots.as_ptr().cast(),
            plan.roots.len(),
            plan.lookups.as_ptr().cast(),
            plan.lookups.len(),
            plan.args.as_ptr(),
            plan.args.len(),
            group_size,
            total_quotient_rows,
        )
    };
}

pub(crate) fn quotient_eval_batch_resident(
    dft: &CudaDft,
    items: &[CudaQuotientEvalItem<'_>],
    selectors: CudaCosetSelectors,
    ext_w: Goldilocks,
    ext_degree: usize,
    quotient_size: usize,
    next_step: usize,
    log_blowup: usize,
) -> Vec<CudaLde> {
    if items.is_empty() {
        return Vec::new();
    }
    assert!(ext_degree == 2 || ext_degree == 3 || ext_degree == 5);
    assert!(quotient_size.is_power_of_two());
    assert!(next_step.is_power_of_two());
    assert!(next_step <= quotient_size);
    assert!(
        log_blowup >= 1,
        "deferred batched quotient eval requires log_blowup >= 1"
    );
    let _span = tracing::info_span!(
        "cuda/quotient_eval_batch",
        device = dft.device_id,
        count = items.len(),
        quotient_size,
        next_step,
        added_bits = log_blowup
    )
    .entered();
    let mut plans = Vec::with_capacity(items.len());
    let mut lde_heights = Vec::with_capacity(items.len());
    for item in items {
        assert!(
            quotient_graph_supported(item.graph),
            "the CUDA quotient evaluator needs a constraint graph with at least one node"
        );
        assert!((1..=8).contains(&item.group_size));
        assert!(item.publics.len() >= 2 * ext_degree);
        assert_eq!(item.delta.len(), ext_degree);
        assert!(item.quotient_degree.is_power_of_two());
        assert_eq!(quotient_size % item.quotient_degree, 0);
        assert_eq!(
            item.main.device_id, dft.device_id,
            "quotient batch main device mismatch"
        );
        assert_eq!(
            item.stage2.device_id, dft.device_id,
            "quotient batch stage2 device mismatch"
        );
        if let Some(prep) = item.preprocessed {
            assert_eq!(
                prep.device_id, dft.device_id,
                "quotient batch preprocessed device mismatch"
            );
        }
        let plan = encode_quotient_plan(item.graph, item.group_size, ext_degree);
        let expected_constraints = plan.roots.len()
            + if plan.lookups.is_empty() {
                ext_degree
            } else {
                ext_degree * plan.lookups.len().div_ceil(item.group_size)
            };
        assert_eq!(item.alpha.len(), ext_degree * expected_constraints);
        let trace_height = quotient_size / item.quotient_degree;
        lde_heights.push(trace_height << log_blowup);
        plans.push(plan);
    }
    let ffi_items: Vec<CudaQuotientEvalBatchItem> = items
        .iter()
        .zip(&plans)
        .map(|(item, plan)| CudaQuotientEvalBatchItem {
            nodes: plan.nodes.as_ptr().cast(),
            node_count: plan.nodes.len(),
            slot_count: plan.slot_count,
            roots: plan.roots.as_ptr().cast(),
            root_count: plan.roots.len(),
            lookups: plan.lookups.as_ptr().cast(),
            lookup_count: plan.lookups.len(),
            lookup_args: plan.args.as_ptr(),
            lookup_arg_count: plan.args.len(),
            group_size: item.group_size,
            preprocessed_handle: item
                .preprocessed
                .map_or(core::ptr::null(), CudaLde::raw_handle),
            main_handle: item.main.raw_handle(),
            stage2_handle: item.stage2.raw_handle(),
            publics: item.publics.as_ptr().cast(),
            public_count: item.publics.len(),
            alpha: item.alpha.as_ptr().cast(),
            constraint_count: item.alpha.len() / ext_degree,
            delta: item.delta.as_ptr().cast(),
            quotient_degree: item.quotient_degree,
        })
        .collect();
    let mut handles: Vec<Option<NonNull<c_void>>> = vec![None; items.len()];
    // SAFETY: `plans`, `items`, `ffi_items`, and `handles` remain live across
    // the synchronous FFI call; `Option<NonNull<c_void>>` has the exact layout
    // of `*mut c_void`, and every handle references an active resident LDE on
    // `dft.device_id`.
    let status = match ext_degree {
        2 => unsafe {
            multi_stark_cuda_quotient_eval_batch_ext2(
                dft.device_id,
                handles.as_mut_ptr().cast(),
                ffi_items.as_ptr(),
                ffi_items.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                raw_u64(ext_w),
                quotient_size,
                next_step,
                log_blowup,
            )
        },
        3 => unsafe {
            multi_stark_cuda_quotient_eval_batch_ext3(
                dft.device_id,
                handles.as_mut_ptr().cast(),
                ffi_items.as_ptr(),
                ffi_items.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                quotient_size,
                next_step,
                log_blowup,
            )
        },
        5 => unsafe {
            multi_stark_cuda_quotient_eval_batch_ext5(
                dft.device_id,
                handles.as_mut_ptr().cast(),
                ffi_items.as_ptr(),
                ffi_items.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                quotient_size,
                next_step,
                log_blowup,
            )
        },
        _ => unreachable!(),
    };
    check_cuda(status, "batched CUDA quotient eval");
    handles
        .into_iter()
        .zip(items)
        .zip(lde_heights)
        .map(|((handle, item), height)| {
            CudaLde::from_raw(
                dft.device_id,
                handle.expect("CUDA returned a null batched quotient LDE"),
                height,
                ext_degree * item.quotient_degree,
            )
        })
        .collect()
}

/// Phase A (batched) of deferred `v7-zk` quotient LDE: evaluates all resident
/// `Fp^5` ZK circuits sharing `(quotient_size, next_step, selectors)` in one
/// H2D metadata upload, one coset selector generation, and one stream sync
/// using packed bytecode (and direct PTX JIT when `delta_rows` / `logup_use_first`
/// are not active).
#[allow(clippy::too_many_arguments)]
pub(crate) fn quotient_eval_batch_zk_resident_ext5(
    dft: &CudaDft,
    items: &[CudaQuotientEvalItem<'_>],
    delta_rows: &[Option<&CudaLde>],
    logup_use_first: bool,
    selectors: CudaCosetSelectors,
    quotient_size: usize,
    next_step: usize,
    log_blowup: usize,
) -> Vec<CudaLde> {
    const EXT_DEGREE: usize = 5;
    if items.is_empty() {
        return Vec::new();
    }
    assert_eq!(items.len(), delta_rows.len());
    assert!(quotient_size.is_power_of_two());
    assert!(next_step.is_power_of_two());
    assert!(next_step <= quotient_size);
    assert!(
        log_blowup >= 1,
        "deferred batched v7-zk quotient eval requires log_blowup >= 1"
    );
    let _span = tracing::info_span!(
        "cuda/quotient_eval_batch_zk_ext5",
        device = dft.device_id,
        count = items.len(),
        quotient_size,
        next_step,
        added_bits = log_blowup
    )
    .entered();
    let mut plans = Vec::with_capacity(items.len());
    let mut lde_heights = Vec::with_capacity(items.len());
    for (item, delta_lde) in items.iter().zip(delta_rows) {
        assert!(quotient_graph_supported(item.graph));
        assert!((1..=8).contains(&item.group_size));
        assert!(item.publics.len() >= 2 * EXT_DEGREE);
        assert_eq!(item.delta.len(), EXT_DEGREE);
        assert!(item.quotient_degree.is_power_of_two());
        let num_slices = 2 * item.quotient_degree;
        assert_eq!(quotient_size % num_slices, 0);
        assert_eq!(item.main.device_id, dft.device_id);
        assert_eq!(item.stage2.device_id, dft.device_id);
        if let Some(prep) = item.preprocessed {
            assert_eq!(prep.device_id, dft.device_id);
        }
        if let Some(dl) = delta_lde {
            assert_eq!(dl.device_id, dft.device_id);
            assert_eq!(dl.width(), EXT_DEGREE);
            assert!(dl.height() >= quotient_size);
        }
        let plan = encode_quotient_plan(item.graph, item.group_size, EXT_DEGREE);
        let expected_constraints = plan.roots.len()
            + if plan.lookups.is_empty() {
                EXT_DEGREE
            } else {
                EXT_DEGREE * plan.lookups.len().div_ceil(item.group_size)
            };
        assert_eq!(item.alpha.len(), EXT_DEGREE * expected_constraints);
        let trace_height = quotient_size / num_slices;
        lde_heights.push((2 * trace_height) << log_blowup);
        plans.push(plan);
    }
    let ffi_items: Vec<CudaQuotientEvalBatchItem> = items
        .iter()
        .zip(&plans)
        .map(|(item, plan)| CudaQuotientEvalBatchItem {
            nodes: plan.nodes.as_ptr().cast(),
            node_count: plan.nodes.len(),
            slot_count: plan.slot_count,
            roots: plan.roots.as_ptr().cast(),
            root_count: plan.roots.len(),
            lookups: plan.lookups.as_ptr().cast(),
            lookup_count: plan.lookups.len(),
            lookup_args: plan.args.as_ptr(),
            lookup_arg_count: plan.args.len(),
            group_size: item.group_size,
            preprocessed_handle: item
                .preprocessed
                .map_or(core::ptr::null(), CudaLde::raw_handle),
            main_handle: item.main.raw_handle(),
            stage2_handle: item.stage2.raw_handle(),
            publics: item.publics.as_ptr().cast(),
            public_count: item.publics.len(),
            alpha: item.alpha.as_ptr().cast(),
            constraint_count: item.alpha.len() / EXT_DEGREE,
            delta: item.delta.as_ptr().cast(),
            quotient_degree: item.quotient_degree,
        })
        .collect();
    let delta_ptrs: Vec<*const c_void> = delta_rows
        .iter()
        .map(|d| d.map_or(core::ptr::null(), CudaLde::raw_handle))
        .collect();
    let mut handles: Vec<Option<NonNull<c_void>>> = vec![None; items.len()];
    let status = unsafe {
        multi_stark_cuda_quotient_eval_batch_zk_ext5(
            dft.device_id,
            handles.as_mut_ptr().cast(),
            ffi_items.as_ptr(),
            delta_ptrs.as_ptr(),
            logup_use_first,
            ffi_items.len(),
            raw_u64(selectors.coset_shift),
            raw_u64(selectors.coset_generator),
            raw_u64(selectors.trace_last),
            raw_u64(selectors.vanishing_start),
            raw_u64(selectors.vanishing_step),
            quotient_size,
            next_step,
            log_blowup,
        )
    };
    check_cuda(status, "batched CUDA v7-zk quotient eval");
    handles
        .into_iter()
        .zip(items)
        .zip(lde_heights)
        .map(|((handle, item), height)| {
            CudaLde::from_raw(
                dft.device_id,
                handle.expect("CUDA returned a null batched v7-zk quotient LDE"),
                height,
                EXT_DEGREE * 2 * item.quotient_degree,
            )
        })
        .collect()
}

/// Phase B2 of deferred batched quotient LDE: gathers shifted quotient slices
/// from `values + ext_degree * quotient_size` into `values[0..trace_height*width)`
/// and zero-pads the tail for all handles in one GPU batch.
pub(crate) fn quotient_gather_slices_batch(
    dft: &CudaDft,
    ldes: &[&CudaLde],
    quotient_sizes: &[usize],
    quotient_degrees: &[usize],
    ext_degree: usize,
    log_blowup: usize,
) {
    if ldes.is_empty() {
        return;
    }
    assert_eq!(ldes.len(), quotient_sizes.len());
    assert_eq!(ldes.len(), quotient_degrees.len());
    assert!(ext_degree == 2 || ext_degree == 3 || ext_degree == 5);
    assert!(log_blowup >= 1);
    let _span = tracing::info_span!(
        "cuda/quotient_gather_slices_batch",
        device = dft.device_id,
        count = ldes.len(),
        added_bits = log_blowup
    )
    .entered();
    let mut weight_cache: std::collections::BTreeMap<(usize, usize), Vec<Goldilocks>> =
        std::collections::BTreeMap::new();
    for (&qsize, &qdeg) in quotient_sizes.iter().zip(quotient_degrees.iter()) {
        assert!(qsize.is_power_of_two());
        assert!(qdeg.is_power_of_two());
        assert_eq!(qsize % qdeg, 0);
        weight_cache.entry((qsize, qdeg)).or_insert_with(|| {
            let trace_height = qsize / qdeg;
            let height_inverse = Goldilocks::ONE.div_2exp_u64(log2_strict_usize(qsize) as u64);
            let weight_step = Goldilocks::GENERATOR.exp_u64(trace_height as u64).inverse();
            weight_step
                .powers()
                .take(qdeg)
                .map(|weight| weight * height_inverse)
                .collect()
        });
    }
    let handles: Vec<*mut c_void> = ldes
        .iter()
        .map(|lde| {
            assert_eq!(
                lde.device_id, dft.device_id,
                "quotient gather batch device mismatch"
            );
            lde.handle.as_ptr()
        })
        .collect();
    let weight_ptrs: Vec<*const u64> = quotient_sizes
        .iter()
        .zip(quotient_degrees.iter())
        .map(|(&qsize, &qdeg)| weight_cache[&(qsize, qdeg)].as_ptr().cast())
        .collect();
    // SAFETY: `handles`, `quotient_sizes`, `quotient_degrees`, and `weight_cache`
    // stay live across the synchronous batch call.
    let status = unsafe {
        multi_stark_cuda_quotient_gather_slices_batch(
            dft.device_id,
            handles.as_ptr(),
            quotient_sizes.as_ptr(),
            quotient_degrees.as_ptr(),
            weight_ptrs.as_ptr(),
            ldes.len(),
            ext_degree,
            log_blowup,
        )
    };
    check_cuda(status, "batched quotient slice gather");
}

#[allow(clippy::too_many_arguments)]
fn quotient_lde_sources(
    dft: &CudaDft,
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<mmcs::CudaMatrixSource<'_>>,
    main: mmcs::CudaMatrixSource<'_>,
    stage2: mmcs::CudaMatrixSource<'_>,
    publics: &[Goldilocks],
    selectors: CudaCosetSelectors,
    alpha: &[Goldilocks],
    delta: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    quotient_size: usize,
    next_step: usize,
    group_size: usize,
    quotient_degree: usize,
    log_blowup: usize,
    deferred_ntt: bool,
) -> CudaLde {
    assert!(
        quotient_graph_supported(graph),
        "the CUDA quotient evaluator needs a constraint graph with at least one node"
    );
    assert!(ext_degree == 2 || ext_degree == 3);
    assert!((1..=8).contains(&group_size));
    assert!(publics.len() >= 2 * ext_degree);
    assert_eq!(delta.len(), ext_degree);
    assert!(next_step.is_power_of_two());
    assert!(next_step <= quotient_size);
    assert!(quotient_degree.is_power_of_two());
    assert_eq!(quotient_size % quotient_degree, 0);
    assert!(
        !deferred_ntt || log_blowup >= 1,
        "deferred quotient NTT requires log_blowup >= 1"
    );
    let plan = encode_quotient_plan(graph, group_size, ext_degree);
    let constraint_count = alpha.len() / ext_degree;
    let expected_constraints = plan.roots.len()
        + if plan.lookups.is_empty() {
            ext_degree
        } else {
            ext_degree * plan.lookups.len().div_ceil(group_size)
        };
    assert_eq!(alpha.len(), ext_degree * expected_constraints);
    let trace_height = quotient_size / quotient_degree;
    let lde_height = trace_height << log_blowup;
    let quotient_plan = (!deferred_ntt).then(|| dft.forward_plan(quotient_size, ext_degree));
    let lde_plan =
        (!deferred_ntt).then(|| dft.forward_plan(lde_height, ext_degree * quotient_degree));
    let weights = (!deferred_ntt).then(|| {
        let height_inverse = Goldilocks::ONE.div_2exp_u64(log2_strict_usize(quotient_size) as u64);
        let weight_step = Goldilocks::GENERATOR.exp_u64(trace_height as u64).inverse();
        weight_step
            .powers()
            .take(quotient_degree)
            .map(|weight| weight * height_inverse)
            .collect::<Vec<_>>()
    });
    let quotient_plan_ptr = quotient_plan
        .as_ref()
        .map_or(core::ptr::null(), |p| core::ptr::from_ref(p.raw()));
    let lde_plan_ptr = lde_plan
        .as_ref()
        .map_or(core::ptr::null(), |p| core::ptr::from_ref(p.raw()));
    let weights_ptr = weights
        .as_ref()
        .map_or(core::ptr::null(), |weights| weights.as_ptr().cast());
    let source_parts =
        |source: Option<mmcs::CudaMatrixSource<'_>>| -> (*const c_void, *const u64, usize, usize) {
            match source {
                Some(mmcs::CudaMatrixSource::Resident(lde)) => (
                    lde.raw_handle(),
                    core::ptr::null(),
                    lde.height(),
                    lde.width(),
                ),
                Some(mmcs::CudaMatrixSource::Host(matrix)) => (
                    core::ptr::null(),
                    matrix.values.as_ptr().cast(),
                    matrix.height(),
                    matrix.width(),
                ),
                Some(mmcs::CudaMatrixSource::Spilled(_)) => {
                    panic!("spilled quotient sources must use quotient_eval_blocks")
                }
                None => (core::ptr::null(), core::ptr::null(), 0, 0),
            }
        };
    let (preprocessed_handle, preprocessed_host, preprocessed_height, preprocessed_width) =
        source_parts(preprocessed);
    let (main_handle, main_host, main_height, main_width) = source_parts(Some(main));
    let (stage2_handle, stage2_host, stage2_height, stage2_width) = source_parts(Some(stage2));
    let mixed = !preprocessed_host.is_null() || !main_host.is_null() || !stage2_host.is_null();
    let mut handle = core::ptr::null_mut();
    let status = match (mixed, ext_degree) {
        (true, 2) => unsafe {
            multi_stark_cuda_quotient_lde_mixed(
                dft.device_id,
                &mut handle,
                plan.nodes.as_ptr().cast(),
                plan.nodes.len(),
                plan.slot_count,
                plan.roots.as_ptr().cast(),
                plan.roots.len(),
                plan.lookups.as_ptr().cast(),
                plan.lookups.len(),
                plan.args.as_ptr(),
                plan.args.len(),
                group_size,
                preprocessed_handle,
                preprocessed_host,
                preprocessed_height,
                preprocessed_width,
                main_handle,
                main_host,
                main_height,
                main_width,
                stage2_handle,
                stage2_host,
                stage2_height,
                stage2_width,
                publics.as_ptr().cast(),
                publics.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                alpha.as_ptr().cast(),
                constraint_count,
                delta.as_ptr().cast(),
                raw_u64(ext_w),
                quotient_size,
                next_step,
                quotient_degree,
                log_blowup,
                quotient_plan_ptr,
                lde_plan_ptr,
                weights_ptr,
            )
        },
        (true, 3) => unsafe {
            multi_stark_cuda_quotient_lde_mixed_ext3(
                dft.device_id,
                &mut handle,
                plan.nodes.as_ptr().cast(),
                plan.nodes.len(),
                plan.slot_count,
                plan.roots.as_ptr().cast(),
                plan.roots.len(),
                plan.lookups.as_ptr().cast(),
                plan.lookups.len(),
                plan.args.as_ptr(),
                plan.args.len(),
                group_size,
                preprocessed_handle,
                preprocessed_host,
                preprocessed_height,
                preprocessed_width,
                main_handle,
                main_host,
                main_height,
                main_width,
                stage2_handle,
                stage2_host,
                stage2_height,
                stage2_width,
                publics.as_ptr().cast(),
                publics.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                alpha.as_ptr().cast(),
                constraint_count,
                delta.as_ptr().cast(),
                quotient_size,
                next_step,
                quotient_degree,
                log_blowup,
                quotient_plan_ptr,
                lde_plan_ptr,
                weights_ptr,
            )
        },
        (false, 2) => unsafe {
            multi_stark_cuda_quotient_lde(
                dft.device_id,
                &mut handle,
                plan.nodes.as_ptr().cast(),
                plan.nodes.len(),
                plan.slot_count,
                plan.roots.as_ptr().cast(),
                plan.roots.len(),
                plan.lookups.as_ptr().cast(),
                plan.lookups.len(),
                plan.args.as_ptr(),
                plan.args.len(),
                group_size,
                preprocessed_handle,
                main_handle,
                stage2_handle,
                publics.as_ptr().cast(),
                publics.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                alpha.as_ptr().cast(),
                constraint_count,
                delta.as_ptr().cast(),
                raw_u64(ext_w),
                quotient_size,
                next_step,
                quotient_degree,
                log_blowup,
                quotient_plan_ptr,
                lde_plan_ptr,
                weights_ptr,
            )
        },
        (false, 3) => unsafe {
            multi_stark_cuda_quotient_lde_ext3(
                dft.device_id,
                &mut handle,
                plan.nodes.as_ptr().cast(),
                plan.nodes.len(),
                plan.slot_count,
                plan.roots.as_ptr().cast(),
                plan.roots.len(),
                plan.lookups.as_ptr().cast(),
                plan.lookups.len(),
                plan.args.as_ptr(),
                plan.args.len(),
                group_size,
                preprocessed_handle,
                main_handle,
                stage2_handle,
                publics.as_ptr().cast(),
                publics.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                alpha.as_ptr().cast(),
                constraint_count,
                delta.as_ptr().cast(),
                quotient_size,
                next_step,
                quotient_degree,
                log_blowup,
                quotient_plan_ptr,
                lde_plan_ptr,
                weights_ptr,
            )
        },
        _ => unreachable!(),
    };
    check_cuda(status, "CUDA quotient LDE");
    CudaLde::from_raw(
        dft.device_id,
        NonNull::new(handle).expect("CUDA returned a null quotient LDE"),
        lde_height,
        ext_degree * quotient_degree,
    )
}

struct QuotientBlockLoaderState<'a> {
    prep: Option<mmcs::CudaMatrixSource<'a>>,
    main: mmcs::CudaMatrixSource<'a>,
    stage2: mmcs::CudaMatrixSource<'a>,
    block_rows: usize,
    prep_buf: Vec<u64>,
    main_buf: Vec<u64>,
    stage2_buf: Vec<u64>,
}

unsafe extern "C" fn quotient_block_loader_cb(
    ctx: *mut c_void,
    block_index: usize,
    prep_out: *mut *const u64,
    main_out: *mut *const u64,
    stage2_out: *mut *const u64,
) -> i32 {
    let state = unsafe { &mut *ctx.cast::<QuotientBlockLoaderState<'_>>() };
    let start_row = block_index * state.block_rows;
    let load_one = |src: Option<mmcs::CudaMatrixSource<'_>>, buf: &mut Vec<u64>| -> *const u64 {
        match src {
            None | Some(mmcs::CudaMatrixSource::Resident(_)) => core::ptr::null(),
            Some(mmcs::CudaMatrixSource::Host(mat)) => {
                let offset = start_row * mat.width();
                unsafe { mat.values.as_ptr().add(offset).cast::<u64>() }
            }
            Some(mmcs::CudaMatrixSource::Spilled(spilled)) => {
                let elems = state.block_rows * spilled.width();
                if buf.len() != elems {
                    *buf = crate::hugepage::alloc_hugepage_zeroed_u64(elems);
                }
                spilled.read_u64_rows_into(start_row, state.block_rows, buf);
                buf.as_ptr()
            }
        }
    };
    unsafe {
        *prep_out = load_one(state.prep, &mut state.prep_buf);
        *main_out = load_one(Some(state.main), &mut state.main_buf);
        *stage2_out = load_one(Some(state.stage2), &mut state.stage2_buf);
    }
    0
}

/// Evaluates the constraint quotient on GPU streaming coset blocks of size
/// `quotient_size / next_step` from any combination of resident, host, and
/// disk-spilled input matrices.
///
/// When `forward_transform` is `true`, runs the GPU forward NTT on the
/// `quotient_size × ext_degree` buffer and returns a resident [`CudaLde`]
/// ready for [`quotient_slice_panel_lde`]. When `false`, downloads the raw
/// quotient evaluations to host (`RowMajorMatrix<Goldilocks>` of shape
/// `quotient_size × ext_degree`, used by `v6-zk` telescoping slicing).
#[allow(clippy::too_many_arguments)]
pub(crate) fn quotient_eval_blocks(
    dft: &CudaDft,
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<mmcs::CudaMatrixSource<'_>>,
    main: mmcs::CudaMatrixSource<'_>,
    stage2: mmcs::CudaMatrixSource<'_>,
    publics: &[Goldilocks],
    selectors: CudaCosetSelectors,
    alpha: &[Goldilocks],
    delta: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    quotient_size: usize,
    next_step: usize,
    group_size: usize,
    max_staging_bytes: usize,
    forward_transform: bool,
) -> (Option<CudaLde>, Option<RowMajorMatrix<Goldilocks>>) {
    let _span = tracing::info_span!(
        "cuda/quotient_eval_blocks",
        device = dft.device_id,
        quotient_size,
        next_step,
        forward_transform
    )
    .entered();
    assert!(quotient_graph_supported(graph));
    assert!(ext_degree == 2 || ext_degree == 3 || ext_degree == 5);
    assert!((1..=8).contains(&group_size));
    assert!(publics.len() >= 2 * ext_degree);
    assert_eq!(delta.len(), ext_degree);
    assert!(next_step.is_power_of_two() && next_step <= quotient_size);
    let plan = encode_quotient_plan(graph, group_size, ext_degree);
    let constraint_count = alpha.len() / ext_degree;
    let source_meta = |src: Option<mmcs::CudaMatrixSource<'_>>| -> (*const c_void, usize, bool) {
        match src {
            None => (core::ptr::null(), 0, false),
            Some(mmcs::CudaMatrixSource::Resident(lde)) => (lde.raw_handle(), lde.width(), false),
            Some(mmcs::CudaMatrixSource::Host(mat)) => (core::ptr::null(), mat.width(), true),
            Some(mmcs::CudaMatrixSource::Spilled(sp)) => (core::ptr::null(), sp.width(), true),
        }
    };
    let (prep_handle, prep_width, prep_cb) = source_meta(preprocessed);
    let (main_handle, main_width, main_cb) = source_meta(Some(main));
    let (stage2_handle, stage2_width, stage2_cb) = source_meta(Some(stage2));
    let mut loader_state = QuotientBlockLoaderState {
        prep: preprocessed,
        main,
        stage2,
        block_rows: quotient_size / next_step,
        prep_buf: Vec::new(),
        main_buf: Vec::new(),
        stage2_buf: Vec::new(),
    };
    let quotient_plan = forward_transform.then(|| dft.forward_plan(quotient_size, ext_degree));
    let plan_ptr = quotient_plan
        .as_ref()
        .map_or(core::ptr::null(), |p| p.raw() as *const RawPlan);
    let mut transformed_handle = core::ptr::null_mut();
    let mut host_values = if forward_transform {
        Vec::new()
    } else {
        crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(quotient_size * ext_degree)
    };
    let host_ptr = if forward_transform {
        core::ptr::null_mut()
    } else {
        host_values.as_mut_ptr().cast::<u64>()
    };
    let status = match ext_degree {
        2 => unsafe {
            multi_stark_cuda_quotient_eval_blocks(
                dft.device_id,
                &mut transformed_handle,
                host_ptr,
                plan.nodes.as_ptr().cast(),
                plan.nodes.len(),
                plan.slot_count,
                plan.roots.as_ptr().cast(),
                plan.roots.len(),
                plan.lookups.as_ptr().cast(),
                plan.lookups.len(),
                plan.args.as_ptr(),
                plan.args.len(),
                group_size,
                prep_handle,
                prep_width,
                prep_cb,
                main_handle,
                main_width,
                main_cb,
                stage2_handle,
                stage2_width,
                stage2_cb,
                (&mut loader_state as *mut QuotientBlockLoaderState<'_>).cast(),
                quotient_block_loader_cb,
                publics.as_ptr().cast(),
                publics.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                alpha.as_ptr().cast(),
                constraint_count,
                delta.as_ptr().cast(),
                raw_u64(ext_w),
                quotient_size,
                next_step,
                max_staging_bytes,
                plan_ptr,
            )
        },
        3 => unsafe {
            multi_stark_cuda_quotient_eval_blocks_ext3(
                dft.device_id,
                &mut transformed_handle,
                host_ptr,
                plan.nodes.as_ptr().cast(),
                plan.nodes.len(),
                plan.slot_count,
                plan.roots.as_ptr().cast(),
                plan.roots.len(),
                plan.lookups.as_ptr().cast(),
                plan.lookups.len(),
                plan.args.as_ptr(),
                plan.args.len(),
                group_size,
                prep_handle,
                prep_width,
                prep_cb,
                main_handle,
                main_width,
                main_cb,
                stage2_handle,
                stage2_width,
                stage2_cb,
                (&mut loader_state as *mut QuotientBlockLoaderState<'_>).cast(),
                quotient_block_loader_cb,
                publics.as_ptr().cast(),
                publics.len(),
                raw_u64(selectors.coset_shift),
                raw_u64(selectors.coset_generator),
                raw_u64(selectors.trace_last),
                raw_u64(selectors.vanishing_start),
                raw_u64(selectors.vanishing_step),
                alpha.as_ptr().cast(),
                constraint_count,
                delta.as_ptr().cast(),
                quotient_size,
                next_step,
                max_staging_bytes,
                plan_ptr,
            )
        },
        _ => unreachable!(),
    };
    check_cuda(status, "CUDA block-streamed quotient evaluation");
    if forward_transform {
        (
            Some(CudaLde::from_raw(
                dft.device_id,
                NonNull::new(transformed_handle)
                    .expect("CUDA returned a null transformed quotient"),
                quotient_size,
                ext_degree,
            )),
            None,
        )
    } else {
        (None, Some(RowMajorMatrix::new(host_values, ext_degree)))
    }
}

/// A source of [`quotient_eval_regenerated`]: an LDE resident on the device,
/// or one regenerated from its trace one quotient coset block at a time.
#[derive(Clone, Copy)]
pub(crate) enum QuotientBlockSource<'a> {
    Resident(&'a CudaLde),
    Regenerated(&'a recompute::RecomputeLde),
}

impl QuotientBlockSource<'_> {
    fn width(self) -> usize {
        match self {
            Self::Resident(lde) => lde.width(),
            Self::Regenerated(source) => source.width(),
        }
    }
}

struct QuotientDeviceLoaderState<'a> {
    sources: [Option<QuotientBlockSource<'a>>; 3],
    // The current block's regenerated LDEs, one per regenerated source.
    blocks: [Option<CudaLde>; 3],
}

unsafe extern "C" fn quotient_device_block_loader_cb(
    ctx: *mut c_void,
    block_index: usize,
    prep_out: *mut *const c_void,
    main_out: *mut *const c_void,
    stage2_out: *mut *const c_void,
) -> i32 {
    // SAFETY: `ctx` is the state `quotient_eval_regenerated` passes, live
    // and unaliased for the duration of the call that invokes this loader.
    let state = unsafe { &mut *ctx.cast::<QuotientDeviceLoaderState<'_>>() };
    let outputs = [prep_out, main_out, stage2_out];
    for ((source, block), output) in state.sources.iter().zip(&mut state.blocks).zip(outputs) {
        // Drop the previous block before regenerating the next one.
        *block = None;
        let handle = match source {
            None => core::ptr::null(),
            Some(QuotientBlockSource::Resident(lde)) => lde.raw_handle(),
            Some(QuotientBlockSource::Regenerated(source)) => {
                let regenerated = source.block_panel_colmajor(0, block_index, 0..source.width());
                let handle = regenerated.raw_handle();
                *block = Some(regenerated);
                handle
            }
        };
        // SAFETY: the CUDA caller passes valid output pointers.
        unsafe { *output = handle };
    }
    0
}

/// Device bytes [`quotient_eval_regenerated`] holds at once besides the
/// evaluation's own buffers: one coset block of every regenerated source,
/// plus the transient of the largest block's transform.
pub(crate) fn quotient_regenerated_block_bytes(sources: &[QuotientBlockSource<'_>]) -> usize {
    let mut held = 0usize;
    let mut transient = 0usize;
    for source in sources {
        if let QuotientBlockSource::Regenerated(source) = source {
            let block = source
                .trace_height()
                .saturating_mul(source.width())
                .saturating_mul(size_of::<Goldilocks>());
            held = held.saturating_add(block);
            transient = transient.max(
                source
                    .panel_device_bytes(source.width(), 0)
                    .saturating_sub(block),
            );
        }
    }
    held.saturating_add(transient)
}

/// [`quotient_eval_blocks`] with `forward_transform`, for sources that are
/// resident or regenerated on the device: the quotient domain is evaluated
/// one coset block of `quotient_size / next_step` rows at a time, each
/// regenerated source contributing just that block's rows, which are
/// dropped before the next block is regenerated. Nothing goes through host
/// memory.
#[allow(clippy::too_many_arguments)]
pub(crate) fn quotient_eval_regenerated(
    dft: &CudaDft,
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<QuotientBlockSource<'_>>,
    main: QuotientBlockSource<'_>,
    stage2: QuotientBlockSource<'_>,
    publics: &[Goldilocks],
    selectors: CudaCosetSelectors,
    alpha: &[Goldilocks],
    delta: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    quotient_size: usize,
    next_step: usize,
    group_size: usize,
) -> CudaLde {
    let _span = tracing::info_span!(
        "cuda/quotient_eval_regenerated",
        device = dft.device_id,
        quotient_size,
        next_step,
    )
    .entered();
    assert!(quotient_graph_supported(graph));
    assert!(ext_degree == 2 || ext_degree == 3 || ext_degree == 5);
    assert!((1..=8).contains(&group_size));
    assert!(publics.len() >= 2 * ext_degree);
    assert_eq!(delta.len(), ext_degree);
    assert!(next_step.is_power_of_two() && next_step <= quotient_size);
    let block_rows = quotient_size / next_step;
    for source in [preprocessed, Some(main), Some(stage2)]
        .into_iter()
        .flatten()
    {
        match source {
            QuotientBlockSource::Resident(lde) => assert!(lde.height() >= quotient_size),
            QuotientBlockSource::Regenerated(source) => {
                assert_eq!(source.trace_height(), block_rows);
                assert!(source.height() >= quotient_size);
            }
        }
    }
    if memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] quotient from regenerated blocks: rows={quotient_size} blocks={next_step} block_rows={block_rows}"
        );
    }
    let plan = encode_quotient_plan(graph, group_size, ext_degree);
    let constraint_count = alpha.len() / ext_degree;
    let quotient_plan = dft.forward_plan(quotient_size, ext_degree);
    // Cache 1x IDFT (`ShiftedCoeffsHold`) across all `next_step` coset blocks
    // when headroom permits so regenerated sources run 1 IDFT instead of 4-8!
    let mut coeff_holds: Vec<recompute::ShiftedCoeffsHold> = Vec::new();
    if next_step > 1 {
        let active_sources: Vec<QuotientBlockSource<'_>> =
            [preprocessed, Some(main), Some(stage2)].into_iter().flatten().collect();
        let block_reserve = quotient_regenerated_block_bytes(&active_sources)
            .saturating_add(
                quotient_size
                    .saturating_mul(ext_degree)
                    .saturating_mul(size_of::<Goldilocks>()),
            )
            .saturating_add(quotient_plan.scratch_bytes())
            .saturating_add(4usize << 30)
            .saturating_add(minimum_free_bytes());
        for src in active_sources {
            if let QuotientBlockSource::Regenerated(r) = src {
                let (free, _) = device_memory_info(dft.device_id);
                if let Some(hold) = r.hold_shifted_coeffs(free.saturating_sub(block_reserve)) {
                    coeff_holds.push(hold);
                }
            }
        }
    }
    let mut state = QuotientDeviceLoaderState {
        sources: [preprocessed, Some(main), Some(stage2)],
        blocks: [None, None, None],
    };
    let mut transformed_handle = core::ptr::null_mut();
    // SAFETY: every pointer refers to a live buffer of the stated length,
    // and `state` outlives the call, which invokes the loader synchronously.
    let status = unsafe {
        multi_stark_cuda_quotient_eval_device_blocks(
            dft.device_id,
            &mut transformed_handle,
            core::ptr::null_mut(),
            plan.nodes.as_ptr().cast(),
            plan.nodes.len(),
            plan.slot_count,
            plan.roots.as_ptr().cast(),
            plan.roots.len(),
            plan.lookups.as_ptr().cast(),
            plan.lookups.len(),
            plan.args.as_ptr(),
            plan.args.len(),
            group_size,
            ext_degree,
            preprocessed.map_or(0, QuotientBlockSource::width),
            main.width(),
            stage2.width(),
            (&mut state as *mut QuotientDeviceLoaderState<'_>).cast(),
            quotient_device_block_loader_cb,
            publics.as_ptr().cast(),
            publics.len(),
            raw_u64(selectors.coset_shift),
            raw_u64(selectors.coset_generator),
            raw_u64(selectors.trace_last),
            raw_u64(selectors.vanishing_start),
            raw_u64(selectors.vanishing_step),
            alpha.as_ptr().cast(),
            constraint_count,
            delta.as_ptr().cast(),
            raw_u64(ext_w),
            quotient_size,
            next_step,
            quotient_plan.raw() as *const RawPlan,
        )
    };
    drop(state);
    check_cuda(status, "CUDA regenerated-block quotient evaluation");
    CudaLde::from_raw(
        dft.device_id,
        NonNull::new(transformed_handle).expect("CUDA returned a null transformed quotient"),
        quotient_size,
        ext_degree,
    )
}

struct QuotientDeviceLoaderZkState<'a> {
    sources: [Option<QuotientBlockSource<'a>>; 4],
    added_bits: [usize; 4],
    blocks: [Option<CudaLde>; 4],
}

unsafe extern "C" fn quotient_device_block_loader_zk_cb(
    ctx: *mut c_void,
    block_index: usize,
    prep_out: *mut *const c_void,
    main_out: *mut *const c_void,
    stage2_out: *mut *const c_void,
    delta_rows_out: *mut *const c_void,
) -> i32 {
    // SAFETY: `ctx` is the state `quotient_eval_regenerated_zk` passes, live
    // and unaliased for the duration of the call that invokes this loader.
    let state = unsafe { &mut *ctx.cast::<QuotientDeviceLoaderZkState<'_>>() };
    // Release every block from the previous iteration before allocating any new
    // block, then regenerate widest-first so the largest transient transform
    // workspace runs with maximum free VRAM.
    state.blocks = [None, None, None, None];
    let mut order = [0usize, 1, 2, 3];
    order.sort_by_key(|&idx| {
        core::cmp::Reverse(state.sources[idx].map_or(0, QuotientBlockSource::width))
    });
    let mut handles = [core::ptr::null::<c_void>(); 4];
    for idx in order {
        handles[idx] = match state.sources[idx] {
            None => core::ptr::null(),
            Some(QuotientBlockSource::Resident(lde)) => lde.raw_handle(),
            Some(QuotientBlockSource::Regenerated(source)) => {
                let regenerated =
                    source.block_panel(state.added_bits[idx], block_index, 0..source.width());
                let handle = regenerated.raw_handle();
                state.blocks[idx] = Some(regenerated);
                handle
            }
        };
    }
    // SAFETY: the CUDA caller passes valid output pointers.
    unsafe {
        *prep_out = handles[0];
        *main_out = handles[1];
        *stage2_out = handles[2];
        *delta_rows_out = handles[3];
    }
    0
}

/// Device bytes [`quotient_eval_regenerated_zk`] holds at once besides the
/// evaluation's own buffers: one `block_rows`-row coset block of every
/// regenerated source plus the largest transient transform workspace.
pub(crate) fn quotient_regenerated_block_bytes_for(
    sources: &[QuotientBlockSource<'_>],
    block_rows: usize,
) -> usize {
    let log_block_rows = log2_strict_usize(block_rows);
    let mut held = 0usize;
    let mut transient = 0usize;
    for source in sources {
        if let QuotientBlockSource::Regenerated(source) = source {
            let added_bits =
                log_block_rows.saturating_sub(log2_strict_usize(source.trace_height()));
            let block = block_rows
                .saturating_mul(source.width())
                .saturating_mul(size_of::<Goldilocks>());
            held = held.saturating_add(block);
            transient = transient.max(
                source
                    .panel_device_bytes(source.width(), added_bits)
                    .saturating_sub(block),
            );
        }
    }
    held.saturating_add(transient)
}

/// `v6-zk` regenerated-block quotient evaluation supporting arbitrary
/// power-of-two `block_rows` (`2 * trace_height` for blinded `v6-zk` traces),
/// per-source `added_bits`, optional per-row boundary-mask delta LDE
/// (`delta_rows`), and `logup_use_first` (`is_first_row` wrap selector for
/// multi-circuit ZK).
#[allow(clippy::too_many_arguments)]
pub(crate) fn quotient_eval_regenerated_zk(
    dft: &CudaDft,
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<QuotientBlockSource<'_>>,
    main: QuotientBlockSource<'_>,
    stage2: QuotientBlockSource<'_>,
    delta_rows: Option<QuotientBlockSource<'_>>,
    publics: &[Goldilocks],
    selectors: CudaCosetSelectors,
    alpha: &[Goldilocks],
    delta: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    quotient_size: usize,
    next_step: usize,
    block_rows: usize,
    logup_use_first: bool,
    group_size: usize,
    forward_transform: bool,
) -> (Option<CudaLde>, Option<RowMajorMatrix<Goldilocks>>) {
    let _span = tracing::info_span!(
        "cuda/quotient_eval_regenerated_zk",
        device = dft.device_id,
        quotient_size,
        next_step,
        block_rows,
        logup_use_first,
        forward_transform,
    )
    .entered();
    assert!(quotient_graph_supported(graph));
    assert!(ext_degree == 2 || ext_degree == 3 || ext_degree == 5);
    assert!((1..=8).contains(&group_size));
    assert!(publics.len() >= 2 * ext_degree);
    assert_eq!(delta.len(), ext_degree);
    assert!(quotient_size.is_power_of_two());
    assert!(next_step.is_power_of_two() && next_step <= quotient_size);
    let min_block_rows = quotient_size / next_step;
    assert!(
        block_rows.is_power_of_two()
            && block_rows >= min_block_rows
            && block_rows <= quotient_size
            && quotient_size.is_multiple_of(block_rows),
        "invalid ZK quotient block_rows {block_rows} for quotient_size={quotient_size} next_step={next_step}"
    );
    let log_block_rows = log2_strict_usize(block_rows);
    let sources = [preprocessed, Some(main), Some(stage2), delta_rows];
    let mut added_bits = [0usize; 4];
    for (idx, source) in sources.into_iter().enumerate() {
        let Some(source) = source else {
            continue;
        };
        if idx == 3 {
            assert_eq!(source.width(), ext_degree);
        }
        match source {
            QuotientBlockSource::Resident(lde) => assert!(lde.height() >= quotient_size),
            QuotientBlockSource::Regenerated(src) => {
                assert!(
                    block_rows >= src.trace_height()
                        && block_rows.is_multiple_of(src.trace_height()),
                    "regenerated source height {} incompatible with block_rows {block_rows}",
                    src.trace_height()
                );
                let bits = log_block_rows - log2_strict_usize(src.trace_height());
                assert!(
                    bits <= src.max_added_bits(),
                    "regenerated source added_bits {bits} exceeds max_added_bits {}",
                    src.max_added_bits()
                );
                assert!(src.height() >= quotient_size);
                added_bits[idx] = bits;
            }
        }
    }
    if memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] v6-zk quotient from regenerated blocks: rows={quotient_size} blocks={} block_rows={block_rows} mask={} gpu_fwd={forward_transform}",
            quotient_size / block_rows,
            delta_rows.is_some(),
        );
    }
    let plan = encode_quotient_plan(graph, group_size, ext_degree);
    let constraint_count = alpha.len() / ext_degree;
    let quotient_plan = forward_transform.then(|| dft.forward_plan(quotient_size, ext_degree));
    // Cache 1x IDFT (`ShiftedCoeffsHold`) across all ZK coset blocks when headroom permits.
    let mut coeff_holds: Vec<recompute::ShiftedCoeffsHold> = Vec::new();
    if quotient_size / block_rows > 1 {
        let active_sources: Vec<QuotientBlockSource<'_>> =
            sources.into_iter().flatten().collect();
        let block_reserve = quotient_regenerated_block_bytes_for(&active_sources, block_rows)
            .saturating_add(
                quotient_size
                    .saturating_mul(ext_degree)
                    .saturating_mul(size_of::<Goldilocks>()),
            )
            .saturating_add(
                quotient_plan
                    .as_ref()
                    .map_or(0, |plan| plan.scratch_bytes()),
            )
            .saturating_add(minimum_free_bytes());
        for src in active_sources {
            if let QuotientBlockSource::Regenerated(r) = src {
                let (free, _) = device_memory_info(dft.device_id);
                if let Some(hold) = r.hold_shifted_coeffs(free.saturating_sub(block_reserve)) {
                    coeff_holds.push(hold);
                }
            }
        }
    }
    let mut state = QuotientDeviceLoaderZkState {
        sources,
        added_bits,
        blocks: [None, None, None, None],
    };
    let mut transformed_handle = core::ptr::null_mut();
    let mut host_values = if forward_transform {
        Vec::new()
    } else {
        crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(quotient_size * ext_degree)
    };
    let host_out_ptr = if forward_transform {
        core::ptr::null_mut()
    } else {
        host_values.as_mut_ptr().cast()
    };
    // SAFETY: every pointer refers to a live buffer of the stated length,
    // and `state` outlives the call, which invokes the loader synchronously.
    let status = unsafe {
        multi_stark_cuda_quotient_eval_device_blocks_zk(
            dft.device_id,
            if forward_transform {
                &mut transformed_handle
            } else {
                core::ptr::null_mut()
            },
            host_out_ptr,
            plan.nodes.as_ptr().cast(),
            plan.nodes.len(),
            plan.slot_count,
            plan.roots.as_ptr().cast(),
            plan.roots.len(),
            plan.lookups.as_ptr().cast(),
            plan.lookups.len(),
            plan.args.as_ptr(),
            plan.args.len(),
            group_size,
            ext_degree,
            preprocessed.map_or(0, QuotientBlockSource::width),
            main.width(),
            stage2.width(),
            (&mut state as *mut QuotientDeviceLoaderZkState<'_>).cast(),
            quotient_device_block_loader_zk_cb,
            publics.as_ptr().cast(),
            publics.len(),
            raw_u64(selectors.coset_shift),
            raw_u64(selectors.coset_generator),
            raw_u64(selectors.trace_last),
            raw_u64(selectors.vanishing_start),
            raw_u64(selectors.vanishing_step),
            alpha.as_ptr().cast(),
            constraint_count,
            delta.as_ptr().cast(),
            raw_u64(ext_w),
            quotient_size,
            next_step,
            block_rows,
            logup_use_first,
            quotient_plan
                .as_ref()
                .map_or(core::ptr::null(), |p| p.raw() as *const RawPlan),
        )
    };
    drop(state);
    check_cuda(status, "CUDA v6-zk regenerated-block quotient evaluation");
    if forward_transform {
        (
            Some(CudaLde::from_raw(
                dft.device_id,
                NonNull::new(transformed_handle)
                    .expect("CUDA returned a null transformed quotient"),
                quotient_size,
                ext_degree,
            )),
            None,
        )
    } else {
        (None, Some(RowMajorMatrix::new(host_values, ext_degree)))
    }
}

/// Extracts quotient slice panel `[chunk_start .. chunk_start + chunk_count)`
/// from a forward-transformed GPU quotient buffer and runs its forward NTT to
/// `trace_height << log_blowup` rows.
#[allow(clippy::too_many_arguments)]
pub(crate) fn quotient_slice_panel_lde(
    dft: &CudaDft,
    transformed_quotient: &CudaLde,
    quotient_degree: usize,
    trace_height: usize,
    chunk_start: usize,
    chunk_count: usize,
    log_blowup: usize,
) -> CudaLde {
    let ext_degree = transformed_quotient.width();
    let quotient_size = transformed_quotient.height();
    assert_eq!(quotient_size, trace_height * quotient_degree);
    let lde_height = trace_height << log_blowup;
    let panel_width = chunk_count * ext_degree;
    let height_inverse = Goldilocks::ONE.div_2exp_u64(log2_strict_usize(quotient_size) as u64);
    let weight_step = Goldilocks::GENERATOR.exp_u64(trace_height as u64).inverse();
    let weights: Vec<Goldilocks> = weight_step
        .powers()
        .take(quotient_degree)
        .map(|weight| weight * height_inverse)
        .collect();
    let panel_lde_plan = dft.forward_plan(lde_height, panel_width);
    let mut handle = core::ptr::null_mut();
    let status = unsafe {
        multi_stark_cuda_quotient_slice_panel_lde(
            dft.device_id,
            &mut handle,
            transformed_quotient.raw_handle(),
            weights.as_ptr().cast(),
            quotient_degree,
            trace_height,
            chunk_start,
            chunk_count,
            log_blowup,
            panel_lde_plan.raw(),
        )
    };
    check_cuda(status, "CUDA quotient slice panel LDE");
    CudaLde::from_raw(
        dft.device_id,
        NonNull::new(handle).expect("CUDA returned a null quotient panel LDE"),
        lde_height,
        panel_width,
    )
}

/// Extracts all `quotient_degree` shifted-coefficient slices from a forward-
/// transformed GPU quotient buffer into a 1× trace-only [`CudaLde`] handle
/// (`height = trace_height`, `width = quotient_degree * ext_degree`) without
/// allocating an expanded LDE buffer.
pub(crate) fn quotient_shifted_coeffs_from_transformed(
    dft: &CudaDft,
    transformed_quotient: &CudaLde,
    quotient_degree: usize,
    trace_height: usize,
) -> CudaLde {
    let ext_degree = transformed_quotient.width();
    let quotient_size = transformed_quotient.height();
    assert_eq!(quotient_size, trace_height * quotient_degree);
    let panel_width = quotient_degree * ext_degree;
    let height_inverse = Goldilocks::ONE.div_2exp_u64(log2_strict_usize(quotient_size) as u64);
    let weight_step = Goldilocks::GENERATOR.exp_u64(trace_height as u64).inverse();
    let weights: Vec<Goldilocks> = weight_step
        .powers()
        .take(quotient_degree)
        .map(|weight| weight * height_inverse)
        .collect();
    let mut handle = core::ptr::null_mut();
    let status = unsafe {
        multi_stark_cuda_quotient_shifted_coeffs_from_transformed(
            dft.device_id,
            &mut handle,
            transformed_quotient.raw_handle(),
            weights.as_ptr().cast(),
            quotient_degree,
            trace_height,
        )
    };
    check_cuda(status, "CUDA quotient 1x shifted coefficients");
    CudaLde::from_raw(
        dft.device_id,
        NonNull::new(handle).expect("CUDA returned a null quotient 1x shifted coeffs handle"),
        trace_height,
        panel_width,
    )
}

pub(crate) fn mixed_lde_open_row(ldes: &[CudaLde], index: usize) -> Vec<Vec<Goldilocks>> {
    assert!(!ldes.is_empty());
    let max_height = ldes.iter().map(CudaLde::height).max().unwrap();
    mixed_lde_open_row_at_height(ldes.iter(), max_height, index)
}

pub(crate) fn mixed_lde_open_row_at_height<'a>(
    ldes: impl IntoIterator<Item = &'a CudaLde>,
    max_height: usize,
    index: usize,
) -> Vec<Vec<Goldilocks>> {
    let ldes = ldes.into_iter().collect::<Vec<_>>();
    assert!(!ldes.is_empty());
    assert!(max_height.is_power_of_two());
    assert!(ldes.iter().all(|lde| lde.height() <= max_height));
    assert!(index < max_height);
    let total: usize = ldes.iter().map(|lde| lde.width()).sum();
    let handles: Vec<_> = ldes.iter().map(|lde| lde.raw_handle()).collect();
    let mut flat = Goldilocks::zero_vec(total);
    let status = unsafe {
        multi_stark_cuda_mixed_lde_open_row(
            ldes[0].device_id,
            flat.as_mut_ptr().cast(),
            handles.as_ptr(),
            handles.len(),
            max_height,
            index,
        )
    };
    check_cuda(status, "resident mixed LDE row opening");
    let mut offset = 0;
    ldes.iter()
        .map(|lde| {
            let row = flat[offset..offset + lde.width()].to_vec();
            offset += lde.width();
            row
        })
        .collect()
}

pub(crate) fn mixed_lde_open_rows(
    ldes: &[CudaLde],
    indices: &[usize],
) -> Vec<Vec<Vec<Goldilocks>>> {
    assert!(!ldes.is_empty());
    assert!(!indices.is_empty());
    let max_height = ldes.iter().map(CudaLde::height).max().unwrap();
    mixed_lde_open_rows_at_height(ldes.iter(), max_height, indices)
}

pub(crate) fn mixed_lde_open_rows_at_height<'a>(
    ldes: impl IntoIterator<Item = &'a CudaLde>,
    max_height: usize,
    indices: &[usize],
) -> Vec<Vec<Vec<Goldilocks>>> {
    let ldes = ldes.into_iter().collect::<Vec<_>>();
    assert!(!ldes.is_empty());
    assert!(max_height.is_power_of_two());
    assert!(ldes.iter().all(|lde| lde.height() <= max_height));
    assert!(indices.iter().all(|&index| index < max_height));
    let total: usize = ldes.iter().map(|lde| lde.width()).sum();
    let handles: Vec<_> = ldes.iter().map(|lde| lde.raw_handle()).collect();
    let device_indices: Vec<u64> = indices
        .iter()
        .map(|&index| u64::try_from(index).expect("row index exceeds u64"))
        .collect();
    let mut flat = Goldilocks::zero_vec(indices.len() * total);
    let status = unsafe {
        multi_stark_cuda_mixed_lde_open_rows(
            ldes[0].device_id,
            flat.as_mut_ptr().cast(),
            handles.as_ptr(),
            handles.len(),
            max_height,
            device_indices.as_ptr(),
            device_indices.len(),
        )
    };
    check_cuda(status, "resident mixed LDE row batch opening");
    flat.chunks_exact(total)
        .map(|query| {
            let mut offset = 0;
            ldes.iter()
                .map(|lde| {
                    let row = query[offset..offset + lde.width()].to_vec();
                    offset += lde.width();
                    row
                })
                .collect()
        })
        .collect()
}

#[cfg(test)]
pub(crate) fn lde_interpolate_ext2(
    lde: &CudaLde,
    height: usize,
    inv_denoms: &[[Goldilocks; 2]],
    coset: &[Goldilocks],
    scale: [Goldilocks; 2],
    ext_w: Goldilocks,
) -> Vec<[Goldilocks; 2]> {
    assert_eq!(inv_denoms.len(), height);
    assert_eq!(coset.len(), height);
    let mut output = vec![[Goldilocks::ZERO; 2]; lde.width()];
    let one = [Goldilocks::ONE, Goldilocks::ZERO];
    let status = unsafe {
        multi_stark_cuda_lde_interpolate(
            lde.device_id,
            output.as_mut_ptr().cast(),
            lde.raw_handle(),
            height,
            inv_denoms.as_ptr().cast(),
            coset.as_ptr().cast(),
            one.as_ptr().cast(),
            raw_u64(ext_w),
        )
    };
    check_cuda(status, "resident LDE interpolation");
    for value in &mut output {
        let [a0, a1] = *value;
        *value = [
            a0 * scale[0] + ext_w * (a1 * scale[1]),
            a0 * scale[1] + a1 * scale[0],
        ];
    }
    output
}

pub(crate) struct CudaReducedOpening {
    device_id: i32,
    handle: NonNull<c_void>,
    height: usize,
    ext_degree: usize,
}
impl CudaReducedOpening {
    #[cfg(test)]
    pub(crate) fn new(device_id: i32, height: usize) -> Self {
        Self::new_with_degree(device_id, height, 2)
    }

    pub(crate) fn new_with_degree(device_id: i32, height: usize, ext_degree: usize) -> Self {
        assert!(ext_degree == 2 || ext_degree == 3);
        let mut handle = core::ptr::null_mut();
        let status = match ext_degree {
            2 => unsafe { multi_stark_cuda_reduced_create(device_id, &mut handle, height) },
            3 => unsafe { multi_stark_cuda_reduced_create_ext3(device_id, &mut handle, height) },
            _ => unreachable!(),
        };
        check_cuda(status, "reduced opening allocation");
        Self {
            device_id,
            handle: NonNull::new(handle).unwrap(),
            height,
            ext_degree,
        }
    }

    pub(crate) const fn height(&self) -> usize {
        self.height
    }

    #[cfg(test)]
    pub(crate) fn add_host(&mut self, values: &[[Goldilocks; 2]]) {
        assert_eq!(self.ext_degree, 2);
        self.add_host_flat(values.as_flattened());
    }

    pub(crate) fn add_host_flat(&mut self, values: &[Goldilocks]) {
        assert_eq!(values.len(), self.height * self.ext_degree);
        let status = match self.ext_degree {
            2 => unsafe {
                multi_stark_cuda_reduced_add_host(
                    self.device_id,
                    self.handle.as_ptr(),
                    values.as_ptr().cast(),
                    self.height,
                )
            },
            3 => unsafe {
                multi_stark_cuda_reduced_add_host_ext3(
                    self.device_id,
                    self.handle.as_ptr(),
                    values.as_ptr().cast(),
                    self.height,
                )
            },
            _ => unreachable!(),
        };
        check_cuda(status, "host reduced-opening accumulation")
    }
    #[cfg(test)]
    pub(crate) fn add(
        &mut self,
        lde: &CudaLde,
        inv: &[[Goldilocks; 2]],
        alpha: &[[Goldilocks; 2]],
        reduced_y: [Goldilocks; 2],
        offset: [Goldilocks; 2],
        ext_w: Goldilocks,
    ) {
        assert_eq!(self.ext_degree, 2);
        assert_eq!(inv.len(), self.height);
        assert_eq!(alpha.len(), lde.width());
        let status = unsafe {
            multi_stark_cuda_reduced_add(
                self.device_id,
                self.handle.as_ptr(),
                lde.raw_handle(),
                self.height,
                inv.as_ptr().cast(),
                alpha.as_ptr().cast(),
                reduced_y.as_ptr().cast(),
                offset.as_ptr().cast(),
                raw_u64(ext_w),
            )
        };
        check_cuda(status, "reduced opening accumulation")
    }
    #[cfg(test)]
    pub(crate) fn to_host(&self) -> Vec<[Goldilocks; 2]> {
        assert_eq!(self.ext_degree, 2);
        let mut out = vec![[Goldilocks::ZERO; 2]; self.height];
        let status = unsafe {
            multi_stark_cuda_reduced_copy(
                self.device_id,
                self.handle.as_ptr(),
                out.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "reduced opening copy");
        out
    }
    pub(crate) fn into_lde(self) -> CudaLde {
        let mut handle = core::ptr::null_mut();
        let status = unsafe {
            multi_stark_cuda_reduced_into_lde(self.device_id, &mut handle, self.handle.as_ptr())
        };
        check_cuda(status, "reduced opening to resident FRI codeword");
        CudaLde::from_raw(
            self.device_id,
            NonNull::new(handle).unwrap(),
            self.height,
            self.ext_degree,
        )
    }
}
impl Drop for CudaReducedOpening {
    fn drop(&mut self) {
        unsafe {
            let _ = multi_stark_cuda_reduced_destroy(self.device_id, self.handle.as_ptr());
        }
    }
}

#[repr(C)]
pub(crate) struct CudaInterpolationTask {
    pub(crate) lde: *const c_void,
    pub(crate) height: usize,
    pub(crate) inv_offset: usize,
    pub(crate) output_offset: usize,
    pub(crate) scale0: u64,
    pub(crate) scale1: u64,
}
#[repr(C)]
pub(crate) struct CudaInterpolationTaskExt3 {
    pub(crate) lde: *const c_void,
    pub(crate) height: usize,
    pub(crate) inv_offset: usize,
    pub(crate) output_offset: usize,
    pub(crate) scale0: u64,
    pub(crate) scale1: u64,
    pub(crate) scale2: u64,
}
#[repr(C)]
pub(crate) struct CudaReductionTask {
    pub(crate) reduced: *mut c_void,
    pub(crate) lde: *const c_void,
    pub(crate) height: usize,
    pub(crate) inv_offset: usize,
    pub(crate) y0: u64,
    pub(crate) y1: u64,
    pub(crate) offset0: u64,
    pub(crate) offset1: u64,
    pub(crate) row_start: usize,
}
#[repr(C)]
pub(crate) struct CudaReductionTaskExt3 {
    pub(crate) reduced: *mut c_void,
    pub(crate) lde: *const c_void,
    pub(crate) height: usize,
    pub(crate) inv_offset: usize,
    pub(crate) y0: u64,
    pub(crate) y1: u64,
    pub(crate) y2: u64,
    pub(crate) offset0: u64,
    pub(crate) offset1: u64,
    pub(crate) offset2: u64,
    pub(crate) row_start: usize,
}

pub(crate) enum CudaInterpolationTasks {
    Ext2(Vec<CudaInterpolationTask>),
    Ext3(Vec<CudaInterpolationTaskExt3>),
}
impl CudaInterpolationTasks {
    pub(crate) fn new(ext_degree: usize) -> Self {
        match ext_degree {
            2 => Self::Ext2(Vec::new()),
            3 => Self::Ext3(Vec::new()),
            _ => panic!("CUDA supports extension degrees 2 and 3"),
        }
    }
    pub(crate) fn push(
        &mut self,
        lde: &CudaLde,
        height: usize,
        inv_offset: usize,
        output_offset: usize,
        scale: &[Goldilocks],
    ) {
        match self {
            Self::Ext2(tasks) => {
                assert_eq!(scale.len(), 2);
                tasks.push(lde.interpolation_task(
                    height,
                    inv_offset,
                    output_offset,
                    [scale[0], scale[1]],
                ));
            }
            Self::Ext3(tasks) => {
                assert_eq!(scale.len(), 3);
                tasks.push(lde.interpolation_task_ext3(
                    height,
                    inv_offset,
                    output_offset,
                    [scale[0], scale[1], scale[2]],
                ));
            }
        }
    }
}

pub(crate) enum CudaReductionTasks {
    Ext2(Vec<CudaReductionTask>),
    Ext3(Vec<CudaReductionTaskExt3>),
}
impl CudaReductionTasks {
    pub(crate) fn new(ext_degree: usize) -> Self {
        match ext_degree {
            2 => Self::Ext2(Vec::new()),
            3 => Self::Ext3(Vec::new()),
            _ => panic!("CUDA supports extension degrees 2 and 3"),
        }
    }
    pub(crate) fn is_empty(&self) -> bool {
        match self {
            Self::Ext2(tasks) => tasks.is_empty(),
            Self::Ext3(tasks) => tasks.is_empty(),
        }
    }
    pub(crate) fn push(
        &mut self,
        target: &mut CudaReducedOpening,
        lde: &CudaLde,
        inv_offset: usize,
        y: &[Goldilocks],
        offset: &[Goldilocks],
    ) {
        match self {
            Self::Ext2(tasks) => {
                assert_eq!(target.ext_degree, 2);
                assert_eq!(y.len(), 2);
                assert_eq!(offset.len(), 2);
                tasks.push(target.reduction_task(
                    lde,
                    inv_offset,
                    [y[0], y[1]],
                    [offset[0], offset[1]],
                ));
            }
            Self::Ext3(tasks) => {
                assert_eq!(target.ext_degree, 3);
                assert_eq!(y.len(), 3);
                assert_eq!(offset.len(), 3);
                tasks.push(target.reduction_task_ext3(
                    lde,
                    inv_offset,
                    [y[0], y[1], y[2]],
                    [offset[0], offset[1], offset[2]],
                ));
            }
        }
    }
    /// Like [`Self::push`], for an LDE holding rows `row_start ..
    /// row_start + lde.height()` of the reduced opening's domain.
    pub(crate) fn push_rows(
        &mut self,
        target: &mut CudaReducedOpening,
        lde: &CudaLde,
        row_start: usize,
        inv_offset: usize,
        y: &[Goldilocks],
        offset: &[Goldilocks],
    ) {
        assert!(row_start + lde.height() <= target.height);
        self.push(target, lde, inv_offset, y, offset);
        match self {
            Self::Ext2(tasks) => {
                let task = tasks.last_mut().expect("task pushed");
                task.row_start = row_start;
                task.height = lde.height();
            }
            Self::Ext3(tasks) => {
                let task = tasks.last_mut().expect("task pushed");
                task.row_start = row_start;
                task.height = lde.height();
            }
        }
    }
}

pub(crate) struct CudaFriWorkspace {
    device_id: i32,
    handle: NonNull<c_void>,
    ext_degree: usize,
}
impl CudaFriWorkspace {
    pub(crate) fn new(
        device_id: i32,
        points: &[Goldilocks],
        counts: &[usize],
        coset: &[Goldilocks],
        ext_w: Goldilocks,
        ext_degree: usize,
    ) -> Self {
        assert!(ext_degree == 2 || ext_degree == 3);
        assert_eq!(points.len(), counts.len() * ext_degree);
        let mut handle = core::ptr::null_mut();
        let status = match ext_degree {
            2 => unsafe {
                multi_stark_cuda_fri_workspace_create(
                    device_id,
                    &mut handle,
                    points.as_ptr().cast(),
                    counts.as_ptr(),
                    counts.len(),
                    coset.as_ptr().cast(),
                    coset.len(),
                    raw_u64(ext_w),
                )
            },
            3 => unsafe {
                multi_stark_cuda_fri_workspace_create_ext3(
                    device_id,
                    &mut handle,
                    points.as_ptr().cast(),
                    counts.as_ptr(),
                    counts.len(),
                    coset.as_ptr().cast(),
                    coset.len(),
                )
            },
            _ => unreachable!(),
        };
        check_cuda(status, "FRI workspace allocation");
        Self {
            device_id,
            handle: NonNull::new(handle).unwrap(),
            ext_degree,
        }
    }
    pub(crate) fn interpolate(
        &mut self,
        tasks: &CudaInterpolationTasks,
        output_count: usize,
        ext_w: Goldilocks,
    ) -> Vec<Goldilocks> {
        let mut output = crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(
            output_count * self.ext_degree,
        );
        let status = match (self.ext_degree, tasks) {
            (2, CudaInterpolationTasks::Ext2(tasks)) => unsafe {
                multi_stark_cuda_fri_interpolate_batch(
                    self.device_id,
                    self.handle.as_ptr(),
                    output.as_mut_ptr().cast(),
                    output_count,
                    tasks.as_ptr().cast(),
                    tasks.len(),
                    raw_u64(ext_w),
                )
            },
            (3, CudaInterpolationTasks::Ext3(tasks)) => unsafe {
                multi_stark_cuda_fri_interpolate_batch_ext3(
                    self.device_id,
                    self.handle.as_ptr(),
                    output.as_mut_ptr().cast(),
                    output_count,
                    tasks.as_ptr().cast(),
                    tasks.len(),
                )
            },
            _ => panic!("FRI workspace extension degree mismatch"),
        };
        check_cuda(status, "batched FRI interpolation");
        output
    }

    pub(crate) fn reduce(
        &mut self,
        tasks: &CudaReductionTasks,
        alpha: &[Goldilocks],
        ext_w: Goldilocks,
    ) {
        assert_eq!(alpha.len() % self.ext_degree, 0);
        let alpha_count = alpha.len() / self.ext_degree;
        let status = match (self.ext_degree, tasks) {
            (2, CudaReductionTasks::Ext2(tasks)) => unsafe {
                multi_stark_cuda_fri_reduce_batch(
                    self.device_id,
                    self.handle.as_ptr(),
                    tasks.as_ptr().cast(),
                    tasks.len(),
                    alpha.as_ptr().cast(),
                    alpha_count,
                    raw_u64(ext_w),
                )
            },
            (3, CudaReductionTasks::Ext3(tasks)) => unsafe {
                multi_stark_cuda_fri_reduce_batch_ext3(
                    self.device_id,
                    self.handle.as_ptr(),
                    tasks.as_ptr().cast(),
                    tasks.len(),
                    alpha.as_ptr().cast(),
                    alpha_count,
                )
            },
            _ => panic!("FRI workspace extension degree mismatch"),
        };
        check_cuda(status, "batched FRI reduction")
    }

    /// Streams rows `0..polynomial_height` of a spilled matrix in bounded
    /// 64 MiB chunks into GPU memory and computes exact barycentric OOD
    /// interpolations at every point in `inv_offsets`/`scales`.
    pub(crate) fn interpolate_spilled(
        &mut self,
        spilled: &SpilledMatrix,
        polynomial_height: usize,
        inv_offsets: &[usize],
        scales_flat: &[Goldilocks],
        ext_w: Goldilocks,
    ) -> Vec<Goldilocks> {
        let num_points = inv_offsets.len();
        let width = spilled.width();
        assert_eq!(scales_flat.len(), num_points * self.ext_degree);
        if num_points == 0 || width == 0 {
            return Vec::new();
        }
        let output_count = num_points * width;
        let status = unsafe {
            multi_stark_cuda_fri_chunk_interp_begin(
                self.device_id,
                self.handle.as_ptr(),
                output_count,
            )
        };
        check_cuda(status, "chunked FRI interpolation begin");

        const FRI_STREAM_CHUNK_BYTES: usize = 128 << 20;
        let row_bytes = spilled.row_bytes().max(size_of::<u64>());
        let chunk_rows = (FRI_STREAM_CHUNK_BYTES / row_bytes).clamp(1, polynomial_height.max(1));
        let mut cur_buf = crate::hugepage::alloc_hugepage_zeroed_u64(chunk_rows * width);
        let mut next_buf = crate::hugepage::alloc_hugepage_zeroed_u64(chunk_rows * width);
        let first_rows = polynomial_height.min(chunk_rows);
        spilled.read_u64_rows_into(0, first_rows, &mut cur_buf[..first_rows * width]);
        let mut cur_start = 0usize;
        let mut cur_rows = first_rows;
        while cur_rows > 0 {
            let next_start = cur_start + cur_rows;
            let next_rows = polynomial_height.saturating_sub(next_start).min(chunk_rows);
            let cur_slice = &cur_buf[..cur_rows * width];
            let status = std::thread::scope(|s| {
                let prefetch = (next_rows > 0).then(|| {
                    let next_slice = &mut next_buf[..next_rows * width];
                    s.spawn(move || {
                        spilled.read_u64_rows_into(next_start, next_rows, next_slice);
                    })
                });
                let st = match self.ext_degree {
                    2 => unsafe {
                        multi_stark_cuda_fri_chunk_interp_add(
                            self.device_id,
                            self.handle.as_ptr(),
                            cur_slice.as_ptr(),
                            width,
                            cur_start,
                            cur_rows,
                            inv_offsets.as_ptr(),
                            num_points,
                        )
                    },
                    3 => unsafe {
                        multi_stark_cuda_fri_chunk_interp_add_ext3(
                            self.device_id,
                            self.handle.as_ptr(),
                            cur_slice.as_ptr(),
                            width,
                            cur_start,
                            cur_rows,
                            inv_offsets.as_ptr(),
                            num_points,
                        )
                    },
                    _ => unreachable!(),
                };
                if let Some(h) = prefetch {
                    h.join()
                        .expect("spilled FRI interpolation prefetch panicked");
                }
                st
            });
            check_cuda(status, "chunked FRI interpolation add");
            core::mem::swap(&mut cur_buf, &mut next_buf);
            cur_start = next_start;
            cur_rows = next_rows;
        }

        let mut output = crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(
            output_count * self.ext_degree,
        );
        let status = match self.ext_degree {
            2 => unsafe {
                multi_stark_cuda_fri_chunk_interp_finish(
                    self.device_id,
                    self.handle.as_ptr(),
                    output.as_mut_ptr().cast(),
                    width,
                    scales_flat.as_ptr().cast(),
                    num_points,
                    raw_u64(ext_w),
                )
            },
            3 => unsafe {
                multi_stark_cuda_fri_chunk_interp_finish_ext3(
                    self.device_id,
                    self.handle.as_ptr(),
                    output.as_mut_ptr().cast(),
                    width,
                    scales_flat.as_ptr().cast(),
                    num_points,
                )
            },
            _ => unreachable!(),
        };
        check_cuda(status, "chunked FRI interpolation finish");
        output
    }

    /// Generates rows `0..polynomial_height` of `generator` directly into VRAM
    /// in bounded 64 MiB tiles and computes exact barycentric evaluations at
    /// `inv_offsets`/`scales_flat`, avoiding host trace downloads.
    pub(crate) fn interpolate_generated(
        &mut self,
        generator: &dyn crate::witness::TraceGenerator<Goldilocks>,
        polynomial_height: usize,
        inv_offsets: &[usize],
        scales_flat: &[Goldilocks],
        ext_w: Goldilocks,
    ) -> Result<Vec<Goldilocks>, String> {
        let num_points = inv_offsets.len();
        let width = generator.width();
        assert_eq!(scales_flat.len(), num_points * self.ext_degree);
        if num_points == 0 || width == 0 || polynomial_height == 0 {
            return Ok(Vec::new());
        }
        let output_count = num_points * width;
        let status = unsafe {
            multi_stark_cuda_fri_chunk_interp_begin(
                self.device_id,
                self.handle.as_ptr(),
                output_count,
            )
        };
        if status != 0 {
            return Err(format!(
                "chunked generated interp begin failed: CUDA error {status}"
            ));
        }

        const PIN_GPU_CHUNK_BYTES: usize = 64 << 20;
        let row_bytes = width.saturating_mul(size_of::<u64>()).max(size_of::<u64>());
        let chunk_rows = (PIN_GPU_CHUNK_BYTES / row_bytes).clamp(1, polynomial_height);

        let mut row_start = 0usize;
        while row_start < polynomial_height {
            let row_count = (polynomial_height - row_start).min(chunk_rows);
            let elements = row_count * width;
            let mut dev_ptr = core::ptr::null_mut();
            let prep = unsafe {
                multi_stark_cuda_fri_chunk_buf_prepare(
                    self.device_id,
                    self.handle.as_ptr(),
                    elements,
                    &mut dev_ptr,
                )
            };
            if prep != 0 || dev_ptr.is_null() {
                return Err(format!(
                    "chunked generated buf prepare failed: CUDA error {prep}"
                ));
            }
            generator.write_device_rows(DeviceTraceView {
                device_id: self.device_id,
                output: dev_ptr,
                first: row_start,
                rows: row_count,
                width,
                _borrow: core::marker::PhantomData,
            })?;
            let add_st = match self.ext_degree {
                2 => unsafe {
                    multi_stark_cuda_fri_chunk_interp_add_device(
                        self.device_id,
                        self.handle.as_ptr(),
                        width,
                        row_start,
                        row_count,
                        inv_offsets.as_ptr(),
                        num_points,
                    )
                },
                3 => unsafe {
                    multi_stark_cuda_fri_chunk_interp_add_device_ext3(
                        self.device_id,
                        self.handle.as_ptr(),
                        width,
                        row_start,
                        row_count,
                        inv_offsets.as_ptr(),
                        num_points,
                    )
                },
                _ => unreachable!(),
            };
            if add_st != 0 {
                return Err(format!(
                    "chunked generated interp add failed: CUDA error {add_st}"
                ));
            }
            row_start += row_count;
        }

        let mut output = crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(
            output_count * self.ext_degree,
        );
        let fin_st = match self.ext_degree {
            2 => unsafe {
                multi_stark_cuda_fri_chunk_interp_finish(
                    self.device_id,
                    self.handle.as_ptr(),
                    output.as_mut_ptr().cast(),
                    width,
                    scales_flat.as_ptr().cast(),
                    num_points,
                    raw_u64(ext_w),
                )
            },
            3 => unsafe {
                multi_stark_cuda_fri_chunk_interp_finish_ext3(
                    self.device_id,
                    self.handle.as_ptr(),
                    output.as_mut_ptr().cast(),
                    width,
                    scales_flat.as_ptr().cast(),
                    num_points,
                )
            },
            _ => unreachable!(),
        };
        if fin_st != 0 {
            return Err(format!(
                "chunked generated interp finish failed: CUDA error {fin_st}"
            ));
        }
        Ok(output)
    }

    /// Streams rows `0..spilled.height()` of a spilled matrix in bounded
    /// 64 MiB chunks into GPU memory and accumulates reduced FRI openings into
    /// `target` for every point in `inv_offsets`/`reduced_ys_flat`/`alpha_offsets_flat`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn reduce_spilled(
        &mut self,
        target: &mut CudaReducedOpening,
        spilled: &SpilledMatrix,
        inv_offsets: &[usize],
        reduced_ys_flat: &[Goldilocks],
        alpha_offsets_flat: &[Goldilocks],
        col_weights_flat: &[Goldilocks],
        ext_w: Goldilocks,
    ) {
        let num_points = inv_offsets.len();
        let width = spilled.width();
        let height = spilled.height();
        assert_eq!(target.ext_degree, self.ext_degree);
        assert_eq!(target.height, height);
        assert_eq!(reduced_ys_flat.len(), num_points * self.ext_degree);
        assert_eq!(alpha_offsets_flat.len(), num_points * self.ext_degree);
        assert_eq!(col_weights_flat.len() % self.ext_degree, 0);
        if num_points == 0 || width == 0 {
            return;
        }
        const FRI_STREAM_CHUNK_BYTES: usize = 128 << 20;
        let alpha_count = col_weights_flat.len() / self.ext_degree;
        let row_bytes = spilled.row_bytes().max(size_of::<u64>());
        let chunk_rows = (FRI_STREAM_CHUNK_BYTES / row_bytes).clamp(1, height.max(1));
        let mut cur_buf = crate::hugepage::alloc_hugepage_zeroed_u64(chunk_rows * width);
        let mut next_buf = crate::hugepage::alloc_hugepage_zeroed_u64(chunk_rows * width);
        let first_rows = height.min(chunk_rows);
        spilled.read_u64_rows_into(0, first_rows, &mut cur_buf[..first_rows * width]);
        let mut cur_start = 0usize;
        let mut cur_rows = first_rows;
        let mut upload_alpha = true;
        while cur_rows > 0 {
            let next_start = cur_start + cur_rows;
            let next_rows = height.saturating_sub(next_start).min(chunk_rows);
            let cur_slice = &cur_buf[..cur_rows * width];
            let status = std::thread::scope(|s| {
                let prefetch = (next_rows > 0).then(|| {
                    let next_slice = &mut next_buf[..next_rows * width];
                    s.spawn(move || {
                        spilled.read_u64_rows_into(next_start, next_rows, next_slice);
                    })
                });
                let st = match self.ext_degree {
                    2 => unsafe {
                        multi_stark_cuda_fri_reduce_chunk(
                            self.device_id,
                            self.handle.as_ptr(),
                            target.handle.as_ptr(),
                            cur_slice.as_ptr(),
                            width,
                            cur_start,
                            cur_rows,
                            inv_offsets.as_ptr(),
                            reduced_ys_flat.as_ptr().cast(),
                            alpha_offsets_flat.as_ptr().cast(),
                            num_points,
                            col_weights_flat.as_ptr().cast(),
                            alpha_count,
                            upload_alpha,
                            raw_u64(ext_w),
                        )
                    },
                    3 => unsafe {
                        multi_stark_cuda_fri_reduce_chunk_ext3(
                            self.device_id,
                            self.handle.as_ptr(),
                            target.handle.as_ptr(),
                            cur_slice.as_ptr(),
                            width,
                            cur_start,
                            cur_rows,
                            inv_offsets.as_ptr(),
                            reduced_ys_flat.as_ptr().cast(),
                            alpha_offsets_flat.as_ptr().cast(),
                            num_points,
                            col_weights_flat.as_ptr().cast(),
                            alpha_count,
                            upload_alpha,
                        )
                    },
                    _ => unreachable!(),
                };
                if let Some(h) = prefetch {
                    h.join().expect("spilled FRI reduction prefetch panicked");
                }
                st
            });
            check_cuda(status, "chunked FRI reduction");
            upload_alpha = false;
            core::mem::swap(&mut cur_buf, &mut next_buf);
            cur_start = next_start;
            cur_rows = next_rows;
        }
    }
}
impl Drop for CudaFriWorkspace {
    fn drop(&mut self) {
        unsafe {
            let _ = multi_stark_cuda_fri_workspace_destroy(self.device_id, self.handle.as_ptr());
        }
    }
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn lookup_lde_resident(
    dft: &CudaDft,
    multiplicities: &[Goldilocks],
    args: &[Goldilocks],
    arg_offsets: &[usize],
    height: usize,
    num_lookups: usize,
    group_size: usize,
    beta: &[Goldilocks],
    gamma: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    log_blowup: usize,
) -> (CudaLde, Vec<Goldilocks>) {
    lookup_lde_resident_inner(
        dft,
        multiplicities,
        args,
        arg_offsets,
        height,
        num_lookups,
        group_size,
        beta,
        gamma,
        ext_w,
        ext_degree,
        log_blowup,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn lookup_scan_resident(
    dft: &CudaDft,
    multiplicities: &[Goldilocks],
    args: &[Goldilocks],
    arg_offsets: &[usize],
    height: usize,
    num_lookups: usize,
    group_size: usize,
    beta: &[Goldilocks],
    gamma: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    log_blowup: usize,
) -> (CudaLde, Vec<Goldilocks>) {
    lookup_lde_resident_inner(
        dft,
        multiplicities,
        args,
        arg_offsets,
        height,
        num_lookups,
        group_size,
        beta,
        gamma,
        ext_w,
        ext_degree,
        log_blowup,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn lookup_lde_resident_inner(
    dft: &CudaDft,
    multiplicities: &[Goldilocks],
    args: &[Goldilocks],
    arg_offsets: &[usize],
    height: usize,
    num_lookups: usize,
    group_size: usize,
    beta: &[Goldilocks],
    gamma: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    log_blowup: usize,
    run_lde: bool,
) -> (CudaLde, Vec<Goldilocks>) {
    let _span = tracing::info_span!(
        "cuda/lookup_lde",
        path = if run_lde { "direct" } else { "direct_scan" },
        device = dft.device_id,
        height,
        num_lookups,
        group_size,
        added_bits = log_blowup
    )
    .entered();
    assert!(ext_degree == 2 || ext_degree == 3);
    assert_eq!(beta.len(), ext_degree);
    assert_eq!(gamma.len(), ext_degree);
    assert!((1..=8).contains(&group_size));
    assert_eq!(arg_offsets.len(), num_lookups + 1);
    assert_eq!(arg_offsets.first(), Some(&0));
    assert!(arg_offsets.windows(2).all(|pair| pair[0] <= pair[1]));
    if num_lookups == 0 {
        let extended_height = height << log_blowup;
        let mut handle = core::ptr::null_mut();
        let status = unsafe {
            multi_stark_cuda_zero_lde_create(
                dft.device_id,
                &mut handle,
                extended_height,
                ext_degree,
            )
        };
        check_cuda(status, "zero lookup LDE");
        return (
            CudaLde::from_raw(
                dft.device_id,
                NonNull::new(handle).expect("CUDA returned a null zero LDE"),
                extended_height,
                ext_degree,
            ),
            vec![Goldilocks::ZERO; ext_degree],
        );
    }
    let slots = num_lookups.div_ceil(group_size.max(1));
    let args_width = *arg_offsets.last().unwrap();
    assert_eq!(multiplicities.len(), height * num_lookups);
    assert_eq!(args.len(), height * args_width);
    let extended_height = height << log_blowup;
    let plan = run_lde.then(|| {
        dft.lde_plan(
            height,
            ext_degree * num_lookups.div_ceil(group_size),
            log_blowup,
            Goldilocks::GENERATOR,
        )
    });
    let plan_ptr = plan
        .as_ref()
        .map_or(core::ptr::null(), |p| core::ptr::from_ref(p.raw()));
    let mut tail = vec![Goldilocks::ZERO; 2 * ext_degree];
    let mut handle = core::ptr::null_mut();
    let status = match ext_degree {
        2 => unsafe {
            multi_stark_cuda_lookup_lde(
                dft.device_id,
                &mut handle,
                tail.as_mut_ptr().cast(),
                multiplicities.as_ptr().cast(),
                args.as_ptr().cast(),
                arg_offsets.as_ptr(),
                height,
                num_lookups,
                args_width,
                group_size.max(1),
                beta.as_ptr().cast(),
                gamma.as_ptr().cast(),
                raw_u64(ext_w),
                log_blowup,
                plan_ptr,
            )
        },
        3 => unsafe {
            multi_stark_cuda_lookup_lde_ext3(
                dft.device_id,
                &mut handle,
                tail.as_mut_ptr().cast(),
                multiplicities.as_ptr().cast(),
                args.as_ptr().cast(),
                arg_offsets.as_ptr(),
                height,
                num_lookups,
                args_width,
                group_size.max(1),
                beta.as_ptr().cast(),
                gamma.as_ptr().cast(),
                log_blowup,
                plan_ptr,
            )
        },
        _ => unreachable!(),
    };
    check_cuda(status, "resident CUDA lookup LDE");
    let total = (0..ext_degree)
        .map(|c| tail[c] + tail[ext_degree + c])
        .collect();
    (
        CudaLde::from_raw(
            dft.device_id,
            NonNull::new(handle).expect("CUDA returned a null lookup LDE"),
            extended_height,
            ext_degree * slots,
        ),
        total,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn lookup_lde_resident_partitioned(
    dft: &CudaDft,
    multiplicities: &[Goldilocks],
    args: &[Goldilocks],
    arg_offsets: &[usize],
    height: usize,
    num_lookups: usize,
    group_size: usize,
    beta: &[Goldilocks],
    gamma: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    log_blowup: usize,
    cpu_deltas: impl Fn(core::ops::Range<usize>) -> Vec<Goldilocks> + Sync,
) -> (CudaLde, Vec<Goldilocks>) {
    let _span = tracing::info_span!(
        "cuda/lookup_lde",
        path = "partitioned",
        device = dft.device_id,
        height,
        num_lookups,
        group_size,
        added_bits = log_blowup
    )
    .entered();
    assert!(ext_degree == 2 || ext_degree == 3);
    assert_eq!(beta.len(), ext_degree);
    assert_eq!(gamma.len(), ext_degree);
    assert!((1..=8).contains(&group_size));
    assert_eq!(arg_offsets.len(), num_lookups + 1);
    assert_eq!(arg_offsets.first(), Some(&0));
    assert!(arg_offsets.windows(2).all(|pair| pair[0] <= pair[1]));
    assert!(num_lookups != 0);
    let slots = num_lookups.div_ceil(group_size);
    let args_width = *arg_offsets.last().unwrap();
    assert_eq!(multiplicities.len(), height * num_lookups);
    assert_eq!(args.len(), height * args_width);
    let extended_height = height << log_blowup;
    let plan = dft.lde_plan(
        height,
        ext_degree * num_lookups.div_ceil(group_size),
        log_blowup,
        Goldilocks::GENERATOR,
    );
    let total_started = std::time::Instant::now();
    let create_started = std::time::Instant::now();
    let mut pending_handle = core::ptr::null_mut();
    let status = match ext_degree {
        2 => unsafe {
            multi_stark_cuda_lookup_lde_begin_partitioned(
                dft.device_id,
                &mut pending_handle,
                arg_offsets.as_ptr(),
                height,
                num_lookups,
                args_width,
                group_size,
                log_blowup,
            )
        },
        3 => unsafe {
            multi_stark_cuda_lookup_lde_begin_partitioned_ext3(
                dft.device_id,
                &mut pending_handle,
                arg_offsets.as_ptr(),
                height,
                num_lookups,
                args_width,
                group_size,
                log_blowup,
            )
        },
        _ => unreachable!(),
    };
    check_cuda(status, "create partitioned CUDA lookup");
    let create_elapsed = create_started.elapsed();
    let pending_handle =
        NonNull::new(pending_handle).expect("CUDA returned a null partitioned lookup handle");
    struct PendingGuard {
        device_id: i32,
        handle: Option<NonNull<c_void>>,
    }
    impl Drop for PendingGuard {
        fn drop(&mut self) {
            if let Some(handle) = self.handle {
                unsafe {
                    let _ = multi_stark_cuda_lookup_lde_cancel_partitioned(
                        self.device_id,
                        handle.as_ptr(),
                    );
                }
            }
        }
    }
    let mut pending = PendingGuard {
        device_id: dft.device_id,
        handle: Some(pending_handle),
    };

    const ROWS_PER_CHUNK: usize = 1 << 16;
    let chunk_count = height.div_ceil(ROWS_PER_CHUNK);
    let remaining = std::sync::Mutex::new((0usize, chunk_count));
    let (cpu_chunks, cpu_elapsed, gpu_chunks, gpu_elapsed) = std::thread::scope(|scope| {
        let raw_pending = pending_handle.as_ptr() as usize;
        let gpu_remaining = &remaining;
        let device_id = dft.device_id;
        let ext_w = raw_u64(ext_w);
        let gpu_started = std::time::Instant::now();
        let gpu_worker = scope.spawn(move || {
            let mut chunks = 0usize;
            loop {
                let chunk = {
                    let mut remaining = gpu_remaining.lock().expect("lookup scheduler poisoned");
                    if remaining.0 == remaining.1 {
                        None
                    } else {
                        remaining.1 -= 1;
                        Some(remaining.1)
                    }
                };
                let Some(chunk) = chunk else { break };
                let row_start = chunk * ROWS_PER_CHUNK;
                let rows = (height - row_start).min(ROWS_PER_CHUNK);
                let status = match ext_degree {
                    2 => unsafe {
                        multi_stark_cuda_lookup_lde_gpu_rows_partitioned(
                            device_id,
                            raw_pending as *mut c_void,
                            multiplicities.as_ptr().cast(),
                            args.as_ptr().cast(),
                            row_start,
                            rows,
                            beta.as_ptr().cast(),
                            gamma.as_ptr().cast(),
                            ext_w,
                        )
                    },
                    3 => unsafe {
                        multi_stark_cuda_lookup_lde_gpu_rows_partitioned_ext3(
                            device_id,
                            raw_pending as *mut c_void,
                            multiplicities.as_ptr().cast(),
                            args.as_ptr().cast(),
                            row_start,
                            rows,
                            beta.as_ptr().cast(),
                            gamma.as_ptr().cast(),
                        )
                    },
                    _ => unreachable!(),
                };
                check_cuda(status, "partitioned CUDA lookup chunk");
                chunks += 1;
            }
            (chunks, gpu_started.elapsed())
        });

        let cpu_started = std::time::Instant::now();
        let mut cpu_chunks = 0usize;
        loop {
            let chunk = {
                let mut remaining = remaining.lock().expect("lookup scheduler poisoned");
                if remaining.0 == remaining.1 {
                    None
                } else {
                    let chunk = remaining.0;
                    remaining.0 += 1;
                    Some(chunk)
                }
            };
            let Some(chunk) = chunk else { break };
            let row_start = chunk * ROWS_PER_CHUNK;
            let rows = (height - row_start).min(ROWS_PER_CHUNK);
            let values = cpu_deltas(row_start..row_start + rows);
            assert_eq!(values.len(), rows * slots * ext_degree);
            let status = match ext_degree {
                2 => unsafe {
                    multi_stark_cuda_lookup_lde_cpu_rows_partitioned(
                        dft.device_id,
                        pending_handle.as_ptr(),
                        values.as_ptr().cast(),
                        row_start,
                        rows,
                    )
                },
                3 => unsafe {
                    multi_stark_cuda_lookup_lde_cpu_rows_partitioned_ext3(
                        dft.device_id,
                        pending_handle.as_ptr(),
                        values.as_ptr().cast(),
                        row_start,
                        rows,
                    )
                },
                _ => unreachable!(),
            };
            check_cuda(status, "upload partitioned CPU lookup chunk");
            cpu_chunks += 1;
        }
        let cpu_elapsed = cpu_started.elapsed();
        let (gpu_chunks, gpu_elapsed) = gpu_worker
            .join()
            .expect("partitioned GPU lookup worker panicked");
        (cpu_chunks, cpu_elapsed, gpu_chunks, gpu_elapsed)
    });

    let finish_started = std::time::Instant::now();
    let mut handle = core::ptr::null_mut();
    let mut tail = vec![Goldilocks::ZERO; 2 * ext_degree];
    let status = match ext_degree {
        2 => unsafe {
            multi_stark_cuda_lookup_lde_finish_partitioned(
                dft.device_id,
                pending_handle.as_ptr(),
                &mut handle,
                tail.as_mut_ptr().cast(),
                plan.raw(),
            )
        },
        3 => unsafe {
            multi_stark_cuda_lookup_lde_finish_partitioned_ext3(
                dft.device_id,
                pending_handle.as_ptr(),
                &mut handle,
                tail.as_mut_ptr().cast(),
                plan.raw(),
            )
        },
        _ => unreachable!(),
    };
    pending.handle = None;
    check_cuda(status, "partitioned CUDA lookup finish");
    let total = (0..ext_degree)
        .map(|c| tail[c] + tail[ext_degree + c])
        .collect();
    let result = (
        CudaLde::from_raw(
            dft.device_id,
            NonNull::new(handle).expect("CUDA returned a null lookup LDE"),
            extended_height,
            ext_degree * slots,
        ),
        total,
    );
    if memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] cooperative lookup: cpu_chunks={cpu_chunks}/{chunk_count} cpu={:.3}s gpu_chunks={gpu_chunks}/{chunk_count} gpu={:.3}s create={:.3}s finish={:.3}s total={:.3}s",
            cpu_elapsed.as_secs_f64(),
            gpu_elapsed.as_secs_f64(),
            create_elapsed.as_secs_f64(),
            finish_started.elapsed().as_secs_f64(),
            total_started.elapsed().as_secs_f64()
        );
    }
    result
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn lookup_graph_lde_resident(
    dft: &CudaDft,
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<(&CudaLde, Option<&RowMajorMatrix<Goldilocks>>)>,
    main: &CudaLde,
    height: usize,
    group_size: usize,
    beta: &[Goldilocks],
    gamma: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    log_blowup: usize,
) -> Option<(CudaLde, Vec<Goldilocks>)> {
    lookup_graph_lde_resident_inner(
        dft,
        graph,
        preprocessed,
        main,
        height,
        group_size,
        beta,
        gamma,
        ext_w,
        ext_degree,
        log_blowup,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn lookup_graph_scan_resident(
    dft: &CudaDft,
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<(&CudaLde, Option<&RowMajorMatrix<Goldilocks>>)>,
    main: &CudaLde,
    height: usize,
    group_size: usize,
    beta: &[Goldilocks],
    gamma: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    log_blowup: usize,
) -> Option<(CudaLde, Vec<Goldilocks>)> {
    lookup_graph_lde_resident_inner(
        dft,
        graph,
        preprocessed,
        main,
        height,
        group_size,
        beta,
        gamma,
        ext_w,
        ext_degree,
        log_blowup,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn lookup_graph_lde_resident_inner(
    dft: &CudaDft,
    graph: &ConstraintGraph<Goldilocks>,
    preprocessed: Option<(&CudaLde, Option<&RowMajorMatrix<Goldilocks>>)>,
    main: &CudaLde,
    height: usize,
    group_size: usize,
    beta: &[Goldilocks],
    gamma: &[Goldilocks],
    ext_w: Goldilocks,
    ext_degree: usize,
    log_blowup: usize,
    run_lde: bool,
) -> Option<(CudaLde, Vec<Goldilocks>)> {
    assert!(ext_degree == 2 || ext_degree == 3);
    assert_eq!(beta.len(), ext_degree);
    assert_eq!(gamma.len(), ext_degree);
    assert!((1..=8).contains(&group_size));
    let _span = tracing::info_span!(
        "cuda/lookup_lde",
        path = if run_lde { "graph" } else { "graph_scan" },
        device = dft.device_id,
        height,
        num_lookups = graph.lookups.len(),
        group_size,
        added_bits = log_blowup
    )
    .entered();
    if let Some((lde, Some(host))) = preprocessed {
        assert_eq!(host.height(), height, "preprocessed host trace height");
        assert_eq!(host.width(), lde.width, "preprocessed host trace width");
    }
    let encoded = encode_lookup_nodes(graph)?;
    let num_lookups = encoded.lookups.len();
    let groups = num_lookups.div_ceil(group_size.max(1));
    let extended_height = height << log_blowup;
    let plan = run_lde.then(|| {
        dft.lde_plan(
            height,
            ext_degree * num_lookups.div_ceil(group_size),
            log_blowup,
            Goldilocks::GENERATOR,
        )
    });
    let plan_ptr = plan
        .as_ref()
        .map_or(core::ptr::null(), |p| core::ptr::from_ref(p.raw()));
    let mut tail = vec![Goldilocks::ZERO; 2 * ext_degree];
    let mut handle = core::ptr::null_mut();
    let preprocessed_ptr = preprocessed.map_or(core::ptr::null(), |(lde, _)| lde.raw_handle());
    let preprocessed_host_ptr = preprocessed
        .and_then(|(_, host)| host)
        .map_or(core::ptr::null(), |host| host.values.as_ptr().cast());
    let status = match ext_degree {
        2 => unsafe {
            multi_stark_cuda_lookup_graph_lde(
                dft.device_id,
                &mut handle,
                tail.as_mut_ptr().cast(),
                encoded.nodes.as_ptr().cast(),
                encoded.nodes.len(),
                encoded.slot_count,
                encoded.lookups.as_ptr().cast(),
                encoded.lookups.len(),
                encoded.args.as_ptr(),
                encoded.args.len(),
                preprocessed_ptr,
                preprocessed_host_ptr,
                main.raw_handle(),
                group_size.max(1),
                beta.as_ptr().cast(),
                gamma.as_ptr().cast(),
                raw_u64(ext_w),
                log_blowup,
                plan_ptr,
            )
        },
        3 => unsafe {
            multi_stark_cuda_lookup_graph_lde_ext3(
                dft.device_id,
                &mut handle,
                tail.as_mut_ptr().cast(),
                encoded.nodes.as_ptr().cast(),
                encoded.nodes.len(),
                encoded.slot_count,
                encoded.lookups.as_ptr().cast(),
                encoded.lookups.len(),
                encoded.args.as_ptr(),
                encoded.args.len(),
                preprocessed_ptr,
                preprocessed_host_ptr,
                main.raw_handle(),
                group_size.max(1),
                beta.as_ptr().cast(),
                gamma.as_ptr().cast(),
                log_blowup,
                plan_ptr,
            )
        },
        _ => unreachable!(),
    };
    check_cuda(status, "resident CUDA graph lookup LDE");
    let total = (0..ext_degree)
        .map(|c| tail[c] + tail[ext_degree + c])
        .collect();
    Some((
        CudaLde::from_raw(
            dft.device_id,
            NonNull::new(handle).expect("CUDA returned a null graph lookup LDE"),
            extended_height,
            ext_degree * groups,
        ),
        total,
    ))
}

impl CudaLde {
    pub(crate) fn interpolation_task(
        &self,
        height: usize,
        inv_offset: usize,
        output_offset: usize,
        scale: [Goldilocks; 2],
    ) -> CudaInterpolationTask {
        CudaInterpolationTask {
            lde: self.raw_handle(),
            height,
            inv_offset,
            output_offset,
            scale0: raw_u64(scale[0]),
            scale1: raw_u64(scale[1]),
        }
    }

    pub(crate) fn interpolation_task_ext3(
        &self,
        height: usize,
        inv_offset: usize,
        output_offset: usize,
        scale: [Goldilocks; 3],
    ) -> CudaInterpolationTaskExt3 {
        CudaInterpolationTaskExt3 {
            lde: self.raw_handle(),
            height,
            inv_offset,
            output_offset,
            scale0: raw_u64(scale[0]),
            scale1: raw_u64(scale[1]),
            scale2: raw_u64(scale[2]),
        }
    }
}
impl CudaReducedOpening {
    pub(crate) fn reduction_task(
        &mut self,
        lde: &CudaLde,
        inv_offset: usize,
        y: [Goldilocks; 2],
        offset: [Goldilocks; 2],
    ) -> CudaReductionTask {
        CudaReductionTask {
            reduced: self.handle.as_ptr(),
            lde: lde.raw_handle(),
            height: self.height,
            inv_offset,
            y0: raw_u64(y[0]),
            y1: raw_u64(y[1]),
            offset0: raw_u64(offset[0]),
            offset1: raw_u64(offset[1]),
            row_start: 0,
        }
    }

    pub(crate) fn reduction_task_ext3(
        &mut self,
        lde: &CudaLde,
        inv_offset: usize,
        y: [Goldilocks; 3],
        offset: [Goldilocks; 3],
    ) -> CudaReductionTaskExt3 {
        CudaReductionTaskExt3 {
            reduced: self.handle.as_ptr(),
            lde: lde.raw_handle(),
            height: self.height,
            inv_offset,
            y0: raw_u64(y[0]),
            y1: raw_u64(y[1]),
            y2: raw_u64(y[2]),
            offset0: raw_u64(offset[0]),
            offset1: raw_u64(offset[1]),
            offset2: raw_u64(offset[2]),
            row_start: 0,
        }
    }
}

/// Content key for deduplicating identical large host matrices prior to
/// computing identical coset LDEs. Returns `None` for small matrices where the
/// hashing overhead outweighs sharing.
pub(crate) fn dedup_matrix_key<F: PrimeField64 + Sync>(
    shift: F,
    matrix: &RowMajorMatrix<F>,
) -> Option<(usize, usize, u64, [u8; 32])> {
    const MIN_DEDUP_ELEMS: usize = 1 << 14;
    if matrix.values.len() < MIN_DEDUP_ELEMS {
        return None;
    }
    const CHUNK_ELEMS: usize = 1 << 18;
    let chunk_hashes: Vec<[u8; 32]> = matrix
        .values
        .par_chunks(CHUNK_ELEMS)
        .map(|chunk| {
            let mut h = blake3::Hasher::new();
            for v in chunk {
                h.update(&v.as_canonical_u64().to_le_bytes());
            }
            *h.finalize().as_bytes()
        })
        .collect();
    let mut root = blake3::Hasher::new();
    root.update(&(matrix.height() as u64).to_le_bytes());
    root.update(&(matrix.width() as u64).to_le_bytes());
    for ch in &chunk_hashes {
        root.update(ch);
    }
    Some((
        matrix.height(),
        matrix.width(),
        shift.as_canonical_u64(),
        *root.finalize().as_bytes(),
    ))
}

impl TwoAdicSubgroupDft<Goldilocks> for CudaDft {
    type Evaluations = BitReversedMatrixView<RowMajorMatrix<Goldilocks>>;

    fn dft_batch(&self, mut matrix: RowMajorMatrix<Goldilocks>) -> Self::Evaluations {
        let height = matrix.height();
        let width = matrix.width();
        Self::validate_dimensions(height, width);
        let _span = tracing::info_span!(
            "cuda/dft_batch",
            device = self.device_id,
            height,
            width,
            backend = if height == 1 || width == 0 {
                "noop"
            } else if Self::use_cuda_dft(height, width) {
                "sppark"
            } else {
                "cpu"
            }
        )
        .entered();
        if height == 1 || width == 0 {
            return BitReversalPerm::new_view(matrix);
        }
        if !Self::use_cuda_dft(height, width) {
            return self.cpu.dft_batch(matrix);
        }

        let plan = self.forward_plan(height, width);
        // SAFETY: Goldilocks is repr(transparent) over u64 (asserted above),
        // every u64 bit pattern is a valid Goldilocks value, all buffers have
        // the element counts implied by height/width, and the FFI call is
        // synchronous so the matrix and transform plan outlive device use.
        let status = unsafe {
            multi_stark_cuda_dft_batch(
                self.device_id,
                matrix.values.as_mut_ptr().cast(),
                height,
                width,
                plan.raw(),
            )
        };
        check_cuda(status, "batched DFT");

        // The CUDA transform writes bit-reversed rows. Wrap that storage so
        // callers observe the natural-order evaluations required by the trait.
        BitReversalPerm::new_view(matrix)
    }

    fn coset_lde_batch(
        &self,
        matrix: RowMajorMatrix<Goldilocks>,
        added_bits: usize,
        shift: Goldilocks,
    ) -> Self::Evaluations {
        let height = matrix.height();
        let width = matrix.width();
        Self::validate_dimensions(height, width);
        let extended_height = height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        Self::validate_dimensions(extended_height, width);
        let _span = tracing::info_span!(
            "cuda/coset_lde_batch",
            device = self.device_id,
            height,
            width,
            added_bits,
            backend = if width == 0 {
                "noop"
            } else if height > 1 && Self::use_cuda_coset_lde(extended_height, width) {
                "sppark"
            } else {
                "cpu"
            }
        )
        .entered();

        if width == 0 {
            return BitReversalPerm::new_view(RowMajorMatrix::new(Vec::new(), width));
        }
        if height == 1 {
            let mut values =
                crate::hugepage::alloc_hugepage_vec_with_capacity(extended_height * width);
            for _ in 0..extended_height {
                values.extend_from_slice(&matrix.values);
            }
            return BitReversalPerm::new_view(RowMajorMatrix::new(values, width));
        }
        if !Self::use_cuda_coset_lde(extended_height, width) {
            return self.cpu.coset_lde_batch(matrix, added_bits, shift);
        }

        let plan = self.lde_plan(height, width, added_bits, shift);
        let mut output =
            crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(extended_height * width);

        // SAFETY: the input/output and cached tables have the exact lengths
        // implied by the dimensions, their Goldilocks storage is u64-compatible,
        // and the FFI call completes before any borrowed buffer is released.
        let status = unsafe {
            multi_stark_cuda_coset_lde_batch(
                self.device_id,
                output.as_mut_ptr().cast(),
                matrix.values.as_ptr().cast(),
                height,
                width,
                added_bits,
                plan.raw(),
            )
        };
        check_cuda(status, "coset LDE");

        BitReversalPerm::new_view(RowMajorMatrix::new(output, width))
    }
}

#[inline]
fn raw_u64(value: Goldilocks) -> u64 {
    value.as_canonical_u64()
}

/// The most stage-one LDEs a commitment builds concurrently, each on its own
/// Rayon worker stream. The bound keeps pageable upload staging within the
/// driver's reliable concurrency range while retaining substantial overlap;
/// it also bounds how many trace writers run at once.
pub const MAX_CONCURRENT_LDES: usize = 16;

/// Maps `items` in order with at most `concurrency` calls in flight, each on
/// a Rayon worker. A call starts as soon as any earlier one finishes rather
/// than with a fixed wave, so one long transform, or one long host upload,
/// no longer holds back the calls behind it while the device idles. A
/// panicking call stops the others from taking further items before the
/// panic propagates. Without the `parallel` feature the calls run serially.
pub(crate) fn bounded_parallel_map<T: Sync, R: Send>(
    items: &[T],
    concurrency: usize,
    transform: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        struct StopOnPanic<'a>(&'a AtomicBool);
        impl Drop for StopOnPanic<'_> {
            fn drop(&mut self) {
                if std::thread::panicking() {
                    self.0.store(true, Ordering::Relaxed);
                }
            }
        }
        let next = AtomicUsize::new(0);
        let stop = AtomicBool::new(false);
        let mut results: Vec<(usize, R)> = (0..concurrency.clamp(1, items.len().max(1)))
            .into_par_iter()
            .flat_map_iter(|_| {
                let _guard = StopOnPanic(&stop);
                let mut done = Vec::new();
                while !stop.load(Ordering::Relaxed) {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(index) else { break };
                    done.push((index, transform(item)));
                }
                done
            })
            .collect();
        results.sort_unstable_by_key(|&(index, _)| index);
        results.into_iter().map(|(_, result)| result).collect()
    }
    #[cfg(not(feature = "parallel"))]
    {
        let _ = concurrency;
        items.iter().map(transform).collect()
    }
}

/// Waits for the work the calling thread has queued on `device_id`. A
/// resident LDE must outlive every kernel that reads it: dropping its handle
/// returns the buffer to the stream-ordered pool and recycles its control
/// block, so an LDE consumed by asynchronous launches is dropped only after
/// this returns.
/// `out[q][c] = Σ_j trace[j][c] · ω^j / (points[q] − ω^j)` over the rows of
/// `trace`, with `ω` generating the subgroup of order `trace.height()`.
/// Every point must lie outside that subgroup.
pub(crate) fn barycentric_sums(
    device_id: i32,
    trace: &RowMajorMatrix<Goldilocks>,
    points: &[Goldilocks],
) -> Vec<Vec<Goldilocks>> {
    let height = trace.height();
    let width = trace.width();
    if points.is_empty() {
        return Vec::new();
    }
    let omega = Goldilocks::two_adic_generator(log2_strict_usize(height));
    let raw_points: Vec<u64> = points.iter().map(|x| x.as_canonical_u64()).collect();
    let mut out = vec![0u64; points.len() * width];
    // SAFETY: `trace` is a live contiguous `height × width` matrix of
    // Goldilocks words, the point and output buffers match `points.len()`,
    // and the call completes before returning.
    let status = unsafe {
        multi_stark_cuda_barycentric_sums(
            device_id,
            trace.values.as_ptr().cast(),
            height,
            width,
            raw_points.as_ptr(),
            raw_points.len(),
            omega.as_canonical_u64(),
            out.as_mut_ptr(),
        )
    };
    check_cuda(status, "barycentric LDE rows");
    out.chunks_exact(width)
        .map(|row| row.iter().map(|&word| Goldilocks::new(word)).collect())
        .collect()
}

/// [`barycentric_sums`] reading directly from a device-resident 1× trace
/// (`CudaLde` with `trace_values != null`) with zero PCIe upload.
pub(crate) fn barycentric_device_sums(
    device_id: i32,
    trace: &CudaLde,
    points: &[Goldilocks],
) -> Vec<Vec<Goldilocks>> {
    let height = trace.height();
    let width = trace.width();
    if points.is_empty() {
        return Vec::new();
    }
    let omega = Goldilocks::two_adic_generator(log2_strict_usize(height));
    let raw_points: Vec<u64> = points.iter().map(|x| x.as_canonical_u64()).collect();
    let mut out = vec![0u64; points.len() * width];
    let status = unsafe {
        multi_stark_cuda_barycentric_device_sums(
            device_id,
            trace.raw_handle(),
            raw_points.as_ptr(),
            raw_points.len(),
            omega.as_canonical_u64(),
            out.as_mut_ptr(),
        )
    };
    check_cuda(status, "barycentric LDE rows from device trace");
    out.chunks_exact(width)
        .map(|row| row.iter().map(|&word| Goldilocks::new(word)).collect())
        .collect()
}

/// Direct Vandermonde evaluation `out[q][c] = sum_r coeffs[r, c] * u_points[q]^r`
/// on a host-resident 1× shifted-coefficient matrix (ZERO modular inversions!).
pub(crate) fn vandermonde_sums(
    device_id: i32,
    coeffs: &RowMajorMatrix<Goldilocks>,
    u_points: &[Goldilocks],
) -> Vec<Vec<Goldilocks>> {
    let height = coeffs.height();
    let width = coeffs.width();
    if u_points.is_empty() {
        return Vec::new();
    }
    let raw_points: Vec<u64> = u_points.iter().map(|x| x.as_canonical_u64()).collect();
    let mut out = vec![0u64; u_points.len() * width];
    let status = unsafe {
        multi_stark_cuda_vandermonde_sums(
            device_id,
            coeffs.values.as_ptr().cast(),
            height,
            width,
            raw_points.as_ptr(),
            raw_points.len(),
            out.as_mut_ptr(),
        )
    };
    check_cuda(status, "vandermonde LDE rows");
    out.chunks_exact(width)
        .map(|row| row.iter().map(|&word| Goldilocks::new(word)).collect())
        .collect()
}

/// Direct Vandermonde evaluation on a device-resident 1× shifted-coefficient
/// handle (`CudaLde` with `trace_values != null`) with zero PCIe upload.
pub(crate) fn vandermonde_device_sums(
    device_id: i32,
    trace: &CudaLde,
    u_points: &[Goldilocks],
) -> Vec<Vec<Goldilocks>> {
    let width = trace.width();
    if u_points.is_empty() {
        return Vec::new();
    }
    let raw_points: Vec<u64> = u_points.iter().map(|x| x.as_canonical_u64()).collect();
    let mut out = vec![0u64; u_points.len() * width];
    let status = unsafe {
        multi_stark_cuda_vandermonde_device_sums(
            device_id,
            trace.raw_handle(),
            raw_points.as_ptr(),
            raw_points.len(),
            out.as_mut_ptr(),
        )
    };
    check_cuda(status, "vandermonde LDE rows from device trace");
    out.chunks_exact(width)
        .map(|row| row.iter().map(|&word| Goldilocks::new(word)).collect())
        .collect()
}

/// Batched [`barycentric_device_sums`] over multiple same-height device-resident
/// 1× traces evaluated at identical `points`, computing `d_weights` once per
/// row chunk and sharing it across all matrices on a single stream.
pub(crate) fn barycentric_device_sums_batch(
    device_id: i32,
    traces: &[&CudaLde],
    points: &[Goldilocks],
) -> Vec<Vec<Vec<Goldilocks>>> {
    if traces.is_empty() {
        return Vec::new();
    }
    if points.is_empty() {
        return vec![Vec::new(); traces.len()];
    }
    let height = traces[0].height();
    debug_assert!(traces.iter().all(|t| t.height() == height));
    let omega = Goldilocks::two_adic_generator(log2_strict_usize(height));
    let raw_points: Vec<u64> = points.iter().map(|x| x.as_canonical_u64()).collect();
    let handles: Vec<*const c_void> = traces.iter().map(|t| t.raw_handle()).collect();
    let mut buffers: Vec<Vec<u64>> = traces
        .iter()
        .map(|t| vec![0u64; points.len() * t.width()])
        .collect();
    let mut out_ptrs: Vec<*mut u64> = buffers.iter_mut().map(Vec::as_mut_ptr).collect();
    // SAFETY: all handles are live same-height `CudaLde` device traces and each
    // `buffers[m]` holds `points.len() * traces[m].width()` `u64` words.
    let status = unsafe {
        multi_stark_cuda_barycentric_device_sums_batch(
            device_id,
            handles.as_ptr(),
            handles.len(),
            raw_points.as_ptr(),
            raw_points.len(),
            omega.as_canonical_u64(),
            out_ptrs.as_mut_ptr(),
        )
    };
    check_cuda(status, "batched barycentric LDE rows from device traces");
    buffers
        .into_iter()
        .zip(traces)
        .map(|(buf, trace)| {
            buf.chunks_exact(trace.width())
                .map(|row| row.iter().map(|&word| Goldilocks::new(word)).collect())
                .collect()
        })
        .collect()
}

/// Batched [`vandermonde_device_sums`] over multiple same-height device-resident
/// 1× shifted-coefficient matrices evaluated at identical `u_points`, computing
/// `d_weights` once per row chunk and sharing it across all matrices on one stream.
pub(crate) fn vandermonde_device_sums_batch(
    device_id: i32,
    traces: &[&CudaLde],
    u_points: &[Goldilocks],
) -> Vec<Vec<Vec<Goldilocks>>> {
    if traces.is_empty() {
        return Vec::new();
    }
    if u_points.is_empty() {
        return vec![Vec::new(); traces.len()];
    }
    let height = traces[0].height();
    debug_assert!(traces.iter().all(|t| t.height() == height));
    let raw_points: Vec<u64> = u_points.iter().map(|x| x.as_canonical_u64()).collect();
    let handles: Vec<*const c_void> = traces.iter().map(|t| t.raw_handle()).collect();
    let mut buffers: Vec<Vec<u64>> = traces
        .iter()
        .map(|t| vec![0u64; u_points.len() * t.width()])
        .collect();
    let mut out_ptrs: Vec<*mut u64> = buffers.iter_mut().map(Vec::as_mut_ptr).collect();
    // SAFETY: all handles are live same-height `CudaLde` device traces and each
    // `buffers[m]` holds `u_points.len() * traces[m].width()` `u64` words.
    let status = unsafe {
        multi_stark_cuda_vandermonde_device_sums_batch(
            device_id,
            handles.as_ptr(),
            handles.len(),
            raw_points.as_ptr(),
            raw_points.len(),
            out_ptrs.as_mut_ptr(),
        )
    };
    check_cuda(status, "batched vandermonde LDE rows from device traces");
    buffers
        .into_iter()
        .zip(traces)
        .map(|(buf, trace)| {
            buf.chunks_exact(trace.width())
                .map(|row| row.iter().map(|&word| Goldilocks::new(word)).collect())
                .collect()
        })
        .collect()
}

/// Coset-factored batched Vandermonde partial sums over same-height col-major
/// device-resident 1× shifted-coefficient matrices for aligned bit-reversed
/// subtrees of size `coset_size` in `{2, 4, 8}`.
///
/// Returns `None` if any device trace is not col-major or its height is below
/// `coset_size`. Otherwise returns per-matrix flat `u64` buffers laid out as
/// `[(q * width + col) * coset_size + s]` for `q in 0..u0_pow_m.len()`,
/// `col in 0..width`, `s in 0..coset_size`.
pub(crate) fn vandermonde_coset_device_sums_batch(
    device_id: i32,
    traces: &[&CudaLde],
    u0_pow_m: &[Goldilocks],
    coset_size: usize,
) -> Option<Vec<Vec<u64>>> {
    if traces.is_empty() {
        return Some(Vec::new());
    }
    if u0_pow_m.is_empty() {
        return Some(vec![Vec::new(); traces.len()]);
    }
    debug_assert!(matches!(coset_size, 2 | 4 | 8));
    let height = traces[0].height();
    debug_assert!(traces.iter().all(|t| t.height() == height));
    let raw_points: Vec<u64> = u0_pow_m.iter().map(|x| x.as_canonical_u64()).collect();
    let handles: Vec<*const c_void> = traces.iter().map(|t| t.raw_handle()).collect();
    let mut buffers: Vec<Vec<u64>> = traces
        .iter()
        .map(|t| vec![0u64; u0_pow_m.len() * t.width() * coset_size])
        .collect();
    let mut out_ptrs: Vec<*mut u64> = buffers.iter_mut().map(Vec::as_mut_ptr).collect();
    let mut supported: i32 = 0;
    // SAFETY: all handles are live same-height `CudaLde` device traces and each
    // `buffers[m]` holds `u0_pow_m.len() * traces[m].width() * coset_size` words.
    let status = unsafe {
        multi_stark_cuda_vandermonde_coset_device_sums_batch(
            device_id,
            handles.as_ptr(),
            handles.len(),
            raw_points.as_ptr(),
            raw_points.len(),
            coset_size,
            out_ptrs.as_mut_ptr(),
            &mut supported,
        )
    };
    check_cuda(
        status,
        "batched coset-factored vandermonde LDE rows from device traces",
    );
    (supported != 0).then_some(buffers)
}

/// One term of [`fri_combine_traces`]: a matrix's contribution
/// `offset · (Σ_c w_c T_c − y)` to the combined column of `slot`, with
/// `offset` and `y` extension elements in base coordinates.
pub(crate) struct CombineTerm<'a> {
    pub(crate) slot: usize,
    pub(crate) offset: &'a [Goldilocks],
    pub(crate) y: &'a [Goldilocks],
}

/// The FRI reduction's alpha-combined columns of 1x traces of one height:
/// for each slot `s`, the `height × ext_degree` matrix (extension elements
/// in base coordinates) of `Σ offset · (Σ_c weights[c] · T_c − y)` over the
/// terms in that slot, each term of the matrix it is listed with.
pub(crate) fn fri_combine_traces(
    device_id: i32,
    ext_degree: usize,
    ext_w: Goldilocks,
    traces: &[(&RowMajorMatrix<Goldilocks>, Vec<CombineTerm<'_>>)],
    weights: &[Goldilocks],
    slot_count: usize,
) -> Vec<RowMajorMatrix<Goldilocks>> {
    assert!(!traces.is_empty() && slot_count > 0);
    assert_eq!(weights.len() % ext_degree, 0);
    let height = traces[0].0.height();
    assert!(traces.iter().all(|(trace, _)| trace.height() == height));
    let pointers: Vec<*const u64> = traces
        .iter()
        .map(|(trace, _)| trace.values.as_ptr().cast())
        .collect();
    let widths: Vec<usize> = traces.iter().map(|(trace, _)| trace.width()).collect();
    let term_counts: Vec<usize> = traces.iter().map(|(_, terms)| terms.len()).collect();
    let terms = traces.iter().flat_map(|(_, terms)| terms);
    let slots: Vec<usize> = terms.clone().map(|term| term.slot).collect();
    let mut offsets: Vec<u64> = Vec::with_capacity(slots.len() * ext_degree);
    let mut ys: Vec<u64> = Vec::with_capacity(slots.len() * ext_degree);
    for term in terms {
        assert_eq!(term.offset.len(), ext_degree);
        assert_eq!(term.y.len(), ext_degree);
        offsets.extend(term.offset.iter().map(PrimeField64::as_canonical_u64));
        ys.extend(term.y.iter().map(PrimeField64::as_canonical_u64));
    }
    let mut out = crate::hugepage::alloc_hugepage_zeroed_u64(slot_count * height * ext_degree);
    // SAFETY: every trace is a live contiguous matrix of its listed width and
    // `height` rows, the term arrays hold `term_counts` entries in total with
    // `ext_degree` coordinates each, and the call completes before returning.
    let status = unsafe {
        multi_stark_cuda_fri_combine_traces(
            device_id,
            ext_degree,
            raw_u64(ext_w),
            height,
            traces.len(),
            pointers.as_ptr(),
            widths.as_ptr(),
            weights.as_ptr().cast(),
            weights.len() / ext_degree,
            term_counts.as_ptr(),
            slots.as_ptr(),
            offsets.as_ptr(),
            ys.as_ptr(),
            slot_count,
            out.as_mut_ptr(),
        )
    };
    check_cuda(status, "combine traces for the FRI reduction");
    out.chunks_exact(height * ext_degree)
        .map(|slot| {
            RowMajorMatrix::new(
                slot.iter().map(|&word| Goldilocks::new(word)).collect(),
                ext_degree,
            )
        })
        .collect()
}

/// [`fri_combine_traces`] reading directly from device-resident 1× trace
/// handles (`CudaLde` with `trace_values != null`) with zero PCIe upload.
pub(crate) fn fri_combine_device_traces(
    device_id: i32,
    ext_degree: usize,
    ext_w: Goldilocks,
    traces: &[(&CudaLde, Vec<CombineTerm<'_>>)],
    weights: &[Goldilocks],
    slot_count: usize,
) -> Vec<RowMajorMatrix<Goldilocks>> {
    assert!(!traces.is_empty() && slot_count > 0);
    assert_eq!(weights.len() % ext_degree, 0);
    let height = traces[0].0.height();
    assert!(traces.iter().all(|(trace, _)| trace.height() == height));
    let handles: Vec<*const c_void> = traces
        .iter()
        .map(|(trace, _)| trace.raw_handle())
        .collect();
    let term_counts: Vec<usize> = traces.iter().map(|(_, terms)| terms.len()).collect();
    let terms = traces.iter().flat_map(|(_, terms)| terms);
    let slots: Vec<usize> = terms.clone().map(|term| term.slot).collect();
    let mut offsets: Vec<u64> = Vec::with_capacity(slots.len() * ext_degree);
    let mut ys: Vec<u64> = Vec::with_capacity(slots.len() * ext_degree);
    for term in terms {
        assert_eq!(term.offset.len(), ext_degree);
        assert_eq!(term.y.len(), ext_degree);
        offsets.extend(term.offset.iter().map(PrimeField64::as_canonical_u64));
        ys.extend(term.y.iter().map(PrimeField64::as_canonical_u64));
    }
    let mut out = crate::hugepage::alloc_hugepage_zeroed_u64(slot_count * height * ext_degree);
    let status = unsafe {
        multi_stark_cuda_fri_combine_device_traces(
            device_id,
            ext_degree,
            raw_u64(ext_w),
            height,
            traces.len(),
            handles.as_ptr(),
            weights.as_ptr().cast(),
            weights.len() / ext_degree,
            term_counts.as_ptr(),
            slots.as_ptr(),
            offsets.as_ptr(),
            ys.as_ptr(),
            slot_count,
            out.as_mut_ptr(),
        )
    };
    check_cuda(status, "combine device traces for the FRI reduction");
    out.chunks_exact(height * ext_degree)
        .map(|slot| {
            RowMajorMatrix::new(
                slot.iter().map(|&word| Goldilocks::new(word)).collect(),
                ext_degree,
            )
        })
        .collect()
}

/// Device-resident variant of [`fri_combine_device_traces`]: returns one
/// trace-only `CudaLde` (`height × ext_degree`) per slot on GPU with ZERO
/// D2H/H2D roundtrip, ready for immediate `RecomputeLde::from_device_trace` or
/// `coset_lde_from_trace` during FRI opening reduction.
pub(crate) fn fri_combine_device_traces_resident(
    device_id: i32,
    ext_degree: usize,
    ext_w: Goldilocks,
    traces: &[(&CudaLde, Vec<CombineTerm<'_>>)],
    weights: &[Goldilocks],
    slot_count: usize,
    row0_sub: Option<&[u64]>,
) -> Vec<CudaLde> {
    assert!(!traces.is_empty() && slot_count > 0);
    assert_eq!(weights.len() % ext_degree, 0);
    if let Some(sub) = row0_sub {
        assert_eq!(sub.len(), slot_count * ext_degree);
    }
    let height = traces[0].0.height();
    assert!(traces.iter().all(|(trace, _)| trace.height() == height));
    let handles: Vec<*const c_void> = traces
        .iter()
        .map(|(trace, _)| trace.raw_handle())
        .collect();
    let term_counts: Vec<usize> = traces.iter().map(|(_, terms)| terms.len()).collect();
    let terms = traces.iter().flat_map(|(_, terms)| terms);
    let slots: Vec<usize> = terms.clone().map(|term| term.slot).collect();
    let mut offsets: Vec<u64> = Vec::with_capacity(slots.len() * ext_degree);
    let mut ys: Vec<u64> = Vec::with_capacity(slots.len() * ext_degree);
    for term in terms {
        assert_eq!(term.offset.len(), ext_degree);
        assert_eq!(term.y.len(), ext_degree);
        offsets.extend(term.offset.iter().map(PrimeField64::as_canonical_u64));
        ys.extend(term.y.iter().map(PrimeField64::as_canonical_u64));
    }
    let mut out_handles = vec![core::ptr::null_mut(); slot_count];
    let row0_sub_ptr = row0_sub.map_or(core::ptr::null(), <[u64]>::as_ptr);
    let status = unsafe {
        multi_stark_cuda_fri_combine_device_traces_resident(
            device_id,
            ext_degree,
            raw_u64(ext_w),
            height,
            traces.len(),
            handles.as_ptr(),
            weights.as_ptr().cast(),
            weights.len() / ext_degree,
            term_counts.as_ptr(),
            slots.as_ptr(),
            offsets.as_ptr(),
            ys.as_ptr(),
            row0_sub_ptr,
            slot_count,
            out_handles.as_mut_ptr(),
        )
    };
    check_cuda(
        status,
        "combine device traces (resident) for the FRI reduction",
    );
    out_handles
        .into_iter()
        .map(|raw| {
            CudaLde::from_raw(
                device_id,
                NonNull::new(raw).expect("CUDA returned a null combined trace handle"),
                height,
                ext_degree,
            )
        })
        .collect()
}

pub(crate) fn synchronize_calling_stream(device_id: i32) {
    // SAFETY: the call only selects the device and waits on its stream.
    let status = unsafe { multi_stark_cuda_stream_synchronize(device_id) };
    check_cuda(status, "synchronize calling thread's stream");
}

/// Device memory free for this backend's admission: what the driver and the
/// allocation pool report free, less every live [`DeviceMemoryReservation`]
/// on the device.
pub(crate) fn device_memory_info(device_id: i32) -> (usize, usize) {
    let mut free_bytes = 0;
    let mut total_bytes = 0;
    let status =
        unsafe { multi_stark_cuda_memory_info(device_id, &mut free_bytes, &mut total_bytes) };
    check_cuda(status, "CUDA device initialization");
    (
        free_bytes.saturating_sub(reserved_device_bytes(device_id)),
        total_bytes,
    )
}

fn device_reservations() -> &'static std::sync::Mutex<std::collections::BTreeMap<i32, usize>> {
    static RESERVATIONS: std::sync::OnceLock<
        std::sync::Mutex<std::collections::BTreeMap<i32, usize>>,
    > = std::sync::OnceLock::new();
    RESERVATIONS.get_or_init(Default::default)
}

/// Bytes the live reservations on `device_id` hold back from admission.
#[must_use]
pub fn reserved_device_bytes(device_id: i32) -> usize {
    device_reservations()
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .get(&device_id)
        .copied()
        .unwrap_or(0)
}

/// Device memory held back from this backend's admission for an allocation
/// made outside it, until dropped.
///
/// Each proving phase sizes its device work from the free memory it measures
/// when it starts, and allocates up to all of it. Memory another thread
/// allocates on the device after that measurement, such as the next shard's
/// population input uploaded while the current shard proves, is then missing
/// when the phase allocates, and the phase fails with an out-of-memory error.
/// A concurrent allocator takes a reservation of its size before any phase
/// it can overlap measures free memory, allocates within it, and drops it
/// once the allocation is live (or abandoned), so every measurement sees the
/// memory as either reserved or allocated, never as free.
#[must_use = "the reservation ends when dropped"]
#[derive(Debug)]
pub struct DeviceMemoryReservation {
    device_id: i32,
    bytes: usize,
}

impl DeviceMemoryReservation {
    /// Holds `bytes` of `device_id` back from admission.
    pub fn new(device_id: i32, bytes: usize) -> Self {
        let mut reservations = device_reservations()
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let held = reservations.entry(device_id).or_default();
        *held = held.saturating_add(bytes);
        Self { device_id, bytes }
    }

    #[must_use]
    pub const fn device_id(&self) -> i32 {
        self.device_id
    }

    #[must_use]
    pub const fn bytes(&self) -> usize {
        self.bytes
    }
}

impl Drop for DeviceMemoryReservation {
    fn drop(&mut self) {
        let mut reservations = device_reservations()
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(held) = reservations.get_mut(&self.device_id) {
            *held = held.saturating_sub(self.bytes);
            if *held == 0 {
                reservations.remove(&self.device_id);
            }
        }
    }
}

/// Returns the device memory this backend's allocation pool retains between
/// proofs to the driver, on every visible device, after queued work completes.
/// Memory held by live buffers is unaffected. Call it once proving is done and
/// before another process or a different backend needs the devices.
pub fn release_device_memory() {
    let status = unsafe { multi_stark_cuda_release_memory() };
    check_cuda(status, "CUDA memory release");
}

/// Trims excess idle pages in `device_id`'s default async mempool down to
/// `keep_bytes`, skipping synchronization and trimming when idle pool pages
/// are already at or below `keep_bytes`.
pub fn trim_device_memory(device_id: i32, keep_bytes: usize) {
    let status = unsafe { multi_stark_cuda_trim_device_memory(device_id, keep_bytes) };
    check_cuda(status, "CUDA memory trim");
}

/// Device bytes admission keeps free beyond what a phase needs:
/// `MULTI_STARK_CUDA_MIN_FREE_BYTES`, by default none. Every phase admits
/// its own allocations against the device's current free memory and spills
/// to the host when they do not fit, so no standing reserve is needed.
pub(crate) fn minimum_free_bytes() -> usize {
    std::env::var("MULTI_STARK_CUDA_MIN_FREE_BYTES")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(0)
}

/// Returns `(keep_budget, reserve)` for keeping LDEs resident in VRAM (`Tier 1`)
/// when disk spilling is configured.
///
/// Uses up to `free - reserve - scratch_floor` (~75% of VRAM on 96 GiB GPUs,
/// keeping a `min(20 GiB, total / 5)` working scratchpad for NTTs, quotient
/// evaluation, and FRI) so large proofs maximize HBM residency instead of
/// dumping entire rounds to NVMe. Under tight [`DeviceMemoryReservation`]
/// (`free_avail < 4 GiB`), scales down to `free_avail / 4` so reservation tests
/// deterministically exercise disk spilling.
pub(crate) fn resident_keep_budget(device_id: i32) -> (usize, usize) {
    let (free_bytes, total_device_bytes) = device_memory_info(device_id);
    let reserve = minimum_free_bytes().saturating_add(128 << 20);
    let free_avail = free_bytes.saturating_sub(reserve);
    let scratch_floor = (total_device_bytes / 5).clamp(2usize << 30, 20usize << 30);
    let keep_budget = if free_avail >= (4usize << 30) {
        free_avail.saturating_sub(scratch_floor)
    } else {
        free_avail / 4
    };
    (keep_budget, reserve)
}

struct BatchPinsCache {
    key: (i32, usize, u64, Vec<u64>),
    workspaces: std::collections::HashMap<(usize, u64), (CudaFriWorkspace, Vec<Goldilocks>)>,
}

std::thread_local! {
    static BATCH_PINS_CACHE: std::cell::RefCell<Option<Option<BatchPinsCache>>> =
        const { std::cell::RefCell::new(None) };
}

/// RAII guard enabling per-thread [`CudaFriWorkspace`] reuse across all
/// unretained shards of a single [`crate::system::MultiStark::batch_pins`]
/// call. Dropping the guard immediately frees every cached workspace before
/// Round 2 starts so zero VRAM is retained past pinning.
pub(crate) struct BatchPinsCacheGuard {
    prev: Option<Option<BatchPinsCache>>,
    _v7_guard: v7_pcs::V7BatchPinsCacheGuard,
}

impl Drop for BatchPinsCacheGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        BATCH_PINS_CACHE.with(|cell| {
            *cell.borrow_mut() = prev;
        });
    }
}

pub(crate) fn enter_batch_pins_cache_scope() -> BatchPinsCacheGuard {
    let prev = BATCH_PINS_CACHE.with(|cell| cell.borrow_mut().replace(None));
    let _v7_guard = v7_pcs::enter_v7_batch_pins_cache_scope();
    BatchPinsCacheGuard { prev, _v7_guard }
}

/// Evaluates generated stage-1 witness traces at `point` on `device_id`,
/// reusing one [`CudaFriWorkspace`] per `(height, shift)` across circuits in a
/// shard (and across shards inside [`enter_batch_pins_cache_scope`]) and
/// falling back cleanly to portable CPU evaluation on host traces, tiny traces,
/// or generator errors.
pub(crate) fn evaluate_generated_pins_cuda<EF>(
    device_id: i32,
    traces: &[crate::witness::TraceSource<Goldilocks>],
    shifts: &[Goldilocks],
    fixed: &[Option<Vec<EF>>],
    point: EF,
) -> Option<crate::pinning::ShardPins<EF>>
where
    EF: crate::traits::ExtensionOf<Goldilocks> + p3_field::BasedVectorSpace<Goldilocks>,
{
    use p3_field::{BasedVectorSpace, Field, TwoAdicField};
    use std::collections::HashMap;

    const MIN_GPU_PIN_ROWS: usize = 1 << 10;
    let ext_degree = EF::DIMENSION;
    if ext_degree != 2 && ext_degree != 3 {
        return None;
    }
    let has_eligible_generated = traces.iter().any(|t| {
        matches!(
            t,
            crate::witness::TraceSource::Generated(g)
                if g.height() >= MIN_GPU_PIN_ROWS && g.width() > 0
        )
    });
    if !has_eligible_generated {
        return None;
    }

    let ext_w = if ext_degree == 2 {
        let ext_x = EF::from_basis_coefficients_slice(&[Goldilocks::ZERO, Goldilocks::ONE])
            .expect("degree-2 basis");
        <EF as BasedVectorSpace<Goldilocks>>::as_basis_coefficients_slice(&(ext_x * ext_x))[0]
    } else {
        Goldilocks::ZERO
    };
    let point_flat =
        <EF as BasedVectorSpace<Goldilocks>>::as_basis_coefficients_slice(&point).to_vec();
    let cache_key = (
        device_id,
        ext_degree,
        raw_u64(ext_w),
        point_flat.iter().map(|&v| raw_u64(v)).collect::<Vec<u64>>(),
    );

    let eval_with = |workspaces: &mut HashMap<
        (usize, u64),
        (CudaFriWorkspace, Vec<Goldilocks>),
    >| {
        traces
            .iter()
            .zip(shifts)
            .zip(fixed)
            .map(|((trace, &shift), fixed_row)| {
                let mut row = fixed_row.clone().unwrap_or_default();
                match trace {
                    crate::witness::TraceSource::Host(matrix) => {
                        row.extend(crate::pinning::evaluate_columns(matrix, shift, point));
                    }
                    crate::witness::TraceSource::Generated(generator) => {
                        let height = generator.height();
                        let width = generator.width();
                        if height >= MIN_GPU_PIN_ROWS && width > 0 {
                            let key = (height, raw_u64(shift));
                            let (ws, scale_flat) = workspaces.entry(key).or_insert_with(|| {
                                let log_n = log2_strict_usize(height);
                                let g = Goldilocks::two_adic_generator(log_n);
                                let mut coset = vec![Goldilocks::ZERO; height];
                                const COSET_CHUNK: usize = 1 << 14;
                                if height >= COSET_CHUNK * 2 {
                                    coset.par_chunks_mut(COSET_CHUNK).enumerate().for_each(
                                        |(index, chunk)| {
                                            let mut cur =
                                                shift * g.exp_u64((index * COSET_CHUNK) as u64);
                                            for value in chunk {
                                                *value = cur;
                                                cur *= g;
                                            }
                                        },
                                    );
                                } else {
                                    let mut cur = shift;
                                    for value in &mut coset {
                                        *value = cur;
                                        cur *= g;
                                    }
                                }
                                let ws = CudaFriWorkspace::new(
                                    device_id,
                                    &point_flat,
                                    &[height],
                                    &coset,
                                    ext_w,
                                    ext_degree,
                                );
                                let shift_pow_n = shift.exp_power_of_2(log_n);
                                let factor = (point.exp_power_of_2(log_n) - EF::from(shift_pow_n))
                                    * EF::from(
                                        (Goldilocks::from_usize(height) * shift_pow_n).inverse(),
                                    );
                                let sf =
                                    <EF as BasedVectorSpace<Goldilocks>>::as_basis_coefficients_slice(
                                        &factor,
                                    )
                                    .to_vec();
                                (ws, sf)
                            });
                            match ws.interpolate_generated(
                                generator.as_ref(),
                                height,
                                &[0usize],
                                scale_flat,
                                ext_w,
                            ) {
                                Ok(flat) => {
                                    row.extend(flat.chunks_exact(ext_degree).map(|c| {
                                        EF::from_basis_coefficients_slice(c)
                                            .expect("extension element")
                                    }));
                                }
                                Err(_) => {
                                    row.extend(crate::pinning::evaluate_generated(
                                        generator.as_ref(),
                                        shift,
                                        point,
                                        crate::pinning::PIN_TILE_CELLS,
                                    ));
                                }
                            }
                        } else {
                            row.extend(crate::pinning::evaluate_generated(
                                generator.as_ref(),
                                shift,
                                point,
                                crate::pinning::PIN_TILE_CELLS,
                            ));
                        }
                    }
                }
                row
            })
            .collect()
    };

    let pins = BATCH_PINS_CACHE.with(|cell| {
        let mut guard = cell.borrow_mut();
        if let Some(slot) = guard.as_mut() {
            let needs_reset = slot.as_ref().is_none_or(|c| c.key != cache_key);
            if needs_reset {
                *slot = Some(BatchPinsCache {
                    key: cache_key,
                    workspaces: HashMap::new(),
                });
            }
            eval_with(&mut slot.as_mut().expect("initialized").workspaces)
        } else {
            let mut local = HashMap::new();
            eval_with(&mut local)
        }
    });
    Some(pins)
}

/// Parses Linux `/proc/meminfo` for `(MemAvailable, MemTotal)` in bytes,
/// clamped by any finite Linux cgroup v2 (`memory.max`/`memory.current`) or
/// cgroup v1 (`memory.limit_in_bytes`/`memory.usage_in_bytes`) ceiling.
fn cgroup_memory_ceiling_and_current() -> Option<(usize, usize)> {
    let cg = std::fs::read_to_string("/proc/self/cgroup").ok()?;
    let mut best_max: Option<usize> = None;
    let mut best_avail: Option<usize> = None;
    // Cgroup v2 unified hierarchy (`0::<path>`)
    for line in cg.lines() {
        let mut parts = line.splitn(3, ':');
        let Some(hier) = parts.next() else { continue };
        let Some(ctrl) = parts.next() else { continue };
        let Some(rel) = parts.next() else { continue };
        if hier == "0" && ctrl.is_empty() {
            let mut path = std::path::PathBuf::from("/sys/fs/cgroup");
            let trimmed = rel.trim_start_matches('/');
            if !trimmed.is_empty() {
                path.push(trimmed);
            }
            loop {
                if let Ok(max_s) = std::fs::read_to_string(path.join("memory.max"))
                    && let Ok(max_b) = max_s.trim().parse::<usize>()
                    && max_b > 0
                {
                    let cur_b = std::fs::read_to_string(path.join("memory.current"))
                        .ok()
                        .and_then(|s| s.trim().parse::<usize>().ok())
                        .unwrap_or(0);
                    best_max = Some(best_max.map_or(max_b, |m| m.min(max_b)));
                    let avail = max_b.saturating_sub(cur_b);
                    best_avail = Some(best_avail.map_or(avail, |a| a.min(avail)));
                }
                if path == std::path::Path::new("/sys/fs/cgroup") || !path.pop() {
                    break;
                }
            }
        } else if ctrl.split(',').any(|c| c == "memory") {
            let mut path = std::path::PathBuf::from("/sys/fs/cgroup/memory");
            let trimmed = rel.trim_start_matches('/');
            if !trimmed.is_empty() {
                path.push(trimmed);
            }
            if let Ok(max_s) = std::fs::read_to_string(path.join("memory.limit_in_bytes"))
                && let Ok(max_b) = max_s.trim().parse::<usize>()
                && max_b > 0
                && max_b < (1usize << 60)
            {
                let cur_b = std::fs::read_to_string(path.join("memory.usage_in_bytes"))
                    .ok()
                    .and_then(|s| s.trim().parse::<usize>().ok())
                    .unwrap_or(0);
                best_max = Some(best_max.map_or(max_b, |m| m.min(max_b)));
                let avail = max_b.saturating_sub(cur_b);
                best_avail = Some(best_avail.map_or(avail, |a| a.min(avail)));
            }
        }
    }
    Some((best_avail?, best_max?))
}

fn host_memory_info() -> Option<(usize, usize)> {
    let contents = std::fs::read_to_string("/proc/meminfo").ok()?;
    let mut avail_kib = None;
    let mut total_kib = None;
    for line in contents.lines() {
        if let Some(rest) = line.strip_prefix("MemAvailable:") {
            avail_kib = rest
                .split_whitespace()
                .next()
                .and_then(|v| v.parse::<usize>().ok());
        } else if let Some(rest) = line.strip_prefix("MemTotal:") {
            total_kib = rest
                .split_whitespace()
                .next()
                .and_then(|v| v.parse::<usize>().ok());
        }
        if avail_kib.is_some() && total_kib.is_some() {
            break;
        }
    }
    let mut avail = avail_kib?.saturating_mul(1024);
    let mut total = total_kib?.saturating_mul(1024);
    if let Some((cg_avail, cg_max)) = cgroup_memory_ceiling_and_current() {
        avail = avail.min(cg_avail);
        total = total.min(cg_max);
    }
    Some((avail, total))
}

/// Returns `true` if `needed_bytes` can safely be placed in `Tier 2` Host RAM
/// before spilling to `Tier 3` NVMe disk.
///
/// Automatically bypassed when a [`DeviceMemoryReservation`] is active (so
/// VRAM-pressure tests directly exercise NVMe spilling) or when
/// `MULTI_STARK_CUDA_HOST_SPILL=0` is set. Keeps at least `max(32 GiB, RAM/4)`
/// available host memory at all times to guarantee zero host OOM.
pub(crate) fn host_spill_headroom(device_id: i32, needed_bytes: usize) -> bool {
    if reserved_device_bytes(device_id) > 0 {
        return false;
    }
    if std::env::var("MULTI_STARK_CUDA_HOST_SPILL").ok().as_deref() == Some("0") {
        return false;
    }
    let Some((avail, total)) = host_memory_info() else {
        return false;
    };
    let safety_floor = (total / 3).max(64usize << 30);
    let usable = avail.saturating_sub(safety_floor);
    needed_bytes <= usable && needed_bytes <= total / 2
}

/// Best-effort purge of host allocator arenas (`mi_collect(true)` if mimalloc
/// is linked + `malloc_trim(0)` on glibc Linux) at heavy phase boundaries so
/// freed multi-GiB trace/panel slabs return to the OS before the next phase.
pub(crate) fn trim_host_heaps() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        use std::ffi::{c_char, c_void};
        use std::sync::{Mutex, PoisonError};
        unsafe extern "C" {
            fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
            fn malloc_trim(pad: usize) -> i32;
        }
        static TRIM_LOCK: Mutex<()> = Mutex::new(());
        let _guard = TRIM_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
        let mi_collect = unsafe { dlsym(std::ptr::null_mut(), c"mi_collect".as_ptr()) };
        if !mi_collect.is_null() {
            // SAFETY: `mi_collect` has C signature `void mi_collect(bool force)`.
            let collect: unsafe extern "C" fn(bool) = unsafe { std::mem::transmute(mi_collect) };
            unsafe { collect(true) };
        }
        let _ = unsafe { malloc_trim(0) };
    }
}

pub(crate) fn memory_diagnostics_enabled() -> bool {
    std::env::var_os("MULTI_STARK_CUDA_MEMORY_LOG").is_some()
}

/// Asserts that the leaf salt length compiled into the CUDA kernels equals
/// [`crate::p3_adapter::zk::ZK_LEAF_SALT_BYTES`]; the two are separate
/// constants because the kernels are compiled by `nvcc`.
fn assert_device_zk_leaf_salt_bytes() {
    // SAFETY: the function takes no arguments and only returns a constant.
    let device = unsafe { multi_stark_cuda_zk_leaf_salt_bytes() };
    assert_eq!(
        device,
        crate::p3_adapter::zk::ZK_LEAF_SALT_BYTES,
        "CUDA kernels were compiled with a different v6-zk leaf salt length"
    );
}

fn check_cuda(status: i32, operation: &str) {
    if status == 0 {
        return;
    }
    // SAFETY: CUDA returns a pointer to a process-lifetime, NUL-terminated
    // static error string for every status code.
    let message = unsafe {
        let pointer = multi_stark_cuda_error_string(status);
        if pointer.is_null() {
            "unknown CUDA error".into()
        } else {
            CStr::from_ptr(pointer).to_string_lossy()
        }
    };
    panic!("CUDA {operation} failed ({status}): {message}");
}

/// Hashes fixed-width byte rows with the first-party CUDA BLAKE3 kernel.
///
/// This is the byte-compatible leaf/node primitive used by the resident
/// Merkle backend. Messages may span up to 1,024 BLAKE3 chunks (1 MiB).
#[must_use]
pub fn blake3_hash_rows(device_id: i32, messages: &[u8], message_bytes: usize) -> Vec<[u8; 32]> {
    assert!(device_id >= 0, "CUDA device id must be non-negative");
    assert!(message_bytes != 0, "BLAKE3 rows must not be empty");
    assert!(
        message_bytes <= mmcs::MAX_DEVICE_LEAF_ROW_BYTES,
        "BLAKE3 rows exceed 1 MiB"
    );
    assert!(
        messages.len().is_multiple_of(message_bytes),
        "message buffer is not a whole number of rows"
    );
    let message_count = messages.len() / message_bytes;
    if message_count == 0 {
        return Vec::new();
    }
    let mut digests = crate::hugepage::alloc_hugepage_zeroed_digests(message_count);
    // SAFETY: the input has `message_count` complete fixed-width rows, the
    // output has one 32-byte digest per row, and the call is synchronous.
    let status = unsafe {
        multi_stark_cuda_blake3_hash_rows(
            device_id,
            digests.as_mut_ptr().cast(),
            messages.as_ptr(),
            message_bytes,
            message_count,
        )
    };
    check_cuda(status, "BLAKE3 row hashing");
    digests
}

/// Builds a binary BLAKE3 Merkle tree for fixed-width rows on the GPU and
/// returns its root. Intermediate digest layers remain device-resident.
#[must_use]
#[cfg(test)]
pub(crate) fn blake3_merkle_root(device_id: i32, rows: &[u8], row_bytes: usize) -> [u8; 32] {
    assert!(device_id >= 0, "CUDA device id must be non-negative");
    assert!(row_bytes != 0, "Merkle rows must not be empty");
    assert!(
        rows.len().is_multiple_of(row_bytes),
        "row buffer is not a whole number of rows"
    );
    let row_count = rows.len() / row_bytes;
    assert!(
        row_count.is_power_of_two(),
        "Merkle row count must be a power of two"
    );
    let mut root = [0u8; 32];
    // SAFETY: `rows` contains `row_count` fixed-width rows, `root` has the
    // required 32 bytes, and the call is synchronous.
    let status = unsafe {
        multi_stark_cuda_blake3_merkle_root(
            device_id,
            root.as_mut_ptr(),
            rows.as_ptr(),
            row_bytes,
            row_count,
        )
    };
    check_cuda(status, "BLAKE3 Merkle root");
    root
}

/// Device-resident binary BLAKE3 Merkle tree and its fixed-width source rows.
#[cfg(test)]
pub(crate) struct CudaMerkleTree {
    device_id: i32,
    handle: NonNull<c_void>,
    root: [u8; 32],
    row_bytes: usize,
    row_count: usize,
}

// CUDA allocations are process resources rather than thread-affine handles;
// every operation selects `device_id` before touching the allocation.
#[cfg(test)]
unsafe impl Send for CudaMerkleTree {}

#[cfg(test)]
impl CudaMerkleTree {
    /// Uploads rows once and builds every digest layer on the selected GPU.
    #[must_use]
    pub(crate) fn new(device_id: i32, rows: &[u8], row_bytes: usize) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert!(row_bytes != 0, "Merkle rows must not be empty");
        assert!(
            rows.len().is_multiple_of(row_bytes),
            "row buffer is not a whole number of rows"
        );
        let row_count = rows.len() / row_bytes;
        assert!(
            row_count.is_power_of_two(),
            "Merkle row count must be a power of two"
        );
        let mut handle = core::ptr::null_mut();
        let mut root = [0u8; 32];
        // SAFETY: input dimensions were checked, the output pointers are valid,
        // and successful creation transfers ownership to this RAII wrapper.
        let status = unsafe {
            multi_stark_cuda_merkle_create(
                device_id,
                &mut handle,
                root.as_mut_ptr(),
                rows.as_ptr(),
                row_bytes,
                row_count,
            )
        };
        check_cuda(status, "resident Merkle tree creation");
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null Merkle handle"),
            root,
            row_bytes,
            row_count,
        }
    }

    /// Returns the BLAKE3 root copied out during tree construction.
    #[must_use]
    pub(crate) const fn root(&self) -> [u8; 32] {
        self.root
    }

    /// Copies one queried row and its bottom-up authentication siblings.
    #[must_use]
    pub(crate) fn open(&self, index: usize) -> (Vec<u8>, Vec<[u8; 32]>) {
        assert!(index < self.row_count, "Merkle opening index out of bounds");
        let mut row = vec![0u8; self.row_bytes];
        let mut siblings = vec![[0u8; 32]; self.row_count.trailing_zeros() as usize];
        // SAFETY: the handle remains owned by `self`; all output allocations
        // have the exact sizes implied by the resident tree dimensions.
        let status = unsafe {
            multi_stark_cuda_merkle_open(
                self.device_id,
                self.handle.as_ptr(),
                index,
                row.as_mut_ptr(),
                siblings.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "resident Merkle opening");
        (row, siblings)
    }
}

#[cfg(test)]
impl Drop for CudaMerkleTree {
    fn drop(&mut self) {
        // SAFETY: this wrapper uniquely owns the handle and drops it once.
        unsafe {
            let _ = multi_stark_cuda_merkle_destroy(self.device_id, self.handle.as_ptr());
        }
    }
}

/// Device-resident digest tree for Plonky3's mixed-height binary MMCS layout.
#[doc(hidden)]
pub struct CudaMixedMerkleTree {
    device_id: i32,
    handle: NonNull<c_void>,
    root: [u8; 32],
    row_count: usize,
}

unsafe impl Send for CudaMixedMerkleTree {}
unsafe impl Sync for CudaMixedMerkleTree {}

impl CudaMixedMerkleTree {
    #[must_use]
    pub(crate) fn hash_hybrid_height_group_with_domain(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        domain_v6: bool,
    ) -> Vec<[u8; 32]> {
        let height = ldes.first().copied().flatten().map_or_else(
            || host_matrices[0].map_or(0, Matrix::height),
            CudaLde::height,
        );
        let mut digests = crate::hugepage::alloc_hugepage_zeroed_digests(height);
        Self::hash_hybrid_height_group_into(
            device_id,
            ldes,
            host_matrices,
            domain_v6,
            &mut digests,
        );
        digests
    }

    /// [`Self::hash_hybrid_height_group_with_domain`] writing the leaf
    /// digests into `digests`, one per row.
    pub(crate) fn hash_hybrid_height_group_into(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        domain_v6: bool,
        digests: &mut [[u8; 32]],
    ) {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert_eq!(ldes.len(), host_matrices.len());
        assert!(!ldes.is_empty(), "hybrid height group is empty");
        assert!(
            ldes.iter().flatten().all(|lde| lde.device_id == device_id),
            "hybrid height group spans CUDA devices"
        );
        assert!(
            ldes.iter()
                .zip(host_matrices)
                .all(|(lde, matrix)| lde.is_some() ^ matrix.is_some()),
            "every hybrid height-group matrix must have exactly one storage backend"
        );
        let heights = ldes
            .iter()
            .zip(host_matrices)
            .map(|(lde, matrix)| lde.map_or_else(|| matrix.unwrap().height(), CudaLde::height))
            .collect::<Vec<_>>();
        let height = heights[0];
        assert!(
            heights.iter().all(|&candidate| candidate == height),
            "hybrid height group contains unequal heights"
        );
        let handles = ldes
            .iter()
            .map(|lde| lde.map_or(core::ptr::null(), CudaLde::raw_handle))
            .collect::<Vec<_>>();
        let host_values = host_matrices
            .iter()
            .map(|matrix| matrix.map_or(core::ptr::null(), |matrix| matrix.values.as_ptr().cast()))
            .collect::<Vec<_>>();
        let widths = ldes
            .iter()
            .zip(host_matrices)
            .map(|(lde, matrix)| lde.map_or_else(|| matrix.unwrap().width(), CudaLde::width))
            .collect::<Vec<_>>();
        assert_eq!(digests.len(), height, "one digest per row");
        // SAFETY: every pointer is backed by a matrix or CUDA handle borrowed
        // for this synchronous call, and `digests` has exactly `height` rows.
        let status = if domain_v6 {
            unsafe {
                multi_stark_cuda_hash_hybrid_height_group_v6(
                    device_id,
                    digests.as_mut_ptr().cast(),
                    handles.as_ptr(),
                    host_values.as_ptr(),
                    widths.as_ptr(),
                    heights.as_ptr(),
                    handles.len(),
                    height,
                )
            }
        } else {
            unsafe {
                multi_stark_cuda_hash_hybrid_height_group(
                    device_id,
                    digests.as_mut_ptr().cast(),
                    handles.as_ptr(),
                    host_values.as_ptr(),
                    widths.as_ptr(),
                    heights.as_ptr(),
                    handles.len(),
                    height,
                )
            }
        };
        check_cuda(status, "hybrid CUDA height-group hashing");
    }

    /// Builds a mixed-height tree from row groups ordered by descending,
    /// distinct power-of-two height. Each group contains already-concatenated
    /// rows for all matrices entering the MMCS at that height.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn new(device_id: i32, levels: &[(&[u8], usize, usize)]) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert!(!levels.is_empty(), "mixed Merkle tree has no row groups");
        for (index, (rows, row_bytes, height)) in levels.iter().copied().enumerate() {
            assert!(row_bytes != 0, "mixed Merkle rows must not be empty");
            assert_eq!(
                rows.len(),
                row_bytes * height,
                "mixed Merkle row-group dimensions disagree"
            );
            assert!(
                height.is_power_of_two(),
                "mixed Merkle height is not a power of two"
            );
            if index > 0 {
                assert!(
                    height < levels[index - 1].2,
                    "mixed Merkle heights are not descending"
                );
            }
        }

        let row_pointers: Vec<*const u8> =
            levels.iter().map(|(rows, _, _)| rows.as_ptr()).collect();
        let row_bytes: Vec<usize> = levels.iter().map(|(_, width, _)| *width).collect();
        let heights: Vec<usize> = levels.iter().map(|(_, _, height)| *height).collect();
        let mut handle = core::ptr::null_mut();
        let mut root = [0u8; 32];
        // SAFETY: every level buffer and dimension was validated above; the
        // call copies all host inputs synchronously and returns an owned handle.
        let status = unsafe {
            multi_stark_cuda_mixed_merkle_create(
                device_id,
                &mut handle,
                root.as_mut_ptr(),
                row_pointers.as_ptr(),
                row_bytes.as_ptr(),
                heights.as_ptr(),
                levels.len(),
            )
        };
        check_cuda(status, "resident mixed-height Merkle tree creation");
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null mixed Merkle handle"),
            root,
            row_count: heights[0],
        }
    }

    /// Builds the exact mixed-height tree directly from resident bit-reversed
    /// LDE matrices. Matrix rows are concatenated in slice order at each
    /// height using device-to-device copies.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn from_ldes(device_id: i32, ldes: &[CudaLde]) -> Self {
        Self::from_ldes_with_domain(device_id, ldes, false)
    }

    #[must_use]
    pub(crate) fn from_ldes_with_domain(device_id: i32, ldes: &[CudaLde], domain_v6: bool) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert!(!ldes.is_empty(), "mixed Merkle tree has no resident LDEs");
        assert!(
            ldes.iter().all(|lde| lde.device_id == device_id),
            "resident LDEs belong to different CUDA devices"
        );
        let handles: Vec<*const c_void> = ldes
            .iter()
            .map(|lde| lde.handle.as_ptr().cast_const())
            .collect();
        let mut handle = core::ptr::null_mut();
        let mut root = [0u8; 32];
        // SAFETY: every handle is live for the synchronous construction call;
        // the resulting tree owns only its own digest allocation.
        let status = if domain_v6 {
            unsafe {
                multi_stark_cuda_mixed_merkle_create_from_ldes_v6(
                    device_id,
                    &mut handle,
                    root.as_mut_ptr(),
                    handles.as_ptr(),
                    handles.len(),
                )
            }
        } else {
            unsafe {
                multi_stark_cuda_mixed_merkle_create_from_ldes(
                    device_id,
                    &mut handle,
                    root.as_mut_ptr(),
                    handles.as_ptr(),
                    handles.len(),
                )
            }
        };
        if status != 0 {
            let dimensions: Vec<(usize, usize)> =
                ldes.iter().map(|lde| (lde.height(), lde.width())).collect();
            check_cuda(
                status,
                &format!("resident LDE Merkle tree creation over (height, width) {dimensions:?}"),
            );
        }
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null mixed Merkle handle"),
            root,
            row_count: ldes.iter().map(CudaLde::height).max().unwrap(),
        }
    }

    /// Builds a mixed-height tree from resident CUDA LDEs, host matrices, and
    /// pre-hashed height groups. Deferred dimensions are accepted only when a
    /// pre-hashed group supplies that height's complete digest frontier.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn from_hybrid(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        deferred_dimensions: &[Option<Dimensions>],
        host_digest_groups: &[(usize, Vec<[u8; 32]>)],
    ) -> Self {
        Self::from_hybrid_with_domain(
            device_id,
            ldes,
            host_matrices,
            deferred_dimensions,
            host_digest_groups,
            false,
        )
    }

    #[must_use]
    pub(crate) fn from_hybrid_with_domain(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        deferred_dimensions: &[Option<Dimensions>],
        host_digest_groups: &[(usize, Vec<[u8; 32]>)],
        domain_v6: bool,
    ) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert_eq!(ldes.len(), host_matrices.len());
        assert_eq!(ldes.len(), deferred_dimensions.len());
        assert!(!ldes.is_empty(), "mixed Merkle tree has no LDE groups");
        assert!(
            ldes.iter().flatten().all(|lde| lde.device_id == device_id),
            "resident LDEs belong to different CUDA devices"
        );
        for (height, digests) in host_digest_groups {
            assert!(
                height.is_power_of_two(),
                "host digest height is not a power of two"
            );
            assert_eq!(
                *height,
                digests.len(),
                "host digest group has the wrong height"
            );
        }
        assert!(
            ldes.iter().zip(host_matrices).zip(deferred_dimensions).all(
                |((lde, matrix), deferred)| {
                    let sources = usize::from(lde.is_some())
                        + usize::from(matrix.is_some())
                        + usize::from(deferred.is_some());
                    sources == 1
                        && deferred.is_none_or(|dimensions| {
                            host_digest_groups
                                .iter()
                                .any(|(height, _)| *height == dimensions.height)
                        })
                }
            ),
            "every hybrid matrix needs one source, and deferred matrices need pre-hashed rows"
        );
        let handles: Vec<*const c_void> = ldes
            .iter()
            .map(|lde| lde.map_or(core::ptr::null(), |lde| lde.handle.as_ptr().cast_const()))
            .collect();
        let host_values = host_matrices
            .iter()
            .map(|matrix| {
                matrix.map_or(core::ptr::null(), |matrix| {
                    matrix.values.as_ptr().cast::<u64>()
                })
            })
            .collect::<Vec<_>>();
        let widths = ldes
            .iter()
            .zip(host_matrices)
            .zip(deferred_dimensions)
            .map(|((lde, matrix), deferred)| {
                lde.map_or_else(
                    || matrix.map_or_else(|| deferred.unwrap().width, Matrix::width),
                    CudaLde::width,
                )
            })
            .collect::<Vec<_>>();
        let heights: Vec<usize> = ldes
            .iter()
            .zip(host_matrices)
            .zip(deferred_dimensions)
            .map(|((lde, matrix), deferred)| {
                lde.map_or_else(
                    || matrix.map_or_else(|| deferred.unwrap().height, Matrix::height),
                    CudaLde::height,
                )
            })
            .collect();
        let host_digest_pointers: Vec<*const u8> = host_digest_groups
            .iter()
            .map(|(_, digests)| digests.as_ptr().cast())
            .collect();
        let host_digest_heights: Vec<usize> = host_digest_groups
            .iter()
            .map(|(height, _)| *height)
            .collect();
        let mut handle = core::ptr::null_mut();
        let mut root = [0u8; 32];
        // SAFETY: all resident handles and host digest buffers remain live for
        // this synchronous call; the returned tree owns its digest allocation.
        let status = if domain_v6 {
            unsafe {
                multi_stark_cuda_mixed_merkle_create_hybrid_v6(
                    device_id,
                    &mut handle,
                    root.as_mut_ptr(),
                    handles.as_ptr(),
                    host_values.as_ptr(),
                    widths.as_ptr(),
                    heights.as_ptr(),
                    ldes.len(),
                    host_digest_pointers.as_ptr(),
                    host_digest_heights.as_ptr(),
                    host_digest_groups.len(),
                )
            }
        } else {
            unsafe {
                multi_stark_cuda_mixed_merkle_create_hybrid(
                    device_id,
                    &mut handle,
                    root.as_mut_ptr(),
                    handles.as_ptr(),
                    host_values.as_ptr(),
                    widths.as_ptr(),
                    heights.as_ptr(),
                    ldes.len(),
                    host_digest_pointers.as_ptr(),
                    host_digest_heights.as_ptr(),
                    host_digest_groups.len(),
                )
            }
        };
        if status != 0 {
            let dims: Vec<Option<(usize, usize)>> = ldes
                .iter()
                .zip(host_matrices)
                .zip(deferred_dimensions)
                .map(|((lde, host), deferred)| {
                    lde.map(|l| (l.height(), l.width()))
                        .or_else(|| host.map(|m| (m.height(), m.width())))
                        .or_else(|| deferred.map(|d| (d.height, d.width)))
                })
                .collect();
            check_cuda(
                status,
                &format!(
                    "hybrid Merkle tree creation over (height, width) {dims:?}, host digest groups at heights {:?}",
                    host_digest_groups
                        .iter()
                        .map(|(h, _)| *h)
                        .collect::<Vec<_>>()
                ),
            );
        }
        let row_count = heights.into_iter().max().unwrap();
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null mixed Merkle handle"),
            root,
            row_count,
        }
    }

    pub(crate) fn from_fri_codeword_with_domain(
        codeword: &CudaLde,
        arity: usize,
        domain_v6: bool,
    ) -> Self {
        assert!(codeword.width == 2 || codeword.width == 3);
        assert!(arity.is_power_of_two());
        assert_eq!(codeword.height % arity, 0);
        let mut handle = core::ptr::null_mut();
        let mut root = [0u8; 32];
        let status = if domain_v6 {
            unsafe {
                multi_stark_cuda_fri_merkle_create_v6(
                    codeword.device_id,
                    &mut handle,
                    root.as_mut_ptr(),
                    codeword.raw_handle(),
                    arity,
                )
            }
        } else {
            unsafe {
                multi_stark_cuda_fri_merkle_create(
                    codeword.device_id,
                    &mut handle,
                    root.as_mut_ptr(),
                    codeword.raw_handle(),
                    arity,
                )
            }
        };
        check_cuda(status, "resident CUDA FRI Merkle tree creation");
        Self {
            device_id: codeword.device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null FRI Merkle handle"),
            root,
            row_count: codeword.height / arity,
        }
    }

    /// Hashes a single hybrid height group under Protocol `v6-zk` (`ZkMerkleLeaf`)
    /// with on-the-fly BLAKE3-CTR leaf salts derived from `salt_seed`.
    #[must_use]
    pub(crate) fn hash_hybrid_height_group_v6zk(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        salt_seed: &[u8; 32],
    ) -> Vec<[u8; 32]> {
        let height = ldes.first().copied().flatten().map_or_else(
            || host_matrices[0].map_or(0, Matrix::height),
            CudaLde::height,
        );
        let mut digests = crate::hugepage::alloc_hugepage_zeroed_digests(height);
        Self::hash_hybrid_height_group_v6zk_range_into(
            device_id,
            ldes,
            host_matrices,
            salt_seed,
            height,
            0,
            &mut digests,
        );
        digests
    }

    /// [`Self::hash_hybrid_height_group_v6zk`] over a contiguous row block
    /// starting at global row `start_row` of a `total_height`-row LDE, writing
    /// the salted leaf digests directly into `digests`.
    pub(crate) fn hash_hybrid_height_group_v6zk_range_into(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        salt_seed: &[u8; 32],
        total_height: usize,
        start_row: usize,
        digests: &mut [[u8; 32]],
    ) {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert_device_zk_leaf_salt_bytes();
        assert_eq!(ldes.len(), host_matrices.len());
        assert!(!ldes.is_empty(), "hybrid height group is empty");
        assert!(
            ldes.iter().flatten().all(|lde| lde.device_id == device_id),
            "hybrid height group spans CUDA devices"
        );
        assert!(
            ldes.iter()
                .zip(host_matrices)
                .all(|(lde, matrix)| lde.is_some() ^ matrix.is_some()),
            "every hybrid height-group matrix must have exactly one storage backend"
        );
        let heights = ldes
            .iter()
            .zip(host_matrices)
            .map(|(lde, matrix)| lde.map_or_else(|| matrix.unwrap().height(), CudaLde::height))
            .collect::<Vec<_>>();
        let height = heights[0];
        assert!(
            heights.iter().all(|&candidate| candidate == height),
            "hybrid height group contains unequal heights"
        );
        assert!(
            total_height >= height && start_row <= total_height - height,
            "v6-zk salted row range [{start_row}, {}) exceeds total_height {total_height}",
            start_row.saturating_add(height)
        );
        assert_eq!(digests.len(), height, "one digest per row");
        let handles = ldes
            .iter()
            .map(|lde| lde.map_or(core::ptr::null(), CudaLde::raw_handle))
            .collect::<Vec<_>>();
        let host_values = host_matrices
            .iter()
            .map(|matrix| matrix.map_or(core::ptr::null(), |matrix| matrix.values.as_ptr().cast()))
            .collect::<Vec<_>>();
        let widths = ldes
            .iter()
            .zip(host_matrices)
            .map(|(lde, matrix)| lde.map_or_else(|| matrix.unwrap().width(), CudaLde::width))
            .collect::<Vec<_>>();
        // SAFETY: every pointer is backed by a matrix, CUDA handle, or stack
        // salt seed borrowed for this synchronous call, and `digests` has
        // exactly `height` rows.
        let status = unsafe {
            multi_stark_cuda_hash_hybrid_height_group_v6zk_range(
                device_id,
                digests.as_mut_ptr().cast(),
                handles.as_ptr(),
                host_values.as_ptr(),
                widths.as_ptr(),
                heights.as_ptr(),
                handles.len(),
                height,
                salt_seed.as_ptr(),
                total_height,
                start_row,
            )
        };
        check_cuda(status, "hybrid CUDA v6-zk height-group hashing");
    }

    /// Builds a salted `v6-zk` mixed-height tree directly from resident CUDA LDEs.
    #[must_use]
    pub(crate) fn from_ldes_v6zk(device_id: i32, ldes: &[CudaLde], salt_seed: &[u8; 32]) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert_device_zk_leaf_salt_bytes();
        assert!(!ldes.is_empty(), "mixed Merkle tree has no resident LDEs");
        assert!(
            ldes.iter().all(|lde| lde.device_id == device_id),
            "resident LDEs belong to different CUDA devices"
        );
        let handles: Vec<*const c_void> = ldes
            .iter()
            .map(|lde| lde.handle.as_ptr().cast_const())
            .collect();
        let mut handle = core::ptr::null_mut();
        let mut root = [0u8; 32];
        // SAFETY: all handles and `salt_seed` remain live for the synchronous call.
        let status = unsafe {
            multi_stark_cuda_mixed_merkle_create_from_ldes_v6zk(
                device_id,
                &mut handle,
                root.as_mut_ptr(),
                handles.as_ptr(),
                handles.len(),
                salt_seed.as_ptr(),
            )
        };
        if status != 0 {
            let dimensions: Vec<(usize, usize)> =
                ldes.iter().map(|lde| (lde.height(), lde.width())).collect();
            check_cuda(
                status,
                &format!(
                    "resident LDE v6-zk Merkle tree creation over (height, width) {dimensions:?}"
                ),
            );
        }
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null mixed Merkle handle"),
            root,
            row_count: ldes.iter().map(CudaLde::height).max().unwrap(),
        }
    }

    /// Builds a salted `v6-zk` mixed-height tree from resident CUDA LDEs, host
    /// matrices, and pre-hashed salted height groups.
    #[must_use]
    pub(crate) fn from_hybrid_v6zk(
        device_id: i32,
        ldes: &[Option<&CudaLde>],
        host_matrices: &[Option<&RowMajorMatrix<Goldilocks>>],
        deferred_dimensions: &[Option<Dimensions>],
        host_digest_groups: &[(usize, Vec<[u8; 32]>)],
        salt_seed: &[u8; 32],
    ) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert_device_zk_leaf_salt_bytes();
        assert_eq!(ldes.len(), host_matrices.len());
        assert_eq!(ldes.len(), deferred_dimensions.len());
        assert!(!ldes.is_empty(), "mixed Merkle tree has no LDE groups");
        assert!(
            ldes.iter().flatten().all(|lde| lde.device_id == device_id),
            "resident LDEs belong to different CUDA devices"
        );
        for (height, digests) in host_digest_groups {
            assert!(
                height.is_power_of_two(),
                "host digest height is not a power of two"
            );
            assert_eq!(
                *height,
                digests.len(),
                "host digest group has the wrong height"
            );
        }
        assert!(
            ldes.iter().zip(host_matrices).zip(deferred_dimensions).all(
                |((lde, matrix), deferred)| {
                    let sources = usize::from(lde.is_some())
                        + usize::from(matrix.is_some())
                        + usize::from(deferred.is_some());
                    sources == 1
                        && deferred.is_none_or(|dimensions| {
                            host_digest_groups
                                .iter()
                                .any(|(height, _)| *height == dimensions.height)
                        })
                }
            ),
            "every hybrid matrix needs one source, and deferred matrices need pre-hashed rows"
        );
        let handles: Vec<*const c_void> = ldes
            .iter()
            .map(|lde| lde.map_or(core::ptr::null(), |lde| lde.handle.as_ptr().cast_const()))
            .collect();
        let host_values = host_matrices
            .iter()
            .map(|matrix| {
                matrix.map_or(core::ptr::null(), |matrix| {
                    matrix.values.as_ptr().cast::<u64>()
                })
            })
            .collect::<Vec<_>>();
        let widths = ldes
            .iter()
            .zip(host_matrices)
            .zip(deferred_dimensions)
            .map(|((lde, matrix), deferred)| {
                lde.map_or_else(
                    || matrix.map_or_else(|| deferred.unwrap().width, Matrix::width),
                    CudaLde::width,
                )
            })
            .collect::<Vec<_>>();
        let heights: Vec<usize> = ldes
            .iter()
            .zip(host_matrices)
            .zip(deferred_dimensions)
            .map(|((lde, matrix), deferred)| {
                lde.map_or_else(
                    || matrix.map_or_else(|| deferred.unwrap().height, Matrix::height),
                    CudaLde::height,
                )
            })
            .collect();
        let host_digest_pointers: Vec<*const u8> = host_digest_groups
            .iter()
            .map(|(_, digests)| digests.as_ptr().cast())
            .collect();
        let host_digest_heights: Vec<usize> = host_digest_groups
            .iter()
            .map(|(height, _)| *height)
            .collect();
        let mut handle = core::ptr::null_mut();
        let mut root = [0u8; 32];
        // SAFETY: all resident handles, host buffers, and `salt_seed` remain live
        // for this synchronous call.
        let status = unsafe {
            multi_stark_cuda_mixed_merkle_create_hybrid_v6zk(
                device_id,
                &mut handle,
                root.as_mut_ptr(),
                handles.as_ptr(),
                host_values.as_ptr(),
                widths.as_ptr(),
                heights.as_ptr(),
                ldes.len(),
                host_digest_pointers.as_ptr(),
                host_digest_heights.as_ptr(),
                host_digest_groups.len(),
                salt_seed.as_ptr(),
            )
        };
        if status != 0 {
            let dims: Vec<Option<(usize, usize)>> = ldes
                .iter()
                .zip(host_matrices)
                .zip(deferred_dimensions)
                .map(|((lde, host), deferred)| {
                    lde.map(|l| (l.height(), l.width()))
                        .or_else(|| host.map(|m| (m.height(), m.width())))
                        .or_else(|| deferred.map(|d| (d.height, d.width)))
                })
                .collect();
            check_cuda(
                status,
                &format!(
                    "hybrid v6-zk Merkle tree creation over (height, width) {dims:?}, host digest groups at heights {:?}",
                    host_digest_groups
                        .iter()
                        .map(|(h, _)| *h)
                        .collect::<Vec<_>>()
                ),
            );
        }
        let row_count = heights.into_iter().max().unwrap();
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null mixed Merkle handle"),
            root,
            row_count,
        }
    }

    /// Builds a salted `v6-zk` FRI commit-phase Merkle tree from a resident
    /// extension-field codeword.
    #[must_use]
    pub(crate) fn from_fri_codeword_v6zk(
        codeword: &CudaLde,
        arity: usize,
        salt_seed: &[u8; 32],
    ) -> Self {
        assert_device_zk_leaf_salt_bytes();
        assert!(codeword.width == 2 || codeword.width == 3);
        assert!(arity.is_power_of_two());
        assert_eq!(codeword.height % arity, 0);
        let mut handle = core::ptr::null_mut();
        let mut root = [0u8; 32];
        // SAFETY: `codeword` handle and `salt_seed` remain live for this synchronous call.
        let status = unsafe {
            multi_stark_cuda_fri_merkle_create_v6zk(
                codeword.device_id,
                &mut handle,
                root.as_mut_ptr(),
                codeword.raw_handle(),
                arity,
                salt_seed.as_ptr(),
            )
        };
        check_cuda(status, "resident CUDA v6-zk FRI Merkle tree creation");
        Self {
            device_id: codeword.device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null FRI Merkle handle"),
            root,
            row_count: codeword.height / arity,
        }
    }

    /// Builds a mixed-height tree by uploading each host matrix directly,
    /// without constructing a concatenated host-side row buffer.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn from_host_matrices(
        device_id: i32,
        matrices: &[RowMajorMatrix<Goldilocks>],
    ) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert!(!matrices.is_empty(), "mixed Merkle tree has no matrices");
        let values: Vec<*const u64> = matrices
            .iter()
            .map(|matrix| matrix.values.as_ptr().cast())
            .collect();
        let heights: Vec<_> = matrices.iter().map(Matrix::height).collect();
        let widths: Vec<_> = matrices.iter().map(Matrix::width).collect();
        let mut handle = core::ptr::null_mut();
        let mut root = [0u8; 32];
        // SAFETY: all matrix buffers remain live for the synchronous upload;
        // the returned tree owns only its device digest layers.
        let status = unsafe {
            multi_stark_cuda_mixed_merkle_create_from_host_matrices(
                device_id,
                &mut handle,
                root.as_mut_ptr(),
                values.as_ptr(),
                heights.as_ptr(),
                widths.as_ptr(),
                matrices.len(),
            )
        };
        check_cuda(status, "host-matrix CUDA Merkle tree creation");
        Self {
            device_id,
            handle: NonNull::new(handle).expect("CUDA returned a null mixed Merkle handle"),
            root,
            row_count: heights.into_iter().max().unwrap(),
        }
    }

    #[must_use]
    pub(crate) const fn root(&self) -> [u8; 32] {
        self.root
    }

    #[must_use]
    pub(crate) fn open_siblings(&self, index: usize) -> Vec<[u8; 32]> {
        assert!(
            index < self.row_count,
            "mixed Merkle opening index out of bounds"
        );
        let mut siblings = vec![[0u8; 32]; self.row_count.trailing_zeros() as usize];
        // SAFETY: the handle is live and the proof allocation has one sibling
        // for every binary layer.
        let status = unsafe {
            multi_stark_cuda_mixed_merkle_open(
                self.device_id,
                self.handle.as_ptr(),
                index,
                siblings.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "resident mixed-height Merkle opening");
        siblings
    }

    #[must_use]
    pub(crate) fn open_siblings_batch(&self, indices: &[usize]) -> Vec<Vec<[u8; 32]>> {
        assert!(!indices.is_empty(), "mixed Merkle opening batch is empty");
        assert!(
            indices.iter().all(|&index| index < self.row_count),
            "mixed Merkle opening index out of bounds"
        );
        let levels = self.row_count.trailing_zeros() as usize;
        if levels == 0 {
            return vec![Vec::new(); indices.len()];
        }
        let device_indices: Vec<u64> = indices
            .iter()
            .map(|&index| u64::try_from(index).expect("Merkle index exceeds u64"))
            .collect();
        let mut siblings = vec![[0u8; 32]; indices.len() * levels];
        let status = unsafe {
            multi_stark_cuda_mixed_merkle_open_batch(
                self.device_id,
                self.handle.as_ptr(),
                device_indices.as_ptr(),
                device_indices.len(),
                siblings.as_mut_ptr().cast(),
            )
        };
        check_cuda(status, "resident mixed-height Merkle opening batch");
        siblings
            .chunks_exact(levels)
            .map(<[[u8; 32]]>::to_vec)
            .collect()
    }

    /// Opens several leaves and prunes their overlapping binary authentication paths.
    ///
    /// The CUDA kernel returns one full path per requested index. Plonky3's multiproof
    /// format keeps only boundary digests, ordered by tree level and then parent index.
    #[must_use]
    pub(crate) fn open_pruned_siblings(&self, indices: &[usize]) -> PrunedMerklePaths<u8, 32> {
        if indices.is_empty() {
            return PrunedMerklePaths {
                sibling_hashes: Vec::new(),
            };
        }

        let paths = self.open_siblings_batch(indices);
        // Each frontier entry is (node index at this level, source query slot).
        // Sorting and deduplicating matches Plonky3's treatment of repeated queries.
        let mut frontier: Vec<_> = indices
            .iter()
            .copied()
            .enumerate()
            .map(|(slot, index)| (index, slot))
            .collect();
        frontier.sort_unstable_by_key(|&(index, _)| index);
        frontier.dedup_by_key(|entry| entry.0);

        let mut parents = Vec::with_capacity(frontier.len());
        let mut sibling_hashes = Vec::new();
        for (level, _) in paths[0].iter().enumerate() {
            parents.clear();
            let mut at = 0;
            while at < frontier.len() {
                let parent = frontier[at].0 >> 1;
                let lead_slot = frontier[at].1;
                let group_start = at;
                at += 1;
                while at < frontier.len() && frontier[at].0 >> 1 == parent {
                    at += 1;
                }

                let group_len = at - group_start;
                debug_assert!(group_len <= 2, "binary frontier group exceeds two children");
                if group_len == 1 {
                    sibling_hashes.push(paths[lead_slot][level]);
                }
                parents.push((parent, lead_slot));
            }
            core::mem::swap(&mut frontier, &mut parents);
        }

        PrunedMerklePaths { sibling_hashes }
    }

    /// Copies the upper layers `drop_levels..=L` of this device Merkle tree
    /// into a compact host [`TruncatedMerkleTree`] bounded by `max_bytes`.
    #[must_use]
    pub(crate) fn extract_truncated(
        &self,
        dimensions: Vec<Dimensions>,
        cap_height: usize,
        max_bytes: usize,
        domain_v6: bool,
    ) -> TruncatedMerkleTree {
        let drop_levels =
            TruncatedMerkleTree::choose_drop_levels(self.row_count, cap_height, max_bytes);
        let base_count = self.row_count >> drop_levels;
        let digest_count = 2 * base_count - 1;
        let mut upper_digests = crate::hugepage::alloc_hugepage_zeroed_digests(digest_count);
        // SAFETY: `self.handle` is live and `upper_digests` holds exactly
        // `2 * (row_count >> drop_levels) - 1` 32-byte digests.
        let status = unsafe {
            multi_stark_cuda_mixed_merkle_copy_upper(
                self.device_id,
                self.handle.as_ptr(),
                drop_levels,
                upper_digests.as_mut_ptr().cast(),
                digest_count,
            )
        };
        check_cuda(status, "resident mixed-height Merkle upper copy");
        debug_assert_eq!(upper_digests.last().copied(), Some(self.root));
        TruncatedMerkleTree {
            row_count: self.row_count,
            drop_levels,
            upper_digests,
            dimensions,
            compress_domain: if domain_v6 {
                Blake3Domain::MerkleCompress
            } else {
                Blake3Domain::Plain
            },
        }
    }
}

pub(crate) fn s1_profile_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("MULTI_STARK_S1_PROFILE").is_some())
}

/// Drains thread-safe nanosecond counters `[alloc, upload, write, ntt, sync, calls]`
/// accumulated by CUDA coset-LDE entry points when `MULTI_STARK_S1_PROFILE` is set.
pub(crate) fn take_s1_profile() -> [u64; 6] {
    let mut out = [0u64; 6];
    // SAFETY: `out` points to six writable `u64` words.
    unsafe { multi_stark_cuda_s1_profile_take(out.as_mut_ptr()) };
    out
}

/// Owned 1× row-major trace buffer in CUDA device memory, detached from a
/// Round-1 [`CudaLde`] so Round 2 can rebuild the 4× LDE directly on the GPU
/// without re-uploading host rows or re-running trace generators.
pub(crate) struct Device1xTrace {
    device_id: i32,
    ptr: NonNull<u64>,
    height: usize,
    width: usize,
}

// SAFETY: `ptr` uniquely owns an immutable CUDA device allocation on `device_id`.
unsafe impl Send for Device1xTrace {}

impl Device1xTrace {
    #[inline]
    pub(crate) const fn device_id(&self) -> i32 {
        self.device_id
    }

    #[inline]
    pub(crate) const fn height(&self) -> usize {
        self.height
    }

    #[inline]
    pub(crate) const fn width(&self) -> usize {
        self.width
    }

    #[inline]
    pub(crate) const fn byte_len(&self) -> usize {
        self.height
            .saturating_mul(self.width)
            .saturating_mul(size_of::<Goldilocks>())
    }

    #[inline]
    pub(crate) const fn as_ptr(&self) -> *mut u64 {
        self.ptr.as_ptr()
    }
}

impl Drop for Device1xTrace {
    fn drop(&mut self) {
        // SAFETY: uniquely owns `self.ptr` on `self.device_id`.
        unsafe {
            let _ = multi_stark_cuda_free_device_ptr(self.device_id, self.ptr.as_ptr());
        }
    }
}

/// Detached 1× device traces for one shard, aligned to active matrix order.
pub(crate) struct RetainedDevice1xBatch {
    pub(crate) device_id: i32,
    pub(crate) traces: Vec<Option<Device1xTrace>>,
}

impl CudaDft {
    /// Computes resident bit-reversed coset LDEs directly from already-resident
    /// 1× device traces sharing `(height, added_bits, shift)` without any H2D
    /// upload or trace generator launch.
    #[must_use]
    pub(crate) fn coset_lde_from_device_1x_many(
        &self,
        mut traces: Vec<Device1xTrace>,
        keep_traces: &[bool],
        added_bits: usize,
        shift: Goldilocks,
        max_batch_temp_bytes: usize,
    ) -> Vec<CudaLde> {
        assert_eq!(traces.len(), keep_traces.len());
        if traces.is_empty() {
            return Vec::new();
        }
        let height = traces[0].height();
        let extended_height = height
            .checked_shl(u32::try_from(added_bits).expect("LDE blowup exceeds u32"))
            .expect("LDE height overflows usize");
        let column_temp_bytes = sppark::padded_column_stride(extended_height)
            .saturating_add(sppark::padded_column_stride(height))
            .saturating_mul(size_of::<Goldilocks>());

        let mut out = Vec::with_capacity(traces.len());
        let mut cursor = 0usize;
        let mut drain = traces.drain(..);
        let mut buffered: Vec<Device1xTrace> = Vec::new();
        while cursor < keep_traces.len() {
            buffered.clear();
            let first = drain.next().expect("cursor in range");
            let mut total_width = first.width();
            buffered.push(first);
            let mut end = cursor + 1;
            while end < keep_traces.len() {
                let next_trace = drain.next().expect("end in range");
                let next_width = total_width.saturating_add(next_trace.width());
                if next_width > 65535
                    || next_width.saturating_mul(column_temp_bytes) > max_batch_temp_bytes
                {
                    // Run current sub-batch, then carry `next_trace` into next.
                    let sub_keep = &keep_traces[cursor..end];
                    out.extend(self.run_device_1x_sub_batch(
                        &mut buffered,
                        sub_keep,
                        height,
                        extended_height,
                        total_width,
                        added_bits,
                        shift,
                    ));
                    cursor = end;
                    buffered.clear();
                    total_width = next_trace.width();
                    buffered.push(next_trace);
                    end = cursor + 1;
                    continue;
                }
                total_width = next_width;
                buffered.push(next_trace);
                end += 1;
            }
            if !buffered.is_empty() {
                let sub_keep = &keep_traces[cursor..end];
                out.extend(self.run_device_1x_sub_batch(
                    &mut buffered,
                    sub_keep,
                    height,
                    extended_height,
                    total_width,
                    added_bits,
                    shift,
                ));
            }
            cursor = end;
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn run_device_1x_sub_batch(
        &self,
        slice: &mut Vec<Device1xTrace>,
        keep_traces: &[bool],
        height: usize,
        extended_height: usize,
        total_width: usize,
        added_bits: usize,
        shift: Goldilocks,
    ) -> Vec<CudaLde> {
        let _span = tracing::info_span!(
            "cuda/lde_from_device_1x_batch",
            device = self.device_id,
            count = slice.len(),
            height,
            total_width,
            added_bits
        )
        .entered();
        for trace in slice.iter() {
            assert_eq!(trace.device_id(), self.device_id);
            assert_eq!(trace.height(), height);
            assert!(trace.width() > 0);
            Self::validate_dimensions(height, trace.width());
            Self::validate_dimensions(extended_height, trace.width());
        }
        Self::validate_dimensions(extended_height, total_width);
        let plan = self.lde_plan(height, total_width, added_bits, shift);
        let ptrs: Vec<*mut u64> = slice.iter().map(Device1xTrace::as_ptr).collect();
        let widths: Vec<usize> = slice.iter().map(Device1xTrace::width).collect();
        let keep_u8: Vec<u8> = keep_traces.iter().map(|&k| u8::from(k)).collect();
        let mut handles: Vec<Option<NonNull<c_void>>> = vec![None; slice.len()];
        // SAFETY: `ptrs` remain live across the call, and `Option<NonNull<c_void>>`
        // has the exact layout of `*mut c_void`. On success C++ transfers ownership
        // into `handles` (when `keep_u8[i] != 0`) or frees them, so we immediately
        // `forget` each `Device1xTrace`. On failure C++ leaves `ptrs` untouched so
        // `slice` drops them cleanly.
        let status = unsafe {
            multi_stark_cuda_coset_lde_from_device_1x_batch(
                self.device_id,
                handles.as_mut_ptr().cast(),
                ptrs.as_ptr(),
                widths.as_ptr(),
                keep_u8.as_ptr(),
                slice.len(),
                height,
                added_bits,
                plan.raw(),
            )
        };
        check_cuda(status, "batched coset LDE from retained 1x device traces");
        let mut out = Vec::with_capacity(slice.len());
        for (handle, trace) in handles.into_iter().zip(slice.drain(..)) {
            let width = trace.width();
            core::mem::forget(trace);
            out.push(CudaLde::from_raw(
                self.device_id,
                handle.expect("CUDA returned a null LDE handle"),
                extended_height,
                width,
            ));
        }
        out
    }
}

/// Default per-shard host RAM cap (512 MiB) for retaining truncated stage-1
/// Merkle trees across a multi-shard batch barrier under
/// [`crate::batch::Retention::Regenerate`]. Keeps `drop_levels <= 1..2` on
/// 2^24..2^25-row LDEs (`<= 2..4` leaves rebuilt per FRI query), eliminating
/// subtree-hashing overhead while staying ~3–4 GiB across an 8–10 shard leaf.
pub(crate) const DEFAULT_STAGE1_TREE_CAP_BYTES: usize = 512usize << 20;

/// Per-shard host RAM cap for truncated stage-1 Merkle retention.
///
/// Configured by `MULTI_STARK_STAGE1_TREE_CAP_BYTES` (bytes). Set to `0` to
/// disable stage-1 Merkle tree retention (forces full Round-2 re-hashing for
/// A/B benchmarking).
pub(crate) fn configured_stage1_tree_cap_bytes() -> usize {
    match std::env::var("MULTI_STARK_STAGE1_TREE_CAP_BYTES") {
        Ok(value) => value
            .trim()
            .parse::<usize>()
            .expect("MULTI_STARK_STAGE1_TREE_CAP_BYTES must be a non-negative integer"),
        Err(_) => DEFAULT_STAGE1_TREE_CAP_BYTES,
    }
}

/// Compact host representation of the upper layers `drop_levels..=L` of a
/// mixed-height binary BLAKE3 Merkle tree.
///
/// Retains `2 * (row_count >> drop_levels) - 1` digests in flat level-major
/// order (matching `ResidentMixedMerkleTree::digests` from `drop_levels` up to
/// the root). At opening time, only the `<= num_queries` subtrees of `2^k`
/// leaves actually queried by FRI are hashed on demand from the rebuilt LDEs
/// and verified against the retained digests at level `drop_levels`.
#[doc(hidden)]
#[derive(Clone)]
pub struct TruncatedMerkleTree {
    row_count: usize,
    drop_levels: usize,
    upper_digests: Vec<[u8; 32]>,
    dimensions: Vec<Dimensions>,
    compress_domain: Blake3Domain,
}

impl TruncatedMerkleTree {
    #[must_use]
    pub(crate) fn choose_drop_levels(
        row_count: usize,
        cap_height: usize,
        max_bytes: usize,
    ) -> usize {
        assert!(
            row_count.is_power_of_two(),
            "row_count must be power of two"
        );
        let levels = row_count.trailing_zeros() as usize;
        let max_drop = levels.saturating_sub(cap_height);
        for drop_levels in 0..=max_drop {
            let base = row_count >> drop_levels;
            let bytes = (2 * base - 1).saturating_mul(32);
            if bytes <= max_bytes {
                return drop_levels;
            }
        }
        max_drop
    }

    #[must_use]
    pub(crate) fn from_merkle_digests(
        digests: &MerkleDigests,
        dimensions: Vec<Dimensions>,
        cap_height: usize,
        max_bytes: usize,
        domain_v6: bool,
    ) -> Self {
        let row_count = digests.digest_layers[0].len();
        assert!(
            row_count.is_power_of_two(),
            "row_count must be power of two"
        );
        assert!(
            digests.arity_schedule.iter().all(|&arity| arity == 2),
            "TruncatedMerkleTree requires a binary Merkle tree"
        );
        let drop_levels = Self::choose_drop_levels(row_count, cap_height, max_bytes);
        let base_count = row_count >> drop_levels;
        let mut upper_digests =
            crate::hugepage::alloc_hugepage_vec_with_capacity(2 * base_count - 1);
        for layer in &digests.digest_layers[drop_levels..] {
            upper_digests.extend_from_slice(layer);
        }
        debug_assert_eq!(upper_digests.len(), 2 * base_count - 1);
        Self {
            row_count,
            drop_levels,
            upper_digests,
            dimensions,
            compress_domain: if domain_v6 {
                Blake3Domain::MerkleCompress
            } else {
                Blake3Domain::Plain
            },
        }
    }

    /// The tree whose layers from `drop_levels` up are those of `digests`,
    /// over `row_count` leaves; the layers of `digests` below `drop_levels`
    /// may have been freed.
    #[must_use]
    pub(crate) fn from_upper_layers(
        digests: &MerkleDigests,
        row_count: usize,
        drop_levels: usize,
        dimensions: Vec<Dimensions>,
        domain_v6: bool,
    ) -> Self {
        Self::from_upper_layers_with_domain(
            digests,
            row_count,
            drop_levels,
            dimensions,
            if domain_v6 {
                Blake3Domain::MerkleCompress
            } else {
                Blake3Domain::Plain
            },
        )
    }

    /// [`Self::from_upper_layers`] with an explicit internal node compression
    /// domain (e.g. [`Blake3Domain::ZkMerkleCompress`] for Protocol `v6-zk`).
    #[must_use]
    pub(crate) fn from_upper_layers_with_domain(
        digests: &MerkleDigests,
        row_count: usize,
        drop_levels: usize,
        dimensions: Vec<Dimensions>,
        compress_domain: Blake3Domain,
    ) -> Self {
        assert!(
            row_count.is_power_of_two(),
            "row_count must be power of two"
        );
        assert!(
            digests.arity_schedule.iter().all(|&arity| arity == 2),
            "TruncatedMerkleTree requires a binary Merkle tree"
        );
        let base_count = row_count >> drop_levels;
        let mut upper_digests =
            crate::hugepage::alloc_hugepage_vec_with_capacity(2 * base_count - 1);
        for layer in &digests.digest_layers[drop_levels..] {
            upper_digests.extend_from_slice(layer);
        }
        assert_eq!(upper_digests.len(), 2 * base_count - 1);
        Self {
            row_count,
            drop_levels,
            upper_digests,
            dimensions,
            compress_domain,
        }
    }

    #[inline]
    pub(crate) const fn row_count(&self) -> usize {
        self.row_count
    }

    #[inline]
    pub(crate) const fn drop_levels(&self) -> usize {
        self.drop_levels
    }

    #[inline]
    pub(crate) const fn levels(&self) -> usize {
        self.row_count.trailing_zeros() as usize
    }

    #[inline]
    pub(crate) fn dimensions(&self) -> &[Dimensions] {
        &self.dimensions
    }

    #[inline]
    pub(crate) const fn domain_v6(&self) -> bool {
        matches!(self.compress_domain, Blake3Domain::MerkleCompress)
    }

    #[inline]
    pub(crate) const fn compress_domain(&self) -> Blake3Domain {
        self.compress_domain
    }

    #[inline]
    fn upper_offset(&self, level: usize) -> usize {
        debug_assert!(level >= self.drop_levels && level <= self.levels());
        let base = self.row_count >> self.drop_levels;
        let level_len = self.row_count >> level;
        2 * base - 2 * level_len
    }

    #[inline]
    pub(crate) fn upper_digest(&self, level: usize, idx: usize) -> [u8; 32] {
        let offset = self.upper_offset(level);
        self.upper_digests[offset + idx]
    }

    #[must_use]
    pub(crate) fn cap(&self, cap_height: usize) -> p3_symmetric::MerkleCap<Goldilocks, [u8; 32]> {
        let levels = self.levels();
        let eff = cap_height.min(levels);
        let level = levels - eff;
        assert!(
            level >= self.drop_levels,
            "cap level {level} lies below truncated tree drop_levels {}",
            self.drop_levels
        );
        let start = self.upper_offset(level);
        let len = self.row_count >> level;
        p3_symmetric::MerkleCap::new(self.upper_digests[start..start + len].to_vec())
    }

    #[inline]
    fn compress_pair(&self, left: [u8; 32], right: [u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 64];
        buf[..32].copy_from_slice(&left);
        buf[32..].copy_from_slice(&right);
        self.compress_domain().hash_bytes(&buf)
    }

    /// Rebuilds levels `0..drop_levels` for each subtree in `subs`, injecting
    /// any matrices at heights `row_count >> 1 ..= row_count >> drop_levels`,
    /// and verifies every rebuilt subtree root against `upper_digests`.
    fn rebuild_subtrees(
        &self,
        subs: &[usize],
        mut hash_rows: impl FnMut(usize, &[usize]) -> Vec<[u8; 32]>,
    ) -> Result<Vec<Vec<Vec<[u8; 32]>>>, usize> {
        let k = self.drop_levels;
        debug_assert!(k > 0 && !subs.is_empty());
        let span0 = 1usize << k;
        let mut rows0 = Vec::with_capacity(subs.len() * span0);
        for &sub in subs {
            let base = sub << k;
            rows0.extend(base..base + span0);
        }
        let hashes0 = hash_rows(self.row_count, &rows0);
        assert_eq!(hashes0.len(), rows0.len());

        let mut levels_per_sub: Vec<Vec<Vec<[u8; 32]>>> = hashes0
            .chunks_exact(span0)
            .map(|chunk| {
                let mut v = Vec::with_capacity(k);
                v.push(chunk.to_vec());
                v
            })
            .collect();

        for level in 1..=k {
            let h_l = self.row_count >> level;
            let span = 1usize << (k - level);
            let mut next_per_sub: Vec<Vec<[u8; 32]>> = levels_per_sub
                .iter()
                .map(|sub_levels| {
                    sub_levels[level - 1]
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .map(|&[left, right]| self.compress_pair(left, right))
                        .collect()
                })
                .collect();

            if self.dimensions.iter().any(|d| d.height == h_l) {
                let mut rows_l = Vec::with_capacity(subs.len() * span);
                for &sub in subs {
                    let base = sub << (k - level);
                    rows_l.extend(base..base + span);
                }
                let inj_hashes = hash_rows(h_l, &rows_l);
                assert_eq!(inj_hashes.len(), rows_l.len());
                for (sub_next, inj_chunk) in
                    next_per_sub.iter_mut().zip(inj_hashes.chunks_exact(span))
                {
                    for (dst, &inj) in sub_next.iter_mut().zip(inj_chunk) {
                        *dst = self.compress_pair(*dst, inj);
                    }
                }
            }

            if level < k {
                for (sub_levels, next) in levels_per_sub.iter_mut().zip(next_per_sub) {
                    sub_levels.push(next);
                }
            } else {
                for (pos, &sub) in subs.iter().enumerate() {
                    if next_per_sub[pos][0] != self.upper_digest(k, sub) {
                        return Err(sub);
                    }
                }
            }
        }
        Ok(levels_per_sub)
    }

    /// Fast `<0.2ms` consistency spot-check covering every active height in
    /// `self.dimensions`. Returns `false` if any checked leaf or injected
    /// height disagrees with the retained `upper_digests`.
    pub(crate) fn verify_spot_check(
        &self,
        mut hash_rows: impl FnMut(usize, &[usize]) -> Vec<[u8; 32]>,
    ) -> bool {
        let k = self.drop_levels;
        let base_count = self.row_count >> k;
        let subs: Vec<usize> = if base_count >= 2 {
            vec![0, base_count - 1]
        } else {
            vec![0]
        };
        if k == 0 {
            let hashes = hash_rows(self.row_count, &subs);
            if hashes.len() != subs.len() {
                return false;
            }
            for (&row, &digest) in subs.iter().zip(&hashes) {
                if digest != self.upper_digest(0, row) {
                    return false;
                }
            }
        } else if self.rebuild_subtrees(&subs, &mut hash_rows).is_err() {
            return false;
        }

        // Verify every injected height strictly above `drop_levels` (`h_l < row_count >> k`).
        let levels = self.levels();
        for level in (k + 1)..=levels {
            let h_l = self.row_count >> level;
            if !self.dimensions.iter().any(|d| d.height == h_l) {
                continue;
            }
            let check_rows: Vec<usize> = if h_l >= 2 { vec![0, h_l - 1] } else { vec![0] };
            let inj = hash_rows(h_l, &check_rows);
            if inj.len() != check_rows.len() {
                return false;
            }
            for (&j, &inj_digest) in check_rows.iter().zip(&inj) {
                let left = self.upper_digest(level - 1, 2 * j);
                let right = self.upper_digest(level - 1, 2 * j + 1);
                let pair = self.compress_pair(left, right);
                if self.compress_pair(pair, inj_digest) != self.upper_digest(level, j) {
                    return false;
                }
            }
        }
        true
    }

    #[must_use]
    pub(crate) fn open_single_proof(
        &self,
        index: usize,
        cap_height: usize,
        hash_rows: impl FnMut(usize, &[usize]) -> Vec<[u8; 32]>,
    ) -> Vec<[u8; 32]> {
        assert!(
            index < self.row_count,
            "truncated Merkle index out of bounds"
        );
        let levels = self.levels();
        let eff = cap_height.min(levels);
        let proof_levels = levels - eff;
        assert!(
            self.drop_levels <= proof_levels,
            "truncated tree drop_levels {} exceeds proof_levels {proof_levels}",
            self.drop_levels
        );
        let mut proof = Vec::with_capacity(proof_levels);
        if self.drop_levels > 0 {
            let sub = index >> self.drop_levels;
            let rebuilt = self
                .rebuild_subtrees(&[sub], hash_rows)
                .expect("truncated Merkle subtree root mismatch during open_batch");
            let mask = (1usize << self.drop_levels) - 1;
            let local = index & mask;
            for (level, layer) in rebuilt[0].iter().enumerate() {
                proof.push(layer[(local >> level) ^ 1]);
            }
        }
        for level in self.drop_levels..proof_levels {
            proof.push(self.upper_digest(level, (index >> level) ^ 1));
        }
        proof
    }

    #[must_use]
    pub(crate) fn open_multi_proof(
        &self,
        indices: &[usize],
        cap_height: usize,
        hash_rows: impl FnMut(usize, &[usize]) -> Vec<[u8; 32]>,
    ) -> PrunedMerklePaths<u8, 32> {
        if indices.is_empty() {
            return PrunedMerklePaths {
                sibling_hashes: Vec::new(),
            };
        }
        assert!(
            indices.iter().all(|&idx| idx < self.row_count),
            "truncated Merkle index out of bounds"
        );
        let levels = self.levels();
        let eff = cap_height.min(levels);
        let proof_levels = levels - eff;
        assert!(
            self.drop_levels <= proof_levels,
            "truncated tree drop_levels {} exceeds proof_levels {proof_levels}",
            self.drop_levels
        );

        let mut nodes: Vec<usize> = indices.to_vec();
        nodes.sort_unstable();
        nodes.dedup();

        let (subs, rebuilt) = if self.drop_levels > 0 {
            let mut subs: Vec<usize> = nodes.iter().map(|&idx| idx >> self.drop_levels).collect();
            subs.dedup();
            let rebuilt = self
                .rebuild_subtrees(&subs, hash_rows)
                .expect("truncated Merkle subtree root mismatch during open_multi_batch");
            (subs, rebuilt)
        } else {
            (Vec::new(), Vec::new())
        };

        let mut sibling_hashes = Vec::new();
        let mut parents = Vec::with_capacity(nodes.len());
        for level in 0..proof_levels {
            parents.clear();
            let mut i = 0;
            while i < nodes.len() {
                let group = nodes[i] >> 1;
                let group_start = group << 1;
                let mut member = i;
                for bit in 0..2usize {
                    let child = group_start + bit;
                    if member < nodes.len() && nodes[member] == child {
                        member += 1;
                    } else {
                        let sibling = if level < self.drop_levels {
                            let shift = self.drop_levels - level;
                            let sub = child >> shift;
                            let local = child & ((1usize << shift) - 1);
                            let pos = subs
                                .binary_search(&sub)
                                .expect("sibling subtree must be rebuilt");
                            rebuilt[pos]
                                .get(level)
                                .expect("rebuilt subtree covers drop_levels")[local]
                        } else {
                            self.upper_digest(level, child)
                        };
                        sibling_hashes.push(sibling);
                    }
                }
                parents.push(group);
                i = member;
            }
            core::mem::swap(&mut nodes, &mut parents);
        }

        PrunedMerklePaths { sibling_hashes }
    }
}

impl Drop for CudaMixedMerkleTree {
    fn drop(&mut self) {
        // SAFETY: this wrapper uniquely owns the handle and drops it once.
        unsafe {
            let _ = multi_stark_cuda_mixed_merkle_destroy(self.device_id, self.handle.as_ptr());
        }
    }
}

/// Bounded-memory queue that batches small Tier-1 resident matrices by
/// `(height, shift)` with `release_traces = true`.
pub(crate) struct PendingResidentLdeBatch {
    items: Vec<(usize, Goldilocks, RowMajorMatrix<Goldilocks>)>,
    pending_trace_bytes: usize,
    pending_lde_bytes: usize,
}

impl PendingResidentLdeBatch {
    const MAX_ITEM_TRACE_BYTES: usize = 4usize << 20;
    const MAX_TOTAL_TRACE_BYTES: usize = 16usize << 20;
    const MAX_BATCH_TEMP_BYTES: usize = 32usize << 20;

    #[must_use]
    pub(crate) const fn new() -> Self {
        Self {
            items: Vec::new(),
            pending_trace_bytes: 0,
            pending_lde_bytes: 0,
        }
    }

    #[must_use]
    pub(crate) const fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[must_use]
    pub(crate) fn can_defer(
        &self,
        trace_bytes: usize,
        lde_bytes: usize,
        free_bytes: usize,
        reserve: usize,
    ) -> bool {
        trace_bytes <= Self::MAX_ITEM_TRACE_BYTES
            && self.pending_trace_bytes.saturating_add(trace_bytes) <= Self::MAX_TOTAL_TRACE_BYTES
            && self
                .pending_lde_bytes
                .saturating_add(lde_bytes)
                .saturating_add(Self::MAX_BATCH_TEMP_BYTES)
                .saturating_add(reserve)
                <= free_bytes
    }

    pub(crate) fn push(
        &mut self,
        index: usize,
        shift: Goldilocks,
        matrix: RowMajorMatrix<Goldilocks>,
        trace_bytes: usize,
        lde_bytes: usize,
    ) {
        self.pending_trace_bytes = self.pending_trace_bytes.saturating_add(trace_bytes);
        self.pending_lde_bytes = self.pending_lde_bytes.saturating_add(lde_bytes);
        self.items.push((index, shift, matrix));
    }

    pub(crate) fn flush_into(
        &mut self,
        dft: &CudaDft,
        added_bits: usize,
        resident: &mut [Option<CudaLde>],
    ) {
        if self.items.is_empty() {
            return;
        }
        let items = core::mem::take(&mut self.items);
        self.pending_trace_bytes = 0;
        self.pending_lde_bytes = 0;
        let mut groups: std::collections::BTreeMap<(usize, u64), (Goldilocks, Vec<usize>)> =
            std::collections::BTreeMap::new();
        for (pos, (_, shift, mat)) in items.iter().enumerate() {
            groups
                .entry((mat.height(), shift.as_canonical_u64()))
                .or_insert_with(|| (*shift, Vec::new()))
                .1
                .push(pos);
        }
        for (shift, positions) in groups.into_values() {
            let mats: Vec<&RowMajorMatrix<Goldilocks>> =
                positions.iter().map(|&pos| &items[pos].2).collect();
            let ldes = dft.coset_lde_batch_resident_many(
                &mats,
                added_bits,
                shift,
                true,
                Self::MAX_BATCH_TEMP_BYTES,
            );
            for (pos, lde) in positions.into_iter().zip(ldes) {
                resident[items[pos].0] = Some(lde);
            }
        }
    }
}

const BLAKE3_GRIND_MAX_STACK: usize = 54;
const BLAKE3_HOST_CHUNK_START: u32 = 1 << 0;
const BLAKE3_HOST_CHUNK_END: u32 = 1 << 1;
const BLAKE3_HOST_PARENT: u32 = 1 << 2;
const BLAKE3_HOST_MSG_SCHEDULE: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];

#[repr(C)]
struct Blake3GrindParams {
    chunk_counter: u64,
    key_words: [u32; 8],
    mid_cv: [u32; 8],
    tail_words: [u32; 16],
    domain_flags: u32,
    tail_len: u32,
    full_blocks: u32,
    stack_len: u32,
    stack_cvs: [[u32; 8]; BLAKE3_GRIND_MAX_STACK],
}

#[inline]
fn blake3_g_host(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(x);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(y);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

fn blake3_compress_host(
    cv: [u32; 8],
    block: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 8] {
    let iv = crate::p3_adapter::domain_blake3::BLAKE3_IV;
    let counter_lo = u32::try_from(counter & 0xFFFF_FFFF).expect("low 32 bits fit u32");
    let counter_hi = u32::try_from(counter >> 32).expect("high 32 bits fit u32");
    let mut state = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], iv[0], iv[1], iv[2], iv[3],
        counter_lo, counter_hi, block_len, flags,
    ];
    for schedule in BLAKE3_HOST_MSG_SCHEDULE {
        blake3_g_host(
            &mut state,
            0,
            4,
            8,
            12,
            block[schedule[0]],
            block[schedule[1]],
        );
        blake3_g_host(
            &mut state,
            1,
            5,
            9,
            13,
            block[schedule[2]],
            block[schedule[3]],
        );
        blake3_g_host(
            &mut state,
            2,
            6,
            10,
            14,
            block[schedule[4]],
            block[schedule[5]],
        );
        blake3_g_host(
            &mut state,
            3,
            7,
            11,
            15,
            block[schedule[6]],
            block[schedule[7]],
        );
        blake3_g_host(
            &mut state,
            0,
            5,
            10,
            15,
            block[schedule[8]],
            block[schedule[9]],
        );
        blake3_g_host(
            &mut state,
            1,
            6,
            11,
            12,
            block[schedule[10]],
            block[schedule[11]],
        );
        blake3_g_host(
            &mut state,
            2,
            7,
            8,
            13,
            block[schedule[12]],
            block[schedule[13]],
        );
        blake3_g_host(
            &mut state,
            3,
            4,
            9,
            14,
            block[schedule[14]],
            block[schedule[15]],
        );
    }
    [
        state[0] ^ state[8],
        state[1] ^ state[9],
        state[2] ^ state[10],
        state[3] ^ state[11],
        state[4] ^ state[12],
        state[5] ^ state[13],
        state[6] ^ state[14],
        state[7] ^ state[15],
    ]
}

fn load_block_words_host(bytes: &[u8]) -> [u32; 16] {
    let mut padded = [0u8; 64];
    padded[..bytes.len()].copy_from_slice(bytes);
    let mut words = [0u32; 16];
    let (chunks, _) = padded.as_chunks::<4>();
    for (w, &chunk) in words.iter_mut().zip(chunks) {
        *w = u32::from_le_bytes(chunk);
    }
    words
}

fn build_blake3_grind_params(domain: Blake3Domain, input: &[u8]) -> Blake3GrindParams {
    let key_words = domain.key_words();
    let domain_flags = domain.domain_flags();
    let full_chunks = input.len() / 1024;
    let rem = input.len() % 1024;
    let full_blocks = rem / 64;
    let tail_len = rem % 64;

    let mut stack_cvs = [[0u32; 8]; BLAKE3_GRIND_MAX_STACK];
    let mut stack_len = 0usize;
    for chunk_idx in 0..full_chunks {
        let chunk = &input[chunk_idx * 1024..(chunk_idx + 1) * 1024];
        let counter = u64::try_from(chunk_idx).expect("chunk index fits u64");
        let mut cv = key_words;
        for block_idx in 0..16usize {
            let block = load_block_words_host(&chunk[block_idx * 64..(block_idx + 1) * 64]);
            let mut flags = domain_flags;
            if block_idx == 0 {
                flags |= BLAKE3_HOST_CHUNK_START;
            }
            if block_idx == 15 {
                flags |= BLAKE3_HOST_CHUNK_END;
            }
            cv = blake3_compress_host(cv, block, counter, 64, flags);
        }
        let mut total_chunks = counter + 1;
        while (total_chunks & 1) == 0 {
            stack_len -= 1;
            let left = stack_cvs[stack_len];
            let mut parent_block = [0u32; 16];
            parent_block[..8].copy_from_slice(&left);
            parent_block[8..].copy_from_slice(&cv);
            cv = blake3_compress_host(
                key_words,
                parent_block,
                0,
                64,
                domain_flags | BLAKE3_HOST_PARENT,
            );
            total_chunks >>= 1;
        }
        stack_cvs[stack_len] = cv;
        stack_len += 1;
    }

    let chunk_counter = u64::try_from(full_chunks).expect("chunk count fits u64");
    let mut mid_cv = key_words;
    let partial_chunk = &input[full_chunks * 1024..];
    for block_idx in 0..full_blocks {
        let block = load_block_words_host(&partial_chunk[block_idx * 64..(block_idx + 1) * 64]);
        let flags = domain_flags
            | if block_idx == 0 {
                BLAKE3_HOST_CHUNK_START
            } else {
                0
            };
        mid_cv = blake3_compress_host(mid_cv, block, chunk_counter, 64, flags);
    }
    let tail_words = load_block_words_host(&partial_chunk[full_blocks * 64..]);

    Blake3GrindParams {
        chunk_counter,
        key_words,
        mid_cv,
        tail_words,
        domain_flags,
        tail_len: u32::try_from(tail_len).expect("tail_len < 64"),
        full_blocks: u32::try_from(full_blocks).expect("full_blocks < 16"),
        stack_len: u32::try_from(stack_len).expect("stack_len <= 54"),
        stack_cvs,
    }
}

pub(crate) fn blake3_grind_on_device(
    device_id: i32,
    domain: Blake3Domain,
    input_buffer: &[u8],
    bits: usize,
    order: u64,
) -> Option<u64> {
    if unsafe { multi_stark_cuda_has_device(device_id) } == 0 {
        return None;
    }
    let params = build_blake3_grind_params(domain, input_buffer);
    let mask = (1u64 << bits) - 1;
    let window_shift = bits.saturating_add(2).clamp(22, 27);
    let window = 1u64 << window_shift;
    let mut base = 0u64;
    while base < order {
        let count = order.saturating_sub(base).min(window);
        let mut found = u64::MAX;
        // SAFETY: `params` and `found` are live for the synchronous FFI call.
        let status = unsafe {
            multi_stark_cuda_blake3_grind(device_id, &params, base, count, mask, &mut found)
        };
        if status != 0 {
            return None;
        }
        if found != u64::MAX {
            return Some(found);
        }
        base = base.saturating_add(count);
    }
    None
}

/// Searches `[0, order)` on the configured CUDA device for the smallest
/// BLAKE3 proof-of-work witness matching `bits` trailing zero bits in the
/// final 8 digest bytes, returning `None` if no CUDA device is available.
pub(crate) fn try_blake3_grind(
    domain: Blake3Domain,
    input_buffer: &[u8],
    bits: usize,
    order: u64,
) -> Option<u64> {
    blake3_grind_on_device(configured_device(), domain, input_buffer, bits, order)
}

unsafe extern "C" {
    fn multi_stark_cuda_has_device(device_id: i32) -> i32;
    fn multi_stark_cuda_blake3_grind(
        device_id: i32,
        params: *const Blake3GrindParams,
        base: u64,
        count: u64,
        mask: u64,
        found_witness: *mut u64,
    ) -> i32;
    fn multi_stark_cuda_release_memory() -> i32;
    fn multi_stark_cuda_trim_device_memory(device_id: i32, keep_bytes: usize) -> i32;
    fn multi_stark_cuda_memory_info(
        device_id: i32,
        free_bytes: *mut usize,
        total_bytes: *mut usize,
    ) -> i32;

    fn multi_stark_cuda_dft_batch(
        device_id: i32,
        values: *mut u64,
        height: usize,
        width: usize,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_coset_lde_batch(
        device_id: i32,
        output: *mut u64,
        input: *const u64,
        height: usize,
        width: usize,
        added_bits: usize,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_release_lde_constants(device_id: i32, height: usize, shift: u64) -> i32;
    fn multi_stark_cuda_stream_synchronize(device_id: i32) -> i32;
    fn multi_stark_cuda_fri_combine_traces(
        device_id: i32,
        ext_degree: usize,
        ext_w: u64,
        height: usize,
        matrix_count: usize,
        traces: *const *const u64,
        widths: *const usize,
        weights: *const u64,
        weight_count: usize,
        term_counts: *const usize,
        term_slots: *const usize,
        term_offsets: *const u64,
        term_ys: *const u64,
        slot_count: usize,
        out: *mut u64,
    ) -> i32;

    fn multi_stark_cuda_fri_combine_device_traces(
        device_id: i32,
        ext_degree: usize,
        ext_w: u64,
        height: usize,
        matrix_count: usize,
        trace_handles: *const *const c_void,
        weights: *const u64,
        weight_count: usize,
        term_counts: *const usize,
        term_slots: *const usize,
        term_offsets: *const u64,
        term_ys: *const u64,
        slot_count: usize,
        out: *mut u64,
    ) -> i32;

    fn multi_stark_cuda_fri_combine_device_traces_resident(
        device_id: i32,
        ext_degree: usize,
        ext_w: u64,
        height: usize,
        matrix_count: usize,
        trace_handles: *const *const c_void,
        weights: *const u64,
        weight_count: usize,
        term_counts: *const usize,
        term_slots: *const usize,
        term_offsets: *const u64,
        term_ys: *const u64,
        row0_sub: *const u64,
        slot_count: usize,
        out_handles: *mut *mut c_void,
    ) -> i32;

    fn multi_stark_cuda_barycentric_sums(
        device_id: i32,
        trace: *const u64,
        height: usize,
        width: usize,
        points: *const u64,
        query_count: usize,
        omega: u64,
        out: *mut u64,
    ) -> i32;

    fn multi_stark_cuda_barycentric_device_sums(
        device_id: i32,
        trace_handle: *const c_void,
        points: *const u64,
        query_count: usize,
        omega: u64,
        out: *mut u64,
    ) -> i32;

    fn multi_stark_cuda_vandermonde_sums(
        device_id: i32,
        coeffs: *const u64,
        height: usize,
        width: usize,
        u_points: *const u64,
        query_count: usize,
        out: *mut u64,
    ) -> i32;

    fn multi_stark_cuda_vandermonde_device_sums(
        device_id: i32,
        trace_handle: *const c_void,
        u_points: *const u64,
        query_count: usize,
        out: *mut u64,
    ) -> i32;

    fn multi_stark_cuda_barycentric_device_sums_batch(
        device_id: i32,
        trace_handles: *const *const c_void,
        matrix_count: usize,
        points: *const u64,
        query_count: usize,
        omega: u64,
        outs: *const *mut u64,
    ) -> i32;

    fn multi_stark_cuda_vandermonde_device_sums_batch(
        device_id: i32,
        trace_handles: *const *const c_void,
        matrix_count: usize,
        u_points: *const u64,
        query_count: usize,
        outs: *const *mut u64,
    ) -> i32;

    fn multi_stark_cuda_vandermonde_coset_device_sums_batch(
        device_id: i32,
        trace_handles: *const *const c_void,
        matrix_count: usize,
        u0_pow_m: *const u64,
        subtree_count: usize,
        coset_size: usize,
        outs: *const *mut u64,
        supported_out: *mut i32,
    ) -> i32;

    fn multi_stark_cuda_trace_to_shifted_coeffs(
        device_id: i32,
        handle: *mut *mut c_void,
        trace_handle: *const c_void,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_trace_to_shifted_coeffs_in_place(
        device_id: i32,
        trace_handle: *mut c_void,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_trace_upload(
        device_id: i32,
        handle: *mut *mut c_void,
        host: *const u64,
        height: usize,
        width: usize,
    ) -> i32;

    fn multi_stark_cuda_trace_generate(
        device_id: i32,
        handle: *mut *mut c_void,
        height: usize,
        width: usize,
        context: *mut c_void,
        writer: unsafe extern "C" fn(*mut c_void, i32, *mut u64, usize, usize) -> i32,
    ) -> i32;

    fn multi_stark_cuda_trace_from_device_1x(
        device_id: i32,
        handle: *mut *mut c_void,
        dev_ptr: *mut u64,
        height: usize,
        width: usize,
    ) -> i32;

    fn multi_stark_cuda_coset_lde_from_trace(
        device_id: i32,
        handle: *mut *mut c_void,
        trace: *const c_void,
        column_start: usize,
        columns: usize,
        added_bits: usize,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_coset_lde_create(
        device_id: i32,
        handle: *mut *mut c_void,
        input: *const u64,
        height: usize,
        width: usize,
        added_bits: usize,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_s1_profile_take(out: *mut u64);

    fn multi_stark_cuda_coset_lde_create_batch(
        device_id: i32,
        handles: *mut *mut c_void,
        inputs: *const *const u64,
        widths: *const usize,
        count: usize,
        height: usize,
        added_bits: usize,
        plan: *const RawPlan,
        release_traces: bool,
    ) -> i32;

    fn multi_stark_cuda_coset_lde_from_device_1x_batch(
        device_id: i32,
        handles: *mut *mut c_void,
        traces: *const *mut u64,
        widths: *const usize,
        keep_traces: *const u8,
        count: usize,
        height: usize,
        added_bits: usize,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_lde_take_trace(
        device_id: i32,
        handle: *mut c_void,
        trace_out: *mut *mut u64,
    ) -> i32;

    fn multi_stark_cuda_free_device_ptr(device_id: i32, ptr: *mut u64) -> i32;

    fn multi_stark_cuda_coset_lde_in_place_batch(
        device_id: i32,
        handles: *const *mut c_void,
        count: usize,
        height: usize,
        added_bits: usize,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_forward_in_place_batch(
        device_id: i32,
        handles: *const *mut c_void,
        count: usize,
        height: usize,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_quotient_forward_batch(
        device_id: i32,
        handles: *const *mut c_void,
        count: usize,
        quotient_size: usize,
        ext_degree: usize,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_quotient_forward_zk_batch(
        device_id: i32,
        handles: *const *mut c_void,
        count: usize,
        quotient_size: usize,
        ext_degree: usize,
        plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_quotient_gather_slices_batch(
        device_id: i32,
        handles: *const *mut c_void,
        quotient_sizes: *const usize,
        quotient_degrees: *const usize,
        slice_weights: *const *const u64,
        count: usize,
        ext_degree: usize,
        log_blowup: usize,
    ) -> i32;

    fn multi_stark_cuda_shifted_coeffs_to_lde_shifted(
        device_id: i32,
        handle: *mut *mut c_void,
        shifted_coeffs: *const u64,
        coeff_height: usize,
        width: usize,
        log_blowup: usize,
        relative_shift: u64,
        lde_plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_shifted_coeffs_from_trace(
        device_id: i32,
        handle: *mut *mut c_void,
        trace: *const c_void,
        column_start: usize,
        columns: usize,
        added_bits: usize,
        relative_shift: u64,
        lde_plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_shifted_coeffs_from_trace_colmajor(
        device_id: i32,
        handle: *mut *mut c_void,
        trace: *const c_void,
        column_start: usize,
        columns: usize,
        added_bits: usize,
        relative_shift: u64,
        lde_plan: *const RawPlan,
    ) -> i32;

    fn multi_stark_cuda_prepare_lde_constants(device_id: i32, plan: *const RawPlan) -> i32;
    fn multi_stark_cuda_lde_create_from_host(
        device_id: i32,
        handle: *mut *mut c_void,
        input: *const u64,
        height: usize,
        width: usize,
    ) -> i32;
    fn multi_stark_cuda_zero_lde_create(
        device_id: i32,
        handle: *mut *mut c_void,
        height: usize,
        width: usize,
    ) -> i32;

    fn multi_stark_cuda_lde_copy_to_host(
        device_id: i32,
        handle: *const c_void,
        output: *mut u64,
    ) -> i32;
    fn multi_stark_cuda_lde_copy_rows_to_host(
        device_id: i32,
        handle: *const c_void,
        output: *mut u64,
        start_row: usize,
        num_rows: usize,
    ) -> i32;
    fn multi_stark_cuda_lde_release_trace(device_id: i32, handle: *mut c_void) -> i32;
    fn multi_stark_cuda_lde_release_values(device_id: i32, handle: *mut c_void) -> i32;
    fn multi_stark_cuda_lde_create_trace_view(
        device_id: i32,
        handle: *mut *mut c_void,
        lde_height: usize,
        width: usize,
    ) -> i32;
    fn multi_stark_cuda_lde_attach_trace(
        device_id: i32,
        handle: *mut c_void,
        trace: *const u64,
        height: usize,
        width: usize,
    ) -> i32;

    fn multi_stark_cuda_copy_to_device(
        device_id: i32,
        output: *mut u64,
        input: *const u64,
        words: usize,
    ) -> i32;

    #[cfg(test)]
    fn multi_stark_cuda_lde_copy_row(
        device_id: i32,
        handle: *const c_void,
        row: usize,
        output: *mut u64,
    ) -> i32;

    fn multi_stark_cuda_lde_copy_rows(
        device_id: i32,
        handle: *const c_void,
        rows: *const u64,
        row_count: usize,
        output: *mut u64,
    ) -> i32;

    fn multi_stark_cuda_lde_destroy(device_id: i32, handle: *mut c_void) -> i32;

    #[cfg(test)]
    fn multi_stark_cuda_constraint_graph(
        device_id: i32,
        output: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        roots: *const u32,
        root_count: usize,
        preprocessed_handle: *const c_void,
        main_handle: *const c_void,
        stage2_handle: *const c_void,
        publics: *const u64,
        public_count: usize,
        selectors: *const u64,
        quotient_size: usize,
        next_step: usize,
    ) -> i32;
    fn multi_stark_cuda_quotient_values(
        device_id: i32,
        output: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        preprocessed_handle: *const c_void,
        main_handle: *const c_void,
        stage2_handle: *const c_void,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        ext_w: u64,
        quotient_size: usize,
        next_step: usize,
    ) -> i32;
    fn multi_stark_cuda_quotient_lde(
        device_id: i32,
        output_handle: *mut *mut c_void,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        preprocessed_handle: *const c_void,
        main_handle: *const c_void,
        stage2_handle: *const c_void,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        ext_w: u64,
        quotient_size: usize,
        next_step: usize,
        quotient_degree: usize,
        log_blowup: usize,
        quotient_plan: *const RawPlan,
        lde_plan: *const RawPlan,
        slice_weights: *const u64,
    ) -> i32;
    fn multi_stark_cuda_quotient_lde_mixed(
        device_id: i32,
        output_handle: *mut *mut c_void,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        preprocessed_handle: *const c_void,
        preprocessed_host: *const u64,
        preprocessed_height: usize,
        preprocessed_width: usize,
        main_handle: *const c_void,
        main_host: *const u64,
        main_height: usize,
        main_width: usize,
        stage2_handle: *const c_void,
        stage2_host: *const u64,
        stage2_height: usize,
        stage2_width: usize,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        ext_w: u64,
        quotient_size: usize,
        next_step: usize,
        quotient_degree: usize,
        log_blowup: usize,
        quotient_plan: *const RawPlan,
        lde_plan: *const RawPlan,
        slice_weights: *const u64,
    ) -> i32;
    fn multi_stark_cuda_mixed_lde_open_row(
        device_id: i32,
        output: *mut u64,
        handles: *const *const c_void,
        handle_count: usize,
        max_height: usize,
        index: usize,
    ) -> i32;
    fn multi_stark_cuda_mixed_lde_open_rows(
        device_id: i32,
        output: *mut u64,
        handles: *const *const c_void,
        handle_count: usize,
        max_height: usize,
        indices: *const u64,
        query_count: usize,
    ) -> i32;
    #[cfg(test)]
    fn multi_stark_cuda_lde_interpolate(
        device_id: i32,
        output: *mut u64,
        handle: *const c_void,
        height: usize,
        inv_denoms: *const u64,
        coset: *const u64,
        scale: *const u64,
        ext_w: u64,
    ) -> i32;
    fn multi_stark_cuda_fri_workspace_create(
        device_id: i32,
        handle: *mut *mut c_void,
        points: *const u64,
        counts: *const usize,
        point_count: usize,
        coset: *const u64,
        coset_count: usize,
        ext_w: u64,
    ) -> i32;
    fn multi_stark_cuda_fri_interpolate_batch(
        device_id: i32,
        handle: *mut c_void,
        output: *mut u64,
        output_count: usize,
        tasks: *const c_void,
        task_count: usize,
        ext_w: u64,
    ) -> i32;
    fn multi_stark_cuda_fri_reduce_batch(
        device_id: i32,
        handle: *mut c_void,
        tasks: *const c_void,
        task_count: usize,
        alpha: *const u64,
        alpha_count: usize,
        ext_w: u64,
    ) -> i32;
    fn multi_stark_cuda_fri_workspace_destroy(device_id: i32, handle: *mut c_void) -> i32;
    fn multi_stark_cuda_reduced_into_lde(
        device_id: i32,
        output: *mut *mut c_void,
        reduced: *mut c_void,
    ) -> i32;
    fn multi_stark_cuda_fri_fold_resident(
        device_id: i32,
        output: *mut *mut c_void,
        input: *const c_void,
        next_reduced: *const c_void,
        beta: *const u64,
        log_arity: usize,
        beta_power0: u64,
        beta_power1: u64,
        g_inv: u64,
        ext_w: u64,
    ) -> i32;
    fn multi_stark_cuda_lookup_graph_lde(
        device_id: i32,
        output_handle: *mut *mut c_void,
        total: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        preprocessed_handle: *const c_void,
        preprocessed_host: *const u64,
        main_handle: *const c_void,
        group_size: usize,
        beta: *const u64,
        gamma: *const u64,
        ext_w: u64,
        added_bits: usize,
        plan: *const RawPlan,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde(
        device_id: i32,
        output_handle: *mut *mut c_void,
        total: *mut u64,
        multiplicities: *const u64,
        args: *const u64,
        arg_offsets: *const usize,
        height: usize,
        num_lookups: usize,
        args_width: usize,
        group_size: usize,
        beta: *const u64,
        gamma: *const u64,
        ext_w: u64,
        added_bits: usize,
        plan: *const RawPlan,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde_begin_partitioned(
        device_id: i32,
        pending_handle: *mut *mut c_void,
        arg_offsets: *const usize,
        height: usize,
        num_lookups: usize,
        args_width: usize,
        group_size: usize,
        added_bits: usize,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde_gpu_rows_partitioned(
        device_id: i32,
        pending_handle: *mut c_void,
        multiplicities: *const u64,
        args: *const u64,
        row_start: usize,
        rows: usize,
        beta: *const u64,
        gamma: *const u64,
        ext_w: u64,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde_cpu_rows_partitioned(
        device_id: i32,
        pending_handle: *mut c_void,
        deltas: *const u64,
        row_start: usize,
        rows: usize,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde_finish_partitioned(
        device_id: i32,
        pending_handle: *mut c_void,
        output_handle: *mut *mut c_void,
        total: *mut u64,
        plan: *const RawPlan,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde_cancel_partitioned(
        device_id: i32,
        pending_handle: *mut c_void,
    ) -> i32;
    fn multi_stark_cuda_reduced_create(
        device_id: i32,
        handle: *mut *mut c_void,
        height: usize,
    ) -> i32;
    fn multi_stark_cuda_reduced_add_host(
        device_id: i32,
        handle: *mut c_void,
        values: *const u64,
        height: usize,
    ) -> i32;
    #[cfg(test)]
    fn multi_stark_cuda_reduced_add(
        device_id: i32,
        reduced: *mut c_void,
        lde: *const c_void,
        height: usize,
        inv: *const u64,
        alpha: *const u64,
        reduced_y: *const u64,
        offset: *const u64,
        ext_w: u64,
    ) -> i32;
    #[cfg(test)]
    fn multi_stark_cuda_reduced_copy(
        device_id: i32,
        handle: *const c_void,
        output: *mut u64,
    ) -> i32;
    fn multi_stark_cuda_reduced_destroy(device_id: i32, handle: *mut c_void) -> i32;

    fn multi_stark_cuda_error_string(status: i32) -> *const c_char;

    fn multi_stark_cuda_blake3_hash_rows(
        device_id: i32,
        digests: *mut u8,
        messages: *const u8,
        message_bytes: usize,
        message_count: usize,
    ) -> i32;

    #[cfg(test)]
    fn multi_stark_cuda_blake3_merkle_root(
        device_id: i32,
        root: *mut u8,
        rows: *const u8,
        row_bytes: usize,
        row_count: usize,
    ) -> i32;

    #[cfg(test)]
    fn multi_stark_cuda_merkle_create(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        rows: *const u8,
        row_bytes: usize,
        row_count: usize,
    ) -> i32;

    #[cfg(test)]
    fn multi_stark_cuda_merkle_open(
        device_id: i32,
        handle: *const c_void,
        index: usize,
        row: *mut u8,
        siblings: *mut u8,
    ) -> i32;

    #[cfg(test)]
    fn multi_stark_cuda_merkle_destroy(device_id: i32, handle: *mut c_void) -> i32;

    #[cfg(test)]
    fn multi_stark_cuda_mixed_merkle_create(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        level_rows: *const *const u8,
        level_row_bytes: *const usize,
        level_heights: *const usize,
        level_count: usize,
    ) -> i32;

    fn multi_stark_cuda_mixed_merkle_open(
        device_id: i32,
        handle: *const c_void,
        index: usize,
        siblings: *mut u8,
    ) -> i32;
    fn multi_stark_cuda_mixed_merkle_open_batch(
        device_id: i32,
        handle: *const c_void,
        indices: *const u64,
        query_count: usize,
        siblings: *mut u8,
    ) -> i32;
    fn multi_stark_cuda_mixed_merkle_copy_upper(
        device_id: i32,
        handle: *const c_void,
        drop_levels: usize,
        dst: *mut u8,
        dst_digest_count: usize,
    ) -> i32;

    fn multi_stark_cuda_mixed_merkle_destroy(device_id: i32, handle: *mut c_void) -> i32;

    fn multi_stark_cuda_mixed_merkle_create_from_ldes(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        lde_handles: *const *const c_void,
        lde_count: usize,
    ) -> i32;
    fn multi_stark_cuda_mixed_merkle_create_hybrid(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        lde_handles: *const *const c_void,
        host_values: *const *const u64,
        widths: *const usize,
        heights: *const usize,
        matrix_count: usize,
        host_digest_groups: *const *const u8,
        host_digest_heights: *const usize,
        host_digest_group_count: usize,
    ) -> i32;
    fn multi_stark_cuda_hash_hybrid_height_group(
        device_id: i32,
        host_digests: *mut u8,
        lde_handles: *const *const c_void,
        host_values: *const *const u64,
        widths: *const usize,
        heights: *const usize,
        matrix_count: usize,
        height: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_merkle_create(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        codeword: *const c_void,
        arity: usize,
    ) -> i32;
    fn multi_stark_cuda_mixed_merkle_create_from_ldes_v6(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        lde_handles: *const *const c_void,
        lde_count: usize,
    ) -> i32;
    fn multi_stark_cuda_mixed_merkle_create_hybrid_v6(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        lde_handles: *const *const c_void,
        host_values: *const *const u64,
        widths: *const usize,
        heights: *const usize,
        matrix_count: usize,
        host_digest_groups: *const *const u8,
        host_digest_heights: *const usize,
        host_digest_group_count: usize,
    ) -> i32;
    fn multi_stark_cuda_hash_hybrid_height_group_v6(
        device_id: i32,
        host_digests: *mut u8,
        lde_handles: *const *const c_void,
        host_values: *const *const u64,
        widths: *const usize,
        heights: *const usize,
        matrix_count: usize,
        height: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_merkle_create_v6(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        codeword: *const c_void,
        arity: usize,
    ) -> i32;
    fn multi_stark_cuda_zk_leaf_salt_bytes() -> usize;
    fn multi_stark_cuda_mixed_merkle_create_from_ldes_v6zk(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        lde_handles: *const *const c_void,
        lde_count: usize,
        salt_seed: *const u8,
    ) -> i32;
    fn multi_stark_cuda_mixed_merkle_create_hybrid_v6zk(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        lde_handles: *const *const c_void,
        host_values: *const *const u64,
        widths: *const usize,
        heights: *const usize,
        matrix_count: usize,
        host_digest_groups: *const *const u8,
        host_digest_heights: *const usize,
        host_digest_group_count: usize,
        salt_seed: *const u8,
    ) -> i32;
    fn multi_stark_cuda_hash_hybrid_height_group_v6zk_range(
        device_id: i32,
        host_digests: *mut u8,
        lde_handles: *const *const c_void,
        host_values: *const *const u64,
        widths: *const usize,
        heights: *const usize,
        matrix_count: usize,
        height: usize,
        salt_seed: *const u8,
        total_height: usize,
        start_row: usize,
    ) -> i32;
    fn multi_stark_cuda_quotient_eval_device_blocks(
        device_id: i32,
        transformed_handle: *mut *mut c_void,
        host_values_output: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        ext_degree: usize,
        preprocessed_width: usize,
        main_width: usize,
        stage2_width: usize,
        loader_ctx: *mut c_void,
        loader: unsafe extern "C" fn(
            *mut c_void,
            usize,
            *mut *const c_void,
            *mut *const c_void,
            *mut *const c_void,
        ) -> i32,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        ext_w: u64,
        quotient_size: usize,
        next_step: usize,
        quotient_plan: *const RawPlan,
    ) -> i32;
    fn multi_stark_cuda_quotient_eval_device_blocks_zk(
        device_id: i32,
        transformed_handle: *mut *mut c_void,
        host_values_output: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        ext_degree: usize,
        preprocessed_width: usize,
        main_width: usize,
        stage2_width: usize,
        loader_ctx: *mut c_void,
        loader: unsafe extern "C" fn(
            *mut c_void,
            usize,
            *mut *const c_void,
            *mut *const c_void,
            *mut *const c_void,
            *mut *const c_void,
        ) -> i32,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        ext_w: u64,
        quotient_size: usize,
        next_step: usize,
        device_block_rows: usize,
        logup_use_first: bool,
        quotient_plan: *const RawPlan,
    ) -> i32;
    fn multi_stark_cuda_quotient_eval_blocks(
        device_id: i32,
        transformed_handle: *mut *mut c_void,
        host_values_output: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        preprocessed_handle: *const c_void,
        preprocessed_width: usize,
        preprocessed_callback: bool,
        main_handle: *const c_void,
        main_width: usize,
        main_callback: bool,
        stage2_handle: *const c_void,
        stage2_width: usize,
        stage2_callback: bool,
        loader_ctx: *mut c_void,
        loader: unsafe extern "C" fn(
            *mut c_void,
            usize,
            *mut *const u64,
            *mut *const u64,
            *mut *const u64,
        ) -> i32,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        ext_w: u64,
        quotient_size: usize,
        next_step: usize,
        max_staging_bytes: usize,
        quotient_plan: *const RawPlan,
    ) -> i32;
    fn multi_stark_cuda_quotient_eval_blocks_ext3(
        device_id: i32,
        transformed_handle: *mut *mut c_void,
        host_values_output: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        preprocessed_handle: *const c_void,
        preprocessed_width: usize,
        preprocessed_callback: bool,
        main_handle: *const c_void,
        main_width: usize,
        main_callback: bool,
        stage2_handle: *const c_void,
        stage2_width: usize,
        stage2_callback: bool,
        loader_ctx: *mut c_void,
        loader: unsafe extern "C" fn(
            *mut c_void,
            usize,
            *mut *const u64,
            *mut *const u64,
            *mut *const u64,
        ) -> i32,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        quotient_size: usize,
        next_step: usize,
        max_staging_bytes: usize,
        quotient_plan: *const RawPlan,
    ) -> i32;
    fn multi_stark_cuda_quotient_slice_panel_lde(
        device_id: i32,
        output_handle: *mut *mut c_void,
        transformed_handle: *const c_void,
        slice_weights: *const u64,
        quotient_degree: usize,
        trace_height: usize,
        chunk_start: usize,
        chunk_count: usize,
        log_blowup: usize,
        panel_lde_plan: *const RawPlan,
    ) -> i32;
    fn multi_stark_cuda_quotient_shifted_coeffs_from_transformed(
        device_id: i32,
        output_handle: *mut *mut c_void,
        transformed_handle: *const c_void,
        slice_weights: *const u64,
        quotient_degree: usize,
        trace_height: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_chunk_interp_begin(
        device_id: i32,
        handle: *mut c_void,
        output_count: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_chunk_interp_add(
        device_id: i32,
        handle: *mut c_void,
        host_chunk: *const u64,
        width: usize,
        row_start: usize,
        row_count: usize,
        inv_offsets: *const usize,
        num_points: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_chunk_interp_add_ext3(
        device_id: i32,
        handle: *mut c_void,
        host_chunk: *const u64,
        width: usize,
        row_start: usize,
        row_count: usize,
        inv_offsets: *const usize,
        num_points: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_chunk_buf_prepare(
        device_id: i32,
        handle: *mut c_void,
        elements: usize,
        out_dev_ptr: *mut *mut u64,
    ) -> i32;
    fn multi_stark_cuda_fri_chunk_interp_add_device(
        device_id: i32,
        handle: *mut c_void,
        width: usize,
        row_start: usize,
        row_count: usize,
        inv_offsets: *const usize,
        num_points: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_chunk_interp_add_device_ext3(
        device_id: i32,
        handle: *mut c_void,
        width: usize,
        row_start: usize,
        row_count: usize,
        inv_offsets: *const usize,
        num_points: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_chunk_interp_finish(
        device_id: i32,
        handle: *mut c_void,
        host_out: *mut u64,
        width: usize,
        scales: *const u64,
        num_points: usize,
        ext_w: u64,
    ) -> i32;
    fn multi_stark_cuda_fri_chunk_interp_finish_ext3(
        device_id: i32,
        handle: *mut c_void,
        host_out: *mut u64,
        width: usize,
        scales: *const u64,
        num_points: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_reduce_chunk(
        device_id: i32,
        handle: *mut c_void,
        reduced_handle: *mut c_void,
        host_chunk: *const u64,
        width: usize,
        row_start: usize,
        row_count: usize,
        inv_offsets: *const usize,
        reduced_ys: *const u64,
        alpha_offsets: *const u64,
        num_points: usize,
        alpha: *const u64,
        alpha_count: usize,
        upload_alpha: bool,
        ext_w: u64,
    ) -> i32;
    fn multi_stark_cuda_fri_reduce_chunk_ext3(
        device_id: i32,
        handle: *mut c_void,
        reduced_handle: *mut c_void,
        host_chunk: *const u64,
        width: usize,
        row_start: usize,
        row_count: usize,
        inv_offsets: *const usize,
        reduced_ys: *const u64,
        alpha_offsets: *const u64,
        num_points: usize,
        alpha: *const u64,
        alpha_count: usize,
        upload_alpha: bool,
    ) -> i32;
    fn multi_stark_cuda_fri_merkle_create_v6zk(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        codeword: *const c_void,
        arity: usize,
        salt_seed: *const u8,
    ) -> i32;

    fn multi_stark_cuda_quotient_values_ext3(
        device_id: i32,
        output: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        preprocessed_handle: *const c_void,
        main_handle: *const c_void,
        stage2_handle: *const c_void,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        quotient_size: usize,
        next_step: usize,
    ) -> i32;
    fn multi_stark_cuda_quotient_lde_ext3(
        device_id: i32,
        output_handle: *mut *mut c_void,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        preprocessed_handle: *const c_void,
        main_handle: *const c_void,
        stage2_handle: *const c_void,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        quotient_size: usize,
        next_step: usize,
        quotient_degree: usize,
        log_blowup: usize,
        quotient_plan: *const RawPlan,
        lde_plan: *const RawPlan,
        slice_weights: *const u64,
    ) -> i32;
    fn multi_stark_cuda_quotient_lde_mixed_ext3(
        device_id: i32,
        output_handle: *mut *mut c_void,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        preprocessed_handle: *const c_void,
        preprocessed_host: *const u64,
        preprocessed_height: usize,
        preprocessed_width: usize,
        main_handle: *const c_void,
        main_host: *const u64,
        main_height: usize,
        main_width: usize,
        stage2_handle: *const c_void,
        stage2_host: *const u64,
        stage2_height: usize,
        stage2_width: usize,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        quotient_size: usize,
        next_step: usize,
        quotient_degree: usize,
        log_blowup: usize,
        quotient_plan: *const RawPlan,
        lde_plan: *const RawPlan,
        slice_weights: *const u64,
    ) -> i32;
    fn multi_stark_cuda_quotient_eval_batch_ext2(
        device_id: i32,
        output_handles: *mut *mut c_void,
        items: *const CudaQuotientEvalBatchItem,
        count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        ext_w: u64,
        quotient_size: usize,
        next_step: usize,
        log_blowup: usize,
    ) -> i32;
    fn multi_stark_cuda_quotient_eval_batch_ext3(
        device_id: i32,
        output_handles: *mut *mut c_void,
        items: *const CudaQuotientEvalBatchItem,
        count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        quotient_size: usize,
        next_step: usize,
        log_blowup: usize,
    ) -> i32;
    pub(crate) fn multi_stark_cuda_quotient_values_ext5(
        device_id: i32,
        output: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        preprocessed_handle: *const c_void,
        main_handle: *const c_void,
        stage2_handle: *const c_void,
        publics: *const u64,
        public_count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        alpha: *const u64,
        constraint_count: usize,
        delta: *const u64,
        quotient_size: usize,
        next_step: usize,
    ) -> i32;
    fn multi_stark_cuda_quotient_eval_batch_ext5(
        device_id: i32,
        output_handles: *mut *mut c_void,
        items: *const CudaQuotientEvalBatchItem,
        count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        quotient_size: usize,
        next_step: usize,
        log_blowup: usize,
    ) -> i32;
    fn multi_stark_cuda_quotient_eval_batch_zk_ext5(
        device_id: i32,
        output_handles: *mut *mut c_void,
        items: *const CudaQuotientEvalBatchItem,
        delta_rows_handles: *const *const c_void,
        logup_use_first: bool,
        count: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
        quotient_size: usize,
        next_step: usize,
        log_blowup: usize,
    ) -> i32;
    fn multi_stark_cuda_quotient_jit_prewarm(
        device_id: i32,
        ext_degree: usize,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        roots: *const c_void,
        root_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        group_size: usize,
        total_quotient_rows: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_workspace_create_ext3(
        device_id: i32,
        handle: *mut *mut c_void,
        points: *const u64,
        counts: *const usize,
        point_count: usize,
        coset: *const u64,
        coset_count: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_interpolate_batch_ext3(
        device_id: i32,
        handle: *mut c_void,
        output: *mut u64,
        output_count: usize,
        tasks: *const c_void,
        task_count: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_reduce_batch_ext3(
        device_id: i32,
        handle: *mut c_void,
        tasks: *const c_void,
        task_count: usize,
        alpha: *const u64,
        alpha_count: usize,
    ) -> i32;
    fn multi_stark_cuda_fri_fold_resident_ext3(
        device_id: i32,
        output: *mut *mut c_void,
        input: *const c_void,
        next_reduced: *const c_void,
        beta: *const u64,
        log_arity: usize,
        beta_power0: u64,
        beta_power1: u64,
        beta_power2: u64,
        g_inv: u64,
    ) -> i32;
    fn multi_stark_cuda_reduced_create_ext3(
        device_id: i32,
        handle: *mut *mut c_void,
        height: usize,
    ) -> i32;
    fn multi_stark_cuda_reduced_add_host_ext3(
        device_id: i32,
        handle: *mut c_void,
        values: *const u64,
        height: usize,
    ) -> i32;
    fn multi_stark_cuda_lookup_graph_lde_ext3(
        device_id: i32,
        output_handle: *mut *mut c_void,
        total: *mut u64,
        nodes: *const c_void,
        node_count: usize,
        slot_count: usize,
        lookups: *const c_void,
        lookup_count: usize,
        lookup_args: *const u32,
        lookup_arg_count: usize,
        preprocessed_handle: *const c_void,
        preprocessed_host: *const u64,
        main_handle: *const c_void,
        group_size: usize,
        beta: *const u64,
        gamma: *const u64,
        added_bits: usize,
        plan: *const RawPlan,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde_ext3(
        device_id: i32,
        output_handle: *mut *mut c_void,
        total: *mut u64,
        multiplicities: *const u64,
        args: *const u64,
        arg_offsets: *const usize,
        height: usize,
        num_lookups: usize,
        args_width: usize,
        group_size: usize,
        beta: *const u64,
        gamma: *const u64,
        added_bits: usize,
        plan: *const RawPlan,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde_begin_partitioned_ext3(
        device_id: i32,
        pending_handle: *mut *mut c_void,
        arg_offsets: *const usize,
        height: usize,
        num_lookups: usize,
        args_width: usize,
        group_size: usize,
        added_bits: usize,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde_gpu_rows_partitioned_ext3(
        device_id: i32,
        pending_handle: *mut c_void,
        multiplicities: *const u64,
        args: *const u64,
        row_start: usize,
        rows: usize,
        beta: *const u64,
        gamma: *const u64,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde_cpu_rows_partitioned_ext3(
        device_id: i32,
        pending_handle: *mut c_void,
        deltas: *const u64,
        row_start: usize,
        rows: usize,
    ) -> i32;
    fn multi_stark_cuda_lookup_lde_finish_partitioned_ext3(
        device_id: i32,
        pending_handle: *mut c_void,
        output_handle: *mut *mut c_void,
        total: *mut u64,
        plan: *const RawPlan,
    ) -> i32;

    #[cfg(test)]
    fn multi_stark_cuda_mixed_merkle_create_from_host_matrices(
        device_id: i32,
        handle: *mut *mut c_void,
        root: *mut u8,
        matrix_values: *const *const u64,
        heights: *const usize,
        widths: *const usize,
        matrix_count: usize,
    ) -> i32;

    #[cfg(test)]
    fn multi_stark_cuda_generate_coset_selectors(
        device_id: i32,
        output: *mut u64,
        quotient_size: usize,
        next_step: usize,
        coset_shift: u64,
        coset_generator: u64,
        trace_last: u64,
        vanishing_start: u64,
        vanishing_step: u64,
    ) -> i32;
}

#[cfg(test)]
mod tests {
    use super::*;
    use p3_dft::Radix2DitParallel;
    use p3_matrix::bitrev::BitReversibleMatrix;
    use p3_symmetric::CryptographicHasher;
    use rand::{RngExt, SeedableRng, rngs::SmallRng};

    mod fri_arity;
    mod lookup_graph;
    mod quotient;
    mod recompute;
    mod spill_streaming;
    mod witness;

    #[test]
    fn bounded_parallel_map_keeps_order_and_bounds_calls_in_flight() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let items: Vec<usize> = (0..200).collect();
        for concurrency in [1, 3, 16, 400] {
            let (running, peak) = (AtomicUsize::new(0), AtomicUsize::new(0));
            let mapped = bounded_parallel_map(&items, concurrency, |&item| {
                let now = running.fetch_add(1, Ordering::SeqCst) + 1;
                peak.fetch_max(now, Ordering::SeqCst);
                std::thread::sleep(std::time::Duration::from_micros(200));
                running.fetch_sub(1, Ordering::SeqCst);
                item * 2
            });
            assert_eq!(mapped, items.iter().map(|i| i * 2).collect::<Vec<_>>());
            assert!(peak.load(Ordering::SeqCst) <= concurrency);
        }
        assert!(bounded_parallel_map(&[] as &[usize], 4, |&i| i).is_empty());
    }

    #[cfg(feature = "parallel")]
    #[test]
    fn bounded_parallel_map_stops_taking_items_after_a_panic() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let items: Vec<usize> = (0..10_000).collect();
        let calls = AtomicUsize::new(0);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            bounded_parallel_map(&items, 4, |&item| {
                calls.fetch_add(1, Ordering::SeqCst);
                std::thread::sleep(std::time::Duration::from_micros(50));
                assert_ne!(item, 10, "injected");
                item
            })
        }));
        assert!(result.is_err());
        assert!(calls.load(Ordering::SeqCst) < 100);
    }

    #[test]
    fn device_coset_selectors_match_cpu() {
        use p3_commit::PolynomialSpace;
        use p3_field::coset::TwoAdicMultiplicativeCoset;

        for (trace_log, quotient_log) in [(4, 5), (8, 11), (12, 16), (20, 24)] {
            let trace =
                TwoAdicMultiplicativeCoset::<Goldilocks>::new(Goldilocks::ONE, trace_log).unwrap();
            let quotient =
                TwoAdicMultiplicativeCoset::<Goldilocks>::new(Goldilocks::GENERATOR, quotient_log)
                    .unwrap();
            let expected = trace.selectors_on_coset(quotient);
            let quotient_size = quotient.size();
            let next_step = quotient_size / trace.size();
            let mut actual = vec![Goldilocks::ZERO; 4 * quotient_size];
            let status = unsafe {
                multi_stark_cuda_generate_coset_selectors(
                    0,
                    actual.as_mut_ptr().cast(),
                    quotient_size,
                    next_step,
                    raw_u64(quotient.shift()),
                    raw_u64(quotient.subgroup_generator()),
                    raw_u64(trace.subgroup_generator().inverse()),
                    raw_u64(quotient.shift().exp_power_of_2(trace_log)),
                    raw_u64(Goldilocks::two_adic_generator(quotient_log - trace_log)),
                )
            };
            check_cuda(status, "coset selector generation");
            let mut flattened = expected.is_first_row;
            flattened.extend(expected.is_last_row);
            flattened.extend(expected.is_transition);
            flattened.extend(expected.inv_vanishing);
            assert_eq!(actual, flattened);
        }
    }

    #[test]
    fn host_uploaded_lde_is_canonicalized() {
        const MODULUS: u64 = 0xffff_ffff_0000_0001;
        // SAFETY: Goldilocks is repr(transparent) over u64 and accepts every
        // bit pattern; this deliberately constructs lazy representatives.
        let values = [
            unsafe { core::mem::transmute::<u64, Goldilocks>(MODULUS + 5) },
            unsafe { core::mem::transmute::<u64, Goldilocks>(MODULUS + 9) },
        ];
        let lde = CudaLde::from_row_major_matrix(0, &RowMajorMatrix::new(values.to_vec(), 1));
        assert_eq!(
            lde.to_row_major_matrix().values,
            [Goldilocks::from_u64(5), Goldilocks::from_u64(9)]
        );
    }

    #[test]
    fn resident_constraint_graph_matches_cpu() {
        use crate::expr::{CircuitSpec, ColRef, Expr, RowOffset, Source};
        use crate::graph::{ExtensionParams, compile};
        let x = Expr::Var(ColRef {
            source: Source::Main,
            offset: RowOffset::Current,
            index: 0,
        });
        let next = Expr::Var(ColRef {
            source: Source::Main,
            offset: RowOffset::Next,
            index: 0,
        });
        let spec = CircuitSpec {
            main_width: 1,
            preprocessed_width: 0,
            stage2_width: 1,
            num_publics: 1,
            constraints: vec![x.clone() * x + next - Expr::Public(0)],
            ext_constraints: vec![],
            lookups: vec![],
        };
        let graph = compile(
            &spec,
            &ExtensionParams::binomial(2, Goldilocks::from_u64(7), true),
        )
        .unwrap();
        let height = 8;
        let logical: Vec<_> = (0..height).map(|i| Goldilocks::from_usize(i + 2)).collect();
        let bitrev = RowMajorMatrix::new_col(logical.clone())
            .bit_reverse_rows()
            .to_row_major_matrix();
        let main = CudaLde::from_row_major_matrix(0, &bitrev);
        let stage2 = CudaLde::from_row_major_matrix(
            0,
            &RowMajorMatrix::new_col(vec![Goldilocks::ZERO; height]),
        );
        let public = Goldilocks::from_u64(5);
        let selectors = vec![Goldilocks::ZERO; 3 * height];
        let got = constraint_graph_roots(
            &graph,
            None,
            &main,
            &stage2,
            &[public],
            &selectors,
            height,
            2,
        );
        for row in 0..height {
            assert_eq!(
                got.values[row],
                logical[row] * logical[row] + logical[(row + 2) % height] - public
            );
        }
    }

    #[test]
    fn resident_interpolation_matches_cpu() {
        use p3_field::coset::TwoAdicMultiplicativeCoset;
        use p3_field::{
            BasedVectorSpace, batch_multiplicative_inverse, extension::BinomialExtensionField,
        };
        use p3_matrix::interpolation::{Interpolate, compute_adjusted_weights};
        use p3_util::reverse_slice_index_bits;
        type Ext = BinomialExtensionField<Goldilocks, 2>;
        let height = 256;
        let storage_height = 512;
        let width = 1;
        let mut rng = SmallRng::seed_from_u64(991);
        let logical = RowMajorMatrix::new(
            (0..storage_height * width)
                .map(|_| rng.random::<Goldilocks>())
                .collect(),
            width,
        );
        let bitrev = logical.clone().bit_reverse_rows().to_row_major_matrix();
        let lde = CudaLde::from_row_major_matrix(0, &bitrev);
        let mut coset: Vec<_> = TwoAdicMultiplicativeCoset::new(Goldilocks::GENERATOR, 9)
            .unwrap()
            .iter()
            .collect();
        reverse_slice_index_bits(&mut coset);
        let point = Ext::from_basis_coefficients_slice(&[
            Goldilocks::from_u64(5366541241408596314),
            Goldilocks::from_u64(11432508775637878761),
        ])
        .unwrap();
        let inv =
            batch_multiplicative_inverse(&coset.iter().map(|&x| point - x).collect::<Vec<_>>());
        let adjusted = compute_adjusted_weights(point, &inv[..height]);
        let expected = bitrev
            .split_rows(height)
            .0
            .interpolate_coset_with_precomputation(Goldilocks::GENERATOR, point, &adjusted);
        let inv2: Vec<[Goldilocks; 2]> = inv[..height]
            .iter()
            .map(|x| x.as_basis_coefficients_slice().try_into().unwrap())
            .collect();
        let shift_pow = Goldilocks::GENERATOR.exp_power_of_2(8);
        let scale = (point.exp_power_of_2(8) - shift_pow)
            * (Goldilocks::from_usize(height) * shift_pow).inverse();
        let got = lde_interpolate_ext2(
            &lde,
            height,
            &inv2,
            &coset[..height],
            scale.as_basis_coefficients_slice().try_into().unwrap(),
            Goldilocks::from_u64(7),
        );
        for (got, want) in got.iter().zip(expected) {
            assert_eq!(got.as_slice(), want.as_basis_coefficients_slice());
        }
    }

    #[test]
    fn resident_reduced_opening_matches_cpu() {
        use p3_field::coset::TwoAdicMultiplicativeCoset;
        use p3_field::{
            BasedVectorSpace, batch_multiplicative_inverse, extension::BinomialExtensionField,
        };
        use p3_util::reverse_slice_index_bits;
        type Ext = BinomialExtensionField<Goldilocks, 2>;
        let height = 256;
        let width = 5;
        let logical = RowMajorMatrix::new(
            (0..height * width)
                .map(|i| Goldilocks::from_usize(i * 17 + 3))
                .collect(),
            width,
        );
        let bitrev = logical.bit_reverse_rows().to_row_major_matrix();
        let lde = CudaLde::from_row_major_matrix(0, &bitrev);
        let mut coset: Vec<_> = TwoAdicMultiplicativeCoset::new(Goldilocks::GENERATOR, 8)
            .unwrap()
            .iter()
            .collect();
        reverse_slice_index_bits(&mut coset);
        let point = Ext::from_basis_coefficients_slice(&[
            Goldilocks::from_u64(31),
            Goldilocks::from_u64(37),
        ])
        .unwrap();
        let inv =
            batch_multiplicative_inverse(&coset.iter().map(|&x| point - x).collect::<Vec<_>>());
        let inv2: Vec<[Goldilocks; 2]> = inv
            .iter()
            .map(|x| x.as_basis_coefficients_slice().try_into().unwrap())
            .collect();
        let alpha = Ext::from_basis_coefficients_slice(&[
            Goldilocks::from_u64(41),
            Goldilocks::from_u64(43),
        ])
        .unwrap();
        let ap: Vec<_> = alpha.powers().take(width).collect();
        let ap2: Vec<[Goldilocks; 2]> = ap
            .iter()
            .map(|x| x.as_basis_coefficients_slice().try_into().unwrap())
            .collect();
        let ys: Vec<_> = (0..width)
            .map(|c| point + Goldilocks::from_usize(c))
            .collect();
        let reduced_y: Ext = ap.iter().zip(&ys).map(|(&a, &y)| a * y).sum();
        let offset = alpha.exp_u64(7);
        let mut expected = vec![Ext::ZERO; height];
        for row in 0..height {
            let compressed: Ext = (0..width)
                .map(|c| ap[c] * bitrev.values[row * width + c])
                .sum();
            expected[row] = offset * (reduced_y - compressed) * inv[row];
        }
        let mut got = CudaReducedOpening::new(0, height);
        got.add(
            &lde,
            &inv2,
            &ap2,
            reduced_y.as_basis_coefficients_slice().try_into().unwrap(),
            offset.as_basis_coefficients_slice().try_into().unwrap(),
            Goldilocks::from_u64(7),
        );
        let host_values: Vec<_> = (0..height)
            .map(|row| {
                [
                    Goldilocks::from_usize(row + 11),
                    Goldilocks::from_usize(3 * row + 5),
                ]
            })
            .collect();
        got.add_host(&host_values);
        for (expected, host) in expected.iter_mut().zip(&host_values) {
            *expected += Ext::from_basis_coefficients_slice(host).unwrap();
        }
        for (got, want) in got.to_host().iter().zip(expected) {
            assert_eq!(got.as_slice(), want.as_basis_coefficients_slice());
        }
    }

    #[test]
    fn goldilocks_field_kernels_match_cpu() {
        let mut rng = SmallRng::seed_from_u64(0xc0da);
        let mut left = vec![Goldilocks::ZERO, Goldilocks::ONE];
        let mut right = vec![Goldilocks::ONE, Goldilocks::ZERO];
        left.extend((0..4096).map(|_| rng.random::<Goldilocks>()));
        right.extend((0..4096).map(|_| rng.random::<Goldilocks>()));

        let mut sums = Goldilocks::zero_vec(left.len());
        let mut differences = Goldilocks::zero_vec(left.len());
        let mut products = Goldilocks::zero_vec(left.len());
        let mut inverses = Goldilocks::zero_vec(left.len());
        // SAFETY: every input/output allocation contains `left.len()` valid
        // u64-compatible Goldilocks elements and the call is synchronous.
        let status = unsafe {
            multi_stark_cuda_goldilocks_ops(
                0,
                sums.as_mut_ptr().cast(),
                differences.as_mut_ptr().cast(),
                products.as_mut_ptr().cast(),
                inverses.as_mut_ptr().cast(),
                left.as_ptr().cast(),
                right.as_ptr().cast(),
                left.len(),
            )
        };
        check_cuda(status, "Goldilocks arithmetic contract");

        for i in 0..left.len() {
            assert_eq!(sums[i], left[i] + right[i], "sum {i}");
            assert_eq!(differences[i], left[i] - right[i], "difference {i}");
            assert_eq!(products[i], left[i] * right[i], "product {i}");
            let expected_inverse = left[i].try_inverse().unwrap_or(Goldilocks::ZERO);
            assert_eq!(inverses[i], expected_inverse, "inverse {i}");
            assert!(sums[i].as_canonical_u64() < Goldilocks::ORDER_U64);
            assert!(products[i].as_canonical_u64() < Goldilocks::ORDER_U64);
        }
    }

    #[test]
    fn blake3_rows_match_cpu_across_chunk_and_launch_boundaries() {
        use p3_blake3::Blake3;

        let mut rng = SmallRng::seed_from_u64(0xb1a3e3);
        for message_bytes in [
            1usize, 3, 4, 7, 8, 16, 31, 32, 63, 64, 65, 127, 128, 129, 511, 512, 513, 1023, 1024,
            1025, 2048, 3072, 4264, 7400, 16384, 16385, 32768, 32769, 40008, 65536, 98304, 131072,
        ] {
            let counts: &[usize] = if message_bytes > 32 * 1024 {
                &[1, 7, 33]
            } else {
                &[1, 31, 32, 33, 255, 256, 257, 513]
            };
            for &message_count in counts {
                let messages: Vec<u8> = (0..message_bytes * message_count)
                    .map(|_| rng.random())
                    .collect();
                let mut digests = vec![0u8; 32 * message_count];
                // SAFETY: the input contains `message_count` fixed-size messages,
                // the output has one 32-byte digest per message, and the call is
                // synchronous.
                let status = unsafe {
                    multi_stark_cuda_blake3_hash_rows(
                        0,
                        digests.as_mut_ptr(),
                        messages.as_ptr(),
                        message_bytes,
                        message_count,
                    )
                };
                check_cuda(status, "BLAKE3 row hashing contract");

                for (index, message) in messages.chunks_exact(message_bytes).enumerate() {
                    let expected: [u8; 32] = Blake3.hash_iter(message.iter().copied());
                    assert_eq!(
                        &digests[index * 32..(index + 1) * 32],
                        &expected,
                        "message_bytes={message_bytes}, count={message_count}, index={index}"
                    );
                }
            }
        }

        // Exact 1 MiB (1,024 chunks, 131,072 Goldilocks columns) boundary check.
        let max_bytes = mmcs::MAX_DEVICE_LEAF_ROW_BYTES;
        let max_rows: Vec<u8> = (0..max_bytes * 2).map(|_| rng.random()).collect();
        let gpu_max = blake3_hash_rows(0, &max_rows, max_bytes);
        for (index, message) in max_rows.chunks_exact(max_bytes).enumerate() {
            let expected: [u8; 32] = Blake3.hash_iter(message.iter().copied());
            assert_eq!(gpu_max[index], expected, "1 MiB row index={index}");
        }
    }

    #[test]
    fn direct_read_lde_leaf_hashing_matches_cpu_wide_and_salted() {
        use crate::p3_adapter::domain_blake3::DomainBlake3;
        use crate::p3_adapter::zk::{ZK_LEAF_SALT_BYTES, derive_leaf_salt};
        use p3_symmetric::SerializingHasher;

        let device = configured_device();
        let mut rng = SmallRng::seed_from_u64(0x1eaf_b1a3_e301);
        let salt_seed = [0xA5u8; 32];

        let make_mat = |rng: &mut SmallRng, height: usize, width: usize| {
            RowMajorMatrix::new(
                (0..height * width)
                    .map(|_| Goldilocks::from_u64(rng.random::<u64>() % Goldilocks::ORDER_U64))
                    .collect(),
                width,
            )
        };

        // Cover 1 col .. >5,000 cols (>32 KiB), sub-warp sizes 1/2/4/8/16/32,
        // salt straddling a 1024-byte chunk boundary (127, 128 cols), the
        // salt's last (partial) word opening a new block or a new chunk,
        // hybrid resident+host matrices, and >64 matrices (async ring path).
        let salt_words = ZK_LEAF_SALT_BYTES.div_ceil(8);
        let cases: &[(&str, usize, Vec<usize>, bool)] = &[
            ("single_1col", 64, vec![1], false),
            ("subwarp2_split", 64, vec![3, 129, 7], false),
            ("subwarp4_split", 32, vec![100, 150, 200], false),
            ("subwarp8_hybrid", 32, vec![300, 400, 250], true),
            ("salt_boundary_127", 32, vec![127], false),
            ("salt_boundary_128", 32, vec![128], false),
            (
                "salt_tail_new_block",
                32,
                vec![8 * 15 - salt_words + 1],
                false,
            ),
            ("salt_tail_new_chunk", 32, vec![128 - salt_words + 1], false),
            (
                "salt_tail_new_chunk_2",
                16,
                vec![256 - salt_words + 1],
                false,
            ),
            ("wide_over_32kib_5120cols", 16, vec![2000, 3120], false),
            ("wide_hybrid_6000cols", 8, vec![2500, 3500], true),
            ("many_matrices_80_ring", 16, vec![5; 80], false),
        ];

        for (label, height, widths, hybrid) in cases {
            let matrices: Vec<RowMajorMatrix<Goldilocks>> = widths
                .iter()
                .map(|&w| make_mat(&mut rng, *height, w))
                .collect();
            let resident_storage: Vec<Option<CudaLde>> = matrices
                .iter()
                .enumerate()
                .map(|(idx, mat)| {
                    if *hybrid && idx % 2 == 1 {
                        None
                    } else {
                        Some(CudaLde::from_row_major_matrix(device, mat))
                    }
                })
                .collect();
            let resident_refs: Vec<Option<&CudaLde>> =
                resident_storage.iter().map(Option::as_ref).collect();
            let host_refs: Vec<Option<&RowMajorMatrix<Goldilocks>>> = matrices
                .iter()
                .enumerate()
                .map(|(idx, mat)| {
                    if *hybrid && idx % 2 == 1 {
                        Some(mat)
                    } else {
                        None
                    }
                })
                .collect();

            // Plain & v6 unsalted parity.
            for (use_v6, domain) in [
                (false, Blake3Domain::Plain),
                (true, Blake3Domain::MerkleLeaf),
            ] {
                let actual = CudaMixedMerkleTree::hash_hybrid_height_group_with_domain(
                    device,
                    &resident_refs,
                    &host_refs,
                    use_v6,
                );
                let hasher = SerializingHasher::new(DomainBlake3::new(domain));
                for (row, got) in actual.iter().enumerate() {
                    let expected: [u8; 32] =
                        hasher.hash_iter(matrices.iter().flat_map(|m| m.row(row).unwrap()));
                    assert_eq!(*got, expected, "{label} v6={use_v6} row={row}");
                }
            }

            // v6-zk salted parity (including salt straddling chunk boundaries & >32 KiB).
            let actual_zk = CudaMixedMerkleTree::hash_hybrid_height_group_v6zk(
                device,
                &resident_refs,
                &host_refs,
                &salt_seed,
            );
            let zk_domain = Blake3Domain::ZkMerkleLeaf;
            for (row, got) in actual_zk.iter().enumerate() {
                let salt = derive_leaf_salt(&salt_seed, *height, row);
                let mut bytes = Vec::with_capacity(
                    widths.iter().sum::<usize>() * size_of::<Goldilocks>() + ZK_LEAF_SALT_BYTES,
                );
                for mat in &matrices {
                    for val in mat.row(row).unwrap() {
                        bytes.extend_from_slice(&val.as_canonical_u64().to_le_bytes());
                    }
                }
                bytes.extend_from_slice(&salt);
                let expected = zk_domain.hash_bytes(&bytes);
                assert_eq!(*got, expected, "{label} v6-zk row={row}");
            }
        }
    }

    #[test]
    fn blake3_merkle_root_matches_cpu() {
        use p3_blake3::Blake3;

        for (row_bytes, row_count) in [
            (16usize, 1usize),
            (64, 8),
            (1023, 512),
            (1024, 512),
            (1025, 512),
            (4264, 1024),
        ] {
            let rows: Vec<u8> = (0..row_bytes * row_count)
                .map(|index| (index as u64).wrapping_mul(0x517c_c1b7).to_le_bytes()[0])
                .collect();
            let mut layer: Vec<[u8; 32]> = rows
                .chunks_exact(row_bytes)
                .map(|row| Blake3.hash_iter(row.iter().copied()))
                .collect();
            while layer.len() > 1 {
                layer = layer
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|children| {
                        Blake3.hash_iter(children[0].iter().chain(&children[1]).copied())
                    })
                    .collect();
            }
            let expected_root = layer[0];
            assert_eq!(blake3_merkle_root(0, &rows, row_bytes), expected_root);

            let tree = CudaMerkleTree::new(0, &rows, row_bytes);
            assert_eq!(tree.root(), expected_root);
            let mut index = row_count / 2;
            let (opened_row, siblings) = tree.open(index);
            assert_eq!(opened_row, rows[index * row_bytes..(index + 1) * row_bytes]);
            let mut digest: [u8; 32] = Blake3.hash_iter(opened_row);
            for sibling in siblings {
                digest = if index & 1 == 0 {
                    Blake3.hash_iter(digest.iter().chain(&sibling).copied())
                } else {
                    Blake3.hash_iter(sibling.iter().chain(&digest).copied())
                };
                index >>= 1;
            }
            assert_eq!(digest, expected_root);
        }
    }

    #[test]
    fn mixed_height_merkle_matches_cpu_layout() {
        use p3_blake3::Blake3;

        let level_8: Vec<u8> = (0usize..8 * 16)
            .map(|index| index.to_le_bytes()[0])
            .collect();
        let level_4: Vec<u8> = (0usize..4 * 24)
            .map(|index| index.wrapping_mul(17).to_le_bytes()[0])
            .collect();
        let level_1: Vec<u8> = (0usize..8)
            .map(|index| index.wrapping_mul(29).to_le_bytes()[0])
            .collect();
        let levels = [
            (level_8.as_slice(), 16usize, 8usize),
            (level_4.as_slice(), 24, 4),
            (level_1.as_slice(), 8, 1),
        ];

        let mut layer: Vec<[u8; 32]> = level_8
            .as_chunks::<16>()
            .0
            .iter()
            .map(|row| Blake3.hash_iter(row.iter().copied()))
            .collect();
        let mut digest_layers = vec![layer.clone()];
        while layer.len() > 1 {
            layer = layer
                .as_chunks::<2>()
                .0
                .iter()
                .map(|children| Blake3.hash_iter(children.iter().flatten().copied()))
                .collect();
            let injected = match layer.len() {
                4 => Some((level_4.as_slice(), 24)),
                1 => Some((level_1.as_slice(), 8)),
                _ => None,
            };
            if let Some((rows, row_bytes)) = injected {
                let row_digests = rows
                    .chunks_exact(row_bytes)
                    .map(|row| Blake3.hash_iter(row.iter().copied()));
                layer = layer
                    .into_iter()
                    .zip(row_digests)
                    .map(|(digest, row_digest)| {
                        Blake3.hash_iter(digest.iter().chain(&row_digest).copied())
                    })
                    .collect();
            }
            digest_layers.push(layer.clone());
        }

        let tree = CudaMixedMerkleTree::new(0, &levels);
        assert_eq!(tree.root(), layer[0]);
        let mut index = 5usize;
        for (actual, expected_layer) in tree.open_siblings(index).into_iter().zip(&digest_layers) {
            assert_eq!(actual, expected_layer[index ^ 1]);
            index >>= 1;
        }
    }

    #[test]
    fn batched_dft_matches_cpu() {
        let mut rng = SmallRng::seed_from_u64(0xd17);
        let cpu = Radix2DitParallel::<Goldilocks>::default();
        let gpu = CudaDft::default();
        for log_height in [0usize, 1, 2, 5, 8, 12, 14] {
            for width in [1usize, 2, 7, 31] {
                let height = 1 << log_height;
                let matrix =
                    RowMajorMatrix::new((0..height * width).map(|_| rng.random()).collect(), width);
                let expected = cpu.dft_batch(matrix.clone()).to_row_major_matrix();
                let actual = gpu.dft_batch(matrix).to_row_major_matrix();
                assert_eq!(actual, expected, "height=2^{log_height}, width={width}");
            }
        }
    }

    #[test]
    fn coset_lde_matches_cpu_including_storage_layout() {
        let mut rng = SmallRng::seed_from_u64(0x1de);
        let cpu = Radix2DitParallel::<Goldilocks>::default();
        let gpu = CudaDft::default();
        for log_height in [0usize, 1, 2, 5, 8, 12, 14] {
            for added_bits in [0usize, 1, 2, 3] {
                for width in [1usize, 2, 7] {
                    let height = 1 << log_height;
                    let matrix = RowMajorMatrix::new(
                        (0..height * width).map(|_| rng.random()).collect(),
                        width,
                    );
                    let expected = cpu
                        .coset_lde_batch(matrix.clone(), added_bits, Goldilocks::GENERATOR)
                        .bit_reverse_rows()
                        .to_row_major_matrix();
                    let actual = gpu
                        .coset_lde_batch(matrix, added_bits, Goldilocks::GENERATOR)
                        .bit_reverse_rows()
                        .to_row_major_matrix();
                    assert_eq!(
                        actual, expected,
                        "height=2^{log_height}, blowup=2^{added_bits}, width={width}"
                    );
                }
            }
        }
    }

    #[test]
    fn device_memory_reservations_nest_and_release() {
        // No other test reserves memory on this device id.
        let device = 63;
        assert_eq!(reserved_device_bytes(device), 0);
        let outer = DeviceMemoryReservation::new(device, 3 << 30);
        let inner = DeviceMemoryReservation::new(device, 1 << 20);
        assert_eq!(reserved_device_bytes(device), (3 << 30) + (1 << 20));
        assert_eq!(reserved_device_bytes(device - 1), 0);
        drop(outer);
        assert_eq!(reserved_device_bytes(device), 1 << 20);
        drop(inner);
        assert_eq!(reserved_device_bytes(device), 0);
    }

    #[test]
    #[ignore = "requires exclusive access to a CUDA device: hides its free memory"]
    fn admission_excludes_reserved_device_memory() {
        let device = configured_device();
        let bytes = 1usize << 40;
        let reservation = DeviceMemoryReservation::new(device, bytes);
        let (free, total) = device_memory_info(device);
        assert!(
            total < bytes && free == 0,
            "free={free} beside a reservation larger than the device"
        );
        drop(reservation);
        assert!(device_memory_info(device).0 > 0);
    }

    #[test]
    #[ignore = "requires exclusive access to a CUDA device"]
    fn admission_release_restores_pool_capacity() {
        let gpu = CudaDft::without_auxiliary_devices(configured_device());
        let matrix = RowMajorMatrix::new(vec![Goldilocks::ONE; (1 << 16) * 8], 8);
        let released_bytes = matrix.values.len() * size_of::<Goldilocks>() * 5;
        for _ in 0..3 {
            let resident = gpu.coset_lde_batch_resident(&matrix, 2, Goldilocks::GENERATOR);
            let output = resident.to_row_major_matrix();
            assert!(output.values.iter().all(|&value| value == Goldilocks::ONE));
            let held = device_memory_info(gpu.device_id).0;
            // SAFETY: creation and host materialization have completed, and
            // no subsequent operation reads this resident payload or trace.
            unsafe { resident.release_values() };
            let released = device_memory_info(gpu.device_id).0;
            assert!(
                released >= held + released_bytes,
                "admission missed released capacity: held={held}, released={released}, payload={released_bytes}"
            );
            // SAFETY: the same synchronized release is idempotent.
            unsafe { resident.release_values() };
            assert_eq!(device_memory_info(gpu.device_id).0, released);
        }
    }

    #[test]
    fn resident_coset_lde_padding_and_raw_representatives() {
        let cpu = Radix2DitParallel::<Goldilocks>::default();
        let gpu = CudaDft::default();
        let p = Goldilocks::ORDER_U64;
        let representatives = [0, 1, p - 1, p, p + 1, u64::MAX];
        // Exercise absent padding, one padded half, multiple padded halves,
        // and height-one transforms with lazy input field representatives.
        for log_height in [0usize, 1, 2, 5, 8] {
            for width in [1usize, 2, 3, 8, 17] {
                let height = 1 << log_height;
                let matrix = RowMajorMatrix::new(
                    (0..height * width)
                        .map(|i| Goldilocks::new(representatives[i % representatives.len()]))
                        .collect(),
                    width,
                );
                for added_bits in [0usize, 1, 2, 3] {
                    for shift in [
                        Goldilocks::ONE,
                        Goldilocks::GENERATOR,
                        Goldilocks::from_u64(11),
                    ] {
                        let expected = cpu
                            .coset_lde_batch(matrix.clone(), added_bits, shift)
                            .bit_reverse_rows()
                            .to_row_major_matrix();
                        let actual = gpu
                            .coset_lde_batch_resident(&matrix, added_bits, shift)
                            .to_row_major_matrix();
                        assert_eq!(
                            actual, expected,
                            "height=2^{log_height}, width={width}, added_bits={added_bits}, shift={shift}"
                        );
                        assert!(
                            actual.values.iter().all(|&value| {
                                // SAFETY: Goldilocks is repr(transparent) over u64.
                                // Inspect storage without canonicalizing via a field accessor.
                                let raw = unsafe { core::mem::transmute::<Goldilocks, u64>(value) };
                                raw < p
                            }),
                            "LDE digest input must contain canonical field bytes"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn resident_coset_lde_matches_cpu_storage() {
        let mut rng = SmallRng::seed_from_u64(0x51de);
        let cpu = Radix2DitParallel::<Goldilocks>::default();
        let gpu = CudaDft::default();
        for (log_height, width, added_bits) in [
            (10usize, 925usize, 1usize),
            (12, 17, 1),
            (12, 2, 1),
            (14, 2, 2),
            (16, 1, 1),
            // Fused radix-8 dispatch and all stage-count residues mod 3.
            (17, 8, 1),
            (18, 8, 1),
            (18, 8, 2),
            (19, 8, 1),
            (18, 3, 1),
        ] {
            let height = 1 << log_height;
            let matrix =
                RowMajorMatrix::new((0..height * width).map(|_| rng.random()).collect(), width);
            let expected = cpu
                .coset_lde_batch(matrix.clone(), added_bits, Goldilocks::GENERATOR)
                .bit_reverse_rows()
                .to_row_major_matrix();
            let resident = gpu.coset_lde_batch_resident(&matrix, added_bits, Goldilocks::GENERATOR);
            assert_eq!(resident.height(), expected.height());
            assert_eq!(resident.width(), expected.width());
            assert_eq!(resident.to_row_major_matrix(), expected);
        }
    }

    #[test]
    fn resident_ldes_feed_mixed_merkle_without_host_round_trip() {
        let mut rng = SmallRng::seed_from_u64(0x1de_cafe);
        let gpu = CudaDft::default();
        let inputs: Vec<RowMajorMatrix<Goldilocks>> = [(4usize, 2usize), (4, 1), (2, 3)]
            .into_iter()
            .map(|(height, width)| {
                RowMajorMatrix::new((0..height * width).map(|_| rng.random()).collect(), width)
            })
            .collect();
        let ldes: Vec<_> = inputs
            .iter()
            .map(|matrix| gpu.coset_lde_batch_resident(matrix, 1, Goldilocks::GENERATOR))
            .collect();
        let host_ldes: Vec<_> = ldes.iter().map(CudaLde::to_row_major_matrix).collect();

        let mut packed_levels = Vec::new();
        for height in [8usize, 4] {
            let matrices: Vec<_> = host_ldes
                .iter()
                .filter(|matrix| matrix.height() == height)
                .collect();
            let total_width: usize = matrices.iter().map(|matrix| matrix.width()).sum();
            let mut bytes = Vec::with_capacity(height * total_width * 8);
            for row in 0..height {
                for matrix in &matrices {
                    bytes.extend(
                        matrix
                            .row(row)
                            .unwrap()
                            .into_iter()
                            .flat_map(|value| value.as_canonical_u64().to_le_bytes()),
                    );
                }
            }
            packed_levels.push((bytes, total_width * 8, height));
        }
        let level_refs: Vec<_> = packed_levels
            .iter()
            .map(|(bytes, row_bytes, height)| (bytes.as_slice(), *row_bytes, *height))
            .collect();
        let host_tree = CudaMixedMerkleTree::new(0, &level_refs);
        let direct_host_tree = CudaMixedMerkleTree::from_host_matrices(0, &host_ldes);
        let resident_tree = CudaMixedMerkleTree::from_ldes(0, &ldes);
        let hybrid_host = vec![None, None, Some(host_ldes[2].clone())];
        let hybrid_digests = mmcs::hash_cpu_height_groups(&hybrid_host);
        let hybrid_resident = [Some(&ldes[0]), Some(&ldes[1]), None];
        let hybrid_host_refs = [None, None, Some(&host_ldes[2])];
        let hybrid_tree = CudaMixedMerkleTree::from_hybrid(
            0,
            &hybrid_resident,
            &hybrid_host_refs,
            &[None, None, None],
            &hybrid_digests,
        );
        assert_eq!(resident_tree.root(), host_tree.root());
        assert_eq!(direct_host_tree.root(), host_tree.root());
        assert_eq!(hybrid_tree.root(), host_tree.root());
        assert_eq!(resident_tree.open_siblings(5), host_tree.open_siblings(5));
        assert_eq!(hybrid_tree.open_siblings(5), host_tree.open_siblings(5));
        assert_eq!(
            direct_host_tree.open_siblings(5),
            host_tree.open_siblings(5)
        );
        for (resident, host) in ldes.iter().zip(&host_ldes) {
            let rows = [0, resident.height() / 2, resident.height() - 1];
            for row in rows {
                assert_eq!(
                    resident.row(row),
                    host.row(row).unwrap().into_iter().collect::<Vec<_>>()
                );
            }
            assert_eq!(
                resident.rows(&rows),
                rows.map(|row| host.row(row).unwrap().into_iter().collect::<Vec<_>>())
            );
        }
    }

    #[test]
    fn ext3_field_kernels_match_cpu() {
        use p3_field::BasedVectorSpace;
        use p3_field::extension::CubicTrinomialExtensionField;
        type Ext3 = CubicTrinomialExtensionField<Goldilocks>;

        let mut rng = SmallRng::seed_from_u64(0x00c0_dae3);
        let mut left = vec![Ext3::ZERO, Ext3::ONE];
        let mut right = vec![Ext3::ONE, Ext3::ZERO];
        left.extend((0..2048).map(|_| {
            Ext3::from_basis_coefficients_slice(&[
                rng.random::<Goldilocks>(),
                rng.random::<Goldilocks>(),
                rng.random::<Goldilocks>(),
            ])
            .unwrap()
        }));
        right.extend((0..2048).map(|_| {
            Ext3::from_basis_coefficients_slice(&[
                rng.random::<Goldilocks>(),
                rng.random::<Goldilocks>(),
                rng.random::<Goldilocks>(),
            ])
            .unwrap()
        }));
        let flatten = |xs: &[Ext3]| -> Vec<Goldilocks> {
            xs.iter()
                .flat_map(|x| x.as_basis_coefficients_slice().iter().copied())
                .collect()
        };
        let left_flat = flatten(&left);
        let right_flat = flatten(&right);
        let mut sums = Goldilocks::zero_vec(left_flat.len());
        let mut differences = Goldilocks::zero_vec(left_flat.len());
        let mut products = Goldilocks::zero_vec(left_flat.len());
        let mut inverses = Goldilocks::zero_vec(left_flat.len());
        let status = unsafe {
            multi_stark_cuda_ext3_ops(
                0,
                sums.as_mut_ptr().cast(),
                differences.as_mut_ptr().cast(),
                products.as_mut_ptr().cast(),
                inverses.as_mut_ptr().cast(),
                left_flat.as_ptr().cast(),
                right_flat.as_ptr().cast(),
                left.len(),
            )
        };
        check_cuda(status, "Ext3 arithmetic contract");
        for i in 0..left.len() {
            let s = Ext3::from_basis_coefficients_slice(&sums[3 * i..3 * i + 3]).unwrap();
            let d = Ext3::from_basis_coefficients_slice(&differences[3 * i..3 * i + 3]).unwrap();
            let p = Ext3::from_basis_coefficients_slice(&products[3 * i..3 * i + 3]).unwrap();
            let inv = Ext3::from_basis_coefficients_slice(&inverses[3 * i..3 * i + 3]).unwrap();
            assert_eq!(s, left[i] + right[i], "sum {i}");
            assert_eq!(d, left[i] - right[i], "difference {i}");
            assert_eq!(p, left[i] * right[i], "product {i}");
            let expected_inv = left[i].try_inverse().unwrap_or(Ext3::ZERO);
            assert_eq!(inv, expected_inv, "inverse {i}");
        }
    }

    #[test]
    fn blake3_grind_params_reconstruct_exact_digest() {
        const ROOT: u32 = 1 << 3;
        let domains = [
            Blake3Domain::Plain,
            Blake3Domain::TranscriptSingle,
            Blake3Domain::TranscriptBatch,
            Blake3Domain::ZkTranscriptSingle,
            Blake3Domain::ZkTranscriptBatch,
        ];
        let lengths = [
            0usize, 1, 7, 8, 32, 55, 56, 57, 63, 64, 128, 960, 1016, 1017, 1020, 1023, 1024, 1025,
            2040, 2041, 2047, 2048, 3072, 4089, 4095, 4096,
        ];
        let mut rng = SmallRng::seed_from_u64(0x9E37_79B9_7F4A_7C15);
        for domain in domains {
            for len in lengths {
                let buf: Vec<u8> = (0..len).map(|_| rng.random::<u8>()).collect();
                let witness: u64 = rng.random();
                let params = build_blake3_grind_params(domain, &buf);
                let tail_len = params.tail_len as usize;
                let mut block0 = params.tail_words;
                let mut block1 = [0u32; 16];
                for b in 0..8usize {
                    let byte_val =
                        u32::try_from((witness >> (8 * b)) & 0xFF).expect("byte fits u32");
                    let pos = tail_len + b;
                    let shift = u32::try_from((pos & 3) * 8).expect("bit shift < 32");
                    if pos < 64 {
                        block0[pos >> 2] |= byte_val << shift;
                    } else {
                        let p1 = pos - 64;
                        block1[p1 >> 2] |= byte_val << shift;
                    }
                }
                let cv = if params.full_blocks == 15 && params.tail_len > 56 {
                    let mut cv0 = blake3_compress_host(
                        params.mid_cv,
                        block0,
                        params.chunk_counter,
                        64,
                        params.domain_flags | BLAKE3_HOST_CHUNK_END,
                    );
                    let mut stack = params.stack_cvs[..params.stack_len as usize].to_vec();
                    let mut tc = params.chunk_counter + 1;
                    while (tc & 1) == 0 {
                        let left = stack.pop().expect("non-empty BLAKE3 stack");
                        let mut pblock = [0u32; 16];
                        pblock[..8].copy_from_slice(&left);
                        pblock[8..].copy_from_slice(&cv0);
                        cv0 = blake3_compress_host(
                            params.key_words,
                            pblock,
                            0,
                            64,
                            params.domain_flags | BLAKE3_HOST_PARENT,
                        );
                        tc >>= 1;
                    }
                    stack.push(cv0);
                    let mut cv1 = blake3_compress_host(
                        params.key_words,
                        block1,
                        params.chunk_counter + 1,
                        params.tail_len - 56,
                        params.domain_flags | BLAKE3_HOST_CHUNK_START | BLAKE3_HOST_CHUNK_END,
                    );
                    while let Some(left) = stack.pop() {
                        let mut pblock = [0u32; 16];
                        pblock[..8].copy_from_slice(&left);
                        pblock[8..].copy_from_slice(&cv1);
                        let flags = params.domain_flags
                            | BLAKE3_HOST_PARENT
                            | if stack.is_empty() { ROOT } else { 0 };
                        cv1 = blake3_compress_host(params.key_words, pblock, 0, 64, flags);
                    }
                    cv1
                } else {
                    let start_flag = if params.full_blocks == 0 {
                        BLAKE3_HOST_CHUNK_START
                    } else {
                        0
                    };
                    let root_flag = if params.stack_len == 0 { ROOT } else { 0 };
                    let mut cv = if params.tail_len <= 56 {
                        blake3_compress_host(
                            params.mid_cv,
                            block0,
                            params.chunk_counter,
                            params.tail_len + 8,
                            params.domain_flags | start_flag | BLAKE3_HOST_CHUNK_END | root_flag,
                        )
                    } else {
                        let c0 = blake3_compress_host(
                            params.mid_cv,
                            block0,
                            params.chunk_counter,
                            64,
                            params.domain_flags | start_flag,
                        );
                        blake3_compress_host(
                            c0,
                            block1,
                            params.chunk_counter,
                            params.tail_len - 56,
                            params.domain_flags | BLAKE3_HOST_CHUNK_END | root_flag,
                        )
                    };
                    for s in (1..=params.stack_len as usize).rev() {
                        let mut pblock = [0u32; 16];
                        pblock[..8].copy_from_slice(&params.stack_cvs[s - 1]);
                        pblock[8..].copy_from_slice(&cv);
                        let flags = params.domain_flags
                            | BLAKE3_HOST_PARENT
                            | if s == 1 { ROOT } else { 0 };
                        cv = blake3_compress_host(params.key_words, pblock, 0, 64, flags);
                    }
                    cv
                };
                let mut got = [0u8; 32];
                let (out_chunks, _) = got.as_chunks_mut::<4>();
                for (w, out) in cv.iter().zip(out_chunks) {
                    *out = w.to_le_bytes();
                }
                let mut full = buf.clone();
                full.extend_from_slice(&witness.to_le_bytes());
                let expected = domain.hash_bytes(&full);
                assert_eq!(got, expected, "domain={domain:?} len={len}");
            }
        }
    }

    #[test]
    #[ignore = "requires CUDA GPU"]
    fn batched_resident_coset_lde_matches_single_and_cpu() {
        let gpu = CudaDft::without_auxiliary_devices(configured_device());
        let mut rng = SmallRng::seed_from_u64(0xB47C_4ED1_0DE0_0001);
        let shifts = [
            Goldilocks::ONE,
            Goldilocks::GENERATOR,
            Goldilocks::from_u64(42),
        ];

        for (height, added_bits) in [(1usize, 1usize), (2, 1), (16, 0), (64, 2), (256, 2)] {
            for shift in shifts {
                let widths = [1usize, 3, 7, 8, 13, 33, 64];
                let mats: Vec<RowMajorMatrix<Goldilocks>> = widths
                    .iter()
                    .map(|&w| {
                        let vals: Vec<Goldilocks> = (0..height * w)
                            .map(|_| Goldilocks::from_u64(rng.random()))
                            .collect();
                        RowMajorMatrix::new(vals, w)
                    })
                    .collect();
                let refs: Vec<&RowMajorMatrix<Goldilocks>> = mats.iter().collect();
                let expected: Vec<RowMajorMatrix<Goldilocks>> = refs
                    .iter()
                    .map(|m| {
                        gpu.coset_lde_batch_resident(m, added_bits, shift)
                            .to_row_major_matrix()
                    })
                    .collect();

                for release_traces in [false, true] {
                    let batched = gpu.coset_lde_batch_resident_many(
                        &refs,
                        added_bits,
                        shift,
                        release_traces,
                        64 << 20,
                    );
                    assert_eq!(batched.len(), mats.len());
                    for (idx, (got_lde, exp)) in batched.iter().zip(expected.iter()).enumerate() {
                        assert_eq!(
                            got_lde.has_device_trace(),
                            !release_traces,
                            "trace residency mismatch height={height} added_bits={added_bits} idx={idx}"
                        );
                        assert_eq!(
                            got_lde.to_row_major_matrix().values,
                            exp.values,
                            "batched LDE mismatch height={height} added_bits={added_bits} shift={shift:?} release={release_traces} idx={idx}"
                        );
                    }
                }
            }
        }

        // Exercise >64 matrices (`PtrLdeGroupSource` device descriptor upload path)
        // and tight chunking cap.
        let height = 32usize;
        let added_bits = 2usize;
        let shift = Goldilocks::GENERATOR;
        let many: Vec<RowMajorMatrix<Goldilocks>> = (0..80usize)
            .map(|i| {
                let w = (i % 9) + 1;
                let vals: Vec<Goldilocks> = (0..height * w)
                    .map(|_| Goldilocks::from_u64(rng.random()))
                    .collect();
                RowMajorMatrix::new(vals, w)
            })
            .collect();
        let many_refs: Vec<&RowMajorMatrix<Goldilocks>> = many.iter().collect();
        let batched_80 =
            gpu.coset_lde_batch_resident_many(&many_refs, added_bits, shift, true, 64 << 20);
        let chunked_80 =
            gpu.coset_lde_batch_resident_many(&many_refs, added_bits, shift, false, 16 << 10);
        for (idx, mat) in many_refs.iter().enumerate() {
            let expected = gpu
                .coset_lde_batch_resident(mat, added_bits, shift)
                .to_row_major_matrix();
            assert!(!batched_80[idx].has_device_trace());
            assert!(chunked_80[idx].has_device_trace());
            assert_eq!(
                batched_80[idx].to_row_major_matrix().values,
                expected.values,
                "80-matrix batched LDE mismatch idx={idx}"
            );
            assert_eq!(
                chunked_80[idx].to_row_major_matrix().values,
                expected.values,
                "80-matrix chunked LDE mismatch idx={idx}"
            );
        }
    }

    #[test]
    #[ignore = "requires CUDA GPU"]
    fn cuda_blake3_grind_matches_cpu_across_domains_and_lengths() {
        use p3_challenger::{CanObserve, GrindingChallenger};
        let device = configured_device();
        let cpu_grind = |domain: Blake3Domain, buf: &[u8], bits: usize| -> u64 {
            let mask = (1u64 << bits) - 1;
            let mut prefix = domain.hasher();
            prefix.update(buf);
            for i in 0..Goldilocks::ORDER_U64 {
                let mut h = prefix.clone();
                h.update(&i.to_le_bytes());
                let d: [u8; 32] = h.finalize().into();
                let word =
                    u64::from_be_bytes([d[24], d[25], d[26], d[27], d[28], d[29], d[30], d[31]]);
                if (word & mask) == 0 {
                    return i;
                }
            }
            panic!("no witness found");
        };

        let domains = [
            Blake3Domain::Plain,
            Blake3Domain::TranscriptSingle,
            Blake3Domain::TranscriptBatch,
            Blake3Domain::ZkTranscriptSingle,
            Blake3Domain::ZkTranscriptBatch,
        ];
        let lengths = [
            0usize, 1, 7, 8, 32, 55, 56, 57, 63, 64, 1016, 1017, 1020, 1023, 1024, 2041, 2047,
            2048, 4089, 4095, 4096,
        ];
        let mut rng = SmallRng::seed_from_u64(0xB1A3_E300_681D_0001);
        for domain in domains {
            for len in lengths {
                let buf: Vec<u8> = (0..len).map(|_| rng.random::<u8>()).collect();
                for bits in [1usize, 8, 13] {
                    let expected = cpu_grind(domain, &buf, bits);
                    let got =
                        blake3_grind_on_device(device, domain, &buf, bits, Goldilocks::ORDER_U64)
                            .expect("CUDA grind returned None");
                    assert_eq!(got, expected, "domain={domain:?} len={len} bits={bits}");
                }
            }
        }

        // End-to-end Blake3Challenger::grind(18) parity across transcript domains.
        for domain in [
            Blake3Domain::Plain,
            Blake3Domain::TranscriptBatch,
            Blake3Domain::ZkTranscriptBatch,
        ] {
            let mut challenger = crate::types::Blake3Challenger::new(Vec::new(), domain);
            let mut raw = Vec::new();
            for k in 0..17u64 {
                let v = Goldilocks::from_u64(k.wrapping_mul(0x9E37_79B9) + 1);
                challenger.observe(v);
                raw.extend_from_slice(&v.to_unique_u64().to_le_bytes());
            }
            let got = challenger.grind(18);
            let expected = Goldilocks::from_u64(cpu_grind(domain, &raw, 18));
            assert_eq!(
                got, expected,
                "challenger.grind(18) mismatch for {domain:?}"
            );
        }
    }

    unsafe extern "C" {
        fn multi_stark_cuda_goldilocks_ops(
            device_id: i32,
            sums: *mut u64,
            differences: *mut u64,
            products: *mut u64,
            inverses: *mut u64,
            left: *const u64,
            right: *const u64,
            len: usize,
        ) -> i32;
        fn multi_stark_cuda_ext3_ops(
            device_id: i32,
            sums: *mut u64,
            differences: *mut u64,
            products: *mut u64,
            inverses: *mut u64,
            left: *const u64,
            right: *const u64,
            len: usize,
        ) -> i32;
    }
}
#[test]
fn ext2_schoolbook_matches_p3() {
    use p3_field::BasedVectorSpace;
    use p3_field::extension::BinomialExtensionField;
    type E = BinomialExtensionField<Goldilocks, 2>;
    let a = [
        Goldilocks::from_u64(16806794362951923611),
        Goldilocks::from_u64(17407403654981854636),
    ];
    let b = [
        Goldilocks::from_u64(15157121085234511159),
        Goldilocks::from_u64(9277427398096025811),
    ];
    let mut got = a;
    let p0 = got[0] * b[0];
    let p1 = got[1] * b[1];
    got = [
        p0 + Goldilocks::from_u64(7) * p1,
        got[0] * b[1] + got[1] * b[0],
    ];
    let expected = E::from_basis_coefficients_slice(&a).unwrap()
        * E::from_basis_coefficients_slice(&b).unwrap();
    assert_eq!(got.as_slice(), expected.as_basis_coefficients_slice());
}

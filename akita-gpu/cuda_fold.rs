//! Optional dense and tight-witness folds for the pinned fp128 benchmark.

use crate::opaque::DecomposeFoldWitness;
use crate::sources::packed_digits::PackedSignedDigitView;
use akita_challenges::SparseChallenge;
use akita_error::{checked, AkitaError};
use jolt_field::Field;
use std::any::TypeId;
use std::ffi::c_void;
use std::time::Instant;
use std::{ptr::NonNull, sync::Mutex};

unsafe extern "C" {
    fn akita_drop_digits(handle: *mut c_void);
    fn akita_fold_fp128(
        src: *const c_void,
        scalars: usize,
        d: u32,
        positions: u32,
        planes: u32,
        bits: u32,
        offsets: *const u32,
        terms: *const u32,
        blocks: u32,
        out: *mut i32,
        elapsed_ms: *mut f32,
        retained: *const c_void,
    ) -> i32;
}

#[derive(Debug)]
pub(crate) struct Digits(NonNull<c_void>);

pub(crate) type Cache = Mutex<Option<Digits>>;

// One CUDA device per process. The mutex transfers exclusive ownership
// to the fold worker and the call is synchronous.
unsafe impl Send for Digits {}

impl Digits {
    /// The caller transfers ownership of an A-stage handle on success.
    pub(crate) unsafe fn take(raw: *mut c_void) -> Result<Self, AkitaError> {
        NonNull::new(raw)
            .map(Self)
            .ok_or_else(|| AkitaError::Internal("missing CUDA digit planes".into()))
    }
}

impl Drop for Digits {
    fn drop(&mut self) {
        // SAFETY: each successful take acquires one unique device allocation.
        unsafe { akita_drop_digits(self.0.as_ptr()) }
    }
}

pub(crate) enum Input<'a, F: Field> {
    Dense(&'a crate::DensePoly<F>),
    Tight(PackedSignedDigitView<'a>, usize),
}

/// Only selected for the supported single-chunk shapes. On a device error
/// fail the proof attempt. Do not change the challenge or admission policy.
pub(crate) fn try_fold<F: Field + 'static, const D: usize>(
    input: Input<'_, F>,
    challenges: &[SparseChallenge],
    positions: usize,
    planes: usize,
    bits: u32,
) -> Result<Option<DecomposeFoldWitness>, AkitaError> {
    if TypeId::of::<F>() != TypeId::of::<akita_config::proof_optimized::fp128::Field>()
        || !cfg!(target_endian = "little")
        || std::env::var_os("AKITA_GPU_FOLD").is_some_and(|v| v == "0")
        || challenges.is_empty()
        || positions == 0
    {
        return Ok(None);
    }
    let now = Instant::now();
    let err = || AkitaError::InvalidInput("invalid CUDA fold geometry".into());
    let expanded;
    let (src, count, retained) = match input {
        Input::Dense(poly) => {
            if !matches!(
                (D, planes, bits),
                (512, 13, 10) | (512, 15, 9) | (1024, 8, 16)
            ) {
                return Ok(None);
            }
            let cache = poly.cuda_digits.lock().map_err(|_| err())?.take();
            (
                poly.field_coeffs().as_ptr().cast::<c_void>(),
                poly.nonzero_coeff_len(),
                cache,
            )
        }
        Input::Tight(view, live_rings) => {
            if bits != 0 || planes != 1 || !matches!(D, 64 | 128 | 256 | 512 | 1024 | 2048) {
                return Ok(None);
            }
            let count = checked::product([live_rings, D]).ok_or_else(err)?;
            if count > view.len() {
                return Err(err());
            }
            let mut digits = vec![0_i8; count];
            view.decode_range(0, &mut digits)?;
            expanded = digits;
            (expanded.as_ptr().cast::<c_void>(), count, None)
        }
    };
    let blocks = challenges.len();
    let length = checked::product([positions, planes, D]).ok_or_else(err)?;
    if length > 1 << 25
        || blocks > 1 << 20
        || count > checked::product([blocks, positions, D]).ok_or_else(err)?
    {
        return Err(err());
    }
    let mut offsets = Vec::with_capacity(blocks + 1);
    let mut terms = Vec::new();
    offsets.push(0);
    for challenge in challenges {
        challenge.validate::<D>()?;
        for (&pos, &coeff) in challenge.positions.iter().zip(&challenge.coeffs) {
            terms.push(pos | (((i32::from(coeff) + 128) as u32) << 16));
        }
        offsets.push(u32::try_from(terms.len()).map_err(|_| err())?);
    }
    let mut out = vec![0_i32; length];
    let mut ms = 0.0_f32;
    // SAFETY: the pinned jolt-algebra Fp128 is repr(transparent) over two
    // canonical little-endian u64 limbs. Its exact TypeId is checked above.
    // Tight input is count i8s. The offset, term and output allocations have
    // the checked lengths and all remain live until synchronous completion.
    let status = unsafe {
        akita_fold_fp128(
            src,
            count,
            D as u32,
            positions as u32,
            planes as u32,
            bits,
            offsets.as_ptr(),
            terms.as_ptr(),
            blocks as u32,
            out.as_mut_ptr(),
            &mut ms,
            retained.as_ref().map_or(std::ptr::null(), |d| d.0.as_ptr()),
        )
    };
    if status != 0 {
        return Err(AkitaError::Internal(format!("CUDA fold error {status}")));
    }
    let cached = retained.is_some();
    drop(retained);
    let witness = DecomposeFoldWitness::from_centered_flat::<D>(out)?;
    eprintln!(
        "cuda_fold d={D} blocks={blocks} positions={positions} planes={planes} bits={bits} scalars={count} cached={cached} terms={} kernel_ms={ms:.6} wall_ms={:.6}",
        terms.len(), now.elapsed().as_secs_f64() * 1000.0
    );
    Ok(Some(witness))
}

pub(crate) fn checked_fold(
    gpu: DecomposeFoldWitness,
    cpu: &DecomposeFoldWitness,
) -> Result<DecomposeFoldWitness, AkitaError> {
    if gpu != *cpu {
        return Err(AkitaError::Internal(
            "CUDA folded witness differs from CPU".into(),
        ));
    }
    eprintln!(
        "cuda_fold checked_coefficients={}",
        gpu.centered_coeffs_flat().len()
    );
    Ok(gpu)
}

pub(crate) fn comparing() -> bool {
    std::env::var_os("AKITA_GPU_CHECK").is_some_and(|v| v == "1")
}

//! GPU commitment for a single canonical fp128 polynomial. Source and
//! schedule admission run before this module in the original CpuBackend.

use crate::commitment::{CommitmentExecutionPlan, PortableCommitmentHandle};
use crate::sources::cuda_fold::{Cache, Digits};
use akita_error::AkitaError;
use akita_params::{CompressionChainWitness, GroupCommitPhaseParams, PackedNegativeBinary};
use akita_serialization::{AkitaSerialize, Valid};
use akita_types::{Commitment, CommittedGroup, RingVec};
use jolt_field::{CanonicalEncoding, Field};
use std::{any::TypeId, ffi::c_void, time::Instant};

unsafe extern "C" {
    fn akita_commit_stage(
        matrix: *const c_void,
        matrix_len: usize,
        input: *const c_void,
        input_len: usize,
        output: *mut c_void,
        output_len: usize,
        dimension: u32,
        columns: u32,
        rows: u32,
        batch: u32,
        bits: u32,
        planes: u32,
        mode: u32,
        retain: *mut *mut c_void,
    ) -> i32;
}

fn unsupported() -> AkitaError {
    AkitaError::InvalidInput("unsupported CUDA commitment geometry".into())
}

struct Stage {
    dimension: usize,
    columns: usize,
    batch: usize,
    bits: u32,
    planes: usize,
}

impl Stage {
    fn run<F: Field + CanonicalEncoding + 'static>(
        &self,
        role: &str,
        matrix: &[F],
        input: &[F],
        cache: Option<&Cache>,
    ) -> Result<Vec<F>, AkitaError> {
        let width = self
            .dimension
            .checked_mul(self.columns)
            .ok_or_else(unsupported)?;
        let count = self
            .dimension
            .checked_mul(self.batch)
            .ok_or_else(unsupported)?;
        if TypeId::of::<F>() != TypeId::of::<akita_config::proof_optimized::fp128::Field>()
            || !cfg!(target_endian = "little")
            || std::mem::size_of::<F>() != 16
            || width > matrix.len()
            || width.checked_mul(self.batch) != input.len().checked_mul(self.planes)
            || width.checked_mul(self.batch).is_none()
        {
            return Err(unsupported());
        }
        let dim = u32::try_from(self.dimension).map_err(|_| unsupported())?;
        let cols = u32::try_from(self.columns).map_err(|_| unsupported())?;
        let batch = u32::try_from(self.batch).map_err(|_| unsupported())?;
        let planes = u32::try_from(self.planes).map_err(|_| unsupported())?;
        let mut output = vec![0u128; count];
        let started = Instant::now();
        let mut digits = std::ptr::null_mut();
        // SAFETY: Akita pins the Solinas Fp128 representation to a transparent
        // pair of canonical little-endian u64 limbs. TypeId and size are checked
        // above. The ABI copies those inputs synchronously, writes at most count
        // output words and retains no pointers. Validate returned words before
        // constructing field elements.
        let rc = unsafe {
            akita_commit_stage(
                matrix.as_ptr().cast(),
                width,
                input.as_ptr().cast(),
                input.len(),
                output.as_mut_ptr().cast(),
                count,
                dim,
                cols,
                1,
                batch,
                self.bits,
                planes,
                u32::from(self.bits == 1),
                if cache.is_some() {
                    &mut digits
                } else {
                    std::ptr::null_mut()
                },
            )
        };
        if rc != 0 {
            return Err(AkitaError::Internal(format!("CUDA {role} failed ({rc})")));
        }
        if let Some(cache) = cache {
            // SAFETY: on success, A transfers a newly allocated handle.
            let handle = unsafe { Digits::take(digits)? };
            *cache.lock().map_err(|_| unsupported())? = Some(handle);
        }
        let modulus = akita_params::field_modulus::<F>()?;
        if output.iter().any(|x| *x >= modulus) {
            return Err(AkitaError::Internal("noncanonical CUDA output".into()));
        }
        eprintln!("cuda_commit stage={role} d={dim} cols={cols} batch={batch} bits={} planes={planes} elapsed_ms={:.3}",
            self.bits, started.elapsed().as_secs_f64() * 1_000.0);
        Ok(output.into_iter().map(F::from_u128_reduced).collect())
    }
}

// F1/F2 also require the quotient of the ordinary product by X^D+1.
// Compute its high coefficients from the actual negative binary planes.
// These small witnesses stay on the host alongside the retained A rows.
fn quotient<F: Field, const D: usize>(
    matrix: &[F],
    packed: &PackedNegativeBinary,
) -> Result<RingVec<F>, AkitaError> {
    let planes = packed.expand_rows::<D>()?;
    if planes.len() > matrix.len() / D {
        return Err(unsupported());
    }
    let mut out = vec![F::zero(); D];
    for (a, b) in matrix.chunks_exact(D).zip(planes) {
        for (j, digit) in b.into_iter().enumerate().skip(1) {
            if digit == -1 {
                for (v, coeff) in out[..j].iter_mut().zip(&a[D - j..]) {
                    *v = *v - *coeff;
                }
            }
        }
    }
    RingVec::from_coeffs_with_ring_dim(out, D)
}

pub(super) fn commit<F>(
    matrix: &[F],
    profile: GroupCommitPhaseParams,
    source: &crate::DensePoly<F>,
) -> Result<(CommittedGroup<F>, PortableCommitmentHandle<F>), AkitaError>
where
    F: Field + CanonicalEncoding + AkitaSerialize + Valid + 'static,
{
    let execution = CommitmentExecutionPlan::for_root(&profile)?;
    let plan = execution.compression().ok_or_else(unsupported)?;
    let a = profile.inner;
    let b = profile.outer;
    let slices = profile.outer_slice_count.get();
    if !matches!(profile.group.num_vars(), 14 | 20 | 24 | 26 | 28)
        || profile.group.num_polynomials() != 1
        || a.matrix.output_rank() != 1
        || b.matrix.output_rank() != 1
        || slices != 8
        || profile.blocks.live_blocks % slices != 0
        || execution.max_setup_field_elements()? > matrix.len()
        || a.matrix.sis_modulus_profile().modulus() != akita_params::field_modulus::<F>()?
    {
        return Err(unsupported());
    }
    let retain = !std::env::var_os("AKITA_GPU_RETAIN").is_some_and(|x| x == "0")
        && !std::env::var_os("AKITA_GPU_FOLD").is_some_and(|x| x == "0");
    let inner = Stage {
        dimension: a.matrix.ring_dimension(),
        columns: a.matrix.input_width(),
        batch: profile.blocks.live_blocks,
        bits: a.digits.log_basis,
        planes: a.digits.num_digits,
    }
    .run(
        "A",
        matrix,
        source.field_coeffs(),
        retain.then_some(&source.cuda_digits),
    )?;
    let mut image = Stage {
        dimension: b.matrix.ring_dimension(),
        columns: b.matrix.input_width(),
        batch: slices,
        bits: b.digits.log_basis,
        planes: b.digits.num_digits,
    }
    .run("B", matrix, &inner, None)?;
    let mut stages = Vec::new();
    let mut quotients = Vec::new();
    for (i, map) in plan.maps().iter().copied().enumerate() {
        if map.output_rank() != 1 || map.padded_digit_count() != map.real_digit_count() {
            return Err(unsupported());
        }
        let packed = PackedNegativeBinary::from_coefficients(map, &image)?;
        let stage = Stage {
            dimension: map.ring_dimension(),
            columns: map.input_width(),
            batch: 1,
            bits: 1,
            planes: 128,
        };
        image = stage.run(if i == 0 { "F1" } else { "F2" }, matrix, &image, None)?;
        quotients.push(match map.ring_dimension() {
            32 => quotient::<F, 32>(matrix, &packed)?,
            16 => quotient::<F, 16>(matrix, &packed)?,
            _ => return Err(unsupported()),
        });
        stages.push(packed);
    }
    let witness = CompressionChainWitness::new(plan.clone(), stages)?;
    let d = a.matrix.ring_dimension();
    let inner_rows = RingVec::from_coeffs_with_ring_dim(inner, d)?;
    let retained = PortableCommitmentHandle::new_with_outer_compression(
        d,
        vec![inner_rows],
        &witness,
        &quotients,
    )?;
    let payload = RingVec::from_coeffs_with_ring_dim(image, 16)?;
    let group = CommittedGroup::new(profile, Commitment::new(payload))
        .map_err(|e| AkitaError::Internal(format!("CUDA group: {e}")))?;
    eprintln!("cuda_commit stages=4 retained=true");
    Ok((group, retained))
}

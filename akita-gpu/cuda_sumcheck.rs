//! Private Rust side of the optional fp128 sum-check implementation.
//! This file is copied into the pinned CPU backend by install_sumcheck.py.

use crate::sources::packed_digits::PackedSignedDigits;
use akita_config::proof_optimized::fp128;
use akita_error::AkitaError;
use jolt_field::Field;
use jolt_poly::OmittedConstantPoly;
use std::{any::TypeId, ffi::c_void, ptr, time::Instant};

const MODULUS: u128 = 0xffff_ffff_ffff_ffff_ffff_ffff_95dc_7fe1;

unsafe extern "C" {
    fn akita_range_start_packed(
        d: *const u8,
        bytes: usize,
        width: u32,
        n: usize,
        domain: usize,
        degree: u32,
    ) -> *mut c_void;
    fn akita_range_round(
        ctx: *mut c_void,
        low: *const c_void,
        nl: usize,
        high: *const c_void,
        nh: usize,
        out: *mut u128,
    ) -> i32;
    fn akita_range_bind(ctx: *mut c_void, r: *const c_void, last: *mut u128) -> i32;
    fn akita_range_drop(ctx: *mut c_void);
    fn akita_lane_round(
        w: *const c_void,
        n: usize,
        q: *const c_void,
        m: usize,
        r: *const c_void,
        low: *const c_void,
        nl: usize,
        high: *const c_void,
        nh: usize,
        w_out: *mut u128,
        nw: usize,
        q_out: *mut u128,
        nq: usize,
        sums: *mut u128,
    ) -> i32;
}

// jolt-algebra 25d87ba solinas/fp128.rs fixes this type to a transparent
// canonical [u64; 2]. Never route another field by size alone.
fn compatible<E: 'static>() -> bool {
    cfg!(target_endian = "little")
        && TypeId::of::<E>() == TypeId::of::<fp128::Field>()
        && std::mem::size_of::<E>() == 16
        && !std::env::var_os("AKITA_GPU_SUMCHECK").is_some_and(|v| v == "0")
}

fn scalar<E: Field>(x: u128) -> E {
    assert!(x < MODULUS, "noncanonical CUDA sum-check value");
    E::from_u128(x)
}

pub(crate) fn comparing() -> bool {
    std::env::var_os("AKITA_GPU_CHECK").is_some_and(|v| v == "1")
}

pub(crate) struct Range<E> {
    ctx: ptr::NonNull<c_void>,
    degree: usize,
    live: usize,
    rounds: usize,
    answer: Option<E>,
    elapsed: f64,
    pub(crate) compare: bool,
}

// A handle exclusively owns device storage. Calls mutating the session
// require &mut self and the only shared access reads host metadata.
// The benchmark uses one process and one selected CUDA device.
unsafe impl<E: Send> Send for Range<E> {}
unsafe impl<E: Sync> Sync for Range<E> {}

impl<E: Field> Range<E> {
    pub(crate) fn start(
        digits: &PackedSignedDigits,
        nvars: usize,
        basis: usize,
    ) -> Result<Option<Self>, AkitaError>
    where
        E: 'static,
    {
        if !compatible::<E>() || !(1..=28).contains(&nvars) || !matches!(basis, 4 | 8) {
            return Ok(None);
        }
        let begin = Instant::now();
        let encoded = digits.encoded_bytes();
        let degree = basis / 2;
        // SAFETY: the call copies the packed digits synchronously. Only the
        // returned handle survives; it is released exactly once in Drop.
        let raw = unsafe {
            akita_range_start_packed(
                encoded.as_ptr(),
                encoded.len(),
                u32::from(digits.bit_width()),
                digits.len(),
                1 << nvars,
                degree as u32,
            )
        };
        let ctx = ptr::NonNull::new(raw)
            .ok_or_else(|| AkitaError::Internal("CUDA range initialization failed".into()))?;
        Ok(Some(Self {
            ctx,
            degree,
            live: digits.len(),
            rounds: 0,
            answer: None,
            elapsed: begin.elapsed().as_secs_f64(),
            compare: comparing(),
        }))
    }

    pub(crate) fn round(&mut self, (lo, hi): (&[E], &[E])) -> OmittedConstantPoly<E> {
        let begin = Instant::now();
        let mut out = [0u128; 4];
        // SAFETY: E was checked on creation. All slices are valid during
        // the synchronous copies, and the result has degree <= 4.
        let rc = unsafe {
            akita_range_round(
                self.ctx.as_ptr(),
                lo.as_ptr().cast(),
                lo.len(),
                hi.as_ptr().cast(),
                hi.len(),
                out.as_mut_ptr(),
            )
        };
        assert_eq!(rc, 0, "CUDA range round failed");
        self.rounds += 1;
        self.elapsed += begin.elapsed().as_secs_f64();
        OmittedConstantPoly::new(out[..self.degree].iter().copied().map(scalar).collect())
    }

    pub(crate) fn bind(&mut self, challenge: E, last: bool) {
        let begin = Instant::now();
        let mut out = 0u128;
        // SAFETY: the challenge is copied by value before return. Only
        // the final round writes a single scalar through this pointer.
        let rc = unsafe {
            akita_range_bind(
                self.ctx.as_ptr(),
                ptr::from_ref(&challenge).cast(),
                if last { &mut out } else { ptr::null_mut() },
            )
        };
        assert_eq!(rc, 0, "CUDA range challenge failed");
        self.elapsed += begin.elapsed().as_secs_f64();
        if last {
            self.answer = Some(scalar(out));
            eprintln!(
                "cuda_range live={} degree={} rounds={} elapsed_ms={:.3} check={}",
                self.live,
                self.degree,
                self.rounds,
                self.elapsed * 1000.,
                self.compare
            );
        }
    }

    pub(crate) fn final_eval(&self) -> Result<E, AkitaError> {
        self.answer
            .ok_or_else(|| AkitaError::Internal("unfinished CUDA range session".into()))
    }
}

impl<E> Drop for Range<E> {
    fn drop(&mut self) {
        // SAFETY: unique handle returned by akita_range_start.
        unsafe {
            akita_range_drop(self.ctx.as_ptr());
        }
    }
}

pub(crate) struct Lane<E> {
    pub(crate) sums: [E; 5],
    pub(crate) folded: Option<(Vec<E>, Vec<E>)>,
}

pub(crate) fn lane<E: Field + 'static>(
    w: &[E],
    q: &[E],
    challenge: Option<E>,
    low: &[E],
    high: &[E],
) -> Option<Lane<E>> {
    if !compatible::<E>() || w.len() < 4096 {
        return None;
    }
    let start = Instant::now();
    let (nw, nq) = if challenge.is_some() {
        let n = w.len().div_ceil(2);
        (n, q.len().div_ceil(2).max(n.next_multiple_of(2)))
    } else {
        (0, 0)
    };
    let mut a = vec![0u128; nw];
    let mut b = vec![0u128; nq];
    let mut sums = [0u128; 5];
    // SAFETY: type and representation checked above. Array lengths are
    // element counts. No host pointers are retained by the C++ operation.
    let rc = unsafe {
        akita_lane_round(
            w.as_ptr().cast(),
            w.len(),
            q.as_ptr().cast(),
            q.len(),
            challenge
                .as_ref()
                .map_or(ptr::null(), |r| ptr::from_ref(r).cast()),
            low.as_ptr().cast(),
            low.len(),
            high.as_ptr().cast(),
            high.len(),
            if nw == 0 {
                ptr::null_mut()
            } else {
                a.as_mut_ptr()
            },
            nw,
            if nq == 0 {
                ptr::null_mut()
            } else {
                b.as_mut_ptr()
            },
            nq,
            sums.as_mut_ptr(),
        )
    };
    assert_eq!(rc, 0, "CUDA lane reduction failed");
    let folded = challenge.map(|_| {
        (
            a.into_iter().map(scalar).collect(),
            b.into_iter().map(scalar).collect(),
        )
    });
    eprintln!(
        "cuda_lane live={} bind={} elapsed_ms={:.3}",
        w.len(),
        challenge.is_some(),
        start.elapsed().as_secs_f64() * 1000.
    );
    Some(Lane {
        sums: sums.map(scalar),
        folded,
    })
}

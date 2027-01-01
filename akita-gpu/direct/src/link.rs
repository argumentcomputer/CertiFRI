//! Numerical and transcript primitives for the direct range and product checks.
pub(super) use super::{backend::equality, hash};
use super::{decode, Digest as Hash, Result, E, F, Q};
use jolt_field::{CanonicalEncoding, Ring};
use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, Ordering};

pub(super) fn zero() -> E {
    E::new(F::from_u64(0), F::from_u64(0))
}

pub(super) fn one() -> E {
    E::new(F::from_u64(1), F::from_u64(0))
}

#[inline]
pub(super) fn base(n: i128) -> F {
    let m = n.unsigned_abs();
    F::from_u128_reduced(if n < 0 { Q - m } else { m })
}

#[inline]
pub(super) fn lift(n: i128) -> E {
    E::new(base(n), F::from_u64(0))
}

#[inline]
pub(super) fn scale(x: E, n: i128) -> E {
    let a = base(n);
    E::new(a * x.coeffs[0], a * x.coeffs[1])
}

pub(super) fn pair(bytes: &[u8]) -> Result<E> {
    if bytes.len() != 32 {
        return Err("expected a canonical quadratic element".into());
    }
    Ok(E::new(decode(&bytes[..16])?, decode(&bytes[16..])?))
}

pub(super) fn challenge(bytes: &Hash, work: bool) -> Option<E> {
    if work && (bytes[45] | bytes[46] | bytes[47]) != 0 {
        return None;
    }
    let real = F::from_u128_checked(u128::from_le_bytes(bytes[..16].try_into().ok()?))?;
    let imag = F::from_u128_checked(u128::from_le_bytes(bytes[16..32].try_into().ok()?))?;
    Some(E::new(real, imag))
}

pub(super) fn powers<const N: usize>(x: E, mut p: E) -> [E; N] {
    std::array::from_fn(|_| {
        let v = p;
        p = p * x;
        v
    })
}

pub(super) fn hex_bytes(v: &[u8]) -> String {
    use std::fmt::Write;
    v.iter().fold(String::new(), |mut s, b| {
        write!(&mut s, "{b:02x}").expect("string write");
        s
    })
}

/// Use the same rejection predicate as replay, including canonical field
/// decoding. A nonce is a separate four-byte final framed part.
pub(super) fn range_nonce(tag: &[u8; 16], parts: &[&[u8]]) -> Result<(u32, u64)> {
    let mut prefix = super::framed(tag, parts);
    prefix.update(&4u64.to_le_bytes());
    grind(&prefix)
}

pub(super) fn grind(prefix: &blake2b_simd::State) -> Result<(u32, u64)> {
    let work = AtomicU64::new(0);
    for window in 0..4096u32 {
        let v = (0..256u32).into_par_iter().find_map_first(|chunk| {
            let mut count = 0;
            let found = (0..4096).find_map(|offset| {
                let n = (window << 20) + (chunk << 12) + offset;
                count += 1;
                let hash = prefix.clone().update(&n.to_le_bytes()).finalize();
                challenge(hash.as_array(), true).map(|_| n)
            });
            work.fetch_add(count, Ordering::Relaxed);
            found
        });
        if let Some(n) = v {
            return Ok((n, work.into_inner()));
        }
    }
    Err("direct 24-bit nonce exhaustion".into())
}

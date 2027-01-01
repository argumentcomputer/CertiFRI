//! Range-compatible first successor. The original main coefficients
//! each use four adjacent signed nibbles. The binary suffix stays
//! compact. The B row of this commitment also uses base 16.

use super::{append, compress, matrix, Result, F, Q};
use jolt_field::CanonicalEncoding;
use rayon::prelude::*;

const B: usize = 256;
const D: usize = 1024;
const SUFFIX: usize = 73728;
const SHIFT: u128 = (u128::MAX / 15) * 8;
const MAX: u128 = (u128::MAX / 15) * 7;

fn encode(x: i16) -> [i16; 4] {
    let z = (x as u16) ^ 0x8000;
    std::array::from_fn(|j| ((z >> (4 * j)) & 15) as i16 - 8)
}

pub(super) fn expand(width: usize, digits: &[i16]) -> Result<Vec<i16>> {
    if !matches!(width, 512 | 1024 | 2048) || digits.len() != 36864 * width + SUFFIX {
        return Err("unexpected radix-16 input length".into());
    }
    let (main, tail) = digits.split_at(digits.len() - SUFFIX);
    if !tail.iter().all(|&x| matches!(x, -1 | 0)) {
        return Err("invalid binary suffix".into());
    }
    let mut out = vec![0i16; 4 * main.len() + SUFFIX];
    out[..4 * main.len()]
        .par_chunks_exact_mut(4)
        .zip(main.par_iter())
        .for_each(|(to, &x)| to.copy_from_slice(&encode(x)));
    out[4 * main.len()..].copy_from_slice(tail);
    Ok(out)
}

// The 32-plane field gadget uses the shifted representative before
// reducing to digits. Values between MAX and p/2 take the upper branch.
fn shifted(x: F) -> Result<u128> {
    let v = x.to_u128_checked().ok_or("p275 radix-16 scalar")?;
    if v >= Q {
        return Err("noncanonical p275 image".into());
    }
    Ok(if v <= MAX { v + SHIFT } else { v - (Q - SHIFT) })
}

pub(super) fn planes(images: &[F]) -> Result<Vec<i16>> {
    if !images.len().is_multiple_of(B) {
        return Err("incomplete image slice".into());
    }
    let mut out = vec![0; 32 * images.len()];
    for (chunk, dst) in images.chunks_exact(B).zip(out.chunks_exact_mut(32 * B)) {
        for (k, &x) in chunk.iter().enumerate() {
            let mut z = shifted(x)?;
            for row in dst.chunks_exact_mut(B) {
                row[k] = (z & 15) as i16 - 8;
                z >>= 4;
            }
        }
    }
    Ok(out)
}

pub(super) fn commit(setup: &[F], width: usize, u: &[i16]) -> Result<Vec<u8>> {
    if !matches!(width, 512 | 1024 | 2048)
        || setup.len() != width * 8192
        || u.len() != 4 * 36864 * width + SUFFIX
    {
        return Err("wrong radix-16 shape".into());
    }
    let (main, tail) = u.split_at(u.len() - SUFFIX);
    if !main.par_iter().all(|x| (-8..=7).contains(x)) || !tail.iter().all(|&x| matches!(x, -1 | 0))
    {
        return Err("out of range radix-16 witness".into());
    }
    let n = width / 4;
    let inner = matrix::digit_rows::<D>(setup, 1024, n, u)?;
    let outer = matrix::digit_rows::<B>(setup, 32 * 4 * n, 1, &planes(&inner)?)?;
    let mut raw = Vec::with_capacity(16 * B);
    append(&mut raw, &outer)?;
    compress::compress(&raw)
}

#[cfg(test)]
mod tests {
    use super::*;
    use akita_types::{derive_public_matrix_prefix, sample_akita_setup_seed};
    use jolt_field::Ring;

    #[test]
    fn every_signed_main_digit_reconstructs() {
        for x in i16::MIN..=i16::MAX {
            let c = encode(x);
            assert!(c.iter().all(|d| (-8..=7).contains(d)));
            let sum = c.iter().rev().fold(0i32, |acc, &d| acc * 16 + i32::from(d));
            assert_eq!(sum + 2184, i32::from(x));
        }
    }

    #[test]
    fn outer_reconstructs_every_edge_and_the_slice_order() {
        let cases = [
            0,
            1,
            7,
            8,
            MAX - 1,
            MAX,
            MAX + 1,
            Q / 2,
            Q / 2 + 1,
            Q - 2,
            Q - 1,
        ];
        let mut src = vec![F::from_u64(0); 2 * B];
        for (i, &x) in cases.iter().enumerate() {
            src[i] = F::from_u128_checked(x).unwrap();
            src[2 * B - 1 - i] = src[i];
        }
        let out = planes(&src).unwrap();
        for (i, &value) in src.iter().enumerate() {
            let acc = (0..32).rev().fold(F::from_u64(0), |acc, j| {
                let x = out[(32 * (i / B) + j) * B + i % B];
                assert!((-8..=7).contains(&x));
                acc * F::from_u64(16) + super::super::link::base(x as i128)
            });
            assert_eq!(value, acc);
        }
        assert!(planes(&src[1..]).is_err());
        let setup = derive_public_matrix_prefix::<F>(32768, &sample_akita_setup_seed());
        let row = matrix::digit_rows::<B>(setup.as_field_slice(), 64, 1, &out).unwrap();
        let mut raw = Vec::new();
        append(&mut raw, &row).unwrap();
        let cm = compress::compress(&raw).unwrap();
        raw.extend_from_slice(&cm);
        assert_eq!(
            blake2b_simd::blake2b(&raw).to_hex().as_str(),
            concat!(
                "46af93b36f643ec532c8d945ded6aab4b5839a4048a5d8f709f904d928dbb0dd",
                "6c10188a96c76f341f7c0c5162bd50be20bab42e2a3208f2eda8b82d70210f1c"
            )
        );
    }
}

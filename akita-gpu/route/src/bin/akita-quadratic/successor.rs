//! Private quotient-free successor of the first p275 fold.
//!
//! All addresses follow QuadSuccessor.pack. The candidate commitment
//! consumes one digit per input position, then uses eight planes on
//! its inner images. The optional sum-check consumes the private vector in memory.

use super::{append, compress, matrix, response::signed_limbs, Result, F};
use rayon::prelude::*;
use std::time::{Duration, Instant};

const D: usize = 1024;
const B: usize = 256;
const PLANES: usize = 8;
const LIMBS: usize = 3;
const FIRST: usize = B * 128;
const SECOND: usize = 32 * 128;
const SUFFIX: usize = 2 * (FIRST + SECOND);

pub(super) struct Trial {
    pub payload: Vec<u8>,
    pub private: Option<Vec<i16>>,
    pub active: usize,
    pub padded: usize,
    pub packing: Duration,
    pub commitment: Duration,
}

fn positions(width: usize) -> Result<usize> {
    match width {
        512 => Ok(128),
        1024 => Ok(256),
        2048 => Ok(512),
        _ => Err("unsupported p275 successor profile".into()),
    }
}

// Response order is position, original input digit, response limb,
// coefficient. The scratch layout used for the A image is different.
fn response_digits(z: &[[i64; D]], dst: &mut [i16], height: u64) -> Result<()> {
    if dst.len() != z.len() * LIMBS * D {
        return Err("invalid response segment".into());
    }
    dst.par_chunks_exact_mut(LIMBS * D)
        .zip(z.par_iter())
        .try_for_each(|(out, row)| {
            for (k, &v) in row.iter().enumerate() {
                let parts = signed_limbs(v, height).ok_or("invalid response height")?;
                for (i, digit) in parts.into_iter().enumerate() {
                    out[i * D + k] = digit;
                }
            }
            Ok::<(), &'static str>(())
        })?;
    Ok(())
}

fn main_digits(words: &[F], dst: &mut [i16]) -> Result<()> {
    if words.len() % B != 0 || dst.len() != words.len() * PLANES {
        return Err("invalid carried image shape".into());
    }
    matrix::fill(words, dst.as_chunks_mut::<B>().0)?;
    Ok(())
}

fn authenticate(
    setup: &[F],
    raw_digits: &[i16],
    first: &mut [i16],
    second: &mut [i16],
    expected: &[u8],
) -> Result<()> {
    let raw = matrix::digit_rows::<B>(setup, raw_digits.len() / B, 1, raw_digits)?;
    if compress::carried(setup, &raw, first, second)? != expected {
        return Err("carried path disagrees with the original compressed image".into());
    }
    Ok(())
}

fn pack(
    setup: &[F],
    z: &[[i64; D]],
    partials: &[F],
    inner: &[F],
    cm: &[u8],
    opening: &[u8],
) -> Result<Vec<i16>> {
    let width = z.len() / PLANES;
    positions(width)?;
    if z.len() != width * PLANES
        || partials.len() != 2 * width * B
        || inner.len() != width * D
        || setup.len() != width * PLANES * D
    {
        return Err("wrong successor inputs".into());
    }
    let mut digits = vec![0i16; 36864 * width + SUFFIX];
    let (response, rest) = digits.split_at_mut(LIMBS * z.len() * D);
    let (e, rest) = rest.split_at_mut(PLANES * partials.len());
    let (t, suffix) = rest.split_at_mut(PLANES * inner.len());
    response_digits(z, response, width as u64 * 64 * 32768)?;
    main_digits(partials, e)?;
    main_digits(inner, t)?;
    let (f1, rest) = suffix.split_at_mut(FIRST);
    let (h1, rest) = rest.split_at_mut(FIRST);
    let (f2, h2) = rest.split_at_mut(SECOND);
    authenticate(setup, t, f1, f2, cm)?;
    authenticate(setup, e, h1, h2, opening)?;
    Ok(digits)
}

fn commit(setup: &[F], width: usize, digits: &[i16]) -> Result<Vec<u8>> {
    let m = positions(width)?;
    let main = 36864 * width;
    if setup.len() != width * PLANES * D
        || digits.len() != main + SUFFIX
        || !digits[main..].iter().all(|&x| x == 0 || x == -1)
    {
        return Err("invalid successor length, setup or binary suffix".into());
    }
    let inner = matrix::digit_rows::<D>(setup, m, 256, digits)?;
    let outer = matrix::rows::<B>(setup, 4 * 256, 1, &inner)?;
    let mut raw = Vec::with_capacity(B * 16);
    append(&mut raw, &outer)?;
    compress::compress(&raw)
}

pub(super) struct Paths<'a> {
    pub cm: &'a [u8],
    pub opening: &'a [u8],
    pub radix: bool,
    pub retain: bool,
}

pub(super) fn build(
    setup: &[F],
    z: &[[i64; D]],
    partials: &[F],
    inner: &[F],
    paths: Paths<'_>,
) -> Result<Trial> {
    let start = Instant::now();
    let width = z.len() / PLANES;
    let raw = pack(setup, z, partials, inner, paths.cm, paths.opening)?;
    let digits = if paths.radix {
        super::radix::expand(width, &raw)?
    } else {
        raw
    };
    let packing = start.elapsed();
    let start = Instant::now();
    let payload = if paths.radix {
        super::radix::commit(setup, width, &digits)?
    } else {
        commit(setup, width, &digits)?
    };
    Ok(Trial {
        payload,
        active: digits.len(),
        padded: if paths.radix {
            (width / 4) * 1024 * D
        } else {
            positions(width)? * 256 * D
        },
        packing,
        commitment: start.elapsed(),
        private: paths.retain.then_some(digits),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use akita_types::{derive_public_matrix_prefix, sample_akita_setup_seed};
    use jolt_field::Ring;

    #[test]
    fn response_layout_and_boundaries() {
        let mut z = [[0i64; D]; 2];
        z[0][1] = 32768;
        z[0][D - 1] = -(1 << 32);
        z[1][0] = 1 << 32;
        let mut out = vec![5; 6 * D];
        response_digits(&z, &mut out, 1 << 32).unwrap();
        assert_eq!((out[1], out[D + 1]), (i16::MIN, 1));
        assert_eq!(out[3 * D - 1], -1);
        assert_eq!(out[5 * D], 1);
        assert_eq!(out.iter().filter(|&&v| v != 0).count(), 4);
        z[1][D - 1] = (1 << 32) + 1;
        assert!(response_digits(&z, &mut out, 1 << 32).is_err());
        assert!(response_digits(&z, &mut out[..D], 1 << 32).is_err());
        assert_eq!(positions(1024).unwrap() * D * 256, 1 << 26);
        assert_eq!(positions(2048).unwrap() * D * 256, 1 << 27);
        assert!(positions(1023).is_err());
    }

    #[test]
    fn exact_negative_planes_and_payload() {
        let setup = derive_public_matrix_prefix::<F>(32768, &sample_akita_setup_seed());
        let setup = setup.as_field_slice();
        let mut raw = vec![F::from_u64(0); B];
        raw[0] = -F::from_u64(3);
        raw[255] = -F::from_u64(1);
        let mut f1 = vec![1; FIRST];
        let mut f2 = vec![1; SECOND];
        let binary = compress::carried(setup, &raw, &mut f1, &mut f2).unwrap();
        assert_eq!(
            f1.iter()
                .enumerate()
                .filter_map(|(i, &x)| (x != 0).then_some((i, x)))
                .collect::<Vec<_>>(),
            [(0, -1), (255, -1), (256, -1)]
        );
        assert!(f2.iter().all(|&x| x == 0 || x == -1));
        let mut words = vec![0; PLANES * B];
        main_digits(&raw, &mut words).unwrap();
        let mut bytes = Vec::new();
        append(&mut bytes, &raw).unwrap();
        assert_eq!(binary, compress::compress(&bytes).unwrap());
        let uncompressed = matrix::rows::<B>(setup, 1, 1, &raw).unwrap();
        bytes.clear();
        append(&mut bytes, &uncompressed).unwrap();
        let mut changed = compress::compress(&bytes).unwrap();
        authenticate(setup, &words, &mut f1, &mut f2, &changed).unwrap();
        changed[255] ^= 1;
        assert!(authenticate(setup, &words, &mut f1, &mut f2, &changed).is_err());
        assert!(compress::carried(setup, &raw, &mut f1[1..], &mut f2).is_err());
        let zero = vec![0; PLANES * B];
        authenticate(setup, &zero, &mut f1, &mut f2, &[0; 256]).unwrap();
        assert!(f1.iter().chain(&f2).all(|&x| x == 0));
        assert!(authenticate(setup, &words, &mut f1, &mut f2, &[0; 256]).is_err());
    }

    #[test]
    fn identity_rows_match_lean_including_partial_block() {
        let setup = derive_public_matrix_prefix::<F>(32768, &sample_akita_setup_seed());
        let setup = setup.as_field_slice();
        let choices = [0, 32767, -32768, -1, 1, 246, -3, -32767];
        let digits = (0..2305).map(|i| choices[i % 8]).collect::<Vec<i16>>();
        let inner = matrix::digit_rows::<D>(setup, 2, 2, &digits).unwrap();
        let outer = matrix::rows::<B>(setup, 8, 1, &inner).unwrap();
        let mut out = Vec::new();
        append(&mut out, &inner).unwrap();
        let start = out.len();
        append(&mut out, &outer).unwrap();
        let cm = compress::compress(&out[start..]).unwrap();
        out.extend_from_slice(&cm);
        assert_eq!(out.len(), 37120);
        assert_eq!(
            blake2b_simd::blake2b(&out).to_hex().as_str(),
            concat!(
                "37180f99bef351d4b4144e2d9b535edf7e8ebba385d9d6c364e9b4f865cbf7aa",
                "67eec4dbc6ded38e7fca673229f6dd4915a16952b1601785cae9c740c7c5cdf1"
            )
        );
        assert!(matrix::digit_rows::<D>(setup, 2, 1, &digits).is_err());
        assert!(matrix::digit_rows::<D>(&setup[..D], 2, 2, &digits).is_err());
        assert!(matrix::digit_rows::<D>(setup, 0, 1, &[]).is_err());
    }
}

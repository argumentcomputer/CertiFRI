//! Exact first-fold kernel shared by the signed fixture and p275 producers.
//! One call adds a slice of complete blocks and an optional short final block.
use super::{append, base, equality, matrix, zero, AkitaError, Result, E, F};
use jolt_field::Ring;
use rayon::prelude::*;

pub(super) const D: usize = 1024;
pub(super) const CARRIER: usize = 256;
const STRIDE: usize = D / CARRIER;
pub(super) const PLANES: usize = 8;
pub(super) const WEIGHT: usize = 64;
const BATCH: usize = 512;
const LIMBS: usize = 3;
const HALF: u64 = 1 << 15;
const _: () = assert!(BATCH as u64 * WEIGHT as u64 * HALF <= i32::MAX as u64);

pub(super) type Shell = [(usize, bool); WEIGHT];

pub(super) fn shell(row: &[i8; CARRIER]) -> Result<Shell> {
    let mut out = [(0, false); WEIGHT];
    let mut count = 0;
    for (i, &v) in row.iter().enumerate() {
        match v {
            0 => continue,
            -1 | 1 if count < WEIGHT => {
                out[count] = (i, v > 0);
                count += 1;
            }
            _ => return Err("invalid signed first-fold challenge".into()),
        }
    }
    if count != WEIGHT {
        return Err("first-fold challenge must have weight 64".into());
    }
    Ok(out)
}

/// Add or subtract X^(4*i) times one signed digit polynomial. The
/// wrapped coefficients have the opposite sign since X^1024 = -1.
#[inline]
pub(super) fn accumulate(dst: &mut [i32; D], src: &[i16; D], c: &Shell) {
    for &(i, positive) in c {
        let shift = STRIDE * i;
        let (wrap, low) = dst.split_at_mut(shift);
        let (a, b) = src.split_at(D - shift);
        if positive {
            for (sum, &x) in low.iter_mut().zip(a) {
                *sum += i32::from(x);
            }
            for (sum, &x) in wrap.iter_mut().zip(b) {
                *sum -= i32::from(x);
            }
        } else {
            for (sum, &x) in low.iter_mut().zip(a) {
                *sum -= i32::from(x);
            }
            for (sum, &x) in wrap.iter_mut().zip(b) {
                *sum += i32::from(x);
            }
        }
    }
}

/// Equation (73). Each worker owns a complete position, so the response
/// needs no partial copies or atomic updates. Every coefficient has at
/// most 64 contributions of magnitude 32768 per block. A batch fits in
/// 2^30, and even 2048 blocks have absolute height at most 2^32.
pub(super) fn add_blocks(
    z: &mut [[i64; D]],
    cells: &[impl matrix::Cell],
    shells: &[Shell],
) -> Result<()> {
    let width = z.len() / PLANES;
    if width == 0
        || z.len() != width * PLANES
        || shells.len() > width
        || cells.len().div_ceil(width * D) != shells.len()
    {
        return Err("invalid signed block batch".into());
    }
    let stride = width * D;
    z.par_chunks_exact_mut(PLANES)
        .enumerate()
        .try_for_each_init(
            || (vec![[0i16; D]; PLANES], vec![[0i32; D]; PLANES]),
            |(digits, sums), (pos, output)| -> std::result::Result<(), AkitaError> {
                for (chunk, group) in shells.chunks(BATCH).enumerate() {
                    sums.as_flattened_mut().fill(0);
                    for (i, challenge) in group.iter().enumerate() {
                        let start = (chunk * BATCH + i) * stride + pos * D;
                        if start >= cells.len() {
                            break;
                        }
                        let src = &cells[start..(start + D).min(cells.len())];
                        if !matrix::fill(src, digits)? {
                            continue;
                        }
                        for (sum, plane) in sums.iter_mut().zip(digits.iter()) {
                            if plane.iter().any(|&v| v != 0) {
                                accumulate(sum, plane, challenge);
                            }
                        }
                    }
                    for (v, &sum) in output
                        .as_flattened_mut()
                        .iter_mut()
                        .zip(sums.as_flattened())
                    {
                        *v += i64::from(sum);
                    }
                }
                Ok(())
            },
        )?;
    Ok(())
}

/// A coefficient in one signed radix-65536 limb of z, packed across
/// its eight original planes for the existing exact matrix kernel.
#[derive(Clone, Copy)]
pub(super) struct PlaneWord(u128);

impl matrix::Cell for PlaneWord {
    fn digits(self) -> Option<u128> {
        Some(self.0)
    }
}

#[inline]
pub(crate) fn signed_limbs(mut x: i64, height: u64) -> Option<[i16; LIMBS]> {
    if x.unsigned_abs() > height {
        return None;
    }
    let mut out = [0i16; LIMBS];
    for digit in &mut out {
        *digit = x as i16;
        x = (x - i64::from(*digit)) >> 16;
    }
    (x == 0).then_some(out)
}

pub(super) fn split(z: &[[i64; D]], width: usize) -> Result<Vec<PlaneWord>> {
    if z.len() != PLANES * width {
        return Err("wrong number of response planes".into());
    }
    let height = width as u64 * WEIGHT as u64 * HALF;
    let stride = D * width;
    let mut words = vec![PlaneWord(0); LIMBS * stride];
    for (pos, planes) in z.chunks_exact(PLANES).enumerate() {
        for k in 0..D {
            let mut packed = [0u128; LIMBS];
            for (i, row) in planes.iter().enumerate() {
                let parts = signed_limbs(row[k], height)
                    .ok_or("signed first-fold height exceeds the profile bound")?;
                for (word, digit) in packed.iter_mut().zip(parts) {
                    *word |= u128::from(digit as u16) << (16 * i);
                }
            }
            for (i, word) in packed.into_iter().enumerate() {
                words[i * stride + pos * D + k] = PlaneWord(word);
            }
        }
    }
    Ok(words)
}

/// Apply the same public A row to all limbs and recompose in p275.
fn image(setup: &[F], width: usize, z: &[[i64; D]]) -> Result<Vec<F>> {
    let words = split(z, width)?;
    let parts = matrix::rows::<D>(setup, width, LIMBS, &words)?;
    let radix = F::from_u64(1 << 16);
    Ok((0..D)
        .map(|k| (parts[2 * D + k] * radix + parts[D + k]) * radix + parts[k])
        .collect())
}

/// Contract G z at the low and position coordinates of the actual point.
fn contract(point: &[E], width: usize, z: &[[i64; D]]) -> Vec<E> {
    let low = equality(&point[..2]);
    let positions = equality(&point[10..10 + width.ilog2() as usize]);
    let radix = F::from_u64(1 << 16);
    let mut out = vec![zero(); CARRIER];
    for (planes, pos) in z.chunks_exact(PLANES).zip(positions) {
        let weights: [E; STRIDE] = std::array::from_fn(|i| pos * low[i]);
        for k in 0..D {
            let x = planes.iter().rev().fold(F::from_u64(0), |acc, row| {
                acc * radix + base(i128::from(row[k]))
            });
            let w = weights[k % STRIDE];
            out[k / STRIDE] = out[k / STRIDE] + E::new(w.coeffs[0] * x, w.coeffs[1] * x);
        }
    }
    out
}

/// Compute the right hand sides by output index. T uses one degree-1024
/// polynomial per block. The two coordinates of e use separate degree-256
/// polynomials and the unexpanded challenge.
pub(super) fn folded<const N: usize>(rows: &[F], lanes: usize, shells: &[Shell]) -> Vec<F> {
    let block = N * lanes;
    let empty = || vec![F::from_u64(0); block];
    rows.par_chunks_exact(block)
        .zip(shells)
        .fold(empty, |mut sums, (src, challenge)| {
            for (dst, row) in sums.chunks_exact_mut(N).zip(src.chunks_exact(N)) {
                for &(index, positive) in challenge {
                    let shift = index * (N / CARRIER);
                    for (k, value) in dst.iter_mut().enumerate() {
                        let term = row[(N + k - shift) % N];
                        if positive == (k >= shift) {
                            *value += term;
                        } else {
                            *value -= term;
                        }
                    }
                }
            }
            sums
        })
        .reduce(empty, |mut a, b| {
            for (v, w) in a.iter_mut().zip(b) {
                *v += w;
            }
            a
        })
}

pub(super) fn verify(
    setup: &[F],
    point: &[E],
    shells: &[Shell],
    z: &[[i64; D]],
    inner: &[F],
    partials: &[F],
) -> Result<Vec<u8>> {
    let width = shells.len();
    if inner.len() != width * D || partials.len() != width * 2 * CARRIER {
        return Err("incorrect first-fold image shape".into());
    }
    let az = image(setup, width, z)?;
    if az != folded::<D>(inner, 1, shells) {
        return Err("first-fold A image disagrees with folded T".into());
    }
    let gz = contract(point, width, z);
    let ep = folded::<CARRIER>(partials, 2, shells);
    for (j, &v) in gz.iter().enumerate() {
        if v != E::new(ep[j], ep[CARRIER + j]) {
            return Err("first-fold contracted G image disagrees with folded partials".into());
        }
    }
    let mut bytes = Vec::with_capacity(16 * (D + 2 * CARRIER));
    append(&mut bytes, &az)?;
    for v in gz {
        append(&mut bytes, &v.coeffs)?;
    }
    Ok(bytes)
}

//! Full-source check of the two direct first-fold equations over p275.
//!
//! Recompute T and e from the supplied source, separately construct the
//! signed response, and compare A z and contract(G z) with the two folded
//! rows. The optional next step commits to the carried digits. This diagnostic
//! needs the witness and does not produce a PCS opening.

use super::{
    append, candidate_only,
    link::{base, equality, zero},
    matrix, partial, Result, E, F,
};
use akita_pcs::AkitaError;
use akita_types::{derive_public_matrix_prefix, sample_akita_setup_seed};
use jolt_field::Ring;
use rayon::prelude::*;

const D: usize = 1024;
const CARRIER: usize = 256;
const STRIDE: usize = D / CARRIER;
const PLANES: usize = 8;
const WEIGHT: usize = 64;
const BATCH: usize = 512;
const LIMBS: usize = 3;
const HALF: u64 = 1 << 15;
const _: () = assert!(BATCH as u64 * WEIGHT as u64 * HALF <= i32::MAX as u64);

type Shell = [(usize, bool); WEIGHT];

fn shell(row: &[i8; CARRIER]) -> Result<Shell> {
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
fn accumulate(dst: &mut [i32; D], src: &[i16; D], c: &Shell) {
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
fn response(cells: &[i64], shells: &[Shell]) -> Result<Vec<[i64; D]>> {
    let width = shells.len();
    let stride = width * D;
    let live = cells.len().div_ceil(stride);
    let mut z = vec![[0i64; D]; width * PLANES];
    z.par_chunks_exact_mut(PLANES)
        .enumerate()
        .try_for_each_init(
            || (vec![[0i16; D]; PLANES], vec![[0i32; D]; PLANES]),
            |(digits, sums), (pos, output)| -> std::result::Result<(), AkitaError> {
                for (chunk, group) in shells[..live].chunks(BATCH).enumerate() {
                    sums.as_flattened_mut().fill(0);
                    for (i, challenge) in group.iter().enumerate() {
                        let start = (chunk * BATCH + i) * stride + pos * D;
                        if start >= cells.len() {
                            break;
                        }
                        let src = &cells[start..(start + D).min(cells.len())];
                        if src.iter().all(|&x| x == 0) {
                            continue;
                        }
                        matrix::fill(src, digits)?;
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
    Ok(z)
}

/// A coefficient in one signed radix-65536 limb of z, packed across
/// its eight original planes for the existing exact matrix kernel.
#[derive(Clone, Copy)]
struct PlaneWord(u128);

impl matrix::Cell for PlaneWord {
    fn digits(self) -> Option<u128> {
        Some(self.0)
    }
}

#[inline]
pub(super) fn signed_limbs(mut x: i64, height: u64) -> Option<[i16; LIMBS]> {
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

fn split(z: &[[i64; D]], width: usize) -> Result<Vec<PlaneWord>> {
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
fn folded<const N: usize>(rows: &[F], lanes: usize, shells: &[Shell]) -> Vec<F> {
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

fn verify(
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

/// Return 1024 canonical LE16 base words followed by 256 quadratic
/// elements, each in real/imaginary order. Widths 1 and 2 are fixtures.
pub(super) fn check(cells: &[i64], point: &[E], challenges: &[[i8; CARRIER]]) -> Result<Vec<u8>> {
    Ok(check_with(cells, point, challenges, None)?.0)
}

pub(super) fn check_with(
    cells: &[i64],
    point: &[E],
    challenges: &[[i8; CARRIER]],
    paths: Option<(&[u8], &[u8])>,
) -> Result<(Vec<u8>, Option<super::successor::Trial>)> {
    let width = challenges.len();
    if !matches!(width, 1 | 2 | 1024 | 2048)
        || point.len() != 10 + 2 * width.ilog2() as usize
        || cells.len()
            > (D * width)
                .checked_mul(width)
                .ok_or("first-fold size overflow")?
    {
        return Err("invalid first-fold dimensions".into());
    }
    let shells = challenges.iter().map(shell).collect::<Result<Vec<_>>>()?;
    candidate_only()?;
    let setup = derive_public_matrix_prefix::<F>(D * width * PLANES, &sample_akita_setup_seed());
    let setup = setup.as_field_slice();
    let inner = matrix::rows::<D>(setup, width, width, cells)?;
    let (partials, _) = partial::evaluate(width, cells, point)?;
    let z = response(cells, &shells)?;
    let checked = verify(setup, point, &shells, &z, &inner, &partials)?;
    let next = paths
        .map(|(cm, opening)| super::successor::build(setup, &z, &partials, &inner, cm, opening))
        .transpose()?;
    Ok((checked, next))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn with_workers(test: impl FnOnce() + Send) {
        rayon::ThreadPoolBuilder::new()
            .num_threads(2)
            .stack_size(16 << 20)
            .build()
            .unwrap()
            .install(test);
    }

    fn challenge(start: usize) -> [i8; CARRIER] {
        let mut c = [0; CARRIER];
        for i in 0..WEIGHT {
            c[(start + i) % CARRIER] = if i % 3 == 0 { 1 } else { -1 };
        }
        c
    }

    fn e(a: u64, b: u64) -> E {
        E::new(F::from_u64(a), F::from_u64(b))
    }

    #[test]
    fn single_high_monomial_matches_signed_wrapping_in_both_images() {
        with_workers(|| {
            let challenge = challenge(255);
            let mut cells = [0i64; D];
            cells[D - 1] = 1;
            let mut point = [zero(); 10];
            point[0] = e(3, 5);
            point[1] = e(1, 0);
            let bytes = check(&cells, &point, &[challenge]).unwrap();
            assert_eq!(bytes.len(), 24_576);
            let prefix = derive_public_matrix_prefix::<F>(8192, &sample_akita_setup_seed());
            let mut az = [F::from_u64(0); D];
            let mut gz = [zero(); CARRIER];
            for (i, &v) in challenge.iter().enumerate() {
                if v == 0 {
                    continue;
                }
                let index = D - 1 + 4 * i;
                for (k, &a) in prefix.as_field_slice()[..D].iter().enumerate() {
                    let power = k + index;
                    let plus = (v == 1) == ((power / D) % 2 == 0);
                    az[power % D] += if plus { a } else { -a };
                }
                let plus = (v == 1) == (index < D);
                gz[(index % D) / 4] = if plus { point[0] } else { -point[0] };
            }
            let mut expected = Vec::new();
            append(&mut expected, &az).unwrap();
            for value in gz {
                append(&mut expected, &value.coeffs).unwrap();
            }
            assert_eq!(bytes, expected);
        });
    }

    #[test]
    fn two_block_recovery_rejects_changed_rows_and_height() {
        with_workers(|| {
            let point: Vec<_> = (0..12).map(|i| e(4 + 3 * i, 11 + 7 * i)).collect();
            let challenge = [challenge(211), challenge(92)];
            let mut cells: Vec<_> = (0..3777).map(|i| (i as i64 - 35) * 0x1_0220_3040).collect();
            cells[101] = i64::MIN;
            cells[3512] = i64::MAX;
            let bytes = check(&cells, &point, &challenge).unwrap();
            cells.resize(4 * D, 0);
            assert_eq!(check(&cells, &point, &challenge).unwrap(), bytes);
            let shells = challenge
                .iter()
                .map(shell)
                .collect::<Result<Vec<_>>>()
                .unwrap();
            let prefix =
                derive_public_matrix_prefix::<F>(2 * PLANES * D, &sample_akita_setup_seed());
            let p = prefix.as_field_slice();
            let mut z = response(&cells, &shells).unwrap();
            let mut t = matrix::rows::<D>(p, 2, 2, &cells).unwrap();
            let (mut partials, _) = partial::evaluate(2, &cells, &point).unwrap();
            t[0] += F::from_u64(1);
            assert!(verify(p, &point, &shells, &z, &t, &partials).is_err());
            t[0] -= F::from_u64(1);
            partials[3 * CARRIER] += F::from_u64(1);
            assert!(verify(p, &point, &shells, &z, &t, &partials).is_err());
            z[PLANES + 7][D - 1] = 2 * 64 * 32768 + 1;
            assert!(split(&z, 2).is_err());
        });
    }

    #[test]
    fn signed_limbs_cover_production_bounds() {
        for width in [1, 2, 1024, 2048] {
            let height = width * 64 * 32768i64;
            for x in [
                -height,
                -32769,
                -32768,
                -1,
                0,
                32767,
                32768,
                height - 1,
                height,
            ] {
                let parts = signed_limbs(x, height as u64).unwrap();
                let y = parts
                    .iter()
                    .rev()
                    .fold(0i64, |n, &k| 65536 * n + i64::from(k));
                assert_eq!(x, y);
            }
            for x in [i64::MIN, -height - 1, height + 1, i64::MAX] {
                assert!(signed_limbs(x, height as u64).is_none());
            }
        }
    }

    #[test]
    fn malformed_dimensions_weights_and_signs_are_rejected() {
        let point = [zero(); 10];
        assert!(check(&[], &point, &[]).is_err());
        assert!(check(&[], &point, &[challenge(0); 2]).is_err());
        assert!(check(&[0; D + 1], &point, &[challenge(0)]).is_err());
        let mut c = challenge(0);
        c[0] = 0;
        assert!(check(&[], &point, &[c]).is_err());
        c[0] = 2;
        assert!(check(&[], &point, &[c]).is_err());
        c[0] = -128;
        assert!(check(&[], &point, &[c]).is_err());
        c[0] = 1;
        c[64] = 1;
        assert!(check(&[], &point, &[c]).is_err());
    }
}

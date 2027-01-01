//! Direct quadratic partial evaluations and their degree-256 D image.
//!
//! The CPU diagnostic has the full source. It checks the scalar in
//! Eq. (59) against the opening request before returning any image.
//! It does not prove that the partials came from the committed matrix.

use super::{
    append,
    link::{equality, scale, zero},
    matrix, Result, E, F,
};
use jolt_field::Ring;
use rayon::prelude::*;

const LOW: usize = 4;
const CARRIER: usize = 256;
const RING: usize = LOW * CARRIER;
const BLOCK: usize = 2 * CARRIER;

/// Eq. (57) contracts the low two bits and the position axis. Store the
/// real and imaginary rows separately, at (2 * block + t) * 256 + j.
/// The input may stop within a four-cell group. All missing cells are zero.
pub(super) fn evaluate(width: usize, cells: &[i64], point: &[E]) -> Result<(Vec<F>, E)> {
    if !width.is_power_of_two() || width > 2048 {
        return Err("invalid p275 partial width".into());
    }
    let log = width.ilog2() as usize;
    let stride = width * RING;
    let capacity = width
        .checked_mul(stride)
        .ok_or("partial capacity overflow")?;
    if cells.len() > capacity || point.len() != 10 + 2 * log {
        return Err("point or source length disagrees with p275 partial profile".into());
    }
    let low = equality(&point[..2]);
    let weights: Vec<[E; LOW]> = equality(&point[10..10 + log])
        .into_iter()
        .map(|pos| std::array::from_fn(|k| low[k] * pos))
        .collect();
    let mut coordinates = vec![F::from_u64(0); width * BLOCK];
    coordinates
        .par_chunks_exact_mut(BLOCK)
        .zip(cells.par_chunks(stride))
        .for_each(|(dst, block)| {
            let (re, im) = dst.split_at_mut(CARRIER);
            for (ring, w) in block.chunks(RING).zip(&weights) {
                for (j, group) in ring.chunks(LOW).enumerate() {
                    for (&value, &weight) in group.iter().zip(w) {
                        if value != 0 {
                            let term = scale(weight, i128::from(value));
                            re[j] += term.coeffs[0];
                            im[j] += term.coeffs[1];
                        }
                    }
                }
            }
        });

    // Eq. (59) contracts the remaining carrier and block axes.
    let carrier = equality(&point[2..10]);
    let blocks = equality(&point[10 + log..]);
    let recovered = coordinates
        .par_chunks_exact(BLOCK)
        .zip(&blocks)
        .map(|(row, &b)| {
            let inner = carrier.iter().enumerate().fold(zero(), |v, (j, &w)| {
                v + w * E::new(row[j], row[CARRIER + j])
            });
            b * inner
        })
        .reduce(zero, |x, y| x + y);
    Ok((coordinates, recovered))
}

/// Return a single raw D image for a selected source and opening point.
/// The caller validates the live prefix length when binding the AIR.
pub(super) fn compute(cells: &[i64], point: &[E], expected: E) -> Result<Vec<u8>> {
    let width = match point.len() {
        30 => 1024,
        32 => 2048,
        _ => return Err("expected an nv30 or nv32 quadratic request".into()),
    };
    let (coordinates, actual) = evaluate(width, cells, point)?;
    if actual != expected {
        return Err("quadratic partials disagree with the requested evaluation".into());
    }
    let mut bytes = Vec::with_capacity(16 * CARRIER);
    append(&mut bytes, &matrix::carrier(width, &coordinates)?)?;
    Ok(bytes)
}

/// Tiny cross-language fixture. The wire contains all coordinate rows,
/// then D, then the recovered quadratic scalar. Every word is LE16.
pub(super) fn fixture(width: usize, cells: &[i64], point: &[E]) -> Result<Vec<u8>> {
    if !matches!(width, 1 | 2 | 4) {
        return Err("expected partial fixture width 1, 2 or 4".into());
    }
    let (coordinates, value) = evaluate(width, cells, point)?;
    let image = matrix::carrier(width, &coordinates)?;
    let mut bytes = Vec::with_capacity(16 * (width * BLOCK + CARRIER + 2));
    append(&mut bytes, &coordinates)?;
    append(&mut bytes, &image)?;
    append(&mut bytes, &value.coeffs)?;
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::super::decode;
    use super::*;
    use akita_types::{derive_public_matrix_prefix, sample_akita_setup_seed};

    fn elem(re: u64, im: u64) -> E {
        E::new(F::from_u64(re), F::from_u64(im))
    }

    fn embed(value: i64) -> E {
        let magnitude = elem(value.unsigned_abs(), 0);
        if value < 0 {
            -magnitude
        } else {
            magnitude
        }
    }

    fn basis(point: &[E], index: usize) -> E {
        let one = elem(1, 0);
        point.iter().enumerate().fold(one, |v, (bit, &x)| {
            v * if index >> bit & 1 == 0 { one - x } else { x }
        })
    }

    fn scalar(cells: &[i64], point: &[E]) -> E {
        let mut values: Vec<_> = cells.iter().copied().map(embed).collect();
        values.resize(1 << point.len(), zero());
        for &x in point {
            for i in 0..values.len() / 2 {
                let a = values[2 * i];
                values[i] = a + (values[2 * i + 1] - a) * x;
            }
            values.truncate(values.len() / 2);
        }
        values[0]
    }

    fn words(bytes: &[u8]) -> Vec<F> {
        bytes.chunks_exact(16).map(|x| decode(x).unwrap()).collect()
    }

    #[test]
    fn signed_partials_match_direct_basis_and_full_fold() {
        for (width, live) in [(1usize, 1024), (2, 2943), (4, 16384)] {
            let log = width.ilog2() as usize;
            let point: Vec<_> = (0..10 + 2 * log)
                .map(|i| elem(i as u64 + 2, i as u64 * 5 + 1))
                .collect();
            let mut cells: Vec<_> = (0..live).map(|i| (i as i64 * 811 % 991) - 495).collect();
            cells[0] = i64::MIN;
            cells[live - 1] = i64::MAX;
            let bytes = fixture(width, &cells, &point).unwrap();
            assert_eq!(bytes.len(), (BLOCK * width + CARRIER + 2) * 16);
            let out = words(&bytes);
            for b in 0..width {
                for j in 0..CARRIER {
                    let mut expected = zero();
                    for pos in 0..width {
                        for low in 0..LOW {
                            let i = (b * width + pos) * 1024 + 4 * j + low;
                            let x = cells.get(i).copied().unwrap_or(0);
                            expected = expected
                                + basis(&point[..2], low)
                                    * basis(&point[10..10 + log], pos)
                                    * embed(x);
                        }
                    }
                    assert_eq!(out[b * BLOCK + j], expected.coeffs[0]);
                    assert_eq!(out[b * BLOCK + CARRIER + j], expected.coeffs[1]);
                }
            }
            assert_eq!(&out[out.len() - 2..], &scalar(&cells, &point).coeffs);
        }
    }

    #[test]
    fn image_uses_shared_prefix_in_block_coordinate_order() {
        let width = 2;
        let j = 223;
        let mut point = [zero(); 12];
        point[0] = elem(3, 5);
        for k in 0..8 {
            point[2 + k] = elem(((j >> k) & 1) as u64, 0);
        }
        point[11] = elem(1, 0);
        let i = width * RING + 4 * j + 1;
        let mut cells = vec![0; i + 1];
        cells[i] = 1;
        let out = words(&fixture(width, &cells, &point).unwrap());
        assert_eq!(&out[out.len() - 2..], &point[0].coeffs);
        // A single nonzero partial at (b=1, j) contributes two low
        // digit planes. Multiplying by X^j negates the wrapped terms.
        let prefix = derive_public_matrix_prefix::<F>(8192 * width, &sample_akita_setup_seed());
        let p = prefix.as_field_slice();
        for r in 0..CARRIER {
            let k = (r + CARRIER - j) % CARRIER;
            let value =
                p[8 * 2 * CARRIER + k] * F::from_u64(3) + p[8 * 3 * CARRIER + k] * F::from_u64(5);
            assert_eq!(out[width * BLOCK + r], if r < j { -value } else { value });
        }
    }

    #[test]
    fn wrong_claims_and_bad_dimensions_fail_closed() {
        assert!(fixture(3, &[], &[zero(); 12]).is_err());
        assert!(fixture(1, &[0; 1025], &[zero(); 10]).is_err());
        assert!(fixture(4, &[], &[zero(); 13]).is_err());
        assert!(compute(&[], &[zero(); 14], zero()).is_err());
        assert!(compute(&[1], &[zero(); 30], zero()).is_err());
        assert!(compute(&[1], &[zero(); 32], elem(1, 1)).is_err());
        assert!(matrix::carrier(2, &[F::from_u64(0); BLOCK]).is_err());
    }
}

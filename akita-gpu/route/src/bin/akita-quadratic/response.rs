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

#[path = "../../../../p275/fold.rs"]
mod fold;
pub(super) use fold::signed_limbs;
#[cfg(test)]
use fold::WEIGHT;
use fold::{shell, verify, Shell, CARRIER, D, PLANES};
#[cfg(test)]
use jolt_field::Ring;

fn response(cells: &[i64], shells: &[Shell]) -> Result<Vec<[i64; D]>> {
    let width = shells.len();
    let mut z = vec![[0i64; D]; width * PLANES];
    fold::add_blocks(&mut z, cells, &shells[..cells.len().div_ceil(width * D)])?;
    Ok(z)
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
    paths: Option<super::successor::Paths<'_>>,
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
        .map(|paths| super::successor::build(setup, &z, &partials, &inner, paths))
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
            assert!(fold::split(&z, 2).is_err());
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

//! CPU arithmetic for the experimental unsliced, one-row p275 commitment.
//!
//! Both ring views start at the first coefficient of the same upstream
//! public prefix. Tiling partitions the sum of ring products and leaves
//! the logical digit and coefficient addresses unchanged. This module
//! makes no setup, binding, or opening claim.

use super::{append, candidate_only, Result, F, Q};
use akita_params::FlatMatrix;
use akita_pcs::AkitaError;
use akita_types::{
    derive_public_matrix_prefix, prepare_ntt_cache, sample_akita_setup_seed, NttCacheMode,
};
use jolt_field::{CanonicalEncoding, Ring};
use rayon::prelude::*;

const DA: usize = 1024;
const DB: usize = 256;
const DIGITS: usize = 8;
const LOG_BASIS: u32 = 16;
const LIMIT: usize = 2048;
const HALF: u128 = 1 << (LOG_BASIS - 1);
const GEOMETRIC: u128 = u128::MAX / (u16::MAX as u128);
const SHIFT: u128 = HALF * GEOMETRIC;
const UPPER: u128 = (HALF - 1) * GEOMETRIC;
const _: () = assert!(UPPER < Q / 2 && Q > SHIFT && UPPER + SHIFT == u128::MAX);

/// Eight consecutive two's-complement i16 words, low digit first.
/// Gadget.balanced 32768 8 picks the positive lift through UPPER.
/// The negative branch subtracts Q - SHIFT to avoid a 129-bit sum.
/// Flipping each sign bit subtracts 32768 from each unsigned digit.
#[inline]
fn balanced(x: u128) -> Option<u128> {
    if x >= Q {
        return None;
    }
    let shifted = if x <= UPPER {
        x + SHIFT
    } else {
        x - (Q - SHIFT)
    };
    Some(shifted ^ SHIFT)
}

pub(super) trait Cell: Copy + Sync {
    fn digits(self) -> Option<u128>;
}

impl Cell for i64 {
    #[inline]
    fn digits(self) -> Option<u128> {
        // The whole i64 interval lies in the chosen lift interval.
        // Even at i64::MIN the shifted integer is strictly positive.
        Some(SHIFT.wrapping_add(self as u128) ^ SHIFT)
    }
}

impl Cell for [u8; 16] {
    #[inline]
    fn digits(self) -> Option<u128> {
        balanced(u128::from_le_bytes(self))
    }
}

impl Cell for F {
    #[inline]
    fn digits(self) -> Option<u128> {
        balanced(self.to_u128_checked()?)
    }
}

/// Transpose position-major cells into digit rings. Reused scratch must
/// also be cleared at the end of any partially populated block.
pub(super) fn fill<const D: usize>(
    src: &[impl Cell],
    rhs: &mut [[i16; D]],
) -> std::result::Result<bool, AkitaError> {
    let mut nonzero = 0u128;
    for (pos, planes) in rhs.chunks_exact_mut(DIGITS).enumerate() {
        let start = (pos * D).min(src.len());
        let ring = &src[start..(start + D).min(src.len())];
        for (k, x) in ring.iter().enumerate() {
            let mut word = x
                .digits()
                .ok_or_else(|| AkitaError::InvalidInput("noncanonical p275 matrix input".into()))?;
            nonzero |= word;
            for plane in &mut *planes {
                plane[k] = word as i16;
                word >>= LOG_BASIS;
            }
        }
        if ring.len() < D {
            for plane in planes {
                plane[ring.len()..].fill(0);
            }
        }
    }
    Ok(nonzero != 0)
}

/// One row for every block. Each product uses the upstream capacity
/// checks for that exact number of columns and the full i16 range.
/// A tile has at most 2^19 public scalars and 1 MiB of RHS per worker.
pub(super) fn rows<const D: usize>(
    setup: &[F],
    positions: usize,
    blocks: usize,
    src: &[impl Cell],
) -> Result<Vec<F>> {
    let stride = positions * D;
    let live = src.len().div_ceil(stride);
    if live > blocks || setup.len() < stride * DIGITS {
        return Err("matrix dimensions disagree with source or setup".into());
    }
    let mut out = vec![F::from_u64(0); blocks * D];
    if live == 0 {
        return Ok(out);
    }
    let per_job = live.div_ceil(4 * rayon::current_num_threads());
    let tile = (1 << 19) / (DIGITS * D);
    let end = positions.min(src.len().div_ceil(D));
    for begin in (0..end).step_by(tile) {
        let width = (end - begin).min(tile) * DIGITS;
        let first = begin * DIGITS * D;
        let matrix = FlatMatrix::from_flat_data(setup[first..first + width * D].to_vec());
        let ntt = prepare_ntt_cache(
            matrix.ring_view::<D>(1, width)?,
            NttCacheMode::ExactNegacyclic {
                width,
                rhs_abs_bound: HALF as u64,
            },
        )?;
        drop(matrix);
        out[..live * D]
            .par_chunks_mut(per_job * D)
            .enumerate()
            .try_for_each(|(job, images)| -> std::result::Result<(), AkitaError> {
                let mut rhs = vec![[0i16; D]; width];
                for (local, image) in images.chunks_exact_mut(D).enumerate() {
                    let block = job * per_job + local;
                    let start = block * stride + begin * D;
                    if start >= src.len() {
                        continue;
                    }
                    let stop = (start + width / DIGITS * D).min(src.len());
                    if !fill(&src[start..stop], &mut rhs)? {
                        continue;
                    }
                    let product = ntt.mat_vec_i16::<F>(LOG_BASIS, 1, &rhs)?;
                    let [row] = product.as_slice() else {
                        return Err(AkitaError::Internal("unexpected matrix row count".into()));
                    };
                    for (a, b) in image.iter_mut().zip(row.coefficients()) {
                        *a += *b;
                    }
                }
                Ok(())
            })?;
    }
    Ok(out)
}

/// Identity gadget for an already range-checked digit vector. No eight-way
/// expansion at this layer. Each block uses the same prefix and an implicit
/// all-zero suffix. Prefix tiling keeps the public NTT caches bounded.
pub(super) fn digit_rows<const D: usize>(
    setup: &[F],
    positions: usize,
    blocks: usize,
    src: &[i16],
) -> Result<Vec<F>> {
    let stride = positions.checked_mul(D).ok_or("digit grid overflow")?;
    if D == 0
        || !(1..=4 * LIMIT * DIGITS).contains(&positions)
        || !(1..=LIMIT).contains(&blocks)
        || src.len() > blocks * stride
        || stride > setup.len()
        || D > (1 << 19)
    {
        return Err("invalid one-digit grid".into());
    }
    let mut out = vec![F::from_u64(0); blocks * D];
    let tile = (1 << 19) / D;
    for begin in (0..positions.min(src.len().div_ceil(D))).step_by(tile) {
        let width = (positions - begin).min(tile);
        let first = begin * D;
        let matrix = FlatMatrix::from_flat_data(setup[first..first + width * D].to_vec());
        let ntt = prepare_ntt_cache(
            matrix.ring_view::<D>(1, width)?,
            NttCacheMode::ExactNegacyclic {
                width,
                rhs_abs_bound: HALF as u64,
            },
        )?;
        drop(matrix);
        out.par_chunks_exact_mut(D)
            .zip(src.par_chunks(stride))
            .try_for_each_init(
                || vec![[0i16; D]; width],
                |scratch, (dst, block)| -> std::result::Result<(), AkitaError> {
                    let Some(part) = block.get(first..) else {
                        return Ok(());
                    };
                    let src = &part[..part.len().min(width * D)];
                    let rhs = if src.len() == width * D {
                        src.as_chunks::<D>().0
                    } else {
                        let flat = scratch.as_flattened_mut();
                        flat[..src.len()].copy_from_slice(src);
                        flat[src.len()..].fill(0);
                        &scratch[..]
                    };
                    let product = ntt.mat_vec_i16::<F>(LOG_BASIS, 1, rhs)?;
                    let [row] = product.as_slice() else {
                        return Err(AkitaError::Internal(
                            "unexpected one-digit row count".into(),
                        ));
                    };
                    for (a, b) in dst.iter_mut().zip(row.coefficients()) {
                        *a += *b;
                    }
                    Ok(())
                },
            )?;
    }
    Ok(out)
}

fn size(m: usize, n: usize) -> Result<usize> {
    if !(1..=LIMIT).contains(&m) || !(1..=LIMIT).contains(&n) {
        return Err("experimental p275 dimensions must each be in 1..=2048".into());
    }
    (m * n)
        .checked_mul(DA)
        .ok_or_else(|| "p275 matrix size overflow".into())
}

fn evaluate(m: usize, n: usize, src: &[impl Cell], dump: bool) -> Result<Vec<u8>> {
    candidate_only()?;
    let prefix = m.max(n) * DIGITS * DA;
    let setup = derive_public_matrix_prefix::<F>(prefix, &sample_akita_setup_seed());
    let setup = setup.as_field_slice();
    if setup.len() != prefix {
        return Err("incomplete p275 shared matrix prefix".into());
    }
    // A uses j = 8*position + digit at degree 1024. For B, contiguous
    // degree-256 positions are 4*block + subcolumn in the inner image.
    let inner = rows::<DA>(setup, m, n, src)?;
    let used = src.len().div_ceil(m * DA) * DA;
    let outer = rows::<DB>(setup, n * (DA / DB), 1, &inner[..used])?;
    let mut bytes = Vec::new();
    if dump {
        bytes.try_reserve_exact((prefix + inner.len() + DB) * 16)?;
        append(&mut bytes, setup)?;
        append(&mut bytes, &inner)?;
    }
    append(&mut bytes, &outer)?;
    Ok(bytes)
}

/// The live prefix may stop partway through a ring. All remaining cells
/// are zero, including any omitted suffix of complete blocks.
pub(super) fn commit(cells: &[i64], m: usize, n: usize) -> Result<Vec<u8>> {
    if cells.len() > size(m, n)? {
        return Err("too many cells for the p275 matrix".into());
    }
    let live = cells.iter().rposition(|&x| x != 0).map_or(0, |i| i + 1);
    evaluate(m, n, &cells[..live], false)
}

/// Full canonical input and output for cross-language arithmetic tests.
/// Layout is prefix, all inner images, outer image, each word LE16.
pub(super) fn fixture(m: usize, n: usize, src: &[u8]) -> Result<Vec<u8>> {
    let (words, tail) = src.as_chunks::<16>();
    if words.len() != size(m, n)? || !tail.is_empty() {
        return Err("expected every p275 matrix cell as a 16-byte word".into());
    }
    evaluate(m, n, words, true)
}

/// D consumes two degree-256 coordinate rows per block. Its one row
/// starts at the same public coefficient as A and B.
pub(super) fn carrier(width: usize, coordinates: &[F]) -> Result<Vec<F>> {
    candidate_only()?;
    if !(1..=LIMIT).contains(&width) || coordinates.len() != 2 * width * DB {
        return Err("invalid p275 partial coordinate shape".into());
    }
    let prefix = DIGITS * coordinates.len();
    let setup = derive_public_matrix_prefix::<F>(prefix, &sample_akita_setup_seed());
    if setup.num_field_elements() != prefix {
        return Err("incomplete p275 carrier matrix prefix".into());
    }
    rows::<DB>(setup.as_field_slice(), 2 * width, 1, coordinates)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Use extra stack for upstream fixed-size NTT tables in debug builds.
    fn with_workers(test: impl FnOnce() + Send) {
        rayon::ThreadPoolBuilder::new()
            .num_threads(2)
            .stack_size(16 << 20)
            .build()
            .unwrap()
            .install(test);
    }

    /// Independent carry algorithm. Try the nonnegative lift first.
    /// A ninth digit means that only the negative lift fits.
    fn reference_digits(x: u128) -> [i16; DIGITS] {
        let mut d = [0i16; DIGITS];
        let mut a = x;
        for k in &mut d {
            *k = a as i16;
            a = (a >> 16) + u128::from(*k < 0);
        }
        if a != 0 {
            a = Q - x;
            for k in &mut d {
                *k = (a as u16).wrapping_neg() as i16;
                a = (a >> 16) + u128::from(*k > 0);
            }
        }
        assert_eq!(a, 0);
        d
    }

    fn canonical(x: i64) -> u128 {
        if x < 0 {
            Q - u128::from(x.unsigned_abs())
        } else {
            x as u128
        }
    }

    #[test]
    fn signed_lift_endpoints_and_carries() {
        for x in [
            0,
            1,
            32767,
            32768,
            65535,
            65536,
            UPPER - 1,
            UPPER,
            UPPER + 1,
            Q / 2,
            Q / 2 + 1,
            Q - 32769,
            Q - 32768,
            Q - 1,
        ] {
            let packed = balanced(x).unwrap();
            let got: [i16; DIGITS] = std::array::from_fn(|j| (packed >> (16 * j)) as i16);
            assert_eq!(got, reference_digits(x), "x={x}");
        }
        assert_eq!(reference_digits(UPPER), [i16::MAX; DIGITS]);
        assert_eq!(reference_digits(Q / 2), [137, 0, 0, 0, 0, 0, 0, i16::MIN]);
        for x in [i64::MIN, -65536, -32769, -32768, -1, 0, 32768, i64::MAX] {
            assert_eq!(x.digits(), balanced(canonical(x)));
        }
        assert_eq!(balanced(Q), None);
        assert_eq!(balanced(u128::MAX), None);
    }

    fn schoolbook<const D: usize>(prefix: &[F], cells: &[u128]) -> Vec<F> {
        let mut out = vec![F::from_u64(0); D];
        for (index, &x) in cells.iter().enumerate() {
            if x == 0 {
                continue;
            }
            let pos = index / D;
            let offset = index % D;
            for (d, digit) in reference_digits(x).into_iter().enumerate() {
                if digit == 0 {
                    continue;
                }
                let abs = F::from_u64(u64::from(digit.unsigned_abs()));
                let signed = if digit < 0 { -abs } else { abs };
                for k in 0..D {
                    let term = prefix[(DIGITS * pos + d) * D + k] * signed;
                    if k + offset < D {
                        out[k + offset] += term;
                    } else {
                        out[k + offset - D] -= term;
                    }
                }
            }
        }
        out
    }

    #[test]
    fn two_ring_views_match_schoolbook_and_share_the_prefix() {
        with_workers(|| {
            let (m, n) = (2usize, 3usize);
            let mut src = vec![0u128; m * n * DA];
            src[0] = UPPER;
            src[DA - 1] = UPPER + 1;
            src[DA + 1] = Q / 2;
            src[2 * DA + DB] = Q - 32769;
            src[4 * DA] = Q / 2 + 1;
            src[6 * DA - 1] = Q - 1;
            let input: Vec<_> = src.iter().flat_map(|x| x.to_le_bytes()).collect();
            let got = fixture(m, n, &input).unwrap();
            let prefix = derive_public_matrix_prefix::<F>(n * 8192, &sample_akita_setup_seed());
            let p = prefix.as_field_slice();
            let mut expected = Vec::new();
            append(&mut expected, p).unwrap();
            let mut inner = Vec::new();
            for block in src.chunks_exact(m * DA) {
                let row = schoolbook::<DA>(p, block);
                append(&mut expected, &row).unwrap();
                inner.extend(row.iter().map(|x| x.to_u128_checked().unwrap()));
            }
            append(&mut expected, &schoolbook::<DB>(p, &inner)).unwrap();
            assert_eq!(got.len(), 16 * (n * 8192 + n * DA + DB));
            assert_eq!(got, expected);
        });
    }

    #[test]
    fn centered_prefix_and_partial_ring_match_full_words() {
        with_workers(|| {
            let mut cells = vec![0i64; 2 * DA + 3];
            cells[0] = i64::MIN;
            cells[DA + 7] = -32769;
            cells[2 * DA + 2] = i64::MAX;
            let short = commit(&cells, 2, 3).unwrap();
            assert_eq!(short.len(), 4096);
            cells.resize(6 * DA, 0);
            let full: Vec<_> = cells
                .iter()
                .flat_map(|&x| canonical(x).to_le_bytes())
                .collect();
            let dump = fixture(2, 3, &full).unwrap();
            assert_eq!(short, &dump[dump.len() - 4096..]);
            assert_eq!(commit(&cells, 2, 3).unwrap(), short);
            assert_eq!(commit(&[], 1, 1).unwrap(), vec![0; 4096]);
        });
    }

    #[test]
    fn tile_boundary_right_shift_and_reused_scratch() {
        let mut rhs = vec![[1i16; DA]; 2 * DIGITS];
        assert!(fill(&[-1i64], &mut rhs).unwrap());
        assert_eq!(rhs[0][0], -1);
        assert!(rhs.as_flattened()[1..].iter().all(|&d| d == 0));
        with_workers(|| {
            let m = 65;
            let prefix = derive_public_matrix_prefix::<F>(m * 8192, &sample_akita_setup_seed());
            let p = prefix.as_field_slice();
            let mut cells = vec![0i64; 64 * DA + 1];
            cells[DA - 1] = 1;
            cells[64 * DA] = -1;
            let row = rows::<DA>(p, m, 1, &cells).unwrap();
            let words: Vec<_> = cells.iter().copied().map(canonical).collect();
            assert_eq!(row, schoolbook::<DA>(p, &words));
        });
    }

    #[test]
    fn rejects_invalid_geometry_length_and_last_word() {
        assert!(commit(&[], 0, 1).is_err());
        assert!(commit(&[], 1, LIMIT + 1).is_err());
        assert!(commit(&[0; DA + 1], 1, 1).is_err());
        let mut bytes = vec![0; DA * 16];
        assert!(fixture(1, 1, &bytes[1..]).is_err());
        bytes[(DA - 1) * 16..].copy_from_slice(&Q.to_le_bytes());
        with_workers(|| assert!(fixture(1, 1, &bytes).is_err()));
        bytes.push(0);
        assert!(fixture(1, 1, &bytes).is_err());
    }
}

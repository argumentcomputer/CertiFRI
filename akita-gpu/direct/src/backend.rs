//! CPU commitment and first partial image for full-width base cells.
//! Source access is bounded by blocks. The producer can replay a
//! native column iterator without materializing the zero suffix.
use super::{
    append, candidate_only, compress, matrix, Image, Input, OpeningRequestV1, Result, E, F,
};
use akita_types::{derive_public_matrix_prefix, sample_akita_setup_seed};
use jolt_field::{CanonicalEncoding, Ring};
use rayon::prelude::*;

const D: usize = 1024;
const CARRIER: usize = 256;
const BATCH: usize = 32;

fn zero() -> E {
    E::new(F::from_u64(0), F::from_u64(0))
}
fn one() -> E {
    E::new(F::from_u64(1), F::from_u64(0))
}

pub(crate) fn equality(xs: &[E]) -> Vec<E> {
    let mut out = Vec::with_capacity(1 << xs.len());
    out.push(one());
    for &x in xs {
        let n = out.len();
        for i in 0..n {
            let hi = out[i] * x;
            out[i] -= hi;
            out.push(hi);
        }
    }
    out
}

pub(crate) fn batches<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    mut words: I,
    mut visit: impl FnMut(usize, usize, &[F]) -> Result<()>,
) -> Result<()> {
    x.prefix()?;
    if words.len() != x.live {
        return Err("column count differs from the selected prefix".into());
    }
    let stride = D * x.profile.width();
    let mut buf = Vec::with_capacity((stride * BATCH).min(x.live));
    let mut consumed = 0;
    while consumed < x.live {
        let count = (stride * BATCH).min(x.live - consumed);
        buf.clear();
        for _ in 0..count {
            let word = words.next().ok_or("short column stream")?;
            buf.push(F::from_u128_checked(word).ok_or("noncanonical p275 column")?);
        }
        visit(consumed / stride, count.div_ceil(stride), &buf)?;
        consumed += count;
    }
    if words.next().is_some() {
        return Err("trailing column".into());
    }
    Ok(())
}

pub(crate) fn image(row: &[F]) -> Result<Image> {
    let mut raw = Vec::with_capacity(4096);
    append(&mut raw, row)?;
    compress::compress(&raw)?
        .try_into()
        .map_err(|_| "invalid image width".into())
}

pub(crate) fn with_setup<T>(x: &Input, f: impl FnOnce(&[F]) -> Result<T>) -> Result<T> {
    x.prefix()?;
    candidate_only()?;
    let count = x.profile.width() * 8 * D;
    let setup = derive_public_matrix_prefix::<F>(count, &sample_akita_setup_seed());
    if setup.num_field_elements() != count {
        return Err("incomplete shared setup".into());
    }
    f(setup.as_field_slice())
}

pub(crate) fn images<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    setup: &[F],
    words: I,
) -> Result<Vec<F>> {
    let w = x.profile.width();
    let mut out = vec![F::from_u64(0); w * D];
    batches(x, words, |first, blocks, cells| {
        let values = matrix::rows::<D>(setup, w, blocks, cells)?;
        out[first * D..(first + blocks) * D].copy_from_slice(&values);
        Ok(())
    })?;
    Ok(out)
}

pub(crate) fn outer(x: &Input, setup: &[F], inner: &[F]) -> Result<Image> {
    let w = x.profile.width();
    if inner.len() != w * D {
        return Err("inner image count".into());
    }
    image(&matrix::rows::<CARRIER>(setup, 4 * w, 1, inner)?)
}

/// Invoke before the front end draws its first arithmetic challenge.
pub fn commit<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    words: I,
) -> Result<(Image, super::Digest)> {
    with_setup(x, |setup| {
        let inner = images(x, setup, words)?;
        let cm = outer(x, setup, &inner)?;
        let digest = x.root(&cm)?;
        Ok((cm, digest))
    })
}

pub(crate) fn partials<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    point: &[E],
    words: I,
    mut visit: impl FnMut(usize, usize, &[F]) -> Result<()>,
) -> Result<(Vec<F>, E)> {
    if point.len() != x.profile.nv() {
        return Err("wrong direct point length".into());
    }
    let width = x.profile.width();
    let stride = width * D;
    let log = width.ilog2() as usize;
    let low = equality(&point[..2]);
    let pos = equality(&point[10..10 + log]);
    let coeff: Vec<[E; 4]> = pos
        .iter()
        .map(|&v| std::array::from_fn(|i| v * low[i]))
        .collect();
    let mut coords = vec![F::from_u64(0); 2 * width * CARRIER];
    batches(x, words, |first, blocks, cells| {
        visit(first, blocks, cells)?;
        coords[2 * first * CARRIER..2 * (first + blocks) * CARRIER]
            .par_chunks_exact_mut(2 * CARRIER)
            .zip(cells.par_chunks(stride))
            .for_each(|(dst, block)| {
                let (re, im) = dst.split_at_mut(CARRIER);
                for (row, w) in block.chunks(D).zip(&coeff) {
                    for (j, group) in row.chunks(4).enumerate() {
                        for (&v, &weight) in group.iter().zip(w) {
                            re[j] += weight.coeffs[0] * v;
                            im[j] += weight.coeffs[1] * v;
                        }
                    }
                }
            });
        Ok(())
    })?;
    let carrier = equality(&point[2..10]);
    let high = equality(&point[10 + log..]);
    let value = coords
        .par_chunks_exact(2 * CARRIER)
        .zip(&high)
        .map(|(row, &w)| {
            w * carrier.iter().enumerate().fold(zero(), |v, (j, &p)| {
                v + p * E::new(row[j], row[CARRIER + j])
            })
        })
        .reduce(zero, |a, b| a + b);
    Ok((coords, value))
}

/// Producer evaluation in p275². No narrowing to i64 or stock fp128.
pub fn evaluate<I: ExactSizeIterator<Item = u128>>(x: &Input, point: &[E], words: I) -> Result<E> {
    Ok(partials(x, point, words, |_, _, _| Ok(()))?.1)
}

/// Recompute the opening value and both public images using the supplied
/// columns. The result is an input to folding, not a standalone proof.
pub fn prepare_opening<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    words: I,
) -> Result<(Image, super::Digest)> {
    x.check(cm, q)?;
    with_setup(x, |setup| {
        // Both images see the exact same batches, including for stateful iterators.
        let w = x.profile.width();
        let mut inner = vec![F::from_u64(0); w * D];
        let (coords, y) = partials(x, &q.point, words, |first, blocks, cells| {
            inner[first * D..(first + blocks) * D]
                .copy_from_slice(&matrix::rows::<D>(setup, w, blocks, cells)?);
            Ok(())
        })?;
        if y != q.value {
            return Err("MLE value mismatch".into());
        }
        if &outer(x, setup, &inner)? != cm {
            return Err("wrong column commitment".into());
        }
        let op = image(&matrix::rows::<CARRIER>(
            setup,
            2 * x.profile.width(),
            1,
            &coords,
        )?)?;
        Ok((op, q.fold_seed(x, &op)?))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Profile, Q};

    pub(super) fn instance(a: Profile, n: usize) -> Input {
        Input {
            profile: a,
            live: n,
            arithmetic_size: 28672,
            statement: [1; 64],
            vk_auth: [2; 64],
            claim: [3; 64],
            context: vec![9; 36],
        }
    }

    #[test]
    fn crosses_low_and_block_axes_with_canonical_full_width_values() {
        for a in [Profile::A26, Profile::A27, Profile::C30] {
            let n = a.width() * 1024 + 3;
            let mut words = vec![0u128; n];
            let point: Vec<_> = (0..a.nv())
                .map(|i| E::new(F::from_u64(i as u64 + 3), F::from_u64(7)))
                .collect();
            let mut v = zero();
            for (i, z) in [
                (0, 1),
                (3, Q - 1),
                (1023, 1 << 123),
                (1024, Q / 2),
                (n - 1, Q - 2),
            ] {
                words[i] = z;
                let basis = point.iter().enumerate().fold(one(), |acc, (j, &x)| {
                    acc * if i >> j & 1 == 1 { x } else { one() - x }
                });
                let f = F::from_u128_checked(z).unwrap();
                v += basis * E::new(f, F::from_u64(0));
            }
            let input = instance(a, n);
            assert_eq!(evaluate(&input, &point, words.iter().copied()).unwrap(), v);
            words[n - 1] = Q;
            assert!(evaluate(&input, &point, words.iter().copied()).is_err());
            assert!(evaluate(&input, &point, words[..n - 1].iter().copied()).is_err());
        }
    }
}

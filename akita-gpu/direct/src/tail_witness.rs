//! CPU witness for the signed fold after the quadratic trace switch.
//! Only the previous signed digits are needed. The outgoing response
//! remains a single integer per coefficient in the private vector.
use super::{
    backend, base, compress, equality, matrix, radix, response, tail, tail::Shape, trace_line,
    zero, Image, Profile, Result, E, F, Q,
};
use rayon::prelude::*;

const D: usize = response::D;
const B: usize = response::CARRIER;
const POSITIONS: usize = 256;
const BLOCK: usize = POSITIONS * D;
const E_WORDS: usize = 2 * B * 8;
const FIRST_BITS: usize = 128 * B;
const SECOND_BITS: usize = 128 * 32;
const SUFFIX: usize = 2 * (FIRST_BITS + SECOND_BITS);
const HALF: i128 = ((Q + 1) / 2) as i128;
const SPLIT: i32 = 1 << 15;

fn valid_source(shape: Shape, v: &[i16]) -> bool {
    v.len() == shape.main + SUFFIX
        && v[..shape.main].par_iter().all(|x| (-8..=7).contains(x))
        && v[shape.main..].iter().all(|&x| matches!(x, -1 | 0))
}

fn weights(point: &[E]) -> Vec<[E; 4]> {
    let low = equality(&point[..2]);
    equality(&point[8..16])
        .into_iter()
        .map(|row| std::array::from_fn(|k| row * low[k]))
        .collect()
}

// Contract the same two low bits and eight position bits for both v
// and z. Each block stores the real plane, then the imaginary plane.
fn contract<T: Copy + Into<i128>>(src: &[T], factors: &[[E; 4]], out: &mut [F]) {
    let (real, imag) = out.split_at_mut(B);
    for (row, w) in src.chunks(D).zip(factors) {
        for (j, group) in row.chunks(4).enumerate() {
            for (&value, &weight) in group.iter().zip(w) {
                let x = value.into();
                if x != 0 {
                    let v = base(x);
                    real[j] += weight.coeffs[0] * v;
                    imag[j] += weight.coeffs[1] * v;
                }
            }
        }
    }
}

fn partials(v: &[i16], factors: &[[E; 4]]) -> Vec<F> {
    let mut e = vec![base(0); v.len().div_ceil(BLOCK) * 2 * B];
    e.par_chunks_exact_mut(2 * B)
        .zip(v.par_chunks(BLOCK))
        .for_each(|(out, block)| contract(block, factors, out));
    e
}

// Four consecutive quarters of 64 carrier coefficients correspond to
// the four 256-coefficient quarters before contracting the low bits.
fn packed_value(e: &[F], point: &[E], [low, high]: [E; 2]) -> E {
    let half_u = E::new(base(0), base(HALF));
    let quarters = [low, half_u * (low + high), high, half_u * (high - low)];
    let middle = equality(&point[2..8]);
    let carrier: [E; B] = std::array::from_fn(|j| middle[j % 64] * quarters[j / 64]);
    e.chunks_exact(2 * B)
        .zip(equality(&point[16..]))
        .fold(zero(), |acc, (row, block)| {
            let dot = carrier
                .iter()
                .enumerate()
                .fold(zero(), |sum, (j, &w)| sum + w * E::new(row[j], row[B + j]));
            acc + block * dot
        })
}

fn carried(setup: &[F], words: &[i16], first: &mut [i16], second: &mut [i16]) -> Result<Image> {
    let row = matrix::digit_rows::<B>(setup, words.len() / B, 1, words)?;
    compress::carried(setup, &row, first, second)?
        .try_into()
        .map_err(|_| "tail image width".into())
}

// Split only at the i16 NTT boundary. Signed quotient and remainder
// reconstruct exactly, even when a C response exceeds the i16 range.
fn wide_rows<const N: usize>(
    setup: &[F],
    positions: usize,
    blocks: usize,
    src: &[i32],
) -> Result<Vec<F>> {
    let mut limb: Vec<i16> = src.iter().map(|x| (x % SPLIT) as i16).collect();
    let mut out = matrix::digit_rows::<N>(setup, positions, blocks, &limb)?;
    for (hi, &x) in limb.iter_mut().zip(src) {
        *hi = i16::try_from(x / SPLIT)?;
    }
    let high = matrix::digit_rows::<N>(setup, positions, blocks, &limb)?;
    let radix = base(i128::from(SPLIT));
    for (dst, src) in out.iter_mut().zip(high) {
        *dst += src * radix;
    }
    Ok(out)
}

fn fold(
    setup: &[F],
    v: &[i16],
    factors: &[[E; 4]],
    bank: &[[i8; B]],
    t: &[F],
    e: &[F],
) -> Result<Vec<i32>> {
    let blocks = v.len().div_ceil(BLOCK);
    let (rows, rest) = v.as_chunks::<D>();
    if !rest.is_empty()
        || bank.len() != blocks
        || t.len() != blocks * D
        || e.len() != blocks * 2 * B
    {
        return Err("tail fold dimensions".into());
    }
    let shells = bank
        .iter()
        .map(response::shell)
        .collect::<Result<Vec<_>>>()?;
    // Both layouts end with 72 complete rows in the final block.
    // Absent rows contribute zero to every signed convolution.
    let mut z = vec![[0i32; D]; POSITIONS];
    z.par_iter_mut().enumerate().for_each(|(i, dst)| {
        for (block, shell) in rows.chunks(POSITIONS).zip(&shells) {
            if let Some(src) = block.get(i) {
                response::accumulate(dst, src, shell);
            }
        }
    });
    let z = z.into_flattened();
    let limit = (8 * response::WEIGHT * blocks) as u32;
    if z.iter().any(|x| x.unsigned_abs() > limit) {
        return Err("tail response height".into());
    }
    if wide_rows::<D>(setup, POSITIONS, 1, &z)? != response::folded::<D>(t, 1, &shells) {
        return Err("tail response image disagreement".into());
    }
    let mut gz = [base(0); 2 * B];
    contract(&z, factors, &mut gz);
    if response::folded::<B>(e, 2, &shells) != gz {
        return Err("tail response contraction disagreement".into());
    }
    Ok(z)
}

fn energy(words: &[i32]) -> Result<u64> {
    words
        .iter()
        .try_fold(0u64, |sum, x| {
            sum.checked_add(u64::from(x.unsigned_abs()).pow(2))
        })
        .ok_or_else(|| "tail energy overflow".into())
}

pub(crate) fn witness(
    setup: &[F],
    a: Profile,
    prev: &trace_line::Claim,
    v: &[i16],
) -> Result<(Image, Image, u64, Vec<i32>)> {
    let layout = Shape::new(a);
    if setup.len() != a.width() * 8 * D
        || prev.point.len() != layout.axes + 1
        || prev.selector == [zero(); 2]
        || !valid_source(layout, v)
    {
        return Err("invalid tail source or trace dimensions".into());
    }
    let factors = weights(&prev.point);
    let e = partials(v, &factors);
    if packed_value(&e, &prev.point, prev.selector) != prev.value {
        return Err("tail source differs from packed trace value".into());
    }
    let t = matrix::digit_rows::<D>(setup, POSITIONS, layout.blocks, v)?;
    let t_words = radix::planes(&t)?;
    let mut e_words = vec![[0i16; B]; layout.blocks * E_WORDS / B];
    matrix::fill(&e, &mut e_words)?;
    let mut bits = vec![0i16; SUFFIX];
    let (f1, rest) = bits.split_at_mut(FIRST_BITS);
    let (h1, rest) = rest.split_at_mut(FIRST_BITS);
    let (f2, h2) = rest.split_at_mut(SECOND_BITS);
    if carried(setup, &t_words, f1, f2)? != prev.cm {
        return Err("tail source commitment mismatch".into());
    }
    let op = carried(setup, e_words.as_flattened(), h1, h2)?;
    let bank = tail::challenges(prev, &op, layout.blocks)?;
    let mut u = fold(setup, v, &factors, &bank, &t, &e)?;
    u.reserve(layout.active() - BLOCK);
    u.extend(e_words.as_flattened().iter().copied().map(i32::from));
    u.extend(t_words.into_iter().map(i32::from));
    u.extend(bits.into_iter().map(i32::from));
    let norm = energy(&u)?;
    if u.len() != layout.active() || norm > layout.max_energy() {
        return Err("tail successor length or energy".into());
    }
    let inner = wide_rows::<B>(setup, POSITIONS, layout.rows, &u)?;
    let next = backend::image(&matrix::rows::<B>(setup, layout.rows, 1, &inner)?)?;
    Ok((op, next, norm, u))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::link::{one, scale};

    fn point(n: usize) -> Vec<E> {
        (0..n)
            .map(|i| E::new(base(i as i128 + 2), base(3 * i as i128 + 1)))
            .collect()
    }

    #[test]
    fn layout_and_signed_suffix() {
        for (a, len, blocks, rows, next) in [
            (Profile::A26, 11_608_064, 45, 32, 1_994_752),
            (Profile::A27, 11_608_064, 45, 32, 1_994_752),
            (Profile::C30, 17_899_520, 69, 64, 2_879_488),
        ] {
            let shape = Shape::new(a);
            assert_eq!(shape.main + SUFFIX, len);
            assert_eq!(shape.blocks, blocks);
            assert_eq!(shape.rows, rows);
            assert_eq!(shape.active(), next);
            assert_eq!(len % BLOCK, 72 * D);
            assert!(next <= rows * POSITIONS * B);
            assert!(!valid_source(shape, &[]));
        }
        let mut shape = Shape::new(Profile::A26);
        shape.main = 2;
        let mut src = vec![0; shape.main + SUFFIX];
        src[..3].copy_from_slice(&[-8, 7, -1]);
        assert!(valid_source(shape, &src));
        assert!(!valid_source(shape, &src[1..]));
        for (i, bad) in [(0, -9), (1, 8), (2, 1), (src.len() - 1, -2)] {
            let prev = src[i];
            src[i] = bad;
            assert!(!valid_source(shape, &src));
            src[i] = prev;
        }
    }

    // Evaluate each physical slot directly, independently of partials().
    fn flat_trace(v: &[i16], pt: &[E], [a, b]: [E; 2]) -> E {
        let lo = equality(&pt[..8]);
        let hi = equality(&pt[8..]);
        let c = E::new(base(0), base(HALF));
        let quarters = [a, c * (a + b), b, c * (b - a)];
        let mut flat = zero();
        for (i, &x) in v.iter().enumerate().filter(|(_, x)| **x != 0) {
            let w = hi[i / D] * lo[i % B] * quarters[i / B % 4];
            flat += scale(w, i128::from(x));
        }
        flat
    }

    #[test]
    fn trace_quarters_and_final_partial_block() {
        let pt = point(18);
        let sel = [E::new(base(3), base(5)), E::new(base(7), base(-2))];
        let mut v = vec![0; BLOCK + 72 * D];
        for i in [0, 255, 256, 327] {
            for j in [0, 1, 2, 3, 255] {
                for q in 0..4 {
                    v[i * D + q * B + j] = (i + j + q) as i16 % 16 - 8;
                }
            }
        }
        let e = partials(&v, &weights(&pt));
        assert_eq!(e.len(), 2 * 2 * B);
        assert_eq!(packed_value(&e, &pt, sel), flat_trace(&v, &pt, sel));
    }

    #[test]
    fn wide_identity_preserves_both_signs_and_padding() -> Result<()> {
        let mut s = vec![base(0); B];
        s[0] = base(1);
        let edge = 8 * response::WEIGHT as i32 * 69;
        let cases = [-edge, -32769, -32768, -32767, -1, 0, 1, 32767, 32768, edge];
        let mut v = vec![0; B + cases.len()];
        v[..cases.len()].copy_from_slice(&cases);
        v[B..].copy_from_slice(&cases);
        let row = wide_rows::<B>(&s, 1, 2, &v)?;
        assert_eq!(row.len(), 2 * B);
        for (i, &x) in row.iter().enumerate() {
            assert_eq!(x, base(i128::from(v.get(i).copied().unwrap_or(0))));
        }
        assert_eq!(energy(&[-32768, 32768, -1])?, (1 << 31) + 1);
        assert!(energy(&[i32::MIN; 4]).is_err());
        Ok(())
    }

    #[test]
    fn signed_wrap_and_missing_rows() -> Result<()> {
        let mut s = vec![base(0); BLOCK];
        s[0] = base(1);
        s[72 * D + 11] = base(-7);
        let mut v = vec![0; BLOCK + 72 * D];
        v[D - 1] = -8;
        v[72 * D + 1] = 7;
        v[BLOCK + D - 1] = -1;
        let pt = point(17);
        let factors = weights(&pt);
        let t = matrix::digit_rows::<D>(&s, POSITIONS, 2, &v)?;
        let e = partials(&v, &factors);
        let mut bank = [[0i8; B]; 2];
        bank[0][..64].fill(1);
        bank[1][..64].fill(-1);
        let z = fold(&s, &v, &factors, &bank, &t, &e)?;
        assert_eq!(z.len(), BLOCK);
        assert_eq!(z[D - 1], -7);
        assert_eq!(z[3], 7);
        assert_eq!(z[72 * D + 1], 7);
        assert_eq!(energy(&z)?, 2 * 64 * 49);
        let invalid = trace_line::Claim {
            cm: [0; 256],
            point: pt,
            selector: [one(), one()],
            value: zero(),
            session: [0; 64],
        };
        assert!(witness(&s, Profile::A26, &invalid, &v).is_err());
        Ok(())
    }

    /// Run on CPU from akita-gpu/direct with
    /// `cargo test --release --lib tail_witness::tests::synthetic_production_controls -- --ignored --exact`.
    #[test]
    #[ignore = "full A26 and C30 public matrices with synthetic signed input"]
    fn synthetic_production_controls() -> Result<()> {
        use akita_types::{derive_public_matrix_prefix, sample_akita_setup_seed};

        for a in [Profile::A26, Profile::C30] {
            let shape = Shape::new(a);
            let public =
                derive_public_matrix_prefix::<F>(a.width() * 8 * D, &sample_akita_setup_seed());
            let setup = public.as_field_slice();
            let mut v = vec![0i16; shape.main + SUFFIX];
            for (i, row) in v.chunks_exact_mut(D).enumerate() {
                if i * D < shape.main {
                    row[(31 * i + 3) % D] = (i % 16) as i16 - 8;
                    row[(43 * i + 7) % D] = (i % 15) as i16 - 7;
                } else {
                    row[7 * i % D] = -1;
                }
            }
            v[shape.main + SUFFIX - 1] = -1;

            // Recompute the old image with all its padded blocks as in fold two.
            let t = matrix::digit_rows::<D>(setup, POSITIONS, 2 * shape.rows, &v)?;
            let words = radix::planes(&t)?;
            let cm = backend::image(&matrix::digit_rows::<B>(setup, words.len() / B, 1, &words)?)?;
            let pt = point(shape.axes + 1);
            let selector = [E::new(base(3), base(7)), E::new(base(-3), base(13))];
            let mut claim = trace_line::Claim {
                cm,
                selector,
                value: flat_trace(&v, &pt, selector),
                point: pt,
                session: [23; 64],
            };
            let (op, next, norm, u) = witness(setup, a, &claim, &v)?;
            assert_eq!(u.len(), shape.active());
            assert_eq!(
                norm,
                u.iter().map(|&x| i64::from(x).pow(2) as u64).sum::<u64>()
            );
            let (main, bits) = u.split_at(u.len() - SUFFIX);
            assert!(bits.iter().all(|&x| matches!(x, -1 | 0)));
            let t_live = &main[BLOCK + E_WORDS * shape.blocks..];
            assert!(t_live.iter().zip(&words).all(|(&x, &y)| x == i32::from(y)));
            assert!(words[t_live.len()..].iter().all(|&x| x == 0));

            // The sparse fixture fits i16, so the new commitment can be
            // checked in one matrix pass without using wide_rows().
            let narrow = u
                .iter()
                .copied()
                .map(i16::try_from)
                .collect::<std::result::Result<Vec<_>, _>>()?;
            let inner = matrix::digit_rows::<B>(setup, POSITIONS, shape.rows, &narrow)?;
            assert_eq!(
                next,
                backend::image(&matrix::rows::<B>(setup, shape.rows, 1, &inner)?)?
            );

            // Independently read the partials by absolute address, then
            // apply the full eight-digit matrix path to the field words.
            let lo = equality(&claim.point[..2]);
            let pos = equality(&claim.point[8..16]);
            let mut e = vec![base(0); shape.blocks * 2 * B];
            for (i, &x) in v.iter().enumerate().filter(|(_, x)| **x != 0) {
                let offset = (i / BLOCK) * 2 * B + i / 4 % B;
                let w = scale(lo[i % 4] * pos[i / D % POSITIONS], i128::from(x));
                e[offset] += w.coeffs[0];
                e[offset + B] += w.coeffs[1];
            }
            assert_eq!(
                op,
                backend::image(&matrix::rows::<B>(setup, 2 * shape.blocks, 1, &e)?)?
            );

            claim.value += one();
            assert!(witness(setup, a, &claim, &v).is_err());
            claim.value -= one();
            claim.cm[0] ^= 1;
            assert!(witness(setup, a, &claim, &v).is_err());
        }
        Ok(())
    }
}

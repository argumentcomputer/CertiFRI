//! Second fold for the identity-gadget radix-16 commitment.
//! The reduction returns one smaller pending opening. No final acceptance.
use super::{
    append, backend, base, compress, decode, equality, fusion, hash, link, matrix, radix, range,
    range_sum, reduction, response, signed, zero, Image, Input, OpeningRequestV1, Result, E, F,
};
use rayon::prelude::*;
use reduction::Pending;
const D: usize = 1024;
const B: usize = 256;
const M: usize = 1024;
const LIMBS: usize = 5;
const TAIL: usize = 73728;

fn draw(prev: &[u8], op: &Image, n: usize) -> Result<Vec<[i8; B]>> {
    for x in op.chunks_exact(16) {
        decode(x)?;
    }
    let seed = hash(b"IX.Akita.PFold02", &[prev, op, &1u32.to_le_bytes()]);
    (0..n)
        .map(|i| {
            signed::decode(&hash(
                b"IX.Akita.PLane02",
                &[&seed, &(i as u64).to_le_bytes()],
            ))
        })
        .collect()
}

// All five signed digits together cover every honest response through
// the C geometry. A single full coefficient contributes at most 8*64.
fn split(mut x: i32, n: usize) -> Result<[i16; LIMBS]> {
    if x.unsigned_abs() as usize > 8 * 64 * n {
        return Err("second fold response height".into());
    }
    let mut out = [0; LIMBS];
    for digit in &mut out {
        *digit = (((x + 8) & 15) - 8) as i16;
        x = (x - i32::from(*digit)) >> 4;
    }
    if x != 0 {
        return Err("second response carry overflow".into());
    }
    Ok(out)
}

fn partials(u: &[i16], pt: &[E], n: usize) -> (Vec<F>, E) {
    let lo = equality(&pt[..2]);
    let pos = equality(&pt[10..20]);
    let carrier = equality(&pt[2..10]);
    let blocks = equality(&pt[20..]);
    let weights: Vec<[E; 4]> = pos
        .into_iter()
        .map(|x| std::array::from_fn(|i| x * lo[i]))
        .collect();
    let mut out = vec![base(0); n * 2 * B];
    out.par_chunks_exact_mut(2 * B)
        .zip(u.par_chunks(M * D))
        .for_each(|(dst, src)| {
            let (re, im) = dst.split_at_mut(B);
            for (row, w) in src.chunks(D).zip(&weights) {
                for (j, group) in row.chunks(4).enumerate() {
                    for (&v, &factor) in group.iter().zip(w) {
                        if v != 0 {
                            let a = base(i128::from(v));
                            re[j] += factor.coeffs[0] * a;
                            im[j] += factor.coeffs[1] * a;
                        }
                    }
                }
            }
        });
    let y = out
        .chunks_exact(2 * B)
        .zip(blocks)
        .fold(zero(), |acc, (row, b)| {
            acc + b * carrier
                .iter()
                .enumerate()
                .fold(zero(), |c, (j, &v)| c + v * E::new(row[j], row[B + j]))
        });
    (out, y)
}

fn response_digits(
    setup: &[F],
    u: &[i16],
    pt: &[E],
    bank: &[[i8; B]],
    t: &[F],
    e: &[F],
) -> Result<Vec<i16>> {
    let n = bank.len();
    let shells = bank
        .iter()
        .map(response::shell)
        .collect::<Result<Vec<_>>>()?;
    let mut z = vec![[0i32; D]; M];
    z.par_iter_mut().enumerate().for_each(|(i, row)| {
        for (b, block) in u.chunks(M * D).enumerate() {
            let start = i * D;
            if start >= block.len() {
                continue;
            }
            let mut src = [0i16; D];
            let len = D.min(block.len() - start);
            src[..len].copy_from_slice(&block[start..start + len]);
            response::accumulate(row, &src, &shells[b]);
        }
    });
    let mut packed = vec![0i16; LIMBS * M * D];
    for (i, row) in z.iter().enumerate() {
        for (k, &v) in row.iter().enumerate() {
            for (d, x) in split(v, n)?.into_iter().enumerate() {
                packed[(LIMBS * i + d) * D + k] = x;
            }
        }
    }
    // Matrix input is limb-major, outgoing carry is position-major.
    let mut planes = vec![0i16; packed.len()];
    for i in 0..M {
        for d in 0..LIMBS {
            let src = (i * LIMBS + d) * D;
            let dst = (d * M + i) * D;
            planes[dst..dst + D].copy_from_slice(&packed[src..src + D]);
        }
    }
    let limbs = matrix::digit_rows::<D>(setup, M, LIMBS, &planes)?;
    for (k, rhs) in response::folded::<D>(t, 1, &shells).into_iter().enumerate() {
        let lhs = (0..LIMBS)
            .rev()
            .fold(base(0), |sum, j| sum * base(16) + limbs[j * D + k]);
        if lhs != rhs {
            return Err("second A image disagreement".into());
        }
    }
    let ep = response::folded::<B>(e, 2, &shells);
    let pos = equality(&pt[10..20]);
    let low = equality(&pt[..2]);
    let mut gz = [zero(); B];
    for (row, factor) in z.iter().zip(pos) {
        for (k, &v) in row.iter().enumerate() {
            let w = factor * low[k % 4];
            let x = base(i128::from(v));
            gz[k / 4] += E::new(w.coeffs[0] * x, w.coeffs[1] * x);
        }
    }
    for (j, v) in gz.iter().enumerate() {
        if *v != E::new(ep[j], ep[B + j]) {
            return Err("second contraction disagreement".into());
        }
    }
    Ok(packed)
}

fn carried(setup: &[F], digits: &[i16], first: &mut [i16], second: &mut [i16]) -> Result<Image> {
    let raw = matrix::digit_rows::<B>(setup, digits.len() / B, 1, digits)?;
    compress::carried(setup, &raw, first, second)?
        .try_into()
        .map_err(|_| "image width".into())
}

pub(crate) fn witness(
    x: &Input,
    previous: &Pending,
    u: &[i16],
) -> Result<(Image, Image, Vec<i16>)> {
    let layout = range::geometry(previous.point.len(), range::SECOND)?;
    let n = layout.blocks;
    let len = 4 * 36864 * x.profile.width();
    if n != x.profile.width() / 4
        || u.len() != len + TAIL
        || !u[..len].iter().all(|v| (-8..=7).contains(v))
        || !u[len..].iter().all(|&v| v == 0 || v == -1)
    {
        return Err("bad second source".into());
    }
    backend::with_setup(x, |setup| {
        let t = matrix::digit_rows::<D>(setup, M, n, u)?;
        let (e, y) = partials(u, &previous.point, n);
        if y != previous.value {
            return Err("pending value differs from successor MLE".into());
        }
        let t_words = radix::planes(&t)?;
        let e_words = radix::planes(&e)?;
        let mut bits = vec![0i16; TAIL];
        let (f1, more) = bits.split_at_mut(32768);
        let (h1, more) = more.split_at_mut(32768);
        let (f2, h2) = more.split_at_mut(4096);
        if carried(setup, &t_words, f1, f2)? != previous.commitment {
            return Err("pending commitment mismatch".into());
        }
        let op = carried(setup, &e_words, h1, h2)?;
        let bank = draw(&previous.bytes()?, &op, n)?;
        let mut next = response_digits(setup, u, &previous.point, &bank, &t, &e)?;
        next.extend(e_words);
        next.extend(t_words);
        next.extend(bits);
        if next.len() != 4 * layout.main + TAIL {
            return Err("second successor length".into());
        }
        let inner = matrix::digit_rows::<D>(setup, 256, 1 << (layout.n + 2 - 18), &next)?;
        let digits = radix::planes(&inner)?;
        let cm = backend::image(&matrix::digit_rows::<B>(
            setup,
            digits.len() / B,
            1,
            &digits,
        )?)?;
        eprintln!(
            "second fold A and carrier matched, n={n} active={} next_axes={}",
            next.len(),
            layout.n + 2
        );
        Ok((op, cm, next))
    })
}

pub fn size(x: &Input) -> usize {
    let n = x.profile.width().ilog2() as usize + 13;
    256 + (264 + 4 * n) + (328 + 392 * n) + (36 + 68 * (n + 2))
}

fn reduce(
    x: &Input,
    prev: &Pending,
    op: &Image,
    producer: Option<(&Image, &[i16])>,
    proof: Option<&[u8]>,
) -> Result<(Vec<u8>, Pending)> {
    let nv = prev.point.len();
    let shape = range::geometry(nv, range::SECOND)?;
    let n = shape.n;
    if proof.is_some() == producer.is_some()
        || proof.is_some_and(|b| b.len() != size(x))
        || shape.blocks != x.profile.width() / 4
    {
        return Err("invalid second proof shape".into());
    }
    let raw = prev.bytes()?;
    let bank = draw(&raw, op, shape.blocks)?;
    let packet: [&[u8]; 4] = [range::SECOND, &prev.commitment, &raw, op];
    let i = 256 + 264 + 4 * n;
    let j = i + 328 + 392 * n;
    let header = match producer {
        Some((cm, _)) => range::generate(nv, packet, cm)?,
        None => proof.ok_or("missing header")?[256..i].to_vec(),
    };
    let point = range::replay(nv, packet, &header)?;
    let sc = match producer {
        Some((_, u)) => range_sum::prove(nv, packet, &header, &point, u)?,
        None => proof.ok_or("missing sum")?[i..j].to_vec(),
    };
    let pending = range_sum::replay(nv, packet, &header, &point, &sc)?;
    let mut fields = Vec::new();
    for p in &prev.point {
        append(&mut fields, &p.coeffs)?;
    }
    fields.extend(prev.session);
    append(&mut fields, &prev.value.coeffs)?;
    let inputs = fusion::Inputs {
        nv,
        packet,
        header: &header,
        sc: &sc,
        prior_request: &fields,
        challenges: &bank,
        pending: &pending,
    };
    let prod = match producer {
        Some((_, u)) => inputs.prove(u)?,
        None => proof.ok_or("missing product")?[j..].to_vec(),
    };
    let endpoint = inputs.replay(&prod)?;
    let wire = [op.as_slice(), &header, &sc, &prod].concat();
    let mut point = endpoint
        .chunks_exact(32)
        .map(link::pair)
        .collect::<Result<Vec<_>>>()?;
    let value = point.pop().ok_or("missing value")?;
    if point.len() != n + 2 || wire.len() != size(x) {
        return Err("second endpoint shape".into());
    }
    let session = hash(
        b"IX.Akita.PNext02",
        &[&raw, &prev.commitment, &wire, &endpoint],
    );
    Ok((
        wire,
        Pending {
            commitment: header[8..264].try_into()?,
            point,
            value,
            session,
        },
    ))
}

pub fn prove<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    first: &[u8],
    words: I,
) -> Result<Vec<u8>> {
    check_budget(x)?;
    let prev = reduction::replay(x, cm, q, first)?;
    let op = first[..256].try_into()?;
    let lanes = reduction::challenges(x, q, &op)?;
    let (_, u) = reduction::witness(x, cm, q, &op, &lanes, words)?;
    extend(x, &prev, &u)
}

fn check_budget(x: &Input) -> Result<()> {
    x.prefix()?;
    if x.arithmetic_size + x.profile.heights() + 256 + reduction::size(x.profile) + size(x)
        >= 100000
    {
        return Err("two-fold prefix exceeds byte cap".into());
    }
    Ok(())
}

pub(crate) fn extend_retained(
    x: &Input,
    prev: &Pending,
    u: &[i16],
) -> Result<(Vec<u8>, Pending, Vec<i16>)> {
    let (op, cm2, next) = witness(x, prev, u)?;
    let (wire, out) = reduce(x, prev, &op, Some((&cm2, &next)), None)?;
    Ok((wire, out, next))
}

fn extend(x: &Input, prev: &Pending, u: &[i16]) -> Result<Vec<u8>> {
    Ok(extend_retained(x, prev, u)?.0)
}

/// Producer entry after F and H. Reuse the first reduction's private vector
/// without serializing it or requiring a second pass over the source columns.
pub fn prove_both<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    op: &Image,
    words: I,
) -> Result<(Vec<u8>, Vec<u8>)> {
    check_budget(x)?;
    let (first, u) = reduction::prove_retained(x, cm, q, op, words)?;
    let prev = reduction::replay(x, cm, q, &first)?;
    let second = extend(x, &prev, &u)?;
    Ok((first, second))
}

/// Only the arithmetic callback supplies the opening request at this boundary.
pub fn derive_and_replay(
    x: &Input,
    cm: &Image,
    arithmetic: &[u8],
    first: &[u8],
    second: &[u8],
    front: impl FnOnce(&Input, &[u8], &super::Digest) -> Result<OpeningRequestV1>,
) -> Result<Pending> {
    let q = x.derive(cm, arithmetic, front)?;
    replay(x, cm, &q, first, second)
}

/// Recompute both reductions, with no private inputs or serialized pending claim.
pub fn replay(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    first: &[u8],
    second: &[u8],
) -> Result<Pending> {
    check_budget(x)?;
    if second.len() != size(x) || first.len() != reduction::size(x.profile) {
        return Err("second reduction length or cap".into());
    }
    let prev = reduction::replay(x, cm, q, first)?;
    Ok(reduce(x, &prev, second[..256].try_into()?, None, Some(second))?.1)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signed_response_through_c_height() {
        for n in [128usize, 256] {
            let limit = n as i32 * 8 * 64;
            for v in -limit..=limit {
                let d = split(v, n).unwrap();
                assert!(d.iter().all(|x| (-8..=7).contains(x)));
                assert_eq!(d.iter().rev().fold(0i32, |s, &x| 16 * s + i32::from(x)), v);
            }
            for v in [limit + 1, -limit - 1] {
                assert!(split(v, n).is_err());
            }
        }
    }

    #[test]
    fn domains_distinguish_equal_nv() {
        let first = range::geometry(28, b"IX.Akita.Dir1601").unwrap();
        let next = range::geometry(28, range::SECOND).unwrap();
        assert_eq!((first.n, first.blocks), (25, 512));
        assert_eq!((next.n, next.blocks), (23, 256));
    }
}

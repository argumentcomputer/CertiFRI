//! Single-message transition from the two-fold public endpoint to a
//! quadratic trace claim. Neither endpoint by itself authorizes a child.
use super::{
    append,
    backend::equality,
    base, hash,
    link::{challenge, grind, lift, one, pair, scale, zero},
    reduction::{self, Pending},
    second, Digest, Image, Input, OpeningRequestV1, Profile, Result, E, Q,
};
use rayon::prelude::*;

const DOMAIN: &[u8; 16] = b"IX.Akita.PLine01";
const HALF: i128 = ((Q + 1) / 2) as i128;

#[derive(Debug, PartialEq, Eq)]
#[must_use = "the trace evaluation still needs authentication"]
pub struct Claim {
    pub cm: Image,
    pub point: Vec<E>,
    pub selector: [E; 2],
    pub value: E,
    pub session: Digest,
}

impl Claim {
    pub fn bytes(&self) -> Result<Vec<u8>> {
        let mut raw = self.cm.to_vec();
        for x in self
            .point
            .iter()
            .chain(self.selector.iter())
            .chain([&self.value])
        {
            append(&mut raw, &x.coeffs)?;
        }
        raw.extend(self.session);
        Ok(raw)
    }
}

pub fn size(a: Profile) -> usize {
    32 * (a.width().ilog2() as usize + 14) + 4
}
fn conj(z: E) -> E {
    E::new(z.coeffs[0], -z.coeffs[1])
}
fn affine(x: E, y: E, t: E) -> E {
    x + (y - x) * t
}

fn at(prev: &Pending, t: E) -> (Vec<E>, [E; 2]) {
    let x = prev.point[8];
    let y = prev.point[9];
    let c = [
        (one() - x) * (one() - y),
        x * (one() - y),
        (one() - x) * y,
        x * y,
    ];
    let k = E::new(base(0), base(HALF));
    let d = [k * (c[1] - c[3]), k * (c[1] + c[3])];
    let weights = std::array::from_fn(|i| {
        affine(
            scale(c[2 * i] + d[i], HALF),
            conj(scale(c[2 * i] - d[i], HALF)),
            t,
        )
    });
    let rest = prev.point[..8]
        .iter()
        .chain(&prev.point[10..])
        .map(|&v| affine(v, conj(v), t))
        .collect();
    (rest, weights)
}

fn horner(coef: &[E], x: E) -> E {
    coef.iter().rev().fold(zero(), |a, &v| v + x * a)
}

pub(crate) fn open(a: Profile, prev: &Pending, wire: &[u8]) -> Result<Claim> {
    if wire.len() != size(a) || prev.point.len() != a.width().ilog2() as usize + 15 {
        return Err("line dimensions".into());
    }
    let r = hash(DOMAIN, &[&prev.bytes()?, wire]);
    let t = challenge(&r, true).ok_or("line draw rejected")?;
    let mut coeffs = wire[..wire.len() - 4].chunks_exact(32).map(pair);
    let c0 = coeffs.next().ok_or("line constant")??;
    let high = coeffs.collect::<Result<Vec<_>>>()?;
    let c1 = conj(prev.value - c0) - c0 - horner(&high, one());
    let (point, selector) = at(prev, t);
    if selector == [zero(); 2] {
        return Err("zero selector".into());
    }
    Ok(Claim {
        cm: prev.commitment,
        point,
        selector,
        value: c0 + t * (c1 + t * horner(&high, t)),
        session: r,
    })
}

// Decode the actual four coefficient quarters. Use a 16-entry table for
// the signed nibble alphabet. Padding contributes zero over the full cube.
fn evaluate(src: &[i16], pt: &[E], w: [E; 2]) -> E {
    let hi = equality(&pt[8..]);
    let lo = equality(&pt[..8]);
    let k = E::new(base(0), base(HALF));
    let ps = [w[0], k * (w[0] + w[1]), w[1], k * (w[1] - w[0])];
    let table: Vec<[E; 16]> = (0..1024)
        .map(|j| {
            let a = lo[j % 256] * ps[j / 256];
            std::array::from_fn(|i| scale(a, i as i128 - 8))
        })
        .collect();
    src.par_chunks(1024)
        .enumerate()
        .map(|(i, b)| {
            let dot = b
                .iter()
                .zip(&table)
                .fold(zero(), |s, (&x, m)| s + m[(x + 8) as usize]);
            hi[i] * dot
        })
        .reduce(zero, |a, b| a + b)
}

// Differences at consecutive integer nodes, then Newton to monomials.
fn interpolate(mut ys: Vec<E>) -> Vec<E> {
    let n = ys.len() - 1;
    for i in 1..=n {
        let mut b = base(i as i128);
        let mut inv = base(1);
        let mut e = Q - 2;
        while e != 0 {
            if e & 1 == 1 {
                inv *= b;
            }
            b *= b;
            e >>= 1;
        }
        let inv = E::new(inv, base(0));
        for j in (i..=n).rev() {
            ys[j] = (ys[j] - ys[j - 1]) * inv;
        }
    }
    for i in (0..n).rev() {
        let node = lift(i as i128);
        for j in i..n {
            ys[j] = ys[j] - node * ys[j + 1];
        }
    }
    ys
}

pub(crate) fn generate(a: Profile, prev: &Pending, src: &[i16]) -> Result<Vec<u8>> {
    let degree = (size(a) - 4) / 32;
    if prev.point.len() != degree + 1
        || src.len() > 1usize << prev.point.len()
        || !src.par_iter().all(|x| (-8..=7).contains(x))
    {
        return Err("bad digit stream".into());
    }
    let values: Vec<E> = (0..=degree)
        .map(|i| {
            let (pt, s) = at(prev, lift(i as i128));
            evaluate(src, &pt, s)
        })
        .collect();
    if values[0] + conj(values[1]) != prev.value {
        return Err("wrong input MLE".into());
    }
    let poly = interpolate(values);
    let mut wire = Vec::with_capacity(size(a));
    for &v in poly[..1].iter().chain(&poly[2..]) {
        append(&mut wire, &v.coeffs)?;
    }
    let mut state = super::framed(DOMAIN, &[&prev.bytes()?]);
    state.update(&(size(a) as u64).to_le_bytes()).update(&wire);
    let (nonce, _) = grind(&state)?;
    wire.extend(nonce.to_le_bytes());
    let claim = open(a, prev, &wire)?;
    if evaluate(src, &claim.point, claim.selector) != claim.value {
        return Err("inconsistent polynomial".into());
    }
    Ok(wire)
}

fn check_size(x: &Input) -> Result<()> {
    x.prefix()?;
    if 256
        + x.profile.heights()
        + x.arithmetic_size
        + reduction::size(x.profile)
        + second::size(x)
        + size(x.profile)
        >= 100000
    {
        return Err("trace prefix exceeds byte cap".into());
    }
    Ok(())
}

/// The caller retains only the three public segments.
pub struct Prefix {
    pub first: Vec<u8>,
    pub second: Vec<u8>,
    pub line: Vec<u8>,
}

/// Compute all three messages without exporting any intermediate vector.
pub fn prove_all<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    op: &Image,
    words: I,
) -> Result<Prefix> {
    check_size(x)?;
    let (first, u) = reduction::prove_retained(x, cm, q, op, words)?;
    let prev = reduction::replay(x, cm, q, &first)?;
    let (second, p, next) = second::extend_retained(x, &prev, &u)?;
    drop(u);
    let line = generate(x.profile, &p, &next)?;
    Ok(Prefix {
        first,
        second,
        line,
    })
}

/// Extend existing reductions with the same private column stream.
pub fn prove<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    first: &[u8],
    second_wire: &[u8],
    words: I,
) -> Result<Vec<u8>> {
    check_size(x)?;
    let prev = second::replay(x, cm, q, first, second_wire)?;
    let op = first[..256].try_into()?;
    let bank = reduction::challenges(x, q, &op)?;
    let (_, u) = reduction::witness(x, cm, q, &op, &bank, words)?;
    let p = reduction::replay(x, cm, q, first)?;
    let (h, c, next) = second::witness(x, &p, &u)?;
    if h != second_wire[..256] || c != prev.commitment {
        return Err("inconsistent commitment".into());
    }
    generate(x.profile, &prev, &next)
}

pub fn replay(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    first: &[u8],
    second_wire: &[u8],
    wire: &[u8],
) -> Result<Claim> {
    check_size(x)?;
    if wire.len() != size(x.profile) {
        return Err("line byte count".into());
    }
    let p = second::replay(x, cm, q, first, second_wire)?;
    open(x.profile, &p, wire)
}

pub fn derive_and_replay(
    x: &Input,
    cm: &Image,
    arithmetic: &[u8],
    first: &[u8],
    second_wire: &[u8],
    wire: &[u8],
    front: impl FnOnce(&Input, &[u8], &Digest) -> Result<OpeningRequestV1>,
) -> Result<Claim> {
    let q = x.derive(cm, arithmetic, front)?;
    replay(x, cm, &q, first, second_wire, wire)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_interpolation_nodes() {
        for n in [23, 24] {
            let v: Vec<_> = (0..=n)
                .map(|j| E::new(base(11 * j + 7), base(j * j - 17)))
                .collect();
            let p = interpolate(v.clone());
            for (j, y) in v.into_iter().enumerate() {
                assert_eq!(horner(&p, lift(j as i128)), y);
            }
        }
    }

    #[test]
    fn quarters_match_flat_at_nonreal_points() {
        let mut v = vec![0i16; 4096];
        let p: Vec<_> = (0..12)
            .map(|i| E::new(base(i + 2), base(3 * i - 9)))
            .collect();
        let w = equality(&p);
        for (i, d) in v.iter_mut().enumerate() {
            *d = (i % 16) as i16 - 8;
        }
        let value = v
            .iter()
            .zip(w)
            .fold(zero(), |s, (&x, a)| s + scale(a, x as i128));
        let prev = Pending {
            commitment: [0; 256],
            point: p,
            value,
            session: [0; 64],
        };
        let eval = |t| {
            let (pt, s) = at(&prev, t);
            evaluate(&v, &pt, s)
        };
        assert_eq!(eval(zero()) + conj(eval(one())), value);
    }
}

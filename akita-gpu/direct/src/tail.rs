//! First packed tail reduction over the existing trace claim.
//!
//! The byte reader recomputes both projections. Its result is a
//! pending opening under the new commitment, never an acceptance bit.
use super::{
    append, backend, decode, fusion, hash,
    link::{lift, pair, zero},
    reduction::{self, Pending},
    second, signed,
    tail_weights::Weights,
    tail_witness, trace_line,
    trace_line::Claim,
    Digest, Image, Input, OpeningRequestV1, Profile, Result, F,
};
use rayon::prelude::*;

const VERSION: &[u8; 8] = b"IxNR1603";
const HEADER: usize = 528;
const PRODUCT: &[u8; 16] = b"IX.Akita.NProd03";

#[derive(Clone, Copy)]
pub(super) struct Shape {
    pub main: usize,
    pub blocks: usize,
    pub rows: usize,
    pub axes: usize,
}

impl Shape {
    pub(super) fn new(a: Profile) -> Self {
        let main = 5 * 1024 * 1024 + 32 * 1536 * (a.width() / 4);
        Self {
            main,
            blocks: (main + 73728).div_ceil(262144),
            rows: a.width() / 16,
            axes: 12 + a.width().ilog2() as usize,
        }
    }

    pub(super) fn active(self) -> usize {
        262144 + 36864 * self.blocks + 73728
    }

    pub(super) fn max_energy(self) -> u64 {
        let b = self.blocks as u64;
        262144 * (8 * 64 * b).pow(2) + 4096 * b * (1 << 30) + 32768 * b * 64 + 73728
    }
}

pub fn size(a: Profile) -> usize {
    HEADER + 36 + 68 * Shape::new(a).axes
}

fn budget(x: &Input) -> Result<()> {
    x.prefix()?;
    let a = x.profile;
    let total = a.heights()
        + x.arithmetic_size
        + 256
        + reduction::size(a)
        + second::size(x)
        + trace_line::size(a)
        + size(a);
    if total >= 100000 {
        return Err("packed tail exceeds direct byte cap".into());
    }
    Ok(())
}

pub(super) fn challenges(prev: &Claim, op: &Image, blocks: usize) -> Result<Vec<[i8; 256]>> {
    let seed = hash(
        b"IX.Akita.PFold03",
        &[&prev.bytes()?, op, &2u32.to_le_bytes()],
    );
    (0..blocks)
        .map(|i| {
            signed::decode(&hash(
                b"IX.Akita.PLane03",
                &[&seed, &(i as u64).to_le_bytes()],
            ))
        })
        .collect()
}

struct Header {
    op: Image,
    next: Image,
    energy: u64,
}

impl Header {
    fn parse(a: Profile, wire: &[u8]) -> Result<Self> {
        if wire.len() != size(a) || &wire[..8] != VERSION {
            return Err("invalid packed tail header or length".into());
        }
        for elt in wire[8..520].chunks_exact(16) {
            decode(elt)?;
        }
        let energy = u64::from_le_bytes(wire[520..HEADER].try_into()?);
        if energy > Shape::new(a).max_energy() {
            return Err("excessive packed tail energy".into());
        }
        Ok(Self {
            op: wire[8..264].try_into()?,
            next: wire[264..520].try_into()?,
            energy,
        })
    }

    fn encode(&self) -> Vec<u8> {
        let mut raw = Vec::with_capacity(HEADER);
        raw.extend(VERSION);
        raw.extend(self.op);
        raw.extend(self.next);
        raw.extend(self.energy.to_le_bytes());
        raw
    }
}

fn product(
    setup: &[F],
    shape: Shape,
    prev: &Claim,
    header: &Header,
    private: Option<&[i32]>,
    supplied: Option<&[u8]>,
) -> Result<(Vec<u8>, Pending)> {
    let n = shape.axes;
    let len = 36 + 68 * n;
    if private.is_some() == supplied.is_some()
        || supplied.is_some_and(|v| v.len() != len)
        || private.is_some_and(|v| v.len() != shape.active())
        || prev.point.len() != n + 1
        || prev.selector == [zero(); 2]
    {
        return Err("wrong packed tail shape".into());
    }
    let previous = prev.bytes()?;
    let mut wire = header.encode();
    let mut prior = Vec::new();
    for p in [
        b"IX.Akita.Nrg1603".as_slice(),
        previous.as_slice(),
        wire.as_slice(),
        &(n as u64).to_le_bytes(),
    ] {
        prior.extend((p.len() as u64).to_le_bytes());
        prior.extend_from_slice(p);
    }
    let mut tx = fusion::State {
        tag: PRODUCT,
        prior,
        wire: Vec::with_capacity(len),
        supplied,
        alpha: zero(),
        claim: zero(),
        point: Vec::with_capacity(n),
        attempts: 0,
    };
    tx.alpha = tx.draw(None)?;
    let lanes = challenges(prev, &header.op, shape.blocks)?;
    let coeffs = Weights::new(
        shape,
        setup,
        prev,
        &header.op,
        header.energy,
        tx.alpha,
        &lanes,
    )?;
    tx.claim = coeffs.target;

    // On a Boolean corner the product is W_i U_i + beta U_i^2.
    // Implicit zero rows contribute zero to both linear tables.
    let mut table = private.map(|digits| {
        coeffs
            .linear
            .par_iter()
            .zip(digits)
            .map(|(&w, &x)| {
                let u = lift(i128::from(x));
                (w + coeffs.beta * u, u)
            })
            .collect::<Vec<_>>()
    });
    for _ in 0..n {
        let msg = match table.as_ref() {
            Some(v) => fusion::message(v, tx.claim)?,
            None => {
                let raw = tx.take(64)?;
                (pair(&raw[..32])?, pair(&raw[32..])?)
            }
        };
        let r = tx.draw(Some(msg))?;
        table = table.map(|v| fusion::fold(&v, r));
    }
    let w = coeffs.at(&tx.point);
    let y = match table.as_deref() {
        Some(&[(p, y)]) if p == w + coeffs.beta * y => y,
        Some(_) => return Err("packed tail coefficient projection".into()),
        None => pair(tx.take(32)?)?,
    };
    if tx.claim != (w + coeffs.beta * y) * y {
        return Err("packed tail endpoint mismatch".into());
    }
    append(&mut tx.wire, &y.coeffs)?;
    if tx.wire.len() != len || supplied.is_some_and(|v| v != tx.wire) {
        return Err("noncanonical packed tail body".into());
    }
    wire.extend(tx.wire);
    let mut endpoint = Vec::with_capacity(32 * (n + 1));
    for t in tx.point.iter().chain([&y]) {
        append(&mut endpoint, &t.coeffs)?;
    }
    let session = hash(b"IX.Akita.PNext03", &[&previous, &wire, &endpoint]);
    let out = Pending {
        commitment: header.next,
        point: tx.point,
        value: y,
        session,
    };
    Ok((wire, out))
}

fn extend(x: &Input, prev: &Claim, v: &[i16]) -> Result<Vec<u8>> {
    backend::with_setup(x, |s| {
        let (op, next, energy, u) = tail_witness::witness(s, x.profile, prev, v)?;
        let h = Header { op, next, energy };
        Ok(product(s, Shape::new(x.profile), prev, &h, Some(&u), None)?.0)
    })
}

/// Reuse the private second vector in memory when producing all public messages.
#[derive(Debug)]
#[must_use = "the successor evaluation still requires an opening"]
pub struct Prefix {
    pub first: Vec<u8>,
    pub second: Vec<u8>,
    pub line: Vec<u8>,
    pub tail: Vec<u8>,
}

pub fn prove_all<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    op: &Image,
    words: I,
) -> Result<Prefix> {
    budget(x)?;
    let (first, u) = reduction::prove_retained(x, cm, q, op, words)?;
    let prev = reduction::replay(x, cm, q, &first)?;
    let (second, p, v) = second::extend_retained(x, &prev, &u)?;
    drop(u);
    let line = trace_line::generate(x.profile, &p, &v)?;
    let claim = trace_line::open(x.profile, &p, &line)?;
    let tail = extend(x, &claim, &v)?;
    Ok(Prefix {
        first,
        second,
        line,
        tail,
    })
}

/// Extend an existing prefix from the producer's own column stream.
pub fn prove<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    first: &[u8],
    second_wire: &[u8],
    line: &[u8],
    words: I,
) -> Result<Vec<u8>> {
    budget(x)?;
    let claim = trace_line::replay(x, cm, q, first, second_wire, line)?;
    let op = first[..256].try_into()?;
    let lanes = reduction::challenges(x, q, &op)?;
    let (_, u) = reduction::witness(x, cm, q, &op, &lanes, words)?;
    let p = reduction::replay(x, cm, q, first)?;
    let (h, image, v) = second::witness(x, &p, &u)?;
    drop(u);
    if h != second_wire[..256] || image != claim.cm {
        return Err("wrong second witness for trace claim".into());
    }
    extend(x, &claim, &v)
}

/// Public replay, recomputing the packed claim. No private columns enter.
pub fn replay(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    first: &[u8],
    second: &[u8],
    line: &[u8],
    tail: &[u8],
) -> Result<Pending> {
    budget(x)?;
    let header = Header::parse(x.profile, tail)?;
    let prev = trace_line::replay(x, cm, q, first, second, line)?;
    backend::with_setup(x, |s| {
        Ok(product(
            s,
            Shape::new(x.profile),
            &prev,
            &header,
            None,
            Some(&tail[HEADER..]),
        )?
        .1)
    })
}

/// The caller authenticates the statement and the arithmetic checker supplies q.
pub fn derive_and_replay(
    x: &Input,
    cm: &Image,
    arithmetic: &[u8],
    prefix: &Prefix,
    front: impl FnOnce(&Input, &[u8], &Digest) -> Result<OpeningRequestV1>,
) -> Result<Pending> {
    let q = x.derive(cm, arithmetic, front)?;
    replay(
        x,
        cm,
        &q,
        &prefix.first,
        &prefix.second,
        &prefix.line,
        &prefix.tail,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn header_bounds_and_shape() -> Result<()> {
        for (a, b, n, len) in [
            (Profile::A26, 45, 21, 1992),
            (Profile::A27, 45, 21, 1992),
            (Profile::C30, 69, 22, 2060),
        ] {
            let s = Shape::new(a);
            assert_eq!((s.blocks, s.axes, size(a)), (b, n, len));
            assert!(s.active() <= 1 << n && s.active() > 1 << (n - 1));
            let cap = s.max_energy();
            let h = Header {
                op: [0; 256],
                next: [0; 256],
                energy: cap,
            };
            let mut wire = h.encode();
            wire.resize(len, 0);
            assert_eq!(Header::parse(a, &wire)?.energy, cap);
            assert!(Header::parse(a, &wire[1..]).is_err());
            wire[520..528].copy_from_slice(&(cap + 1).to_le_bytes());
            assert!(Header::parse(a, &wire).is_err());
            wire[520..528].copy_from_slice(&0u64.to_le_bytes());
            for i in (8..520).step_by(16) {
                wire[i..i + 16].fill(255);
                assert!(Header::parse(a, &wire).is_err());
                wire[i..i + 16].fill(0);
            }
            wire.push(0);
            assert!(Header::parse(a, &wire).is_err());
        }
        Ok(())
    }
}

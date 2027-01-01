//! CPU trial of the additional product protocol. The public path
//! derives weights from the verified range transcript. A successful
//! replay leaves a single private polynomial evaluation to authenticate.

use super::{
    append,
    link::{self, lift, pair, zero},
    weights::{Weights, TAIL},
    Result, E,
};
use rayon::prelude::*;
use std::time::Instant;

pub(super) const FILE: &str = "fusion16.bin";
const TAG: &[u8; 16] = b"IX.Akita.QFus016";

type Term = (E, E);

pub(super) struct Inputs<'a> {
    pub nv: usize,
    pub packet: [&'a [u8]; 4],
    pub header: &'a [u8],
    pub sc: &'a [u8],
    pub prior_request: &'a [u8],
    pub challenges: &'a [[i8; 256]],
    pub pending: &'a [u8],
}

fn encode(x: E) -> Result<Vec<u8>> {
    let mut b = Vec::with_capacity(32);
    append(&mut b, &x.coeffs)?;
    Ok(b)
}

pub(super) struct State<'a> {
    pub(super) tag: &'static [u8; 16],
    pub(super) prior: Vec<u8>,
    pub(super) wire: Vec<u8>,
    pub(super) supplied: Option<&'a [u8]>,
    pub(super) alpha: E,
    pub(super) claim: E,
    pub(super) point: Vec<E>,
    pub(super) attempts: u64,
}
impl State<'_> {
    pub(super) fn take(&self, n: usize) -> Result<&[u8]> {
        let off = self.wire.len();
        self.supplied
            .and_then(|b| b.get(off..off + n))
            .ok_or("truncated product message".into())
    }

    pub(super) fn draw(&mut self, coeff: Option<Term>) -> Result<E> {
        let alpha = encode(self.alpha)?;
        let claim = encode(self.claim)?;
        let mut coords = Vec::new();
        for x in &self.point {
            append(&mut coords, &x.coeffs)?;
        }
        let (a, b) = coeff.unwrap_or((zero(), zero()));
        let low = encode(a)?;
        let high = encode(b)?;
        let idx = (self.point.len() as u64).to_le_bytes();
        let flag = [u8::from(coeff.is_none())];
        let mut parts: Vec<&[u8]> = vec![
            &self.prior,
            &alpha,
            &claim,
            &coords,
            &low,
            &high,
            &idx,
            &flag,
        ];
        let off = if coeff.is_some() { 64 } else { 0 };
        let nonce: [u8; 4] = if self.supplied.is_some() {
            self.take(off + 4)?[off..].try_into()?
        } else {
            let (n, count) = link::range_nonce(self.tag, &parts)?;
            self.attempts += count;
            n.to_le_bytes()
        };
        parts.push(&nonce);
        let x = link::challenge(&link::hash(self.tag, &parts), true).ok_or("product draw rejected")?;
        if coeff.is_some() {
            self.wire.extend_from_slice(&low);
            self.wire.extend_from_slice(&high);
            self.point.push(x);
            self.claim = a + x * (self.claim - a - a - b + x * b);
        }
        self.wire.extend_from_slice(&nonce);
        Ok(x)
    }
}

// Compute the first two messages in four-slot groups. Materializing
// every pair before the two low bits are fixed would use over 9 GiB
// for the C layout. The suffix follows the same contiguous bit order.
fn groups<'a>(w: &'a Weights, u: &'a [i16]) -> impl IndexedParallelIterator<Item = [Term; 4]> + 'a {
    u.par_chunks_exact(4).enumerate().map(move |(i, quad)| {
        let ws = if i < w.main {
            w.group(i)
        } else {
            std::array::from_fn(|j| w.suffix(4 * (i - w.main) + j))
        };
        std::array::from_fn(|j| (ws[j], lift(quad[j] as i128)))
    })
}

fn line((a, b): Term, (c, d): Term) -> (E, E, E) {
    (a * b, (c - a) * (d - b), a * b + c * d)
}

fn interpolate((a, b): Term, (c, d): Term, r: E) -> Term {
    (a + r * (c - a), b + r * (d - b))
}

fn add((a, b, c): (E, E, E), (x, y, z): (E, E, E)) -> (E, E, E) {
    (a + x, b + y, c + z)
}

fn low_message(
    rows: impl ParallelIterator<Item = [Term; 4]>,
    first: Option<E>,
    claim: E,
) -> Result<Term> {
    let (lo, hi, total) = rows
        .map(|[a, b, c, d]| match first {
            None => add(line(a, b), line(c, d)),
            Some(r) => line(interpolate(a, b, r), interpolate(c, d, r)),
        })
        .reduce(|| (zero(), zero(), zero()), add);
    if total != claim {
        return Err("low-bit product message disagrees with target".into());
    }
    Ok((lo, hi))
}

fn low_fold([a, b, c, d]: [Term; 4], r: E, s: E) -> Term {
    interpolate(interpolate(a, b, r), interpolate(c, d, r), s)
}

pub(super) fn message(values: &[Term], claim: E) -> Result<Term> {
    let (lo, hi, sum) = values
        .par_chunks(2)
        .map(|v| {
            let (a, b) = v[0];
            let (c, d) = v.get(1).copied().unwrap_or((zero(), zero()));
            (a * b, (c - a) * (d - b), a * b + c * d)
        })
        .reduce(
            || (zero(), zero(), zero()),
            |(a, b, c), (x, y, z)| (a + x, b + y, c + z),
        );
    if sum != claim {
        return Err("weighted residual does not equal the running claim".into());
    }
    Ok((lo, hi))
}

pub(super) fn fold(values: &[Term], r: E) -> Vec<Term> {
    values
        .par_chunks(2)
        .map(|v| {
            let (a, b) = v[0];
            let (c, d) = v.get(1).copied().unwrap_or((zero(), zero()));
            (a + r * (c - a), b + r * (d - b))
        })
        .collect()
}

impl Inputs<'_> {
    fn run(&self, u: Option<&[i16]>, provided: Option<&[u8]>) -> Result<(Vec<u8>, Vec<u8>)> {
        let started = Instant::now();
        let layout = super::range::geometry(self.nv, self.packet[0])?;
        if self.challenges.len() != layout.blocks {
            return Err("wrong fold challenge count".into());
        }
        let n = layout.n + 2;
        let len = 36 + 68 * n;
        let total = self
            .packet
            .iter()
            .try_fold(len + self.header.len() + self.sc.len(), |v, s| {
                v.checked_add(s.len())
            })
            .ok_or("total packet size overflow")?;
        if total >= 100000
            || u.is_some() == provided.is_some()
            || provided.is_some_and(|b| b.len() != len)
            || u.is_some_and(|v| v.len() != 4 * layout.main + TAIL)
        {
            return Err("invalid product proof length or total".into());
        }
        let mut prior = Vec::new();
        let nv = (self.nv as u64).to_le_bytes();
        for field in self.packet.into_iter().chain([self.header, self.sc, &nv]) {
            prior.extend_from_slice(&(field.len() as u64).to_le_bytes());
            prior.extend_from_slice(field);
        }
        let mut transcript = State {
            tag: TAG,
            prior,
            wire: Vec::with_capacity(len),
            supplied: provided,
            alpha: zero(),
            claim: zero(),
            point: Vec::with_capacity(n),
            attempts: 0,
        };
        transcript.alpha = transcript.draw(None)?;
        let weights = Weights::new(
            transcript.alpha,
            self.packet[1],
            self.packet[3],
            self.prior_request,
            self.challenges,
            self.pending,
            &layout,
        )?;
        transcript.claim = weights.target;
        let mut values = if let Some(digits) = u {
            let coeffs = low_message(groups(&weights, digits), None, transcript.claim)?;
            let r = transcript.draw(Some(coeffs))?;
            let coeffs = low_message(groups(&weights, digits), Some(r), transcript.claim)?;
            let s = transcript.draw(Some(coeffs))?;
            Some(
                groups(&weights, digits)
                    .map(|g| low_fold(g, r, s))
                    .collect::<Vec<_>>(),
            )
        } else {
            None
        };
        for _ in transcript.point.len()..n {
            let coeffs = if let Some(table) = &values {
                message(table, transcript.claim)?
            } else {
                let row = transcript.take(64)?;
                (pair(&row[..32])?, pair(&row[32..])?)
            };
            let r = transcript.draw(Some(coeffs))?;
            if let Some(table) = values {
                values = Some(fold(&table, r));
            }
        }
        let weight = weights.evaluate(&transcript.point);
        let known = [encode(weights.target)?, encode(weight)?].concat();
        println!("product_public_inputs={}", link::hex_bytes(&known));
        let v = if let Some(table) = values {
            if table.len() != 1 || table[0].0 != weight {
                return Err("public weight projection failed".into());
            }
            table[0].1
        } else {
            pair(transcript.take(32)?)?
        };
        if weight * v != transcript.claim {
            return Err("product endpoint failed".into());
        }
        append(&mut transcript.wire, &v.coeffs)?;
        if transcript.wire.len() != len || provided.is_some_and(|b| b != transcript.wire) {
            return Err("inconsistent product wire".into());
        }
        let mut claim = Vec::new();
        for x in transcript.point {
            append(&mut claim, &x.coeffs)?;
        }
        append(&mut claim, &v.coeffs)?;
        println!("fusion_bytes={len} total_with_fusion={total} product_ms={:.2} work={} single_opening_pending=true claim_blake2b512={}",
            started.elapsed().as_secs_f64()*1000.0,transcript.attempts,blake2b_simd::blake2b(&claim).to_hex());
        Ok((transcript.wire, claim))
    }

    pub(super) fn prove(&self, u: &[i16]) -> Result<Vec<u8>> {
        let (proof, claim) = self.run(Some(u), None)?;
        if self.replay(&proof)? != claim {
            return Err("product replay mismatch".into());
        }
        Ok(proof)
    }

    pub(super) fn replay(&self, proof: &[u8]) -> Result<Vec<u8>> {
        Ok(self.run(None, Some(proof))?.1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn low_rounds_match_full_table() {
        let rows: [[Term; 4]; 3] = std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                (
                    lift((4 * i + j) as i128 - 7),
                    lift((5 * i + 2 * j) as i128 - 2),
                )
            })
        });
        let v = rows.as_flattened();
        let dot = |xs: &[Term]| xs.iter().fold(zero(), |c, &(a, b)| c + a * b);
        assert_eq!(
            message(v, dot(v)).unwrap(),
            low_message(rows.into_par_iter(), None, dot(v)).unwrap()
        );
        let r = E::new(link::base(14), link::base(3));
        let s = E::new(link::base(-17), link::base(8));
        let t = fold(v, r);
        assert_eq!(
            message(&t, dot(&t)).unwrap(),
            low_message(rows.into_par_iter(), Some(r), dot(&t)).unwrap()
        );
        assert_eq!(fold(&t, s), rows.map(|g| low_fold(g, r, s)));
    }

    #[test]
    fn partial_product_uses_zero_suffix() {
        let a = E::new(link::base(8), link::base(-4));
        let v = [(lift(2), lift(-1)), (lift(4), lift(5)), (a, link::one())];
        let claim = a + lift(18);
        let (x, y) = message(&v, claim).unwrap();
        assert!(message(&v, claim + link::one()).is_err());
        let r = E::new(link::base(-8), link::base(11));
        let t = fold(&v, r);
        assert_eq!(t.len(), 2);
        assert_eq!(
            t[0].0 * t[0].1 + t[1].0 * t[1].1,
            x + r * (claim - x - x - y + r * y)
        );
    }
}

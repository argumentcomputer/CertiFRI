//! Two scalar sum-checks for the radix-16 range constraint. Their
//! output is a point with five claims still requiring PCS opening.
//! The public verifier reads no private vector or oracle table.

use super::link::{equality, lift, one, zero};
use super::{append, link, Result, E};
use rayon::prelude::*;
use std::time::Instant;

pub(super) const FILE: &str = "range16-sc.bin";
const TAG: &[u8; 16] = b"IX.Akita.QSum016";
const WIDTH: usize = 5;
type Row = [E; WIDTH];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Range,
    Square,
}

impl Phase {
    fn degree(self) -> usize {
        if self == Self::Range {
            9
        } else {
            3
        }
    }
    fn code(self, round: bool) -> u64 {
        (if self == Self::Range { 0 } else { 2 }) + u64::from(round)
    }
}

fn encode(values: &[E]) -> Result<Vec<u8>> {
    let mut bytes = Vec::with_capacity(values.len() * 32);
    for v in values {
        append(&mut bytes, &v.coeffs)?;
    }
    Ok(bytes)
}

fn decode(bytes: &[u8]) -> Result<Vec<E>> {
    let (words, rest) = bytes.as_chunks::<32>();
    if !rest.is_empty() {
        return Err("incomplete range scalar".into());
    }
    words.iter().map(|b| link::pair(b)).collect()
}

fn dot(terms: &Row, weights: &Row) -> E {
    terms
        .iter()
        .zip(weights)
        .fold(zero(), |s, (&x, &a)| s + x * a)
}

fn pair(x: E) -> E {
    x * (x + one())
}

fn predicate(x: E) -> E {
    [0, 2, 6, 12, 20, 30, 42, 56]
        .into_iter()
        .fold(one(), |prod, r| prod * (x - lift(r)))
}

fn combine(phase: Phase, values: &Row, weights: &Row) -> E {
    let mapped: Row = std::array::from_fn(|j| match phase {
        Phase::Range if j == 0 => values[j],
        Phase::Range => predicate(values[j]),
        Phase::Square => pair(values[j]),
    });
    dot(&mapped, weights)
}

// The main nibbles and binary tail occupy disjoint rows of the
// original signed vector. Missing lanes and all padding are zero.
fn columns(phase: Phase, u: &[i16], main: usize) -> Vec<Row> {
    let len = main + u.len() - 4 * main;
    (0..len)
        .into_par_iter()
        .map(|i| {
            let mut r = [zero(); WIDTH];
            if i < main {
                for j in 0..4 {
                    r[1 + j] = lift(u[4 * i + j] as i128);
                }
            } else {
                r[0] = lift(u[3 * main + i] as i128);
            }
            if phase == Phase::Range {
                r.map(pair)
            } else {
                r
            }
        })
        .collect()
}

// Coefficients of the paired degree-eight polynomial on a line.
// Multiplication happens before interpolation in the second phase.
#[inline]
fn restriction(phase: Phase, j: usize, a: E, b: E) -> [E; 9] {
    let mut v = [zero(); 9];
    let d = b - a;
    if phase == Phase::Square {
        v[0] = pair(a);
        v[1] = d * (a + a + one());
        v[2] = d * d;
    } else if j == 0 {
        v[0] = a;
        v[1] = d;
    } else if a == b {
        v[0] = predicate(a);
    } else {
        v[0] = one();
        for (k, t) in [0, 2, 6, 12, 20, 30, 42, 56].into_iter().enumerate() {
            let c = a - lift(t);
            v[k + 1] = v[k] * d;
            for i in (1..=k).rev() {
                v[i] = v[i] * c + v[i - 1] * d;
            }
            v[0] *= c;
        }
    }
    v
}

fn polynomial(
    phase: Phase,
    rows: &[Row],
    weights: &Row,
    eq: E,
    tau: &[E],
    claim: E,
) -> Result<Vec<E>> {
    let n = phase.degree();
    let low = (tau.len() - 1).min(10);
    let lo = equality(&tau[1..1 + low]);
    let hi = equality(&tau[1 + low..]);
    let width = 1usize << low;
    let sums = rows
        .par_chunks(width * 2)
        .enumerate()
        .map(|(k, chunk)| {
            let mut lanes = [[zero(); 9]; 5];
            for (i, pair) in chunk.chunks(2).enumerate() {
                let a = pair[0];
                let b = pair.get(1).copied().unwrap_or([zero(); 5]);
                for j in 0..5 {
                    if a[j] == zero() && b[j] == zero() {
                        continue;
                    }
                    let vals = restriction(phase, j, a[j], b[j]);
                    for t in 0..n {
                        lanes[j][t] += lo[i] * vals[t];
                    }
                }
            }
            let mut out = [zero(); 9];
            for j in 0..5 {
                let weight = hi[k] * weights[j];
                for t in 0..n {
                    out[t] += weight * lanes[j][t];
                }
            }
            out
        })
        .reduce(|| [zero(); 9], |x, y| std::array::from_fn(|i| x[i] + y[i]));
    let a = eq * (one() - tau[0]);
    let b = eq * tau[0] - a;
    let mut p = vec![zero(); n + 1];
    for t in 0..n {
        p[t] += a * sums[t];
        p[t + 1] += b * sums[t];
    }
    if p.iter().fold(p[0], |s, &x| s + x) != claim {
        return Err("inconsistent honest range sum".into());
    }
    p.remove(1);
    Ok(p)
}

fn update(claim: E, coeffs: &[E], x: E) -> E {
    let c1 = coeffs.iter().fold(claim - coeffs[0], |s, &u| s - u);
    coeffs[0] + x * (c1 + x * coeffs[1..].iter().rev().fold(zero(), |acc, &c| c + x * acc))
}

// Halve each stripe in place before sliding the surviving prefixes
// together. This keeps the original table as the only large allocation.
fn fold_in_place(rows: &mut Vec<Row>, x: E) {
    const STRIPE: usize = 32768;
    let n = rows.len();
    rows.par_chunks_mut(STRIPE).for_each(|stripe| {
        for i in 0..stripe.len().div_ceil(2) {
            let a = stripe[2 * i];
            let b = stripe.get(2 * i + 1).copied().unwrap_or([zero(); WIDTH]);
            stripe[i] = std::array::from_fn(|j| a[j] + x * (b[j] - a[j]));
        }
    });
    for start in (STRIPE..n).step_by(STRIPE) {
        let count = (n - start).min(STRIPE).div_ceil(2);
        rows.copy_within(start..start + count, start / 2);
    }
    rows.truncate(n.div_ceil(2));
}

#[cfg(test)]
fn fold(rows: &[Row], x: E) -> Vec<Row> {
    rows.par_chunks(2)
        .map(|pair| {
            let a = pair[0];
            let b = pair.get(1).copied().unwrap_or([zero(); 5]);
            std::array::from_fn(|j| a[j] + x * (b[j] - a[j]))
        })
        .collect()
}

struct Transcript<'a> {
    nv: usize,
    packet: [&'a [u8]; 4],
    header: &'a [u8],
    proof: Vec<u8>,
    input: Option<&'a [u8]>,
    attempts: u64,
}

impl Transcript<'_> {
    fn take(&self, len: usize) -> Result<&[u8]> {
        let i = self.proof.len();
        self.input
            .and_then(|b| b.get(i..i + len))
            .ok_or("truncated range sum-check".into())
    }

    fn draw(
        &mut self,
        phase: Phase,
        tau: &[E],
        initial: &Row,
        weight: E,
        claim: E,
        point: &[E],
        coeff: &[u8],
    ) -> Result<E> {
        let code = phase.code(!coeff.is_empty()).to_le_bytes();
        let index = (point.len() as u64).to_le_bytes();
        let shape = (self.nv as u64).to_le_bytes();
        let point = encode(point)?;
        let target = encode(tau)?;
        let initial = encode(initial)?;
        let weight = encode(&[weight])?;
        let claim = encode(&[claim])?;
        let mut parts = vec![
            self.packet[0],
            self.packet[1],
            self.packet[2],
            self.packet[3],
            self.header,
            &self.proof,
            &self.header[8..264],
            &target,
            &initial,
            &weight,
            &claim,
            &point,
            coeff,
            &code,
            &index,
            &shape,
        ];
        let nonce: [u8; 4] = if self.input.is_some() {
            self.take(coeff.len() + 4)?[coeff.len()..].try_into()?
        } else {
            let (n, work) = link::range_nonce(TAG, &parts)?;
            self.attempts += work;
            n.to_le_bytes()
        };
        parts.push(&nonce);
        let draw = link::challenge(&link::hash(TAG, &parts), true)
            .ok_or("invalid sum-check work or scalar")?;
        self.proof.extend_from_slice(coeff);
        self.proof.extend_from_slice(&nonce);
        Ok(draw)
    }

    fn stage(
        &mut self,
        phase: Phase,
        tau: &[E],
        initial: Row,
        mut rows: Option<Vec<Row>>,
    ) -> Result<(Vec<E>, Row)> {
        let beta = self.draw(phase, tau, &initial, zero(), zero(), &[], &[])?;
        let weights = link::powers::<5>(beta, one());
        let mut claim = dot(&initial, &weights);
        let mut point = Vec::with_capacity(tau.len());
        let mut eq = one();
        for (i, &t) in tau.iter().enumerate() {
            let coeff = if let Some(table) = &rows {
                polynomial(phase, table, &weights, eq, &tau[i..], claim)?
            } else {
                decode(self.take(phase.degree() * 32)?)?
            };
            let x = self.draw(phase, tau, &initial, beta, claim, &point, &encode(&coeff)?)?;
            claim = update(claim, &coeff, x);
            eq *= t * x + (one() - t) * (one() - x);
            if let Some(table) = &mut rows {
                fold_in_place(table, x);
            }
            point.push(x);
        }
        let values = if let Some(table) = rows {
            let [r] = table.as_slice() else {
                return Err("bad range table height".into());
            };
            *r
        } else {
            decode(self.take(160)?)?
                .try_into()
                .map_err(|_| "expected five range claims")?
        };
        if claim != eq * combine(phase, &values, &weights) {
            return Err("range terminal equation failed".into());
        }
        self.proof.extend_from_slice(&encode(&values)?);
        Ok((point, values))
    }
}

fn run(
    nv: usize,
    packet: [&[u8]; 4],
    header: &[u8],
    point: &[u8],
    input: Option<&[u8]>,
    src: Option<&[i16]>,
) -> Result<(Vec<u8>, Vec<u8>)> {
    let (width, n) = match nv {
        28 => (512, 25),
        30 => (1024, 26),
        32 => (2048, 27),
        _ => return Err("unsupported sum-check profile".into()),
    };
    let main = 36864 * width;
    let len = 328 + 392 * n;
    if input.is_some() == src.is_some()
        || point.len() != 32 * n
        || header.len() != 264 + 4 * n
        || input.is_some_and(|p| p.len() != len)
        || src.is_some_and(|s| s.len() != 4 * main + 73728)
    {
        return Err("invalid range sum-check shape".into());
    }
    let bytes = packet
        .iter()
        .try_fold(header.len() + len, |total, section| {
            total.checked_add(section.len())
        })
        .ok_or("range length overflow")?;
    if bytes >= 100000 {
        return Err("range sum-check exceeds cap".into());
    }
    let mut transcript = Transcript {
        nv,
        packet,
        header,
        input,
        proof: Vec::with_capacity(len),
        attempts: 0,
    };
    let start = Instant::now();
    let (r, s) = transcript.stage(
        Phase::Range,
        &decode(point)?,
        [zero(); WIDTH],
        src.map(|u| columns(Phase::Range, u, main)),
    )?;
    let first = start.elapsed();
    let (out, y) = transcript.stage(
        Phase::Square,
        &r,
        s,
        src.map(|u| columns(Phase::Square, u, main)),
    )?;
    if transcript.proof.len() != len || input.is_some_and(|v| v != transcript.proof) {
        return Err("range proof did not round-trip".into());
    }
    let pending = [encode(&out)?, encode(&y)?].concat();
    println!("range_sum_bytes={len} total_with_range={bytes} opening_pending=true claims_blake2b512={} first_stage_ms={:.2} total_sc_ms={:.2} work={}",
        blake2b_simd::blake2b(&pending).to_hex(),first.as_secs_f64()*1e3,start.elapsed().as_secs_f64()*1e3,transcript.attempts);
    Ok((transcript.proof, pending))
}

pub(super) fn prove(
    nv: usize,
    packet: [&[u8]; 4],
    header: &[u8],
    point: &[u8],
    u: &[i16],
) -> Result<Vec<u8>> {
    let (proof, pending) = run(nv, packet, header, point, None, Some(u))?;
    if replay(nv, packet, header, point, &proof)? != pending {
        return Err("range proof replay mismatch".into());
    }
    Ok(proof)
}

pub(super) fn replay(
    nv: usize,
    packet: [&[u8]; 4],
    header: &[u8],
    point: &[u8],
    proof: &[u8],
) -> Result<Vec<u8>> {
    Ok(run(nv, packet, header, point, Some(proof), None)?.1)
}

#[cfg(test)]
mod tests {
    use super::super::F;
    use super::*;
    use jolt_field::Ring;
    fn val(i: usize) -> E {
        E::new(
            F::from_u64((11 * i + 7) as u64),
            F::from_u64((23 * i + 5) as u64),
        )
    }

    #[test]
    fn compaction_is_exact_over_stripe_boundaries() {
        let mut v: Vec<_> = (0..65539).map(|i| [val(i); WIDTH]).collect();
        let mut t = v.clone();
        while t.len() > 1 {
            let x = val(t.len());
            t = fold(&t, x);
            fold_in_place(&mut v, x);
            assert_eq!(t, v);
        }
    }

    #[test]
    fn individual_lines_and_sparse_fold() {
        for phase in [Phase::Range, Phase::Square] {
            let tau = [val(21), val(42), val(72)];
            let weights = link::powers(val(1), one());
            let mut rows: Vec<Row> = (0..7)
                .map(|i| std::array::from_fn(|j| val(i * 5 + j)))
                .collect();
            let eq = val(7);
            let truth = |rs: &[Row], ts: &[E], f: E| {
                rs.iter().zip(equality(ts)).fold(zero(), |sum, (r, b)| {
                    sum + f * b * combine(phase, r, &weights)
                })
            };
            let claim = truth(&rows, &tau, eq);
            let poly = polynomial(phase, &rows, &weights, eq, &tau, claim).unwrap();
            assert!(polynomial(phase, &rows, &weights, eq, &tau, claim + one()).is_err());
            for x in [zero(), one(), val(87)] {
                let new = fold(&rows, x);
                let factor = tau[0] * x + (one() - tau[0]) * (one() - x);
                assert_eq!(update(claim, &poly, x), truth(&new, &tau[1..], eq * factor));
            }
            rows.push([zero(); WIDTH]);
            assert_eq!(
                poly,
                polynomial(phase, &rows, &weights, eq, &tau, claim).unwrap()
            );
        }
    }

    #[test]
    fn boolean_product_precedes_interpolation() {
        let u = [-8, -7, 6, 7, 2, -3, 0, 1, 0, -1];
        let y = columns(Phase::Square, &u, 2);
        let s = columns(Phase::Range, &u, 2);
        assert_eq!(y[0], [zero(), lift(-8), lift(-7), lift(6), lift(7)]);
        assert_eq!(y[3], [lift(-1), zero(), zero(), zero(), zero()]);
        for (x, z) in y.iter().zip(&s) {
            assert_eq!(x.map(pair), *z);
            assert_eq!(combine(Phase::Range, z, &[one(); 5]), zero());
        }
        assert_ne!(fold(&y, val(1))[0].map(pair), fold(&s, val(1))[0]);
        assert!(predicate(pair(lift(8))) != zero());
        assert!(predicate(pair(lift(-9))) != zero());
    }

    #[test]
    fn synthetic_public_replay_and_mutations() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../CryptixTest/CertiAkita/vectors/p275_matrix_30");
        let read = |name: &str| std::fs::read(dir.join(name)).unwrap();
        let (ctx, cm, air, tail) = (
            read("context.bin"),
            read("commitment.bin"),
            read("air.bin"),
            read("tail.bin"),
        );
        let packet = [
            ctx.as_slice(),
            cm.as_slice(),
            air.as_slice(),
            tail.as_slice(),
        ];
        let header = read("range16.bin");
        let sc = read("range16-sc.bin");
        let point = super::super::range::replay(30, packet, &header).unwrap();
        let claims = replay(30, packet, &header, &point, &sc).unwrap();
        assert_eq!(
            blake2b_simd::blake2b(&claims).to_hex().as_str(),
            concat!(
                "26bbfc91cfe427d904a5688e279b1ae8524b373e05e0a6fe810d218d716a1425",
                "16b4c3bcee61a1dc7479616d042854556a3f6d176eb7c6b3f6edd68f3598a185"
            )
        );
        for i in [0, 8, 263, 264, header.len() - 1] {
            let mut changed = header.clone();
            changed[i] ^= 1;
            assert!(super::super::range::replay(30, packet, &changed).is_err());
        }
        let midpoint = 4 + 26 * (9 * 32 + 4) + 160;
        for i in [
            0,
            4,
            4 + 288,
            midpoint - 1,
            midpoint,
            midpoint + 4,
            sc.len() - 1,
        ] {
            let mut changed = sc.clone();
            changed[i] ^= 1;
            assert!(replay(30, packet, &header, &point, &changed).is_err());
        }
        let mut changed = sc.clone();
        changed[4..20].fill(255);
        assert!(replay(30, packet, &header, &point, &changed).is_err());
        assert!(replay(30, packet, &header, &point, &sc[..sc.len() - 1]).is_err());
        changed = sc.clone();
        changed.push(0);
        assert!(replay(30, packet, &header, &point, &changed).is_err());
    }
}

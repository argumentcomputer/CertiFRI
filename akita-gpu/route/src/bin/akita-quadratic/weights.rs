//! Transpose of the 1,894 affine residuals in QuadSuccessorLinearRows.
//! The compact coefficients are public. Each main digit expands into
//! four nibble slots only when folding or evaluating the public column.

use super::{
    decode,
    link::{base, equality, lift, one, pair, powers, scale, zero},
    Result, E, F,
};
use akita_types::{derive_public_matrix_prefix, sample_akita_setup_seed};
use jolt_field::Ring;
use rayon::prelude::*;

const D: usize = 1024;
const B: usize = 256;
const BITS: usize = 32768;
pub(super) const TAIL: usize = 73728;
const N: usize = 1894;
const DIRECT: usize = 608;
const IMAGE: usize = DIRECT + 1;
const CARRIER: usize = IMAGE + D;
const OPEN: usize = CARRIER + B;
const _: () = assert!(OPEN + 5 == N);

fn field(x: F) -> E {
    E::new(x, F::from_u64(0))
}

pub(super) struct EqTable {
    lo: Vec<E>,
    hi: Vec<E>,
}
impl EqTable {
    pub(super) fn new(xs: &[E]) -> Self {
        let (l, h) = xs.split_at(xs.len().min(12));
        Self {
            lo: equality(l),
            hi: equality(h),
        }
    }
    #[inline]
    pub(super) fn at(&self, i: usize) -> E {
        self.hi[i / self.lo.len()] * self.lo[i % self.lo.len()]
    }
}

// Transpose one negacyclic product against the geometric output
// weights start, start*alpha, ... . Advancing the input coefficient
// shifts the dot once and corrects the single wrapped term.
pub(super) fn transpose(dst: &mut [E], setup: &[F], alpha: E, lambda: &[E]) {
    let d = dst.len();
    assert!(d > 0 && setup.len() == d && lambda.len() == d);
    let mut s = lambda
        .iter()
        .zip(setup)
        .fold(zero(), |sum, (&w, &a)| sum + w * field(a));
    let correction = lambda[0] + lambda[d - 1] * alpha;
    dst[0] = s;
    for k in 1..d {
        s = s * alpha - correction * field(setup[d - k]);
        dst[k] = s;
    }
}

pub(super) fn path(
    main: &mut [E],
    first: &mut [E],
    second: &mut [E],
    setup: &[F],
    alpha: E,
    lambda: &[E],
    payload: &[u8],
) -> Result<E> {
    let (a, tail) = lambda.split_at(256);
    let (b, c) = tail.split_at(32);
    let binary = powers::<128>(lift(2), one());
    main.par_chunks_exact_mut(B)
        .enumerate()
        .for_each(|(i, dst)| {
            transpose(dst, &setup[B * i..B * i + B], alpha, a);
            for v in dst {
                *v = -*v;
            }
        });
    for (i, dst) in first.chunks_exact_mut(32).enumerate() {
        transpose(dst, &setup[32 * i..32 * i + 32], alpha, b);
        for (j, v) in dst.iter_mut().enumerate() {
            let k = 32 * i + j;
            *v = a[k % 256] * binary[k / 256] - *v;
        }
    }
    for (i, dst) in second.chunks_exact_mut(16).enumerate() {
        transpose(dst, &setup[16 * i..16 * i + 16], alpha, c);
        for (j, v) in dst.iter_mut().enumerate() {
            let k = 16 * i + j;
            *v += b[k % 32] * binary[k / 32];
        }
    }
    let mut target = zero();
    for (&w, v) in c.iter().zip(payload.chunks_exact(16)) {
        target += w * field(decode(v)?);
    }
    Ok(target)
}

pub(super) struct Weights {
    pub main: usize,
    pub compact: Vec<E>,
    pub target: E,
    opening: [E; 5],
    rho: EqTable,
    identity: bool,
}

impl Weights {
    pub(super) fn new(
        alpha: E,
        cm: &[u8],
        tail: &[u8],
        request: &[u8],
        challenges: &[[i8; 256]],
        pending: &[u8],
        layout: &super::range::Geometry,
    ) -> Result<Self> {
        let width = challenges.len();
        if width != layout.blocks {
            return Err("wrong projection height".into());
        }
        let (m, planes, limbs, base_planes) = if layout.identity {
            (1024, 32, 5, 1)
        } else {
            (width, 8, 3, 8)
        };
        let log = m.ilog2() as usize;
        let nv = 10 + log + width.ilog2() as usize;
        let n = layout.n;
        if request.len() != nv * 32 + 96
            || pending.len() != (n + 5) * 32
            || cm.len() != 256
            || tail.len() < 256
        {
            return Err("invalid fusion inputs".into());
        }
        let point = request[..32 * nv]
            .chunks_exact(32)
            .map(pair)
            .collect::<Result<Vec<_>>>()?;
        let y = pair(&request[request.len() - 32..])?;
        let rho = pending[..n * 32]
            .chunks_exact(32)
            .map(pair)
            .collect::<Result<Vec<_>>>()?;
        let lambda = powers::<N>(alpha, one());
        let radix = powers::<32>(lift(if layout.identity { 16 } else { 65536 }), one());
        let cap = width * D * planes;
        let setup = derive_public_matrix_prefix::<F>(cap, &sample_akita_setup_seed());
        let s = setup.as_field_slice();
        if s.len() != cap {
            return Err("incomplete fusion setup".into());
        }
        let main = layout.main;
        let count = if layout.identity { 4 * main } else { main };
        let mut compact = vec![zero(); count + TAIL];
        let (digits, suffix) = compact.split_at_mut(count);
        let (z, rest) = digits.split_at_mut(limbs * base_planes * m * D);
        let (e, t) = rest.split_at_mut(2 * width * planes * B);
        let (f1, rest) = suffix.split_at_mut(BITS);
        let (h1, rest) = rest.split_at_mut(BITS);
        let (f2, h2) = rest.split_at_mut(4096);
        let mut target = lambda[DIRECT] * y;
        target += path(t, f1, f2, s, alpha, &lambda[..304], cm)?;
        target += path(
            e,
            h1,
            h2,
            s,
            alpha,
            &lambda[304..608],
            &tail[tail.len() - 256..],
        )?;
        let direct = equality(&point[2..10]);
        let blocks = equality(&point[10 + log..]);
        let low = equality(&point[..2]);
        let pos = equality(&point[10..10 + log]);
        let imaginary = E::new(base(0), base(1));
        let image = &lambda[IMAGE..CARRIER];
        let carrier = &lambda[CARRIER..OPEN];
        t.par_chunks_exact_mut(4 * planes * B)
            .zip(e.par_chunks_exact_mut(2 * planes * B))
            .enumerate()
            .for_each(|(block, (td, ed))| {
                let mut shell = [base(0); B];
                let mut lifted = [base(0); D];
                for (i, &x) in challenges[block].iter().enumerate() {
                    shell[i] = base(x as i128);
                    lifted[4 * i] = shell[i];
                }
                let mut values = [zero(); D];
                transpose(&mut values, &lifted, alpha, image);
                for slice in 0..4 {
                    for d in 0..planes {
                        for j in 0..B {
                            td[(slice * planes + d) * B + j] -= radix[d] * values[slice * B + j];
                        }
                    }
                }
                transpose(&mut values[..B], &shell, alpha, carrier);
                for j in 0..B {
                    let weight = lambda[DIRECT] * blocks[block] * direct[j] - values[j];
                    for d in 0..planes {
                        ed[d * B + j] += radix[d] * weight;
                        ed[(planes + d) * B + j] += radix[d] * weight * imaginary;
                    }
                }
            });
        z.par_chunks_exact_mut(limbs * D)
            .enumerate()
            .for_each(|(column, dst)| {
                let mut col = [zero(); D];
                transpose(&mut col, &s[column * D..column * D + D], alpha, image);
                let factor = pos[column / base_planes] * radix[column % base_planes];
                for k in 0..D {
                    let weight = col[k] + factor * low[k % 4] * carrier[k / 4];
                    for d in 0..limbs {
                        dst[d * D + k] = weight * radix[d];
                    }
                }
            });
        if !layout.identity {
            let offset = digits.par_iter().copied().reduce(zero, |a, b| a + b);
            target -= scale(offset, 2184);
        }
        let opening = std::array::from_fn(|j| lambda[OPEN + j]);
        for (word, &w) in pending[n * 32..].chunks_exact(32).zip(&opening) {
            target -= w * pair(word)?;
        }
        Ok(Self {
            main,
            compact,
            target,
            opening,
            rho: EqTable::new(&rho),
            identity: layout.identity,
        })
    }

    #[inline]
    pub(super) fn group(&self, i: usize) -> [E; 4] {
        let eq = self.rho.at(i);
        if self.identity {
            return std::array::from_fn(|j| self.compact[4 * i + j] - eq * self.opening[1 + j]);
        }
        let w = self.compact[i];
        std::array::from_fn(|j| scale(w, 1 << (4 * j)) - eq * self.opening[1 + j])
    }

    pub(super) fn suffix(&self, i: usize) -> E {
        self.compact[self.compact.len() - TAIL + i] - self.rho.at(self.main + i) * self.opening[0]
    }

    // Evaluate analytically over the two low digit bits. This reader
    // has no access to a source column or private nibble.
    pub(super) fn evaluate(&self, point: &[E]) -> E {
        let low = equality(&point[..2]);
        let weights = EqTable::new(&point[2..]);
        let main_weight = low
            .iter()
            .enumerate()
            .fold(zero(), |a, (j, &x)| a + scale(x, 1 << (4 * j)));
        let claim_weight = low
            .iter()
            .zip(&self.opening[1..])
            .fold(zero(), |a, (&x, &w)| a + x * w);
        let main = (0..self.main)
            .into_par_iter()
            .map(|i| {
                let projection = if self.identity {
                    low.iter()
                        .enumerate()
                        .fold(zero(), |acc, (j, &q)| acc + q * self.compact[4 * i + j])
                } else {
                    main_weight * self.compact[i]
                };
                weights.at(i) * (projection - claim_weight * self.rho.at(i))
            })
            .reduce(zero, |x, y| x + y);
        let suffix = (0..TAIL)
            .into_par_iter()
            .map(|i| weights.at(self.main + i / 4) * low[i % 4] * self.suffix(i))
            .reduce(zero, |x, y| x + y);
        main + suffix
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn transpose_matches_signed_wrapping() {
        let setup = [
            base(7),
            base(-3),
            base(42),
            base(0),
            base(1),
            base(9),
            base(-11),
            base(4),
        ];
        for alpha in [zero(), one(), E::new(base(7), base(13))] {
            let w = powers::<8>(alpha, lift(11));
            let mut out = [zero(); 8];
            transpose(&mut out, &setup, alpha, &w);
            for (k, &v) in out.iter().enumerate() {
                let mut want = zero();
                for (i, &x) in setup.iter().enumerate() {
                    let term = w[(i + k) % 8] * field(x);
                    want += if i + k >= 8 { -term } else { term };
                }
                assert_eq!(v, want);
            }
        }
    }
}

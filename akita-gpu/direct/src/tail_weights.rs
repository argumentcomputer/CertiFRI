//! Transpose of the 1889 affine rows for the packed successor.
//! A separate alpha power folds the sum of squares into the same
//! degree-two sum-check. There is no range-table expansion here.
use super::{
    link::{base, equality, lift, one, powers, zero},
    tail::Shape,
    trace_line::Claim,
    weights::{path, transpose, EqTable},
    Image, Result, E, F, Q,
};
use rayon::prelude::*;

const D: usize = 1024;
const B: usize = 256;
const DIRECT: usize = 608;
const IMAGE: usize = 609;
const CARRIER: usize = 1633;
const ENERGY: usize = 1889;

pub(super) struct Weights {
    pub linear: Vec<E>,
    pub beta: E,
    pub target: E,
}

impl Weights {
    pub fn new(
        shape: Shape,
        s: &[F],
        prev: &Claim,
        op: &Image,
        energy: u64,
        alpha: E,
        bank: &[[i8; B]],
    ) -> Result<Self> {
        let b = shape.blocks;
        if bank.len() != b
            || prev.point.len() != shape.axes + 1
            || s.len() < 128 * b * B
            || energy > shape.max_energy()
        {
            return Err("bad packed-tail dimensions".into());
        }
        let mut linear = vec![zero(); shape.active()];
        let (z, other) = linear.split_at_mut(256 * D);
        let (e, other) = other.split_at_mut(16 * B * b);
        let (t, suffix) = other.split_at_mut(128 * B * b);
        let (f1, rest) = suffix.split_at_mut(32768);
        let (h1, rest) = rest.split_at_mut(32768);
        let (f2, h2) = rest.split_at_mut(4096);
        let lambda = powers::<1890>(alpha, one());
        let beta = lambda[ENERGY];
        let mut target = lambda[DIRECT] * prev.value + beta * lift(energy as i128);
        target += path(t, f1, f2, s, alpha, &lambda[..304], &prev.cm)?;
        target += path(e, h1, h2, s, alpha, &lambda[304..608], op)?;

        // Recover the two low coordinates from within each residue.
        // The high two bits of the carrier index select a physical quarter.
        let low = equality(&prev.point[..2]);
        let middle = equality(&prev.point[2..8]);
        let pos = equality(&prev.point[8..16]);
        let block = equality(&prev.point[16..]);
        let [a, c] = prev.selector;
        let half_u = E::new(base(0), base(((Q + 1) / 2) as i128));
        let quarter = [a, half_u * (a + c), c, half_u * (c - a)];
        let direct: [E; B] = std::array::from_fn(|j| middle[j % 64] * quarter[j / 64]);
        let u = E::new(base(0), base(1));
        let e_radix = powers::<8>(lift(65536), one());
        let t_radix = powers::<32>(lift(16), one());
        let image = &lambda[IMAGE..CARRIER];
        let carrier = &lambda[CARRIER..ENERGY];
        z.par_chunks_exact_mut(D).enumerate().for_each(|(p, row)| {
            transpose(row, &s[D * p..D * (p + 1)], alpha, image);
            for (k, val) in row.iter_mut().enumerate() {
                *val += pos[p] * low[k % 4] * carrier[k / 4];
            }
        });
        t.par_chunks_exact_mut(128 * B)
            .zip(e.par_chunks_exact_mut(16 * B))
            .enumerate()
            .for_each(|(i, (td, ed))| {
                let shell: [F; B] = std::array::from_fn(|j| base(bank[i][j] as i128));
                let mut raised = [base(0); D];
                for j in 0..B {
                    raised[4 * j] = shell[j];
                }
                let mut products = [zero(); D];
                transpose(&mut products, &raised, alpha, image);
                for slab in 0..4 {
                    for (digit, &factor) in t_radix.iter().enumerate() {
                        for j in 0..B {
                            td[(slab * 32 + digit) * B + j] -= factor * products[slab * B + j];
                        }
                    }
                }
                transpose(&mut products[..B], &shell, alpha, carrier);
                for j in 0..B {
                    let w = lambda[DIRECT] * block[i] * direct[j] - products[j];
                    for (digit, &factor) in e_radix.iter().enumerate() {
                        ed[digit * B + j] += factor * w;
                        ed[(digit + 8) * B + j] += factor * w * u;
                    }
                }
            });
        Ok(Self {
            linear,
            beta,
            target,
        })
    }

    pub fn at(&self, point: &[E]) -> E {
        let eq = EqTable::new(point);
        self.linear
            .par_iter()
            .enumerate()
            .map(|(i, &w)| eq.at(i) * w)
            .reduce(zero, |a, b| a + b)
    }
}

//! Transcript and fixed-width public reports for the linked CPU experiment.
//! The old commitment-only point is never used in this protocol.
use crate::{
    link_math::{Projections, PROBES},
    link_source::{P, Q},
    pcs::digest,
    Result,
};
pub use akita_config::proof_optimized::fp128::Field as F;
use jolt_field::CanonicalEncoding;
use rayon::prelude::*;
use whir_prover::{
    field_ext5::{ext5_from_base, ext5_from_coeffs, ext5_to_coeffs, val_to_le_bytes},
    sumcheck::eq_table,
    Ext5, ExternalAirOpening, Val,
};

pub type Hash = [u8; 64];
pub type Signs = [u64; PROBES / 64];
pub type Coeff = [u64; 5];
pub type Diagonals = [[i128; 127]; 5];
pub const TRIALS: u32 = 16;
pub const BOUND: i128 = 1 << 83;
pub const CAP: i128 = (1i128 << 117) * 13 * 64;
pub const HEADER: usize = 4 + PROBES * 11 + 5 * 127 * 16;

#[inline]
pub fn f(n: u128) -> F {
    F::from_u128_reduced(n)
}
#[inline]
pub fn signed(x: i128) -> F {
    if x < 0 {
        f(Q - x.unsigned_abs())
    } else {
        f(x as u128)
    }
}
pub fn encode(x: F) -> [u8; 16] {
    x.to_u128_checked().expect("field fits u128").to_le_bytes()
}
fn scalar(raw: &[u8]) -> Result<F> {
    F::from_u128_checked(u128::from_le_bytes(raw.try_into()?))
        .ok_or("noncanonical link scalar".into())
}

fn draw(state: &Hash, idx: u32) -> Result<F> {
    for t in 0..TRIALS {
        let bytes = digest(
            b"IX.Akita.LDraw01",
            &[state, &idx.to_le_bytes(), &t.to_le_bytes()],
        );
        if let Ok(v) = scalar(&bytes[..16]) {
            return Ok(v);
        }
    }
    Err("link scalar sampler exhausted".into())
}

fn gold(seed: &Hash) -> Result<Ext5> {
    let mut coeff = [Val::new(0); 5];
    for (i, v) in coeff.iter_mut().enumerate() {
        let mut found = false;
        for t in 0..TRIALS {
            let h = digest(
                b"IX.Akita.LGold01",
                &[seed, &(i as u32).to_le_bytes(), &t.to_le_bytes()],
            );
            let u = u64::from_le_bytes(h[..8].try_into()?);
            if u < P {
                *v = Val::new(u);
                found = true;
                break;
            }
        }
        if !found {
            return Err("link column mixer sampler exhausted".into());
        }
    }
    Ok(ext5_from_coeffs(coeff))
}

fn signs(seed: &Hash, side: u8, size: usize) -> Vec<Signs> {
    (0..size)
        .into_par_iter()
        .map(|i| {
            let mut row = [0u64; PROBES / 64];
            for (j, words) in row.chunks_mut(8).enumerate() {
                let bytes = digest(
                    b"IX.Akita.LSign01",
                    &[
                        seed,
                        &[side],
                        &(i as u32).to_le_bytes(),
                        &(j as u32).to_le_bytes(),
                    ],
                );
                for (slot, src) in words.iter_mut().zip(bytes.chunks_exact(8)) {
                    *slot = u64::from_le_bytes(src.try_into().unwrap());
                }
            }
            row
        })
        .collect()
}

pub struct Inputs<'a> {
    pub ctx: &'a [u8],
    pub root: &'a Hash,
    pub air: &'a [u8],
    pub opening: &'a ExternalAirOpening,
    pub nv: usize,
}

pub struct Axes {
    pub seed: Hash,
    pub a: Vec<Coeff>,
    pub b: Vec<Coeff>,
    pub left: Vec<Signs>,
    pub right: Vec<Signs>,
    pub four_target: Ext5,
}

fn coeff(x: Ext5) -> Coeff {
    ext5_to_coeffs(x).map(|v| u64::from_le_bytes(val_to_le_bytes(v)))
}

impl Inputs<'_> {
    pub fn axes(&self, nonce: u32) -> Result<Axes> {
        if nonce >= TRIALS {
            return Err("link nonce out of range".into());
        }
        let m = self.opening.point.len();
        let k = self.nv / 2;
        if self.nv > 32
            || self.nv % 2 != 0
            || m < k
            || m + 5 > self.nv
            || self.opening.root0 != whir_prover::field_ext5::bytes_to_digest64(self.root)
        {
            return Err("invalid linked AIR shape or root".into());
        }
        let seed = digest(
            b"IX.Akita.LSeed01",
            &[self.ctx, self.root, self.air, &nonce.to_le_bytes()],
        );
        let lambda = gold(&seed)?;
        let size = 1usize << k;
        let (lo, hi) = self.opening.point.split_at(k);
        let a = eq_table(lo).into_iter().map(coeff).collect();
        let hi_factors = eq_table(hi);
        let mut b = Vec::with_capacity(size);
        let mut mix = ext5_from_base(Val::new(1));
        let mut target = ext5_from_base(Val::new(0));
        for &t in &self.opening.targets {
            b.extend(hi_factors.iter().map(|&e| coeff(e * mix)));
            target += t * mix;
            mix *= lambda;
        }
        b.resize(size, [0; 5]);
        let left = signs(&seed, 0, size);
        let right = signs(&seed, 1, size);
        Ok(Axes {
            seed,
            a,
            b,
            left,
            right,
            four_target: target + target + target + target,
        })
    }
}

pub struct Reports {
    pub claims: [i128; PROBES],
    pub diagonals: Diagonals,
}

impl Reports {
    pub fn write(proj: &Projections, nonce: u32) -> Result<Vec<u8>> {
        let mut out = Vec::with_capacity(HEADER + 32 * 32);
        out.extend_from_slice(&nonce.to_le_bytes());
        for &v in &proj.claims {
            if v.unsigned_abs() > BOUND as u128 {
                return Err("oversize signed report".into());
            }
            out.extend_from_slice(&(v + BOUND).to_le_bytes()[..11]);
        }
        for &v in proj.diagonals.iter().flatten() {
            if v.unsigned_abs() > CAP as u128 {
                return Err("oversize bit diagonal".into());
            }
            out.extend_from_slice(&v.to_le_bytes());
        }
        Ok(out)
    }

    pub fn parse(raw: &[u8]) -> Result<(u32, Self)> {
        if raw.len() != HEADER {
            return Err("wrong link report length".into());
        }
        let nonce = u32::from_le_bytes(raw[..4].try_into()?);
        if nonce >= TRIALS {
            return Err("link nonce out of range".into());
        }
        let (sign, diag) = raw[4..].split_at(PROBES * 11);
        let mut claims = [0; PROBES];
        for (x, s) in claims.iter_mut().zip(sign.chunks_exact(11)) {
            let mut word = [0u8; 16];
            word[..11].copy_from_slice(s);
            *x = i128::from_le_bytes(word) - BOUND;
            if *x > BOUND {
                return Err("oversize signed report".into());
            }
        }
        let mut diagonals = [[0; 127]; 5];
        for (d, s) in diagonals.iter_mut().flatten().zip(diag.chunks_exact(16)) {
            *d = i128::from_le_bytes(s.try_into()?);
            if d.unsigned_abs() > CAP as u128 {
                return Err("oversize bit diagonal".into());
            }
        }
        Ok((nonce, Self { claims, diagonals }))
    }

    pub fn check_target(&self, axes: &Axes) -> Result<()> {
        // Evaluate signed integer polynomials at 2 by reduction before each
        // doubling. The quintic coefficient wrap has already happened.
        let recovered = ext5_from_coeffs(self.diagonals.map(|row| {
            row.into_iter().rev().fold(Val::new(0), |v, d| {
                v + v + Val::new(d.rem_euclid(i128::from(P)) as u64)
            })
        }));
        if recovered != axes.four_target {
            return Err("AIR column evaluations disagree with bit diagonals".into());
        }
        Ok(())
    }
}

pub struct Replay {
    state: Hash,
    pub point: Vec<F>,
    pub claim: F,
    pub r: F,
    pub s: F,
    pub w: F,
}

impl Replay {
    pub fn start(axes: &Axes, reports: &Reports, header: &[u8]) -> Result<Self> {
        if header.len() != HEADER {
            return Err("wrong link report length".into());
        }
        reports.check_target(axes)?;
        let state = digest(b"IX.Akita.LBody01", &[&axes.seed, &header[4..]]);
        let r = draw(&state, 0)?;
        let s = draw(&state, 1)?;
        let w = draw(&state, 2)?;
        let diag = reports.diagonals.iter().rev().fold(f(0), |a, row| {
            a * s + row.iter().rev().fold(f(0), |b, &d| b * r + signed(d))
        });
        let probes = reports
            .claims
            .iter()
            .rev()
            .fold(f(0), |a, &v| (a + signed(v)) * w);
        Ok(Self {
            state,
            point: Vec::new(),
            claim: diag + probes,
            r,
            s,
            w,
        })
    }

    pub fn round(&mut self, body: &[u8]) -> Result<F> {
        if body.len() != 32 {
            return Err("wrong link sumcheck body length".into());
        }
        let c0 = scalar(&body[..16])?;
        let c2 = scalar(&body[16..])?;
        let c1 = self.claim - c0 - c0 - c2;
        let index = (self.point.len() as u32).to_le_bytes();
        self.state = digest(b"IX.Akita.LStep01", &[&self.state, &index, body]);
        let x = draw(&self.state, 3)?;
        self.point.push(x);
        self.claim = c0 + x * (c1 + x * c2);
        Ok(x)
    }

    pub fn session(&self, root: &Hash) -> Hash {
        digest(b"IX.Akita.LOpen01", &[root, &self.state])
    }
}

//! Odd-characteristic multilinear algebra, degree-2 WHIR folding sumcheck,
//! generic degree-`d` sumcheck (for Hop-4 AIR + GKR-LogUp), and ZOOK
//! (`ePrint 2026/391`) separable masking polynomial.
//!
//! Convention (matches `CertiWhir` #425):
//! - LSB-first Boolean hypercube indexing: index `i` maps to `(b_0, ..., b_{m-1})`
//!   with `b_j = (i >> j) & 1`.
//! - Odd-characteristic fold: `fold(a, b, α) = (1 - α) * a + α * b = a + α * (b - a)`.
//! - Degree-`d` round polynomial `q(X) = c_0 + c_1 X + ... + c_d X^d` sends
//!   `(c_0, c_2, ..., c_d)` and reconstructs `c_1 = claim - 2 * c_0 - Σ_{e≥2} c_e`
//!   so `q(0) + q(1) = claim`.

use p3_field::{Field, PrimeCharacteristicRing};
use rayon::prelude::*;

use crate::field_ext5::{Ext5, Val, ext5_from_base, ext5_to_le_bytes, inv_pow2_ext5};
use crate::transcript::{WhirChallenger, WhirDomain};
use crate::wire::{ProofReader, ProofWriter, WireError};

const PAR_THRESHOLD: usize = 4096;

/// Odd-characteristic multilinear fold `(1 - α) * a + α * b`.
#[inline]
pub fn fold_pair(a: Ext5, b: Ext5, alpha: Ext5) -> Ext5 {
    a + alpha * (b - a)
}

/// Equality polynomial `eq(a, b) = ∏ ((1 - a_j)(1 - b_j) + a_j b_j)`.
pub fn eq_eval(a: &[Ext5], b: &[Ext5]) -> Ext5 {
    assert_eq!(a.len(), b.len());
    let mut acc = Ext5::ONE;
    for (&x, &y) in a.iter().zip(b.iter()) {
        let term = (Ext5::ONE - x) * (Ext5::ONE - y) + x * y;
        acc *= term;
    }
    acc
}

/// Multilinear extension of the 1-step successor relation `int(z) == int(y) + 1`
/// on `{0, 1}^k` (LSB-first):
/// `eq_succ(y, z) = Σ_{j=0}^{k-1} (∏_{i<j} y_i (1 - z_i)) * (1 - y_j) z_j * (∏_{i>j} eq(y_i, z_i))`.
///
/// Evaluates in `O(k)` field operations; equals `0` whenever `z = 0^k` or `y = 1^k`.
pub fn eq_succ(y: &[Ext5], z: &[Ext5]) -> Ext5 {
    assert_eq!(y.len(), z.len());
    let k = y.len();
    if k == 0 {
        return Ext5::ZERO;
    }
    // Suffix products `suf[j] = ∏_{i=j}^{k-1} eq(y_i, z_i)`.
    let mut suf = vec![Ext5::ONE; k + 1];
    for j in (0..k).rev() {
        let eq_j = (Ext5::ONE - y[j]) * (Ext5::ONE - z[j]) + y[j] * z[j];
        suf[j] = suf[j + 1] * eq_j;
    }
    let mut acc = Ext5::ZERO;
    let mut pref = Ext5::ONE;
    for j in 0..k {
        acc += pref * (Ext5::ONE - y[j]) * z[j] * suf[j + 1];
        pref *= y[j] * (Ext5::ONE - z[j]);
    }
    acc
}

#[inline]
fn eq_lane2(p: &[Ext5], lane: usize) -> Ext5 {
    let e0 = if (lane & 1) == 0 {
        Ext5::ONE - p[0]
    } else {
        p[0]
    };
    let e1 = if (lane & 2) == 0 {
        Ext5::ONE - p[1]
    } else {
        p[1]
    };
    e0 * e1
}

#[inline]
fn rot_p1_lane2(z_l: &[Ext5], y_l: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for l in 0..4usize {
        acc += eq_lane2(z_l, l) * eq_lane2(y_l, (l + 1) & 3);
    }
    acc
}

#[inline]
fn rot_m1_lane2(z_l: &[Ext5], y_l: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for l in 0..4usize {
        acc += eq_lane2(z_l, l) * eq_lane2(y_l, (l + 3) & 3);
    }
    acc
}

/// Exact `Blake2b512Chip` predecessor macro-row indices `(π_a, π_b, π_c, π_d)` for
/// macro-row `g = 4 * h + L` (`whir-d2-interface-spec.md` §1.3). Returns `None` when `h == 0` (`g < 4`).
#[inline]
pub fn blake2b_pred_macro_rows(g: usize) -> Option<(usize, usize, usize, usize)> {
    let h = g >> 2;
    if h == 0 {
        return None;
    }
    let l = g & 3;
    let base = (h - 1) << 2;
    let pa = base | l;
    let pc = base | (l ^ 2);
    let (pb, pd) = if (h & 1) == 0 {
        (base | ((l + 1) & 3), base | ((l + 3) & 3))
    } else {
        (base | ((l + 3) & 3), base | ((l + 1) & 3))
    };
    Some((pa, pb, pc, pd))
}

/// Verifier `O(m')` multilinear kernel `eq_π_a(z_hi, y)` matching `π_a(h, L) = (h - 1, L)`.
pub fn eq_pi_a(z_hi: &[Ext5], y: &[Ext5]) -> Ext5 {
    assert_eq!(z_hi.len(), y.len());
    assert!(z_hi.len() >= 3, "macro-row dimension m' = m - 2 must be >= 3");
    eq_eval(&z_hi[..2], &y[..2]) * eq_succ(&y[2..], &z_hi[2..])
}

/// Verifier `O(m')` multilinear kernel `eq_π_c(z_hi, y)` matching `π_c(h, L) = (h - 1, L ^ 2)`.
pub fn eq_pi_c(z_hi: &[Ext5], y: &[Ext5]) -> Ext5 {
    assert_eq!(z_hi.len(), y.len());
    assert!(z_hi.len() >= 3);
    let e0 = (Ext5::ONE - z_hi[0]) * (Ext5::ONE - y[0]) + z_hi[0] * y[0];
    let e1 = z_hi[1] * (Ext5::ONE - y[1]) + (Ext5::ONE - z_hi[1]) * y[1];
    e0 * e1 * eq_succ(&y[2..], &z_hi[2..])
}

/// Verifier `O(m')` multilinear kernel `eq_π_b(z_hi, y)` matching
/// `π_b(h, L) = (h - 1, if h_0 == 0 then (L + 1) & 3 else (L + 3) & 3)`.
pub fn eq_pi_b(z_hi: &[Ext5], y: &[Ext5]) -> Ext5 {
    assert_eq!(z_hi.len(), y.len());
    assert!(z_hi.len() >= 3);
    let z_h0 = z_hi[2];
    let y_h0 = y[2];
    let even_term = (Ext5::ONE - z_h0)
        * y_h0
        * eq_succ(&y[3..], &z_hi[3..])
        * rot_p1_lane2(&z_hi[..2], &y[..2]);
    let odd_term = z_h0
        * (Ext5::ONE - y_h0)
        * eq_eval(&z_hi[3..], &y[3..])
        * rot_m1_lane2(&z_hi[..2], &y[..2]);
    even_term + odd_term
}

/// Verifier `O(m')` multilinear kernel `eq_π_d(z_hi, y)` matching
/// `π_d(h, L) = (h - 1, if h_0 == 0 then (L + 3) & 3 else (L + 1) & 3)`.
pub fn eq_pi_d(z_hi: &[Ext5], y: &[Ext5]) -> Ext5 {
    assert_eq!(z_hi.len(), y.len());
    assert!(z_hi.len() >= 3);
    let z_h0 = z_hi[2];
    let y_h0 = y[2];
    let even_term = (Ext5::ONE - z_h0)
        * y_h0
        * eq_succ(&y[3..], &z_hi[3..])
        * rot_m1_lane2(&z_hi[..2], &y[..2]);
    let odd_term = z_h0
        * (Ext5::ONE - y_h0)
        * eq_eval(&z_hi[3..], &y[3..])
        * rot_p1_lane2(&z_hi[..2], &y[..2]);
    even_term + odd_term
}

/// Evaluates the 4 verifier shift-batching weights `[w_A, w_B, w_S, w_C]` at `z_whir` (`len = m`)
/// matching `whir-d2-interface-spec.md` §4.3 step 5 & §7/§8 (P0-1) in `O(m)` field operations:
/// - `w_A`: cols `0..7`   (`cur + mu_a * bank2 * eq_π_a + mu_b * bank3 * eq_π_b`)
/// - `w_B`: cols `8..15`  (`cur + mu_c * bank2 * eq_π_c + mu_d * bank3 * eq_π_d`)
/// - `w_S`: cols `16..17` (`cur + bank3 * (mu_a * eq_π_a + mu_b * eq_π_b + mu_c * eq_π_c + mu_d * eq_π_d)`)
/// - `w_C`: cols `18..19` (`cur`)
#[allow(clippy::too_many_arguments)]
pub fn eval_shift_batch_weights(
    z_whir: &[Ext5],
    z_0: Ext5,
    z_1: Ext5,
    z_hi: &[Ext5],
    mu_a: Ext5,
    mu_b: Ext5,
    mu_c: Ext5,
    mu_d: Ext5,
) -> [Ext5; 4] {
    assert_eq!(z_whir.len(), z_hi.len() + 2);
    let xb = &z_whir[..2];
    let xhi = &z_whir[2..];
    let base = eq_eval(&[z_0, z_1], xb) * eq_eval(z_hi, xhi);
    let bank2 = eq_lane2(xb, 2); // (b_0=0, b_1=1)
    let bank3 = eq_lane2(xb, 3); // (b_0=1, b_1=1)
    let pa = eq_pi_a(z_hi, xhi);
    let pb = eq_pi_b(z_hi, xhi);
    let pc = eq_pi_c(z_hi, xhi);
    let pd = eq_pi_d(z_hi, xhi);
    let w_a = base + mu_a * bank2 * pa + mu_b * bank3 * pb;
    let w_b = base + mu_c * bank2 * pc + mu_d * bank3 * pd;
    let w_s = base + bank3 * (mu_a * pa + mu_b * pb + mu_c * pc + mu_d * pd);
    let w_c = base;
    [w_a, w_b, w_s, w_c]
}

/// Builds the 4 length-`2^m` weight tables `[w_A, w_B, w_S, w_C]` for the degree-2
/// shift-batching sumcheck (`whir-d2-interface-spec.md` §4.3 step 5 & §7/§8 P0-1) in `O(2^m)` time.
#[allow(clippy::too_many_arguments)]
pub fn build_shift_batch_weight_tables(
    z_0: Ext5,
    z_1: Ext5,
    z_hi: &[Ext5],
    mu_a: Ext5,
    mu_b: Ext5,
    mu_c: Ext5,
    mu_d: Ext5,
) -> [Vec<Ext5>; 4] {
    let m_hi = z_hi.len();
    let num_macro = 1usize << m_hi;
    let n = num_macro << 2;
    let eq_zhi = eq_table(z_hi);
    let eq_b = [
        (Ext5::ONE - z_0) * (Ext5::ONE - z_1),
        z_0 * (Ext5::ONE - z_1),
        (Ext5::ONE - z_0) * z_1,
        z_0 * z_1,
    ];

    let mut w_a = vec![Ext5::ZERO; n];
    let mut w_b = vec![Ext5::ZERO; n];
    let mut w_s = vec![Ext5::ZERO; n];
    let mut w_c = vec![Ext5::ZERO; n];

    // Base term `eq((z_0, z_1), bank) * eq(z_hi, g)` across all macro-rows.
    for (g, &eg) in eq_zhi.iter().enumerate().take(num_macro) {
        let base_row = g << 2;
        for b in 0..4usize {
            let v = eq_b[b] * eg;
            w_a[base_row + b] = v;
            w_b[base_row + b] = v;
            w_s[base_row + b] = v;
            w_c[base_row + b] = v;
        }
    }

    // Shifted terms via exact bijection scatter: `eq_π(z_hi, π(g)) = eq(z_hi, g)` for `g >= 4`.
    for (g, &eg) in eq_zhi.iter().enumerate().take(num_macro).skip(4) {
        let (pa, pb, pc, pd) = blake2b_pred_macro_rows(g).unwrap();
        w_a[(pa << 2) + 2] += mu_a * eg;
        w_a[(pb << 2) + 3] += mu_b * eg;
        w_b[(pc << 2) + 2] += mu_c * eg;
        w_b[(pd << 2) + 3] += mu_d * eg;
        w_s[(pa << 2) + 3] += mu_a * eg;
        w_s[(pb << 2) + 3] += mu_b * eg;
        w_s[(pc << 2) + 3] += mu_c * eg;
        w_s[(pd << 2) + 3] += mu_d * eg;
    }

    [w_a, w_b, w_s, w_c]
}

/// Builds the full `2^point.len()` equality table `eq(point, ·)` in LSB-first order:
/// `table[i] = ∏_j ((1 - point[j]) if bit_j(i) == 0 else point[j])`.
pub fn eq_table(point: &[Ext5]) -> Vec<Ext5> {
    let mut out = vec![Ext5::ONE];
    for &r in point {
        let omr = Ext5::ONE - r;
        let len = out.len();
        let mut next = vec![Ext5::ZERO; len * 2];
        let (lo, hi) = next.split_at_mut(len);
        if len >= PAR_THRESHOLD {
            lo.par_iter_mut()
                .zip(hi.par_iter_mut())
                .zip(out.par_iter())
                .for_each(|((a, b), &v)| {
                    *a = v * omr;
                    *b = v * r;
                });
        } else {
            for i in 0..len {
                let v = out[i];
                lo[i] = v * omr;
                hi[i] = v * r;
            }
        }
        out = next;
    }
    out
}

/// Evaluates `pow_weight(z, point) = ∏_{j=0}^{m-1} ((1 - point[j]) + point[j] * z^{2^j})`,
/// matching `Σ_{i=0}^{2^m-1} v_i z^i = f_hat(z)`.
pub fn pow_weight_eval(z: Ext5, point: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ONE;
    let mut z_pow = z;
    for &p in point {
        acc *= (Ext5::ONE - p) + p * z_pow;
        z_pow = z_pow.square();
    }
    acc
}

/// Accumulates `dst[i] += coeff * z^i` for `i = 0..dst.len()` (parallelized for large slices).
pub fn add_pow_weight_table(dst: &mut [Ext5], coeff: Ext5, z: Ext5) {
    let n = dst.len();
    if n == 0 || coeff == Ext5::ZERO {
        return;
    }
    if n < PAR_THRESHOLD {
        let mut cur = coeff;
        for slot in dst.iter_mut() {
            *slot += cur;
            cur *= z;
        }
        return;
    }
    let chunk = 4096usize;
    dst.par_chunks_mut(chunk)
        .enumerate()
        .for_each(|(ci, slice)| {
            let mut cur = coeff * z.exp_u64((ci * chunk) as u64);
            for slot in slice.iter_mut() {
                *slot += cur;
                cur *= z;
            }
        });
}

/// Folds `evals` (length `2^m`) along its LSB variable with challenge `alpha`.
pub fn fold_lsb_once(evals: &[Ext5], alpha: Ext5) -> Vec<Ext5> {
    let half = evals.len() / 2;
    let mut out = vec![Ext5::ZERO; half];
    if half >= PAR_THRESHOLD {
        out.par_iter_mut()
            .zip(evals.par_chunks_exact(2))
            .for_each(|(dst, pair)| {
                *dst = fold_pair(pair[0], pair[1], alpha);
            });
    } else {
        for i in 0..half {
            out[i] = fold_pair(evals[2 * i], evals[2 * i + 1], alpha);
        }
    }
    out
}

/// Evaluates the multilinear extension of `evals` at `point` (LSB-first).
pub fn mle_eval(evals: &[Ext5], point: &[Ext5]) -> Ext5 {
    assert_eq!(evals.len(), 1usize << point.len());
    if point.is_empty() {
        return evals[0];
    }
    let mut cur = fold_lsb_once(evals, point[0]);
    for &alpha in &point[1..] {
        cur = fold_lsb_once(&cur, alpha);
    }
    cur[0]
}

/// Evaluates the multilinear extension of a base-field vector `evals` at `point` (LSB-first).
pub fn mle_eval_base(evals: &[Val], point: &[Ext5]) -> Ext5 {
    assert_eq!(evals.len(), 1usize << point.len());
    if point.is_empty() {
        return ext5_from_base(evals[0]);
    }
    let r0 = point[0];
    let half = evals.len() / 2;
    let mut cur = vec![Ext5::ZERO; half];
    if half >= PAR_THRESHOLD {
        cur.par_iter_mut()
            .zip(evals.par_chunks_exact(2))
            .for_each(|(dst, p)| {
                let a = ext5_from_base(p[0]);
                let b = ext5_from_base(p[1]);
                *dst = fold_pair(a, b, r0);
            });
    } else {
        for i in 0..half {
            let a = ext5_from_base(evals[2 * i]);
            let b = ext5_from_base(evals[2 * i + 1]);
            cur[i] = fold_pair(a, b, r0);
        }
    }
    for &alpha in &point[1..] {
        cur = fold_lsb_once(&cur, alpha);
    }
    cur[0]
}

/// Computes `(c0, c2)` for a degree-2 inner-product sumcheck round `q(X) = Σ f_i(X) w_i(X)`:
/// - `c0 = q(0) = Σ f[2j] * w[2j]`
/// - `q(1) = Σ f[2j+1] * w[2j+1]`
/// - `q(2) = Σ (2*f[2j+1] - f[2j]) * (2*w[2j+1] - w[2j])`
/// - `c2 = (q(0) + q(2)) / 2 - q(1)`
pub fn degree2_round_coeffs(f: &[Ext5], w: &[Ext5], claim: Ext5) -> (Ext5, Ext5, Ext5) {
    assert_eq!(f.len(), w.len());
    assert!(f.len() >= 2 && f.len().is_power_of_two());
    let pairs = f.len() / 2;
    let (q0, q1, q2) = if pairs >= PAR_THRESHOLD {
        f.par_chunks_exact(2)
            .zip(w.par_chunks_exact(2))
            .map(|(fp, wp)| {
                let f2 = fp[1] + fp[1] - fp[0];
                let w2 = wp[1] + wp[1] - wp[0];
                (fp[0] * wp[0], fp[1] * wp[1], f2 * w2)
            })
            .reduce(
                || (Ext5::ZERO, Ext5::ZERO, Ext5::ZERO),
                |(a0, a1, a2), (b0, b1, b2)| (a0 + b0, a1 + b1, a2 + b2),
            )
    } else {
        let mut a0 = Ext5::ZERO;
        let mut a1 = Ext5::ZERO;
        let mut a2 = Ext5::ZERO;
        for j in 0..pairs {
            let f0 = f[2 * j];
            let f1 = f[2 * j + 1];
            let w0 = w[2 * j];
            let w1 = w[2 * j + 1];
            let f2 = f1 + f1 - f0;
            let w2 = w1 + w1 - w0;
            a0 += f0 * w0;
            a1 += f1 * w1;
            a2 += f2 * w2;
        }
        (a0, a1, a2)
    };
    let inv2 = inv_pow2_ext5(1);
    let c0 = q0;
    let c2 = (q0 + q2) * inv2 - q1;
    let c1 = claim - (c0 + c0) - c2;
    debug_assert_eq!(c0 + c0 + c1 + c2, claim, "sumcheck claim invariant violated");
    (c0, c1, c2)
}

/// Evaluates `q(α) = c0 + α * (c1 + α * c2)` for a degree-2 round polynomial.
#[inline]
pub fn eval_quad(c0: Ext5, c1: Ext5, c2: Ext5, alpha: Ext5) -> Ext5 {
    c0 + alpha * (c1 + alpha * c2)
}

/// Observes `(c0, c2)` with `WHIR_SUMCHECK` domain tag matching #425.
#[inline]
pub fn observe_sumcheck_quad(ch: &mut WhirChallenger, c0: Ext5, c2: Ext5) {
    let mut payload = [0u8; 80];
    payload[..40].copy_from_slice(&ext5_to_le_bytes(c0));
    payload[40..80].copy_from_slice(&ext5_to_le_bytes(c2));
    ch.observe_tagged(WhirDomain::Sumcheck, &payload);
}

/// Runs `rounds` steps of degree-2 inner-product sumcheck, mutating `f`, `w`,
/// and `claim` in place, writing `(c0, c2)` pairs to `writer`, and returning
/// the sampled challenges `α`.
pub fn prove_sumcheck_rounds(
    f: &mut Vec<Ext5>,
    w: &mut Vec<Ext5>,
    claim: &mut Ext5,
    rounds: usize,
    writer: &mut ProofWriter,
    ch: &mut WhirChallenger,
) -> Vec<Ext5> {
    let mut alphas = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let (c0, c1, c2) = degree2_round_coeffs(f, w, *claim);
        writer.push_ext5(c0);
        writer.push_ext5(c2);
        observe_sumcheck_quad(ch, c0, c2);
        let alpha = ch.sample_ext5();
        *claim = eval_quad(c0, c1, c2, alpha);
        *f = fold_lsb_once(f, alpha);
        *w = fold_lsb_once(w, alpha);
        alphas.push(alpha);
    }
    alphas
}

/// Verifies `rounds` steps of degree-2 sumcheck reading `(c0, c2)` from `reader`
/// and reconstructing odd-char `c1 = claim - 2 * c0 - c2`.
pub fn verify_sumcheck_rounds(
    claim: &mut Ext5,
    rounds: usize,
    reader: &mut ProofReader<'_>,
    ch: &mut WhirChallenger,
) -> Result<Vec<Ext5>, WireError> {
    let mut alphas = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let c0 = reader.read_ext5()?;
        let c2 = reader.read_ext5()?;
        let c1 = *claim - (c0 + c0) - c2;
        observe_sumcheck_quad(ch, c0, c2);
        let alpha = ch.sample_ext5();
        *claim = eval_quad(c0, c1, c2, alpha);
        alphas.push(alpha);
    }
    Ok(alphas)
}

/// Fits coefficients `[c_0, c_1, ..., c_d]` from evaluations at `0, 1, ..., d`
/// using Lagrange interpolation over small integer nodes (for small `d <= 8`).
pub fn interpolate_small_nodes(evals: &[Ext5]) -> Vec<Ext5> {
    let n = evals.len();
    let mut coeffs = vec![Ext5::ZERO; n];
    for (i, &eval_i) in evals.iter().enumerate().take(n) {
        let mut basis = vec![Ext5::ZERO; n];
        basis[0] = Ext5::ONE;
        let mut denom = Ext5::ONE;
        let xi = ext5_from_base(Val::from_u64(i as u64));
        for j in 0..n {
            if i == j {
                continue;
            }
            let xj = ext5_from_base(Val::from_u64(j as u64));
            denom *= xi - xj;
            for k in (1..n).rev() {
                basis[k] = basis[k - 1] - xj * basis[k];
            }
            basis[0] = -xj * basis[0];
        }
        let scale = eval_i * denom.inverse();
        for k in 0..n {
            coeffs[k] += scale * basis[k];
        }
    }
    coeffs
}

/// Evaluates `c_0 + c_1 x + ... + c_d x^d` via Horner's rule.
#[inline]
pub fn eval_poly_coeffs(coeffs: &[Ext5], x: Ext5) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for &c in coeffs.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

/// Writes a generic degree-`d` round polynomial (omitting `c_1`), observes it
/// with `WHIR_SUMCHECK`, squeezes `alpha`, and returns `(alpha, q(alpha))`.
pub fn send_sumcheck_poly(
    coeffs: &[Ext5],
    claim: Ext5,
    writer: &mut ProofWriter,
    ch: &mut WhirChallenger,
) -> (Ext5, Ext5) {
    assert!(coeffs.len() >= 3);
    let mut payload = Vec::with_capacity((coeffs.len() - 1) * 40);
    for (i, &c) in coeffs.iter().enumerate() {
        if i == 1 {
            continue;
        }
        writer.push_ext5(c);
        payload.extend_from_slice(&ext5_to_le_bytes(c));
    }
    ch.observe_tagged(WhirDomain::Sumcheck, &payload);
    let alpha = ch.sample_ext5();
    let next = eval_poly_coeffs(coeffs, alpha);
    debug_assert_eq!(
        coeffs[0] + coeffs.iter().copied().fold(Ext5::ZERO, |a, b| a + b),
        claim,
        "inconsistent sumcheck claim"
    );
    (alpha, next)
}

/// Reads a generic degree-`d` round polynomial (omitting `c_1`), reconstructs
/// `c_1 = claim - 2 * c_0 - Σ_{e≥2} c_e`, observes with `WHIR_SUMCHECK`, and
/// returns `(alpha, q(alpha))`.
pub fn recv_sumcheck_poly(
    deg: usize,
    claim: Ext5,
    reader: &mut ProofReader<'_>,
    ch: &mut WhirChallenger,
) -> Result<(Ext5, Ext5), WireError> {
    assert!(deg >= 2);
    let mut coeffs = vec![Ext5::ZERO; deg + 1];
    let mut payload = Vec::with_capacity(deg * 40);
    let mut hi_sum = Ext5::ZERO;
    for (i, coeff_slot) in coeffs.iter_mut().enumerate().take(deg + 1) {
        if i == 1 {
            continue;
        }
        let c = reader.read_ext5()?;
        *coeff_slot = c;
        payload.extend_from_slice(&ext5_to_le_bytes(c));
        if i >= 2 {
            hi_sum += c;
        }
    }
    coeffs[1] = claim - (coeffs[0] + coeffs[0]) - hi_sum;
    ch.observe_tagged(WhirDomain::Sumcheck, &payload);
    let alpha = ch.sample_ext5();
    Ok((alpha, eval_poly_coeffs(&coeffs, alpha)))
}

/// ZOOK (`ePrint 2026/391`) small separable masking polynomial:
/// `g(X_0, ..., X_{m-1}) = g_0 + Σ_{j=0}^{m-1} Σ_{e=1}^{d} g_{j,e} X_j^e`.
///
/// Only `1 + d * m` `Ext5` elements total (e.g., `41` elements for `m = 20, d = 2`),
/// yet adding `ρ · g(X)` to any degree-`d` sumcheck perfectly randomizes every
/// round polynomial coefficient `(c_0, c_2, ..., c_d)`.
#[derive(Clone, Debug)]
pub struct ZookMaskPoly {
    pub num_vars: usize,
    pub degree: usize,
    pub g0: Ext5,
    /// `coeffs[j][e-1] = g_{j,e}` for `0 <= j < num_vars`, `1 <= e <= degree`.
    pub coeffs: Vec<Vec<Ext5>>,
}

impl ZookMaskPoly {
    /// Constructs a `ZookMaskPoly` from an explicit flat coefficient slice of length
    /// `1 + num_vars * degree` (used by `hop4_air` to derive `g_air` directly from
    /// the WHIR-committed masking polynomial `g_ext[N .. N + 1 + d*m]`).
    pub fn from_flat_slice(num_vars: usize, degree: usize, slice: &[Ext5]) -> Self {
        assert_eq!(slice.len(), 1 + num_vars * degree);
        let g0 = slice[0];
        let coeffs = (0..num_vars)
            .map(|j| {
                let base = 1 + j * degree;
                slice[base..base + degree].to_vec()
            })
            .collect();
        Self {
            num_vars,
            degree,
            g0,
            coeffs,
        }
    }

    /// Draws a fresh CSPRNG-seeded separable masking polynomial of degree `degree`
    /// in `num_vars` variables.
    pub fn sample_csprng(num_vars: usize, degree: usize) -> Self {
        let count = 1 + num_vars * degree;
        let mut seed = [0u8; 32];
        getrandom::fill(&mut seed).expect("OS CSPRNG unavailable for ZOOK mask");
        let mut p = blake2b_simd::Params::new();
        p.hash_length(64)
            .key(&seed)
            .personal(b"ix/whir/zkmask00");
        let mut ctr = 0u64;
        let mut buf = [0u8; 64];
        let mut pos = 64usize;
        let mut next_val = || -> Val {
            loop {
                if pos == 64 {
                    buf.copy_from_slice(p.hash(&ctr.to_le_bytes()).as_bytes());
                    ctr += 1;
                    pos = 0;
                }
                let mut w = [0u8; 8];
                w.copy_from_slice(&buf[pos..pos + 8]);
                pos += 8;
                let u = u64::from_le_bytes(w);
                if u < 0xFFFF_FFFF_0000_0001 {
                    return Val::new(u);
                }
            }
        };
        let mut next_ext5 = || -> Ext5 {
            crate::field_ext5::ext5_from_coeffs(core::array::from_fn(|_| next_val()))
        };
        let _ = count;
        let g0 = next_ext5();
        let coeffs = (0..num_vars)
            .map(|_| (0..degree).map(|_| next_ext5()).collect())
            .collect();
        Self {
            num_vars,
            degree,
            g0,
            coeffs,
        }
    }

    /// Exact sum `Σ_{x ∈ {0, 1}^m} g(x)`.
    pub fn hypercube_sum(&self) -> Ext5 {
        if self.num_vars == 0 {
            return self.g0;
        }
        let two_m = ext5_from_base(Val::from_u64(1u64 << self.num_vars));
        let two_m1 = ext5_from_base(Val::from_u64(1u64 << (self.num_vars - 1)));
        let sum_coeffs: Ext5 = self
            .coeffs
            .iter()
            .flat_map(|row| row.iter().copied())
            .fold(Ext5::ZERO, |a, b| a + b);
        two_m * self.g0 + two_m1 * sum_coeffs
    }

    /// Computes the exact degree-`self.degree` sumcheck round polynomial for
    /// variable `j` given previously sampled challenges `prefix[0..j]`.
    pub fn round_poly(&self, j: usize, prefix: &[Ext5]) -> Vec<Ext5> {
        assert_eq!(prefix.len(), j);
        assert!(j < self.num_vars);
        let rem = self.num_vars - 1 - j;
        let w_cur = ext5_from_base(Val::from_u64(1u64 << rem));
        let mut fixed_sum = self.g0;
        for (i, &alpha) in prefix.iter().enumerate() {
            let mut pow = alpha;
            for &c in &self.coeffs[i] {
                fixed_sum += c * pow;
                pow *= alpha;
            }
        }
        let tail_sum: Ext5 = if rem == 0 {
            Ext5::ZERO
        } else {
            let w_tail = ext5_from_base(Val::from_u64(1u64 << (rem - 1)));
            let s: Ext5 = self.coeffs[j + 1..]
                .iter()
                .flat_map(|row| row.iter().copied())
                .fold(Ext5::ZERO, |a, b| a + b);
            w_tail * s
        };
        let mut poly = vec![Ext5::ZERO; self.degree + 1];
        poly[0] = w_cur * fixed_sum + tail_sum;
        for (k, &c) in self.coeffs[j].iter().enumerate() {
            poly[k + 1] = w_cur * c;
        }
        poly
    }

    /// Evaluates `g(point)` directly.
    pub fn eval(&self, point: &[Ext5]) -> Ext5 {
        assert_eq!(point.len(), self.num_vars);
        let mut acc = self.g0;
        for (j, &x) in point.iter().enumerate() {
            let mut pow = x;
            for &c in &self.coeffs[j] {
                acc += c * pow;
                pow *= x;
            }
        }
        acc
    }

    /// Serializes all `1 + num_vars * degree` coefficients (for commitment hashing).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity((1 + self.num_vars * self.degree) * 40);
        out.extend_from_slice(&ext5_to_le_bytes(self.g0));
        for row in &self.coeffs {
            for &c in row {
                out.extend_from_slice(&ext5_to_le_bytes(c));
            }
        }
        out
    }

    /// Commits `g` under a fresh `64 B` salt with `WHIR_ZK_LEAF`.
    pub fn commit_salted(&self, salt: &[u8; 64]) -> crate::field_ext5::Digest64 {
        crate::merkle::hash_leaf_zk(salt, &self.to_bytes())
    }
}

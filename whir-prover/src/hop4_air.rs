//! 1-tree `pre`-free Hop-4 sumcheck-for-AIR + genuine GKR Rational LogUp over
//! `whir-prover` (`N = 2^20`, `C = 20` base-field columns, `k = 3`, `fln = 8`,
//! `qpow = 28`, `v7-J` & `CDHZ25` `< 500 KiB` in BOTH transparent and `v7-zk`!).
//!
//! ## Security guarantees (closes `P0-1.1`, `P0-1.2`, `P1-1.1`, and `P0-1.A`):
//! 1. **Commit `root_0` FIRST:** all `C = 20` witness columns (MSB-blinded in ZK
//!    mode, together with the 5 base columns of `g_ext`) are committed in `root_0`
//!    and absorbed into the Hop-4 transcript BEFORE sampling any LogUp (`α_lu`) or
//!    AIR (`τ, ζ`) challenges.
//! 2. **Genuine GKR Rational LogUp (`P1-1.1`) + ZK-GKR (`P0-1.A`, `P2-1`):**
//!    - Proves `Σ_{x ∈ {0,1}^m} (1 / (α_lu - q(x)) - m(x) / (α_lu - t(x))) = 0` with
//!      `∏_x (α_lu - q(x))(α_lu - t(x)) != 0` via a binary fractional-addition GKR tree.
//!    - In ZK mode (`prove_hop4_zk`), ZERO raw witness data is revealed anywhere in
//!      `air_section` (achieving exact `tvDist = 0` conditioned on non-zero Fiat-Shamir
//!      challenges `y_0, y_{l+1}, z_m, zook_rho != 0`, and unconditional
//!      `tvDist <= (m + 3) / p^5 ≈ 2^-315`, matching `WhirZk.lean`'s `hρ : ρ ≠ 0`):
//!      * `α_lu ∉ Fp` is checked (so `α_lu - q(x) ≠ 0` and `α_lu - t(x) ≠ 0` holds
//!        unconditionally for all base-field `q, t` without exposing raw `den_0`);
//!      * `v_den_0 = (1 - y_0) * den_0 + y_0 * r_{d,0}` is uniformly blinded (`tvDist = 0`
//!        for `y_0 != 0`; verifier rejects `y_0 == 1`, and `Pr[y_0 = 0] = 1/p^5`);
//!      * Every GKR layer `l ∈ [0, m)` lifts to an `(l + 1)`-round degree-3 sumcheck
//!        over `(x_0..x_{l-1}, y)` masked by a fresh ZOOK polynomial `G_l` committed
//!        inside `g_ext[N .. 2N]` (`root_0`), emitting ONLY uniformly blinded layer
//!        quads `[n̂0, n̂1, d̂0, d̂1] = (1 - y_{l+1}) * raw + y_{l+1} * fresh_r`
//!        (`tvDist = 0` conditioned on `y_{l+1} != 0`);
//!      * All mask spillover terms `y_l * (R_num,l + λ_l R_den,l)` cancel via committed
//!        `offset_l = ∑ G_l - spill_l`, and all `2m + 2` linear functionals on `g_ext`
//!        are batched under random `η` and cryptographically authenticated inside
//!        WHIR-ZK via ONE `ExtraMaskOpening` (zero extra columns, zero extra trees!).
//! 3. **ZK Outer AIR Sumcheck (`P0-1.A`, `P2-1`):**
//!    In ZK mode, the outer AIR + LogUp-leaf sumcheck runs over all `m + 1` variables
//!    `(x_0..x_{m-1}, x_m)` with `(1 - x_m)` selecting the witness half (`x_m = 0`),
//!    masked by committed `g_air` in `g_ext`. At the final challenge `z_ext = (z_lo, z_m)`
//!    (verifier rejects `z_m == 1`; `tvDist = 0` conditioned on `z_m != 0`, unconditional
//!    `tvDist <= (m + 3) / p^5 ≈ 2^-315`), ONLY the MSB-blinded evaluations
//!    `col_evals_ext[c] = P̃_{c,ext}(z_lo, z_m) = (1 - z_m) * P̃_c(z_lo) + z_m * R̃_c(z_lo)`
//!    are transmitted and opened directly by WHIR-ZK at `(z_lo, z_m)` — raw unblinded
//!    `P̃_c(z_lo)` is NEVER transmitted!

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
use rayon::prelude::*;

use crate::WhirBackend;
use crate::field_ext5::{Digest64, Ext5, Val, ext5_from_base, ext5_from_coeffs};
use crate::sumcheck::{
    ZookMaskPoly, eq_eval, eq_table, fold_lsb_once, fold_pair, interpolate_small_nodes,
    recv_sumcheck_poly, send_sumcheck_poly,
};
use crate::transcript::{WhirChallenger, WhirDomain, build_whir_init_seed};
use crate::whir::{
    WhirParams, WhirProofStats, commit_base_oracle, prove_whir_precommitted, verify_whir_multi,
};
use crate::wire::{HEADER_TRANSPARENT, HEADER_ZK, ProofReader, ProofWriter, WireError};
use crate::zook::{
    ExtraMaskOpening, commit_zk_oracle, prove_whir_zk_precommitted, verify_whir_zk_with_weight,
};

/// Public instance descriptor for a Hop-4 1-tree `pre`-free AIR + GKR-LogUp proof.
#[derive(Clone, Debug)]
pub struct Hop4Instance {
    pub params: WhirParams,
}

/// 20-column base-field witness (`C = 20`, length `N = 2^log_n` each).
#[derive(Clone, Debug)]
pub struct Hop4Witness {
    pub cols: Vec<Vec<Val>>,
}

impl Hop4Witness {
    /// Generates a valid deterministic `C = 20, N = 2^log_n` witness satisfying
    /// all 4 degree-2 AIR constraints (`c_i = a_i * b_i + d_i`), exact multiset
    /// equality (`t(x) = q(x xor 1)` permutation), multiplicity `m(x) = 1`, and
    /// auxiliary check `h(x) = q(x) + d_0(x)`.
    pub fn generate_valid(log_n: usize, num_cols: usize) -> Self {
        Self::generate_valid_with_seed(log_n, num_cols, 0)
    }

    /// Generates a valid deterministic `C = 20, N = 2^log_n` witness parameterized
    /// by `seed` (producing distinct secret columns & lookup multisets for distinct seeds).
    pub fn generate_valid_with_seed(log_n: usize, num_cols: usize, seed: u64) -> Self {
        assert_eq!(num_cols, 20, "Hop-4 prototype uses C = 20 columns");
        let n = 1usize << log_n;
        let mut cols: Vec<Vec<Val>> = (0..20).map(|_| vec![Val::ZERO; n]).collect();
        let (a0, rest) = cols.split_at_mut(1);
        let (a1, rest) = rest.split_at_mut(1);
        let (a2, rest) = rest.split_at_mut(1);
        let (a3, rest) = rest.split_at_mut(1);
        let (b0, rest) = rest.split_at_mut(1);
        let (b1, rest) = rest.split_at_mut(1);
        let (b2, rest) = rest.split_at_mut(1);
        let (b3, rest) = rest.split_at_mut(1);
        let (c0, rest) = rest.split_at_mut(1);
        let (c1, rest) = rest.split_at_mut(1);
        let (c2, rest) = rest.split_at_mut(1);
        let (c3, rest) = rest.split_at_mut(1);
        let (d0, rest) = rest.split_at_mut(1);
        let (d1, rest) = rest.split_at_mut(1);
        let (d2, rest) = rest.split_at_mut(1);
        let (d3, rest) = rest.split_at_mut(1);
        let (q, rest) = rest.split_at_mut(1);
        let (t, rest) = rest.split_at_mut(1);
        let (m, h) = rest.split_at_mut(1);

        let a_arr = [&mut a0[0], &mut a1[0], &mut a2[0], &mut a3[0]];
        let b_arr = [&mut b0[0], &mut b1[0], &mut b2[0], &mut b3[0]];
        let c_arr = [&mut c0[0], &mut c1[0], &mut c2[0], &mut c3[0]];
        let d_arr = [&mut d0[0], &mut d1[0], &mut d2[0], &mut d3[0]];

        let salt_a = seed.wrapping_mul(101);
        let salt_b = seed.wrapping_mul(211);
        let salt_d = seed.wrapping_mul(307);
        for i in 0..n {
            let x = i as u64;
            for k in 0..4 {
                let ak = Val::from_u64(
                    x.wrapping_mul(17 + k as u64)
                        .wrapping_add(3)
                        .wrapping_add(salt_a),
                );
                let bk = Val::from_u64(
                    x.wrapping_mul(31 + k as u64)
                        .wrapping_add(7)
                        .wrapping_add(salt_b),
                );
                let dk = Val::from_u64(
                    x.wrapping_mul(13 + k as u64)
                        .wrapping_add(11)
                        .wrapping_add(salt_d),
                );
                a_arr[k][i] = ak;
                b_arr[k][i] = bk;
                d_arr[k][i] = dk;
                c_arr[k][i] = ak * bk + dk;
            }
            let qi = a_arr[0][i];
            q[0][i] = qi;
            t[0][i ^ 1] = qi; // Permutation of `q`: exact rational LogUp balance!
            m[0][i] = Val::ONE;
            h[0][i] = qi + d_arr[0][i];
        }
        Self { cols }
    }
}

/// Combined end-to-end Hop-4 proof size & timing summary.
#[derive(Clone, Debug)]
pub struct Hop4ProofStats {
    pub total_bytes: usize,
    pub air_sumcheck_bytes: usize,
    pub whir_stats: WhirProofStats,
    pub prove_ms: f64,
    pub verify_ms: f64,
}

/// Evaluates the combined Hop-4 row-wise AIR constraint residual:
/// `Σ_{i=0..3} ζ^i (c_i - (a_i * b_i + d_i)) + ζ^4 (m - 1) + ζ^5 (h - (q + d_0))`.
#[inline]
fn eval_hop4_constraints(vals: &[Ext5; 20], zeta: Ext5) -> Ext5 {
    let mut acc = Ext5::ZERO;
    let mut zp = Ext5::ONE;
    for i in 0..4 {
        let gate = vals[8 + i] - (vals[i] * vals[4 + i] + vals[12 + i]);
        acc += zp * gate;
        zp *= zeta;
    }
    acc += zp * (vals[18] - Ext5::ONE);
    zp *= zeta;
    acc += zp * (vals[19] - (vals[16] + vals[12]));
    acc
}

/// Rational LogUp leaf numerator and denominator at a row/folded point:
/// `num = (α - t) - m * (α - q)`, `den = (α - q) * (α - t)`,
/// representing `1 / (α - q) - m / (α - t) = num / den`.
#[inline]
fn eval_logup_leaf(vals: &[Ext5; 20], alpha_lu: Ext5) -> (Ext5, Ext5) {
    let dq = alpha_lu - vals[16];
    let dt = alpha_lu - vals[17];
    let num = dt - vals[18] * dq;
    let den = dq * dt;
    (num, den)
}

/// Returns `true` iff `x ∈ Ext5` lies in the prime base field `Fp` (`c1..c4 == 0`).
/// When `alpha_lu ∉ Fp`, `alpha_lu - v != 0` holds unconditionally for every base-field
/// witness element `v ∈ Fp`, guaranteeing `den_0 != 0` without revealing `den_0`.
#[inline]
fn is_base_field_ext5(x: Ext5) -> bool {
    let s = BasedVectorSpace::<Val>::as_basis_coefficients_slice(&x);
    s[1] == Val::ZERO && s[2] == Val::ZERO && s[3] == Val::ZERO && s[4] == Val::ZERO
}

/// Builds the binary GKR rational-addition tree over `N = 2^log_n` leaves:
/// - `layers_num[log_n][x] = (α - t[x]) - m[x] * (α - q[x])`
/// - `layers_den[log_n][x] = (α - q[x]) * (α - t[x])`
/// - `layers_num[ℓ][i] = n_{2i} * d_{2i+1} + n_{2i+1} * d_{2i}`
/// - `layers_den[ℓ][i] = d_{2i} * d_{2i+1}`
fn build_gkr_logup_tree(
    q_col: &[Val],
    t_col: &[Val],
    m_col: &[Val],
    log_n: usize,
    alpha_lu: Ext5,
) -> (Vec<Vec<Ext5>>, Vec<Vec<Ext5>>) {
    let n = 1usize << log_n;
    let mut layers_num: Vec<Vec<Ext5>> = vec![Vec::new(); log_n + 1];
    let mut layers_den: Vec<Vec<Ext5>> = vec![Vec::new(); log_n + 1];

    let (leaf_num, leaf_den): (Vec<Ext5>, Vec<Ext5>) = (0..n)
        .into_par_iter()
        .map(|i| {
            let dq = alpha_lu - ext5_from_base(q_col[i]);
            let dt = alpha_lu - ext5_from_base(t_col[i]);
            let num = dt - ext5_from_base(m_col[i]) * dq;
            let den = dq * dt;
            (num, den)
        })
        .unzip();
    layers_num[log_n] = leaf_num;
    layers_den[log_n] = leaf_den;

    for l in (0..log_n).rev() {
        let len = 1usize << l;
        let prev_n = &layers_num[l + 1];
        let prev_d = &layers_den[l + 1];
        let (cur_n, cur_d): (Vec<Ext5>, Vec<Ext5>) = (0..len)
            .into_par_iter()
            .map(|i| {
                let n0 = prev_n[2 * i];
                let n1 = prev_n[2 * i + 1];
                let d0 = prev_d[2 * i];
                let d1 = prev_d[2 * i + 1];
                (n0 * d1 + n1 * d0, d0 * d1)
            })
            .unzip();
        layers_num[l] = cur_n;
        layers_den[l] = cur_d;
    }

    (layers_num, layers_den)
}

/* ============================================================================
 * Transparent GKR Rational LogUp & Outer AIR Sumcheck
 * ============================================================================ */

/// Proves the transparent `log_n`-layer binary GKR Rational LogUp reduction from
/// `(0, den_0)` at layer 0 down to `(v_num, v_den)` at leaf point `r_lu`.
#[allow(clippy::too_many_arguments)]
fn prove_gkr_logup_transparent(
    q_col: &[Val],
    t_col: &[Val],
    m_col: &[Val],
    log_n: usize,
    alpha_lu: Ext5,
    backend: WhirBackend,
    writer: &mut ProofWriter,
    ch: &mut WhirChallenger,
) -> (Vec<Ext5>, Ext5, Ext5) {
    let (layers_num, layers_den) = build_gkr_logup_tree(q_col, t_col, m_col, log_n, alpha_lu);
    let den_0 = layers_den[0][0];
    writer.push_ext5(den_0);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, den_0);

    let mut r_cur: Vec<Ext5> = Vec::with_capacity(log_n);
    let mut v_num = Ext5::ZERO;
    let mut v_den = den_0;

    for l in 0..log_n {
        let lam_l = ch.sample_ext5();
        let mut claim = v_num + lam_l * v_den;

        let (u_l, n0, n1, d0, d1) = if l == 0 {
            (
                Vec::new(),
                layers_num[1][0],
                layers_num[1][1],
                layers_den[1][0],
                layers_den[1][1],
            )
        } else {
            let len = 1usize << l;
            let mut e_num = Vec::with_capacity(len);
            let mut o_num = Vec::with_capacity(len);
            let mut e_den = Vec::with_capacity(len);
            let mut o_den = Vec::with_capacity(len);
            for i in 0..len {
                e_num.push(layers_num[l + 1][2 * i]);
                o_num.push(layers_num[l + 1][2 * i + 1]);
                e_den.push(layers_den[l + 1][2 * i]);
                o_den.push(layers_den[l + 1][2 * i + 1]);
            }

            let mut u_l = Vec::with_capacity(l);
            #[cfg(feature = "cuda")]
            let handled_on_gpu = if backend == WhirBackend::Cuda
                && len / 2 >= crate::cuda::GPU_SUMCHECK_MIN_PAIRS
            {
                let ctx = crate::cuda::CudaContext::default();
                let mut st = ctx
                    .init_hop4_gkr_state(&r_cur, &e_num, &o_num, &e_den, &o_den)
                    .expect("CUDA GKR state init failed");
                for _ in 0..l {
                    let evals = st.eval_round(lam_l).expect("CUDA GKR round failed");
                    let coeffs = interpolate_small_nodes(&evals);
                    let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, writer, ch);
                    claim = next_claim;
                    u_l.push(alpha);
                    st.fold_lsb(alpha).expect("CUDA GKR fold failed");
                }
                let (_eq_v, n0, n1, d0, d1) = st.finish_scalars().expect("CUDA GKR finish failed");
                Some((n0, n1, d0, d1))
            } else {
                None
            };
            #[cfg(not(feature = "cuda"))]
            let handled_on_gpu: Option<(Ext5, Ext5, Ext5, Ext5)> = {
                let _ = backend;
                None
            };

            if let Some((n0, n1, d0, d1)) = handled_on_gpu {
                (u_l, n0, n1, d0, d1)
            } else {
                let mut eq_l = eq_table(&r_cur);
                let mut cur_len = len;
                for _ in 0..l {
                    let evals = eval_gkr_layer_round(
                        &eq_l, &e_num, &o_num, &e_den, &o_den, lam_l, cur_len / 2,
                    );
                    let coeffs = interpolate_small_nodes(&evals);
                    let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, writer, ch);
                    claim = next_claim;
                    u_l.push(alpha);
                    eq_l = fold_lsb_once(&eq_l, alpha);
                    e_num = fold_lsb_once(&e_num, alpha);
                    o_num = fold_lsb_once(&o_num, alpha);
                    e_den = fold_lsb_once(&e_den, alpha);
                    o_den = fold_lsb_once(&o_den, alpha);
                    cur_len /= 2;
                }
                (u_l, e_num[0], o_num[0], e_den[0], o_den[0])
            }
        };

        let quad = [n0, n1, d0, d1];
        for &v in &quad {
            writer.push_ext5(v);
        }
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &quad);

        let b_l = ch.sample_ext5();
        let mut r_next = Vec::with_capacity(l + 1);
        r_next.push(b_l);
        r_next.extend_from_slice(&u_l);
        r_cur = r_next;
        v_num = fold_pair(n0, n1, b_l);
        v_den = fold_pair(d0, d1, b_l);
    }

    (r_cur, v_num, v_den)
}

/// Evaluates one degree-3 GKR fractional-addition sumcheck round at `t = 0, 1, 2, 3`.
fn eval_gkr_layer_round(
    eq_l: &[Ext5],
    e_num: &[Ext5],
    o_num: &[Ext5],
    e_den: &[Ext5],
    o_den: &[Ext5],
    lam_l: Ext5,
    pairs: usize,
) -> [Ext5; 4] {
    if pairs >= 2048 {
        (0..pairs)
            .into_par_iter()
            .map(|p| {
                let eq0 = eq_l[2 * p];
                let deq = eq_l[2 * p + 1] - eq0;
                let en0 = e_num[2 * p];
                let den_e = e_num[2 * p + 1] - en0;
                let on0 = o_num[2 * p];
                let don = o_num[2 * p + 1] - on0;
                let ed0 = e_den[2 * p];
                let ded = e_den[2 * p + 1] - ed0;
                let od0 = o_den[2 * p];
                let dod = o_den[2 * p + 1] - od0;
                let mut acc = [Ext5::ZERO; 4];
                for t in 0..4usize {
                    let tf = ext5_from_base(Val::from_u64(t as u64));
                    let eqt = eq0 + deq * tf;
                    let ent = en0 + den_e * tf;
                    let ont = on0 + don * tf;
                    let edt = ed0 + ded * tf;
                    let odt = od0 + dod * tf;
                    acc[t] = eqt * ((ent * odt + ont * edt) + lam_l * (edt * odt));
                }
                acc
            })
            .reduce(
                || [Ext5::ZERO; 4],
                |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]],
            )
    } else {
        let mut sum = [Ext5::ZERO; 4];
        for p in 0..pairs {
            let eq0 = eq_l[2 * p];
            let deq = eq_l[2 * p + 1] - eq0;
            let en0 = e_num[2 * p];
            let den_e = e_num[2 * p + 1] - en0;
            let on0 = o_num[2 * p];
            let don = o_num[2 * p + 1] - on0;
            let ed0 = e_den[2 * p];
            let ded = e_den[2 * p + 1] - ed0;
            let od0 = o_den[2 * p];
            let dod = o_den[2 * p + 1] - od0;
            for t in 0..4usize {
                let tf = ext5_from_base(Val::from_u64(t as u64));
                let eqt = eq0 + deq * tf;
                let ent = en0 + den_e * tf;
                let ont = on0 + don * tf;
                let edt = ed0 + ded * tf;
                let odt = od0 + dod * tf;
                sum[t] += eqt * ((ent * odt + ont * edt) + lam_l * (edt * odt));
            }
        }
        sum
    }
}

/// Verifies the transparent `log_n`-layer binary GKR Rational LogUp proof.
fn verify_gkr_logup_transparent(
    log_n: usize,
    reader: &mut ProofReader<'_>,
    ch: &mut WhirChallenger,
) -> Result<(Vec<Ext5>, Ext5, Ext5), WireError> {
    let den_0 = reader.read_ext5()?;
    if den_0 == Ext5::ZERO {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, den_0);

    let mut r_cur: Vec<Ext5> = Vec::with_capacity(log_n);
    let mut v_num = Ext5::ZERO;
    let mut v_den = den_0;

    for l in 0..log_n {
        let lam_l = ch.sample_ext5();
        let mut claim = v_num + lam_l * v_den;

        let mut u_l = Vec::with_capacity(l);
        for _ in 0..l {
            let (alpha, next_claim) = recv_sumcheck_poly(3, claim, reader, ch)?;
            claim = next_claim;
            u_l.push(alpha);
        }

        let quad = reader.read_ext5_vec(4)?;
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &quad);
        let (n0, n1, d0, d1) = (quad[0], quad[1], quad[2], quad[3]);

        let eq_v = if l == 0 {
            Ext5::ONE
        } else {
            eq_eval(&r_cur, &u_l)
        };
        let expected = eq_v * ((n0 * d1 + n1 * d0) + lam_l * (d0 * d1));
        if expected != claim {
            return Err(WireError::Hop4ConstraintMismatch);
        }

        let b_l = ch.sample_ext5();
        let mut r_next = Vec::with_capacity(l + 1);
        r_next.push(b_l);
        r_next.extend_from_slice(&u_l);
        r_cur = r_next;
        v_num = fold_pair(n0, n1, b_l);
        v_den = fold_pair(d0, d1, b_l);
    }

    Ok((r_cur, v_num, v_den))
}

struct OuterAirTransparentProveResult {
    z_point: Vec<Ext5>,
    air_section: Vec<u8>,
}

fn run_hop4_outer_prove_transparent(
    params: &WhirParams,
    cols: &[Vec<Val>],
    root0: &Digest64,
    backend: WhirBackend,
) -> OuterAirTransparentProveResult {
    let init_seed = build_whir_init_seed(
        HEADER_TRANSPARENT,
        &params.init_seed_scalars(0),
        &params.queries,
        &[],
        Ext5::ZERO,
    );
    let mut ch = WhirChallenger::new(&init_seed);
    let mut writer = ProofWriter::new(HEADER_TRANSPARENT);

    writer.push_digest64(root0);
    ch.observe_digest64(root0);

    let alpha_lu = ch.sample_ext5();
    let (r_lu, v_num, v_den) = prove_gkr_logup_transparent(
        &cols[16],
        &cols[17],
        &cols[18],
        params.log_n,
        alpha_lu,
        backend,
        &mut writer,
        &mut ch,
    );

    let tau = ch.sample_ext5_vec(params.log_n);
    let zeta = ch.sample_ext5();
    let lam_num = ch.sample_ext5();
    let lam_den = ch.sample_ext5();

    let n = 1usize << params.log_n;
    let mut claim = lam_num * v_num + lam_den * v_den;
    let mut z_point = Vec::with_capacity(params.log_n);

    #[cfg(feature = "cuda")]
    let col_evals_gpu = if backend == WhirBackend::Cuda {
        let ctx = crate::cuda::CudaContext::default();
        let mut st = ctx
            .init_hop4_air_state(&tau, &r_lu, cols)
            .expect("CUDA Hop-4 outer AIR state init failed");
        for _ in 0..params.log_n {
            let evals = st
                .eval_round(zeta, alpha_lu, lam_num, lam_den, Ext5::ONE)
                .expect("CUDA Hop-4 outer AIR round failed");
            let coeffs = interpolate_small_nodes(&evals);
            let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, &mut writer, &mut ch);
            claim = next_claim;
            z_point.push(alpha);
            st.fold_lsb(alpha).expect("CUDA Hop-4 outer AIR fold failed");
        }
        let (_eq_t, _eq_r, col_evals) = st.finish_scalars().expect("CUDA Hop-4 AIR finish failed");
        Some(col_evals)
    } else {
        None
    };
    #[cfg(not(feature = "cuda"))]
    let col_evals_gpu: Option<[Ext5; 20]> = None;

    let col_evals = if let Some(ev) = col_evals_gpu {
        ev
    } else {
        let mut eq_tau = eq_table(&tau);
        let mut eq_rlu = eq_table(&r_lu);
        let mut cur_cols: Vec<Vec<Ext5>> = cols
            .par_iter()
            .map(|col| col.iter().map(|&v| ext5_from_base(v)).collect())
            .collect();
        let mut cur_len = n;
        for _ in 0..params.log_n {
            let pairs = cur_len / 2;
            let evals = eval_air_outer_round(
                &eq_tau,
                &eq_rlu,
                &cur_cols,
                zeta,
                alpha_lu,
                lam_num,
                lam_den,
                Ext5::ONE,
                pairs,
            );
            let coeffs = interpolate_small_nodes(&evals);
            let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, &mut writer, &mut ch);
            claim = next_claim;
            z_point.push(alpha);

            eq_tau = fold_lsb_once(&eq_tau, alpha);
            eq_rlu = fold_lsb_once(&eq_rlu, alpha);
            cur_cols.par_iter_mut().for_each(|col| {
                *col = fold_lsb_once(col, alpha);
            });
            cur_len /= 2;
        }
        core::array::from_fn(|c| cur_cols[c][0])
    };

    for &ev in &col_evals {
        writer.push_ext5(ev);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &col_evals);

    OuterAirTransparentProveResult {
        z_point,
        air_section: writer.into_proof(),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_air_outer_round(
    eq_tau: &[Ext5],
    eq_rlu: &[Ext5],
    cur_cols: &[Vec<Ext5>],
    zeta: Ext5,
    alpha_lu: Ext5,
    lam_num: Ext5,
    lam_den: Ext5,
    lu_scale: Ext5,
    pairs: usize,
) -> [Ext5; 4] {
    (0..pairs)
        .into_par_iter()
        .map(|p| {
            let mut acc = [Ext5::ZERO; 4];
            let e0 = eq_tau[2 * p];
            let de = eq_tau[2 * p + 1] - e0;
            let l0 = eq_rlu[2 * p];
            let dl = eq_rlu[2 * p + 1] - l0;
            let mut c0 = [Ext5::ZERO; 20];
            let mut dc = [Ext5::ZERO; 20];
            for c in 0..20 {
                c0[c] = cur_cols[c][2 * p];
                dc[c] = cur_cols[c][2 * p + 1] - c0[c];
            }
            for t in 0..4usize {
                let tf = ext5_from_base(Val::from_u64(t as u64));
                let et = e0 + de * tf;
                let lt = l0 + dl * tf;
                let mut ct = [Ext5::ZERO; 20];
                for c in 0..20 {
                    ct[c] = c0[c] + dc[c] * tf;
                }
                let air_val = eval_hop4_constraints(&ct, zeta);
                let (lu_num, lu_den) = eval_logup_leaf(&ct, alpha_lu);
                acc[t] = et * air_val + lu_scale * lt * (lam_num * lu_num + lam_den * lu_den);
            }
            acc
        })
        .reduce(
            || [Ext5::ZERO; 4],
            |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]],
        )
}

struct OuterAirTransparentVerifyResult {
    root0: Digest64,
    z_point: Vec<Ext5>,
    col_evals: [Ext5; 20],
}

fn run_hop4_outer_verify_transparent(
    params: &WhirParams,
    air_bytes: &[u8],
) -> Result<OuterAirTransparentVerifyResult, WireError> {
    let mut reader = ProofReader::new(air_bytes, HEADER_TRANSPARENT)?;
    let init_seed = build_whir_init_seed(
        HEADER_TRANSPARENT,
        &params.init_seed_scalars(0),
        &params.queries,
        &[],
        Ext5::ZERO,
    );
    let mut ch = WhirChallenger::new(&init_seed);

    let root0 = reader.read_digest64()?;
    ch.observe_digest64(&root0);

    let alpha_lu = ch.sample_ext5();
    let (r_lu, v_num, v_den) = verify_gkr_logup_transparent(params.log_n, &mut reader, &mut ch)?;

    let tau = ch.sample_ext5_vec(params.log_n);
    let zeta = ch.sample_ext5();
    let lam_num = ch.sample_ext5();
    let lam_den = ch.sample_ext5();

    let mut claim = lam_num * v_num + lam_den * v_den;
    let mut z_point = Vec::with_capacity(params.log_n);
    for _ in 0..params.log_n {
        let (alpha, next_claim) = recv_sumcheck_poly(3, claim, &mut reader, &mut ch)?;
        claim = next_claim;
        z_point.push(alpha);
    }

    let eval_vec = reader.read_ext5_vec(20)?;
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &eval_vec);
    let mut col_evals = [Ext5::ZERO; 20];
    col_evals.copy_from_slice(&eval_vec);
    reader.finish()?;

    let eq_tau_z = eq_eval(&tau, &z_point);
    let eq_rlu_z = eq_eval(&r_lu, &z_point);
    let air_val = eval_hop4_constraints(&col_evals, zeta);
    let (lu_num, lu_den) = eval_logup_leaf(&col_evals, alpha_lu);
    let expected = eq_tau_z * air_val + eq_rlu_z * (lam_num * lu_num + lam_den * lu_den);
    if expected != claim {
        return Err(WireError::Hop4ConstraintMismatch);
    }

    Ok(OuterAirTransparentVerifyResult {
        root0,
        z_point,
        col_evals,
    })
}

/* ============================================================================
 * Zero-Knowledge Hop-4 GKR-LogUp + Outer AIR (`P0-1.A` / `P1-1` / `P2-1`)
 * Exact `tvDist = 0` conditioned on non-zero Fiat-Shamir challenges
 * (`y_0, y_{l+1}, z_m, zook_rho != 0`); unconditional `tvDist <= (m + 3)/p^5`.
 * ============================================================================ */

/// Deterministic slot allocation inside the MSB half `g_ext[N .. N + total_slots]`
/// of the WHIR-ZK committed masking polynomial `g_ext` (`root_0`):
/// - `[0]`: `r_{d,0}` (blinds `den_0` at layer 0)
/// - `[1 + 4*(l-1) .. +4]` (`1 <= l <= m`): `[rn0, rn1, rd0, rd1]` blinding quad for layer `l`
/// - `gkr_poly_off(l)` (`0 <= l < m`): `1 + 3*(l+1)` coeffs of degree-3 ZOOK mask `G_l`
/// - `air_poly_off()`: `1 + 3*(m+1)` coeffs of degree-3 ZOOK mask `g_air`
///
/// Total slots: `250` at `m = 10` (`<= 1024`), `795` at `m = 20` (`<= 1,048,576`).
#[derive(Clone, Copy, Debug)]
struct Hop4ZkMaskLayout {
    m: usize,
}

impl Hop4ZkMaskLayout {
    #[inline]
    fn new(log_n: usize) -> Self {
        Self { m: log_n }
    }

    #[inline]
    fn r_d0_off(&self) -> usize {
        0
    }

    #[inline]
    fn quad_off(&self, l: usize) -> usize {
        debug_assert!(1 <= l && l <= self.m);
        1 + 4 * (l - 1)
    }

    #[inline]
    fn gkr_poly_off(&self, l: usize) -> usize {
        debug_assert!(l < self.m);
        1 + 4 * self.m + l + 3 * (l * (l + 1) / 2)
    }

    #[inline]
    fn air_poly_off(&self) -> usize {
        1 + 4 * self.m + self.m + 3 * (self.m * (self.m + 1) / 2)
    }

    #[inline]
    fn total_slots(&self) -> usize {
        self.air_poly_off() + 1 + 3 * (self.m + 1)
    }
}

/// Internal helper validating Hop-4 ZK parameter budgets and returning the deterministic
/// MSB-half `g_ext` slot layout (`P1-1` hardened):
/// 1. `params.validate_zk()?` (structural + Round-0 per-column `q_0 * 2^k + 5 * (ood_samples + 2) <= 2^log_n`),
/// 2. `params.num_cols == 20`,
/// 3. Combined Round-0 + OOD + `ExtraMaskOpening` + `air_section`/`gkr_logup` slot budget:
///    `q_0 * 2^k + 5 * (ood_samples + 2) + total_slots <= 2^log_n` (enforcing BOTH the per-column
///    `Fp` blinding budget AND the `g_ext` MSB-half `Ext5` slot budget `5 * (q_0 * 2^k + ood_samples + 2 + total_slots) <= 5 * 2^log_n`),
/// 4. Terminal residual mixing bound: `2^(num_rounds * k) > total_slots`, guaranteeing that EVERY
///    coordinate of the plaintext WHIR terminal residual averages at least one unconsumed fresh
///    MSB blinding slot from `g_ext[N + total_slots .. 2N)`.
fn validate_hop4_zk_layout(params: &WhirParams) -> Result<Hop4ZkMaskLayout, WireError> {
    params.validate_zk()?;
    if params.num_cols != 20 {
        return Err(WireError::InvalidParams("Hop-4 ZK requires num_cols == 20"));
    }
    let n = 1u128 << params.log_n;
    let layout = Hop4ZkMaskLayout::new(params.log_n);
    let total_slots = layout.total_slots() as u128;
    if total_slots > n {
        return Err(WireError::InvalidParams(
            "Hop-4 ZK mask layout exceeds 2^log_n MSB slots",
        ));
    }
    let r0_fp_and_slots = (params.queries[0] as u128)
        .checked_mul(1u128 << params.folding_factor)
        .and_then(|v| {
            let ood_and_extra = (params.ood_samples as u128)
                .checked_add(2)?
                .checked_mul(5)?;
            v.checked_add(ood_and_extra)?.checked_add(total_slots)
        })
        .ok_or(WireError::InvalidParams("Hop-4 ZK blinding budget overflow"))?;
    if r0_fp_and_slots > n {
        return Err(WireError::InvalidParams(
            "Hop-4 ZK blinding budget violated: q_0 * 2^k + 5 * (ood_samples + 2) + total_slots > 2^log_n",
        ));
    }
    let fold_bits = params
        .num_rounds()
        .checked_mul(params.folding_factor)
        .ok_or(WireError::InvalidParams("Hop-4 ZK fold_bits overflow"))?;
    if fold_bits >= 128 || (1u128 << fold_bits) <= total_slots {
        return Err(WireError::InvalidParams(
            "Hop-4 ZK residual mixing violated: 2^(num_rounds * k) <= total_slots",
        ));
    }
    Ok(layout)
}

/// Validates Hop-4 ZK parameter budgets (`P1-1` hardened): checks `validate_zk()`,
/// `num_cols == 20`, the full per-column & `air_section`/`gkr_logup`/`ood_samples` mask budget,
/// and `2^(num_rounds * k) > total_slots` so every terminal residual coordinate mixes unconsumed
/// fresh MSB blinding slots.
pub fn validate_hop4_zk_params(params: &WhirParams) -> Result<(), WireError> {
    validate_hop4_zk_layout(params).map(|_| ())
}

fn add_zook_sum_weights(w_slots: &mut [Ext5], poly_off: usize, num_vars: usize, scale: Ext5) {
    debug_assert!(num_vars >= 1);
    let two_m = ext5_from_base(Val::from_u64(1u64 << num_vars));
    let two_m1 = ext5_from_base(Val::from_u64(1u64 << (num_vars - 1)));
    w_slots[poly_off] += scale * two_m;
    let coeff_count = 3 * num_vars;
    let s1 = scale * two_m1;
    for i in 1..=coeff_count {
        w_slots[poly_off + i] += s1;
    }
}

fn add_zook_eval_weights(w_slots: &mut [Ext5], poly_off: usize, point: &[Ext5], scale: Ext5) {
    w_slots[poly_off] += scale;
    for (j, &pj) in point.iter().enumerate() {
        let mut zp = pj;
        for e in 0..3usize {
            w_slots[poly_off + 1 + 3 * j + e] += scale * zp;
            zp *= pj;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn add_layer_rand_weights(
    w_slots: &mut [Ext5],
    layout: Hop4ZkMaskLayout,
    l: usize,
    r_l: &[Ext5],
    y_l: Ext5,
    lam_num: Ext5,
    lam_den: Ext5,
    scale: Ext5,
) {
    if l == 0 {
        w_slots[layout.r_d0_off()] += scale * y_l * lam_den;
    } else {
        let b = r_l[0];
        let omb = Ext5::ONE - b;
        let qoff = layout.quad_off(l);
        let sy = scale * y_l;
        w_slots[qoff] += sy * lam_num * omb;
        w_slots[qoff + 1] += sy * lam_num * b;
        w_slots[qoff + 2] += sy * lam_den * omb;
        w_slots[qoff + 3] += sy * lam_den * b;
    }
}

struct GkrZkLayerRecord {
    r_l: Vec<Ext5>,
    y_l: Ext5,
    lam_l: Ext5,
    offset_l: Ext5,
    u_l: Vec<Ext5>,
    y_next: Ext5,
    g_eval_l: Ext5,
}

#[allow(clippy::too_many_arguments)]
fn build_hop4_zk_mask_batch(
    layout: Hop4ZkMaskLayout,
    gkr_records: &[GkrZkLayerRecord],
    r_lu: &[Ext5],
    y_m: Ext5,
    lam_num: Ext5,
    lam_den: Ext5,
    offset_air: Ext5,
    z_ext: &[Ext5],
    mask_eval_air: Ext5,
    eta: Ext5,
) -> (Vec<Ext5>, Ext5) {
    let mut w_slots = vec![Ext5::ZERO; layout.total_slots()];
    let mut mask_comb = Ext5::ZERO;
    let mut eta_pow = Ext5::ONE;

    for (l, rec) in gkr_records.iter().enumerate() {
        // 1. `offset_l = G_l.hypercube_sum() - y_l * (R_num,l(r_l) + lam_l * R_den,l(r_l))`
        add_zook_sum_weights(&mut w_slots, layout.gkr_poly_off(l), l + 1, eta_pow);
        add_layer_rand_weights(
            &mut w_slots,
            layout,
            l,
            &rec.r_l,
            rec.y_l,
            Ext5::ONE,
            rec.lam_l,
            -eta_pow,
        );
        mask_comb += eta_pow * rec.offset_l;
        eta_pow *= eta;

        // 2. `g_eval_l = G_l(u_l ++ [y_next])`
        let mut pt_l = Vec::with_capacity(l + 1);
        pt_l.extend_from_slice(&rec.u_l);
        pt_l.push(rec.y_next);
        add_zook_eval_weights(&mut w_slots, layout.gkr_poly_off(l), &pt_l, eta_pow);
        mask_comb += eta_pow * rec.g_eval_l;
        eta_pow *= eta;
    }

    // 3. `offset_air = g_air.hypercube_sum() - y_m * (lam_num * R_num,m(r_lu) + lam_den * R_den,m(r_lu))`
    add_zook_sum_weights(&mut w_slots, layout.air_poly_off(), layout.m + 1, eta_pow);
    add_layer_rand_weights(
        &mut w_slots,
        layout,
        layout.m,
        r_lu,
        y_m,
        lam_num,
        lam_den,
        -eta_pow,
    );
    mask_comb += eta_pow * offset_air;
    eta_pow *= eta;

    // 4. `mask_eval_air = g_air(z_ext)`
    add_zook_eval_weights(&mut w_slots, layout.air_poly_off(), z_ext, eta_pow);
    mask_comb += eta_pow * mask_eval_air;

    (w_slots, mask_comb)
}

#[inline]
fn mask_coeff_from_ext_cols(ext_cols: &[Vec<Val>], num_cols: usize, idx: usize) -> Ext5 {
    ext5_from_coeffs([
        ext_cols[num_cols][idx],
        ext_cols[num_cols + 1][idx],
        ext_cols[num_cols + 2][idx],
        ext_cols[num_cols + 3][idx],
        ext_cols[num_cols + 4][idx],
    ])
}

#[inline]
fn read_oracle_quad(
    ext_cols: &[Vec<Val>],
    num_cols: usize,
    n: usize,
    qoff: usize,
) -> [Ext5; 4] {
    [
        mask_coeff_from_ext_cols(ext_cols, num_cols, n + qoff),
        mask_coeff_from_ext_cols(ext_cols, num_cols, n + qoff + 1),
        mask_coeff_from_ext_cols(ext_cols, num_cols, n + qoff + 2),
        mask_coeff_from_ext_cols(ext_cols, num_cols, n + qoff + 3),
    ]
}

fn read_oracle_zook_poly(
    ext_cols: &[Vec<Val>],
    num_cols: usize,
    n: usize,
    poly_off: usize,
    num_vars: usize,
) -> ZookMaskPoly {
    let len = 1 + 3 * num_vars;
    let slice: Vec<Ext5> = (0..len)
        .map(|i| mask_coeff_from_ext_cols(ext_cols, num_cols, n + poly_off + i))
        .collect();
    ZookMaskPoly::from_flat_slice(num_vars, 3, &slice)
}

/// Proves the ZK `log_n`-layer binary GKR Rational LogUp reduction (`tvDist = 0`
/// conditioned on non-zero Fiat-Shamir challenges `y_0, y_{l+1} != 0`; unconditional
/// `tvDist <= (m + 3) / p^5 ≈ 2^-315`):
/// - NEVER reveals raw `den_0`, raw GKR sumcheck polynomials, or raw `[n0, n1, d0, d1]` quads!
/// - Every layer's sumcheck is masked by committed `G_l` in `g_ext`, and every layer's quad
///   is blinded at a random `y_{l+1}` by fresh committed `(rn0, rn1, rd0, rd1)` in `g_ext`.
#[allow(clippy::too_many_arguments)]
fn prove_gkr_logup_zk(
    q_col: &[Val],
    t_col: &[Val],
    m_col: &[Val],
    log_n: usize,
    num_cols: usize,
    alpha_lu: Ext5,
    ext_cols: &[Vec<Val>],
    layout: Hop4ZkMaskLayout,
    backend: WhirBackend,
    writer: &mut ProofWriter,
    ch: &mut WhirChallenger,
) -> (Vec<Ext5>, Ext5, Ext5, Ext5, Vec<GkrZkLayerRecord>) {
    assert!(
        !is_base_field_ext5(alpha_lu),
        "alpha_lu unexpectedly landed in base field Fp"
    );
    let n = 1usize << log_n;
    let (layers_num, layers_den) = build_gkr_logup_tree(q_col, t_col, m_col, log_n, alpha_lu);

    let y_0 = ch.sample_ext5();
    let r_d0 = mask_coeff_from_ext_cols(ext_cols, num_cols, n + layout.r_d0_off());
    let mut v_num = Ext5::ZERO;
    let mut v_den = fold_pair(layers_den[0][0], r_d0, y_0);
    writer.push_ext5(v_den);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_den);

    let mut r_cur: Vec<Ext5> = Vec::with_capacity(log_n);
    let mut y_cur = y_0;
    let mut records = Vec::with_capacity(log_n);

    for l in 0..log_n {
        let lam_l = ch.sample_ext5();
        let g_l = read_oracle_zook_poly(ext_cols, num_cols, n, layout.gkr_poly_off(l), l + 1);
        let spill_l = if l == 0 {
            y_0 * lam_l * r_d0
        } else {
            let [rn0, rn1, rd0, rd1] = read_oracle_quad(ext_cols, num_cols, n, layout.quad_off(l));
            let b = r_cur[0];
            y_cur * (fold_pair(rn0, rn1, b) + lam_l * fold_pair(rd0, rd1, b))
        };
        let offset_l = g_l.hypercube_sum() - spill_l;
        writer.push_ext5(offset_l);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset_l);

        let mut claim = (v_num + lam_l * v_den) + offset_l;
        let scale_l = Ext5::ONE - y_cur;

        let (u_l, eq_val, n0, n1, d0, d1) = if l == 0 {
            (
                Vec::new(),
                Ext5::ONE,
                layers_num[1][0],
                layers_num[1][1],
                layers_den[1][0],
                layers_den[1][1],
            )
        } else {
            let len = 1usize << l;
            let mut e_num = Vec::with_capacity(len);
            let mut o_num = Vec::with_capacity(len);
            let mut e_den = Vec::with_capacity(len);
            let mut o_den = Vec::with_capacity(len);
            for i in 0..len {
                e_num.push(layers_num[l + 1][2 * i]);
                o_num.push(layers_num[l + 1][2 * i + 1]);
                e_den.push(layers_den[l + 1][2 * i]);
                o_den.push(layers_den[l + 1][2 * i + 1]);
            }

            let mut u_l = Vec::with_capacity(l);
            #[cfg(feature = "cuda")]
            let handled_on_gpu = if backend == WhirBackend::Cuda
                && len / 2 >= crate::cuda::GPU_SUMCHECK_MIN_PAIRS
            {
                let ctx = crate::cuda::CudaContext::default();
                let mut st = ctx
                    .init_hop4_gkr_state(&r_cur, &e_num, &o_num, &e_den, &o_den)
                    .expect("CUDA ZK-GKR state init failed");
                for j in 0..l {
                    let raw_evals = st.eval_round(lam_l).expect("CUDA ZK-GKR round failed");
                    let scaled_evals = [
                        scale_l * raw_evals[0],
                        scale_l * raw_evals[1],
                        scale_l * raw_evals[2],
                        scale_l * raw_evals[3],
                    ];
                    let mut coeffs = interpolate_small_nodes(&scaled_evals);
                    let gp = g_l.round_poly(j, &u_l);
                    for d in 0..=3 {
                        coeffs[d] += gp[d];
                    }
                    let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, writer, ch);
                    claim = next_claim;
                    u_l.push(alpha);
                    st.fold_lsb(alpha).expect("CUDA ZK-GKR fold failed");
                }
                Some(st.finish_scalars().expect("CUDA ZK-GKR finish failed"))
            } else {
                None
            };
            #[cfg(not(feature = "cuda"))]
            let handled_on_gpu: Option<(Ext5, Ext5, Ext5, Ext5, Ext5)> = {
                let _ = backend;
                None
            };

            if let Some((eq_v, n0, n1, d0, d1)) = handled_on_gpu {
                (u_l, eq_v, n0, n1, d0, d1)
            } else {
                let mut eq_l = eq_table(&r_cur);
                let mut cur_len = len;
                for j in 0..l {
                    let raw_evals = eval_gkr_layer_round(
                        &eq_l, &e_num, &o_num, &e_den, &o_den, lam_l, cur_len / 2,
                    );
                    let scaled_evals = [
                        scale_l * raw_evals[0],
                        scale_l * raw_evals[1],
                        scale_l * raw_evals[2],
                        scale_l * raw_evals[3],
                    ];
                    let mut coeffs = interpolate_small_nodes(&scaled_evals);
                    let gp = g_l.round_poly(j, &u_l);
                    for d in 0..=3 {
                        coeffs[d] += gp[d];
                    }
                    let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, writer, ch);
                    claim = next_claim;
                    u_l.push(alpha);
                    eq_l = fold_lsb_once(&eq_l, alpha);
                    e_num = fold_lsb_once(&e_num, alpha);
                    o_num = fold_lsb_once(&o_num, alpha);
                    e_den = fold_lsb_once(&e_den, alpha);
                    o_den = fold_lsb_once(&o_den, alpha);
                    cur_len /= 2;
                }
                (u_l, eq_l[0], e_num[0], o_num[0], e_den[0], o_den[0])
            }
        };

        // Extra blinding variable `y` round (`j = l`):
        let [rn0, rn1, rd0, rd1] = read_oracle_quad(ext_cols, num_cols, n, layout.quad_off(l + 1));
        let mut evals_y = [Ext5::ZERO; 4];
        for t in 0..4usize {
            let tf = ext5_from_base(Val::from_u64(t as u64));
            let n0t = fold_pair(n0, rn0, tf);
            let n1t = fold_pair(n1, rn1, tf);
            let d0t = fold_pair(d0, rd0, tf);
            let d1t = fold_pair(d1, rd1, tf);
            evals_y[t] = scale_l
                * eq_val
                * (Ext5::ONE - tf)
                * ((n0t * d1t + n1t * d0t) + lam_l * (d0t * d1t));
        }
        let mut coeffs_y = interpolate_small_nodes(&evals_y);
        let gp_y = g_l.round_poly(l, &u_l);
        for d in 0..=3 {
            coeffs_y[d] += gp_y[d];
        }
        let (y_next, claim_end) = send_sumcheck_poly(&coeffs_y, claim, writer, ch);

        let hn0 = fold_pair(n0, rn0, y_next);
        let hn1 = fold_pair(n1, rn1, y_next);
        let hd0 = fold_pair(d0, rd0, y_next);
        let hd1 = fold_pair(d1, rd1, y_next);
        let blinded_quad = [hn0, hn1, hd0, hd1];
        for &v in &blinded_quad {
            writer.push_ext5(v);
        }
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &blinded_quad);

        let gate_end = scale_l
            * eq_val
            * (Ext5::ONE - y_next)
            * ((hn0 * hd1 + hn1 * hd0) + lam_l * (hd0 * hd1));
        let g_eval_l = claim_end - gate_end;
        #[cfg(debug_assertions)]
        {
            let mut pt_l = u_l.clone();
            pt_l.push(y_next);
            let true_ge = g_l.eval(&pt_l);
            // Note: negative-control tests intentionally pass invalid witnesses where
            // `layers_num[0][0] != 0`, so `g_eval_l` only matches `true_ge` on valid witnesses.
            if layers_num[0][0] == Ext5::ZERO {
                debug_assert_eq!(g_eval_l, true_ge, "ZK-GKR layer {l} mask eval mismatch");
            }
        }

        records.push(GkrZkLayerRecord {
            r_l: r_cur.clone(),
            y_l: y_cur,
            lam_l,
            offset_l,
            u_l: u_l.clone(),
            y_next,
            g_eval_l,
        });

        let b_l = ch.sample_ext5();
        let mut r_next = Vec::with_capacity(l + 1);
        r_next.push(b_l);
        r_next.extend_from_slice(&u_l);
        r_cur = r_next;
        y_cur = y_next;
        v_num = fold_pair(hn0, hn1, b_l);
        v_den = fold_pair(hd0, hd1, b_l);
    }

    (r_cur, y_cur, v_num, v_den, records)
}

/// Verifies the ZK `log_n`-layer binary GKR Rational LogUp transcript and collects
/// the `2 * log_n` mask functional claims (`offset_l`, `g_eval_l`) to be authenticated
/// against `g_ext` committed in `root_0` via WHIR-ZK.
fn verify_gkr_logup_zk(
    log_n: usize,
    alpha_lu: Ext5,
    reader: &mut ProofReader<'_>,
    ch: &mut WhirChallenger,
) -> Result<(Vec<Ext5>, Ext5, Ext5, Ext5, Vec<GkrZkLayerRecord>), WireError> {
    if is_base_field_ext5(alpha_lu) {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    let y_0 = ch.sample_ext5();
    if y_0 == Ext5::ONE {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    let mut v_num = Ext5::ZERO;
    let mut v_den = reader.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_den);

    let mut r_cur: Vec<Ext5> = Vec::with_capacity(log_n);
    let mut y_cur = y_0;
    let mut records = Vec::with_capacity(log_n);

    for l in 0..log_n {
        let lam_l = ch.sample_ext5();
        let offset_l = reader.read_ext5()?;
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset_l);

        let mut claim = (v_num + lam_l * v_den) + offset_l;
        let mut u_l = Vec::with_capacity(l);
        for _ in 0..l {
            let (alpha, next_claim) = recv_sumcheck_poly(3, claim, reader, ch)?;
            claim = next_claim;
            u_l.push(alpha);
        }
        let (y_next, claim_end) = recv_sumcheck_poly(3, claim, reader, ch)?;
        if y_next == Ext5::ONE {
            return Err(WireError::Hop4ConstraintMismatch);
        }

        let quad = reader.read_ext5_vec(4)?;
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &quad);
        let (hn0, hn1, hd0, hd1) = (quad[0], quad[1], quad[2], quad[3]);

        let eq_v = if l == 0 {
            Ext5::ONE
        } else {
            eq_eval(&r_cur, &u_l)
        };
        let gate_end = (Ext5::ONE - y_cur)
            * eq_v
            * (Ext5::ONE - y_next)
            * ((hn0 * hd1 + hn1 * hd0) + lam_l * (hd0 * hd1));
        let g_eval_l = claim_end - gate_end;

        records.push(GkrZkLayerRecord {
            r_l: r_cur.clone(),
            y_l: y_cur,
            lam_l,
            offset_l,
            u_l: u_l.clone(),
            y_next,
            g_eval_l,
        });

        let b_l = ch.sample_ext5();
        let mut r_next = Vec::with_capacity(l + 1);
        r_next.push(b_l);
        r_next.extend_from_slice(&u_l);
        r_cur = r_next;
        y_cur = y_next;
        v_num = fold_pair(hn0, hn1, b_l);
        v_den = fold_pair(hd0, hd1, b_l);
    }

    Ok((r_cur, y_cur, v_num, v_den, records))
}

struct OuterAirZkProveResult {
    z_lo: Vec<Ext5>,
    z_m: Ext5,
    msb_weights: Vec<Ext5>,
    r_dots: [Ext5; 20],
    mask_comb: Ext5,
    air_section: Vec<u8>,
}

fn run_hop4_outer_prove_zk(
    params: &WhirParams,
    cols: &[Vec<Val>],
    ext_cols: &[Vec<Val>],
    root0: &Digest64,
    layout: Hop4ZkMaskLayout,
    backend: WhirBackend,
) -> OuterAirZkProveResult {
    let init_seed = build_whir_init_seed(
        HEADER_ZK,
        &params.init_seed_scalars(64),
        &params.queries,
        &[],
        Ext5::ZERO,
    );
    let mut ch = WhirChallenger::new(&init_seed);
    let mut writer = ProofWriter::new(HEADER_ZK);

    // 1. Bind `root0` FIRST before squeezing any LogUp / AIR challenges!
    writer.push_digest64(root0);
    ch.observe_digest64(root0);

    // 2. ZK-GKR Rational LogUp (`P0-1.A` Leak 1 closed; `tvDist = 0` for non-zero challenges!).
    let alpha_lu = ch.sample_ext5();
    let (r_lu, y_m, v_num, v_den, gkr_records) = prove_gkr_logup_zk(
        &cols[16],
        &cols[17],
        &cols[18],
        params.log_n,
        params.num_cols,
        alpha_lu,
        ext_cols,
        layout,
        backend,
        &mut writer,
        &mut ch,
    );

    // 3. Outer `(m + 1)`-round AIR + LogUp-leaf sumcheck challenges.
    let tau = ch.sample_ext5_vec(params.log_n);
    let zeta = ch.sample_ext5();
    let lam_num = ch.sample_ext5();
    let lam_den = ch.sample_ext5();

    let n = 1usize << params.log_n;
    let g_air = read_oracle_zook_poly(
        ext_cols,
        params.num_cols,
        n,
        layout.air_poly_off(),
        params.log_n + 1,
    );
    let [rn0_m, rn1_m, rd0_m, rd1_m] =
        read_oracle_quad(ext_cols, params.num_cols, n, layout.quad_off(params.log_n));
    let spill_air = y_m
        * (lam_num * fold_pair(rn0_m, rn1_m, r_lu[0]) + lam_den * fold_pair(rd0_m, rd1_m, r_lu[0]));
    let offset_air = g_air.hypercube_sum() - spill_air;
    writer.push_ext5(offset_air);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset_air);

    let scale_m = Ext5::ONE - y_m;
    let mut claim = (lam_num * v_num + lam_den * v_den) + offset_air;

    // Rounds `0..m-1`: witness half (`x_m = 0`) is the only non-zero half of `(1 - x_m)`.
    let mut z_lo = Vec::with_capacity(params.log_n);

    #[cfg(feature = "cuda")]
    let air_gpu_result = if backend == WhirBackend::Cuda {
        let ctx = crate::cuda::CudaContext::default();
        let mut st = ctx
            .init_hop4_air_state(&tau, &r_lu, cols)
            .expect("CUDA Hop-4 ZK outer AIR state init failed");
        for j in 0..params.log_n {
            let evals = st
                .eval_round(zeta, alpha_lu, lam_num, lam_den, scale_m)
                .expect("CUDA Hop-4 ZK outer AIR round failed");
            let mut coeffs = interpolate_small_nodes(&evals);
            let gp = g_air.round_poly(j, &z_lo);
            for d in 0..=3 {
                coeffs[d] += gp[d];
            }
            let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, &mut writer, &mut ch);
            claim = next_claim;
            z_lo.push(alpha);
            st.fold_lsb(alpha).expect("CUDA Hop-4 ZK outer AIR fold failed");
        }
        let (eq_tau_z, eq_rlu_z, p_evals) =
            st.finish_scalars().expect("CUDA Hop-4 ZK AIR finish failed");
        let r_evals = ctx
            .compute_hop4_zk_rand_evals(ext_cols, &z_lo)
            .expect("CUDA Hop-4 ZK r_evals failed");
        Some((eq_tau_z, eq_rlu_z, p_evals, r_evals))
    } else {
        None
    };
    #[cfg(not(feature = "cuda"))]
    let air_gpu_result: Option<(Ext5, Ext5, [Ext5; 20], [Ext5; 20])> = None;

    let (eq_tau_z, eq_rlu_z, p_evals, r_evals) = if let Some(res) = air_gpu_result {
        res
    } else {
        let mut eq_tau = eq_table(&tau);
        let mut eq_rlu = eq_table(&r_lu);
        let mut cur_cols: Vec<Vec<Ext5>> = cols
            .par_iter()
            .map(|col| col.iter().map(|&v| ext5_from_base(v)).collect())
            .collect();
        let mut cur_len = n;
        for j in 0..params.log_n {
            let evals = eval_air_outer_round(
                &eq_tau,
                &eq_rlu,
                &cur_cols,
                zeta,
                alpha_lu,
                lam_num,
                lam_den,
                scale_m,
                cur_len / 2,
            );
            let mut coeffs = interpolate_small_nodes(&evals);
            let gp = g_air.round_poly(j, &z_lo);
            for d in 0..=3 {
                coeffs[d] += gp[d];
            }
            let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, &mut writer, &mut ch);
            claim = next_claim;
            z_lo.push(alpha);

            eq_tau = fold_lsb_once(&eq_tau, alpha);
            eq_rlu = fold_lsb_once(&eq_rlu, alpha);
            cur_cols.par_iter_mut().for_each(|col| {
                *col = fold_lsb_once(col, alpha);
            });
            cur_len /= 2;
        }

        let eq_tau_z = eq_tau[0];
        let eq_rlu_z = eq_rlu[0];
        let p_evals: [Ext5; 20] = core::array::from_fn(|c| cur_cols[c][0]);

        // Compute random-half evaluations `R̃_c(z_lo)` for the extra MSB round `j = m`!
        let eq_zlo = eq_table(&z_lo);
        let r_evals: [Ext5; 20] = core::array::from_fn(|c| {
            ext_cols[c][n..2 * n]
                .par_iter()
                .zip(eq_zlo.par_iter())
                .map(|(&v, &e)| ext5_from_base(v) * e)
                .reduce(|| Ext5::ZERO, |a, b| a + b)
        });
        (eq_tau_z, eq_rlu_z, p_evals, r_evals)
    };

    // Extra MSB blinding round `j = m` (`x_m` variable):
    let mut evals_m = [Ext5::ZERO; 4];
    for t in 0..4usize {
        let tf = ext5_from_base(Val::from_u64(t as u64));
        let mut ct = [Ext5::ZERO; 20];
        for c in 0..20 {
            ct[c] = fold_pair(p_evals[c], r_evals[c], tf);
        }
        let air_val = eval_hop4_constraints(&ct, zeta);
        let (lu_num, lu_den) = eval_logup_leaf(&ct, alpha_lu);
        evals_m[t] = (Ext5::ONE - tf)
            * (eq_tau_z * air_val + scale_m * eq_rlu_z * (lam_num * lu_num + lam_den * lu_den));
    }
    let mut coeffs_m = interpolate_small_nodes(&evals_m);
    let gp_m = g_air.round_poly(params.log_n, &z_lo);
    for d in 0..=3 {
        coeffs_m[d] += gp_m[d];
    }
    let (z_m, claim_air_end) = send_sumcheck_poly(&coeffs_m, claim, &mut writer, &mut ch);

    // Emit ONLY MSB-blinded evaluations `P̃_{c,ext}(z_lo, z_m)` (`P0-1.A` Leak 2 closed!).
    let mut col_evals_ext = [Ext5::ZERO; 20];
    for c in 0..20 {
        col_evals_ext[c] = fold_pair(p_evals[c], r_evals[c], z_m);
        writer.push_ext5(col_evals_ext[c]);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &col_evals_ext);

    let air_val_ext = eval_hop4_constraints(&col_evals_ext, zeta);
    let (lu_num_ext, lu_den_ext) = eval_logup_leaf(&col_evals_ext, alpha_lu);
    let expected_no_mask = (Ext5::ONE - z_m)
        * (eq_tau_z * air_val_ext
            + scale_m * eq_rlu_z * (lam_num * lu_num_ext + lam_den * lu_den_ext));
    let mask_eval_air = claim_air_end - expected_no_mask;

    let mut z_ext = Vec::with_capacity(params.log_n + 1);
    z_ext.extend_from_slice(&z_lo);
    z_ext.push(z_m);

    // Batch ALL `2m + 2` mask linear functionals under random `η` and compute `r_dots[0..20]`.
    let eta = ch.sample_ext5();
    let (msb_weights, mask_comb) = build_hop4_zk_mask_batch(
        layout,
        &gkr_records,
        &r_lu,
        y_m,
        lam_num,
        lam_den,
        offset_air,
        &z_ext,
        mask_eval_air,
        eta,
    );

    let mut r_dots = [Ext5::ZERO; 20];
    for c in 0..20 {
        let mut acc = Ext5::ZERO;
        for (off, &wt) in msb_weights.iter().enumerate() {
            acc += wt * ext5_from_base(ext_cols[c][n + off]);
        }
        r_dots[c] = acc;
        writer.push_ext5(r_dots[c]);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &r_dots);

    OuterAirZkProveResult {
        z_lo,
        z_m,
        msb_weights,
        r_dots,
        mask_comb,
        air_section: writer.into_proof(),
    }
}

struct OuterAirZkVerifyResult {
    root0: Digest64,
    z_lo: Vec<Ext5>,
    z_m: Ext5,
    col_evals_ext: [Ext5; 20],
    msb_weights: Vec<Ext5>,
    r_dots: [Ext5; 20],
    mask_comb: Ext5,
}

fn run_hop4_outer_verify_zk(
    params: &WhirParams,
    air_bytes: &[u8],
    layout: Hop4ZkMaskLayout,
) -> Result<OuterAirZkVerifyResult, WireError> {
    let mut reader = ProofReader::new(air_bytes, HEADER_ZK)?;
    let init_seed = build_whir_init_seed(
        HEADER_ZK,
        &params.init_seed_scalars(64),
        &params.queries,
        &[],
        Ext5::ZERO,
    );
    let mut ch = WhirChallenger::new(&init_seed);

    let root0 = reader.read_digest64()?;
    ch.observe_digest64(&root0);

    let alpha_lu = ch.sample_ext5();
    let (r_lu, y_m, v_num, v_den, gkr_records) =
        verify_gkr_logup_zk(params.log_n, alpha_lu, &mut reader, &mut ch)?;

    let tau = ch.sample_ext5_vec(params.log_n);
    let zeta = ch.sample_ext5();
    let lam_num = ch.sample_ext5();
    let lam_den = ch.sample_ext5();

    let offset_air = reader.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset_air);

    let mut claim = (lam_num * v_num + lam_den * v_den) + offset_air;
    let mut z_lo = Vec::with_capacity(params.log_n);
    for _ in 0..params.log_n {
        let (alpha, next_claim) = recv_sumcheck_poly(3, claim, &mut reader, &mut ch)?;
        claim = next_claim;
        z_lo.push(alpha);
    }
    let (z_m, claim_air_end) = recv_sumcheck_poly(3, claim, &mut reader, &mut ch)?;
    if z_m == Ext5::ONE {
        return Err(WireError::Hop4ConstraintMismatch);
    }

    let eval_vec = reader.read_ext5_vec(20)?;
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &eval_vec);
    let mut col_evals_ext = [Ext5::ZERO; 20];
    col_evals_ext.copy_from_slice(&eval_vec);

    let eq_tau_z = eq_eval(&tau, &z_lo);
    let eq_rlu_z = eq_eval(&r_lu, &z_lo);
    let air_val_ext = eval_hop4_constraints(&col_evals_ext, zeta);
    let (lu_num_ext, lu_den_ext) = eval_logup_leaf(&col_evals_ext, alpha_lu);
    let expected_no_mask = (Ext5::ONE - z_m)
        * (eq_tau_z * air_val_ext
            + (Ext5::ONE - y_m) * eq_rlu_z * (lam_num * lu_num_ext + lam_den * lu_den_ext));
    let mask_eval_air = claim_air_end - expected_no_mask;

    let mut z_ext = Vec::with_capacity(params.log_n + 1);
    z_ext.extend_from_slice(&z_lo);
    z_ext.push(z_m);

    let eta = ch.sample_ext5();
    let (msb_weights, mask_comb) = build_hop4_zk_mask_batch(
        layout,
        &gkr_records,
        &r_lu,
        y_m,
        lam_num,
        lam_den,
        offset_air,
        &z_ext,
        mask_eval_air,
        eta,
    );

    let rd_vec = reader.read_ext5_vec(20)?;
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &rd_vec);
    let mut r_dots = [Ext5::ZERO; 20];
    r_dots.copy_from_slice(&rd_vec);
    reader.finish()?;

    Ok(OuterAirZkVerifyResult {
        root0,
        z_lo,
        z_m,
        col_evals_ext,
        msb_weights,
        r_dots,
        mask_comb,
    })
}

/* ============================================================================
 * Envelope Packing & Public Hop-4 Entry Points
 * ============================================================================ */

/// Packs `(air_section, whir_proof)` into one length-prefixed envelope keeping
/// the exact 4-byte `Ix 0.6.0` header prefix `[0xF9, 0x04|0x05, 0x00, 0x06]`.
pub fn pack_hop4_envelope(air_section: &[u8], whir_proof: &[u8]) -> Vec<u8> {
    let header = &whir_proof[..4];
    let mut out = Vec::with_capacity(4 + 4 + (air_section.len() - 4) + (whir_proof.len() - 4));
    out.extend_from_slice(header);
    out.extend_from_slice(&(air_section.len() as u32).to_le_bytes());
    out.extend_from_slice(&air_section[4..]);
    out.extend_from_slice(&whir_proof[4..]);
    out
}

/// Unpacks `(air_section, whir_proof)` from a Hop-4 envelope, checking exact header.
pub fn unpack_hop4_envelope(
    envelope: &[u8],
    expected_header: [u8; 4],
) -> Result<(Vec<u8>, Vec<u8>), WireError> {
    if envelope.len() < 8 {
        return Err(WireError::TruncatedHeader);
    }
    let got: [u8; 4] = envelope[..4].try_into().unwrap();
    if got != expected_header {
        return Err(WireError::InvalidHeader {
            expected: expected_header,
            got,
        });
    }
    let air_len = u32::from_le_bytes(envelope[4..8].try_into().unwrap()) as usize;
    if air_len < 4 || envelope.len() < 8 + (air_len - 4) {
        return Err(WireError::ProofExhausted);
    }
    let air_body_len = air_len - 4;
    let mut air = Vec::with_capacity(air_len);
    air.extend_from_slice(&got);
    air.extend_from_slice(&envelope[8..8 + air_body_len]);
    let mut whir = Vec::with_capacity(4 + envelope.len() - 8 - air_body_len);
    whir.extend_from_slice(&got);
    whir.extend_from_slice(&envelope[8 + air_body_len..]);
    Ok((air, whir))
}

/// Proves a full 1-tree `pre`-free transparent Hop-4 AIR + GKR Rational LogUp + WHIR proof.
pub fn prove_hop4_transparent(
    instance: &Hop4Instance,
    witness: &Hop4Witness,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    let t0 = std::time::Instant::now();
    let oracle = commit_base_oracle(&instance.params, &witness.cols, true);
    let root0 = oracle.root0;
    let outer =
        run_hop4_outer_prove_transparent(&instance.params, &witness.cols, &root0, WhirBackend::Cpu);
    let (whir_proof, whir_root0, _targets, whir_stats) =
        prove_whir_precommitted(&instance.params, &witness.cols, oracle, &outer.z_point, true);
    assert_eq!(whir_root0, root0);
    let env = pack_hop4_envelope(&outer.air_section, &whir_proof);
    let stats = Hop4ProofStats {
        total_bytes: env.len(),
        air_sumcheck_bytes: outer.air_section.len(),
        whir_stats,
        prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
        verify_ms: 0.0,
    };
    (env, root0, stats)
}

/// Proves a full 1-tree `pre`-free transparent Hop-4 AIR + GKR Rational LogUp + WHIR proof
/// using the specified [`WhirBackend`].
pub fn prove_hop4_transparent_with_backend(
    instance: &Hop4Instance,
    witness: &Hop4Witness,
    backend: WhirBackend,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    match backend {
        WhirBackend::Cpu => prove_hop4_transparent(instance, witness),
        #[cfg(feature = "cuda")]
        WhirBackend::Cuda => prove_hop4_transparent_cuda(instance, witness),
    }
}

/// Proves a full 1-tree `pre`-free transparent Hop-4 AIR + GKR Rational LogUp + WHIR proof
/// on NVIDIA CUDA GPU, producing **100% bit-identical proof bytes** to [`prove_hop4_transparent`].
#[cfg(feature = "cuda")]
pub fn prove_hop4_transparent_cuda(
    instance: &Hop4Instance,
    witness: &Hop4Witness,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    let t0 = std::time::Instant::now();
    let ctx = crate::cuda::CudaContext::default();
    let oracle = ctx
        .commit_base_oracle(&instance.params, &witness.cols, true)
        .expect("CUDA commit_base_oracle failed");
    let root0 = oracle.root0;
    let outer = run_hop4_outer_prove_transparent(
        &instance.params,
        &witness.cols,
        &root0,
        WhirBackend::Cuda,
    );
    let (whir_proof, whir_root0, _targets, whir_stats) = ctx
        .prove_whir_precommitted(&instance.params, oracle, &outer.z_point, true)
        .expect("CUDA prove_whir_precommitted failed");
    assert_eq!(whir_root0, root0);
    let env = pack_hop4_envelope(&outer.air_section, &whir_proof);
    let stats = Hop4ProofStats {
        total_bytes: env.len(),
        air_sumcheck_bytes: outer.air_section.len(),
        whir_stats,
        prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
        verify_ms: 0.0,
    };
    (env, root0, stats)
}

/// Verifies a full 1-tree `pre`-free transparent Hop-4 AIR + GKR Rational LogUp + WHIR proof.
pub fn verify_hop4_transparent(
    instance: &Hop4Instance,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let t0 = std::time::Instant::now();
    instance.params.validate()?;
    let (air_section, whir_proof) = unpack_hop4_envelope(proof, HEADER_TRANSPARENT)?;
    let outer = run_hop4_outer_verify_transparent(&instance.params, &air_section)?;
    let whir_root0 = verify_whir_multi(
        &instance.params,
        &whir_proof,
        &outer.z_point,
        &outer.col_evals,
    )?;
    if whir_root0 != outer.root0 {
        return Err(WireError::MerkleMismatch);
    }
    Ok((outer.root0, t0.elapsed().as_secs_f64() * 1000.0))
}

/// Proves a full 1-tree `pre`-free hiding `v7-zk` Hop-4 AIR + ZK-GKR Rational LogUp +
/// MSB-blinded WHIR-ZK proof (`P0-1.A` closed: ZERO raw witness evaluations, ZERO raw
/// GKR `den_0` / quads / sumchecks, all `2m + 2` mask equations authenticated in `root_0`!).
pub fn prove_hop4_zk(
    instance: &Hop4Instance,
    witness: &Hop4Witness,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    let t0 = std::time::Instant::now();
    let layout = validate_hop4_zk_layout(&instance.params).expect("valid Hop-4 ZK params");
    let oracle = commit_zk_oracle(&instance.params, &witness.cols, true);
    let root0 = oracle.root0;
    let outer = run_hop4_outer_prove_zk(
        &instance.params,
        &witness.cols,
        &oracle.ext_cols,
        &root0,
        layout,
        WhirBackend::Cpu,
    );
    let extra = ExtraMaskOpening {
        msb_coord: outer.z_m,
        msb_weights: &outer.msb_weights,
        r_dots: &outer.r_dots,
        mask_eval: outer.mask_comb,
    };
    let (whir_proof, whir_root0, _targets, _mask_target, whir_stats) =
        prove_whir_zk_precommitted(&instance.params, oracle, &outer.z_lo, Some(extra), true);
    assert_eq!(whir_root0, root0);
    let env = pack_hop4_envelope(&outer.air_section, &whir_proof);
    let stats = Hop4ProofStats {
        total_bytes: env.len(),
        air_sumcheck_bytes: outer.air_section.len(),
        whir_stats,
        prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
        verify_ms: 0.0,
    };
    (env, root0, stats)
}

/// Proves a full 1-tree `pre`-free hiding `v7-zk` Hop-4 AIR + ZK-GKR Rational LogUp +
/// MSB-blinded WHIR-ZK proof using the specified [`WhirBackend`].
pub fn prove_hop4_zk_with_backend(
    instance: &Hop4Instance,
    witness: &Hop4Witness,
    backend: WhirBackend,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    match backend {
        WhirBackend::Cpu => prove_hop4_zk(instance, witness),
        #[cfg(feature = "cuda")]
        WhirBackend::Cuda => prove_hop4_zk_cuda(instance, witness),
    }
}

/// Proves a full 1-tree `pre`-free hiding `v7-zk` Hop-4 AIR + ZK-GKR Rational LogUp +
/// MSB-blinded WHIR-ZK proof on NVIDIA CUDA GPU, preserving every `P0-1.A`
/// zero-plaintext-witness-leakage invariant and `< 500 KiB` ZK proof format.
#[cfg(feature = "cuda")]
pub fn prove_hop4_zk_cuda(
    instance: &Hop4Instance,
    witness: &Hop4Witness,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    let t0 = std::time::Instant::now();
    let layout = validate_hop4_zk_layout(&instance.params).expect("valid Hop-4 ZK params");
    let ctx = crate::cuda::CudaContext::default();
    let oracle = ctx
        .commit_zk_oracle(&instance.params, &witness.cols, true)
        .expect("CUDA commit_zk_oracle failed");
    let root0 = oracle.root0;
    let outer = run_hop4_outer_prove_zk(
        &instance.params,
        &witness.cols,
        &oracle.ext_cols,
        &root0,
        layout,
        WhirBackend::Cuda,
    );
    let extra = ExtraMaskOpening {
        msb_coord: outer.z_m,
        msb_weights: &outer.msb_weights,
        r_dots: &outer.r_dots,
        mask_eval: outer.mask_comb,
    };
    let (whir_proof, whir_root0, _targets, _mask_target, whir_stats) = ctx
        .prove_whir_zk_precommitted(&instance.params, oracle, &outer.z_lo, Some(extra), true)
        .expect("CUDA prove_whir_zk_precommitted failed");
    assert_eq!(whir_root0, root0);
    let env = pack_hop4_envelope(&outer.air_section, &whir_proof);
    let stats = Hop4ProofStats {
        total_bytes: env.len(),
        air_sumcheck_bytes: outer.air_section.len(),
        whir_stats,
        prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
        verify_ms: 0.0,
    };
    (env, root0, stats)
}

/// Verifies a full 1-tree `pre`-free hiding `v7-zk` Hop-4 AIR + ZK-GKR Rational LogUp +
/// MSB-blinded WHIR-ZK proof (cryptographically verifying BOTH blinded `col_evals_ext`
/// and all `2m + 2` batched ZK-GKR/AIR mask equations against `root_0`!).
pub fn verify_hop4_zk(
    instance: &Hop4Instance,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let t0 = std::time::Instant::now();
    let layout = validate_hop4_zk_layout(&instance.params)?;
    let (air_section, whir_proof) = unpack_hop4_envelope(proof, HEADER_ZK)?;
    let outer = run_hop4_outer_verify_zk(&instance.params, &air_section, layout)?;
    let extra = ExtraMaskOpening {
        msb_coord: outer.z_m,
        msb_weights: &outer.msb_weights,
        r_dots: &outer.r_dots,
        mask_eval: outer.mask_comb,
    };
    let (whir_root0, _mask_target) = verify_whir_zk_with_weight(
        &instance.params,
        &whir_proof,
        &outer.z_lo,
        &outer.col_evals_ext,
        Some(extra),
    )?;
    if whir_root0 != outer.root0 {
        return Err(WireError::MerkleMismatch);
    }
    Ok((outer.root0, t0.elapsed().as_secs_f64() * 1000.0))
}

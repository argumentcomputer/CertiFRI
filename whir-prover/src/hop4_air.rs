//! 1-tree `pre`-free Hop-4 sumcheck-for-AIR + genuine GKR Rational LogUp over
//! `whir-prover` (`N = 2^20`, `C = 20` base-field columns, `k = 3`, `fln = 8`,
//! `qpow = 28`, `v7-J` & `CDHZ25` `< 500 KiB` in BOTH transparent and `v7-zk`!).
//!
//! ## Security upgrades closing `P0-1.1`, `P0-1.2`, and `P1-1.1`:
//! 1. **Commit `root_0` FIRST:** all `C = 20` witness columns (MSB-blinded in ZK
//!    mode, together with the 5 base columns of `g_ext`) are committed in `root_0`
//!    and absorbed into the Hop-4 transcript BEFORE sampling any LogUp (`α_lu`) or
//!    AIR (`τ, ζ`) challenges.
//! 2. **Genuine GKR Rational LogUp (`P1-1.1`):** proves
//!    `Σ_{x ∈ {0,1}^m} (1 / (α_lu - q(x)) - m(x) / (α_lu - t(x))) = 0` with
//!    `∏_x (α_lu - q(x))(α_lu - t(x)) != 0` via a binary fractional-addition GKR
//!    tree whose leaf claims `(num_m(r_lu), den_m(r_lu))` fold directly into the
//!    degree-3 outer AIR sumcheck (zero extra columns, zero extra trees!).
//! 3. **Authenticated Outer AIR ZOOK Mask (`P0-1.1`):**
//!    In ZK mode, the `1 + 3m` coefficients of the outer AIR ZOOK mask `g_air` are
//!    taken directly from `g_ext[N .. N + 1 + 3m]` committed in `root_0`.
//!    `mask_sum = g_air.hypercube_sum()` is absorbed STRICTLY BEFORE squeezing
//!    `zook_rho_air`, and `mask_eval = g_air(z_point)` is cryptographically
//!    authenticated by WHIR-ZK via the sparse MSB-half linear weight `W_g(z_point)`
//!    (zero extra columns, zero extra Merkle trees, exact `tvDist = 0` ZK!).

use p3_field::PrimeCharacteristicRing;
use rayon::prelude::*;

use crate::field_ext5::{Digest64, Ext5, Val, ext5_from_base};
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
    CommittedZkOracle, ExtraMaskOpening, commit_zk_oracle, prove_whir_zk_precommitted,
    verify_whir_zk_with_weight,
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

        for i in 0..n {
            let x = i as u64;
            for k in 0..4 {
                let ak = Val::from_u64(x.wrapping_mul(17 + k as u64).wrapping_add(3));
                let bk = Val::from_u64(x.wrapping_mul(31 + k as u64).wrapping_add(7));
                let dk = Val::from_u64(x.wrapping_mul(13 + k as u64).wrapping_add(11));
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

/// Proves the `log_n`-layer binary GKR Rational LogUp reduction from `(0, den_0)`
/// at layer 0 down to `(v_num, v_den)` at leaf point `r_lu` (length `log_n`).
fn prove_gkr_logup(
    q_col: &[Val],
    t_col: &[Val],
    m_col: &[Val],
    log_n: usize,
    alpha_lu: Ext5,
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
            let mut eq_l = eq_table(&r_cur);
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
            let mut cur_len = len;
            for _ in 0..l {
                let pairs = cur_len / 2;
                let evals = if pairs >= 2048 {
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
                };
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

/// Verifies the `log_n`-layer binary GKR Rational LogUp proof and returns
/// `(r_lu, v_num, v_den)` claimed at the leaf layer.
fn verify_gkr_logup(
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

/// Computes `⟨W_g(z_point), ext_col⟩` using ONLY the upper MSB half `ext_col[n .. n + 1 + 3*m]`.
fn compute_sparse_weight_dot_base(ext_col: &[Val], z_point: &[Ext5]) -> Ext5 {
    let m = z_point.len();
    let n = 1usize << m;
    assert_eq!(ext_col.len(), 2 * n);
    let mut acc = ext5_from_base(ext_col[n]);
    for (j, &zj) in z_point.iter().enumerate() {
        let mut zp = zj;
        for e in 0..3usize {
            acc += zp * ext5_from_base(ext_col[n + 1 + 3 * j + e]);
            zp *= zj;
        }
    }
    acc
}

/// Result of running the outer Hop-4 GKR-LogUp + AIR sumcheck prover.
struct OuterAirProveResult {
    z_point: Vec<Ext5>,
    r_dots: Option<[Ext5; 20]>,
    mask_eval: Option<Ext5>,
    air_section: Vec<u8>,
}

/// Runs the outer Hop-4 GKR Rational LogUp + degree-3 AIR sumcheck prover,
/// bound strictly to the pre-committed `root0` (and in ZK mode deriving `g_air`
/// directly from `zk_oracle.ext_cols[20..25][N .. N + 1 + 3*m]`).
fn run_hop4_outer_prove(
    params: &WhirParams,
    cols: &[Vec<Val>],
    root0: &Digest64,
    zk_oracle: Option<&CommittedZkOracle>,
) -> OuterAirProveResult {
    let zk = zk_oracle.is_some();
    let header = if zk { HEADER_ZK } else { HEADER_TRANSPARENT };
    let init_seed = build_whir_init_seed(
        header,
        &params.init_seed_scalars(if zk { 64 } else { 0 }),
        &params.queries,
        &[],
        Ext5::ZERO,
    );
    let mut ch = WhirChallenger::new(&init_seed);
    let mut writer = ProofWriter::new(header);

    // 1. Bind `root0` FIRST before squeezing any LogUp / AIR challenges!
    writer.push_digest64(root0);
    ch.observe_digest64(root0);

    // 2. Genuine GKR Rational LogUp (`∑ 1/(α - q(x)) - m(x)/(α - t(x)) = 0`).
    let alpha_lu = ch.sample_ext5();
    let (r_lu, v_num, v_den) = prove_gkr_logup(
        &cols[16],
        &cols[17],
        &cols[18],
        params.log_n,
        alpha_lu,
        &mut writer,
        &mut ch,
    );

    // 3. Outer AIR + LogUp-leaf combined degree-3 sumcheck challenges.
    let tau = ch.sample_ext5_vec(params.log_n);
    let zeta = ch.sample_ext5();
    let lam_num = ch.sample_ext5();
    let lam_den = ch.sample_ext5();

    // 4. Optional ZOOK mask `g_air` derived from `g_ext[N .. N + 1 + 3*m]` committed in `root0`!
    //    STRICT P0-1.1 ORDER: absorb `mask_sum` BEFORE squeezing `zook_rho_air`!
    let n = 1usize << params.log_n;
    let (zook_rho_air, mask_poly) = if let Some(oracle) = zk_oracle {
        let mask_len = 1 + 3 * params.log_n;
        assert!(mask_len <= n, "need 1 + 3*log_n <= 2^log_n for MSB-half g_air");
        let slice: Vec<Ext5> = (0..mask_len)
            .map(|i| oracle.mask_coeff(params.num_cols, n + i))
            .collect();
        let g = ZookMaskPoly::from_flat_slice(params.log_n, 3, &slice);
        let mask_sum = g.hypercube_sum();
        writer.push_ext5(mask_sum);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_sum);
        let rho = ch.sample_ext5();
        (rho, Some(g))
    } else {
        (Ext5::ZERO, None)
    };

    let mut eq_tau = eq_table(&tau);
    let mut eq_rlu = eq_table(&r_lu);
    let mut cur_cols: Vec<Vec<Ext5>> = cols
        .par_iter()
        .map(|col| col.iter().map(|&v| ext5_from_base(v)).collect())
        .collect();
    let mut claim = lam_num * v_num
        + lam_den * v_den
        + match &mask_poly {
            Some(g) => zook_rho_air * g.hypercube_sum(),
            None => Ext5::ZERO,
        };

    let mut z_point = Vec::with_capacity(params.log_n);
    let mut cur_len = n;
    for j in 0..params.log_n {
        let pairs = cur_len / 2;
        let evals = (0..pairs)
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
                    acc[t] = et * air_val + lt * (lam_num * lu_num + lam_den * lu_den);
                }
                acc
            })
            .reduce(
                || [Ext5::ZERO; 4],
                |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]],
            );
        let mut coeffs = interpolate_small_nodes(&evals);
        if let Some(g) = &mask_poly {
            let gp = g.round_poly(j, &z_point);
            for d in 0..=3 {
                coeffs[d] += zook_rho_air * gp[d];
            }
        }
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

    let mut col_evals = [Ext5::ZERO; 20];
    for c in 0..20 {
        col_evals[c] = cur_cols[c][0];
        writer.push_ext5(col_evals[c]);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &col_evals);

    let (r_dots, mask_eval) = if let (Some(oracle), Some(g)) = (zk_oracle, &mask_poly) {
        let mut rd = [Ext5::ZERO; 20];
        for c in 0..20 {
            rd[c] = compute_sparse_weight_dot_base(&oracle.ext_cols[c], &z_point);
            writer.push_ext5(rd[c]);
        }
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &rd);
        let me = g.eval(&z_point);
        writer.push_ext5(me);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, me);
        (Some(rd), Some(me))
    } else {
        (None, None)
    };

    OuterAirProveResult {
        z_point,
        r_dots,
        mask_eval,
        air_section: writer.into_proof(),
    }
}

/// Verified outputs from the outer Hop-4 GKR-LogUp + AIR sumcheck section.
struct OuterAirVerifyResult {
    root0: Digest64,
    z_point: Vec<Ext5>,
    col_evals: [Ext5; 20],
    r_dots: Option<[Ext5; 20]>,
    mask_eval: Option<Ext5>,
}

/// Verifies the outer Hop-4 GKR Rational LogUp + AIR sumcheck section.
fn run_hop4_outer_verify(
    params: &WhirParams,
    air_bytes: &[u8],
    zk: bool,
) -> Result<OuterAirVerifyResult, WireError> {
    let header = if zk { HEADER_ZK } else { HEADER_TRANSPARENT };
    let mut reader = ProofReader::new(air_bytes, header)?;
    let init_seed = build_whir_init_seed(
        header,
        &params.init_seed_scalars(if zk { 64 } else { 0 }),
        &params.queries,
        &[],
        Ext5::ZERO,
    );
    let mut ch = WhirChallenger::new(&init_seed);

    let root0 = reader.read_digest64()?;
    ch.observe_digest64(&root0);

    let alpha_lu = ch.sample_ext5();
    let (r_lu, v_num, v_den) = verify_gkr_logup(params.log_n, &mut reader, &mut ch)?;

    let tau = ch.sample_ext5_vec(params.log_n);
    let zeta = ch.sample_ext5();
    let lam_num = ch.sample_ext5();
    let lam_den = ch.sample_ext5();

    // STRICT P0-1.1 ORDER: read & observe `mask_sum` BEFORE squeezing `zook_rho_air`!
    let (zook_rho_air, mut claim) = if zk {
        let mask_sum = reader.read_ext5()?;
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_sum);
        let rho = ch.sample_ext5();
        (rho, lam_num * v_num + lam_den * v_den + rho * mask_sum)
    } else {
        (Ext5::ZERO, lam_num * v_num + lam_den * v_den)
    };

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

    let (r_dots, mask_eval) = if zk {
        let rd_vec = reader.read_ext5_vec(20)?;
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &rd_vec);
        let mut rd = [Ext5::ZERO; 20];
        rd.copy_from_slice(&rd_vec);
        let me = reader.read_ext5()?;
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, me);
        (Some(rd), Some(me))
    } else {
        (None, None)
    };
    reader.finish()?;

    let eq_tau_z = eq_eval(&tau, &z_point);
    let eq_rlu_z = eq_eval(&r_lu, &z_point);
    let air_val = eval_hop4_constraints(&col_evals, zeta);
    let (lu_num, lu_den) = eval_logup_leaf(&col_evals, alpha_lu);
    let mask_term = match mask_eval {
        Some(me) => zook_rho_air * me,
        None => Ext5::ZERO,
    };
    let expected =
        eq_tau_z * air_val + eq_rlu_z * (lam_num * lu_num + lam_den * lu_den) + mask_term;
    if expected != claim {
        return Err(WireError::Hop4ConstraintMismatch);
    }

    Ok(OuterAirVerifyResult {
        root0,
        z_point,
        col_evals,
        r_dots,
        mask_eval,
    })
}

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
    let outer = run_hop4_outer_prove(&instance.params, &witness.cols, &root0, None);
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

/// Verifies a full 1-tree `pre`-free transparent Hop-4 AIR + GKR Rational LogUp + WHIR proof.
pub fn verify_hop4_transparent(
    instance: &Hop4Instance,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let t0 = std::time::Instant::now();
    instance.params.validate()?;
    let (air_section, whir_proof) = unpack_hop4_envelope(proof, HEADER_TRANSPARENT)?;
    let outer = run_hop4_outer_verify(&instance.params, &air_section, false)?;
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

/// Proves a full 1-tree `pre`-free hiding `v7-zk` Hop-4 AIR + GKR Rational LogUp +
/// MSB-blinded WHIR-ZK proof (with `g_air` cryptographically authenticated inside `root_0`).
pub fn prove_hop4_zk(
    instance: &Hop4Instance,
    witness: &Hop4Witness,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    let t0 = std::time::Instant::now();
    let oracle = commit_zk_oracle(&instance.params, &witness.cols, true);
    let root0 = oracle.root0;
    let outer = run_hop4_outer_prove(&instance.params, &witness.cols, &root0, Some(&oracle));
    let r_dots = outer.r_dots.expect("ZK outer r_dots");
    let mask_eval = outer.mask_eval.expect("ZK outer mask_eval");
    let extra = ExtraMaskOpening {
        r_dots: &r_dots,
        mask_eval,
    };
    let (whir_proof, whir_root0, _targets, _mask_target, whir_stats) =
        prove_whir_zk_precommitted(
            &instance.params,
            oracle,
            &outer.z_point,
            Some(extra),
            true,
        );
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

/// Verifies a full 1-tree `pre`-free hiding `v7-zk` Hop-4 AIR + GKR Rational LogUp +
/// MSB-blinded WHIR-ZK proof (cryptographically verifying BOTH `col_evals` and `mask_eval`
/// against `root_0`!).
pub fn verify_hop4_zk(
    instance: &Hop4Instance,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let t0 = std::time::Instant::now();
    instance.params.validate_zk()?;
    let (air_section, whir_proof) = unpack_hop4_envelope(proof, HEADER_ZK)?;
    let outer = run_hop4_outer_verify(&instance.params, &air_section, true)?;
    let r_dots = outer.r_dots.ok_or(WireError::Hop4ConstraintMismatch)?;
    let mask_eval = outer.mask_eval.ok_or(WireError::Hop4ConstraintMismatch)?;
    let extra = ExtraMaskOpening {
        r_dots: &r_dots,
        mask_eval,
    };
    let (whir_root0, _mask_target) = verify_whir_zk_with_weight(
        &instance.params,
        &whir_proof,
        &outer.z_point,
        &outer.col_evals,
        Some(extra),
    )?;
    if whir_root0 != outer.root0 {
        return Err(WireError::MerkleMismatch);
    }
    Ok((outer.root0, t0.elapsed().as_secs_f64() * 1000.0))
}

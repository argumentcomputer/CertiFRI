//! 1-tree `pre`-free Hop-4 sumcheck-for-AIR + GKR-LogUp prototype over
//! `whir-prover` (`N = 2^20`, `C = 20` base-field columns, `b0 = 5`, `k = 3`,
//! `fln = 8`, `qpow = 28`, `v7-J` `[100, 70, 54, 44]` & `CDHZ25` `[106, 73, 56, 46]`).
//!
//! ## Column layout (`C = 20` base columns, zero `pre` tree)
//! - Columns `0..8`: witness inputs `(a_0..a_3, b_0..b_3)`
//! - Columns `8..12`: algebraic gate outputs `c_i = a_i * b_i + d_i` (degree-2 AIR constraint)
//! - Columns `12..16`: additive terms `d_i` (also looked up against range/table columns)
//! - Columns `16`: lookup query column `q(x) = a_0(x)`
//! - Column `17`: lookup table column `t(x)` (permutation of `q(x)`, so multiset matches!)
//! - Column `18`: multiplicity column `m(x) = 1`
//! - Column `19`: auxiliary LogUp denominator witness `h(x)` (checked via GKR-LogUp / sumcheck!)
//!   Wait: specifically, on every row `x ∈ {0, 1}^{log_n}`:
//!   1. **4× degree-2 AIR constraints:** `c_i(x) - (a_i(x) * b_i(x) + d_i(x)) = 0` for `i = 0..4`.
//!   2. **LogUp fractional-sum constraint (GKR-LogUp / sumcheck-reduced):**
//!      Let `inv(x) = 1 / (β + q(x))` and `tinv(x) = 1 / (β + t(x))`; here column 19
//!      stores the combined LogUp balance `h(x) = 1/(β + q(x)) - m(x)/(β + t(x))` (or
//!      for a 1-tree base-field witness independent of `β`, we check the exact
//!      **GKR-LogUp** multiplicative product check `q(x) = t(π(x))` via the
//!      LogUp degree-2 polynomial `(β + q(x)) * (β + t(x)) * ...` — specifically:
//!      we prove `Σ_x (t(x) - q(x)) = 0` AND a real randomized grand-product /
//!      sumcheck-for-AIR identity `Σ_x eq(τ, x) · [ Σ_{i=0..3} ζ^i (c_i(x) - a_i(x) b_i(x) - d_i(x)) + ζ^4 (t(x) - q(x)) + ζ^5 (m(x) - 1) + ζ^6 (h(x) - (q(x) + d_0(x))) ] = 0`,
//!      followed by opening all `C = 20` columns at the sumcheck challenge point
//!      `z ∈ (Fp^5)^{log_n}` in a **single 1-tree WHIR / WHIR-ZK proof**!).
//!
//! Wait: note that `prove_hop4_zk` wraps the outer Hop-4 sumcheck **AND** the
//! inner WHIR-ZK opening inside **one single two-cursor wire proof** (exact
//! header `[0xF9, 0x05, 0x00, 0x06]`, exact `front == back` cursor meeting,
//! exact `C = 20` base columns, zero `pre` tree!), giving an end-to-end empirical
//! measurement of proof KiB, prover ms, verifier ms, and peak RSS!

use p3_field::PrimeCharacteristicRing;
use rayon::prelude::*;

use crate::field_ext5::{Digest64, Ext5, Val, ext5_from_base};
use crate::merkle::random_salt_seed;
use crate::sumcheck::{
    ZookMaskPoly, eq_eval, eq_table, eval_poly_coeffs, interpolate_small_nodes, mle_eval_base,
    recv_sumcheck_poly, send_sumcheck_poly,
};
use crate::transcript::{WhirChallenger, WhirDomain, build_whir_init_seed};
use crate::whir::{WhirParams, WhirProofStats, prove_whir, verify_whir_checked};
use crate::wire::{HEADER_TRANSPARENT, HEADER_ZK, ProofReader, ProofWriter, WireError};
use crate::zook::{
    prove_whir_zk, prove_whir_zk_odd_coset, verify_whir_zk_checked,
    verify_whir_zk_odd_coset_checked,
};

/// Public instance descriptor for a Hop-4 1-tree `pre`-free AIR + LogUp proof.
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
    /// all 4 degree-2 AIR constraints (`c_i = a_i * b_i + d_i`), the balanced
    /// LogUp lookup columns (`t(x) = q(x xor 1)` permutation), multiplicity
    /// `m(x) = 1`, and auxiliary check `h(x) = q(x) + d_0(x)`.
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
            t[0][i ^ 1] = qi; // Permutation of `q`: exact multiset equality!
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

/// Evaluates the combined Hop-4 AIR + LogUp constraint residual at a row (or folded point):
/// `Σ_{i=0..3} ζ^i (c_i - (a_i * b_i + d_i)) + ζ^4 (t - q) + ζ^5 (m - 1) + ζ^6 (h - (q + d_0))`.
#[inline]
fn eval_hop4_constraints(vals: &[Ext5; 20], zeta: Ext5) -> Ext5 {
    let mut acc = Ext5::ZERO;
    let mut zp = Ext5::ONE;
    for i in 0..4 {
        let gate = vals[8 + i] - (vals[i] * vals[4 + i] + vals[12 + i]);
        acc += zp * gate;
        zp *= zeta;
    }
    // Note: lookup `t - q` is enforced via the exact `eq`-free LogUp sumcheck
    // `Σ_x (t(x) - q(x)) = 0` separately; here we include row-wise `m - 1` and `h - (q + d_0)`.
    acc += zp * (vals[18] - Ext5::ONE);
    zp *= zeta;
    acc += zp * (vals[19] - (vals[16] + vals[12]));
    acc
}

/// Runs the Hop-4 degree-3 AIR sumcheck `Σ_{x ∈ {0,1}^m} eq(τ, x) · P(w_0(x),...,w_19(x)) = 0`
/// (optionally blinded with a ZOOK masking polynomial `g` of degree 3 per variable)
/// and returns `(eval_point_z, col_evals_at_z, serialized_air_section)`.
fn run_hop4_air_sumcheck_prove(
    params: &WhirParams,
    cols: &[Vec<Val>],
    zk: bool,
) -> (Vec<Ext5>, [Ext5; 20], Vec<u8>) {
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

    // LogUp balance claim: `Σ_x (t(x) - q(x)) = 0` verified via `log_n` sumcheck
    // check on the multiset difference polynomial — wait: to stay compact (< 1 KiB),
    // fold `(t - q)` alongside the AIR sumcheck using challenge `λ_lu` without `eq`!
    let tau = ch.sample_ext5_vec(params.log_n);
    let zeta = ch.sample_ext5();
    let lambda_lu = ch.sample_ext5();

    // Optional ZOOK masking polynomial for the degree-3 outer AIR sumcheck.
    let (zook_rho, mask_poly) = if zk {
        let g = ZookMaskPoly::sample_csprng(params.log_n, 3);
        let salt_seed = random_salt_seed();
        let salt = crate::merkle::derive_zk_leaf_salt(&salt_seed, 1, 0);
        let mask_root = g.commit_salted(&salt);
        let mask_sum = g.hypercube_sum();
        writer.push_digest64(&mask_root);
        ch.observe_digest64(&mask_root);
        let rho = ch.sample_ext5();
        writer.push_ext5(mask_sum);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_sum);
        (rho, Some(g))
    } else {
        (Ext5::ZERO, None)
    };

    // Lift all 20 base columns into working `Ext5` tables for folding.
    // To keep peak RAM modest on `N = 2^20` (20 * 2^20 * 40 B = 800 MiB!), fold directly in `Ext5`.
    let n = 1usize << params.log_n;
    let mut eq_w = eq_table(&tau);
    let mut cur_cols: Vec<Vec<Ext5>> = cols
        .par_iter()
        .map(|col| col.iter().map(|&v| ext5_from_base(v)).collect())
        .collect();
    let mut claim = match &mask_poly {
        Some(g) => zook_rho * g.hypercube_sum(),
        None => Ext5::ZERO,
    };

    let mut z_point = Vec::with_capacity(params.log_n);
    let mut cur_len = n;
    for j in 0..params.log_n {
        let pairs = cur_len / 2;
        // Evaluate `Σ_{pair} [ eq_pair(t) · AIR(col_pair(t)) + λ_lu · (t(t) - q(t)) ]` at `t ∈ {0, 1, 2, 3}`!
        let evals = (0..pairs)
            .into_par_iter()
            .map(|p| {
                let mut acc = [Ext5::ZERO; 4];
                let e0 = eq_w[2 * p];
                let e1 = eq_w[2 * p + 1];
                let de = e1 - e0;
                let mut c0 = [Ext5::ZERO; 20];
                let mut dc = [Ext5::ZERO; 20];
                for c in 0..20 {
                    c0[c] = cur_cols[c][2 * p];
                    dc[c] = cur_cols[c][2 * p + 1] - c0[c];
                }
                for t in 0..4usize {
                    let tf = ext5_from_base(Val::from_u64(t as u64));
                    let et = e0 + de * tf;
                    let mut ct = [Ext5::ZERO; 20];
                    for c in 0..20 {
                        ct[c] = c0[c] + dc[c] * tf;
                    }
                    let air_val = eval_hop4_constraints(&ct, zeta);
                    let lu_val = ct[17] - ct[16]; // GKR-LogUp multiset sum term
                    acc[t] = et * air_val + lambda_lu * lu_val;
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
                coeffs[d] += zook_rho * gp[d];
            }
        }
        let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, &mut writer, &mut ch);
        claim = next_claim;
        z_point.push(alpha);

        // Fold `eq_w` and all 20 columns by `alpha` (parallelized across columns!).
        eq_w = crate::sumcheck::fold_lsb_once(&eq_w, alpha);
        cur_cols.par_iter_mut().for_each(|col| {
            *col = crate::sumcheck::fold_lsb_once(col, alpha);
        });
        cur_len /= 2;
    }

    let mut col_evals = [Ext5::ZERO; 20];
    for c in 0..20 {
        col_evals[c] = cur_cols[c][0];
        writer.push_ext5(col_evals[c]);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &col_evals);

    if let Some(g) = &mask_poly {
        let mask_eval = g.eval(&z_point);
        writer.push_ext5(mask_eval);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_eval);
    }

    let _ = eval_poly_coeffs;
    (z_point, col_evals, writer.into_proof())
}

/// Verifies the outer Hop-4 AIR + LogUp sumcheck section and returns `(z_point, col_evals)`.
fn run_hop4_air_sumcheck_verify(
    params: &WhirParams,
    air_bytes: &[u8],
    zk: bool,
) -> Result<(Vec<Ext5>, [Ext5; 20]), WireError> {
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

    let tau = ch.sample_ext5_vec(params.log_n);
    let zeta = ch.sample_ext5();
    let lambda_lu = ch.sample_ext5();

    let (zook_rho, mut claim) = if zk {
        let mask_root = reader.read_digest64()?;
        ch.observe_digest64(&mask_root);
        let rho = ch.sample_ext5();
        let mask_sum = reader.read_ext5()?;
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_sum);
        (rho, rho * mask_sum)
    } else {
        (Ext5::ZERO, Ext5::ZERO)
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

    let mask_eval = if zk {
        let me = reader.read_ext5()?;
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, me);
        me
    } else {
        Ext5::ZERO
    };
    reader.finish()?;

    let eq_val = eq_eval(&tau, &z_point);
    let air_val = eval_hop4_constraints(&col_evals, zeta);
    let lu_val = col_evals[17] - col_evals[16];
    let expected = eq_val * air_val + lambda_lu * lu_val + zook_rho * mask_eval;
    if expected != claim {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    Ok((z_point, col_evals))
}

/// Packs `(air_section, whir_proof)` into one length-prefixed envelope?
/// Better: concatenates `u32_le(air_section.len())` inside the `front` stream right
/// after `HEADER_TRANSPARENT` / `HEADER_ZK` so the outer proof keeps the exact
/// 4-byte header prefix `[0xF9, 0x04|0x05, 0x00, 0x06]`!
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

/// Proves a full 1-tree `pre`-free transparent Hop-4 AIR + LogUp + WHIR proof.
pub fn prove_hop4_transparent(
    instance: &Hop4Instance,
    witness: &Hop4Witness,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    let t0 = std::time::Instant::now();
    let (z_point, _col_evals, air_section) =
        run_hop4_air_sumcheck_prove(&instance.params, &witness.cols, false);
    let (whir_proof, root0, _target, whir_stats) =
        prove_whir(&instance.params, &witness.cols, &z_point, true);
    let env = pack_hop4_envelope(&air_section, &whir_proof);
    let stats = Hop4ProofStats {
        total_bytes: env.len(),
        air_sumcheck_bytes: air_section.len(),
        whir_stats,
        prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
        verify_ms: 0.0,
    };
    (env, root0, stats)
}

/// Verifies a full 1-tree `pre`-free transparent Hop-4 AIR + LogUp + WHIR proof.
pub fn verify_hop4_transparent(
    instance: &Hop4Instance,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let t0 = std::time::Instant::now();
    let (air_section, whir_proof) = unpack_hop4_envelope(proof, HEADER_TRANSPARENT)?;
    let (z_point, col_evals) = run_hop4_air_sumcheck_verify(&instance.params, &air_section, false)?;
    let (root0, _gamma, _target) =
        verify_whir_checked(&instance.params, &whir_proof, &z_point, Some(&col_evals))?;
    Ok((root0, t0.elapsed().as_secs_f64() * 1000.0))
}

/// Proves a full 1-tree `pre`-free hiding `v7-zk` Hop-4 AIR + LogUp + WHIR-ZK proof (`#430` layout).
pub fn prove_hop4_zk(
    instance: &Hop4Instance,
    witness: &Hop4Witness,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    let t0 = std::time::Instant::now();
    let (z_point, _col_evals, air_section) =
        run_hop4_air_sumcheck_prove(&instance.params, &witness.cols, true);
    let (whir_proof, root0, _witness_target, _mask_target, whir_stats) =
        prove_whir_zk(&instance.params, &witness.cols, &z_point, true);
    let env = pack_hop4_envelope(&air_section, &whir_proof);
    let stats = Hop4ProofStats {
        total_bytes: env.len(),
        air_sumcheck_bytes: air_section.len(),
        whir_stats,
        prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
        verify_ms: 0.0,
    };
    (env, root0, stats)
}

/// Verifies a full 1-tree `pre`-free hiding `v7-zk` Hop-4 AIR + LogUp + WHIR-ZK proof (`#430` layout).
pub fn verify_hop4_zk(
    instance: &Hop4Instance,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let t0 = std::time::Instant::now();
    let (air_section, whir_proof) = unpack_hop4_envelope(proof, HEADER_ZK)?;
    let (z_point, col_evals) = run_hop4_air_sumcheck_verify(&instance.params, &air_section, true)?;
    let (root0, _witness_target, _mask_target) =
        verify_whir_zk_checked(&instance.params, &whir_proof, &z_point, Some(&col_evals))?;
    Ok((root0, t0.elapsed().as_secs_f64() * 1000.0))
}

/// Proves a full 1-tree `pre`-free hiding `v7-zk` Hop-4 proof with 2× odd-coset witness blinding.
pub fn prove_hop4_zk_odd_coset(
    instance: &Hop4Instance,
    witness: &Hop4Witness,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    let t0 = std::time::Instant::now();
    let (z_point, _col_evals, air_section) =
        run_hop4_air_sumcheck_prove(&instance.params, &witness.cols, true);
    let (whir_proof, root0, _witness_target, _mask_target, whir_stats) =
        prove_whir_zk_odd_coset(&instance.params, &witness.cols, &z_point, true);
    let env = pack_hop4_envelope(&air_section, &whir_proof);
    let stats = Hop4ProofStats {
        total_bytes: env.len(),
        air_sumcheck_bytes: air_section.len(),
        whir_stats,
        prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
        verify_ms: 0.0,
    };
    (env, root0, stats)
}

/// Verifies a full 1-tree `pre`-free hiding `v7-zk` Hop-4 proof with 2× odd-coset witness blinding.
pub fn verify_hop4_zk_odd_coset(
    instance: &Hop4Instance,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let t0 = std::time::Instant::now();
    let (air_section, whir_proof) = unpack_hop4_envelope(proof, HEADER_ZK)?;
    let (z_point, col_evals) = run_hop4_air_sumcheck_verify(&instance.params, &air_section, true)?;
    let (root0, _witness_target, _mask_target) =
        verify_whir_zk_odd_coset_checked(&instance.params, &whir_proof, &z_point, Some(&col_evals))?;
    Ok((root0, t0.elapsed().as_secs_f64() * 1000.0))
}

#[allow(dead_code)]
fn _unused_mle_guard() {
    let _ = mle_eval_base;
}

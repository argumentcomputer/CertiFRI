//! ZOOK (`ePrint 2026/391`) zero-knowledge WHIR (`v7-whir-128-zk`,
//! header `[0xF9, 0x05, 0x00, 0x06]`), matching `#429`/`#430` bit-for-bit!
//!
//! Single combined Round-0 Merkle tree (zero separate `maskRoot` tree, saving
//! `~95–104 KiB` of duplicate `64 B` Round-0 sibling paths!):
//! - `root_0` (`64 B`) commits `C + 5` base-field columns (last 5 = 1 uniform
//!   CSPRNG `Fp^5` ZOOK masking polynomial `g`) with `64 B` keyed `BLAKE2b-512`
//!   leaf salts (`WHIR_ZK_LEAF(payload || salt_64B)`).
//! - Front order after `root_0`:
//!   1. Squeeze `zookRho ∈ Fp^5` (bound strictly *after* `root_0`!).
//!   2. Read `maskTarget ∈ Fp^5` (`40 B`, `obsTag(WHIR_SUMCHECK)`).
//!   3. Squeeze `batchGamma ∈ Fp^5`.
//!   4. Read `target ∈ Fp^5` (`40 B`, `obsTag(WHIR_SUMCHECK)`).
//!   5. `claim = target + zookRho * maskTarget`.
//!   6. Round-0 `ood` evaluations + `combRand`.
//!   7. Rounds `0..num_rounds-1` run WHIR on `h = (Σ_{c=0}^{C-1} γ^c f_c) + zookRho * g`,
//!      combining each Round-0 leaf `(C + 5) * 2^k * 8 B` as
//!      `(Σ_{c=0}^{C-1} γ^c col_c[u]) + zookRho * Ext5(col_C[u]..col_{C+4}[u])`.
//!   8. Terminal `fln` sumcheck rounds close directly on `residual` (no trailing
//!      `maskEval` needed because `g` folds into `residual`!).
//!
//! Also provides [`prove_whir_zk_odd_coset`] / [`verify_whir_zk_odd_coset`]
//! enabling optional 2× odd-coset witness blinding (`m_0 = log_n + 1`) on top
//! of the single combined `C + 5` tree for empirical benchmarking.

use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;
use rayon::prelude::*;

use crate::field_ext5::{
    Digest64, EXT5_BYTES, Ext5, VAL_BYTES, Val, ext5_from_base, ext5_from_coeffs, horner_eval,
    val_from_le_bytes,
};
use crate::merkle::{MerkleTree, random_salt_seed, verify_pruned_opening};
use crate::sumcheck::{
    add_pow_weight_table, eq_eval, eq_table, mle_eval, pow_weight_eval, prove_sumcheck_rounds,
    verify_sumcheck_rounds,
};
use crate::transcript::{
    WhirChallenger, WhirDomain, build_whir_init_seed, build_whir_multi_init_seed,
};
use crate::whir::{
    WhirParams, WhirProofStats, coset_base_point, decode_ext5_leaf, encode_base_columns,
    encode_ext5_poly, fold_coset_ext5, write_base_leaf_payload, write_ext5_leaf_payload,
};
use crate::wire::{HEADER_ZK, ProofReader, ProofWriter, WireError, ZK_LEAF_SALT_BYTES};

/// Number of extra base-field columns holding the `Fp^5` ZOOK masking polynomial `g`.
pub const ZOOK_MASK_BASE_COLS: usize = 5;

/// Generates uniform OS CSPRNG Goldilocks elements via keyed `BLAKE2b-512`
/// counter mode with exact rejection sampling (zero modulo bias).
pub fn csprng_val_vec(count: usize) -> Vec<Val> {
    if count == 0 {
        return Vec::new();
    }
    let seed = random_salt_seed();
    const CHUNK: usize = 4096;
    let mut out = vec![Val::ZERO; count];
    out.par_chunks_mut(CHUNK)
        .enumerate()
        .for_each(|(ci, dst)| {
            let mut p = blake2b_simd::Params::new();
            p.hash_length(64)
                .key(&seed)
                .personal(b"ix/v7zk/csprng\0\0");
            let ci_le = (ci as u64).to_le_bytes();
            let mut ctr = 0u64;
            let mut buf = [0u8; 64];
            let mut pos = 64usize;
            for slot in dst.iter_mut() {
                loop {
                    if pos == 64 {
                        let mut msg = [0u8; 16];
                        msg[..8].copy_from_slice(&ci_le);
                        msg[8..16].copy_from_slice(&ctr.to_le_bytes());
                        ctr += 1;
                        buf.copy_from_slice(p.hash(&msg).as_bytes());
                        pos = 0;
                    }
                    let mut w = [0u8; 8];
                    w.copy_from_slice(&buf[pos..pos + 8]);
                    pos += 8;
                    let u = u64::from_le_bytes(w);
                    if u < 0xFFFF_FFFF_0000_0001 {
                        *slot = Val::new(u);
                        break;
                    }
                }
            }
        });
    out
}

/// Applies 2× odd-coset witness blinding to a base-field column:
/// `ext[2i] = col[i]` (witness at `X_0 = 0`), `ext[2i + 1] = rand[i]` (CSPRNG at `X_0 = 1`).
pub fn interleave_odd_coset_blinding(col: &[Val]) -> Vec<Val> {
    let n = col.len();
    let rnd = csprng_val_vec(n);
    let mut out = vec![Val::ZERO; 2 * n];
    out.par_chunks_mut(2)
        .enumerate()
        .for_each(|(i, pair)| {
            pair[0] = col[i];
            pair[1] = rnd[i];
        });
    out
}

/// Decodes a Round-0 ZK leaf payload of `(num_cols + 5) * 2^k * 8 B` and combines:
/// `(Σ_{c=0}^{num_cols-1} γ^c * col_c[u]) + zook_rho * Ext5(col_{num_cols..num_cols+5}[u])`.
pub fn decode_and_combine_zk_base_leaf(
    payload: &[u8],
    num_cols: usize,
    k: usize,
    gamma: Ext5,
    zook_rho: Ext5,
) -> Result<Vec<Ext5>, WireError> {
    let lane_len = 1usize << k;
    let total_cols = num_cols + ZOOK_MASK_BASE_COLS;
    if payload.len() != total_cols * lane_len * VAL_BYTES {
        return Err(WireError::MerkleMismatch);
    }
    let mut combined = vec![Ext5::ZERO; lane_len];
    let mut gamma_pow = Ext5::ONE;
    for c in 0..num_cols {
        for u in 0..lane_len {
            let off = (c * lane_len + u) * VAL_BYTES;
            let bytes: [u8; 8] = payload[off..off + 8].try_into().unwrap();
            let v = val_from_le_bytes(&bytes)?;
            combined[u] += gamma_pow * ext5_from_base(v);
        }
        gamma_pow *= gamma;
    }
    for u in 0..lane_len {
        let mut coeffs = [Val::ZERO; 5];
        for b in 0..5 {
            let c = num_cols + b;
            let off = (c * lane_len + u) * VAL_BYTES;
            let bytes: [u8; 8] = payload[off..off + 8].try_into().unwrap();
            coeffs[b] = val_from_le_bytes(&bytes)?;
        }
        combined[u] += zook_rho * ext5_from_coeffs(coeffs);
    }
    Ok(combined)
}

/// Glued univariate evaluation claim `(weight_scalar, fold_start, point_y)`.
struct GluedClaim {
    scalar: Ext5,
    fold_start: usize,
    y: Ext5,
}

/// Proves a hiding `v7-whir-128-zk` proof (`[0xF9, 0x05, 0x00, 0x06]`) matching
/// `#430` (single combined Round-0 tree of `C + 5` base columns, `64 B` keyed
/// `BLAKE2b-512` leaf salts, no separate `maskRoot` tree).
pub fn prove_whir_zk(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Ext5, Ext5, WhirProofStats) {
    prove_whir_zk_impl(params, cols, eval_point, use_cut_tree, false)
}

/// Proves a hiding `v7-whir-128-zk` proof with **both** the `#430` single
/// combined `C + 5` ZOOK mask tree **and** 2× odd-coset witness blinding
/// (`log_n + 1`, `final_log_len + 1`).
pub fn prove_whir_zk_odd_coset(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Ext5, Ext5, WhirProofStats) {
    prove_whir_zk_impl(params, cols, eval_point, use_cut_tree, true)
}

fn prove_whir_zk_impl(
    base_params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
    odd_coset_blind: bool,
) -> (Vec<u8>, Digest64, Ext5, Ext5, WhirProofStats) {
    let t0 = std::time::Instant::now();
    base_params.validate().expect("valid WhirParams");
    assert_eq!(cols.len(), base_params.num_cols);
    assert_eq!(eval_point.len(), base_params.log_n);
    let n_base = 1usize << base_params.log_n;
    for col in cols {
        assert_eq!(col.len(), n_base);
    }

    let mut p = base_params.clone();
    let mut ext_point = eval_point.to_vec();
    let mut witness_cols: Vec<Vec<Val>> = if odd_coset_blind {
        p.log_n += 1;
        p.final_log_len += 1;
        ext_point = Vec::with_capacity(p.log_n);
        ext_point.push(Ext5::ZERO);
        ext_point.extend_from_slice(eval_point);
        cols.iter().map(|c| interleave_odd_coset_blinding(c)).collect()
    } else {
        cols.to_vec()
    };

    let n = 1usize << p.log_n;
    let k = p.folding_factor;
    let num_rounds = p.num_rounds();

    // Append 5 uniform CSPRNG base columns forming the `Fp^5` ZOOK masking polynomial `g`.
    for _ in 0..ZOOK_MASK_BASE_COLS {
        witness_cols.push(csprng_val_vec(n));
    }

    // 1. Round-0 RS encoding & 64B-salted single combined Merkle tree (`C + 5` cols).
    let lde0 = encode_base_columns(&witness_cols, p.log_n, p.initial_log_inv_rate);
    let log_leaves0 = p.log_leaves_at_round(0);
    let num_leaves0 = 1usize << log_leaves0;
    let salt_seed0 = random_salt_seed();
    let tree0 = if use_cut_tree {
        MerkleTree::build_cut(num_leaves0, Some(salt_seed0), |idx, buf| {
            write_base_leaf_payload(&lde0, idx, k, buf);
        })
    } else {
        MerkleTree::build_full(num_leaves0, Some(salt_seed0), |idx, buf| {
            write_base_leaf_payload(&lde0, idx, k, buf);
        })
    };
    let root0 = tree0.root();

    let init_seed = build_whir_init_seed(
        HEADER_ZK,
        &p.init_seed_scalars(ZK_LEAF_SALT_BYTES),
        &p.queries,
        eval_point,
        Ext5::ZERO,
    );
    let mut ch = WhirChallenger::new(&init_seed);
    let mut writer = ProofWriter::new(HEADER_ZK);

    // Exact #430 front order:
    // `root_0` -> squeeze `zookRho` -> `maskTarget` -> squeeze `batchGamma` -> `target` -> `ood_0` -> `combRand`.
    writer.push_digest64(&root0);
    ch.observe_digest64(&root0);
    let zook_rho = ch.sample_ext5();

    let mut w = eq_table(&ext_point);
    let mask_target: Ext5 = (0..n)
        .into_par_iter()
        .map(|i| {
            let g_i = ext5_from_coeffs([
                witness_cols[p.num_cols][i],
                witness_cols[p.num_cols + 1][i],
                witness_cols[p.num_cols + 2][i],
                witness_cols[p.num_cols + 3][i],
                witness_cols[p.num_cols + 4][i],
            ]);
            g_i * w[i]
        })
        .reduce(|| Ext5::ZERO, |a, b| a + b);
    writer.push_ext5(mask_target);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_target);

    let gamma = ch.sample_ext5();
    let mut gamma_pows = Vec::with_capacity(p.num_cols);
    let mut gp = Ext5::ONE;
    for _ in 0..p.num_cols {
        gamma_pows.push(gp);
        gp *= gamma;
    }

    let witness_target: Ext5 = (0..n)
        .into_par_iter()
        .map(|i| {
            let mut acc = Ext5::ZERO;
            for (c, &gc) in gamma_pows.iter().enumerate() {
                acc += gc * ext5_from_base(witness_cols[c][i]);
            }
            acc * w[i]
        })
        .reduce(|| Ext5::ZERO, |a, b| a + b);
    writer.push_ext5(witness_target);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, witness_target);

    // Combined blinded polynomial `h = (Σ_{c=0}^{C-1} γ^c col_c) + zook_rho * g`.
    let mut h: Vec<Ext5> = (0..n)
        .into_par_iter()
        .map(|i| {
            let mut acc = Ext5::ZERO;
            for (c, &gc) in gamma_pows.iter().enumerate() {
                acc += gc * ext5_from_base(witness_cols[c][i]);
            }
            let g_i = ext5_from_coeffs([
                witness_cols[p.num_cols][i],
                witness_cols[p.num_cols + 1][i],
                witness_cols[p.num_cols + 2][i],
                witness_cols[p.num_cols + 3][i],
                witness_cols[p.num_cols + 4][i],
            ]);
            acc + zook_rho * g_i
        })
        .collect();
    drop(witness_cols);

    let mut claim = witness_target + zook_rho * mask_target;
    let mut stats = WhirProofStats::default();

    // Round-0 OOD sampling & evaluation claims on `h`.
    let ood0_pts = ch.sample_ext5_vec(p.ood_samples);
    let ood0_vals: Vec<Ext5> = ood0_pts.par_iter().map(|&z| horner_eval(&h, z)).collect();
    for &yv in &ood0_vals {
        writer.push_ext5(yv);
        ch.observe_tagged_ext5(WhirDomain::Ood, yv);
    }
    let comb_rand = ch.sample_ext5();
    let mut cr_pow = comb_rand;
    for (&z, &yv) in ood0_pts.iter().zip(&ood0_vals) {
        add_pow_weight_table(&mut w, cr_pow, z);
        claim += cr_pow * yv;
        cr_pow *= comb_rand;
    }

    let mut cur_base_lde: Option<RowMajorMatrix<Val>> = Some(lde0);
    let mut cur_ext_lde: Option<RowMajorMatrix<Val>> = None;
    let mut cur_tree = tree0;

    for r in 0..num_rounds {
        let log_leaves = p.log_leaves_at_round(r);
        let log_domain = p.log_domain_at_round(r);

        let alphas = prove_sumcheck_rounds(&mut h, &mut w, &mut claim, k, &mut writer, &mut ch);

        let is_final = r + 1 == num_rounds;
        let next_tree_and_lde = if !is_final {
            let next_m = p.vars_at_round(r + 1);
            let next_b = p.log_inv_rate_at_round(r + 1);
            let next_log_leaves = p.log_leaves_at_round(r + 1);
            let next_lde = encode_ext5_poly(&h, next_m, next_b);
            let salt_seed_r = random_salt_seed();
            let next_tree = if use_cut_tree {
                MerkleTree::build_cut(1usize << next_log_leaves, Some(salt_seed_r), |idx, buf| {
                    write_ext5_leaf_payload(&next_lde, idx, k, buf);
                })
            } else {
                MerkleTree::build_full(1usize << next_log_leaves, Some(salt_seed_r), |idx, buf| {
                    write_ext5_leaf_payload(&next_lde, idx, k, buf);
                })
            };
            let next_root = next_tree.root();
            writer.push_digest64(&next_root);
            ch.observe_digest64(&next_root);

            let ood_pts = ch.sample_ext5_vec(p.ood_samples);
            let ood_vals: Vec<Ext5> = ood_pts.par_iter().map(|&z| horner_eval(&h, z)).collect();
            for &yv in &ood_vals {
                writer.push_ext5(yv);
                ch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some((next_tree, next_lde, ood_pts, ood_vals))
        } else {
            stats.residual_bytes = h.len() * EXT5_BYTES;
            writer.push_ext5_slice(&h);
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &h);
            None
        };

        if p.query_pow_bits > 0 {
            let nonce = ch.grind_pow(p.query_pow_bits);
            writer.push_val(nonce);
        }
        let queries = ch.sample_indices(log_leaves, p.queries[r]);

        let (opening_bytes, sib_count) = if r == 0 {
            let lde = cur_base_lde.as_ref().unwrap();
            cur_tree.open_pruned(&queries, |idx, buf| {
                write_base_leaf_payload(lde, idx, k, buf);
            })
        } else {
            let lde = cur_ext_lde.as_ref().unwrap();
            cur_tree.open_pruned(&queries, |idx, buf| {
                write_ext5_leaf_payload(lde, idx, k, buf);
            })
        };
        let leaf_unit = if r == 0 {
            (p.num_cols + ZOOK_MASK_BASE_COLS) * (1usize << k) * VAL_BYTES
        } else {
            (1usize << k) * EXT5_BYTES
        };
        let mut uniq = queries.clone();
        uniq.sort_unstable();
        uniq.dedup();
        stats.round_leaf_bytes.push(uniq.len() * leaf_unit);
        stats.round_salt_bytes.push(uniq.len() * ZK_LEAF_SALT_BYTES);
        stats.round_sibling_count.push(sib_count);
        writer.push_opening(opening_bytes);

        let mut ys = Vec::with_capacity(queries.len());
        let mut folded_vals = Vec::with_capacity(queries.len());
        for &q in &queries {
            let x_base = coset_base_point(q, log_leaves, log_domain);
            let lane_vals = if r == 0 {
                let lde = cur_base_lde.as_ref().unwrap();
                let mut buf = Vec::new();
                write_base_leaf_payload(lde, q, k, &mut buf);
                decode_and_combine_zk_base_leaf(&buf, p.num_cols, k, gamma, zook_rho).unwrap()
            } else {
                let lde = cur_ext_lde.as_ref().unwrap();
                let mut buf = Vec::new();
                write_ext5_leaf_payload(lde, q, k, &mut buf);
                decode_ext5_leaf(&buf, k).unwrap()
            };
            let (fv, y) = fold_coset_ext5(lane_vals, x_base, &alphas);
            folded_vals.push(fv);
            ys.push(y);
        }

        if let Some((next_tree, next_lde, ood_pts, ood_vals)) = next_tree_and_lde {
            let shift_rand = ch.sample_ext5();
            let mut sr_pow = shift_rand;
            for (&z, &yv) in ood_pts.iter().zip(&ood_vals) {
                add_pow_weight_table(&mut w, sr_pow, z);
                claim += sr_pow * yv;
                sr_pow *= shift_rand;
            }
            for (&y, &fv) in ys.iter().zip(&folded_vals) {
                add_pow_weight_table(&mut w, sr_pow, y);
                claim += sr_pow * fv;
                sr_pow *= shift_rand;
            }
            cur_base_lde = None;
            cur_ext_lde = Some(next_lde);
            cur_tree = next_tree;
        } else {
            for (qi, (&y, &fv)) in ys.iter().zip(&folded_vals).enumerate() {
                assert_eq!(horner_eval(&h, y), fv, "ZK prover final query {qi} mismatch");
            }
        }
    }

    // Terminal `final_log_len` sumcheck rounds (no trailing `maskEval` — `h = f + ρ·g`!).
    let _tail = prove_sumcheck_rounds(
        &mut h,
        &mut w,
        &mut claim,
        p.final_log_len,
        &mut writer,
        &mut ch,
    );

    stats.front_bytes = writer.front_len();
    stats.openings_bytes = writer.openings_bytes();
    let proof = writer.into_proof();
    stats.total_bytes = proof.len();
    stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    (proof, root0, witness_target, mask_target, stats)
}

/// Verifies a hiding `v7-whir-128-zk` proof matching `#430`.
pub fn verify_whir_zk(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
) -> Result<(Digest64, Ext5, Ext5), WireError> {
    verify_whir_zk_impl(params, proof, eval_point, false, None)
}

/// Verifies a hiding `v7-whir-128-zk` proof and enforces `witness_target == Σ γ^c expected_col_evals[c]`.
pub fn verify_whir_zk_checked(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    expected_col_evals: Option<&[Ext5]>,
) -> Result<(Digest64, Ext5, Ext5), WireError> {
    verify_whir_zk_impl(params, proof, eval_point, false, expected_col_evals)
}

/// Verifies a hiding `v7-whir-128-zk` proof with 2× odd-coset blinding enabled.
pub fn verify_whir_zk_odd_coset(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
) -> Result<(Digest64, Ext5, Ext5), WireError> {
    verify_whir_zk_impl(params, proof, eval_point, true, None)
}

/// Verifies a hiding `v7-whir-128-zk` proof with 2× odd-coset blinding and checks `expected_col_evals`.
pub fn verify_whir_zk_odd_coset_checked(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    expected_col_evals: Option<&[Ext5]>,
) -> Result<(Digest64, Ext5, Ext5), WireError> {
    verify_whir_zk_impl(params, proof, eval_point, true, expected_col_evals)
}

fn verify_whir_zk_impl(
    base_params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    odd_coset_blind: bool,
    expected_col_evals: Option<&[Ext5]>,
) -> Result<(Digest64, Ext5, Ext5), WireError> {
    base_params.validate()?;
    if eval_point.len() != base_params.log_n {
        return Err(WireError::InvalidParams("eval_point length != log_n"));
    }
    let mut p = base_params.clone();
    let ext_point = if odd_coset_blind {
        p.log_n += 1;
        p.final_log_len += 1;
        let mut ep = Vec::with_capacity(p.log_n);
        ep.push(Ext5::ZERO);
        ep.extend_from_slice(eval_point);
        ep
    } else {
        eval_point.to_vec()
    };

    let mut reader = ProofReader::new(proof, HEADER_ZK)?;
    let init_seed = build_whir_init_seed(
        HEADER_ZK,
        &p.init_seed_scalars(ZK_LEAF_SALT_BYTES),
        &p.queries,
        eval_point,
        Ext5::ZERO,
    );
    let mut ch = WhirChallenger::new(&init_seed);

    let root0 = reader.read_digest64()?;
    ch.observe_digest64(&root0);
    let zook_rho = ch.sample_ext5();
    let mask_target = reader.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_target);
    let gamma = ch.sample_ext5();
    let witness_target = reader.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, witness_target);

    if let Some(cols) = expected_col_evals {
        if cols.len() != p.num_cols {
            return Err(WireError::InvalidParams("expected_col_evals len != num_cols"));
        }
        let mut exp = Ext5::ZERO;
        let mut gp = Ext5::ONE;
        for &cv in cols {
            exp += gp * cv;
            gp *= gamma;
        }
        if exp != witness_target {
            return Err(WireError::Hop4ConstraintMismatch);
        }
    }

    let k = p.folding_factor;
    let num_rounds = p.num_rounds();
    let mut claim = witness_target + zook_rho * mask_target;
    let mut all_folds: Vec<Ext5> = Vec::with_capacity(p.log_n);
    let mut glued: Vec<GluedClaim> = Vec::new();

    let ood0_pts = ch.sample_ext5_vec(p.ood_samples);
    let ood0_vals = reader.read_ext5_vec(p.ood_samples)?;
    for &yv in &ood0_vals {
        ch.observe_tagged_ext5(WhirDomain::Ood, yv);
    }
    let comb_rand = ch.sample_ext5();
    let mut cr_pow = comb_rand;
    for (&z, &yv) in ood0_pts.iter().zip(&ood0_vals) {
        glued.push(GluedClaim {
            scalar: cr_pow,
            fold_start: 0,
            y: z,
        });
        claim += cr_pow * yv;
        cr_pow *= comb_rand;
    }

    let mut current_root = root0;
    let mut residual = Vec::new();

    for r in 0..num_rounds {
        let log_leaves = p.log_leaves_at_round(r);
        let log_domain = p.log_domain_at_round(r);

        let alphas = verify_sumcheck_rounds(&mut claim, k, &mut reader, &mut ch)?;
        all_folds.extend_from_slice(&alphas);

        let is_final = r + 1 == num_rounds;
        let next_step = if !is_final {
            let next_root = reader.read_digest64()?;
            ch.observe_digest64(&next_root);
            let ood_pts = ch.sample_ext5_vec(p.ood_samples);
            let ood_vals = reader.read_ext5_vec(p.ood_samples)?;
            for &yv in &ood_vals {
                ch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some((next_root, ood_pts, ood_vals))
        } else {
            let res_len = 1usize << p.final_log_len;
            residual = reader.read_ext5_vec(res_len)?;
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &residual);
            None
        };

        if p.query_pow_bits > 0 {
            let nonce = reader.read_val()?;
            ch.check_pow(p.query_pow_bits, nonce)?;
        }
        let queries = ch.sample_indices(log_leaves, p.queries[r]);

        let payload_bytes = if r == 0 {
            (p.num_cols + ZOOK_MASK_BASE_COLS) * (1usize << k) * VAL_BYTES
        } else {
            (1usize << k) * EXT5_BYTES
        };
        let opened = verify_pruned_opening(
            &mut reader,
            &current_root,
            log_leaves,
            &queries,
            payload_bytes,
            true,
        )?;

        let mut ys = Vec::with_capacity(queries.len());
        let mut folded_vals = Vec::with_capacity(queries.len());
        for (q, payload) in queries.iter().zip(opened.iter()) {
            let x_base = coset_base_point(*q, log_leaves, log_domain);
            let lane_vals = if r == 0 {
                decode_and_combine_zk_base_leaf(payload, p.num_cols, k, gamma, zook_rho)?
            } else {
                decode_ext5_leaf(payload, k)?
            };
            let (fv, y) = fold_coset_ext5(lane_vals, x_base, &alphas);
            folded_vals.push(fv);
            ys.push(y);
        }

        if let Some((next_root, ood_pts, ood_vals)) = next_step {
            let shift_rand = ch.sample_ext5();
            let mut sr_pow = shift_rand;
            let fold_start = all_folds.len();
            for (&z, &yv) in ood_pts.iter().zip(&ood_vals) {
                glued.push(GluedClaim {
                    scalar: sr_pow,
                    fold_start,
                    y: z,
                });
                claim += sr_pow * yv;
                sr_pow *= shift_rand;
            }
            for (&y, &fv) in ys.iter().zip(&folded_vals) {
                glued.push(GluedClaim {
                    scalar: sr_pow,
                    fold_start,
                    y,
                });
                claim += sr_pow * fv;
                sr_pow *= shift_rand;
            }
            current_root = next_root;
        } else {
            for (qi, (&y, &fv)) in ys.iter().zip(&folded_vals).enumerate() {
                if horner_eval(&residual, y) != fv {
                    return Err(WireError::QueryMismatch {
                        round: r,
                        query: qi,
                    });
                }
            }
        }
    }

    let tail = verify_sumcheck_rounds(&mut claim, p.final_log_len, &mut reader, &mut ch)?;
    reader.finish()?;

    all_folds.extend_from_slice(&tail);
    let mut terminal_weight = eq_eval(&ext_point, &all_folds);
    for g in &glued {
        terminal_weight += g.scalar * pow_weight_eval(g.y, &all_folds[g.fold_start..]);
    }
    let res_eval = mle_eval(&residual, &tail);
    if terminal_weight * res_eval != claim {
        return Err(WireError::TerminalMismatch);
    }
    Ok((root0, witness_target, mask_target))
}

/// Proves a hiding multi-column `v7-whir-128-zk` proof matching
/// `CertiWhir.verifyZkMulti` **bit-for-bit** (single combined Round-0 `C+5`
/// tree, `64 B` leaf salts, ZOOK `maskTarget`, `V7Challenger.init` via `whirAbsorb`).
pub fn prove_whir_zk_multi(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5) {
    params.validate().expect("valid WhirParams");
    assert_eq!(cols.len(), params.num_cols);
    assert_eq!(eval_point.len(), params.log_n);
    let n = 1usize << params.log_n;
    let k = params.folding_factor;
    let num_rounds = params.num_rounds();

    let mut w = eq_table(eval_point);
    let targets: Vec<Ext5> = cols
        .iter()
        .map(|col| {
            col.par_iter()
                .zip(w.par_iter())
                .map(|(&ci, &wi)| ext5_from_base(ci) * wi)
                .reduce(|| Ext5::ZERO, |a, b| a + b)
        })
        .collect();

    let mut witness_cols = cols.to_vec();
    for _ in 0..ZOOK_MASK_BASE_COLS {
        witness_cols.push(csprng_val_vec(n));
    }

    let lde0 = encode_base_columns(&witness_cols, params.log_n, params.initial_log_inv_rate);
    let log_leaves0 = params.log_leaves_at_round(0);
    let salt_seed0 = random_salt_seed();
    let tree0 = if use_cut_tree {
        MerkleTree::build_cut(1usize << log_leaves0, Some(salt_seed0), |idx, buf| {
            write_base_leaf_payload(&lde0, idx, k, buf);
        })
    } else {
        MerkleTree::build_full(1usize << log_leaves0, Some(salt_seed0), |idx, buf| {
            write_base_leaf_payload(&lde0, idx, k, buf);
        })
    };
    let root0 = tree0.root();

    let init_seed = build_whir_multi_init_seed(
        HEADER_ZK,
        &params.init_seed_scalars(ZK_LEAF_SALT_BYTES),
        &params.queries,
        eval_point,
        &targets,
    );
    let mut ch = WhirChallenger::new_v7_compat(&init_seed);
    let mut writer = ProofWriter::new(HEADER_ZK);

    writer.push_digest64(&root0);
    ch.observe_digest64(&root0);
    let zook_rho = ch.sample_ext5();

    let mask_target: Ext5 = (0..n)
        .into_par_iter()
        .map(|i| {
            let g_i = ext5_from_coeffs([
                witness_cols[params.num_cols][i],
                witness_cols[params.num_cols + 1][i],
                witness_cols[params.num_cols + 2][i],
                witness_cols[params.num_cols + 3][i],
                witness_cols[params.num_cols + 4][i],
            ]);
            g_i * w[i]
        })
        .reduce(|| Ext5::ZERO, |a, b| a + b);
    writer.push_ext5(mask_target);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_target);

    let gamma = ch.sample_ext5();
    let mut gamma_pows = Vec::with_capacity(params.num_cols);
    let mut gp = Ext5::ONE;
    for _ in 0..params.num_cols {
        gamma_pows.push(gp);
        gp *= gamma;
    }
    let mut claim = zook_rho * mask_target;
    for (&gc, &tc) in gamma_pows.iter().zip(&targets) {
        claim += gc * tc;
    }
    let mut h: Vec<Ext5> = (0..n)
        .into_par_iter()
        .map(|i| {
            let mut acc = Ext5::ZERO;
            for (c, &gc) in gamma_pows.iter().enumerate() {
                acc += gc * ext5_from_base(witness_cols[c][i]);
            }
            let g_i = ext5_from_coeffs([
                witness_cols[params.num_cols][i],
                witness_cols[params.num_cols + 1][i],
                witness_cols[params.num_cols + 2][i],
                witness_cols[params.num_cols + 3][i],
                witness_cols[params.num_cols + 4][i],
            ]);
            acc + zook_rho * g_i
        })
        .collect();
    drop(witness_cols);

    let ood0_pts = ch.sample_ext5_vec(params.ood_samples);
    let ood0_vals: Vec<Ext5> = ood0_pts.par_iter().map(|&z| horner_eval(&h, z)).collect();
    for &yv in &ood0_vals {
        writer.push_ext5(yv);
        ch.observe_tagged_ext5(WhirDomain::Ood, yv);
    }
    let comb_rand = ch.sample_ext5();
    let mut cr_pow = comb_rand;
    for (&z, &yv) in ood0_pts.iter().zip(&ood0_vals) {
        add_pow_weight_table(&mut w, cr_pow, z);
        claim += cr_pow * yv;
        cr_pow *= comb_rand;
    }

    let mut cur_base_lde: Option<RowMajorMatrix<Val>> = Some(lde0);
    let mut cur_ext_lde: Option<RowMajorMatrix<Val>> = None;
    let mut cur_tree = tree0;

    for r in 0..num_rounds {
        let log_leaves = params.log_leaves_at_round(r);
        let log_domain = params.log_domain_at_round(r);
        let alphas = prove_sumcheck_rounds(&mut h, &mut w, &mut claim, k, &mut writer, &mut ch);
        let is_final = r + 1 == num_rounds;
        let next_step = if !is_final {
            let next_m = params.vars_at_round(r + 1);
            let next_b = params.log_inv_rate_at_round(r + 1);
            let next_log_leaves = params.log_leaves_at_round(r + 1);
            let next_lde = encode_ext5_poly(&h, next_m, next_b);
            let salt_seed_r = random_salt_seed();
            let next_tree = if use_cut_tree {
                MerkleTree::build_cut(1usize << next_log_leaves, Some(salt_seed_r), |idx, buf| {
                    write_ext5_leaf_payload(&next_lde, idx, k, buf);
                })
            } else {
                MerkleTree::build_full(1usize << next_log_leaves, Some(salt_seed_r), |idx, buf| {
                    write_ext5_leaf_payload(&next_lde, idx, k, buf);
                })
            };
            let next_root = next_tree.root();
            writer.push_digest64(&next_root);
            ch.observe_digest64(&next_root);
            let ood_pts = ch.sample_ext5_vec(params.ood_samples);
            let ood_vals: Vec<Ext5> = ood_pts.par_iter().map(|&z| horner_eval(&h, z)).collect();
            for &yv in &ood_vals {
                writer.push_ext5(yv);
                ch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some((next_tree, next_lde, ood_pts, ood_vals))
        } else {
            writer.push_ext5_slice(&h);
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &h);
            None
        };
        if params.query_pow_bits > 0 {
            let nonce = ch.grind_pow(params.query_pow_bits);
            writer.push_val(nonce);
        }
        let queries = ch.sample_indices(log_leaves, params.queries[r]);
        let (opening_bytes, _) = if r == 0 {
            let lde = cur_base_lde.as_ref().unwrap();
            cur_tree.open_pruned(&queries, |idx, buf| {
                write_base_leaf_payload(lde, idx, k, buf);
            })
        } else {
            let lde = cur_ext_lde.as_ref().unwrap();
            cur_tree.open_pruned(&queries, |idx, buf| {
                write_ext5_leaf_payload(lde, idx, k, buf);
            })
        };
        writer.push_opening(opening_bytes);

        let mut ys = Vec::with_capacity(queries.len());
        let mut folded_vals = Vec::with_capacity(queries.len());
        for &q in &queries {
            let x_base = coset_base_point(q, log_leaves, log_domain);
            let lane_vals = if r == 0 {
                let lde = cur_base_lde.as_ref().unwrap();
                let mut buf = Vec::new();
                write_base_leaf_payload(lde, q, k, &mut buf);
                decode_and_combine_zk_base_leaf(&buf, params.num_cols, k, gamma, zook_rho).unwrap()
            } else {
                let lde = cur_ext_lde.as_ref().unwrap();
                let mut buf = Vec::new();
                write_ext5_leaf_payload(lde, q, k, &mut buf);
                decode_ext5_leaf(&buf, k).unwrap()
            };
            let (fv, y) = fold_coset_ext5(lane_vals, x_base, &alphas);
            folded_vals.push(fv);
            ys.push(y);
        }
        if let Some((next_tree, next_lde, ood_pts, ood_vals)) = next_step {
            let shift_rand = ch.sample_ext5();
            let mut sr_pow = shift_rand;
            for (&z, &yv) in ood_pts.iter().zip(&ood_vals) {
                add_pow_weight_table(&mut w, sr_pow, z);
                claim += sr_pow * yv;
                sr_pow *= shift_rand;
            }
            for (&y, &fv) in ys.iter().zip(&folded_vals) {
                add_pow_weight_table(&mut w, sr_pow, y);
                claim += sr_pow * fv;
                sr_pow *= shift_rand;
            }
            cur_base_lde = None;
            cur_ext_lde = Some(next_lde);
            cur_tree = next_tree;
        } else {
            for (qi, (&y, &fv)) in ys.iter().zip(&folded_vals).enumerate() {
                assert_eq!(horner_eval(&h, y), fv, "ZK multi prover final query {qi} mismatch");
            }
        }
    }

    let _tail = prove_sumcheck_rounds(
        &mut h,
        &mut w,
        &mut claim,
        params.final_log_len,
        &mut writer,
        &mut ch,
    );
    (writer.into_proof(), root0, targets, mask_target)
}

/// Verifies a hiding multi-column `v7-whir-128-zk` proof matching
/// `CertiWhir.verifyZkMulti` **bit-for-bit**.
pub fn verify_whir_zk_multi(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    targets: &[Ext5],
) -> Result<(Digest64, Ext5), WireError> {
    params.validate()?;
    if eval_point.len() != params.log_n || targets.len() != params.num_cols {
        return Err(WireError::InvalidParams("eval_point/targets length mismatch"));
    }
    let mut reader = ProofReader::new(proof, HEADER_ZK)?;
    let init_seed = build_whir_multi_init_seed(
        HEADER_ZK,
        &params.init_seed_scalars(ZK_LEAF_SALT_BYTES),
        &params.queries,
        eval_point,
        targets,
    );
    let mut ch = WhirChallenger::new_v7_compat(&init_seed);

    let root0 = reader.read_digest64()?;
    ch.observe_digest64(&root0);
    let zook_rho = ch.sample_ext5();
    let mask_target = reader.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_target);
    let gamma = ch.sample_ext5();
    let mut claim = zook_rho * mask_target;
    let mut gp = Ext5::ONE;
    for &tc in targets {
        claim += gp * tc;
        gp *= gamma;
    }

    let k = params.folding_factor;
    let num_rounds = params.num_rounds();
    let mut all_folds: Vec<Ext5> = Vec::with_capacity(params.log_n);
    let mut glued: Vec<GluedClaim> = Vec::new();

    let ood0_pts = ch.sample_ext5_vec(params.ood_samples);
    let ood0_vals = reader.read_ext5_vec(params.ood_samples)?;
    for &yv in &ood0_vals {
        ch.observe_tagged_ext5(WhirDomain::Ood, yv);
    }
    let comb_rand = ch.sample_ext5();
    let mut cr_pow = comb_rand;
    for (&z, &yv) in ood0_pts.iter().zip(&ood0_vals) {
        glued.push(GluedClaim {
            scalar: cr_pow,
            fold_start: 0,
            y: z,
        });
        claim += cr_pow * yv;
        cr_pow *= comb_rand;
    }

    let mut current_root = root0;
    let mut residual = Vec::new();
    for r in 0..num_rounds {
        let log_leaves = params.log_leaves_at_round(r);
        let log_domain = params.log_domain_at_round(r);
        let alphas = verify_sumcheck_rounds(&mut claim, k, &mut reader, &mut ch)?;
        all_folds.extend_from_slice(&alphas);
        let is_final = r + 1 == num_rounds;
        let next_step = if !is_final {
            let next_root = reader.read_digest64()?;
            ch.observe_digest64(&next_root);
            let ood_pts = ch.sample_ext5_vec(params.ood_samples);
            let ood_vals = reader.read_ext5_vec(params.ood_samples)?;
            for &yv in &ood_vals {
                ch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some((next_root, ood_pts, ood_vals))
        } else {
            let res_len = 1usize << params.final_log_len;
            residual = reader.read_ext5_vec(res_len)?;
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &residual);
            None
        };
        if params.query_pow_bits > 0 {
            let nonce = reader.read_val()?;
            ch.check_pow(params.query_pow_bits, nonce)?;
        }
        let queries = ch.sample_indices(log_leaves, params.queries[r]);
        let payload_bytes = if r == 0 {
            (params.num_cols + ZOOK_MASK_BASE_COLS) * (1usize << k) * VAL_BYTES
        } else {
            (1usize << k) * EXT5_BYTES
        };
        let opened = verify_pruned_opening(
            &mut reader,
            &current_root,
            log_leaves,
            &queries,
            payload_bytes,
            true,
        )?;
        let mut ys = Vec::with_capacity(queries.len());
        let mut folded_vals = Vec::with_capacity(queries.len());
        for (q, payload) in queries.iter().zip(opened.iter()) {
            let x_base = coset_base_point(*q, log_leaves, log_domain);
            let lane_vals = if r == 0 {
                decode_and_combine_zk_base_leaf(payload, params.num_cols, k, gamma, zook_rho)?
            } else {
                decode_ext5_leaf(payload, k)?
            };
            let (fv, y) = fold_coset_ext5(lane_vals, x_base, &alphas);
            folded_vals.push(fv);
            ys.push(y);
        }
        if let Some((next_root, ood_pts, ood_vals)) = next_step {
            let shift_rand = ch.sample_ext5();
            let mut sr_pow = shift_rand;
            let fold_start = all_folds.len();
            for (&z, &yv) in ood_pts.iter().zip(&ood_vals) {
                glued.push(GluedClaim {
                    scalar: sr_pow,
                    fold_start,
                    y: z,
                });
                claim += sr_pow * yv;
                sr_pow *= shift_rand;
            }
            for (&y, &fv) in ys.iter().zip(&folded_vals) {
                glued.push(GluedClaim {
                    scalar: sr_pow,
                    fold_start,
                    y,
                });
                claim += sr_pow * fv;
                sr_pow *= shift_rand;
            }
            current_root = next_root;
        } else {
            for (qi, (&y, &fv)) in ys.iter().zip(&folded_vals).enumerate() {
                if horner_eval(&residual, y) != fv {
                    return Err(WireError::QueryMismatch {
                        round: r,
                        query: qi,
                    });
                }
            }
        }
    }
    let tail = verify_sumcheck_rounds(&mut claim, params.final_log_len, &mut reader, &mut ch)?;
    reader.finish()?;
    all_folds.extend_from_slice(&tail);
    let mut terminal_weight = eq_eval(eval_point, &all_folds);
    for g in &glued {
        terminal_weight += g.scalar * pow_weight_eval(g.y, &all_folds[g.fold_start..]);
    }
    if terminal_weight * mle_eval(&residual, &tail) != claim {
        return Err(WireError::TerminalMismatch);
    }
    Ok((root0, mask_target))
}

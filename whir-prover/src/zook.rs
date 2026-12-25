//! ZOOK (`ePrint 2026/391`) zero-knowledge WHIR (`v7-whir-128-zk`,
//! header `[0xF9, 0x05, 0x00, 0x06]`), matching `Cryptix.CertiWHIR.verifyZkMulti`
//! and `Cryptix.CertiWHIR.verifyZk` **bit-for-bit**!
//!
//! ## Security guarantees (closes `P0-1.1` and `P0-1.2`):
//! 1. **Unconditional MSB Witness Blinding (`P0-1.2`):**
//!    Every witness column `P_col` (length `N = 2^m`) is unconditionally blinded in
//!    the MSB variable (`P_ext(X) = P_col(X) + X^N P_rnd(X)`, length `2*N = 2^(m+1)`,
//!    evaluated at `ext_point = eval_point ++ [0]`). Because `x^N != 0` on the shifted
//!    coset `7 * <omega_D>` and `q_0 * 2^k <= N`, ALL Round-0 coset evaluations
//!    (including antipodal pairs `(x, -x)`) are jointly uniformly random (`tvDist = 0`).
//!    Raw unblinded witness columns are NEVER opened!
//! 2. **Strict ZOOK Fiat-Shamir Order (`P0-1.1`):**
//!    `root_0` (`64 B`, committing `C` MSB-blinded witness columns + `5` base columns
//!    encoding the uniform `Fp^5` masking polynomial `g_ext`, with `64 B` leaf salts)
//!    is observed, then **`maskTarget` (`40 B`) is read AND observed under
//!    `WhirDomain::Sumcheck` STRICTLY BEFORE squeezing `zookRho` and `batchGamma`**.
//! 3. **Single-`TxInit` Rust↔Lean Parity (`P1-1.1`):**
//!    Both `prove_whir_zk` (`num_cols >= 1`) and `prove_whir_zk_multi` share the exact
//!    unified `Cryptix.CertiWHIR.verifyZkMulti` / `verifyZk` wire layout.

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
use crate::transcript::{WhirChallenger, WhirDomain, build_whir_multi_init_seed};
use crate::whir::{
    WhirParams, WhirProofStats, coset_base_point, decode_ext5_leaf, encode_base_columns,
    encode_ext5_poly, fold_coset_ext5, write_base_leaf_payload, write_ext5_leaf_payload,
};
use crate::wire::{HEADER_ZK, ProofReader, ProofWriter, WireError, ZK_LEAF_SALT_BYTES};

/// Number of extra base-field columns holding the `Fp^5` ZOOK masking polynomial `g_ext`.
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

/// Applies MSB witness blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)`) with an
/// explicit randomizer slice `rnd` (length `col.len()`):
/// `ext[0..N] = col[0..N]` (MSB `b_m = 0`), `ext[N..2*N] = rnd[0..N]` (MSB `b_m = 1`).
pub fn msb_blind_column_with_rand(col: &[Val], rnd: &[Val]) -> Vec<Val> {
    assert_eq!(col.len(), rnd.len());
    let mut out = Vec::with_capacity(2 * col.len());
    out.extend_from_slice(col);
    out.extend_from_slice(rnd);
    out
}

/// Applies MSB witness blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)`) using
/// uniform OS CSPRNG randomness (`P0-1.2` fix).
///
/// On the Round-0 coset `7 * <omega_D>`, `x^N != 0` everywhere, so any `t <= N`
/// distinct coset evaluations — including antipodal pairs `(x, -x)` — are jointly
/// uniform with exact `tvDist = 0`!
pub fn msb_blind_column(col: &[Val]) -> Vec<Val> {
    let rnd = csprng_val_vec(col.len());
    msb_blind_column_with_rand(col, &rnd)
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

/// Pre-committed MSB-blinded Round-0 ZK oracle (`C` MSB-blinded witness columns +
/// `5` base columns encoding the uniform `Fp^5` masking polynomial `g_ext`),
/// reused by `hop4_air` so `root_0` is committed BEFORE sampling AIR/LogUp
/// challenges AND authenticates the outer AIR ZOOK mask `g_air` stored in
/// `g_ext[N .. N + 1 + 3*m]`.
pub struct CommittedZkOracle {
    /// Length `C + 5`, each column of length `2 * N = 2^(log_n + 1)`.
    pub ext_cols: Vec<Vec<Val>>,
    pub lde0: RowMajorMatrix<Val>,
    pub tree0: MerkleTree,
    pub root0: Digest64,
}

impl CommittedZkOracle {
    /// Extracts `g_ext[idx]` as an `Ext5` from the last 5 base columns.
    #[inline]
    pub fn mask_coeff(&self, num_cols: usize, idx: usize) -> Ext5 {
        ext5_from_coeffs([
            self.ext_cols[num_cols][idx],
            self.ext_cols[num_cols + 1][idx],
            self.ext_cols[num_cols + 2][idx],
            self.ext_cols[num_cols + 3][idx],
            self.ext_cols[num_cols + 4][idx],
        ])
    }
}

/// Builds a Round-0 MSB-blinded `C + 5` salted Merkle oracle (`64 B` leaf salts).
pub fn commit_zk_oracle(
    params: &WhirParams,
    cols: &[Vec<Val>],
    use_cut_tree: bool,
) -> CommittedZkOracle {
    params.validate_zk().expect("valid ZK WhirParams");
    assert_eq!(cols.len(), params.num_cols);
    let n_base = 1usize << params.log_n;
    for col in cols {
        assert_eq!(col.len(), n_base);
    }
    let p_ext = params.zk_ext_params();
    let n_ext = 1usize << p_ext.log_n;
    let k = p_ext.folding_factor;

    let mut ext_cols: Vec<Vec<Val>> = Vec::with_capacity(params.num_cols + ZOOK_MASK_BASE_COLS);
    for col in cols {
        ext_cols.push(msb_blind_column(col));
    }
    for _ in 0..ZOOK_MASK_BASE_COLS {
        ext_cols.push(csprng_val_vec(n_ext));
    }

    let lde0 = encode_base_columns(&ext_cols, p_ext.log_n, p_ext.initial_log_inv_rate);
    let log_leaves0 = p_ext.log_leaves_at_round(0);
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
    CommittedZkOracle {
        ext_cols,
        lde0,
        tree0,
        root0,
    }
}

/// Optional extra linear-functional opening bundled into WHIR-ZK for `hop4_air`:
/// opens the sparse weight `W_g(z_point)` supported exclusively on the MSB half
/// (`b_m = 1`, indices `N .. N + 1 + 3*m`) against `(r_dots[0..C], mask_eval)`,
/// cryptographically authenticating `mask_eval = g_air(z_point)` via `root_0`
/// with zero extra columns and zero extra Merkle trees!
#[derive(Clone, Debug)]
pub struct ExtraMaskOpening<'a> {
    /// Random-half inner products `⟨W_g(z_point), ext_cols[c]⟩` (`c = 0..C`),
    /// depending ONLY on the fresh CSPRNG upper half `rnd_c` (zero witness leakage!).
    pub r_dots: &'a [Ext5],
    /// Claimed evaluation `mask_eval = g_air(z_point) = ⟨W_g(z_point), g_ext⟩`.
    pub mask_eval: Ext5,
}

/// Evaluates the multilinear extension of the sparse degree-3 ZOOK mask weight
/// `W_g(z_point)` (supported on `N + 0 ↦ 1`, `N + 1 + 3*j + (e-1) ↦ z_point[j]^e`)
/// at `full_point` (length `m + 1`, LSB-first, MSB bit at index `m`).
pub fn sparse_zook_mask_weight_eval(z_point: &[Ext5], full_point: &[Ext5]) -> Ext5 {
    let m = z_point.len();
    assert_eq!(full_point.len(), m + 1);
    let b_msb = full_point[m];
    let lo = &full_point[..m];
    let eq_idx = |idx: usize| -> Ext5 {
        let mut prod = b_msb;
        for (bit, &fp) in lo.iter().enumerate() {
            prod *= if ((idx >> bit) & 1) == 1 {
                fp
            } else {
                Ext5::ONE - fp
            };
        }
        prod
    };
    let mut acc = eq_idx(0);
    for (j, &zj) in z_point.iter().enumerate() {
        let mut zp = zj;
        for e in 0..3usize {
            acc += zp * eq_idx(1 + 3 * j + e);
            zp *= zj;
        }
    }
    acc
}

/// Adds `beta * W_g(z_point)` into the length-`2*N` WHIR weight table `w`.
fn add_sparse_zook_mask_weight_table(w: &mut [Ext5], beta: Ext5, z_point: &[Ext5]) {
    let m = z_point.len();
    let n = 1usize << m;
    assert_eq!(w.len(), 2 * n);
    assert!(1 + 3 * m <= n, "need 1 + 3*log_n <= 2^log_n");
    w[n] += beta;
    for (j, &zj) in z_point.iter().enumerate() {
        let mut zp = zj;
        for e in 0..3usize {
            w[n + 1 + 3 * j + e] += beta * zp;
            zp *= zj;
        }
    }
}

/// Core MSB-blinded WHIR-ZK prover over a pre-committed `CommittedZkOracle`.
/// When `extra_mask` is `None`, the wire format matches `Cryptix.CertiWHIR.verifyZkMulti`
/// (and `verifyZk` for `num_cols = 1`) **bit-for-bit**!
pub fn prove_whir_zk_precommitted(
    params: &WhirParams,
    oracle: CommittedZkOracle,
    eval_point: &[Ext5],
    extra_mask: Option<ExtraMaskOpening<'_>>,
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats) {
    let t0 = std::time::Instant::now();
    params.validate_zk().expect("valid ZK WhirParams");
    assert_eq!(eval_point.len(), params.log_n);
    assert_eq!(oracle.ext_cols.len(), params.num_cols + ZOOK_MASK_BASE_COLS);

    let p_ext = params.zk_ext_params();
    let n_ext = 1usize << p_ext.log_n;
    let k = p_ext.folding_factor;
    let num_rounds = p_ext.num_rounds();
    let root0 = oracle.root0;

    // MSB-blinded evaluation point: `ext_point = eval_point ++ [0]` (MSB bit = 0).
    let mut ext_point = Vec::with_capacity(p_ext.log_n);
    ext_point.extend_from_slice(eval_point);
    ext_point.push(Ext5::ZERO);

    let mut w = eq_table(&ext_point);
    // Witness targets `f̃_c(eval_point) = P̃_{c,ext}(eval_point ++ [0])` (MSB half has w[i]=0).
    let targets: Vec<Ext5> = (0..params.num_cols)
        .map(|c| {
            oracle.ext_cols[c]
                .par_iter()
                .zip(w.par_iter())
                .map(|(&ci, &wi)| ext5_from_base(ci) * wi)
                .reduce(|| Ext5::ZERO, |a, b| a + b)
        })
        .collect();

    // `mask_target = g̃_ext(eval_point ++ [0])` — computed BEFORE squeezing `zook_rho`!
    let mask_target: Ext5 = (0..n_ext)
        .into_par_iter()
        .map(|i| oracle.mask_coeff(params.num_cols, i) * w[i])
        .reduce(|| Ext5::ZERO, |a, b| a + b);

    // Bind witness `(params, eval_point, targets)` under `WHIR_TX_INIT`.
    let init_seed = build_whir_multi_init_seed(
        HEADER_ZK,
        &params.init_seed_scalars(ZK_LEAF_SALT_BYTES),
        &params.queries,
        eval_point,
        &targets,
    );
    let mut ch = WhirChallenger::new(&init_seed);
    let mut writer = ProofWriter::new(HEADER_ZK);

    // 1. Transmit & observe `root_0`.
    writer.push_digest64(&root0);
    ch.observe_digest64(&root0);

    // 2. STRICT ZOOK FIAT-SHAMIR ORDER (P0-1.1):
    //    Write & observe `mask_target` BEFORE squeezing `zook_rho` and `gamma`!
    writer.push_ext5(mask_target);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_target);

    if let Some(ref em) = extra_mask {
        assert_eq!(em.r_dots.len(), params.num_cols);
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, em.r_dots);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, em.mask_eval);
    }

    let zook_rho = ch.sample_ext5();
    let gamma = ch.sample_ext5();
    let beta_mask = if extra_mask.is_some() {
        ch.sample_ext5()
    } else {
        Ext5::ZERO
    };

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
    if let Some(ref em) = extra_mask {
        let mut extra_claim = zook_rho * em.mask_eval;
        for (&gc, &rd) in gamma_pows.iter().zip(em.r_dots.iter()) {
            extra_claim += gc * rd;
        }
        claim += beta_mask * extra_claim;
        add_sparse_zook_mask_weight_table(&mut w, beta_mask, eval_point);
    }

    // Virtual combined polynomial `h_ext = (Σ γ^c P_{c,ext}) + zook_rho * g_ext`.
    let mut h: Vec<Ext5> = (0..n_ext)
        .into_par_iter()
        .map(|i| {
            let mut acc = Ext5::ZERO;
            for (c, &gc) in gamma_pows.iter().enumerate() {
                acc += gc * ext5_from_base(oracle.ext_cols[c][i]);
            }
            acc + zook_rho * oracle.mask_coeff(params.num_cols, i)
        })
        .collect();
    drop(oracle.ext_cols);

    let mut stats = WhirProofStats::default();

    // 3. Round-0 OOD samples on `h_ext`.
    let ood0_pts = ch.sample_ext5_vec(p_ext.ood_samples);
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

    let mut cur_base_lde: Option<RowMajorMatrix<Val>> = Some(oracle.lde0);
    let mut cur_ext_lde: Option<RowMajorMatrix<Val>> = None;
    let mut cur_tree = oracle.tree0;

    for r in 0..num_rounds {
        let log_leaves = p_ext.log_leaves_at_round(r);
        let log_domain = p_ext.log_domain_at_round(r);

        let alphas = prove_sumcheck_rounds(&mut h, &mut w, &mut claim, k, &mut writer, &mut ch);

        let is_final = r + 1 == num_rounds;
        let next_step = if !is_final {
            let next_m = p_ext.vars_at_round(r + 1);
            let next_b = p_ext.log_inv_rate_at_round(r + 1);
            let next_log_leaves = p_ext.log_leaves_at_round(r + 1);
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
            let ood_pts = ch.sample_ext5_vec(p_ext.ood_samples);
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

        if p_ext.query_pow_bits > 0 {
            let nonce = ch.grind_pow(p_ext.query_pow_bits);
            writer.push_val(nonce);
        }
        let queries = ch.sample_indices(log_leaves, p_ext.queries[r]);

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
            (p_ext.num_cols + ZOOK_MASK_BASE_COLS) * (1usize << k) * VAL_BYTES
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
                decode_and_combine_zk_base_leaf(&buf, p_ext.num_cols, k, gamma, zook_rho).unwrap()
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
                assert_eq!(horner_eval(&h, y), fv, "ZK prover final query {qi} mismatch");
            }
        }
    }

    let _tail = prove_sumcheck_rounds(
        &mut h,
        &mut w,
        &mut claim,
        p_ext.final_log_len,
        &mut writer,
        &mut ch,
    );

    stats.front_bytes = writer.front_len();
    stats.openings_bytes = writer.openings_bytes();
    let proof = writer.into_proof();
    stats.total_bytes = proof.len();
    stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    (proof, root0, targets, mask_target, stats)
}

/// Core MSB-blinded WHIR-ZK verifier. When `extra_mask` is `None`, matches
/// `Cryptix.CertiWHIR.verifyZkMulti` (and `verifyZk` for `num_cols = 1`) **bit-for-bit**!
pub fn verify_whir_zk_with_weight(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    targets: &[Ext5],
    extra_mask: Option<ExtraMaskOpening<'_>>,
) -> Result<(Digest64, Ext5), WireError> {
    params.validate_zk()?;
    if eval_point.len() != params.log_n || targets.len() != params.num_cols {
        return Err(WireError::InvalidParams("eval_point/targets length mismatch"));
    }
    let p_ext = params.zk_ext_params();
    let mut ext_point = Vec::with_capacity(p_ext.log_n);
    ext_point.extend_from_slice(eval_point);
    ext_point.push(Ext5::ZERO);

    let mut reader = ProofReader::new(proof, HEADER_ZK)?;
    let init_seed = build_whir_multi_init_seed(
        HEADER_ZK,
        &params.init_seed_scalars(ZK_LEAF_SALT_BYTES),
        &params.queries,
        eval_point,
        targets,
    );
    let mut ch = WhirChallenger::new(&init_seed);

    let root0 = reader.read_digest64()?;
    ch.observe_digest64(&root0);

    // STRICT ZOOK FIAT-SHAMIR ORDER (P0-1.1):
    // Read & observe `mask_target` BEFORE squeezing `zook_rho` and `gamma`!
    let mask_target = reader.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_target);

    if let Some(ref em) = extra_mask {
        if em.r_dots.len() != params.num_cols {
            return Err(WireError::InvalidParams("r_dots length != num_cols"));
        }
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, em.r_dots);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, em.mask_eval);
    }

    let zook_rho = ch.sample_ext5();
    let gamma = ch.sample_ext5();
    let beta_mask = if extra_mask.is_some() {
        ch.sample_ext5()
    } else {
        Ext5::ZERO
    };

    let mut claim = zook_rho * mask_target;
    let mut gp = Ext5::ONE;
    for &tc in targets {
        claim += gp * tc;
        gp *= gamma;
    }
    if let Some(ref em) = extra_mask {
        let mut extra_claim = zook_rho * em.mask_eval;
        let mut gp2 = Ext5::ONE;
        for &rd in em.r_dots {
            extra_claim += gp2 * rd;
            gp2 *= gamma;
        }
        claim += beta_mask * extra_claim;
    }

    let k = p_ext.folding_factor;
    let num_rounds = p_ext.num_rounds();
    let mut all_folds: Vec<Ext5> = Vec::with_capacity(p_ext.log_n);
    let mut glued: Vec<GluedClaim> = Vec::new();

    let ood0_pts = ch.sample_ext5_vec(p_ext.ood_samples);
    let ood0_vals = reader.read_ext5_vec(p_ext.ood_samples)?;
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
        let log_leaves = p_ext.log_leaves_at_round(r);
        let log_domain = p_ext.log_domain_at_round(r);
        let alphas = verify_sumcheck_rounds(&mut claim, k, &mut reader, &mut ch)?;
        all_folds.extend_from_slice(&alphas);
        let is_final = r + 1 == num_rounds;
        let next_step = if !is_final {
            let next_root = reader.read_digest64()?;
            ch.observe_digest64(&next_root);
            let ood_pts = ch.sample_ext5_vec(p_ext.ood_samples);
            let ood_vals = reader.read_ext5_vec(p_ext.ood_samples)?;
            for &yv in &ood_vals {
                ch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some((next_root, ood_pts, ood_vals))
        } else {
            let res_len = 1usize << p_ext.final_log_len;
            residual = reader.read_ext5_vec(res_len)?;
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &residual);
            None
        };
        if p_ext.query_pow_bits > 0 {
            let nonce = reader.read_val()?;
            ch.check_pow(p_ext.query_pow_bits, nonce)?;
        }
        let queries = ch.sample_indices(log_leaves, p_ext.queries[r]);
        let payload_bytes = if r == 0 {
            (p_ext.num_cols + ZOOK_MASK_BASE_COLS) * (1usize << k) * VAL_BYTES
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
                decode_and_combine_zk_base_leaf(payload, p_ext.num_cols, k, gamma, zook_rho)?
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
    let tail = verify_sumcheck_rounds(&mut claim, p_ext.final_log_len, &mut reader, &mut ch)?;
    reader.finish()?;
    all_folds.extend_from_slice(&tail);
    let mut terminal_weight = eq_eval(&ext_point, &all_folds);
    if extra_mask.is_some() {
        terminal_weight += beta_mask * sparse_zook_mask_weight_eval(eval_point, &all_folds);
    }
    for g in &glued {
        terminal_weight += g.scalar * pow_weight_eval(g.y, &all_folds[g.fold_start..]);
    }
    if terminal_weight * mle_eval(&residual, &tail) != claim {
        return Err(WireError::TerminalMismatch);
    }
    Ok((root0, mask_target))
}

/// Proves a hiding `v7-whir-128-zk` proof (`[0xF9, 0x05, 0x00, 0x06]`) matching
/// `Cryptix.CertiWHIR.verifyZk` (`num_cols == 1`) and `verifyZkMulti` **bit-for-bit**
/// (MSB witness blinding, strict ZOOK FS order, `64 B` leaf salts, single-`TxInit`).
pub fn prove_whir_zk(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats) {
    let t0 = std::time::Instant::now();
    let oracle = commit_zk_oracle(params, cols, use_cut_tree);
    let (proof, root0, targets, mask_target, mut stats) =
        prove_whir_zk_precommitted(params, oracle, eval_point, None, use_cut_tree);
    stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    (proof, root0, targets, mask_target, stats)
}

/// Proves a hiding multi-column `v7-whir-128-zk` proof matching
/// `Cryptix.CertiWHIR.verifyZkMulti` **bit-for-bit**.
pub fn prove_whir_zk_multi(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5) {
    let (proof, root0, targets, mask_target, _stats) =
        prove_whir_zk(params, cols, eval_point, use_cut_tree);
    (proof, root0, targets, mask_target)
}

/// Verifies a hiding `v7-whir-128-zk` proof matching `Cryptix.CertiWHIR.verifyZk`
/// (`targets.len() == 1`) and `verifyZkMulti` **bit-for-bit**.
pub fn verify_whir_zk(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    targets: &[Ext5],
) -> Result<(Digest64, Ext5), WireError> {
    verify_whir_zk_with_weight(params, proof, eval_point, targets, None)
}

/// Verifies a hiding multi-column `v7-whir-128-zk` proof matching
/// `Cryptix.CertiWHIR.verifyZkMulti` **bit-for-bit**.
pub fn verify_whir_zk_multi(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    targets: &[Ext5],
) -> Result<(Digest64, Ext5), WireError> {
    verify_whir_zk_with_weight(params, proof, eval_point, targets, None)
}

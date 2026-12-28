//! Offline non-depleting `CertiWHIR` RS Weight MLE Commitments (`C_W`),
//! supporting:
//! 1. **Open-weight direct MLE opening** against fixed offline `64 B` root `C_W`
//!    (`HEADER_OPEN_WEIGHT = [0xF9, 0x06, 0x00, 0x06]`), reusing `CertiWHIR`'s
//!    exact MSB-blinded `64 B`-salted round-by-round core.
//! 2. **Private-weight blinded `ZOOK` evaluation opening** against fixed offline `C_W`
//!    and a fresh per-query CSPRNG 5-column masking oracle `C_M` (`HEADER_PRIVATE_WEIGHT = [0xF9, 0x07, 0x00, 0x06]`),
//!    revealing ONLY `u = W̃(z) + ρ · M̃(z)` (`tvDist = 0` for `ρ != 0`, preventing
//!    linear-algebra recovery of `W` across ∞ queries!).
//! 3. **`B2M16 ↔ CertiWHIR` Offline Binding Certificate**
//!    (`HEADER_WEIGHT_BINDING = [0xF9, 0x0C, 0x00, 0x06]`), preserving full
//!    `TensorBlobV1` (`0xE9 14`) interoperability.
//!
//! 100% pure RFC 7693 `BLAKE2b-512` + `Goldilocks^5` (NO algebraic hashes).

use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;
use rayon::prelude::*;
use whir_prover::field_ext5::{
    DIGEST64_BYTES, Digest64, EXT5_BYTES, Ext5, VAL_BYTES, Val, bytes_to_digest64,
    digest64_to_bytes, ext5_from_base, ext5_from_coeffs, ext5_from_le_bytes, ext5_to_le_bytes,
    horner_eval, val_from_le_bytes,
};
use whir_prover::merkle::{MerkleTree, random_salt_seed, verify_pruned_opening};
use whir_prover::sumcheck::{
    add_pow_weight_table, eq_eval, eq_table, mle_eval, mle_eval_base, pow_weight_eval,
    prove_sumcheck_rounds, verify_sumcheck_rounds,
};
use whir_prover::transcript::{WhirChallenger, WhirDomain, build_whir_multi_init_seed};
use whir_prover::whir::{
    WhirParams, WhirProofStats, coset_base_point, decode_and_combine_base_leaf, decode_ext5_leaf,
    encode_base_columns, encode_ext5_poly, fold_coset_ext5, write_base_leaf_payload,
    write_ext5_leaf_payload,
};
use whir_prover::wire::{ProofReader, ProofWriter, WireError, ZK_LEAF_SALT_BYTES};
use whir_prover::zook::{ZOOK_MASK_BASE_COLS, csprng_val_vec, msb_blind_column};

use crate::b2m16::{
    TensorBlobError, WeightDType, b2m16_root, decode_tensor_blob_v1_2d,
    decode_weights_to_goldilocks, encode_tensor_blob_v1_2d, pad_matrix_row_major,
};

/// 4-byte wire header for open-weight direct MLE opening against offline `C_W`.
pub const HEADER_OPEN_WEIGHT: [u8; 4] = [0xF9, 0x06, 0x00, 0x06];

/// 4-byte wire header for private-weight blinded `ZOOK` opening against `(C_W, C_M)`.
pub const HEADER_PRIVATE_WEIGHT: [u8; 4] = [0xF9, 0x07, 0x00, 0x06];

/// 4-byte wire header for `B2M16 ↔ CertiWHIR` offline binding certificate.
pub const HEADER_WEIGHT_BINDING: [u8; 4] = [0xF9, 0x0C, 0x00, 0x06];

/// Security preset selector for ML `CertiWHIR` parameters.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum SecurityPreset {
    /// Full 128-bit PQ QROM `CDHZ25` query ladder (`b0 = 6`, `k = 3`, `ood = 2`,
    /// `queries = [86, 63, 50, 41]` at `log_n = 20`) with caller-configurable `qpow_bits`
    /// (`28` for production 128-bit PQ, `0` or `12` for rapid CPU sweeps).
    Pq128Cdhz25 { qpow_bits: usize },
    /// Fast valid `CertiWHIR` ladder for small-domain unit tests & Lean cross-check KATs
    /// (`qpow_bits = 0`, `validate_zk()` + Lean `shapeValid` satisfied).
    FastTest,
}

/// Builds a structurally valid `WhirParams` (`validate_zk()` AND Lean `shapeValid` OK)
/// for any `log_n >= 6` and `num_cols >= 1`.
pub fn ml_whir_params(log_n: usize, num_cols: usize, preset: SecurityPreset) -> WhirParams {
    assert!(log_n >= 6, "ml_whir_params requires log_n >= 6");
    assert!(num_cols >= 1, "ml_whir_params requires num_cols >= 1");

    let params = match preset {
        SecurityPreset::Pq128Cdhz25 { qpow_bits } => {
            if log_n >= 12 {
                // `k = 3`, `b0 = 6`, `shrink = 1`, `ood = 2`:
                // For `log_n = 20`: `fln = 8`, `num_rounds = 4`, `queries = [86, 63, 50, 41]`
                // matching `WhirParams::cdhz25_2p20_zk` bit-for-bit!
                let k = 3usize;
                let max_rounds = ((log_n - 6) / k).clamp(1, 4);
                let fln = log_n - max_rounds * k;
                let base_q = [86usize, 63, 50, 41];
                let mut queries = base_q[..max_rounds].to_vec();
                // Ensure `q_0 * 2^k + 5 * (ood + 2) <= 2^log_n` (always holds for `log_n >= 12`
                // since `86 * 8 + 20 = 708 <= 4096`).
                let cap_q0 = ((1usize << log_n).saturating_sub(20)) / (1usize << k);
                if queries[0] > cap_q0 {
                    queries[0] = cap_q0.max(1);
                }
                WhirParams {
                    log_n,
                    num_cols,
                    initial_log_inv_rate: 6,
                    folding_factor: k,
                    domain_shrink: 1,
                    final_log_len: fln,
                    ood_samples: 2,
                    query_pow_bits: qpow_bits,
                    queries,
                }
            } else {
                // Small `log_n ∈ 6..=11`: use `k = 2`, `b0 = 4`, `ood = 2`.
                let k = 2usize;
                let num_rounds = ((log_n - 4) / k).clamp(1, 3);
                let fln = log_n - num_rounds * k;
                let cap_q0 = ((1usize << log_n).saturating_sub(20)) / (1usize << k);
                let base_q = [32usize, 24, 18];
                let mut queries = base_q[..num_rounds].to_vec();
                queries[0] = queries[0].min(cap_q0).max(1);
                WhirParams {
                    log_n,
                    num_cols,
                    initial_log_inv_rate: 4,
                    folding_factor: k,
                    domain_shrink: 1,
                    final_log_len: fln,
                    ood_samples: 2,
                    query_pow_bits: qpow_bits,
                    queries,
                }
            }
        }
        SecurityPreset::FastTest => {
            if log_n >= 10 {
                let k = 3usize;
                let num_rounds = ((log_n - 4) / k).clamp(1, 3);
                let fln = log_n - num_rounds * k;
                let base_q = [12usize, 8, 6];
                WhirParams {
                    log_n,
                    num_cols,
                    initial_log_inv_rate: 3,
                    folding_factor: k,
                    domain_shrink: 1,
                    final_log_len: fln,
                    ood_samples: 2,
                    query_pow_bits: 0,
                    queries: base_q[..num_rounds].to_vec(),
                }
            } else {
                let k = 2usize;
                let num_rounds = ((log_n - 2) / k).clamp(1, 2);
                let fln = log_n - num_rounds * k;
                let cap_q0 = ((1usize << log_n).saturating_sub(20)) / (1usize << k);
                let mut queries = vec![4usize; num_rounds];
                queries[0] = queries[0].min(cap_q0).max(1);
                WhirParams {
                    log_n,
                    num_cols,
                    initial_log_inv_rate: 3,
                    folding_factor: k,
                    domain_shrink: 1,
                    final_log_len: fln,
                    ood_samples: 2,
                    query_pow_bits: 0,
                    queries,
                }
            }
        }
    };
    params
        .validate_zk()
        .expect("ml_whir_params must satisfy validate_zk()");
    params
}

/// Proof size & timing statistics for a weight MLE opening.
#[derive(Clone, Debug, Default)]
pub struct WeightOpeningStats {
    pub whir_stats: WhirProofStats,
    pub total_bytes: usize,
    pub prove_ms: f64,
}

/// Offline non-depleting multi-column `CertiWHIR` RS Weight MLE commitment
/// (`W_c + Z_H · R_c` MSB-blinded, `64 B` leaf salts under `WHIR_ZK_LEAF` → `64 B` root `C_W`).
///
/// Immutable and reusable across arbitrarily many queries (`&self` openings, ZERO
/// stateful/depleting `isk`!).
#[derive(Clone)]
pub struct MultiWeightCommitment {
    pub params: WhirParams,
    /// Original unblinded weight columns (`num_cols` vectors of length `2^log_n`).
    pub cols: Vec<Vec<Val>>,
    /// MSB-blinded weight columns (`W_c || R_c`, each length `2^(log_n + 1)`).
    pub ext_cols: Vec<Vec<Val>>,
    /// Round-0 Reed–Solomon coset evaluation matrix (bit-reversed rows).
    pub lde0: RowMajorMatrix<Val>,
    /// Round-0 salted binary `BLAKE2b-512` Merkle tree (`64 B` leaf salts).
    pub tree0: MerkleTree,
    /// Public `64 B` non-depleting weight commitment root `C_W`.
    pub root: Digest64,
    /// Offline commit latency in milliseconds.
    pub commit_ms: f64,
}

impl MultiWeightCommitment {
    /// Commits `cols` (`num_cols` vectors of length `2^params.log_n`) ONCE offline
    /// as MSB-blinded RS multilinear polynomials (`W_c + Z_H · R_c`) with `64 B` leaf salts.
    pub fn commit(params: WhirParams, cols: Vec<Vec<Val>>, use_cut_tree: bool) -> Self {
        let t0 = std::time::Instant::now();
        params.validate_zk().expect("valid ZK WhirParams");
        assert_eq!(cols.len(), params.num_cols);
        let n_base = 1usize << params.log_n;
        for col in &cols {
            assert_eq!(col.len(), n_base);
        }
        let p_ext = params.zk_ext_params();
        let k = p_ext.folding_factor;
        let ext_cols: Vec<Vec<Val>> = cols.iter().map(|c| msb_blind_column(c)).collect();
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
        let root = tree0.root();
        let commit_ms = t0.elapsed().as_secs_f64() * 1000.0;
        Self {
            params,
            cols,
            ext_cols,
            lde0,
            tree0,
            root,
            commit_ms,
        }
    }

    /// Evaluates each committed column's MLE `W̃_c(eval_point)` directly.
    pub fn eval_mle(&self, eval_point: &[Ext5]) -> Vec<Ext5> {
        assert_eq!(eval_point.len(), self.params.log_n);
        let w = eq_table(eval_point);
        self.cols
            .iter()
            .map(|col| {
                col.par_iter()
                    .zip(w.par_iter())
                    .map(|(&ci, &wi)| ext5_from_base(ci) * wi)
                    .reduce(|| Ext5::ZERO, |a, b| a + b)
            })
            .collect()
    }

    /// **Open-Weight Direct MLE Opening** (`HEADER_OPEN_WEIGHT = [0xF9, 0x06, 0x00, 0x06]`):
    /// opens all `C` columns of this offline commitment at `eval_point` without mutating
    /// or re-committing `self` (reusable across ∞ queries!).
    ///
    /// Matches `Cryptix.CertiWHIR.Zkml.WeightCommit.verifyOpenWeightMulti` **bit-for-bit**.
    pub fn open_direct(
        &self,
        eval_point: &[Ext5],
        use_cut_tree: bool,
    ) -> (Vec<u8>, Vec<Ext5>, WeightOpeningStats) {
        let t0 = std::time::Instant::now();
        assert_eq!(eval_point.len(), self.params.log_n);

        let p_ext = self.params.zk_ext_params();
        let n_ext = 1usize << p_ext.log_n;
        let k = p_ext.folding_factor;
        let num_rounds = p_ext.num_rounds();

        let mut ext_point = Vec::with_capacity(p_ext.log_n);
        ext_point.extend_from_slice(eval_point);
        ext_point.push(Ext5::ZERO);

        let mut w = eq_table(&ext_point);
        let targets: Vec<Ext5> = (0..self.params.num_cols)
            .map(|c| {
                self.ext_cols[c]
                    .par_iter()
                    .zip(w.par_iter())
                    .map(|(&ci, &wi)| ext5_from_base(ci) * wi)
                    .reduce(|| Ext5::ZERO, |a, b| a + b)
            })
            .collect();

        let init_seed = build_whir_multi_init_seed(
            HEADER_OPEN_WEIGHT,
            &self.params.init_seed_scalars(ZK_LEAF_SALT_BYTES),
            &self.params.queries,
            eval_point,
            &targets,
        );
        let mut ch = WhirChallenger::new(&init_seed);
        let mut writer = ProofWriter::new(HEADER_OPEN_WEIGHT);

        writer.push_digest64(&self.root);
        ch.observe_digest64(&self.root);
        let gamma = ch.sample_ext5();

        let mut gamma_pows = Vec::with_capacity(self.params.num_cols);
        let mut gp = Ext5::ONE;
        for _ in 0..self.params.num_cols {
            gamma_pows.push(gp);
            gp *= gamma;
        }
        let mut claim = Ext5::ZERO;
        for (&gc, &tc) in gamma_pows.iter().zip(&targets) {
            claim += gc * tc;
        }

        let mut h: Vec<Ext5> = (0..n_ext)
            .into_par_iter()
            .map(|i| {
                let mut acc = Ext5::ZERO;
                for (c, &gc) in gamma_pows.iter().enumerate() {
                    acc += gc * ext5_from_base(self.ext_cols[c][i]);
                }
                acc
            })
            .collect();

        let mut stats = WhirProofStats::default();

        // Round-0 OOD samples on `h`.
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

        let mut cur_ext_lde: Option<RowMajorMatrix<Val>> = None;
        let mut cur_ext_tree: Option<MerkleTree> = None;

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
                    MerkleTree::build_cut(
                        1usize << next_log_leaves,
                        Some(salt_seed_r),
                        |idx, buf| write_ext5_leaf_payload(&next_lde, idx, k, buf),
                    )
                } else {
                    MerkleTree::build_full(
                        1usize << next_log_leaves,
                        Some(salt_seed_r),
                        |idx, buf| write_ext5_leaf_payload(&next_lde, idx, k, buf),
                    )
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
                self.tree0.open_pruned(&queries, |idx, buf| {
                    write_base_leaf_payload(&self.lde0, idx, k, buf);
                })
            } else {
                let lde = cur_ext_lde.as_ref().unwrap();
                cur_ext_tree
                    .as_ref()
                    .unwrap()
                    .open_pruned(&queries, |idx, buf| {
                        write_ext5_leaf_payload(lde, idx, k, buf);
                    })
            };
            let leaf_unit = if r == 0 {
                p_ext.num_cols * (1usize << k) * VAL_BYTES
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
                    let mut buf = Vec::new();
                    write_base_leaf_payload(&self.lde0, q, k, &mut buf);
                    decode_and_combine_base_leaf(&buf, p_ext.num_cols, k, gamma).unwrap()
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
                cur_ext_lde = Some(next_lde);
                cur_ext_tree = Some(next_tree);
            } else {
                for (qi, (&y, &fv)) in ys.iter().zip(&folded_vals).enumerate() {
                    assert_eq!(horner_eval(&h, y), fv, "open-weight final query {qi} mismatch");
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
        let out_stats = WeightOpeningStats {
            total_bytes: proof.len(),
            prove_ms: stats.prove_ms,
            whir_stats: stats,
        };
        (proof, targets, out_stats)
    }

    /// **Private-Weight Blinded `ZOOK` Evaluation Opening**
    /// (`HEADER_PRIVATE_WEIGHT = [0xF9, 0x07, 0x00, 0x06]`):
    /// combines this offline commitment `C_W` with a **fresh per-query** 5-column
    /// CSPRNG masking oracle `C_M` and proves ONLY the blinded evaluation
    /// `u = (Σ γ^c W̃_c(z)) + ρ · M̃(z)` — NEVER revealing `W̃_c(z)` in the clear!
    ///
    /// When `external_rho` is `Some(rho)` (used by Private Thaler Matmul Sumcheck with
    /// `num_cols == 1`), binds directly to the caller's `(mask_oracle.root, rho, u)` so
    /// the outer blinded sumcheck and inner `CertiWHIR` opening share the exact same
    /// blinding polynomial `M` and challenge `ρ`.
    pub fn open_private_zook_with_mask(
        &self,
        mask: &PrivateWeightMaskOracle,
        eval_point: &[Ext5],
        external_rho: Option<Ext5>,
        use_cut_tree: bool,
    ) -> (Vec<u8>, Digest64, Ext5, Ext5, WeightOpeningStats) {
        let t0 = std::time::Instant::now();
        assert_eq!(eval_point.len(), self.params.log_n);
        assert_eq!(mask.log_n, self.params.log_n);
        assert_eq!(mask.log_inv_rate, self.params.initial_log_inv_rate);
        assert_eq!(mask.folding_factor, self.params.folding_factor);
        if external_rho.is_some() {
            assert_eq!(
                self.params.num_cols, 1,
                "externally-bound private ZOOK opening uses num_cols == 1"
            );
        }

        let p_ext = self.params.zk_ext_params();
        let n_ext = 1usize << p_ext.log_n;
        let k = p_ext.folding_factor;
        let num_rounds = p_ext.num_rounds();

        let mut ext_point = Vec::with_capacity(p_ext.log_n);
        ext_point.extend_from_slice(eval_point);
        ext_point.push(Ext5::ZERO);

        let mut w = eq_table(&ext_point);
        let w_evals: Vec<Ext5> = (0..self.params.num_cols)
            .map(|c| {
                self.ext_cols[c]
                    .par_iter()
                    .zip(w.par_iter())
                    .map(|(&ci, &wi)| ext5_from_base(ci) * wi)
                    .reduce(|| Ext5::ZERO, |a, b| a + b)
            })
            .collect();
        let m_eval: Ext5 = (0..n_ext)
            .into_par_iter()
            .map(|i| mask.coeff_at(i) * w[i])
            .reduce(|| Ext5::ZERO, |a, b| a + b);

        let is_bound = external_rho.is_some();
        let init_seed = build_private_weight_init_seed(
            &self.params,
            eval_point,
            external_rho,
            is_bound.then(|| w_evals[0] + external_rho.unwrap() * m_eval),
        );
        let mut ch = WhirChallenger::new(&init_seed);
        let mut writer = ProofWriter::new(HEADER_PRIVATE_WEIGHT);

        // 1. Transmit & observe `root_w` and fresh per-query `root_m`.
        writer.push_digest64(&self.root);
        ch.observe_digest64(&self.root);
        writer.push_digest64(&mask.root);
        ch.observe_digest64(&mask.root);

        // 2. Determine `(zook_rho, gamma)` and blinded evaluation target `u`.
        let (zook_rho, gamma, blinded_target) = match external_rho {
            Some(rho) => {
                assert_ne!(rho, Ext5::ZERO, "external ZOOK blinding challenge rho must be nonzero");
                let u = w_evals[0] + rho * m_eval;
                writer.push_ext5(u);
                ch.observe_tagged_ext5(WhirDomain::Sumcheck, u);
                (rho, Ext5::ONE, u)
            }
            None => {
                let rho = ch.sample_ext5();
                assert_ne!(rho, Ext5::ZERO, "sampled ZOOK rho was zero");
                let gamma = ch.sample_ext5();
                let mut u = rho * m_eval;
                let mut gp = Ext5::ONE;
                for &we in &w_evals {
                    u += gp * we;
                    gp *= gamma;
                }
                writer.push_ext5(u);
                ch.observe_tagged_ext5(WhirDomain::Sumcheck, u);
                (rho, gamma, u)
            }
        };

        let mut gamma_pows = Vec::with_capacity(self.params.num_cols);
        let mut gp = Ext5::ONE;
        for _ in 0..self.params.num_cols {
            gamma_pows.push(gp);
            gp *= gamma;
        }
        let mut claim = blinded_target;

        // Virtual combined polynomial `h_ext = (Σ γ^c W_{c,ext}) + zook_rho * M_ext`.
        let mut h: Vec<Ext5> = (0..n_ext)
            .into_par_iter()
            .map(|i| {
                let mut acc = Ext5::ZERO;
                for (c, &gc) in gamma_pows.iter().enumerate() {
                    acc += gc * ext5_from_base(self.ext_cols[c][i]);
                }
                acc + zook_rho * mask.coeff_at(i)
            })
            .collect();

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

        let mut cur_ext_lde: Option<RowMajorMatrix<Val>> = None;
        let mut cur_ext_tree: Option<MerkleTree> = None;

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
                    MerkleTree::build_cut(
                        1usize << next_log_leaves,
                        Some(salt_seed_r),
                        |idx, buf| write_ext5_leaf_payload(&next_lde, idx, k, buf),
                    )
                } else {
                    MerkleTree::build_full(
                        1usize << next_log_leaves,
                        Some(salt_seed_r),
                        |idx, buf| write_ext5_leaf_payload(&next_lde, idx, k, buf),
                    )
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

            let mut uniq = queries.clone();
            uniq.sort_unstable();
            uniq.dedup();
            if r == 0 {
                let (open_w, sib_w) = self.tree0.open_pruned(&queries, |idx, buf| {
                    write_base_leaf_payload(&self.lde0, idx, k, buf);
                });
                let (open_m, sib_m) = mask.tree0.open_pruned(&queries, |idx, buf| {
                    write_base_leaf_payload(&mask.lde0, idx, k, buf);
                });
                writer.push_opening(open_w);
                writer.push_opening(open_m);
                let leaf_unit = (p_ext.num_cols + ZOOK_MASK_BASE_COLS) * (1usize << k) * VAL_BYTES;
                stats.round_leaf_bytes.push(uniq.len() * leaf_unit);
                stats.round_salt_bytes.push(2 * uniq.len() * ZK_LEAF_SALT_BYTES);
                stats.round_sibling_count.push(sib_w + sib_m);
            } else {
                let lde = cur_ext_lde.as_ref().unwrap();
                let (open_r, sib_r) = cur_ext_tree
                    .as_ref()
                    .unwrap()
                    .open_pruned(&queries, |idx, buf| {
                        write_ext5_leaf_payload(lde, idx, k, buf);
                    });
                writer.push_opening(open_r);
                stats
                    .round_leaf_bytes
                    .push(uniq.len() * (1usize << k) * EXT5_BYTES);
                stats.round_salt_bytes.push(uniq.len() * ZK_LEAF_SALT_BYTES);
                stats.round_sibling_count.push(sib_r);
            }

            let mut ys = Vec::with_capacity(queries.len());
            let mut folded_vals = Vec::with_capacity(queries.len());
            for &q in &queries {
                let x_base = coset_base_point(q, log_leaves, log_domain);
                let lane_vals = if r == 0 {
                    let mut buf_w = Vec::new();
                    write_base_leaf_payload(&self.lde0, q, k, &mut buf_w);
                    let mut buf_m = Vec::new();
                    write_base_leaf_payload(&mask.lde0, q, k, &mut buf_m);
                    decode_and_combine_two_tree_zk_leaf(
                        &buf_w,
                        &buf_m,
                        p_ext.num_cols,
                        k,
                        gamma,
                        zook_rho,
                    )
                    .unwrap()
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
                cur_ext_lde = Some(next_lde);
                cur_ext_tree = Some(next_tree);
            } else {
                for (qi, (&y, &fv)) in ys.iter().zip(&folded_vals).enumerate() {
                    assert_eq!(
                        horner_eval(&h, y),
                        fv,
                        "private-weight final query {qi} mismatch"
                    );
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
        let out_stats = WeightOpeningStats {
            total_bytes: proof.len(),
            prove_ms: stats.prove_ms,
            whir_stats: stats,
        };
        (proof, mask.root, zook_rho, blinded_target, out_stats)
    }

    /// Convenience standalone private-weight `ZOOK` opening generating a fresh CSPRNG
    /// masking oracle per query.
    pub fn open_private_zook(
        &self,
        eval_point: &[Ext5],
        use_cut_tree: bool,
    ) -> (Vec<u8>, Digest64, Ext5, Ext5, WeightOpeningStats) {
        let mask = PrivateWeightMaskOracle::sample(&self.params, use_cut_tree);
        self.open_private_zook_with_mask(&mask, eval_point, None, use_cut_tree)
    }
}

/// Fresh per-query CSPRNG 5-column MSB-blinded `Ext5` masking oracle `C_M`
/// used by private-weight blinded `ZOOK` openings and private Thaler matmul sumchecks.
#[derive(Clone)]
pub struct PrivateWeightMaskOracle {
    pub log_n: usize,
    pub log_inv_rate: usize,
    pub folding_factor: usize,
    /// 5 base-field columns of length `2^(log_n + 1)` encoding `M_ext ∈ Ext5^{2*N}`.
    pub ext_cols: Vec<Vec<Val>>,
    pub lde0: RowMajorMatrix<Val>,
    pub tree0: MerkleTree,
    pub root: Digest64,
}

impl PrivateWeightMaskOracle {
    /// Samples a fresh OS CSPRNG 5-column MSB-blinded masking polynomial and commits
    /// it into a `64 B`-salted binary `BLAKE2b-512` Merkle tree.
    pub fn sample(params: &WhirParams, use_cut_tree: bool) -> Self {
        params.validate_zk().expect("valid ZK WhirParams");
        let p_ext = params.zk_ext_params();
        let n_ext = 1usize << p_ext.log_n;
        let k = p_ext.folding_factor;
        let ext_cols: Vec<Vec<Val>> = (0..ZOOK_MASK_BASE_COLS)
            .map(|_| csprng_val_vec(n_ext))
            .collect();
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
        let root = tree0.root();
        Self {
            log_n: params.log_n,
            log_inv_rate: params.initial_log_inv_rate,
            folding_factor: params.folding_factor,
            ext_cols,
            lde0,
            tree0,
            root,
        }
    }

    /// Returns `M_ext[idx]` as an `Ext5` element (`0 <= idx < 2^(log_n + 1)`).
    #[inline]
    pub fn coeff_at(&self, idx: usize) -> Ext5 {
        ext5_from_coeffs([
            self.ext_cols[0][idx],
            self.ext_cols[1][idx],
            self.ext_cols[2][idx],
            self.ext_cols[3][idx],
            self.ext_cols[4][idx],
        ])
    }

    /// Returns the data-half mask vector `M[0..2^log_n]` as `Vec<Ext5>`.
    pub fn data_half_ext5(&self) -> Vec<Ext5> {
        let n = 1usize << self.log_n;
        (0..n).into_par_iter().map(|i| self.coeff_at(i)).collect()
    }
}

/// Single-matrix offline non-depleting `CertiWHIR` RS Weight MLE commitment (`C_W`).
#[derive(Clone)]
pub struct WeightCommitment {
    pub inner: MultiWeightCommitment,
    pub rows: usize,
    pub cols: usize,
    pub log_rows: usize,
    pub log_cols: usize,
    pub dtype: Option<WeightDType>,
}

impl WeightCommitment {
    /// Commits a `rows × cols` matrix of Goldilocks elements ONCE offline as a
    /// `ZOOK` MSB-blinded RS multilinear polynomial (`W + Z_H · R`) → `64 B` root `C_W`.
    pub fn commit_matrix(
        vals: &[Val],
        rows: usize,
        cols: usize,
        preset: SecurityPreset,
        use_cut_tree: bool,
    ) -> Self {
        let (padded, log_rows, log_cols) = pad_matrix_row_major(vals, rows, cols);
        let log_n = (log_rows + log_cols).max(6);
        let mut padded_full = padded;
        padded_full.resize(1usize << log_n, Val::ZERO);
        let params = ml_whir_params(log_n, 1, preset);
        let inner = MultiWeightCommitment::commit(params, vec![padded_full], use_cut_tree);
        Self {
            inner,
            rows,
            cols,
            log_rows,
            log_cols,
            dtype: None,
        }
    }

    /// Commits a packed `INT8` or finite OCP `FP8 E4M3FN` weight matrix ONCE offline
    /// (failing closed on `FP8` NaN bytes `0x7F`/`0xFF`), returning both the
    /// non-depleting `WeightCommitment` (`C_W`) and canonical `TensorBlobV1` (`0xE9 14`) bytes.
    pub fn commit_typed_matrix(
        dtype: WeightDType,
        rows: usize,
        cols: usize,
        payload: &[u8],
        preset: SecurityPreset,
        use_cut_tree: bool,
    ) -> Result<(Self, Vec<u8>), TensorBlobError> {
        let blob = encode_tensor_blob_v1_2d(dtype, rows, cols, payload)?;
        let vals = decode_weights_to_goldilocks(dtype, payload)?;
        let mut comm = Self::commit_matrix(&vals, rows, cols, preset, use_cut_tree);
        comm.dtype = Some(dtype);
        Ok((comm, blob))
    }

    /// Commits a pre-padded power-of-2 vector (`len == 2^params.log_n`) with explicit `WhirParams`.
    pub fn commit_vector(
        params: WhirParams,
        vec: Vec<Val>,
        use_cut_tree: bool,
    ) -> Self {
        assert_eq!(params.num_cols, 1);
        let log_n = params.log_n;
        let len = vec.len();
        let inner = MultiWeightCommitment::commit(params, vec![vec], use_cut_tree);
        Self {
            inner,
            rows: 1,
            cols: len,
            log_rows: 0,
            log_cols: log_n,
            dtype: None,
        }
    }

    #[inline]
    pub fn root(&self) -> Digest64 {
        self.inner.root
    }

    #[inline]
    pub fn params(&self) -> &WhirParams {
        &self.inner.params
    }

    #[inline]
    pub fn padded_values(&self) -> &[Val] {
        &self.inner.cols[0]
    }

    /// Open-weight direct MLE opening (`&self`, reusable across ∞ queries).
    pub fn open_weight_mle(
        &self,
        eval_point: &[Ext5],
        use_cut_tree: bool,
    ) -> (Vec<u8>, Ext5, WeightOpeningStats) {
        let (proof, targets, stats) = self.inner.open_direct(eval_point, use_cut_tree);
        (proof, targets[0], stats)
    }

    /// Private-weight blinded `ZOOK` opening (`&self`, fresh per-query `C_M`, zero linear-algebra
    /// recovery of `W` across ∞ queries!).
    pub fn open_private_weight_zook(
        &self,
        eval_point: &[Ext5],
        use_cut_tree: bool,
    ) -> (Vec<u8>, Digest64, Ext5, Ext5, WeightOpeningStats) {
        self.inner.open_private_zook(eval_point, use_cut_tree)
    }

    /// Externally-bound private-weight blinded `ZOOK` opening sharing `(mask, rho)` with
    /// an enclosing private Thaler matmul sumcheck.
    pub fn open_private_weight_zook_bound(
        &self,
        mask: &PrivateWeightMaskOracle,
        rho: Ext5,
        eval_point: &[Ext5],
        use_cut_tree: bool,
    ) -> (Vec<u8>, Ext5, WeightOpeningStats) {
        let (proof, _root_m, _rho, blinded, stats) =
            self.inner
                .open_private_zook_with_mask(mask, eval_point, Some(rho), use_cut_tree);
        (proof, blinded, stats)
    }

    /// Generates the one-time offline `B2M16 ↔ CertiWHIR` binding certificate certifying
    /// `CertiWHIR_Commit(W) = C_W ∧ B2M16_Root(TensorBlobV1) = H_blob`.
    pub fn create_binding_cert(
        &self,
        dtype: WeightDType,
        tensor_blob_v1: &[u8],
        use_cut_tree: bool,
    ) -> Result<WeightBindingCert, TensorBlobError> {
        let decoded = decode_tensor_blob_v1_2d(tensor_blob_v1)?;
        if decoded.dtype != dtype || decoded.rows != self.rows || decoded.cols != self.cols {
            return Err(TensorBlobError::PayloadLenMismatch {
                expected: self.rows * self.cols,
                actual: decoded.payload.len(),
            });
        }
        let b2m16 = b2m16_root(tensor_blob_v1);
        let z_bind = derive_binding_point(
            dtype,
            self.rows,
            self.cols,
            self.log_rows,
            self.log_cols,
            self.inner.params.log_n,
            &b2m16,
            &self.inner.root,
        );
        let (open_proof, eval_at_z_bind, _stats) = self.open_weight_mle(&z_bind, use_cut_tree);
        Ok(WeightBindingCert {
            dtype,
            rows: self.rows,
            cols: self.cols,
            log_rows: self.log_rows,
            log_cols: self.log_cols,
            b2m16_root: b2m16,
            whir_root: self.inner.root,
            eval_at_z_bind,
            open_proof,
        })
    }
}

/// Decodes Round-0 2-tree leaf payloads (`payload_w` with `num_cols` base cols,
/// `payload_m` with `5` base cols encoding `M_ext`) and combines:
/// `(Σ_{c=0}^{num_cols-1} γ^c * W_c[u]) + zook_rho * Ext5(M_0..M_4[u])`.
fn decode_and_combine_two_tree_zk_leaf(
    payload_w: &[u8],
    payload_m: &[u8],
    num_cols: usize,
    k: usize,
    gamma: Ext5,
    zook_rho: Ext5,
) -> Result<Vec<Ext5>, WireError> {
    let lane_len = 1usize << k;
    if payload_w.len() != num_cols * lane_len * VAL_BYTES
        || payload_m.len() != ZOOK_MASK_BASE_COLS * lane_len * VAL_BYTES
    {
        return Err(WireError::MerkleMismatch);
    }
    let mut combined = decode_and_combine_base_leaf(payload_w, num_cols, k, gamma)?;
    for (u, slot) in combined.iter_mut().enumerate().take(lane_len) {
        let mut coeffs = [Val::ZERO; 5];
        for (b, coeff) in coeffs.iter_mut().enumerate() {
            let off = (b * lane_len + u) * VAL_BYTES;
            let bytes: [u8; 8] = payload_m[off..off + 8].try_into().unwrap();
            *coeff = val_from_le_bytes(&bytes)?;
        }
        *slot += zook_rho * ext5_from_coeffs(coeffs);
    }
    Ok(combined)
}

/// Glued univariate evaluation claim for verification.
struct GluedClaim {
    scalar: Ext5,
    fold_start: usize,
    y: Ext5,
}

/// Builds the canonical `initSeed` for `HEADER_PRIVATE_WEIGHT`.
fn build_private_weight_init_seed(
    params: &WhirParams,
    eval_point: &[Ext5],
    external_rho: Option<Ext5>,
    external_target: Option<Ext5>,
) -> [u8; 64] {
    let scalars = params.init_seed_scalars(ZK_LEAF_SALT_BYTES);
    let mut buf = Vec::with_capacity(4 + 10 * 8 + params.queries.len() * 8 + eval_point.len() * 40 + 88);
    buf.extend_from_slice(&HEADER_PRIVATE_WEIGHT);
    for &s in &scalars {
        buf.extend_from_slice(&s.to_le_bytes());
    }
    for &q in &params.queries {
        buf.extend_from_slice(&(q as u64).to_le_bytes());
    }
    for &z in eval_point {
        buf.extend_from_slice(&ext5_to_le_bytes(z));
    }
    match (external_rho, external_target) {
        (Some(rho), Some(u)) => {
            buf.extend_from_slice(&1u64.to_le_bytes());
            buf.extend_from_slice(&ext5_to_le_bytes(rho));
            buf.extend_from_slice(&ext5_to_le_bytes(u));
        }
        _ => {
            buf.extend_from_slice(&0u64.to_le_bytes());
        }
    }
    WhirDomain::TxInit.hash_bytes(&buf)
}

/// Verifies a multi-column open-weight direct MLE opening (`HEADER_OPEN_WEIGHT`)
/// against a caller-pinned offline commitment root `expected_root_w`.
///
/// Matches `Cryptix.CertiWHIR.Zkml.WeightCommit.verifyOpenWeightMulti` **bit-for-bit**.
pub fn verify_open_weight_multi_mle(
    params: &WhirParams,
    expected_root_w: &Digest64,
    eval_point: &[Ext5],
    targets: &[Ext5],
    proof: &[u8],
) -> Result<(), WireError> {
    params.validate_zk()?;
    if eval_point.len() != params.log_n || targets.len() != params.num_cols {
        return Err(WireError::InvalidParams("eval_point/targets length mismatch"));
    }
    let p_ext = params.zk_ext_params();
    let mut ext_point = Vec::with_capacity(p_ext.log_n);
    ext_point.extend_from_slice(eval_point);
    ext_point.push(Ext5::ZERO);

    let mut reader = ProofReader::new(proof, HEADER_OPEN_WEIGHT)?;
    let init_seed = build_whir_multi_init_seed(
        HEADER_OPEN_WEIGHT,
        &params.init_seed_scalars(ZK_LEAF_SALT_BYTES),
        &params.queries,
        eval_point,
        targets,
    );
    let mut ch = WhirChallenger::new(&init_seed);

    let root0 = reader.read_digest64()?;
    if &root0 != expected_root_w {
        return Err(WireError::MerkleMismatch);
    }
    ch.observe_digest64(&root0);
    let gamma = ch.sample_ext5();

    let mut claim = Ext5::ZERO;
    let mut gp = Ext5::ONE;
    for &tc in targets {
        claim += gp * tc;
        gp *= gamma;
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
            p_ext.num_cols * (1usize << k) * VAL_BYTES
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
                decode_and_combine_base_leaf(payload, p_ext.num_cols, k, gamma)?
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
    for g in &glued {
        terminal_weight += g.scalar * pow_weight_eval(g.y, &all_folds[g.fold_start..]);
    }
    if terminal_weight * mle_eval(&residual, &tail) != claim {
        return Err(WireError::TerminalMismatch);
    }
    Ok(())
}

/// Verifies a single-column open-weight direct MLE opening against `expected_root_w`.
pub fn verify_open_weight_mle(
    params: &WhirParams,
    expected_root_w: &Digest64,
    eval_point: &[Ext5],
    claimed_eval: Ext5,
    proof: &[u8],
) -> Result<(), WireError> {
    verify_open_weight_multi_mle(params, expected_root_w, eval_point, &[claimed_eval], proof)
}

/// Verifies a private-weight blinded `ZOOK` evaluation opening (`HEADER_PRIVATE_WEIGHT`)
/// against fixed offline root `expected_root_w`.
///
/// When `external_binding` is `Some((expected_root_m, expected_rho, expected_u))`, checks
/// exact match against the outer blinded sumcheck's `(C_M, ρ, u_W)`.
/// Returns `(root_m, zook_rho, blinded_target)` on success.
///
/// Matches `Cryptix.CertiWHIR.Zkml.WeightCommit.verifyPrivateWeightZook` **bit-for-bit**.
pub fn verify_private_weight_zook(
    params: &WhirParams,
    expected_root_w: &Digest64,
    eval_point: &[Ext5],
    external_binding: Option<(&Digest64, Ext5, Ext5)>,
    proof: &[u8],
) -> Result<(Digest64, Ext5, Ext5), WireError> {
    params.validate_zk()?;
    if eval_point.len() != params.log_n {
        return Err(WireError::InvalidParams("eval_point length mismatch"));
    }
    if external_binding.is_some() && params.num_cols != 1 {
        return Err(WireError::InvalidParams("external binding requires num_cols == 1"));
    }
    let p_ext = params.zk_ext_params();
    let mut ext_point = Vec::with_capacity(p_ext.log_n);
    ext_point.extend_from_slice(eval_point);
    ext_point.push(Ext5::ZERO);

    let mut reader = ProofReader::new(proof, HEADER_PRIVATE_WEIGHT)?;
    let init_seed = build_private_weight_init_seed(
        params,
        eval_point,
        external_binding.map(|(_, rho, _)| rho),
        external_binding.map(|(_, _, u)| u),
    );
    let mut ch = WhirChallenger::new(&init_seed);

    let root_w = reader.read_digest64()?;
    if &root_w != expected_root_w {
        return Err(WireError::MerkleMismatch);
    }
    ch.observe_digest64(&root_w);

    let root_m = reader.read_digest64()?;
    if let Some((exp_rm, _, _)) = external_binding
        && &root_m != exp_rm
    {
        return Err(WireError::MerkleMismatch);
    }
    ch.observe_digest64(&root_m);

    let (zook_rho, gamma, blinded_target) = match external_binding {
        Some((_, exp_rho, exp_u)) => {
            if exp_rho == Ext5::ZERO {
                return Err(WireError::TerminalMismatch);
            }
            let u = reader.read_ext5()?;
            if u != exp_u {
                return Err(WireError::TerminalMismatch);
            }
            ch.observe_tagged_ext5(WhirDomain::Sumcheck, u);
            (exp_rho, Ext5::ONE, u)
        }
        None => {
            let rho = ch.sample_ext5();
            if rho == Ext5::ZERO {
                return Err(WireError::TerminalMismatch);
            }
            let gamma = ch.sample_ext5();
            let u = reader.read_ext5()?;
            ch.observe_tagged_ext5(WhirDomain::Sumcheck, u);
            (rho, gamma, u)
        }
    };

    let mut claim = blinded_target;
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

    let mut current_root = root_w;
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

        let mut ys = Vec::with_capacity(queries.len());
        let mut folded_vals = Vec::with_capacity(queries.len());
        if r == 0 {
            let payload_w_bytes = p_ext.num_cols * (1usize << k) * VAL_BYTES;
            let payload_m_bytes = ZOOK_MASK_BASE_COLS * (1usize << k) * VAL_BYTES;
            let opened_w = verify_pruned_opening(
                &mut reader,
                &root_w,
                log_leaves,
                &queries,
                payload_w_bytes,
                true,
            )?;
            let opened_m = verify_pruned_opening(
                &mut reader,
                &root_m,
                log_leaves,
                &queries,
                payload_m_bytes,
                true,
            )?;
            for ((q, pw), pm) in queries.iter().zip(opened_w.iter()).zip(opened_m.iter()) {
                let x_base = coset_base_point(*q, log_leaves, log_domain);
                let lane_vals = decode_and_combine_two_tree_zk_leaf(
                    pw,
                    pm,
                    p_ext.num_cols,
                    k,
                    gamma,
                    zook_rho,
                )?;
                let (fv, y) = fold_coset_ext5(lane_vals, x_base, &alphas);
                folded_vals.push(fv);
                ys.push(y);
            }
        } else {
            let payload_bytes = (1usize << k) * EXT5_BYTES;
            let opened = verify_pruned_opening(
                &mut reader,
                &current_root,
                log_leaves,
                &queries,
                payload_bytes,
                true,
            )?;
            for (q, payload) in queries.iter().zip(opened.iter()) {
                let x_base = coset_base_point(*q, log_leaves, log_domain);
                let lane_vals = decode_ext5_leaf(payload, k)?;
                let (fv, y) = fold_coset_ext5(lane_vals, x_base, &alphas);
                folded_vals.push(fv);
                ys.push(y);
            }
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
    for g in &glued {
        terminal_weight += g.scalar * pow_weight_eval(g.y, &all_folds[g.fold_start..]);
    }
    if terminal_weight * mle_eval(&residual, &tail) != claim {
        return Err(WireError::TerminalMismatch);
    }
    Ok((root_m, zook_rho, blinded_target))
}

/// Derives the deterministic Fiat-Shamir binding challenge point `z_bind ∈ (Fp^5)^{log_n}`
/// tying `B2M16` `TensorBlobV1` root ↔ `CertiWHIR` weight root `C_W`.
#[allow(clippy::too_many_arguments)]
pub fn derive_binding_point(
    dtype: WeightDType,
    rows: usize,
    cols: usize,
    log_rows: usize,
    log_cols: usize,
    log_n: usize,
    b2m16_root_d: &Digest64,
    whir_root: &Digest64,
) -> Vec<Ext5> {
    let mut buf = Vec::with_capacity(4 + 1 + 40 + 128);
    buf.extend_from_slice(&HEADER_WEIGHT_BINDING);
    buf.push(dtype.code());
    buf.extend_from_slice(&(rows as u64).to_le_bytes());
    buf.extend_from_slice(&(cols as u64).to_le_bytes());
    buf.extend_from_slice(&(log_rows as u64).to_le_bytes());
    buf.extend_from_slice(&(log_cols as u64).to_le_bytes());
    buf.extend_from_slice(&(log_n as u64).to_le_bytes());
    buf.extend_from_slice(&digest64_to_bytes(b2m16_root_d));
    buf.extend_from_slice(&digest64_to_bytes(whir_root));
    let seed = WhirDomain::TxInit.hash_bytes(&buf);
    let mut ch = WhirChallenger::new(&seed);
    ch.sample_ext5_vec(log_n)
}

/// Offline `B2M16 ↔ CertiWHIR` binding certificate certifying consistency between
/// a `TensorBlobV1` (`0xE9 14`) artifact (`b2m16_root`) and an offline `CertiWHIR`
/// weight commitment (`whir_root`).
#[derive(Clone, Debug)]
pub struct WeightBindingCert {
    pub dtype: WeightDType,
    pub rows: usize,
    pub cols: usize,
    pub log_rows: usize,
    pub log_cols: usize,
    pub b2m16_root: Digest64,
    pub whir_root: Digest64,
    pub eval_at_z_bind: Ext5,
    pub open_proof: Vec<u8>,
}

impl WeightBindingCert {
    /// Serializes the certificate into canonical deterministic wire bytes matching
    /// `Cryptix.CertiWHIR.Zkml.WeightCommit.decodeBindingCert` bit-for-bit.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(4 + 1 + 32 + 64 + 64 + 40 + 4 + self.open_proof.len());
        out.extend_from_slice(&HEADER_WEIGHT_BINDING);
        out.push(self.dtype.code());
        out.extend_from_slice(&(self.rows as u64).to_le_bytes());
        out.extend_from_slice(&(self.cols as u64).to_le_bytes());
        out.extend_from_slice(&(self.log_rows as u64).to_le_bytes());
        out.extend_from_slice(&(self.log_cols as u64).to_le_bytes());
        out.extend_from_slice(&digest64_to_bytes(&self.b2m16_root));
        out.extend_from_slice(&digest64_to_bytes(&self.whir_root));
        out.extend_from_slice(&ext5_to_le_bytes(self.eval_at_z_bind));
        out.extend_from_slice(&(self.open_proof.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.open_proof);
        out
    }

    /// Decodes a canonical `WeightBindingCert` fail-closed (zero trailing bytes).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let min_len = 4 + 1 + 32 + DIGEST64_BYTES + DIGEST64_BYTES + EXT5_BYTES + 4;
        if bytes.len() < min_len {
            return Err(WireError::ProofExhausted);
        }
        let header: [u8; 4] = bytes[0..4].try_into().unwrap();
        if header != HEADER_WEIGHT_BINDING {
            return Err(WireError::InvalidHeader {
                expected: HEADER_WEIGHT_BINDING,
                got: header,
            });
        }
        let dtype = WeightDType::from_code(bytes[4])
            .ok_or(WireError::InvalidParams("unsupported WeightDType"))?;
        let rows = u64::from_le_bytes(bytes[5..13].try_into().unwrap()) as usize;
        let cols = u64::from_le_bytes(bytes[13..21].try_into().unwrap()) as usize;
        let log_rows = u64::from_le_bytes(bytes[21..29].try_into().unwrap()) as usize;
        let log_cols = u64::from_le_bytes(bytes[29..37].try_into().unwrap()) as usize;
        let b2m16_root = bytes_to_digest64(bytes[37..101].try_into().unwrap());
        let whir_root = bytes_to_digest64(bytes[101..165].try_into().unwrap());
        let eval_at_z_bind = ext5_from_le_bytes(bytes[165..205].try_into().unwrap())?;
        let proof_len = u32::from_le_bytes(bytes[205..209].try_into().unwrap()) as usize;
        let total = 209usize
            .checked_add(proof_len)
            .ok_or(WireError::ProofExhausted)?;
        if bytes.len() < total {
            return Err(WireError::ProofExhausted);
        }
        if bytes.len() > total {
            return Err(WireError::TrailingBytes(bytes.len() - total));
        }
        let open_proof = bytes[209..total].to_vec();
        Ok(Self {
            dtype,
            rows,
            cols,
            log_rows,
            log_cols,
            b2m16_root,
            whir_root,
            eval_at_z_bind,
            open_proof,
        })
    }
}

/// Fast verification of a `WeightBindingCert` (`~1–4 ms`, no raw tensor bytes needed):
/// derives `z_bind` from `(b2m16_root, whir_root, metadata)` and verifies the attached
/// `CertiWHIR` opening proof at `z_bind`.
pub fn verify_weight_binding_cert(
    params: &WhirParams,
    cert_bytes: &[u8],
) -> Result<WeightBindingCert, WireError> {
    let cert = WeightBindingCert::from_bytes(cert_bytes)?;
    let z_bind = derive_binding_point(
        cert.dtype,
        cert.rows,
        cert.cols,
        cert.log_rows,
        cert.log_cols,
        params.log_n,
        &cert.b2m16_root,
        &cert.whir_root,
    );
    verify_open_weight_mle(
        params,
        &cert.whir_root,
        &z_bind,
        cert.eval_at_z_bind,
        &cert.open_proof,
    )?;
    Ok(cert)
}

/// Full offline audit verification of a `WeightBindingCert` directly against a raw
/// `TensorBlobV1` (`0xE9 14`) buffer:
/// 1. Parses and validates `TensorBlobV1` (header, flags, alignment, NaN rejection).
/// 2. Checks `B2M16.root(blob) == cert.b2m16_root`.
/// 3. Streams `mle_eval(decode(blob), z_bind) == cert.eval_at_z_bind` (zero NTT!).
/// 4. Verifies the attached `CertiWHIR` opening proof against `cert.whir_root`.
pub fn verify_weight_binding_against_blob(
    params: &WhirParams,
    cert_bytes: &[u8],
    tensor_blob_v1: &[u8],
) -> Result<WeightBindingCert, WireError> {
    let cert = verify_weight_binding_cert(params, cert_bytes)?;
    let decoded = decode_tensor_blob_v1_2d(tensor_blob_v1)
        .map_err(|_| WireError::InvalidParams("invalid TensorBlobV1"))?;
    if decoded.dtype != cert.dtype || decoded.rows != cert.rows || decoded.cols != cert.cols {
        return Err(WireError::TerminalMismatch);
    }
    if b2m16_root(tensor_blob_v1) != cert.b2m16_root {
        return Err(WireError::MerkleMismatch);
    }
    let vals = decode_weights_to_goldilocks(decoded.dtype, &decoded.payload)
        .map_err(|_| WireError::InvalidParams("invalid TensorBlobV1 payload"))?;
    let (mut padded, log_r, log_c) = pad_matrix_row_major(&vals, decoded.rows, decoded.cols);
    if log_r != cert.log_rows || log_c != cert.log_cols {
        return Err(WireError::InvalidParams("padded log dims mismatch"));
    }
    let target_len = 1usize << params.log_n;
    if padded.len() > target_len {
        return Err(WireError::InvalidParams("blob exceeds params.log_n"));
    }
    padded.resize(target_len, Val::ZERO);
    let z_bind = derive_binding_point(
        cert.dtype,
        cert.rows,
        cert.cols,
        cert.log_rows,
        cert.log_cols,
        params.log_n,
        &cert.b2m16_root,
        &cert.whir_root,
    );
    let expected_eval = mle_eval_base(&padded, &z_bind);
    if expected_eval != cert.eval_at_z_bind {
        return Err(WireError::TerminalMismatch);
    }
    Ok(cert)
}

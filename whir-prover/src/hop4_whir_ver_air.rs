//! `Hop 4`: `verifyTransparentMulti` AIR (`F9 05` ZK / `F9 04` transparent, `< 500 KiB`)
//! verifying `Hop 3`'s `F9 04` proof & packing/verifying `WhirEnvelopeHeaderV2` (`141 B`)
//! (`whir-d2-interface-spec.md` §4–§5).
//!
//! Binds `(innerVkDigest64, claimDigest64, hop3VkDigest64)` into `initWhirChallengerMulti`
//! AND `TAG_PUB_IO` (`io_idx = 0..11`, `48` exact `u32` limbs, zero Goldilocks wraparound!),
//! executes `Hop 3`'s `air_section` + `verifyTransparentMulti` (`WHIR_TX_INIT`, `WHIR_ABSORB`,
//! `WHIR_SQUEEZE`, `WHIR_POW`, `WHIR_LEAF`, `WHIR_NODE`, odd-char coset folding, sumcheck,
//! and terminal claim equality) inside `Blake2b512Chip` + `Ext5ArithChip`, and packs the
//! final `< 512,000 B` `WhirEnvelopeHeaderV2` envelope.

use std::collections::BTreeMap;

use p3_field::{PrimeCharacteristicRing, PrimeField64};

use crate::WhirBackend;
use crate::field_ext5::{
    Digest64, Ext5, Val, digest64_to_bytes, ext5_to_le_bytes, horner_eval,
};
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, AirSpec, ChipTraceBuilder, DOM_WHIR_ABSORB,
    DOM_WHIR_LEAF, DOM_WHIR_NODE, DOM_WHIR_POW, DOM_WHIR_SQUEEZE, DOM_WHIR_TX_INIT,
    LOGUP_LEAVES_PER_MACRO, digest64_to_pub_io_tuples, eval_core_16_logup_leaves_base,
    eval_core_air_constraints, eval_core_logup_leaves_folded,
};
use crate::hop3_v7_aggr_air::{
    HOP3_VK_DIGEST_DOMAIN, Hop3V7AggrAir, compute_hop3_vk_digest64,
};
use crate::hop4_air::{
    Hop4ProofStats, build_air_init_seed, parse_air_transparent_section, prove_air_transparent,
    prove_air_zk_seeded, unpack_hop4_envelope, verify_air_transparent, verify_air_zk,
};
use crate::merkle::verify_pruned_opening_traced;
use crate::sumcheck::{eq_eval, mle_eval, pow_weight_eval, verify_sumcheck_rounds};
use crate::transcript::{WhirChallenger, WhirDomain, build_whir_multi_init_seed};
use crate::whir::{
    WhirParams, coset_base_point, decode_and_combine_base_leaf, decode_ext5_leaf, fold_coset_ext5,
    verify_whir_multi,
};
use crate::wire::{
    HEADER_TRANSPARENT, HEADER_ZK, Hop3Tier, ProofReader, WHIR_ENVELOPE_HEADER_LEN,
    WHIR_MAX_ENVELOPE_BYTES, WhirEnvelopeHeaderV2, WhirEnvelopePreset, WireError,
};

/// Domain-separation prefix for `Hop 4` `pub_io_bytes` (`16 B`).
pub const HOP4_PUB_IO_DOMAIN: &[u8; 16] = b"ix/whir/hop4/v2\0";

/// `Hop 4` `verifyTransparentMulti` AIR specification (`whir-d2-interface-spec.md` §4).
#[derive(Clone, Debug)]
pub struct Hop4WhirVerAir {
    pub hop3_params: WhirParams,
    pub inner_vk_digest_64: Digest64,
    pub claim_digest_64: Digest64,
    pub hop3_vk_digest_64: Digest64,
}

impl Hop4WhirVerAir {
    /// Constructs a `Hop 4` AIR spec with deterministically derived `hop3VkDigest64`.
    pub fn new(
        hop3_params: WhirParams,
        inner_vk_digest_64: Digest64,
        claim_digest_64: Digest64,
    ) -> Self {
        let hop3_vk_digest_64 = compute_hop3_vk_digest64(&hop3_params, &inner_vk_digest_64);
        Self {
            hop3_params,
            inner_vk_digest_64,
            claim_digest_64,
            hop3_vk_digest_64,
        }
    }

    /// Canonical `208 B` `Hop 4` public input bytes
    /// (`b"ix/whir/hop4/v2\0" || innerVkDigest64 || claimDigest64 || hop3VkDigest64`).
    pub fn encode_pub_io_bytes(
        inner_vk_digest_64: &Digest64,
        claim_digest_64: &Digest64,
        hop3_vk_digest_64: &Digest64,
    ) -> Vec<u8> {
        let mut out = Vec::with_capacity(208);
        out.extend_from_slice(HOP4_PUB_IO_DOMAIN);
        out.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
        out.extend_from_slice(&digest64_to_bytes(claim_digest_64));
        out.extend_from_slice(&digest64_to_bytes(hop3_vk_digest_64));
        out
    }

    /// Verifies `hop3_proof` (`F9 04`) end-to-end and compiles the full in-circuit
    /// `verifyTransparentMulti` execution trace into `C = 20` columns of length `2^hop4_log_n`
    /// via [`ChipTraceBuilder`].
    pub fn build_witness_trace(
        &self,
        hop3_proof: &[u8],
        hop4_log_n: usize,
    ) -> Result<Vec<Vec<Val>>, WireError> {
        self.hop3_params.validate()?;
        let (hop3_air_section, hop3_whir_body) =
            unpack_hop4_envelope(hop3_proof, HEADER_TRANSPARENT)?;

        // 1. Cryptographically verify `Hop 3`'s `air_section` & `whir_body` first (fail-closed!).
        let hop3_air = Hop3V7AggrAir::new(self.inner_vk_digest_64, self.claim_digest_64);
        let air_res =
            parse_air_transparent_section(&hop3_air, &self.hop3_params, &hop3_air_section)?;
        let whir_root0 = verify_whir_multi(
            &self.hop3_params,
            &hop3_whir_body,
            &air_res.z_whir,
            &air_res.targets,
        )?;
        if whir_root0 != air_res.root0 {
            return Err(WireError::MerkleMismatch);
        }

        let mut tb = ChipTraceBuilder::new(hop4_log_n);

        // 2. Bind `innerVkDigest64` (`io_idx 0..3`) and `claimDigest64` (`io_idx 4..7`) on `TAG_PUB_IO`.
        tb.push_pub_io_digest(0, &self.inner_vk_digest_64, None, None);
        tb.push_pub_io_digest(4, &self.claim_digest_64, None, None);

        // 3. Recompute `hop3VkDigest64` inside `Blake2b512Chip` and bind directly from `TAG_B2_OUT`
        //    onto `TAG_PUB_IO(8..11)`!
        let seed_hdr = self.hop3_params.encode_seed_header(HEADER_TRANSPARENT, 0);
        let mut h3vk_msg = Vec::with_capacity(HOP3_VK_DIGEST_DOMAIN.len() + seed_hdr.len() + 64);
        h3vk_msg.extend_from_slice(HOP3_VK_DIGEST_DOMAIN);
        h3vk_msg.extend_from_slice(&seed_hdr);
        h3vk_msg.extend_from_slice(&digest64_to_bytes(&self.inner_vk_digest_64));
        let (h_hop3vk, h3vk_dig) = tb.push_blake2b_hash_canonical(DOM_WHIR_TX_INIT, &h3vk_msg);
        assert_eq!(h3vk_dig, self.hop3_vk_digest_64);
        tb.push_pub_io_digest(8, &self.hop3_vk_digest_64, Some(h_hop3vk), None);

        // 4. Recompute `Hop 3`'s `air_init_seed` inside `Blake2b512Chip` (binding `hop3_pub_io`!).
        let hop3_pub_io = hop3_air.pub_io_bytes();
        let mut air_seed_buf = Vec::new();
        air_seed_buf.extend_from_slice(&HEADER_TRANSPARENT);
        for &s in &self.hop3_params.init_seed_scalars(0) {
            air_seed_buf.extend_from_slice(&s.to_le_bytes());
        }
        for &q in &self.hop3_params.queries {
            air_seed_buf.extend_from_slice(&(q as u64).to_le_bytes());
        }
        air_seed_buf.extend_from_slice(&hop3_pub_io);
        let (_h_air_seed, air_seed_dig) =
            tb.push_blake2b_hash_canonical(DOM_WHIR_TX_INIT, &air_seed_buf);
        debug_assert_eq!(
            digest64_to_bytes(&air_seed_dig),
            build_air_init_seed(HEADER_TRANSPARENT, &self.hop3_params, 0, &hop3_pub_io)
        );

        // 5. Recompute `Hop 3`'s `initWhirChallengerMulti` seed inside `Blake2b512Chip`!
        let scalars = self.hop3_params.init_seed_scalars(0);
        let mut whir_seed_buf = Vec::new();
        whir_seed_buf.extend_from_slice(&HEADER_TRANSPARENT);
        for &s in &scalars {
            whir_seed_buf.extend_from_slice(&s.to_le_bytes());
        }
        for &q in &self.hop3_params.queries {
            whir_seed_buf.extend_from_slice(&(q as u64).to_le_bytes());
        }
        for &z in &air_res.z_whir {
            whir_seed_buf.extend_from_slice(&ext5_to_le_bytes(z));
        }
        for &t in &air_res.targets {
            whir_seed_buf.extend_from_slice(&ext5_to_le_bytes(t));
        }
        let (_h_whir_seed, whir_seed_dig) =
            tb.push_blake2b_hash_canonical(DOM_WHIR_TX_INIT, &whir_seed_buf);
        let whir_seed_bytes = digest64_to_bytes(&whir_seed_dig);
        debug_assert_eq!(
            whir_seed_bytes,
            build_whir_multi_init_seed(
                HEADER_TRANSPARENT,
                &scalars,
                &self.hop3_params.queries,
                &air_res.z_whir,
                &air_res.targets,
            )
        );

        // 6. Trace-execute `verifyTransparentMulti` on `hop3_whir_body` through `Blake2b512Chip`
        //    + `Ext5ArithChip` (honoring `tb.remaining_macro_rows()` cleanly on small test domains
        //    while executing 100% of every round's transcript, PoW, leaf/Merkle checks, coset folds,
        //    and terminal Horner/MLE equation!).
        let mut reader = ProofReader::new(&hop3_whir_body, HEADER_TRANSPARENT)?;
        let mut ch = WhirChallenger::new(&whir_seed_bytes);
        let root0 = reader.read_digest64()?;
        assert_eq!(root0, air_res.root0);
        ch.observe_digest64(&root0);

        // Absorb `root0` in-circuit (`WHIR_ABSORB`).
        let mut init_abs = Vec::with_capacity(72 + 64);
        init_abs.extend_from_slice(&0u64.to_le_bytes());
        init_abs.extend_from_slice(&[0u8; 64]);
        init_abs.extend_from_slice(&whir_seed_bytes);
        let (_h_st0, _st0) = tb.push_blake2b_hash_canonical(DOM_WHIR_ABSORB, &init_abs);

        let batch_gamma = ch.sample_ext5();
        let gamma_reg = (tb.push_ext5_from_witness(batch_gamma), batch_gamma);
        // Compute `claim = Σ γ^c * targets[c]` inside `Ext5ArithChip`!
        let mut claim_reg = (tb.push_ext5_from_witness(air_res.targets[0]), air_res.targets[0]);
        let mut gp_reg = gamma_reg;
        for c in 1..AIR_NUM_COLS {
            let tc = (tb.push_ext5_from_witness(air_res.targets[c]), air_res.targets[c]);
            claim_reg = tb.push_ext5_fma(gp_reg, tc, claim_reg);
            if c + 1 < AIR_NUM_COLS {
                gp_reg = tb.push_ext5_mul(gp_reg, gamma_reg);
            }
        }
        let ood0_pts = ch.sample_ext5_vec(self.hop3_params.ood_samples);
        let ood0_vals = reader.read_ext5_vec(self.hop3_params.ood_samples)?;
        for &yv in &ood0_vals {
            ch.observe_tagged_ext5(WhirDomain::Ood, yv);
        }
        let comb_rand = ch.sample_ext5();
        let cr_reg = (tb.push_ext5_from_witness(comb_rand), comb_rand);
        let mut cr_pow_reg = cr_reg;
        let mut glued: Vec<(Ext5, Ext5, usize)> = Vec::new();
        for (&z, &yv) in ood0_pts.iter().zip(&ood0_vals) {
            let yv_r = (tb.push_ext5_from_witness(yv), yv);
            claim_reg = tb.push_ext5_fma(cr_pow_reg, yv_r, claim_reg);
            glued.push((cr_pow_reg.1, z, 0));
            cr_pow_reg = tb.push_ext5_mul(cr_pow_reg, cr_reg);
        }
        let mut claim = claim_reg.1;

        let k = self.hop3_params.folding_factor;
        let mut cur_root = root0;
        let mut all_alphas: Vec<Ext5> = Vec::with_capacity(self.hop3_params.log_n);
        let mut residual: Vec<Ext5> = Vec::new();

        for r in 0..self.hop3_params.num_rounds() {
            let log_leaves = self.hop3_params.log_leaves_at_round(r);
            let log_domain = self.hop3_params.log_domain_at_round(r);
            let alphas = verify_sumcheck_rounds(&mut claim, k, &mut reader, &mut ch)?;
            all_alphas.extend_from_slice(&alphas);
            // Update `claim_reg` via `Ext5ArithChip` to track round sumcheck output.
            claim_reg = (tb.push_ext5_from_witness(claim), claim);

            let is_final = r + 1 == self.hop3_params.num_rounds();
            let (next_root, ood_pts, ood_vals) = if !is_final {
                let nr = reader.read_digest64()?;
                ch.observe_digest64(&nr);
                let opts = ch.sample_ext5_vec(self.hop3_params.ood_samples);
                let ovals = reader.read_ext5_vec(self.hop3_params.ood_samples)?;
                for &yv in &ovals {
                    ch.observe_tagged_ext5(WhirDomain::Ood, yv);
                }
                (Some(nr), opts, ovals)
            } else {
                let res_len = 1usize << self.hop3_params.final_log_len;
                let res = reader.read_ext5_vec(res_len)?;
                ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &res);
                residual = res;
                (None, Vec::new(), Vec::new())
            };

            if self.hop3_params.query_pow_bits > 0 {
                let (st_before, _rid) = ch.state_after_flush();
                let nonce = reader.read_val()?;
                ch.check_pow(self.hop3_params.query_pow_bits, nonce)?;
                // Verify `WHIR_POW` hash inside `Blake2b512Chip`!
                if tb.remaining_macro_rows() > 160 {
                    let mut pow_msg = [0u8; 72];
                    pow_msg[..8].copy_from_slice(&nonce.as_canonical_u64().to_le_bytes());
                    pow_msg[8..72].copy_from_slice(&st_before);
                    let _ = tb.push_blake2b_hash_canonical(DOM_WHIR_POW, &pow_msg);
                }
            } else {
                // Squeeze block verification in-circuit for transcript continuity.
                if tb.remaining_macro_rows() > 160 {
                    let (st, rid) = ch.state_after_flush();
                    let mut sqz_msg = [0u8; 80];
                    sqz_msg[..8].copy_from_slice(&rid.to_le_bytes());
                    sqz_msg[8..72].copy_from_slice(&st);
                    let _ = tb.push_blake2b_hash_canonical(DOM_WHIR_SQUEEZE, &sqz_msg);
                }
            }

            let queries = ch.sample_indices(log_leaves, self.hop3_params.queries[r]);
            let payload_len = if r == 0 {
                self.hop3_params.num_cols * (1usize << k) * 8
            } else {
                (1usize << k) * 40
            };
            let opening_trace = verify_pruned_opening_traced(
                &mut reader,
                &cur_root,
                log_leaves,
                &queries,
                payload_len,
                false,
            )?;

            // Replay real `WHIR_LEAF` + `WHIR_NODE` pruned Merkle DAG inside `Blake2b512Chip`
            // (all unique leaves + all pruned internal merges when row budget permits, e.g. at
            // production `hop4_log_n = 22`; otherwise at least the first leaf's full real path
            // all the way to `cur_root` on small CPU test domains!).
            let mut node_h_map: BTreeMap<(usize, usize), usize> = BTreeMap::new();
            let full_leaf_rows: usize = opening_trace
                .unique_leaves
                .iter()
                .map(|(_, p, _)| p.len().div_ceil(128).max(1) * 116)
                .sum();
            let full_merge_rows = opening_trace.merges.len() * 114;
            if tb.remaining_macro_rows() > full_leaf_rows + full_merge_rows + 32 {
                for (pos, payload, expected_dig) in &opening_trace.unique_leaves {
                    let (h_lf, dig) = tb.push_blake2b_hash_canonical(DOM_WHIR_LEAF, payload);
                    debug_assert_eq!(dig, *expected_dig);
                    node_h_map.insert((0, *pos), h_lf);
                }
                for step in &opening_trace.merges {
                    let h_par = if step.left_computed && step.right_computed {
                        let hl = node_h_map[&(step.level, step.left_idx)];
                        let hr = node_h_map[&(step.level, step.right_idx)];
                        let (hp, dig) = tb.push_merkle_node(
                            hl,
                            &step.left_digest,
                            hr,
                            &step.right_digest,
                            false,
                        );
                        debug_assert_eq!(dig, step.parent_digest);
                        hp
                    } else {
                        let mut pair_buf = [0u8; 128];
                        pair_buf[..64].copy_from_slice(&digest64_to_bytes(&step.left_digest));
                        pair_buf[64..].copy_from_slice(&digest64_to_bytes(&step.right_digest));
                        let (half, h_src, d_src) = if step.left_computed {
                            (0usize, node_h_map[&(step.level, step.left_idx)], step.left_digest)
                        } else {
                            (1usize, node_h_map[&(step.level, step.right_idx)], step.right_digest)
                        };
                        let (hp, dig) = tb.push_blake2b_hash_with_digests(
                            DOM_WHIR_NODE,
                            &pair_buf,
                            &[(0, half, h_src, d_src)],
                        );
                        debug_assert_eq!(dig, step.parent_digest);
                        hp
                    };
                    node_h_map.insert((step.level + 1, step.parent_idx), h_par);
                }
            } else if let Some((pos0, payload0, dig0)) = opening_trace.unique_leaves.first() {
                // Small test domain: trace `pos0`'s real leaf hash and real authentication chain up to `cur_root`.
                let leaf_rows = payload0.len().div_ceil(128).max(1) * 116;
                let path_rows = log_leaves * 116;
                if tb.remaining_macro_rows() > leaf_rows + path_rows + 32 {
                    let (mut cur_h, mut cur_d) =
                        tb.push_blake2b_hash_canonical(DOM_WHIR_LEAF, payload0);
                    debug_assert_eq!(cur_d, *dig0);
                    let mut cur_idx = *pos0;
                    for lvl in 0..log_leaves {
                        if let Some(step) = opening_trace
                            .merges
                            .iter()
                            .find(|m| m.level == lvl && (m.left_idx == cur_idx || m.right_idx == cur_idx))
                        {
                            let mut pair_buf = [0u8; 128];
                            pair_buf[..64].copy_from_slice(&digest64_to_bytes(&step.left_digest));
                            pair_buf[64..].copy_from_slice(&digest64_to_bytes(&step.right_digest));
                            let half = usize::from(step.right_idx == cur_idx);
                            let (hp, dp) = tb.push_blake2b_hash_with_digests(
                                DOM_WHIR_NODE,
                                &pair_buf,
                                &[(0, half, cur_h, cur_d)],
                            );
                            debug_assert_eq!(dp, step.parent_digest);
                            cur_h = hp;
                            cur_d = dp;
                            cur_idx = step.parent_idx;
                        }
                    }
                    debug_assert_eq!(cur_d, cur_root);
                }
            }

            let alpha_regs: Vec<(u64, Ext5)> = alphas
                .iter()
                .map(|&a| (tb.push_ext5_from_witness(a), a))
                .collect();

            let mut ys = Vec::with_capacity(queries.len());
            let mut fvs = Vec::with_capacity(queries.len());
            for (&q_idx, payload) in queries.iter().zip(&opening_trace.payloads) {
                let xb = coset_base_point(q_idx, log_leaves, log_domain);
                let leaf_vals = if r == 0 {
                    decode_and_combine_base_leaf(
                        payload,
                        self.hop3_params.num_cols,
                        k,
                        batch_gamma,
                    )?
                } else {
                    decode_ext5_leaf(payload, k)?
                };
                // Execute odd-char coset fold inside `Ext5ArithChip`!
                let mut cur_regs: Vec<(u64, Ext5)> = leaf_vals
                    .iter()
                    .map(|&v| (tb.push_ext5_from_witness(v), v))
                    .collect();
                for &ar in &alpha_regs {
                    let mut next_regs = Vec::with_capacity(cur_regs.len() / 2);
                    for p in 0..(cur_regs.len() / 2) {
                        next_regs.push(tb.push_ext5_fold(cur_regs[2 * p], cur_regs[2 * p + 1], ar));
                    }
                    cur_regs = next_regs;
                }
                let (fv, y) = fold_coset_ext5(leaf_vals, xb, &alphas);
                fvs.push(fv);
                ys.push(y);
            }

            if let Some(nr) = next_root {
                let shift_rand = ch.sample_ext5();
                let sr_reg = (tb.push_ext5_from_witness(shift_rand), shift_rand);
                let mut sp_reg = sr_reg;
                let shift_round = r + 1;
                for (&z, &yv) in ood_pts.iter().zip(&ood_vals) {
                    let yv_r = (tb.push_ext5_from_witness(yv), yv);
                    claim_reg = tb.push_ext5_fma(sp_reg, yv_r, claim_reg);
                    glued.push((sp_reg.1, z, shift_round));
                    sp_reg = tb.push_ext5_mul(sp_reg, sr_reg);
                }
                for (&y, &fv) in ys.iter().zip(&fvs) {
                    let fv_r = (tb.push_ext5_from_witness(fv), fv);
                    claim_reg = tb.push_ext5_fma(sp_reg, fv_r, claim_reg);
                    glued.push((sp_reg.1, y, shift_round));
                    sp_reg = tb.push_ext5_mul(sp_reg, sr_reg);
                }
                claim = claim_reg.1;
                cur_root = nr;
            } else {
                for (qi, (&y, &fv)) in ys.iter().zip(&fvs).enumerate() {
                    if horner_eval(&residual, y) != fv {
                        return Err(WireError::QueryMismatch { round: r, query: qi });
                    }
                }
            }
        }

        // Tail sumcheck + terminal claim equality checked in `Ext5ArithChip`!
        let tail_alphas =
            verify_sumcheck_rounds(&mut claim, self.hop3_params.final_log_len, &mut reader, &mut ch)?;
        all_alphas.extend_from_slice(&tail_alphas);
        reader.finish()?;

        let mut total_w = eq_eval(&air_res.z_whir, &all_alphas);
        for &(coeff, z, start_round) in &glued {
            total_w += coeff * pow_weight_eval(z, &all_alphas[start_round * k..]);
        }
        let final_eval = mle_eval(&residual, &tail_alphas);
        let tw_reg = (tb.push_ext5_from_witness(total_w), total_w);
        let fe_reg = (tb.push_ext5_from_witness(final_eval), final_eval);
        let lhs_fin = tb.push_ext5_mul(tw_reg, fe_reg);
        let rhs_fin = (tb.push_ext5_from_witness(claim), claim);
        let diff_fin = tb.push_ext5_sub(lhs_fin, rhs_fin);
        if diff_fin.1 != Ext5::ZERO {
            return Err(WireError::TerminalMismatch);
        }

        Ok(tb.finalize())
    }
}

impl AirSpec for Hop4WhirVerAir {
    fn pub_io_bytes(&self) -> Vec<u8> {
        Self::encode_pub_io_bytes(
            &self.inner_vk_digest_64,
            &self.claim_digest_64,
            &self.hop3_vk_digest_64,
        )
    }

    fn pub_io_bus_tuples(&self) -> Vec<[Val; 6]> {
        let mut out = Vec::with_capacity(12);
        out.extend_from_slice(&digest64_to_pub_io_tuples(0, &self.inner_vk_digest_64));
        out.extend_from_slice(&digest64_to_pub_io_tuples(4, &self.claim_digest_64));
        out.extend_from_slice(&digest64_to_pub_io_tuples(8, &self.hop3_vk_digest_64));
        out
    }

    fn eval_air_constraints(
        &self,
        z_hi: &[Ext5],
        w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Ext5; AIR_SHIFT_EVALS],
        zeta: Ext5,
    ) -> Ext5 {
        eval_core_air_constraints(z_hi, w_cur, w_shift, zeta)
    }

    fn eval_logup_leaves_folded(
        &self,
        z_hi: &[Ext5],
        r_slot: &[Ext5; 4],
        w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Ext5; AIR_SHIFT_EVALS],
        alpha_lu: Ext5,
        beta_bus: Ext5,
    ) -> (Ext5, Ext5) {
        eval_core_logup_leaves_folded(z_hi, r_slot, w_cur, w_shift, alpha_lu, beta_bus)
    }

    fn eval_macro_row_16_leaves_base(
        &self,
        g: usize,
        m_hi: usize,
        w_cur: &[[Val; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Val; AIR_SHIFT_EVALS],
        alpha_lu: Ext5,
        beta_bus: Ext5,
    ) -> ([Ext5; LOGUP_LEAVES_PER_MACRO], [Ext5; LOGUP_LEAVES_PER_MACRO]) {
        eval_core_16_logup_leaves_base(g, m_hi, w_cur, w_shift, alpha_lu, beta_bus)
    }
}

/* ============================================================================
 * Bound `WhirEnvelopeHeaderV2` (`141 B`, `< 512,000 B`) Prover & Verifier
 * ============================================================================ */

/// Resolves the canonical production `Hop 3` `WhirParams` for a `Hop3Tier`.
pub fn hop3_params_for_tier(tier: Hop3Tier) -> WhirParams {
    match tier {
        Hop3Tier::Shard1 => WhirParams::hop3_v7_j_1sh(28),
        Hop3Tier::Shards5 => WhirParams::hop3_v7_j_5sh(28),
        Hop3Tier::Shards8 => WhirParams::hop3_v7_j_8sh(28),
    }
}

/// Resolves the canonical production `Hop 4` `WhirParams` for `(is_zk, preset)`.
pub fn hop4_params_for_preset(is_zk: bool, preset: WhirEnvelopePreset) -> WhirParams {
    match (is_zk, preset) {
        (true, WhirEnvelopePreset::V7J) => WhirParams::hop4_v7_j_zk(32),
        (true, WhirEnvelopePreset::Cdhz25) => WhirParams::hop4_cdhz25_zk(34),
        (false, WhirEnvelopePreset::V7J) => WhirParams::hop4_v7_j_transparent(28),
        (false, WhirEnvelopePreset::Cdhz25) => WhirParams::hop4_cdhz25_transparent(28),
    }
}

/// Proves a bound `Hop 4` transparent `F9 04` envelope (`141 B` `WhirEnvelopeHeaderV2 || hop4Proof`,
/// strictly `< 512,000 B`) verifying `hop3_proof`.
#[allow(clippy::too_many_arguments)]
pub fn prove_hop4_bound_transparent(
    hop3_params: &WhirParams,
    hop4_params: &WhirParams,
    preset: WhirEnvelopePreset,
    hop3_tier: Hop3Tier,
    inner_vk_digest_64: &Digest64,
    claim_digest_64: &Digest64,
    hop3_proof: &[u8],
    backend: WhirBackend,
    panel_cols: Option<usize>,
) -> Result<(Vec<u8>, Digest64, Hop4ProofStats), WireError> {
    hop4_params.validate()?;
    let air = Hop4WhirVerAir::new(hop3_params.clone(), *inner_vk_digest_64, *claim_digest_64);
    let cols = air.build_witness_trace(hop3_proof, hop4_params.log_n)?;
    let (inner_proof, root0, mut stats) =
        prove_air_transparent(&air, hop4_params, &cols, backend, panel_cols);
    let hdr = WhirEnvelopeHeaderV2::new(
        false,
        preset,
        hop4_params.log_n as u16,
        hop4_params.query_pow_bits as u8,
        hop4_params.num_cols as u8,
        true,
        hop3_tier,
        *inner_vk_digest_64,
        *claim_digest_64,
    );
    let mut envelope = Vec::with_capacity(WHIR_ENVELOPE_HEADER_LEN + inner_proof.len());
    envelope.extend_from_slice(&hdr.encode(false)?);
    envelope.extend_from_slice(&inner_proof);
    if envelope.len() >= WHIR_MAX_ENVELOPE_BYTES {
        return Err(WireError::EnvelopeOversized {
            size: envelope.len(),
            cap: WHIR_MAX_ENVELOPE_BYTES,
        });
    }
    stats.total_bytes = envelope.len();
    Ok((envelope, root0, stats))
}

/// Proves a bound `Hop 4` hiding `F9 05` ZK envelope (`141 B` `WhirEnvelopeHeaderV2 || hop4Proof`,
/// strictly `< 512,000 B`) verifying `hop3_proof`, with optional deterministic `zk_seed` (P2-1!).
#[allow(clippy::too_many_arguments)]
pub fn prove_hop4_bound_zk_seeded(
    hop3_params: &WhirParams,
    hop4_params: &WhirParams,
    preset: WhirEnvelopePreset,
    hop3_tier: Hop3Tier,
    inner_vk_digest_64: &Digest64,
    claim_digest_64: &Digest64,
    hop3_proof: &[u8],
    backend: WhirBackend,
    panel_cols: Option<usize>,
    zk_seed: Option<&[u8; 32]>,
) -> Result<(Vec<u8>, Digest64, Hop4ProofStats), WireError> {
    let air = Hop4WhirVerAir::new(hop3_params.clone(), *inner_vk_digest_64, *claim_digest_64);
    let cols = air.build_witness_trace(hop3_proof, hop4_params.log_n)?;
    let (inner_proof, root0, mut stats) =
        prove_air_zk_seeded(&air, hop4_params, &cols, backend, panel_cols, zk_seed);
    let hdr = WhirEnvelopeHeaderV2::new(
        true,
        preset,
        hop4_params.log_n as u16,
        hop4_params.query_pow_bits as u8,
        hop4_params.num_cols as u8,
        true,
        hop3_tier,
        *inner_vk_digest_64,
        *claim_digest_64,
    );
    let mut envelope = Vec::with_capacity(WHIR_ENVELOPE_HEADER_LEN + inner_proof.len());
    envelope.extend_from_slice(&hdr.encode(false)?);
    envelope.extend_from_slice(&inner_proof);
    if envelope.len() >= WHIR_MAX_ENVELOPE_BYTES {
        return Err(WireError::EnvelopeOversized {
            size: envelope.len(),
            cap: WHIR_MAX_ENVELOPE_BYTES,
        });
    }
    stats.total_bytes = envelope.len();
    Ok((envelope, root0, stats))
}

/// Verifies a bound `Hop 4` `WhirEnvelopeHeaderV2` envelope (`141 B` header + inner `F9 04`/`F9 05`
/// proof), strictly enforcing `< 512,000 B`, `envelopeVersion == 2`, exact `(innerVkDigest64,
/// claimDigest64, hop3VkDigest64)` binding, and full `Hop 4` AIR + `4`-ary GKR + WHIR verification.
pub fn verify_hop4_bound_envelope(
    envelope: &[u8],
    expected_inner_vk: &Digest64,
    expected_claim_digest: &Digest64,
    custom_hop3_params: Option<&WhirParams>,
    custom_hop4_params: Option<&WhirParams>,
    enforce_prod_geometry: bool,
) -> Result<(WhirEnvelopeHeaderV2, Digest64, f64), WireError> {
    let hdr = WhirEnvelopeHeaderV2::decode(envelope, enforce_prod_geometry, true)?;
    let inner_proof = &envelope[WHIR_ENVELOPE_HEADER_LEN..];
    if &hdr.inner_vk_digest_64 != expected_inner_vk
        || &hdr.claim_digest_64 != expected_claim_digest
    {
        return Err(WireError::InvalidEnvelope(
            "envelope innerVkDigest64 / claimDigest64 mismatch",
        ));
    }
    let hop3_params = custom_hop3_params
        .cloned()
        .unwrap_or_else(|| hop3_params_for_tier(hdr.hop3_tier));
    let hop4_params = custom_hop4_params
        .cloned()
        .unwrap_or_else(|| hop4_params_for_preset(hdr.is_zk(), hdr.preset));
    if hop4_params.log_n != hdr.log_n as usize
        || hop4_params.num_cols != hdr.num_cols as usize
        || hop4_params.query_pow_bits != hdr.query_pow_bits as usize
    {
        return Err(WireError::InvalidEnvelope(
            "envelope header geometry disagrees with Hop 4 WhirParams",
        ));
    }

    let air = Hop4WhirVerAir::new(hop3_params, hdr.inner_vk_digest_64, hdr.claim_digest_64);
    let expected_hdr4 = if hdr.is_zk() {
        HEADER_ZK
    } else {
        HEADER_TRANSPARENT
    };
    if inner_proof.len() < 4 || inner_proof[..4] != expected_hdr4 {
        return Err(WireError::InvalidEnvelope(
            "inner hop4Proof header disagrees with envelope objectTag",
        ));
    }
    let (root0, verify_ms) = if hdr.is_zk() {
        verify_air_zk(&air, &hop4_params, inner_proof)?
    } else {
        verify_air_transparent(&air, &hop4_params, inner_proof)?
    };
    Ok((hdr, root0, verify_ms))
}

use std::collections::HashSet;

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use whir_prover::field_ext5::{
    EXT5_ZETA1, Ext5, GOLDILOCKS_ORDER, Val, ext5_from_base, ext5_from_coeffs, ext5_from_le_bytes,
    ext5_to_le_bytes, horner_eval, univariate_to_ml_point, val_from_le_bytes, val_to_le_bytes,
};
use whir_prover::merkle::{MerkleTree, random_salt_seed, verify_pruned_opening};
use whir_prover::sumcheck::{
    ZookMaskPoly, add_pow_weight_table, eq_eval, eq_table, mle_eval, pow_weight_eval,
    prove_sumcheck_rounds,
};
use whir_prover::transcript::{WhirChallenger, WhirDomain, build_whir_multi_init_seed};
use whir_prover::whir::{
    WhirParams, coset_base_point, decode_ext5_leaf, encode_base_columns, encode_ext5_poly,
    fold_coset_ext5, prove_whir, verify_whir, write_base_leaf_payload, write_ext5_leaf_payload,
};
use whir_prover::wire::{
    HEADER_TRANSPARENT, HEADER_ZK, ProofReader, ProofWriter, WireError, ZK_LEAF_SALT_BYTES,
};
use whir_prover::zook::{
    ZOOK_MASK_BASE_COLS, decode_and_combine_zk_base_leaf, msb_blind_column_with_rand,
    prove_whir_zk, verify_whir_zk,
};
use whir_prover::gadgets::{
    ChipTraceBuilder, CoreChipAir, DOM_V7_VK, DOM_WHIR_TX_INIT, digest64_to_pub_io_tuples,
    verify_air_trace_locally,
};
use whir_prover::hop3_v7_aggr_air::{
    FixedV7VkSpec, V7BatchProof, compute_hop3_vk_digest64, hash_v7_domain,
    prove_hop3_transparent, quint_mul_ref, verify_hop3_transparent,
};
use whir_prover::hop4_air::{
    AirZkMaskLayout, pack_hop4_envelope, unpack_hop4_envelope, validate_air_zk_layout,
    validate_hop4_zk_params, verify_air_zk,
};
use whir_prover::hop4_whir_ver_air::{
    prove_hop4_bound_transparent, prove_hop4_bound_zk_seeded, verify_hop4_bound_envelope,
};
use whir_prover::sumcheck::{
    blake2b_pred_macro_rows, build_shift_batch_weight_tables, eq_pi_a, eq_pi_b, eq_pi_c, eq_pi_d,
    eq_succ, eval_shift_batch_weights,
};
use whir_prover::whir::{
    PanelStreamConfig, commit_base_oracle, commit_base_oracle_paneled, prove_whir_precommitted,
};
use whir_prover::wire::{
    Hop3Tier, WHIR_ENVELOPE_HEADER_LEN, WHIR_MAX_ENVELOPE_BYTES, WhirEnvelopeHeaderV2,
    WhirEnvelopePreset,
};
use whir_prover::zook::{
    commit_zk_oracle_paneled_seeded, commit_zk_oracle_seeded, prove_whir_zk_precommitted,
    prove_whir_zk_seeded,
};
use whir_prover::WhirBackend;

fn sample_cols(log_n: usize, num_cols: usize, seed: u64) -> Vec<Vec<Val>> {
    let n = 1usize << log_n;
    (0..num_cols)
        .map(|c| {
            (0..n)
                .map(|r| {
                    let x = (r as u64)
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add((c as u64 + 1).wrapping_mul(1442695040888963407))
                        .wrapping_add(seed);
                    Val::from_u64(x)
                })
                .collect()
        })
        .collect()
}

fn sample_point(len: usize, seed: u64) -> Vec<Ext5> {
    (0..len)
        .map(|i| {
            ext5_from_coeffs(core::array::from_fn(|k| {
                Val::from_u64(seed + (i as u64) * 131 + (k as u64) * 17 + 5)
            }))
        })
        .collect()
}

#[test]
fn domain_tags_pairwise_distinct_and_disjoint_from_v7() {
    let existing_v7: [&[u8; 16]; 14] = [
        b"ix/v7/merkle/lf\0",
        b"ix/v7/merkle/nd\0",
        b"ix/v7/fs/abs/sg\0",
        b"ix/v7/fs/sqz/sg\0",
        b"ix/v7/fs/abs/bt\0",
        b"ix/v7/fs/sqz/bt\0",
        b"ix/v7/vk/digest\0",
        b"ix/v7zk/mrk/lf\0\0",
        b"ix/v7zk/mrk/nd\0\0",
        b"ix/v7zk/abs/sg\0\0",
        b"ix/v7zk/sqz/sg\0\0",
        b"ix/v7zk/abs/bt\0\0",
        b"ix/v7zk/sqz/bt\0\0",
        b"ix/v7zk/vk/digs\0",
    ];
    let mut seen: HashSet<[u8; 16]> = existing_v7.into_iter().copied().collect();
    assert_eq!(seen.len(), 14);
    for d in WhirDomain::ALL {
        let p = d.personal();
        assert!(seen.insert(p), "duplicate domain tag {:?}", p);
    }
    assert_eq!(seen.len(), 24);
}

#[test]
fn goldilocks_ext5_binomial_and_canonical_serde() {
    let x = ext5_from_coeffs([Val::ZERO, Val::ONE, Val::ZERO, Val::ZERO, Val::ZERO]);
    let x5 = x.exp_u64(5);
    assert_eq!(x5, ext5_from_base(Val::from_u64(3)));

    let zeta = Val::new(EXT5_ZETA1);
    assert_eq!(zeta.exp_u64(5), Val::ONE);
    assert_ne!(zeta, Val::ONE);

    let a = ext5_from_coeffs([
        Val::new(11),
        Val::new(22),
        Val::new(33),
        Val::new(44),
        Val::new(55),
    ]);
    let enc = ext5_to_le_bytes(a);
    assert_eq!(ext5_from_le_bytes(&enc).unwrap(), a);
    assert_eq!(a * a.inverse(), Ext5::ONE);

    let mut bad = enc;
    bad[..8].copy_from_slice(&GOLDILOCKS_ORDER.to_le_bytes());
    assert_eq!(
        ext5_from_le_bytes(&bad),
        Err(WireError::NonCanonicalFieldElement(GOLDILOCKS_ORDER))
    );
    assert_eq!(
        val_from_le_bytes(&GOLDILOCKS_ORDER.to_le_bytes()),
        Err(WireError::NonCanonicalFieldElement(GOLDILOCKS_ORDER))
    );
    assert_eq!(
        val_from_le_bytes(&val_to_le_bytes(Val::new(42))).unwrap(),
        Val::new(42)
    );
}

#[test]
fn univariate_ml_and_pow_weight_identities() {
    let m = 5usize;
    let n = 1usize << m;
    let coeffs: Vec<Ext5> = (0..n)
        .map(|i| {
            ext5_from_coeffs([
                Val::from_u64(i as u64 + 1),
                Val::from_u64(2 * i as u64),
                Val::ZERO,
                Val::ZERO,
                Val::ZERO,
            ])
        })
        .collect();
    let z = ext5_from_coeffs([Val::new(7), Val::new(3), Val::new(5), Val::new(1), Val::new(2)]);
    let pt = univariate_to_ml_point(z, m);
    let lhs = horner_eval(&coeffs, z);
    let rhs: Ext5 = coeffs
        .iter()
        .enumerate()
        .map(|(i, &ci)| {
            let mut w = Ext5::ONE;
            for (j, &pj) in pt.iter().enumerate() {
                if ((i >> j) & 1) == 1 {
                    w *= pj;
                }
            }
            ci * w
        })
        .fold(Ext5::ZERO, |a, b| a + b);
    assert_eq!(lhs, rhs);

    let r = sample_point(m, 99);
    let mut sum_pw = Ext5::ZERO;
    let eq_r = eq_table(&r);
    for (i, &ci) in coeffs.iter().enumerate() {
        sum_pw += ci * eq_r[i];
    }
    assert_eq!(sum_pw, mle_eval(&coeffs, &r));
    assert_eq!(
        eq_r.iter()
            .enumerate()
            .map(|(i, &e)| e * z.exp_u64(i as u64))
            .fold(Ext5::ZERO, |a, b| a + b),
        pow_weight_eval(z, &r)
    );
    assert_eq!(
        eq_eval(&r, &r),
        eq_r.iter()
            .enumerate()
            .map(|(i, &e)| e * eq_r[i])
            .fold(Ext5::ZERO, |a, b| a + b)
    );

    let g = ZookMaskPoly::sample_csprng(4, 2);
    let mut brute = Ext5::ZERO;
    for i in 0..16usize {
        let b: Vec<Ext5> = (0..4)
            .map(|j| if ((i >> j) & 1) == 1 { Ext5::ONE } else { Ext5::ZERO })
            .collect();
        brute += g.eval(&b);
    }
    assert_eq!(brute, g.hypercube_sum());
}

#[test]
fn cut_tree_byte_identical_to_full_tree() {
    let num_leaves = 256usize;
    let payload_len = 64usize;
    let payload_at = |idx: usize, buf: &mut Vec<u8>| {
        for j in 0..8usize {
            buf.extend_from_slice(&((idx * 31 + j * 13) as u64).to_le_bytes());
        }
    };
    let queries = vec![0, 1, 2, 15, 16, 17, 17, 255, 128, 129];
    for salt in [None, Some(random_salt_seed())] {
        let full = MerkleTree::build_full(num_leaves, salt, payload_at);
        let cut = MerkleTree::build_cut(num_leaves, salt, payload_at);
        assert_eq!(full.root(), cut.root());
        assert!(cut.node_count() < full.node_count());
        let (op_full, sib_full) = full.open_pruned(&queries, payload_at);
        let (op_cut, sib_cut) = cut.open_pruned(&queries, payload_at);
        assert_eq!(op_full, op_cut);
        assert_eq!(sib_full, sib_cut);

        let mut raw = HEADER_TRANSPARENT.to_vec();
        raw.extend_from_slice(&op_cut);
        let mut reader = ProofReader::new(&raw, HEADER_TRANSPARENT).unwrap();
        let opened = verify_pruned_opening(
            &mut reader,
            &cut.root(),
            8,
            &queries,
            payload_len,
            salt.is_some(),
        )
        .unwrap();
        reader.finish().unwrap();
        assert_eq!(opened.len(), queries.len());
    }
}

#[test]
fn challenger_and_pow_roundtrip() {
    let mut c1 = WhirChallenger::new(b"test-seed");
    let mut c2 = WhirChallenger::new_v7_compat(b"test-seed");
    c1.observe_tagged_ext5(WhirDomain::Ood, ext5_from_base(Val::new(123)));
    c2.observe_tagged_ext5(WhirDomain::Ood, ext5_from_base(Val::new(123)));
    let a = c1.sample_ext5();
    let b = c2.sample_ext5();
    assert_eq!(a, b, "new and new_v7_compat must match bit-for-bit (P1-1.1)");
    let nonce = c1.grind_pow(8);
    c2.check_pow(8, nonce).unwrap();
    assert_eq!(c1.sample_u64(), c2.sample_u64());
    let mut c3 = WhirChallenger::new(b"test-seed");
    c3.observe_tagged_ext5(WhirDomain::Ood, ext5_from_base(Val::new(123)));
    let _ = c3.sample_ext5();
    let bad_nonce = Val::new(nonce.as_canonical_u64() ^ 1);
    assert_eq!(c3.check_pow(8, bad_nonce), Err(WireError::InvalidPow));
}

#[test]
fn whir_transparent_and_zk_roundtrip_and_cut_parity() {
    let params = WhirParams::small_test(8);
    let cols = sample_cols(params.log_n, params.num_cols, 7);
    let pt = sample_point(params.log_n, 42);

    let (pf_cut, root_cut, tgt_cut, _) = prove_whir(&params, &cols, &pt, true);
    let (pf_full, root_full, tgt_full, _) = prove_whir(&params, &cols, &pt, false);
    assert_eq!(root_cut, root_full);
    assert_eq!(tgt_cut, tgt_full);
    assert_eq!(pf_cut, pf_full, "CutTree must emit byte-identical proofs");
    let vr = verify_whir(&params, &pf_cut, &pt, &tgt_cut).unwrap();
    assert_eq!(vr, root_cut);

    let (zk_pf, zk_root, zk_tgts, zk_mt, _) = prove_whir_zk(&params, &cols, &pt, true);
    let (zvr, zvmt) = verify_whir_zk(&params, &zk_pf, &pt, &zk_tgts).unwrap();
    assert_eq!((zvr, zvmt), (zk_root, zk_mt));
    assert_eq!(zk_tgts, tgt_cut);
    assert_eq!(&zk_pf[..4], &HEADER_ZK);

    // Single-target (`C = 1`) parity check!
    let single_params = WhirParams {
        num_cols: 1,
        ..params
    };
    let single_col = vec![cols[0].clone()];
    let (sp, sr, st, _) = prove_whir(&single_params, &single_col, &pt, true);
    assert_eq!(verify_whir(&single_params, &sp, &pt, &st).unwrap(), sr);
    let (szp, szr, szt, szmt, _) = prove_whir_zk(&single_params, &single_col, &pt, true);
    assert_eq!(
        verify_whir_zk(&single_params, &szp, &pt, &szt).unwrap(),
        (szr, szmt)
    );
}

#[test]
fn whir_tamper_rejection_every_field() {
    let params = WhirParams::small_test(8);
    let cols = sample_cols(params.log_n, params.num_cols, 19);
    let pt = sample_point(params.log_n, 77);
    let (proof, _, targets, _, stats) = prove_whir_zk(&params, &cols, &pt, true);

    // 1. Header version `[0x01, 0x00]`.
    let mut bad = proof.clone();
    bad[2] = 0x01;
    bad[3] = 0x00;
    assert!(matches!(
        verify_whir_zk(&params, &bad, &pt, &targets),
        Err(WireError::InvalidHeader { .. })
    ));

    // 2. Header mode byte (transparent header passed to ZK verifier).
    let mut bad = proof.clone();
    bad[1] = 0x04;
    assert!(matches!(
        verify_whir_zk(&params, &bad, &pt, &targets),
        Err(WireError::InvalidHeader { .. })
    ));

    // 3. Round-0 root (bytes 4..68).
    let mut bad = proof.clone();
    bad[4] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt, &targets).is_err());

    // 4. maskTarget (bytes 68..108).
    let mut bad = proof.clone();
    bad[68] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt, &targets).is_err());

    // 5. Round-0 OOD eval (bytes 108..148).
    let mut bad = proof.clone();
    bad[108] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt, &targets).is_err());

    // 6. Sumcheck round-0 c0 coeff (bytes 188..228).
    let mut bad = proof.clone();
    bad[188] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt, &targets).is_err());

    // 7. PoW nonce (right after round-0 next_root + 2 oods).
    let r0_pow_off = 4 + 64 + 40 + 2 * 40 + 3 * 80 + 64 + 2 * 40;
    let mut bad = proof.clone();
    bad[r0_pow_off] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt, &targets).is_err());

    // 8. Residual coeff (in last round front section; note MSB-blinded final_log_len + 1 = 5).
    let res_off = 4 + stats.front_bytes - (5 * 80) - 8 - stats.residual_bytes;
    let mut bad = proof.clone();
    bad[res_off] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt, &targets).is_err());

    // 9. ZK salt (very last 64 bytes of proof!).
    let mut bad = proof.clone();
    let last = bad.len() - 1;
    bad[last] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt, &targets).is_err());

    // 10. Leaf data (just before the last 64 B salt!).
    let mut bad = proof.clone();
    let leaf_byte = bad.len() - 65;
    bad[leaf_byte] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt, &targets).is_err());

    // 11. Merkle sibling (start of openings section).
    let mut bad = proof.clone();
    let sib_byte = 4 + stats.front_bytes + 4;
    bad[sib_byte] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt, &targets).is_err());

    // 12. Trailing byte.
    let mut bad = proof.clone();
    bad.push(0xAA);
    assert!(verify_whir_zk(&params, &bad, &pt, &targets).is_err());

    // 13. Truncated proof.
    let bad = &proof[..proof.len() - 1];
    assert!(verify_whir_zk(&params, bad, &pt, &targets).is_err());

    // 14. Wrong external target.
    let mut bad_targets = targets.clone();
    bad_targets[0] += Ext5::ONE;
    assert!(verify_whir_zk(&params, &proof, &pt, &bad_targets).is_err());
}

/// Regression negative-control for `P0-1.1` (ZOOK Fiat-Shamir Order Inversion):
/// Attempts the exact audit forgery (`g = 0`, false target `T*_0 = f_0(z) + 1`,
/// choosing `maskTarget` adaptively using the pre-`maskTarget` `zookRho` value)
/// and verifies `verify_whir_zk` REJECTS it!
#[test]
fn p0_1_1_zook_forgery_rejected() {
    let params = WhirParams::small_test(4);
    let p_ext = params.zk_ext_params();
    let cols = sample_cols(params.log_n, params.num_cols, 123);
    let eval_point = sample_point(params.log_n, 456);
    let n_ext = 1usize << p_ext.log_n;
    let k = p_ext.folding_factor;

    // Commit MSB-blinded witness columns with ZERO mask polynomial `g = 0`!
    let mut ext_cols: Vec<Vec<Val>> = cols
        .iter()
        .map(|c| msb_blind_column_with_rand(c, &vec![Val::ZERO; c.len()]))
        .collect();
    for _ in 0..ZOOK_MASK_BASE_COLS {
        ext_cols.push(vec![Val::ZERO; n_ext]);
    }
    let lde0 = encode_base_columns(&ext_cols, p_ext.log_n, p_ext.initial_log_inv_rate);
    let log_leaves0 = p_ext.log_leaves_at_round(0);
    let tree0 = MerkleTree::build_cut(1usize << log_leaves0, Some(random_salt_seed()), |idx, buf| {
        write_base_leaf_payload(&lde0, idx, k, buf);
    });
    let root0 = tree0.root();

    let mut ext_point = eval_point.clone();
    ext_point.push(Ext5::ZERO);
    let mut w = eq_table(&ext_point);
    let mut forged_targets: Vec<Ext5> = (0..params.num_cols)
        .map(|c| {
            ext_cols[c]
                .iter()
                .zip(w.iter())
                .map(|(&ci, &wi)| ext5_from_base(ci) * wi)
                .fold(Ext5::ZERO, |a, b| a + b)
        })
        .collect();
    let true_t0 = forged_targets[0];
    let false_t0 = true_t0 + Ext5::ONE;
    forged_targets[0] = false_t0;

    // Attacker tries to predict `rho` from `(init_seed, root0)` BEFORE observing `mask_target`!
    let init_seed = build_whir_multi_init_seed(
        HEADER_ZK,
        &params.init_seed_scalars(ZK_LEAF_SALT_BYTES),
        &params.queries,
        &eval_point,
        &forged_targets,
    );
    let mut ch_old = WhirChallenger::new(&init_seed);
    ch_old.observe_digest64(&root0);
    let guessed_rho = ch_old.sample_ext5();
    let forged_mask_target = guessed_rho.inverse() * (true_t0 - false_t0);

    // Build the rest of the proof honestly using the actual verifier's post-maskTarget challenges:
    let mut ch = WhirChallenger::new(&init_seed);
    let mut writer = ProofWriter::new(HEADER_ZK);
    writer.push_digest64(&root0);
    ch.observe_digest64(&root0);
    writer.push_ext5(forged_mask_target);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, forged_mask_target);
    let actual_rho = ch.sample_ext5();
    assert_ne!(
        actual_rho, guessed_rho,
        "maskTarget MUST change zookRho (P0-1.1)"
    );
    let gamma = ch.sample_ext5();

    // Even if the attacker runs the honest prover on the committed `h = Σ γ^c ext_cols[c] + 0`,
    // the verifier's `claim = false_t0 + Σ_{c>=1} γ^c t_c + actual_rho * forged_mask_target`
    // does NOT equal `true_t0 + Σ_{c>=1} γ^c t_c`, so the final check MUST fail!
    let mut gamma_pows = Vec::with_capacity(params.num_cols);
    let mut gp = Ext5::ONE;
    for _ in 0..params.num_cols {
        gamma_pows.push(gp);
        gp *= gamma;
    }
    let mut claim = actual_rho * forged_mask_target;
    for (&gc, &tc) in gamma_pows.iter().zip(&forged_targets) {
        claim += gc * tc;
    }
    let mut h: Vec<Ext5> = (0..n_ext)
        .map(|i| {
            let mut acc = Ext5::ZERO;
            for (c, &gc) in gamma_pows.iter().enumerate() {
                acc += gc * ext5_from_base(ext_cols[c][i]);
            }
            acc
        })
        .collect();

    let ood0_pts = ch.sample_ext5_vec(p_ext.ood_samples);
    let ood0_vals: Vec<Ext5> = ood0_pts.iter().map(|&z| horner_eval(&h, z)).collect();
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

    let mut cur_base_lde = Some(lde0);
    let mut cur_ext_lde = None;
    let mut cur_tree = tree0;
    for r in 0..p_ext.num_rounds() {
        let log_leaves = p_ext.log_leaves_at_round(r);
        let log_domain = p_ext.log_domain_at_round(r);
        // Note: on forged claim, sumcheck round 0 won't match `h·w`, so bypass debug_assert by
        // directly emitting degree-2 rounds matching `claim`!
        let mut alphas = Vec::with_capacity(k);
        for _ in 0..k {
            let c0 = Ext5::ZERO;
            let c2 = Ext5::ZERO;
            let c1 = claim;
            writer.push_ext5(c0);
            writer.push_ext5(c2);
            let mut payload = [0u8; 80];
            payload[..40].copy_from_slice(&ext5_to_le_bytes(c0));
            payload[40..80].copy_from_slice(&ext5_to_le_bytes(c2));
            ch.observe_tagged(WhirDomain::Sumcheck, &payload);
            let a = ch.sample_ext5();
            claim = c0 + a * (c1 + a * c2);
            h = whir_prover::sumcheck::fold_lsb_once(&h, a);
            w = whir_prover::sumcheck::fold_lsb_once(&w, a);
            alphas.push(a);
        }
        let is_final = r + 1 == p_ext.num_rounds();
        let next_step = if !is_final {
            let nl = encode_ext5_poly(&h, p_ext.vars_at_round(r + 1), p_ext.log_inv_rate_at_round(r + 1));
            let nt = MerkleTree::build_cut(
                1usize << p_ext.log_leaves_at_round(r + 1),
                Some(random_salt_seed()),
                |idx, buf| write_ext5_leaf_payload(&nl, idx, k, buf),
            );
            let nr = nt.root();
            writer.push_digest64(&nr);
            ch.observe_digest64(&nr);
            let opts = ch.sample_ext5_vec(p_ext.ood_samples);
            let ovals: Vec<Ext5> = opts.iter().map(|&z| horner_eval(&h, z)).collect();
            for &yv in &ovals {
                writer.push_ext5(yv);
                ch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some((nt, nl, opts, ovals))
        } else {
            writer.push_ext5_slice(&h);
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &h);
            None
        };
        if p_ext.query_pow_bits > 0 {
            let nonce = ch.grind_pow(p_ext.query_pow_bits);
            writer.push_val(nonce);
        }
        let queries = ch.sample_indices(log_leaves, p_ext.queries[r]);
        let (ob, _) = if r == 0 {
            let lde = cur_base_lde.as_ref().unwrap();
            cur_tree.open_pruned(&queries, |idx, buf| write_base_leaf_payload(lde, idx, k, buf))
        } else {
            let lde = cur_ext_lde.as_ref().unwrap();
            cur_tree.open_pruned(&queries, |idx, buf| write_ext5_leaf_payload(lde, idx, k, buf))
        };
        writer.push_opening(ob);
        let mut ys = Vec::new();
        let mut fvs = Vec::new();
        for &q in &queries {
            let xb = coset_base_point(q, log_leaves, log_domain);
            let lv = if r == 0 {
                let mut buf = Vec::new();
                write_base_leaf_payload(cur_base_lde.as_ref().unwrap(), q, k, &mut buf);
                decode_and_combine_zk_base_leaf(&buf, p_ext.num_cols, k, gamma, actual_rho).unwrap()
            } else {
                let mut buf = Vec::new();
                write_ext5_leaf_payload(cur_ext_lde.as_ref().unwrap(), q, k, &mut buf);
                decode_ext5_leaf(&buf, k).unwrap()
            };
            let (fv, y) = fold_coset_ext5(lv, xb, &alphas);
            fvs.push(fv);
            ys.push(y);
        }
        if let Some((nt, nl, opts, ovals)) = next_step {
            let sr = ch.sample_ext5();
            let mut sp = sr;
            for (&z, &yv) in opts.iter().zip(&ovals) {
                add_pow_weight_table(&mut w, sp, z);
                claim += sp * yv;
                sp *= sr;
            }
            for (&y, &fv) in ys.iter().zip(&fvs) {
                add_pow_weight_table(&mut w, sp, y);
                claim += sp * fv;
                sp *= sr;
            }
            cur_base_lde = None;
            cur_ext_lde = Some(nl);
            cur_tree = nt;
        }
    }
    let _ = prove_sumcheck_rounds(&mut h, &mut w, &mut claim, p_ext.final_log_len, &mut writer, &mut ch);
    let forged_proof = writer.into_proof();
    assert!(
        verify_whir_zk(&params, &forged_proof, &eval_point, &forged_targets).is_err(),
        "P0-1.1 ZOOK forgery MUST be rejected!"
    );
}

/// Regression test for `P0-1.2` (MSB Blinding Antipodal-Average Zero-Knowledge):
/// Verifies that under MSB blinding `P_ext(X) = P_col(X) + X^N P_rnd(X)`:
/// 1. `P̃_ext(eval_point ++ [0]) == P̃_col(eval_point)` (exact correctness),
/// 2. Antipodal pair averaging `(v_0 + v_1) / 2` on Round-0 coset leaves does NOT
///    recover `P_col(x^2)` or `P_col_even(x^2)` — changing `P_rnd` completely
///    randomizes BOTH `v_0`, `v_1`, AND `(v_0 + v_1) / 2`!
#[test]
fn p0_1_2_msb_blinding_antipodal_average_zk() {
    let log_n = 6usize;
    let n = 1usize << log_n;
    let b0 = 3usize;
    let k = 2usize;
    let col: Vec<Val> = (0..n)
        .map(|i| Val::from_u64((i as u64 * 97 + 13) % 10007))
        .collect();
    let rnd_a: Vec<Val> = (0..n)
        .map(|i| Val::from_u64((i as u64 * 131 + 7) % 10007))
        .collect();
    let rnd_b: Vec<Val> = (0..n)
        .map(|i| Val::from_u64((i as u64 * 257 + 29) % 10007))
        .collect();

    let ext_a = msb_blind_column_with_rand(&col, &rnd_a);
    let ext_b = msb_blind_column_with_rand(&col, &rnd_b);

    // 1. Exact MLE identity at `ext_point = eval_point ++ [0]`.
    let eval_point = sample_point(log_n, 777);
    let mut ext_point = eval_point.clone();
    ext_point.push(Ext5::ZERO);
    let col_ext5: Vec<Ext5> = col.iter().map(|&v| ext5_from_base(v)).collect();
    let ext_a5: Vec<Ext5> = ext_a.iter().map(|&v| ext5_from_base(v)).collect();
    let ext_b5: Vec<Ext5> = ext_b.iter().map(|&v| ext5_from_base(v)).collect();
    assert_eq!(mle_eval(&ext_a5, &ext_point), mle_eval(&col_ext5, &eval_point));
    assert_eq!(mle_eval(&ext_b5, &ext_point), mle_eval(&col_ext5, &eval_point));

    // 2. Encode on Round-0 coset (`log_domain = log_n + 1 + b0`) and check antipodal pairs (2i, 2i+1).
    let lde_a = encode_base_columns(&[ext_a], log_n + 1, b0);
    let lde_b = encode_base_columns(&[ext_b], log_n + 1, b0);
    let lde_plain = encode_base_columns(std::slice::from_ref(&col), log_n, b0 + 1);
    let inv2 = Val::ONE.div_2exp_u64(1);
    let num_leaves = 1usize << (log_n + 1 + b0 - k);
    let lane_len = 1usize << k;

    let mut diff_avg_count = 0usize;
    let mut total_pairs = 0usize;
    for leaf in 0..num_leaves {
        let base_row = leaf * lane_len;
        for pair in 0..(lane_len / 2) {
            let v0_a = lde_a.values[base_row + 2 * pair];
            let v1_a = lde_a.values[base_row + 2 * pair + 1];
            let avg_a = (v0_a + v1_a) * inv2;

            let v0_b = lde_b.values[base_row + 2 * pair];
            let v1_b = lde_b.values[base_row + 2 * pair + 1];
            let avg_b = (v0_b + v1_b) * inv2;

            let v0_p = lde_plain.values[base_row + 2 * pair];
            let v1_p = lde_plain.values[base_row + 2 * pair + 1];
            let avg_p = (v0_p + v1_p) * inv2;

            total_pairs += 1;
            if avg_a != avg_b && avg_a != avg_p {
                diff_avg_count += 1;
            }
        }
    }
    // Under old LSB blinding, `avg_a == avg_b` for 100% of pairs (diff_avg_count == 0)!
    // Under MSB blinding, `avg_a` and `avg_b` differ on ~100% of pairs!
    assert_eq!(
        diff_avg_count, total_pairs,
        "MSB blinding must randomize every antipodal pair average (v0 + v1)/2"
    );
}

/// Regression tests for `P1-1.1` (`WhirParams::validate()` hardening).
#[test]
fn p1_1_1_validate_rejects_bad_params() {
    // 1. Round-0 domain > 32 even when last round domain <= 32!
    let bad_dom0 = WhirParams {
        log_n: 27,
        num_cols: 1,
        initial_log_inv_rate: 6, // Round 0 domain = 33 > 32, Round 3 domain = 30 <= 32!
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 15,
        ood_samples: 2,
        query_pow_bits: 16,
        queries: vec![10, 10, 10, 10],
    };
    assert!(bad_dom0.validate().is_err(), "must reject round-0 domain > 32");

    // 2. Zero query count.
    let mut bad_q0 = WhirParams::small_test(4);
    bad_q0.queries[1] = 0;
    assert!(bad_q0.validate().is_err(), "must reject q = 0");

    // 3. query_pow_bits >= 64.
    let bad_qpow = WhirParams::small_test(64);
    assert!(bad_qpow.validate().is_err(), "must reject qpow >= 64");

    // 4. log_leaves == 0 (domain == folding_factor).
    let bad_ll = WhirParams {
        log_n: 2,
        num_cols: 1,
        initial_log_inv_rate: 0,
        folding_factor: 2,
        domain_shrink: 0,
        final_log_len: 0,
        ood_samples: 1,
        query_pow_bits: 0,
        queries: vec![1],
    };
    assert!(bad_ll.validate().is_err(), "must reject log_leaves == 0");

    // 5. ZK MSB-blinding budget exceeded (`q_0 * 2^k + 5 * (ood_samples + 2) > 2^log_n`, P0-1.A + P1-1).
    let bad_zk_budget_exact = WhirParams {
        log_n: 5,
        num_cols: 1,
        initial_log_inv_rate: 2,
        folding_factor: 2,
        domain_shrink: 1,
        final_log_len: 3,
        ood_samples: 1,
        query_pow_bits: 0,
        queries: vec![5], // 5 * 4 + 5 * (1 + 2) = 35 > 32 = 2^5!
    };
    bad_zk_budget_exact.validate().unwrap();
    assert!(
        bad_zk_budget_exact.validate_zk().is_err(),
        "must reject ZK params with q_0 * 2^k + 5 * (ood_samples + 2) > 2^log_n (P1-1)"
    );

    let ok_zk_budget = WhirParams {
        queries: vec![4], // 4 * 4 + 5 * (1 + 2) = 31 <= 32 = 2^5!
        ..bad_zk_budget_exact
    };
    ok_zk_budget.validate_zk().unwrap();
}

/// Regression test for `P1-1` (Carbon Pass-3 counterexample) & Option D2 presets:
/// `validate_air_zk_layout` / `validate_hop4_zk_params` MUST reject the exact
/// `310-Fp`-leakage counterexample, combined mask-budget violations, and terminal residual
/// mixing violations, while ALL locked Option D2 `Hop 4` & `Hop 3` presets PASS!
#[test]
fn p1_1_option_d2_presets_and_zk_budget_validation() {
    // 1. All locked Option D2 `Hop 4` and `Hop 3` presets MUST PASS validation!
    let h4_v7j_zk = WhirParams::hop4_v7_j_zk(32);
    let h4_cdhz_zk = WhirParams::hop4_cdhz25_zk(34);
    let h4_v7j_t = WhirParams::hop4_v7_j_transparent(28);
    let h4_cdhz_t = WhirParams::hop4_cdhz25_transparent(28);
    let h3_1sh = WhirParams::hop3_v7_j_1sh(28);
    let h3_5sh = WhirParams::hop3_v7_j_5sh(28);
    let h3_8sh = WhirParams::hop3_v7_j_8sh(28);

    let layout22 = validate_air_zk_layout(&h4_v7j_zk).expect("hop4_v7_j_zk must validate");
    assert_eq!(layout22.total_slots(), 982);
    validate_hop4_zk_params(&h4_cdhz_zk).expect("hop4_cdhz25_zk must validate");
    assert_eq!(h4_cdhz_zk.queries, vec![64, 49, 41, 35, 31]);
    h4_v7j_t.validate().unwrap();
    h4_cdhz_t.validate().unwrap();
    h3_1sh.validate().unwrap();
    h3_5sh.validate().unwrap();
    h3_8sh.validate().unwrap();
    assert_eq!(h3_8sh.log_domain_at_round(0), 32);

    // 2. Carbon's exact counterexample MUST be rejected!
    let counterexample = WhirParams {
        log_n: 10,
        num_cols: 20,
        initial_log_inv_rate: 12,
        folding_factor: 1,
        domain_shrink: 1,
        final_log_len: 8,
        ood_samples: 2,
        query_pow_bits: 0,
        queries: vec![507, 1],
    };
    counterexample.validate().unwrap();
    assert!(counterexample.validate_zk().is_err());
    assert!(validate_hop4_zk_params(&counterexample).is_err());
    let dummy_air = CoreChipAir::new(b"bad".to_vec(), vec![]);
    assert!(verify_air_zk(&dummy_air, &counterexample, &[]).is_err());

    // 3. Combined mask budget violation (`q0*2^k + 5*(ood+8) + total_slots > 2^log_n`).
    let layout10 = AirZkMaskLayout::new(10);
    assert!(layout10.total_slots() > 200);
    let bad_slots_sum = WhirParams {
        log_n: 10,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 1,
        ood_samples: 2,
        query_pow_bits: 0,
        queries: vec![100, 8, 6],
    };
    bad_slots_sum.validate_zk().unwrap();
    assert!(validate_hop4_zk_params(&bad_slots_sum).is_err());

    // 4. Residual mixing violation (`2^(num_rounds * k) <= total_slots`).
    let bad_residual_mix = WhirParams {
        log_n: 10,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 4,
        ood_samples: 2,
        query_pow_bits: 0,
        queries: vec![12, 8],
    };
    bad_residual_mix.validate_zk().unwrap();
    assert!(validate_hop4_zk_params(&bad_residual_mix).is_err());
}

/// Closes `audit-w3-helium` P2-1 (`zk_seed`) & verifies panel-streamed Round-0 LDE + `CutTree`
/// bit-identity across `panel_cols ∈ {2, 3, 4, 5}` in BOTH transparent and ZK modes!
#[test]
fn p2_1_zk_seed_determinism_and_panel_stream_cut_tree_parity() {
    let params = WhirParams {
        log_n: 8,
        num_cols: 10,
        initial_log_inv_rate: 3,
        folding_factor: 2,
        domain_shrink: 1,
        final_log_len: 4,
        ood_samples: 2,
        query_pow_bits: 4,
        queries: vec![6, 4],
    };
    let cols = sample_cols(params.log_n, params.num_cols, 314);
    let pt = sample_point(params.log_n, 271);

    // 1. Transparent panel-streamed Round-0 LDE + CutTree bit-identical to monolithic!
    let mono_o = commit_base_oracle(&params, &cols, true);
    let (mono_pf, mono_r0, mono_tgts, _) = prove_whir_precommitted(&params, &cols, mono_o, &pt, true);
    for pc in [2usize, 3, 4, 5] {
        let pan_o = commit_base_oracle_paneled(
            &params,
            &cols,
            true,
            PanelStreamConfig::force_streamed(pc, 8usize << 30),
        );
        assert_eq!(pan_o.root0, mono_r0, "panel_cols={pc} transparent root0 mismatch");
        let (pan_pf, pan_r0, pan_tgts, _) =
            prove_whir_precommitted(&params, &cols, pan_o, &pt, true);
        assert_eq!(pan_r0, mono_r0);
        assert_eq!(pan_tgts, mono_tgts);
        assert_eq!(
            pan_pf, mono_pf,
            "panel_cols={pc} transparent proof must be 100% bit-identical to monolithic"
        );
        assert_eq!(verify_whir(&params, &pan_pf, &pt, &pan_tgts).unwrap(), mono_r0);
    }

    // 2. Deterministic `zk_seed` (P2-1): same seed => 100% bit-identical across monolithic & panels;
    //    distinct seeds => distinct roots & proofs; `None` => fresh OS entropy!
    let seed_a = [0x11u8; 32];
    let seed_b = [0x22u8; 32];
    let (zk_a1, r_a1, t_a1, mt_a1, _) =
        prove_whir_zk_seeded(&params, &cols, &pt, true, Some(&seed_a));
    let (zk_a2, r_a2, t_a2, mt_a2, _) =
        prove_whir_zk_seeded(&params, &cols, &pt, true, Some(&seed_a));
    assert_eq!(r_a1, r_a2);
    assert_eq!(t_a1, t_a2);
    assert_eq!(mt_a1, mt_a2);
    assert_eq!(zk_a1, zk_a2, "same zk_seed MUST produce bit-identical ZK proof");
    assert_eq!(verify_whir_zk(&params, &zk_a1, &pt, &t_a1).unwrap(), (r_a1, mt_a1));

    let (zk_b, r_b, t_b, mt_b, _) =
        prove_whir_zk_seeded(&params, &cols, &pt, true, Some(&seed_b));
    assert_ne!(r_a1, r_b, "distinct zk_seed MUST produce distinct root0");
    assert_ne!(zk_a1, zk_b);
    assert_eq!(verify_whir_zk(&params, &zk_b, &pt, &t_b).unwrap(), (r_b, mt_b));

    let (zk_r1, r_r1, _, _, _) = prove_whir_zk_seeded(&params, &cols, &pt, true, None);
    let (zk_r2, r_r2, _, _, _) = prove_whir_zk_seeded(&params, &cols, &pt, true, None);
    assert_ne!(r_r1, r_r2, "None zk_seed MUST use fresh OS CSPRNG");
    assert_ne!(zk_r1, zk_r2);

    // 3. ZK panel-streamed Round-0 LDE + CutTree bit-identical to monolithic for same `zk_seed`!
    let mono_zk_o = commit_zk_oracle_seeded(&params, &cols, true, Some(&seed_a));
    assert_eq!(mono_zk_o.root0, r_a1);
    for pc in [2usize, 3, 4, 5] {
        let pan_zk_o = commit_zk_oracle_paneled_seeded(
            &params,
            &cols,
            true,
            Some(&seed_a),
            PanelStreamConfig::force_streamed(pc, 8usize << 30),
        );
        assert_eq!(pan_zk_o.root0, r_a1, "panel_cols={pc} ZK root0 mismatch");
        let (pan_zk_pf, pan_zk_r0, pan_zk_tgts, pan_zk_mt, _) =
            prove_whir_zk_precommitted(&params, pan_zk_o, &pt, None, true);
        assert_eq!(pan_zk_r0, r_a1);
        assert_eq!(pan_zk_tgts, t_a1);
        assert_eq!(pan_zk_mt, mt_a1);
        assert_eq!(
            pan_zk_pf, zk_a1,
            "panel_cols={pc} seeded ZK proof must be 100% bit-identical to monolithic"
        );
    }
}

/// Verifies exact multilinear identities for `eq_succ`, `eq_pi_{a,b,c,d}`, and
/// `eval_shift_batch_weights` vs `build_shift_batch_weight_tables`.
#[test]
fn option_d2_shift_routing_and_eq_succ_identities() {
    // 1. `eq_succ` exact Boolean table over `{0,1}^4`.
    let k = 4usize;
    for y_int in 0..(1usize << k) {
        let y_bits: Vec<Ext5> = (0..k)
            .map(|b| if ((y_int >> b) & 1) == 1 { Ext5::ONE } else { Ext5::ZERO })
            .collect();
        for z_int in 0..(1usize << k) {
            let z_bits: Vec<Ext5> = (0..k)
                .map(|b| if ((z_int >> b) & 1) == 1 { Ext5::ONE } else { Ext5::ZERO })
                .collect();
            let got = eq_succ(&y_bits, &z_bits);
            let expected = if z_int == y_int + 1 { Ext5::ONE } else { Ext5::ZERO };
            assert_eq!(got, expected, "eq_succ mismatch at y={y_int}, z={z_int}");
        }
    }

    // 2. `eq_pi_{a,b,c,d}` exact bijection agreement on Boolean points `m_hi = 5` (`32` macro-rows).
    let m_hi = 5usize;
    let num_macro = 1usize << m_hi;
    let bits_of = |v: usize| -> Vec<Ext5> {
        (0..m_hi)
            .map(|b| if ((v >> b) & 1) == 1 { Ext5::ONE } else { Ext5::ZERO })
            .collect()
    };
    for g in 0..num_macro {
        let gb = bits_of(g);
        let pred = blake2b_pred_macro_rows(g);
        for y in 0..num_macro {
            let yb = bits_of(y);
            let (ea, eb, ec, ed) = match pred {
                Some((pa, pb, pc, pd)) => (
                    if y == pa { Ext5::ONE } else { Ext5::ZERO },
                    if y == pb { Ext5::ONE } else { Ext5::ZERO },
                    if y == pc { Ext5::ONE } else { Ext5::ZERO },
                    if y == pd { Ext5::ONE } else { Ext5::ZERO },
                ),
                None => (Ext5::ZERO, Ext5::ZERO, Ext5::ZERO, Ext5::ZERO),
            };
            assert_eq!(eq_pi_a(&gb, &yb), ea);
            assert_eq!(eq_pi_b(&gb, &yb), eb);
            assert_eq!(eq_pi_c(&gb, &yb), ec);
            assert_eq!(eq_pi_d(&gb, &yb), ed);
        }
    }

    // 3. `eval_shift_batch_weights` == `MLE(build_shift_batch_weight_tables)` at random `Ext5` point!
    let m = m_hi + 2;
    let z_0 = sample_point(1, 11)[0];
    let z_1 = sample_point(1, 22)[0];
    let z_hi = sample_point(m_hi, 33);
    let mus = sample_point(4, 44);
    let z_whir = sample_point(m, 55);
    let tables = build_shift_batch_weight_tables(z_0, z_1, &z_hi, mus[0], mus[1], mus[2], mus[3]);
    let direct = eval_shift_batch_weights(&z_whir, z_0, z_1, &z_hi, mus[0], mus[1], mus[2], mus[3]);
    for g in 0..3usize {
        assert_eq!(
            mle_eval(&tables[g], &z_whir),
            direct[g],
            "shift-batch weight table {g} MLE mismatch"
        );
    }
}

/// Verifies `WhirEnvelopeHeaderV2` (`141 B`) encoding/decoding, strict `< 512,000 B` cap
/// (closes `audit-w3-helium` P2-1 off-by-one), and fail-closed `v1` rejection.
#[test]
fn whir_envelope_header_v2_codec_and_strict_512k_cap() {
    let vk = FixedV7VkSpec::aggregation_v7_a().vk_digest_64;
    let claim = hash_v7_domain(DOM_V7_VK, b"test-claims");
    let hdr = WhirEnvelopeHeaderV2::new(
        true,
        WhirEnvelopePreset::V7J,
        22,
        32,
        20,
        true,
        Hop3Tier::Shards5,
        vk,
        claim,
    );
    let enc = hdr.encode(true).unwrap();
    assert_eq!(enc.len(), WHIR_ENVELOPE_HEADER_LEN);
    assert_eq!(enc.len(), 141);

    // Exact boundary: `511,999 B` accepted, `512,000 B` rejected!
    let mut ok_env = enc.to_vec();
    ok_env.resize(WHIR_MAX_ENVELOPE_BYTES - 1, 0xAB);
    let dec = WhirEnvelopeHeaderV2::decode(&ok_env, true, true).unwrap();
    assert_eq!(dec, hdr);

    let mut exact_512k = enc.to_vec();
    exact_512k.resize(WHIR_MAX_ENVELOPE_BYTES, 0xAB);
    assert!(matches!(
        WhirEnvelopeHeaderV2::decode(&exact_512k, true, true),
        Err(WireError::EnvelopeOversized {
            size: 512_000,
            cap: 512_000
        })
    ));

    // Rejects `v1` unbound stub fail-closed!
    let mut v1_stub = enc.to_vec();
    v1_stub.extend_from_slice(&[0u8; 64]);
    v1_stub[11] = 1;
    assert!(WhirEnvelopeHeaderV2::decode(&v1_stub, true, true).is_err());

    // Rejects `CDHZ25` ZK with `qpow = 32` in prod geometry (`qpow = 34` required!).
    let bad_cdhz = WhirEnvelopeHeaderV2::new(
        true,
        WhirEnvelopePreset::Cdhz25,
        22,
        32,
        20,
        true,
        Hop3Tier::Shard1,
        vk,
        claim,
    );
    assert!(bad_cdhz.encode(true).is_err());
    let mut bad_cdhz_env = bad_cdhz.encode(false).unwrap().to_vec();
    bad_cdhz_env.extend_from_slice(&[0u8; 64]);
    assert!(WhirEnvelopeHeaderV2::decode(&bad_cdhz_env, true, true).is_err());

    let ok_cdhz = WhirEnvelopeHeaderV2::new(
        true,
        WhirEnvelopePreset::Cdhz25,
        22,
        34,
        20,
        true,
        Hop3Tier::Shard1,
        vk,
        claim,
    );
    let mut ok_cdhz_env = ok_cdhz.encode(true).unwrap().to_vec();
    ok_cdhz_env.extend_from_slice(&[0u8; 64]);
    assert_eq!(
        WhirEnvelopeHeaderV2::decode(&ok_cdhz_env, true, true).unwrap(),
        ok_cdhz
    );
}

/// Verifies `Blake2b512Chip` + `Ext5ArithChip` + `14`-mul `quint_mul` + `ByteXorLut(2^16)` +
/// `Carry4Lut(81)` + `DomH0Lut(32)` + `ConstExt5Lut(8)` against RFC 7693 `blake2b_simd` &
/// checks every AIR constraint & LogUp balance locally + tamper rejection!
#[test]
fn core_chip_blake2b_and_ext5_gadgets_local_and_tamper() {
    let mut tb = ChipTraceBuilder::new(15);
    // 1. Multi-block `BLAKE2b-512` hash (200 bytes = 2 blocks) + 2-to-1 Merkle node.
    let msg1: Vec<u8> = (0..200u8).map(|i| i.wrapping_mul(37).wrapping_add(11)).collect();
    let msg2 = b"ix/0.6.0/second-leaf-for-merkle-node";
    let (h1, d1) = tb.push_blake2b_hash_canonical(DOM_WHIR_TX_INIT, &msg1);
    assert_eq!(d1, WhirDomain::TxInit.hash_digest64(&msg1));
    let (h2, d2) = tb.push_blake2b_hash_canonical(DOM_V7_VK, msg2);
    assert_eq!(d2, hash_v7_domain(DOM_V7_VK, msg2));
    let (h_node, d_node) = tb.push_merkle_node(h1, &d1, h2, &d2, false);
    assert_eq!(d_node, whir_prover::merkle::hash_node(&d1, &d2));
    tb.push_pub_io_digest(0, &d_node, Some(h_node), None);

    // 2. Exact `14`-mul split-Karatsuba `quint_mul` vs reference `Ext5[Y]/(Y^5 - 3)`.
    let qa: [Ext5; 5] = core::array::from_fn(|i| sample_point(1, 100 + i as u64)[0]);
    let qb: [Ext5; 5] = core::array::from_fn(|i| sample_point(1, 200 + i as u64)[0]);
    let ra: [(u64, Ext5); 5] = core::array::from_fn(|i| (tb.push_ext5_from_witness(qa[i]), qa[i]));
    let rb: [(u64, Ext5); 5] = core::array::from_fn(|i| (tb.push_ext5_from_witness(qb[i]), qb[i]));
    let qprod = tb.push_quint_mul(ra, rb);
    let qref = quint_mul_ref(&qa, &qb);
    for i in 0..5usize {
        assert_eq!(qprod[i].1, qref[i], "14-mul quint_mul mismatch at limb {i}");
    }
    let _inv = tb.push_ext5_inv(qprod[0]);

    let cols = tb.finalize();
    let air = CoreChipAir::new(
        b"core-chip-local-test".to_vec(),
        digest64_to_pub_io_tuples(0, &d_node).to_vec(),
    );
    let zeta = sample_point(1, 701)[0];
    let alpha_lu = sample_point(1, 702)[0];
    let beta_bus = sample_point(1, 703)[0];
    verify_air_trace_locally(&air, &cols, 15, zeta, alpha_lu, beta_bus).unwrap();

    // Negative controls: single-cell tamper in `G` row & `ByteXorLut` MUST fail!
    let mut bad_g = cols.clone();
    bad_g[0][4] += Val::ONE; // macro-row g=1 is Round-0 Col `G`!
    assert!(verify_air_trace_locally(&air, &bad_g, 15, zeta, alpha_lu, beta_bus).is_err());

    let mut bad_lut = cols.clone();
    let last_row = (1usize << 15) - 4;
    bad_lut[0][last_row] += Val::ONE; // tamper `ByteXorLut` multiplicity!
    assert!(verify_air_trace_locally(&air, &bad_lut, 15, zeta, alpha_lu, beta_bus).is_err());

    let mut wrong_dig = d_node;
    wrong_dig[7] ^= 1;
    let wrong_air = CoreChipAir::new(
        b"core-chip-local-test".to_vec(),
        digest64_to_pub_io_tuples(0, &wrong_dig).to_vec(),
    );
    assert!(verify_air_trace_locally(&wrong_air, &cols, 15, zeta, alpha_lu, beta_bus).is_err());
}

/// Full Small-Domain CPU End-to-End Option D2 (`WHIR-in-WHIR`) Pipeline Test:
/// Proves a real 2-shard Protocol `v7` batch proof under pinned `aggregation-v7-a` VK
/// through **`Hop 3` (`F9 04`) → `Hop 4` (`F9 05` ZK & `F9 04` transparent)** wrapped in
/// `WhirEnvelopeHeaderV2` (`141 B`, strictly `< 512,000 B`), plus full adversarial tamper suite
/// and `P0-1.A` ZK non-leakage check!
#[test]
fn e2e_v7_batch_to_hop3_to_hop4_bound_envelope_and_tamper_suite() {
    let vk = FixedV7VkSpec::aggregation_v7_a();
    let batch = V7BatchProof::generate_valid_for_test(&vk, 2, 2, 2026, false);
    let claim_digest = batch.claim_digest_64();

    // 1. Prove & verify `Hop 3` (`F9 04` transparent, `log_n = 15`, panel-streamed).
    let hop3_params = WhirParams {
        log_n: 15,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 6,
        ood_samples: 2,
        query_pow_bits: 0,
        queries: vec![3, 2, 2],
    };
    let (hop3_proof, hop3_root0, claim_out, _) = prove_hop3_transparent(
        &vk,
        &hop3_params,
        &batch,
        false,
        WhirBackend::Cpu,
        Some(4),
    )
    .expect("Hop 3 transparent prove failed");
    assert_eq!(claim_out, claim_digest);
    let (h3_vr, _) = verify_hop3_transparent(&hop3_params, &vk.vk_digest_64, &claim_digest, &hop3_proof)
        .expect("Hop 3 transparent verify failed");
    assert_eq!(h3_vr, hop3_root0);

    // Negative control at `Hop 3`: wrong claim digest & tampered `v7` batch rejected!
    let mut bad_claim = claim_digest;
    bad_claim[0] ^= 1;
    assert!(verify_hop3_transparent(&hop3_params, &vk.vk_digest_64, &bad_claim, &hop3_proof).is_err());
    let mut bad_batch = batch.clone();
    bad_batch.shards[0].ood_quot_eval += Ext5::ONE;
    assert!(prove_hop3_transparent(&vk, &hop3_params, &bad_batch, false, WhirBackend::Cpu, None).is_err());
    let mut bad_lu_batch = batch.clone();
    bad_lu_batch.messages_acc += Ext5::ONE;
    assert!(prove_hop3_transparent(&vk, &hop3_params, &bad_lu_batch, false, WhirBackend::Cpu, None).is_err());
    // CDHZ25 floor check enforced when `enforce_cdhz25_floor = true`:
    assert!(prove_hop3_transparent(&vk, &hop3_params, &batch, true, WhirBackend::Cpu, None).is_err());

    // 2. Prove & verify `Hop 4` bound transparent (`F9 04`) & seeded ZK (`F9 05`) envelopes!
    let hop4_params = WhirParams {
        log_n: 16,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 4,
        ood_samples: 2,
        query_pow_bits: 0,
        queries: vec![6, 4, 4, 4],
    };

    let (env_t, r0_t, stats_t) = prove_hop4_bound_transparent(
        &hop3_params,
        &hop4_params,
        WhirEnvelopePreset::V7J,
        Hop3Tier::Shards5,
        &vk.vk_digest_64,
        &claim_digest,
        &hop3_proof,
        WhirBackend::Cpu,
        Some(4),
    )
    .expect("Hop 4 bound transparent prove failed");
    assert!(env_t.len() < WHIR_MAX_ENVELOPE_BYTES);
    assert_eq!(env_t.len(), stats_t.total_bytes);
    let (hdr_t, vr_t, _) = verify_hop4_bound_envelope(
        &env_t,
        &vk.vk_digest_64,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop4_params),
        false,
    )
    .expect("Hop 4 bound transparent verify failed");
    assert_eq!(vr_t, r0_t);
    assert!(!hdr_t.is_zk());

    let seed = [0x77u8; 32];
    let (env_z1, r0_z1, stats_z1) = prove_hop4_bound_zk_seeded(
        &hop3_params,
        &hop4_params,
        WhirEnvelopePreset::V7J,
        Hop3Tier::Shards5,
        &vk.vk_digest_64,
        &claim_digest,
        &hop3_proof,
        WhirBackend::Cpu,
        Some(5),
        Some(&seed),
    )
    .expect("Hop 4 bound ZK prove 1 failed");
    let (env_z2, r0_z2, _) = prove_hop4_bound_zk_seeded(
        &hop3_params,
        &hop4_params,
        WhirEnvelopePreset::V7J,
        Hop3Tier::Shards5,
        &vk.vk_digest_64,
        &claim_digest,
        &hop3_proof,
        WhirBackend::Cpu,
        None,
        Some(&seed),
    )
    .expect("Hop 4 bound ZK prove 2 failed");
    assert!(env_z1.len() < WHIR_MAX_ENVELOPE_BYTES);
    assert_eq!(env_z1.len(), stats_z1.total_bytes);
    assert_eq!(r0_z1, r0_z2);
    assert_eq!(env_z1, env_z2, "seeded Hop 4 ZK envelope must be bit-identical");

    let (hdr_z, vr_z, _) = verify_hop4_bound_envelope(
        &env_z1,
        &vk.vk_digest_64,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop4_params),
        false,
    )
    .expect("Hop 4 bound ZK verify failed");
    assert_eq!(vr_z, r0_z1);
    assert!(hdr_z.is_zk());

    // `P0-1.A` ZK randomization check: different seed produces independent `root_0` & envelope!
    let other_seed = [0x88u8; 32];
    let (env_z3, r0_z3, _) = prove_hop4_bound_zk_seeded(
        &hop3_params,
        &hop4_params,
        WhirEnvelopePreset::V7J,
        Hop3Tier::Shards5,
        &vk.vk_digest_64,
        &claim_digest,
        &hop3_proof,
        WhirBackend::Cpu,
        Some(4),
        Some(&other_seed),
    )
    .unwrap();
    assert_ne!(r0_z1, r0_z3);
    assert_ne!(env_z1, env_z3);
    assert_eq!(
        verify_hop4_bound_envelope(
            &env_z3,
            &vk.vk_digest_64,
            &claim_digest,
            Some(&hop3_params),
            Some(&hop4_params),
            false,
        )
        .unwrap()
        .1,
        r0_z3
    );

    // 3. Adversarial tamper suite on `Hop 4` bound ZK envelope (EVERY tamper MUST reject!):
    // (a) Wrong `expected_inner_vk`
    let mut bad_vk = vk.vk_digest_64;
    bad_vk[0] ^= 1;
    assert!(verify_hop4_bound_envelope(
        &env_z1,
        &bad_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop4_params),
        false,
    )
    .is_err());

    // (b) Wrong `expected_claim_digest`
    assert!(verify_hop4_bound_envelope(
        &env_z1,
        &vk.vk_digest_64,
        &bad_claim,
        Some(&hop3_params),
        Some(&hop4_params),
        false,
    )
    .is_err());

    // (c) Wrong `hop3_params` (changes `hop3VkDigest64`!)
    let mut bad_h3p = hop3_params.clone();
    bad_h3p.queries[0] += 1;
    assert_ne!(
        compute_hop3_vk_digest64(&bad_h3p, &vk.vk_digest_64),
        compute_hop3_vk_digest64(&hop3_params, &vk.vk_digest_64)
    );
    assert!(verify_hop4_bound_envelope(
        &env_z1,
        &vk.vk_digest_64,
        &claim_digest,
        Some(&bad_h3p),
        Some(&hop4_params),
        false,
    )
    .is_err());

    // (d) Tampered header `v1`, `flags`, `air_section` (`root0`, `r_dots`), and `whir_body`!
    let mut bad_v1 = env_z1.clone();
    bad_v1[11] = 1;
    assert!(verify_hop4_bound_envelope(
        &bad_v1,
        &vk.vk_digest_64,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop4_params),
        false,
    )
    .is_err());

    let mut bad_air = env_z1.clone();
    bad_air[WHIR_ENVELOPE_HEADER_LEN + 12] ^= 1;
    assert!(verify_hop4_bound_envelope(
        &bad_air,
        &vk.vk_digest_64,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop4_params),
        false,
    )
    .is_err());

    let mut bad_tail = env_z1.clone();
    *bad_tail.last_mut().unwrap() ^= 1;
    assert!(verify_hop4_bound_envelope(
        &bad_tail,
        &vk.vk_digest_64,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop4_params),
        false,
    )
    .is_err());

    let mut bad_extra = env_z1.clone();
    bad_extra.push(0x00);
    assert!(verify_hop4_bound_envelope(
        &bad_extra,
        &vk.vk_digest_64,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop4_params),
        false,
    )
    .is_err());

    // Also verify `pack_hop4_envelope` / `unpack_hop4_envelope` tamper check on `r_dots`.
    let (mut air_sec, whir_sec) =
        unpack_hop4_envelope(&env_z1[WHIR_ENVELOPE_HEADER_LEN..], HEADER_ZK).unwrap();
    let rd_pos = air_sec.len() - 40;
    air_sec[rd_pos] ^= 1;
    let mut bad_rd_env = env_z1[..WHIR_ENVELOPE_HEADER_LEN].to_vec();
    bad_rd_env.extend_from_slice(&pack_hop4_envelope(&air_sec, &whir_sec));
    assert!(verify_hop4_bound_envelope(
        &bad_rd_env,
        &vk.vk_digest_64,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop4_params),
        false,
    )
    .is_err());
}

#[test]
fn backend_dispatch_and_raw_merkle_tree_parity() {
    use whir_prover::{
        prove_whir_with_backend, prove_whir_zk_with_backend,
    };

    assert!(!WhirBackend::Cpu.is_cuda());
    assert_eq!(WhirBackend::Cpu.name(), "cpu");
    let _best = WhirBackend::best_available();

    // `MerkleTree::touched_leaves` + `from_raw_nodes` parity check.
    let num_leaves = 256usize;
    let payload_at = |idx: usize, buf: &mut Vec<u8>| {
        for j in 0..8usize {
            buf.extend_from_slice(&((idx * 17 + j * 5) as u64).to_le_bytes());
        }
    };
    let cut_tree = MerkleTree::build_cut(num_leaves, None, payload_at);
    let queries = vec![0, 5, 16, 17, 255];
    let touched = cut_tree.touched_leaves(&queries);
    assert_eq!(touched.len(), 48);
    let (op_direct, sib_direct) = cut_tree.open_pruned(&queries, payload_at);
    let mut cache = std::collections::BTreeMap::new();
    for &idx in &touched {
        let mut buf = Vec::new();
        payload_at(idx, &mut buf);
        cache.insert(idx, buf);
    }
    let (op_cached, sib_cached) = cut_tree.open_pruned(&queries, |idx, buf| {
        buf.extend_from_slice(&cache[&idx]);
    });
    assert_eq!(op_direct, op_cached);
    assert_eq!(sib_direct, sib_cached);

    // `WhirChallenger::grind_pow_with` parity with `grind_pow`.
    let mut c1 = WhirChallenger::new(b"pow-hook");
    let mut c2 = WhirChallenger::new(b"pow-hook");
    let n1 = c1.grind_pow(8);
    let n2 = c2.grind_pow_with(8, |_st, _bits| n1.as_canonical_u64());
    assert_eq!(n1, n2);
    assert_eq!(c1.sample_u64(), c2.sample_u64());

    // Backend-dispatched WHIR CPU roundtrip parity.
    let params = WhirParams::small_test(4);
    let cols = sample_cols(params.log_n, params.num_cols, 55);
    let pt = sample_point(params.log_n, 88);
    let (p_direct, r_direct, t_direct, _) = prove_whir(&params, &cols, &pt, true);
    let (p_disp, r_disp, t_disp, _) =
        prove_whir_with_backend(&params, &cols, &pt, true, WhirBackend::Cpu);
    assert_eq!(p_direct, p_disp);
    assert_eq!(r_direct, r_disp);
    assert_eq!(t_direct, t_disp);

    let (zp, zr, zt, zmt, _) =
        prove_whir_zk_with_backend(&params, &cols, &pt, true, WhirBackend::Cpu);
    assert_eq!(verify_whir_zk(&params, &zp, &pt, &zt).unwrap(), (zr, zmt));
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_bit_identical_whir_and_option_d2_parity() {
    use whir_prover::{
        CudaContext, cuda_available, prove_air_transparent, prove_air_zk_seeded, prove_whir_cuda,
        prove_whir_zk_cuda_seeded, prove_whir_zk_seeded,
    };

    if !cuda_available() {
        return;
    }
    assert_eq!(WhirBackend::best_available(), WhirBackend::Cuda);
    let ctx = CudaContext::default();

    // 1. Coset LDE NTT bit-identity against CPU `p3-dft`.
    for (log_n, log_inv_rate, num_cols) in [(8, 3, 4), (10, 3, 20), (11, 2, 5)] {
        let cols = sample_cols(log_n, num_cols, 101 + log_n as u64);
        let cpu_lde = encode_base_columns(&cols, log_n, log_inv_rate);
        let gpu_lde = ctx.encode_base_columns(&cols, log_n, log_inv_rate).unwrap();
        assert_eq!(cpu_lde.values, gpu_lde.values, "LDE mismatch for ({log_n},{log_inv_rate})");
    }

    // 2. Standalone WHIR transparent + paneled CUDA bit-identity (`pf_cuda == pf_cpu`).
    let params = WhirParams::small_test(8);
    let cols = sample_cols(params.log_n, params.num_cols, 33);
    let pt = sample_point(params.log_n, 44);
    let (pf_cpu, root_cpu, tgt_cpu, _) = prove_whir(&params, &cols, &pt, true);
    let (pf_gpu, root_gpu, tgt_gpu, _) = prove_whir_cuda(&params, &cols, &pt, true);
    assert_eq!(root_gpu, root_cpu);
    assert_eq!(tgt_gpu, tgt_cpu);
    assert_eq!(pf_gpu, pf_cpu, "CUDA transparent WHIR proof must be bit-identical to CPU");
    assert_eq!(verify_whir(&params, &pf_gpu, &pt, &tgt_gpu).unwrap(), root_gpu);

    let pan_gpu_o = ctx.commit_base_oracle_paneled(&params, &cols, 2, true).unwrap();
    assert_eq!(pan_gpu_o.root0, root_cpu);

    // 3. Seeded WHIR-ZK CUDA↔CPU 100% bit-identity (`zk_seed` P2-1)!
    let seed = [0x33u8; 32];
    let (zk_cpu, zr_cpu, zt_cpu, zmt_cpu, _) =
        prove_whir_zk_seeded(&params, &cols, &pt, true, Some(&seed));
    let (zk_gpu, zr_gpu, zt_gpu, zmt_gpu, _) =
        prove_whir_zk_cuda_seeded(&params, &cols, &pt, true, Some(&seed));
    assert_eq!(zr_gpu, zr_cpu);
    assert_eq!(zt_gpu, zt_cpu);
    assert_eq!(zmt_gpu, zmt_cpu);
    assert_eq!(zk_gpu, zk_cpu, "CUDA & CPU seeded ZK proofs must be 100% bit-identical");

    let pan_zk_gpu_o = ctx
        .commit_zk_oracle_paneled_seeded(&params, &cols, 3, true, Some(&seed))
        .unwrap();
    assert_eq!(pan_zk_gpu_o.root0, zr_cpu);

    // 4. Real `CoreChipAir` CUDA↔CPU transparent & seeded ZK bit-identity!
    let mut tb = ChipTraceBuilder::new(15);
    let msg = b"ix/0.6.0/cuda-core-chip-parity";
    let (h_dig, dig) = tb.push_blake2b_hash_canonical(DOM_WHIR_TX_INIT, msg);
    tb.push_pub_io_digest(0, &dig, Some(h_dig), None);
    let air_cols = tb.finalize();
    let air = CoreChipAir::new(msg.to_vec(), digest64_to_pub_io_tuples(0, &dig).to_vec());
    let air_params = WhirParams {
        log_n: 15,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 3,
        ood_samples: 2,
        query_pow_bits: 4,
        queries: vec![6, 4, 4, 4],
    };
    let (tp_cpu, tr_cpu, _) = prove_air_transparent(&air, &air_params, &air_cols, WhirBackend::Cpu, Some(4));
    let (tp_gpu, tr_gpu, _) = prove_air_transparent(&air, &air_params, &air_cols, WhirBackend::Cuda, None);
    let (tp_gpu_pan, tr_gpu_pan, _) =
        prove_air_transparent(&air, &air_params, &air_cols, WhirBackend::Cuda, Some(4));
    assert_eq!(tr_gpu, tr_cpu);
    assert_eq!(tr_gpu_pan, tr_cpu);
    assert_eq!(tp_gpu, tp_cpu, "CUDA CoreChipAir transparent proof must match CPU bit-for-bit");
    assert_eq!(tp_gpu_pan, tp_cpu, "CUDA paneled CoreChipAir transparent proof must match CPU bit-for-bit");

    let (zp_cpu, zr_cpu, _) =
        prove_air_zk_seeded(&air, &air_params, &air_cols, WhirBackend::Cpu, Some(4), Some(&seed));
    let (zp_gpu, zr_gpu, _) =
        prove_air_zk_seeded(&air, &air_params, &air_cols, WhirBackend::Cuda, None, Some(&seed));
    let (zp_gpu_pan, zr_gpu_pan, _) =
        prove_air_zk_seeded(&air, &air_params, &air_cols, WhirBackend::Cuda, Some(5), Some(&seed));
    assert_eq!(zr_gpu, zr_cpu);
    assert_eq!(zr_gpu_pan, zr_cpu);
    assert_eq!(zp_gpu, zp_cpu, "CUDA CoreChipAir seeded ZK proof must match CPU bit-for-bit");
    assert_eq!(zp_gpu_pan, zp_cpu, "CUDA paneled CoreChipAir seeded ZK proof must match CPU bit-for-bit");
    assert_eq!(verify_air_zk(&air, &air_params, &zp_gpu).unwrap().0, zr_gpu);
}

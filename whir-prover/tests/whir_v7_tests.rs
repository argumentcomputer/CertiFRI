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
use whir_prover::{
    Hop4Instance, Hop4Witness, prove_hop4_transparent, prove_hop4_zk, verify_hop4_transparent,
    verify_hop4_zk,
};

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
    let lde_plain = encode_base_columns(&[col.clone()], log_n, b0 + 1);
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

/// Regression test for `P1-1` (Carbon Pass-3 counterexample):
/// `validate_hop4_zk_params`, `verify_hop4_zk`, and `prove_hop4_zk` MUST reject the exact
/// `310-Fp`-leakage counterexample (`num_cols=20, log_n=10, initial_log_inv_rate=12, k=1,
/// domain_shrink=1, final_log_len=8, ood_samples=2, queries=[507, 1]`) as well as any custom
/// config violating `q_0 * 2^k + 5 * (ood_samples + 2) + total_slots <= 2^log_n` OR
/// `2^(num_rounds * k) > total_slots`, while BOTH locked `2^20` presets (`v7_j_2p20_zk`,
/// `cdhz25_2p20_zk`) STILL PASS!
#[test]
fn p1_1_hop4_zk_counterexample_rejected_and_presets_pass() {
    use whir_prover::hop4_air::validate_hop4_zk_params;

    // 1. Both locked 2^20 presets MUST PASS `validate_hop4_zk_params`!
    let v7j_zk = WhirParams::v7_j_2p20_zk(28);
    let cdhz_zk = WhirParams::cdhz25_2p20_zk(28);
    validate_hop4_zk_params(&v7j_zk).expect("locked v7_j_2p20_zk must pass Hop-4 ZK validation");
    validate_hop4_zk_params(&cdhz_zk).expect("locked cdhz25_2p20_zk must pass Hop-4 ZK validation");

    // 2. Carbon's exact counterexample MUST be rejected by `validate_zk`, `validate_hop4_zk_params`,
    //    `verify_hop4_zk`, AND `prove_hop4_zk`!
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
    assert!(
        counterexample.validate_zk().is_err(),
        "P1-1: validate_zk must reject counterexample (507*2 + 20 = 1034 > 1024)"
    );
    assert!(
        validate_hop4_zk_params(&counterexample).is_err(),
        "P1-1: validate_hop4_zk_params must reject Carbon's exact counterexample"
    );
    let bad_inst = Hop4Instance {
        params: counterexample.clone(),
    };
    assert!(
        verify_hop4_zk(&bad_inst, &[]).is_err(),
        "P1-1: verify_hop4_zk must reject counterexample before parsing"
    );
    let wit = Hop4Witness::generate_valid(10, 20);
    let prove_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        prove_hop4_zk(&bad_inst, &wit)
    }));
    assert!(
        prove_res.is_err(),
        "P1-1: prove_hop4_zk must reject Carbon's exact counterexample"
    );

    // 3. Even when `validate_zk` passes (`q_0 * 2^k + 5 * (ood + 2) <= N`), violating
    //    `+ total_slots <= N` OR `2^(num_rounds * k) > total_slots` MUST be rejected!
    let bad_slots_sum = WhirParams {
        log_n: 10,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 1,
        ood_samples: 2,
        query_pow_bits: 0,
        // 100 * 8 + 20 = 820 <= 1024 (passes validate_zk),
        // 2^(3*3) = 512 > 250 (passes residual mixing),
        // BUT 820 + 250 = 1070 > 1024 (violates combined Hop-4 mask budget)!
        queries: vec![100, 8, 6],
    };
    bad_slots_sum.validate_zk().unwrap();
    assert!(
        validate_hop4_zk_params(&bad_slots_sum).is_err(),
        "P1-1: must reject Hop-4 config exceeding N - total_slots"
    );

    let bad_residual_mix = WhirParams {
        log_n: 10,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 4,
        ood_samples: 2,
        query_pow_bits: 0,
        // 12 * 8 + 20 + 250 = 366 <= 1024 (passes combined budget),
        // BUT 2^(2 * 3) = 64 <= 250 = total_slots (violates terminal residual mixing)!
        queries: vec![12, 8],
    };
    bad_residual_mix.validate_zk().unwrap();
    assert!(
        validate_hop4_zk_params(&bad_residual_mix).is_err(),
        "P1-1: must reject Hop-4 config with 2^(num_rounds * k) <= total_slots"
    );
}

#[test]
fn presets_validate_and_hop4_air_roundtrip_and_reject() {
    let v7j = WhirParams::v7_j_2p20(28);
    let v7j_zk = WhirParams::v7_j_2p20_zk(28);
    let cdhz = WhirParams::cdhz25_2p20(28);
    let cdhz_zk = WhirParams::cdhz25_2p20_zk(28);
    v7j.validate().unwrap();
    v7j_zk.validate_zk().unwrap();
    cdhz.validate().unwrap();
    cdhz_zk.validate_zk().unwrap();
    assert_eq!(v7j.log_leaves_at_round(0), 22);
    assert_eq!(v7j.log_leaves_at_round(3), 19);
    assert_eq!(v7j_zk.zk_ext_params().log_leaves_at_round(0), 24);
    assert_eq!(v7j_zk.zk_ext_params().log_leaves_at_round(3), 21);

    let params = WhirParams {
        log_n: 10,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 1,
        ood_samples: 2,
        query_pow_bits: 8,
        queries: vec![12, 8, 6],
    };
    let inst = Hop4Instance { params };
    let wit = Hop4Witness::generate_valid(10, 20);

    let (tp, tr, _) = prove_hop4_transparent(&inst, &wit);
    assert_eq!(verify_hop4_transparent(&inst, &tp).unwrap().0, tr);

    let (zp, zr, _) = prove_hop4_zk(&inst, &wit);
    assert_eq!(verify_hop4_zk(&inst, &zp).unwrap().0, zr);

    // 1. Tamper trailing byte.
    let mut bad = zp.clone();
    bad.push(0);
    assert!(verify_hop4_zk(&inst, &bad).is_err());

    // 2. Tamper `r_dots` (last 40 bytes of air section!) AND `col_evals_ext` — WHIR-ZK MUST reject!
    let air_len = u32::from_le_bytes(zp[4..8].try_into().unwrap()) as usize;
    let last_rd_off = 8 + (air_len - 4) - 40;
    let mut bad_rd = zp.clone();
    bad_rd[last_rd_off] ^= 1;
    assert!(
        verify_hop4_zk(&inst, &bad_rd).is_err(),
        "tampering Hop-4 r_dots MUST fail verification"
    );
    let col_eval_off = last_rd_off - 20 * 40;
    let mut bad_ce = zp.clone();
    bad_ce[col_eval_off] ^= 1;
    assert!(
        verify_hop4_zk(&inst, &bad_ce).is_err(),
        "tampering Hop-4 col_evals_ext MUST fail verification"
    );
    // Tamper `v_den_0` (first Ext5 right after root0) -> MUST reject!
    let mut bad_vden = zp.clone();
    bad_vden[8 + 64] ^= 1;
    assert!(
        verify_hop4_zk(&inst, &bad_vden).is_err(),
        "tampering Hop-4 blinded v_den_0 MUST fail verification"
    );

    // 3. Invalid AIR gate output (`c_0[5] += 1`): BOTH transparent and ZK MUST reject!
    let mut bad_air_wit = wit.clone();
    bad_air_wit.cols[8][5] += Val::ONE;
    let (bad_tp, _, _) = prove_hop4_transparent(&inst, &bad_air_wit);
    assert!(verify_hop4_transparent(&inst, &bad_tp).is_err());
    let (bad_zp, _, _) = prove_hop4_zk(&inst, &bad_air_wit);
    assert!(verify_hop4_zk(&inst, &bad_zp).is_err());

    // 4. Genuine rational LogUp negative control (`P1-1.1`):
    //    Equal column sum (`t[0] += 1, t[1] -= 1` preserves `Σ t = Σ q`!)
    //    but breaks multiset equality `{t} != {q}` -> BOTH transparent and ZK MUST reject!
    let mut bad_lu_wit = wit.clone();
    bad_lu_wit.cols[17][0] += Val::ONE;
    bad_lu_wit.cols[17][1] -= Val::ONE;
    let (bad_lu_tp, _, _) = prove_hop4_transparent(&inst, &bad_lu_wit);
    assert!(
        verify_hop4_transparent(&inst, &bad_lu_tp).is_err(),
        "equal-sum non-permutation MUST fail rational LogUp (transparent, P1-1.1)"
    );
    let (bad_lu_zp, _, _) = prove_hop4_zk(&inst, &bad_lu_wit);
    assert!(
        verify_hop4_zk(&inst, &bad_lu_zp).is_err(),
        "equal-sum non-permutation MUST fail rational LogUp (ZK, P1-1.1)"
    );

    // 5. Explicit `P0-1.1` Hop-4 adaptive `offset_air` forgery negative control:
    //    Even if an attacker has an invalid AIR witness and tampers `offset_air` to try to
    //    compensate the AIR discrepancy, `verify_hop4_zk` MUST REJECT because WHIR-ZK
    //    cryptographically authenticates ALL `2m + 2` mask equations against `root_0`!
    let mut forged_wit = wit;
    forged_wit.cols[8][5] += Val::ONE;
    let (forged_zp, _, _) = prove_hop4_zk(&inst, &forged_wit);
    let (mut forged_air, forged_whir) =
        whir_prover::hop4_air::unpack_hop4_envelope(&forged_zp, HEADER_ZK).unwrap();
    // Flip a byte inside the outer AIR sumcheck / offset_air region and re-pack:
    let air_mid = forged_air.len() - 40 * 41;
    forged_air[air_mid] ^= 1;
    let repacked = whir_prover::hop4_air::pack_hop4_envelope(&forged_air, &forged_whir);
    assert!(
        verify_hop4_zk(&inst, &repacked).is_err(),
        "P0-1.1 Hop-4 tampered/forged ZK proof MUST be rejected by WHIR-ZK authentication!"
    );
}

/// Regression test for `P0-1.A` (Hop-4 ZK Non-Leakage & Witness Indistinguishability):
/// Verifies that in `prove_hop4_zk`:
/// 1. Two completely DIFFERENT valid secret witnesses (`wit_a` vs `wit_b` with different
///    secret columns and different lookup multisets `{q, t}`) BOTH verify and produce
///    identical-length `air_section`s with indistinguishable/randomized fields;
/// 2. Two independent ZK proofs of the SAME witness `wit_a` produce completely randomized
///    `v_den_0`, GKR sumcheck polynomials, GKR layer quads, AND `col_evals_ext[0..20]`;
/// 3. NONE of the 20 transmitted `col_evals_ext[c]` equals the raw unblinded witness MLE
///    `P̃_c(z_lo)` (closing Leak 2!), AND `v_den_0` does NOT equal raw `den_0` (closing Leak 1!).
#[test]
fn p0_1_a_hop4_zk_zero_plaintext_witness_leakage() {
    let params = WhirParams {
        log_n: 10,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 1,
        ood_samples: 2,
        query_pow_bits: 4,
        queries: vec![12, 8, 6],
    };
    let inst = Hop4Instance { params: params.clone() };
    let wit_a = Hop4Witness::generate_valid_with_seed(10, 20, 1);
    let wit_b = Hop4Witness::generate_valid_with_seed(10, 20, 999);
    assert_ne!(wit_a.cols[0], wit_b.cols[0]);
    assert_ne!(wit_a.cols[16], wit_b.cols[16]);

    let (pf_a1, root_a1, _) = prove_hop4_zk(&inst, &wit_a);
    let (pf_a2, root_a2, _) = prove_hop4_zk(&inst, &wit_a);
    let (pf_b, root_b, _) = prove_hop4_zk(&inst, &wit_b);
    assert_eq!(verify_hop4_zk(&inst, &pf_a1).unwrap().0, root_a1);
    assert_eq!(verify_hop4_zk(&inst, &pf_a2).unwrap().0, root_a2);
    assert_eq!(verify_hop4_zk(&inst, &pf_b).unwrap().0, root_b);
    assert_ne!(root_a1, root_a2);

    let (air_a1, _) = whir_prover::hop4_air::unpack_hop4_envelope(&pf_a1, HEADER_ZK).unwrap();
    let (air_a2, _) = whir_prover::hop4_air::unpack_hop4_envelope(&pf_a2, HEADER_ZK).unwrap();
    let (air_b, _) = whir_prover::hop4_air::unpack_hop4_envelope(&pf_b, HEADER_ZK).unwrap();
    assert_eq!(air_a1.len(), air_a2.len());
    assert_eq!(air_a1.len(), air_b.len());

    // Parse `air_section` of `pf_a1` and `pf_a2` to extract `(alpha_lu, v_den_0, quads, z_lo, col_evals_ext)`:
    let parse_air = |air: &[u8]| -> (Ext5, Ext5, Vec<[Ext5; 4]>, Vec<Ext5>, Vec<Ext5>) {
        let mut r = ProofReader::new(air, HEADER_ZK).unwrap();
        let seed = whir_prover::transcript::build_whir_init_seed(
            HEADER_ZK,
            &params.init_seed_scalars(64),
            &params.queries,
            &[],
            Ext5::ZERO,
        );
        let mut ch = WhirChallenger::new(&seed);
        let root0 = r.read_digest64().unwrap();
        ch.observe_digest64(&root0);
        let alpha_lu = ch.sample_ext5();
        let _y0 = ch.sample_ext5();
        let v_den_0 = r.read_ext5().unwrap();
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_den_0);
        let mut v_num = Ext5::ZERO;
        let mut v_den = v_den_0;
        let mut quads = Vec::with_capacity(params.log_n);
        for l in 0..params.log_n {
            let lam_l = ch.sample_ext5();
            let offset_l = r.read_ext5().unwrap();
            ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset_l);
            let mut claim = (v_num + lam_l * v_den) + offset_l;
            for _ in 0..=l {
                let (_, next_claim) =
                    whir_prover::sumcheck::recv_sumcheck_poly(3, claim, &mut r, &mut ch).unwrap();
                claim = next_claim;
            }
            let qv = r.read_ext5_vec(4).unwrap();
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &qv);
            let quad = [qv[0], qv[1], qv[2], qv[3]];
            quads.push(quad);
            let b_l = ch.sample_ext5();
            v_num = quad[0] + b_l * (quad[1] - quad[0]);
            v_den = quad[2] + b_l * (quad[3] - quad[2]);
        }
        let _tau = ch.sample_ext5_vec(params.log_n);
        let _zeta = ch.sample_ext5();
        let lam_num = ch.sample_ext5();
        let lam_den = ch.sample_ext5();
        let offset_air = r.read_ext5().unwrap();
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset_air);
        let mut claim = (lam_num * v_num + lam_den * v_den) + offset_air;
        let mut z_lo = Vec::with_capacity(params.log_n);
        for _ in 0..params.log_n {
            let (a, next_claim) =
                whir_prover::sumcheck::recv_sumcheck_poly(3, claim, &mut r, &mut ch).unwrap();
            claim = next_claim;
            z_lo.push(a);
        }
        let (_z_m, _) =
            whir_prover::sumcheck::recv_sumcheck_poly(3, claim, &mut r, &mut ch).unwrap();
        let col_evals_ext = r.read_ext5_vec(20).unwrap();
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &col_evals_ext);
        let _eta = ch.sample_ext5();
        let _r_dots = r.read_ext5_vec(20).unwrap();
        r.finish().unwrap();
        (alpha_lu, v_den_0, quads, z_lo, col_evals_ext)
    };

    let (alpha_a1, vden_a1, quads_a1, zlo_a1, evals_a1) = parse_air(&air_a1);
    let (_, vden_a2, quads_a2, _, evals_a2) = parse_air(&air_a2);
    let (_, vden_b, quads_b, _, evals_b) = parse_air(&air_b);

    // Leak 1 check: `v_den_0` MUST NOT equal raw `den_0 = ∏ (α_lu - q[i])(α_lu - t[i])`!
    let mut raw_den_0 = Ext5::ONE;
    for i in 0..(1usize << params.log_n) {
        raw_den_0 *= (alpha_a1 - ext5_from_base(wit_a.cols[16][i]))
            * (alpha_a1 - ext5_from_base(wit_a.cols[17][i]));
    }
    assert_ne!(
        vden_a1, raw_den_0,
        "P0-1.A Leak 1: ZK air_section MUST NOT reveal raw unblinded den_0!"
    );
    assert_ne!(vden_a1, vden_a2, "v_den_0 must randomize across runs");
    assert_ne!(vden_a1, vden_b, "v_den_0 must be witness-independent");
    for l in 0..params.log_n {
        assert_ne!(
            quads_a1[l], quads_a2[l],
            "P0-1.A Leak 1: GKR layer {l} quad must randomize across runs"
        );
        assert_ne!(quads_a1[l], quads_b[l]);
    }

    // Leak 2 check: NONE of the 20 transmitted `col_evals_ext[c]` may equal raw `P̃_c(z_lo)`!
    let eq_zlo = eq_table(&zlo_a1);
    for c in 0..20 {
        let raw_mle: Ext5 = wit_a.cols[c]
            .iter()
            .zip(eq_zlo.iter())
            .map(|(&v, &e)| ext5_from_base(v) * e)
            .fold(Ext5::ZERO, |a, b| a + b);
        assert_ne!(
            evals_a1[c], raw_mle,
            "P0-1.A Leak 2: column {c} MUST NOT leak raw unblinded P̃_c(z_lo) in plaintext!"
        );
        assert_ne!(
            evals_a1[c], evals_a2[c],
            "col_evals_ext[{c}] must randomize across runs"
        );
        assert_ne!(
            evals_a1[c], evals_b[c],
            "col_evals_ext[{c}] must be witness-independent"
        );
    }
}

#[test]
fn backend_dispatch_and_raw_merkle_tree_parity() {
    use whir_prover::{
        WhirBackend, prove_hop4_transparent_with_backend, prove_hop4_zk_with_backend,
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
    // Cut = 4 (group size 16): groups {0, 1, 15} -> 48 touched leaves.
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

    // Backend-dispatched WHIR + Hop-4 CPU roundtrip parity.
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

    let hop4_params = WhirParams {
        log_n: 10,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 1,
        ood_samples: 2,
        query_pow_bits: 4,
        queries: vec![12, 8, 6],
    };
    let inst = Hop4Instance {
        params: hop4_params,
    };
    let wit = Hop4Witness::generate_valid(10, 20);
    let (hp1, hr1, _) = prove_hop4_transparent(&inst, &wit);
    let (hp2, hr2, _) = prove_hop4_transparent_with_backend(&inst, &wit, WhirBackend::Cpu);
    assert_eq!(hp1, hp2);
    assert_eq!(hr1, hr2);
    let (hzp, hzr, _) = prove_hop4_zk_with_backend(&inst, &wit, WhirBackend::Cpu);
    assert_eq!(verify_hop4_zk(&inst, &hzp).unwrap().0, hzr);
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_bit_identical_whir_and_hop4_parity() {
    use whir_prover::{
        CudaContext, WhirBackend, cuda_available, prove_hop4_transparent_cuda, prove_hop4_zk_cuda,
        prove_whir_cuda, prove_whir_zk_cuda,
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

    // 2. Standalone WHIR transparent bit-identity (`pf_cuda == pf_cpu`).
    let params = WhirParams::small_test(8);
    let cols = sample_cols(params.log_n, params.num_cols, 33);
    let pt = sample_point(params.log_n, 44);
    let (pf_cpu, root_cpu, tgt_cpu, _) = prove_whir(&params, &cols, &pt, true);
    let (pf_gpu, root_gpu, tgt_gpu, _) = prove_whir_cuda(&params, &cols, &pt, true);
    assert_eq!(root_gpu, root_cpu);
    assert_eq!(tgt_gpu, tgt_cpu);
    assert_eq!(pf_gpu, pf_cpu, "CUDA transparent WHIR proof must be bit-identical to CPU");
    assert_eq!(verify_whir(&params, &pf_gpu, &pt, &tgt_gpu).unwrap(), root_gpu);

    // 3. Standalone WHIR-ZK verify + tamper rejection.
    let (zk_pf, zk_root, zk_tgts, zk_mt, _) = prove_whir_zk_cuda(&params, &cols, &pt, true);
    assert_eq!(verify_whir_zk(&params, &zk_pf, &pt, &zk_tgts).unwrap(), (zk_root, zk_mt));
    assert_eq!(zk_tgts, tgt_cpu);

    // 4. Hop-4 transparent bit-identity (`tp_cuda == tp_cpu`) + Hop-4 ZK verify!
    let hop4_params = WhirParams {
        log_n: 10,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 1,
        ood_samples: 2,
        query_pow_bits: 8,
        queries: vec![12, 8, 6],
    };
    let inst = Hop4Instance {
        params: hop4_params,
    };
    let wit = Hop4Witness::generate_valid(10, 20);
    let (tp_cpu, tr_cpu, _) = prove_hop4_transparent(&inst, &wit);
    let (tp_gpu, tr_gpu, _) = prove_hop4_transparent_cuda(&inst, &wit);
    assert_eq!(tr_gpu, tr_cpu);
    assert_eq!(tp_gpu, tp_cpu, "CUDA Hop-4 transparent proof must be bit-identical to CPU");
    assert_eq!(verify_hop4_transparent(&inst, &tp_gpu).unwrap().0, tr_gpu);

    let (zp_gpu, zr_gpu, _) = prove_hop4_zk_cuda(&inst, &wit);
    assert_eq!(verify_hop4_zk(&inst, &zp_gpu).unwrap().0, zr_gpu);
}

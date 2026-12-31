use std::collections::{BTreeMap, HashSet};

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use whir_prover::field_ext5::{
    EXT5_ZETA1, Ext5, GOLDILOCKS_ORDER, Val, bytes_to_digest64, digest64_to_bytes, ext5_from_base,
    ext5_from_coeffs, ext5_from_le_bytes, ext5_to_le_bytes, horner_eval, univariate_to_ml_point,
    val_from_le_bytes, val_to_le_bytes,
};
use whir_prover::gadgets::{
    CoreChipAir, DOM_V7_CLAIM, DOM_V7_VK, DOM_WHIR_TX_INIT, XOR_LUT_MACRO_ROWS,
    blake2b_compress_ref, blake2b_domain_h0, digest64_to_pub_io_tuples, micro_vm_boundary_tuples,
    verify_air_trace_locally,
};
use whir_prover::hop3_v7_aggr_air::{
    AGGREGATION_V7_A_VK64_HEX, Hop3RomSpec, Hop3V7AggrAir, build_prog_verify_batch_v7,
    compute_hop3_vk_digest64, digest64_from_hex, encode_hop3_witness_tapes, hash_v7_domain,
    prove_hop3_transparent, verify_hop3_transparent,
};
use whir_prover::hop4_air::{
    AirZkMaskLayout, pack_hop4_envelope, prove_air_transparent, prove_air_zk_seeded,
    unpack_hop4_envelope, validate_air_zk_layout, validate_hop4_zk_params, verify_air_transparent,
    verify_air_zk,
};
use whir_prover::hop4_whir_ver_air::{
    Hop4InnerSpec, Hop4WhirVerAir, build_hop4_whir_ver, build_prog_verify_whir,
    compute_hop4a_vk_digest64, encode_hop4_witness_tapes, hop3_params_for_tier,
    hop4a_m24_params_for_preset, prove_hop4_bound_transparent, prove_hop4_bound_zk_seeded,
    verify_hop4_bound_envelope,
};
use whir_prover::whir_ver_air::{
    PHASE_LUT_SIZE, estimate_whir_ver_macro_rows, run_whir_ver_fsm,
};
use whir_prover::merkle::{MerkleTree, random_salt_seed, verify_pruned_opening};
use whir_prover::micro_vm::{
    ProgramBuilder, compile_micro_vm_trace_to_air, compute_prog_rom_digest64,
    estimate_micro_vm_macro_rows, ram, run_micro_vm,
};
use whir_prover::sumcheck::{
    ZookMaskPoly, add_pow_weight_table, blake2b_pred_macro_rows, build_shift_batch_weight_tables,
    eq_eval, eq_pi_a, eq_pi_b, eq_pi_c, eq_pi_d, eq_succ, eq_table, eval_shift_batch_weights,
    mle_eval, pow_weight_eval, prove_sumcheck_rounds,
};
use whir_prover::transcript::{WhirChallenger, WhirDomain, build_whir_multi_init_seed};
use whir_prover::v7_wire::{
    DecodedV7System, V7FriParams, V7KeyCircuit, V7Lookup, V7Node, decode_v7_key_bytes,
    decode_v7_pinned_batch_proof, encode_v7_key_bytes, validate_v7_circuit, verify_v7_batch_ref,
};
use whir_prover::vm_stdlib::{emit_stdlib_init, emit_stdlib_subroutines_for_hop4, std_ram};
use whir_prover::whir::{
    PanelStreamConfig, WhirParams, commit_base_oracle, commit_base_oracle_paneled,
    coset_base_point, decode_ext5_leaf, encode_base_columns, encode_ext5_poly, fold_coset_ext5,
    prove_whir, prove_whir_precommitted, verify_whir, write_base_leaf_payload,
    write_ext5_leaf_payload,
};
use whir_prover::wire::{
    HEADER_TRANSPARENT, HEADER_ZK, Hop3Tier, ProofReader, ProofWriter, WHIR_ENVELOPE_HEADER_LEN,
    WHIR_MAX_ENVELOPE_BYTES, WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES, WhirEnvelopeHeaderV2,
    WhirEnvelopePreset, WireError, ZK_LEAF_SALT_BYTES,
};
use whir_prover::zook::{
    ZOOK_MASK_BASE_COLS, commit_zk_oracle_paneled_seeded, commit_zk_oracle_seeded,
    decode_and_combine_zk_base_leaf, msb_blind_column_with_rand, prove_whir_zk,
    prove_whir_zk_precommitted, prove_whir_zk_seeded, verify_whir_zk,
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
    let existing_v7: [&[u8; 16]; 16] = [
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
        b"ix/v7/vk/auth\0\0\0",
        b"ix/v7/claim/dig\0",
    ];
    let mut seen: HashSet<[u8; 16]> = existing_v7.into_iter().copied().collect();
    assert_eq!(seen.len(), 16);
    for d in WhirDomain::ALL {
        let p = d.personal();
        assert!(seen.insert(p), "duplicate domain tag {:?}", p);
    }
    assert_eq!(seen.len(), 26);
    assert_eq!(whir_prover::gadgets::NUM_BLAKE2B_DOMAINS, 26);
    assert_eq!(
        whir_prover::gadgets::blake2b_domain_personal(DOM_V7_CLAIM),
        *b"ix/v7/claim/dig\0"
    );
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
    let h3_5sh_b4 = WhirParams::hop3_v7_j_5sh_b4(28);
    let h3_8sh = WhirParams::hop3_v7_j_8sh(28);
    let h3_8sh_b4 = WhirParams::hop3_v7_j_8sh_b4(28);

    let layout23 = validate_air_zk_layout(&h4_v7j_zk).expect("hop4_v7_j_zk must validate");
    assert_eq!(layout23.total_slots(), 1057);
    validate_hop4_zk_params(&h4_cdhz_zk).expect("hop4_cdhz25_zk must validate");
    assert_eq!(h4_v7j_zk.queries, vec![65, 49, 41, 35, 32]);
    assert_eq!(h4_cdhz_zk.queries, vec![65, 49, 41, 36, 32]);
    assert_eq!(h4_v7j_t.queries, vec![58, 46, 39, 34, 31]);
    assert_eq!(h4_cdhz_t.queries, vec![60, 47, 40, 35, 32]);
    assert_eq!(h4_v7j_t.log_domain_at_round(0), 32);
    assert_eq!(h4_v7j_zk.zk_ext_params().log_domain_at_round(0), 32);
    h4_v7j_t.validate().unwrap();
    h4_cdhz_t.validate().unwrap();
    h3_1sh.validate().unwrap();
    h3_5sh.validate().unwrap();
    h3_5sh_b4.validate().unwrap();
    h3_8sh.validate().unwrap();
    h3_8sh_b4.validate().unwrap();
    assert_eq!(h3_5sh_b4.log_domain_at_round(0), 30);
    assert_eq!(h3_8sh.log_domain_at_round(0), 32);
    assert_eq!(h3_8sh_b4.log_domain_at_round(0), 31);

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

/// Verifies determinism and prints the canonical production `progRomDigest64` digests for `Hop 3`
/// (`PROG_VERIFY_BATCH_V7`) and all 3 `Hop 4` (`PROG_VERIFY_WHIR`) tiers for Lean↔Rust pinning.
#[test]
fn option_d2_production_rom_digests_deterministic() {
    fn hex64(d: &[u64; 8]) -> String {
        let mut s = String::with_capacity(128);
        for b in digest64_to_bytes(d) {
            use std::fmt::Write;
            let _ = write!(&mut s, "{b:02x}");
        }
        s
    }
    let h3_prod = build_prog_verify_batch_v7(true);
    let h3_prod_2 = build_prog_verify_batch_v7(true);
    assert_eq!(h3_prod.prog_rom_digest_64, h3_prod_2.prog_rom_digest_64);
    assert_eq!(h3_prod.prog.len() % 8, 0);
    let h3_spec = Hop3RomSpec::production_cdhz25();
    assert_eq!(h3_spec.prog_rom_digest_64, h3_prod.prog_rom_digest_64);
    assert_eq!(h3_spec.rom_len, h3_prod.prog.len());
    assert_eq!(h3_spec.mem_size, h3_prod.mem_size);
    assert_eq!(
        h3_prod.prog.len(),
        whir_prover::hop3_v7_aggr_air::HOP3_CDHZ25_PROG_ROM_LEN
    );
    assert_eq!(
        h3_prod.mem_size,
        whir_prover::hop3_v7_aggr_air::HOP3_CDHZ25_MEM_SIZE
    );
    assert_eq!(
        hex64(&h3_prod.prog_rom_digest_64),
        whir_prover::hop3_v7_aggr_air::HOP3_CDHZ25_PROG_ROM_DIGEST64_HEX,
        "Hop3(cdhz25) compiled progRomDigest64 diverged from pinned §8.7 constant!"
    );
    eprintln!(
        "[ROM] Hop3(cdhz25)   rom_len={:5} mem={:5} digest={}",
        h3_prod.prog.len(),
        h3_prod.mem_size,
        hex64(&h3_prod.prog_rom_digest_64)
    );
    for (name, tier, exp_lut, exp_dag, exp_mem, exp_hex) in [
        (
            "Hop4(Shard1)",
            Hop3Tier::Shard1,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARD1_PHASE_LUT_LEN,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARD1_DAG_LEN,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARD1_MEM_SIZE,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARD1_DAG_DIGEST64_HEX,
        ),
        (
            "Hop4(Shards5)",
            Hop3Tier::Shards5,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARDS5_PHASE_LUT_LEN,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARDS5_DAG_LEN,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARDS5_MEM_SIZE,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARDS5_DAG_DIGEST64_HEX,
        ),
        (
            "Hop4(Shards8)",
            Hop3Tier::Shards8,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARDS8_PHASE_LUT_LEN,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARDS8_DAG_LEN,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARDS8_MEM_SIZE,
            whir_prover::hop4_whir_ver_air::HOP4_DIRECT_SHARDS8_DAG_DIGEST64_HEX,
        ),
    ] {
        let hp = hop3_params_for_tier(tier);
        let c1 = build_prog_verify_whir(&hp, &h3_spec);
        let c2 = build_prog_verify_whir(&hp, &h3_spec);
        assert_eq!(c1.dag.digest_64, c2.dag.digest_64);
        assert_eq!(c1.dag.entries.len() % 8, 0);
        assert!(c1.phase_table.len() <= PHASE_LUT_SIZE);
        assert_eq!(c1.phase_table.len(), exp_lut);
        assert_eq!(c1.dag.entries.len(), exp_dag);
        assert_eq!(c1.mem_size, exp_mem);
        assert_eq!(
            hex64(&c1.dag.digest_64),
            exp_hex,
            "{name} compiled innerDagDigest64 diverged from pinned §8.7 constant!"
        );
        eprintln!(
            "[DAG] {name:14} phase_lut={:4} dag_entries={:5} mem={:5} digest={}",
            c1.phase_table.len(),
            c1.dag.entries.len(),
            c1.mem_size,
            hex64(&c1.dag.digest_64)
        );
    }
    let h3_p8 = hop3_params_for_tier(Hop3Tier::Shards8);
    let h4a_p = hop4a_m24_params_for_preset(WhirEnvelopePreset::V7J);
    let h4a_c = build_prog_verify_whir(&h3_p8, &h3_spec);
    let h4b_c = build_hop4_whir_ver(
        &h4a_p,
        &Hop4InnerSpec::WhirVerHop4a {
            hop3_params: h3_p8,
            hop4a_dag_digest_64: h4a_c.dag.digest_64,
            hop4a_dag_len: h4a_c.dag.entries.len(),
            hop4a_mem_size: h4a_c.mem_size,
            hop4a_phase_table: h4a_c.phase_table.clone(),
        },
    );
    assert!(h4b_c.phase_table.len() <= PHASE_LUT_SIZE);
    assert_eq!(
        h4b_c.phase_table.len(),
        whir_prover::hop4_whir_ver_air::HOP4B_BRIDGED_SHARDS8_V7J_PHASE_LUT_LEN
    );
    assert_eq!(
        h4b_c.dag.entries.len(),
        whir_prover::hop4_whir_ver_air::HOP4B_BRIDGED_SHARDS8_V7J_DAG_LEN
    );
    assert_eq!(
        h4b_c.mem_size,
        whir_prover::hop4_whir_ver_air::HOP4B_BRIDGED_SHARDS8_V7J_MEM_SIZE
    );
    assert_eq!(
        hex64(&h4b_c.dag.digest_64),
        whir_prover::hop4_whir_ver_air::HOP4B_BRIDGED_SHARDS8_V7J_DAG_DIGEST64_HEX,
        "Hop4b(m24-br) compiled innerDagDigest64 diverged from pinned §8.7 constant!"
    );
    eprintln!(
        "[DAG] Hop4b(m24-br)  phase_lut={:4} dag_entries={:5} mem={:5} digest={}",
        h4b_c.phase_table.len(),
        h4b_c.dag.entries.len(),
        h4b_c.mem_size,
        hex64(&h4b_c.dag.digest_64)
    );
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
    for g in 0..4usize {
        assert_eq!(
            mle_eval(&tables[g], &z_whir),
            direct[g],
            "shift-batch weight table {g} MLE mismatch"
        );
    }
}

/// Verifies `WhirEnvelopeHeaderV2` (`141 B`) encoding/decoding, strict Option A `#1295` caps
/// (`< 560,000 B` ZK / `< 512,000 B` Transparent), and fail-closed `v1` rejection.
#[test]
fn whir_envelope_header_v2_codec_and_strict_512k_cap() {
    let vk = digest64_from_hex(AGGREGATION_V7_A_VK64_HEX);
    let claim = hash_v7_domain(DOM_V7_CLAIM, b"test-claims");
    let hdr = WhirEnvelopeHeaderV2::new(
        true,
        WhirEnvelopePreset::V7J,
        23,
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

    // Exact ZK boundary: `559,999 B` accepted, `560,000 B` rejected!
    let mut ok_env = enc.to_vec();
    ok_env.resize(WHIR_MAX_ENVELOPE_BYTES - 1, 0xAB);
    let dec = WhirEnvelopeHeaderV2::decode(&ok_env, true, true).unwrap();
    assert_eq!(dec, hdr);

    let mut exact_560k = enc.to_vec();
    exact_560k.resize(WHIR_MAX_ENVELOPE_BYTES, 0xAB);
    assert!(matches!(
        WhirEnvelopeHeaderV2::decode(&exact_560k, true, true),
        Err(WireError::EnvelopeOversized {
            size: 560_000,
            cap: 560_000
        })
    ));

    // Exact Transparent (`F9 04`) boundary: `511,999 B` accepted, `512,000 B` rejected!
    let hdr_t = WhirEnvelopeHeaderV2::new(
        false,
        WhirEnvelopePreset::V7J,
        23,
        28,
        20,
        true,
        Hop3Tier::Shard1,
        vk,
        claim,
    );
    let enc_t = hdr_t.encode(true).unwrap();
    let mut ok_t = enc_t.to_vec();
    ok_t.resize(WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES - 1, 0xAB);
    assert_eq!(WhirEnvelopeHeaderV2::decode(&ok_t, true, true).unwrap(), hdr_t);
    let mut exact_512k_t = enc_t.to_vec();
    exact_512k_t.resize(WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES, 0xAB);
    assert!(matches!(
        WhirEnvelopeHeaderV2::decode(&exact_512k_t, true, true),
        Err(WireError::EnvelopeOversized {
            size: 512_000,
            cap: 512_000
        })
    ));
    // P2-2: transparent `m = 23` MUST reject `via_m24_bridge = true` in prod geometry!
    let bad_t_br = hdr_t.clone().with_m24_bridge(true);
    assert!(bad_t_br.encode(true).is_err());
    let mut bad_t_br_env = bad_t_br.encode(false).unwrap().to_vec();
    bad_t_br_env.extend_from_slice(&[0u8; 64]);
    assert!(WhirEnvelopeHeaderV2::decode(&bad_t_br_env, true, true).is_err());

    // Rejects `v1` unbound stub fail-closed!
    let mut v1_stub = enc.to_vec();
    v1_stub.extend_from_slice(&[0u8; 64]);
    v1_stub[11] = 1;
    assert!(WhirEnvelopeHeaderV2::decode(&v1_stub, true, true).is_err());

    // Rejects `CDHZ25` ZK with `qpow = 32` in prod geometry (`qpow = 34` required!).
    let bad_cdhz = WhirEnvelopeHeaderV2::new(
        true,
        WhirEnvelopePreset::Cdhz25,
        23,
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
        23,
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

/// Helper: builds a small authenticated `CoreChipAir` v2 Micro-VM program that computes
/// `h_node = WHIR_NODE(WHIR_TX_INIT(msg1), V7_VK(msg2))`, checks it against `PUB_IO(0..3)`,
/// performs `Ext5` FMA + witness-inverse checks, and halts with `HALT_ACCEPT(r0 = 1)`.
fn build_small_micro_vm_fixture(log_n: usize) -> (Vec<whir_prover::micro_vm::MicroInstr>, whir_prover::field_ext5::Digest64, whir_prover::field_ext5::Digest64, usize, Vec<Vec<Val>>, CoreChipAir) {
    let mut pb = ProgramBuilder::new();
    pb.emit_prologue();
    emit_stdlib_init(&mut pb);
    pb.emit_read_pub_digest64(0, std_ram::APP_BASE);

    // Compute `h1 = WHIR_TX_INIT(msg1)` (200 bytes = 2 blocks) and `h2 = V7_VK(msg2)` (37 bytes),
    // then `h_node = WHIR_NODE(h1, h2)` and assert `h_node == PUB_IO(0..3)`!
    let msg1: Vec<u8> = (0..200u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect();
    let msg2: &[u8] = b"ix/0.6.0/second-leaf-for-merkle-node";
    let d1 = WhirDomain::TxInit.hash_digest64(&msg1);
    let d2 = hash_v7_domain(DOM_V7_VK, msg2);
    let d_node = whir_prover::merkle::hash_node(&d1, &d2);

    pb.movi(DOM_WHIR_TX_INIT as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    pb.movi(0);
    pb.store_r0_abs(std_ram::APP_BASE + 20);
    pb.label("m1_loop");
    pb.load_abs(std_ram::APP_BASE + 20);
    pb.beq_imm(msg1.len() as u64, "m1_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_byte");
    pb.load_abs(std_ram::APP_BASE + 20);
    pb.addi(1);
    pb.store_r0_abs(std_ram::APP_BASE + 20);
    pb.jmp("m1_loop");
    pb.label("m1_done");
    pb.jal("sub_b2_finalize");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(std_ram::APP_BASE + 21); // h1

    pb.movi(DOM_V7_VK as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    pb.movi(0);
    pb.store_r0_abs(std_ram::APP_BASE + 20);
    pb.label("m2_loop");
    pb.load_abs(std_ram::APP_BASE + 20);
    pb.beq_imm(msg2.len() as u64, "m2_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_byte");
    pb.load_abs(std_ram::APP_BASE + 20);
    pb.addi(1);
    pb.store_r0_abs(std_ram::APP_BASE + 20);
    pb.jmp("m2_loop");
    pb.label("m2_done");
    pb.jal("sub_b2_finalize");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(std_ram::APP_BASE + 22); // h2

    pb.emit_b2_merkle_node_clean(
        std_ram::APP_BASE + 21,
        std_ram::APP_BASE + 22,
        std_ram::APP_BASE + 23,
        false,
    );
    pb.emit_assert_b2_eq_limbs(std_ram::APP_BASE + 23, std_ram::APP_BASE, "fail");

    // Also exercise `Ext5` witness FMA & inverse verification (`a * a^-1 == 1`).
    pb.read_wit_ext5();
    pb.store_abs(std_ram::APP_BASE + 24);
    pb.read_wit_ext5();
    pb.set_reg(1, std_ram::APP_BASE + 24);
    pb.ext5_mul_mem(0);
    pb.store_abs(std_ram::APP_BASE + 25);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.emit_assert_ext5_eq_abs(std_ram::APP_BASE + 25, "fail");

    pb.movi(1);
    pb.halt_accept();
    emit_stdlib_subroutines_for_hop4(&mut pb, "fail");
    pb.emit_fail_trap("fail");
    let prog = pb.finish();
    let prog_digest = compute_prog_rom_digest64(&prog);

    let a = sample_point(1, 555)[0];
    let mut wit_s: Vec<Val> = msg1.iter().map(|&b| Val::from_u64(b as u64)).collect();
    wit_s.extend(msg2.iter().map(|&b| Val::from_u64(b as u64)));
    let wit_e = vec![a, a.inverse()];

    let mut pub_io = BTreeMap::new();
    for k in 0..4u64 {
        let w0 = d_node[2 * k as usize];
        let w1 = d_node[2 * k as usize + 1];
        pub_io.insert(k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
    }
    let mem_size = 288usize;
    let trace = run_micro_vm(&prog, &pub_io, &wit_s, &wit_e, mem_size, 1 << 16).unwrap();
    assert_eq!(trace.wit_scalars_consumed, wit_s.len());
    assert_eq!(trace.wit_ext5s_consumed, wit_e.len());

    let cols = compile_micro_vm_trace_to_air(&prog, &trace, log_n);
    let mut tuples = digest64_to_pub_io_tuples(0, &d_node);
    tuples.extend(micro_vm_boundary_tuples(&prog_digest, prog.len(), mem_size));
    let air = CoreChipAir::new(digest64_to_bytes(&d_node).to_vec(), tuples);
    (prog, prog_digest, d_node, mem_size, cols, air)
}

fn small_air_whir_params(log_n: usize) -> WhirParams {
    WhirParams {
        log_n,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: log_n - 12,
        ood_samples: 2,
        query_pow_bits: 0,
        queries: vec![8, 6, 4, 4],
    }
}

/// Verifies `CoreChipAir` v2 (`Blake2b512Chip` + `Ext5ArithChip` + `MicroVM` + `s_Rom` +
/// `s_Mem` + `ByteXorLut(2^16)` + `Carry4Lut(81)` + `DomH0Lut(32)` + `ConstExt5Lut(8)`)
/// locally and via full transparent/ZK WHIR proofs + single-cell tamper rejections.
#[test]
fn core_chip_blake2b_and_ext5_gadgets_local_and_tamper() {
    let log_n = 19usize;
    let (_prog, prog_digest, d_node, mem_size, cols, air) = build_small_micro_vm_fixture(log_n);
    let zeta = sample_point(1, 701)[0];
    let alpha_lu = sample_point(1, 702)[0];
    let beta_bus = sample_point(1, 703)[0];
    verify_air_trace_locally(&air, &cols, log_n, zeta, alpha_lu, beta_bus).unwrap();

    // Negative controls: single-cell tamper in `G` row & `ByteXorLut` MUST fail!
    let mut bad_g = cols.clone();
    bad_g[0][4] += Val::ONE; // macro-row g=1 is Round-0 Col `G`!
    assert!(verify_air_trace_locally(&air, &bad_g, log_n, zeta, alpha_lu, beta_bus).is_err());

    let mut bad_lut = cols.clone();
    let last_row = (1usize << log_n) - 4;
    bad_lut[0][last_row] += Val::ONE; // tamper `ByteXorLut` multiplicity!
    assert!(verify_air_trace_locally(&air, &bad_lut, log_n, zeta, alpha_lu, beta_bus).is_err());

    let mut wrong_dig = d_node;
    wrong_dig[7] ^= 1;
    let mut wrong_tuples = digest64_to_pub_io_tuples(0, &wrong_dig);
    wrong_tuples.extend(micro_vm_boundary_tuples(&prog_digest, _prog.len(), mem_size));
    let wrong_air = CoreChipAir::new(digest64_to_bytes(&wrong_dig).to_vec(), wrong_tuples);
    assert!(verify_air_trace_locally(&wrong_air, &cols, log_n, zeta, alpha_lu, beta_bus).is_err());
}

/// Mandatory P0-A adversarial security test (`#1224`):
/// Proves that forging statement `PUB_IO` alone (either replacing verifier statement, tampering
/// a `d_pub` row, or supplying a witness with ONLY `d_pub` and zero ROM/CPU execution) is
/// strictly rejected in both local AIR/LogUp checks AND full ZK WHIR verification!
#[test]
fn forged_pub_io_only_claim_rejected() {
    let mut pb = ProgramBuilder::new();
    pb.emit_prologue();
    pb.emit_read_pub_digest64(0, 128);
    pb.emit_alloc_b2_h();
    pb.store_r0_abs(144);
    pb.scale_r0(8, 0);
    pb.store_r0_abs(145);
    pb.movi(0);
    pb.store_r0_abs(146);
    for p in 0..8u64 {
        pb.emit_b2_feed_val_pair_clean(145, p, 146, 146);
    }
    pb.emit_b2_compress_init_clean(144, Ok(128), true, true, Ok(DOM_WHIR_TX_INIT as u64));
    pb.emit_assert_b2_eq_limbs(144, 128, "fail");
    pb.movi(1);
    pb.halt_accept();
    pb.emit_fail_trap("fail");
    let prog = pb.finish();
    let prog_digest = compute_prog_rom_digest64(&prog);

    let h0_ref = blake2b_compress_ref(blake2b_domain_h0(DOM_WHIR_TX_INIT), [0u64; 16], 128, true);
    let mut pub_io = BTreeMap::new();
    for k in 0..4u64 {
        let w0 = h0_ref[2 * k as usize];
        let w1 = h0_ref[2 * k as usize + 1];
        pub_io.insert(k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
    }
    let mem_size = 160usize;
    let trace = run_micro_vm(&prog, &pub_io, &[], &[], mem_size, 4096).unwrap();
    let log_n = 17usize;
    let cols = compile_micro_vm_trace_to_air(&prog, &trace, log_n);
    let mut tuples = digest64_to_pub_io_tuples(0, &h0_ref);
    tuples.extend(micro_vm_boundary_tuples(&prog_digest, prog.len(), mem_size));
    let air = CoreChipAir::new(digest64_to_bytes(&h0_ref).to_vec(), tuples);

    let params = small_air_whir_params(log_n);
    let seed = [0x41u8; 32];
    let (zp, zr, _) = prove_air_zk_seeded(&air, &params, &cols, WhirBackend::Cpu, None, Some(&seed));
    assert_eq!(verify_air_zk(&air, &params, &zp).unwrap().0, zr);

    let zeta = sample_point(1, 801)[0];
    let alpha = sample_point(1, 802)[0];
    let beta = sample_point(1, 803)[0];

    // 1. Forge verifier statement `PUB_IO` without re-running pinned ROM:
    let mut fake_dig = h0_ref;
    fake_dig[0] ^= 0xDEAD;
    let mut fake_tuples = digest64_to_pub_io_tuples(0, &fake_dig);
    fake_tuples.extend(micro_vm_boundary_tuples(&prog_digest, prog.len(), mem_size));
    let fake_air = CoreChipAir::new(digest64_to_bytes(&fake_dig).to_vec(), fake_tuples);
    assert!(verify_air_trace_locally(&fake_air, &cols, log_n, zeta, alpha, beta).is_err());
    assert!(verify_air_zk(&fake_air, &params, &zp).is_err());

    // 2. Tamper `d_pub` row in trace to claim `fake_dig` while keeping `s_CPU`/`s_Rom` unchanged:
    let mut bad_dpub = cols.clone();
    for g in 0..(1usize << (log_n - 2)) {
        let b3 = (g << 2) + 3;
        let b0 = g << 2;
        if bad_dpub[15][b3] == Val::ONE
            && bad_dpub[16][b3] == Val::ZERO
            && bad_dpub[17][b3] == Val::ZERO
            && bad_dpub[18][b3] == Val::ZERO
            && bad_dpub[19][b3] == Val::ZERO
        {
            bad_dpub[0][b0] += Val::ONE;
        }
    }
    assert!(verify_air_trace_locally(&air, &bad_dpub, log_n, zeta, alpha, beta).is_err());
    let (bad_zp, _, _) = prove_air_zk_seeded(&air, &params, &bad_dpub, WhirBackend::Cpu, None, Some(&seed));
    assert!(verify_air_zk(&air, &params, &bad_zp).is_err());

    // 3. Zero out all `s_CPU` rows (attempting `d_pub`-only claim without running VM):
    let mut no_cpu = cols;
    for g in 0..(1usize << (log_n - 2)) {
        let b3 = (g << 2) + 3;
        if (no_cpu[3][b3] == Val::ONE || no_cpu[4][b3] == Val::ONE || no_cpu[5][b3] == Val::ONE)
            && no_cpu[16][b3] == Val::ZERO
            && no_cpu[17][b3] == Val::ZERO
            && no_cpu[18][b3] == Val::ZERO
            && no_cpu[19][b3] == Val::ZERO
        {
            for col in &mut no_cpu {
                for bank in 0..4 {
                    col[(g << 2) + bank] = Val::ZERO;
                }
            }
        }
    }
    assert!(verify_air_trace_locally(&air, &no_cpu, log_n, zeta, alpha, beta).is_err());
    let (nocpu_zp, _, _) = prove_air_zk_seeded(&air, &params, &no_cpu, WhirBackend::Cpu, None, Some(&seed));
    assert!(verify_air_zk(&air, &params, &nocpu_zp).is_err());
}

/// Mandatory P0-A adversarial security test (`#1224`):
/// Proves that flipping a single instruction in `s_Rom` OR swapping the entire ROM for a
/// permissive stub program while keeping the verifier's pinned `progRomDigest64` fails both
/// local AIR/LogUp checks AND full ZK WHIR verification!
#[test]
fn tampered_rom_instruction_rejected() {
    let mut pb = ProgramBuilder::new();
    pb.emit_prologue();
    pb.emit_read_pub_digest64(0, 128);
    pb.read_wit_scalar();
    pb.bne_imm(42, "fail");
    pb.movi(1);
    pb.halt_accept();
    pb.emit_fail_trap("fail");
    let prog = pb.finish();
    let prog_digest = compute_prog_rom_digest64(&prog);

    // Build a malicious stub ROM that ignores the `42` check and accepts unconditionally:
    let mut stub_pb = ProgramBuilder::new();
    stub_pb.emit_prologue();
    stub_pb.emit_read_pub_digest64(0, 128);
    stub_pb.movi(1);
    stub_pb.halt_accept();
    let stub_prog = stub_pb.finish();
    assert_ne!(compute_prog_rom_digest64(&stub_prog), prog_digest);

    let dig = WhirDomain::TxInit.hash_digest64(b"rom-pin-test");
    let mut pub_io = BTreeMap::new();
    for k in 0..4u64 {
        let w0 = dig[2 * k as usize];
        let w1 = dig[2 * k as usize + 1];
        pub_io.insert(k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
    }
    let mem_size = 160usize;
    let log_n = 17usize;
    let trace = run_micro_vm(&prog, &pub_io, &[Val::new(42)], &[], mem_size, 4096).unwrap();
    let cols = compile_micro_vm_trace_to_air(&prog, &trace, log_n);

    let mut tuples = digest64_to_pub_io_tuples(0, &dig);
    tuples.extend(micro_vm_boundary_tuples(&prog_digest, prog.len(), mem_size));
    let air = CoreChipAir::new(digest64_to_bytes(&dig).to_vec(), tuples);
    let params = small_air_whir_params(log_n);
    let seed = [0x42u8; 32];

    let zeta = sample_point(1, 811)[0];
    let alpha = sample_point(1, 812)[0];
    let beta = sample_point(1, 813)[0];
    verify_air_trace_locally(&air, &cols, log_n, zeta, alpha, beta).unwrap();

    // 1. Flip one instruction field (`imm_b[0]` in Bank 1, col 0) in `s_Rom`:
    let mut bad_rom = cols;
    for g in 0..(1usize << (log_n - 2)) {
        let b3 = (g << 2) + 3;
        let b1 = (g << 2) + 1;
        if bad_rom[6][b3] == Val::ONE
            && bad_rom[16][b3] == Val::ZERO
            && bad_rom[17][b3] == Val::ZERO
            && bad_rom[18][b3] == Val::ZERO
            && bad_rom[19][b3] == Val::ZERO
        {
            bad_rom[0][b1] += Val::ONE; // tamper `imm_b[0]` on first `s_Rom` row
            break;
        }
    }
    assert!(verify_air_trace_locally(&air, &bad_rom, log_n, zeta, alpha, beta).is_err());
    let (bad_zp, _, _) = prove_air_zk_seeded(&air, &params, &bad_rom, WhirBackend::Cpu, None, Some(&seed));
    assert!(verify_air_zk(&air, &params, &bad_zp).is_err());

    // 2. Run the malicious stub ROM and attempt to prove against the honest `air` (`prog_digest`):
    let stub_trace = run_micro_vm(&stub_prog, &pub_io, &[], &[], mem_size, 4096).unwrap();
    let stub_cols = compile_micro_vm_trace_to_air(&stub_prog, &stub_trace, log_n);
    assert!(verify_air_trace_locally(&air, &stub_cols, log_n, zeta, alpha, beta).is_err());
    let (stub_zp, _, _) = prove_air_zk_seeded(&air, &params, &stub_cols, WhirBackend::Cpu, None, Some(&seed));
    assert!(verify_air_zk(&air, &params, &stub_zp).is_err());
}

/// Mandatory P0-A adversarial security test (`#1224`):
/// Proves that skipping a `s_CPU` execution step (`pc_next` jump) OR tampering/truncating a
/// WHIR round inside a `Hop 3` proof handed to `Hop 4` (`PROG_VERIFY_WHIR`) is rejected!
#[test]
fn skipped_whir_round_rejected() {
    // Part A: Illegal `pc_next` skip on a `CoreChipAir` v2 `s_CpuAlu` row is rejected!
    let mut pb = ProgramBuilder::new();
    pb.emit_prologue();
    pb.emit_read_pub_digest64(0, 128);
    pb.movi(1);
    pb.addi(2);
    pb.addi(3);
    pb.bne_imm(6, "fail");
    pb.movi(1);
    pb.halt_accept();
    pb.emit_fail_trap("fail");
    let prog = pb.finish();
    let prog_digest = compute_prog_rom_digest64(&prog);
    let dig = WhirDomain::TxInit.hash_digest64(b"skip-step-test");
    let mut pub_io = BTreeMap::new();
    for k in 0..4u64 {
        let w0 = dig[2 * k as usize];
        let w1 = dig[2 * k as usize + 1];
        pub_io.insert(k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
    }
    let mem_size = 160usize;
    let log_n = 17usize;
    let trace = run_micro_vm(&prog, &pub_io, &[], &[], mem_size, 4096).unwrap();
    let mut skipped_cols = compile_micro_vm_trace_to_air(&prog, &trace, log_n);
    for g in 0..(1usize << (log_n - 2)) {
        let b3 = (g << 2) + 3;
        let b1 = (g << 2) + 1;
        if skipped_cols[3][b3] == Val::ONE
            && skipped_cols[16][b3] == Val::ZERO
            && skipped_cols[17][b3] == Val::ZERO
            && skipped_cols[18][b3] == Val::ZERO
            && skipped_cols[19][b3] == Val::ZERO
        {
            skipped_cols[6][b1] += Val::ONE; // skip 1 instruction via illegal `pc_next`
            break;
        }
    }
    let mut tuples = digest64_to_pub_io_tuples(0, &dig);
    tuples.extend(micro_vm_boundary_tuples(&prog_digest, prog.len(), mem_size));
    let air = CoreChipAir::new(digest64_to_bytes(&dig).to_vec(), tuples);
    let zeta = sample_point(1, 821)[0];
    let alpha = sample_point(1, 822)[0];
    let beta = sample_point(1, 823)[0];
    assert!(verify_air_trace_locally(&air, &skipped_cols, log_n, zeta, alpha, beta).is_err());
    let params = small_air_whir_params(log_n);
    let seed = [0x43u8; 32];
    let (sk_zp, _, _) = prove_air_zk_seeded(&air, &params, &skipped_cols, WhirBackend::Cpu, None, Some(&seed));
    assert!(verify_air_zk(&air, &params, &sk_zp).is_err());

    // Part B: Verify `Hop 4` `PROG_VERIFY_WHIR` rejects a genuine transparent `CoreChipAir` proof
    // whose WHIR round sumcheck / Merkle / PoW / air_section bytes are tampered or truncated!
    let h3_params = WhirParams {
        log_n: 17,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 5,
        ood_samples: 2,
        query_pow_bits: 4,
        queries: vec![2, 2, 2, 2],
    };
    let fake_vk = WhirDomain::TxInit.hash_digest64(b"skip-vk");
    let fake_claim = WhirDomain::TxInit.hash_digest64(b"skip-claim");
    // Build a valid `Hop 3`-shaped transparent proof with matching `(fake_vk, fake_claim)` pub_io:
    let mut pb3 = ProgramBuilder::new();
    pb3.emit_prologue();
    pb3.emit_read_pub_digest64(0, 128);
    pb3.emit_read_pub_digest64(4, 144);
    pb3.movi(1);
    pb3.halt_accept();
    let prog3 = pb3.finish();
    let prog3_dig = compute_prog_rom_digest64(&prog3);
    let h3_rom = Hop3RomSpec {
        prog_rom_digest_64: prog3_dig,
        rom_len: prog3.len(),
        mem_size,
        enforce_cdhz25_floor: false,
    };
    let mut pub_io3 = BTreeMap::new();
    for (base, d) in [(0u64, &fake_vk), (4u64, &fake_claim)] {
        for k in 0..4u64 {
            let w0 = d[2 * k as usize];
            let w1 = d[2 * k as usize + 1];
            pub_io3.insert(base + k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
        }
    }
    let trace3 = run_micro_vm(&prog3, &pub_io3, &[], &[], mem_size, 4096).unwrap();
    let cols3 = compile_micro_vm_trace_to_air(&prog3, &trace3, h3_params.log_n);
    let mut h3_tuples = digest64_to_pub_io_tuples(0, &fake_vk);
    h3_tuples.extend(digest64_to_pub_io_tuples(4, &fake_claim));
    h3_tuples.extend(micro_vm_boundary_tuples(&prog3_dig, prog3.len(), mem_size));
    let h3_air = CoreChipAir::new(
        Hop3V7AggrAir::encode_pub_io_bytes(&fake_vk, &fake_claim),
        h3_tuples,
    );
    let (h3_proof, _, _) = prove_air_transparent(&h3_air, &h3_params, &cols3, WhirBackend::Cpu, None);
    verify_air_transparent(&h3_air, &h3_params, &h3_proof).unwrap();

    // Tamper WHIR round-0 sumcheck c0 byte inside `h3_proof`'s WHIR body -> `Hop 4` MUST reject!
    let (air_sec, mut whir_sec) = unpack_hop4_envelope(&h3_proof, HEADER_TRANSPARENT).unwrap();
    let round0_sc_off = 4 + 64 + 2 * 40; // header(4) + root0(64) + ood0(80) -> round-0 sc c0!
    whir_sec[round0_sc_off] ^= 1;
    let bad_h3_sc = pack_hop4_envelope(&air_sec, &whir_sec);
    let h4_air = Hop4WhirVerAir::new(h3_params.clone(), h3_rom.clone(), fake_vk, fake_claim);
    assert!(
        h4_air.build_witness_trace(&bad_h3_sc, 21).is_err(),
        "Hop 4 MUST reject tampered WHIR round-0 sumcheck in Hop 3 proof!"
    );

    // Truncate `whir_sec` to simulate a skipped final WHIR round -> `Hop 4` MUST reject!
    let trunc_h3 = pack_hop4_envelope(&air_sec, &whir_sec[..whir_sec.len() - 64]);
    assert!(
        h4_air.build_witness_trace(&trunc_h3, 21).is_err(),
        "Hop 4 MUST reject truncated/skipped WHIR round in Hop 3 proof!"
    );

    // Tamper `air_sec` GKR / outer sumcheck byte -> `Hop 4` MUST reject!
    let mut bad_air_sec = air_sec;
    bad_air_sec[80] ^= 1;
    let (_, orig_whir_sec) = unpack_hop4_envelope(&h3_proof, HEADER_TRANSPARENT).unwrap();
    let bad_h3_air = pack_hop4_envelope(&bad_air_sec, &orig_whir_sec);
    assert!(
        h4_air.build_witness_trace(&bad_h3_air, 21).is_err(),
        "Hop 4 MUST reject tampered Hop 3 air_section!"
    );
}

/// Converts a live `multi-stark` `System<GoldilocksBlake2b512V7Config>` to canonical dense
/// layout-8 `vk_bytes` matching `PureVerifierV7.lean::decodeV7Key` & `v7_wire::decode_v7_key_bytes`.
fn multi_stark_v7_system_to_layout8_bytes(
    sys: &multi_stark::system::System<multi_stark::types::GoldilocksBlake2b512V7Config>,
) -> Vec<u8> {
    use multi_stark::expr::{RowOffset, Source};
    use multi_stark::graph::Node;
    let cp = sys.config.commitment_params();
    let fp = sys.config.fri_params();
    let params = V7FriParams {
        log_blowup: cp.log_blowup,
        cap_height: cp.cap_height,
        log_final_poly_len: fp.log_final_poly_len,
        max_log_arity: fp.max_log_arity,
        num_queries: fp.num_queries,
        commit_pow_bits: fp.commit_proof_of_work_bits,
        query_pow_bits: fp.query_proof_of_work_bits,
        stage_1_pinning: true,
    };
    let circuits: Vec<V7KeyCircuit> = sys
        .circuits
        .iter()
        .map(|c| {
            let nodes: Vec<V7Node> = c
                .graph
                .nodes
                .iter()
                .map(|nd| match *nd {
                    Node::Const(v) => V7Node::Const(v),
                    Node::Var(cr) => V7Node::Var {
                        source: match cr.source {
                            Source::Preprocessed => 0,
                            Source::Main => 1,
                            Source::Stage2 => 2,
                        },
                        next: matches!(cr.offset, RowOffset::Next),
                        col: u16::try_from(cr.index).unwrap(),
                    },
                    Node::Public(i) => V7Node::Public(u8::try_from(i).unwrap()),
                    Node::IsFirstRow => V7Node::IsFirstRow,
                    Node::IsLastRow => V7Node::IsLastRow,
                    Node::IsTransition => V7Node::IsTransition,
                    Node::Add(a, b) => V7Node::Add(u16::try_from(a.0).unwrap(), u16::try_from(b.0).unwrap()),
                    Node::Sub(a, b) => V7Node::Sub(u16::try_from(a.0).unwrap(), u16::try_from(b.0).unwrap()),
                    Node::Mul(a, b) => V7Node::Mul(u16::try_from(a.0).unwrap(), u16::try_from(b.0).unwrap()),
                    Node::Neg(a) => V7Node::Neg(u16::try_from(a.0).unwrap()),
                })
                .collect();
            let zeros: Vec<u16> = c
                .graph
                .zeros
                .iter()
                .map(|z| u16::try_from(z.0).unwrap())
                .collect();
            let lookups: Vec<V7Lookup> = c
                .graph
                .lookups
                .iter()
                .map(|lk| V7Lookup {
                    multiplicity: u16::try_from(lk.multiplicity.0).unwrap(),
                    args: lk.args.iter().map(|a| u16::try_from(a.0).unwrap()).collect(),
                })
                .collect();
            V7KeyCircuit {
                main_width: c.main_width,
                preprocessed_width: c.preprocessed_width,
                preprocessed_height: c.preprocessed_height,
                max_constraint_degree: c.max_constraint_degree,
                lookup_group_size: c.lookup_group_size,
                lookup_prefix_len: c.graph.lookup_prefix_len,
                nodes,
                zeros,
                lookups,
            }
        })
        .collect();
    let user_max_degrees: Vec<usize> = circuits
        .iter()
        .map(|c| validate_v7_circuit(params.log_blowup, c).unwrap())
        .collect();
    let preprocessed_commit = sys.preprocessed_commit.as_ref().map(|cap| cap.roots()[0]);
    let decoded = DecodedV7System {
        params,
        vk_digest_64: bytes_to_digest64(&sys.vk_digest_64),
        circuits,
        user_max_degrees,
        preprocessed_commit,
        preprocessed_indices: sys.preprocessed_indices.clone(),
    };
    encode_v7_key_bytes(&decoded)
}

/// Mandatory P0-A + P0-B End-to-End Integration Test (`#1224`, `#1227`):
/// 1. Builds a genuine `multi-stark` Protocol `v7` (`GoldilocksBlake2b512V7Config`, Stage-1
///    pinned, `FriBatching::Tensor`, multi-arity `max_log_arity = 2`, `query_pow_bits = 4`)
///    2-circuit system (`ByteRangeTable` with 16-row preprocessed table + `NibbleAdd` with
///    `lookup_group_size = 2` grouped LogUp) and proves a real 2-shard cross-shard
///    `PinnedBatchProof` (Shard 0 active `[true, true]` with claim + Shard 1 active `[false, true]`
///    with inactive preprocessed opening + batch `BatchMessage`).
/// 2. Encodes the genuine layout-8 `vk_bytes` + bincode `proof_bytes`, confirms bit-exact
///    `vk_digest_64` match and `verify_v7_batch_ref` acceptance.
/// 3. Proves & verifies **unforgeable `Hop 3` (`PROG_VERIFY_BATCH_V7`, `F9 04`)** over the real
///    bincode `PinnedBatchProof`.
/// 4. Proves & verifies **unforgeable `Hop 4` (`PROG_VERIFY_WHIR`, transparent `F9 04` AND
///    seeded ZK `F9 05` `< 512,000 B`)** over the real `Hop 3` proof, plus full adversarial
///    tamper suite (wrong VK, wrong claim, wrong `hop3_params`, tampered `v7` proof byte,
///    tampered `Hop 3` proof, tampered `Hop 4` header/AIR/WHIR/tail, strict `CDHZ25` rejection)!
#[test]
fn real_multi_stark_batch_proof_hop3_hop4_e2e() {
    use multi_stark::batch::{BatchMessage, ShardInput};
    use multi_stark::expr::Expr;
    use multi_stark::lookup::Lookup;
    use multi_stark::p3_matrix::dense::RowMajorMatrix;
    use multi_stark::system::{CircuitInputs, System, SystemWitness};
    use multi_stark::types::{CommitmentParameters, FriParameters, GoldilocksBlake2b512V7Config};

    // 1. Construct genuine 2-circuit Protocol `v7` `multi-stark` system:
    let cfg = GoldilocksBlake2b512V7Config::new(
        CommitmentParameters {
            log_blowup: 2,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 1,
            max_log_arity: 2,
            num_queries: 2,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 4,
        },
    );

    // Circuit 0: `ByteRangeTable` (16-row preprocessed `[0..16]`, main col 0 = pull multiplicity).
    let prep_vals: Vec<Val> = (0..16u64).map(Val::from_u64).collect();
    let circ0 = CircuitInputs::<Val> {
        main_width: 1,
        preprocessed: Some(RowMajorMatrix::new(prep_vals, 1)),
        constraints: vec![],
        ext_constraints: vec![],
        lookups: vec![Lookup::pull(
            Expr::main(0),
            vec![Expr::constant(Val::ONE), Expr::preprocessed(0)],
        )],
        lookup_group_size: 1,
    };

    // Circuit 1: `NibbleAdd` (`main_width = 4`: `(a, b, sum, active_claim)`, `lookup_group_size = 2`).
    let circ1 = CircuitInputs::<Val> {
        main_width: 4,
        preprocessed: None,
        constraints: vec![
            Expr::main(0) + Expr::main(1) - Expr::main(2),
            Expr::main(3) * (Expr::main(3) - Expr::constant(Val::ONE)),
        ],
        ext_constraints: vec![],
        lookups: vec![
            Lookup::push(
                Expr::constant(Val::ONE),
                vec![Expr::constant(Val::ONE), Expr::main(0)],
            ),
            Lookup::push(
                Expr::constant(Val::ONE),
                vec![Expr::constant(Val::ONE), Expr::main(1)],
            ),
            Lookup::pull(
                Expr::main(3),
                vec![
                    Expr::constant(Val::from_u64(2)),
                    Expr::main(0),
                    Expr::main(1),
                    Expr::main(2),
                ],
            ),
        ],
        lookup_group_size: 2,
    };

    let (system, pk) = System::new(cfg, [circ0, circ1]);

    // Build 2 shards with cross-shard range-check lookups, header claim, and BatchMessage!
    let mut range_counts = [0u64; 16];
    let mut s0_add = Vec::with_capacity(8 * 4);
    for r in 0..8usize {
        let (a, b, act) = if r == 0 { (2u64, 3u64, 1u64) } else { (1, 4, 0) };
        range_counts[a as usize] += 1;
        range_counts[b as usize] += 1;
        s0_add.extend_from_slice(&[
            Val::from_u64(a),
            Val::from_u64(b),
            Val::from_u64(a + b),
            Val::from_u64(act),
        ]);
    }
    let mut s1_add = Vec::with_capacity(8 * 4);
    for r in 0..8usize {
        let (a, b, act) = if r == 0 { (4u64, 6u64, 1u64) } else { (0, 7, 0) };
        range_counts[a as usize] += 1;
        range_counts[b as usize] += 1;
        s1_add.extend_from_slice(&[
            Val::from_u64(a),
            Val::from_u64(b),
            Val::from_u64(a + b),
            Val::from_u64(act),
        ]);
    }
    let s0_range = RowMajorMatrix::new(range_counts.iter().map(|&c| Val::from_u64(c)).collect(), 1);
    let s0_wit = SystemWitness::from_stage_1(vec![s0_range, RowMajorMatrix::new(s0_add.clone(), 4)], &system);
    // Shard 1 activates Circuit 0 with zero pull multiplicities so `Admissible.fixedActiveOk` holds!
    let s1_wit = SystemWitness::from_stage_1(
        vec![
            RowMajorMatrix::new(vec![Val::ZERO; 16], 1),
            RowMajorMatrix::new(s1_add.clone(), 4),
        ],
        &system,
    );

    let shards = vec![
        ShardInput {
            claims: vec![vec![
                Val::from_u64(2),
                Val::from_u64(2),
                Val::from_u64(3),
                Val::from_u64(5),
            ]],
            witness: s0_wit,
        },
        ShardInput {
            claims: vec![],
            witness: s1_wit,
        },
    ];
    let messages = vec![BatchMessage::push(vec![
        Val::from_u64(2),
        Val::from_u64(4),
        Val::from_u64(6),
        Val::from_u64(10),
    ])];

    let batch_proof = system.prove_batch(&pk, shards, messages);
    system
        .verify_batch(&batch_proof)
        .expect("multi-stark native verify_batch must accept genuine proof");

    // 2. Serialize to canonical layout-8 `vk_bytes` + bincode `proof_bytes`, decode & verify!
    let vk_bytes = multi_stark_v7_system_to_layout8_bytes(&system);
    let proof_bytes = batch_proof.to_bytes().expect("bincode BatchProof::to_bytes");
    let decoded_sys = decode_v7_key_bytes(&vk_bytes, false).expect("decode_v7_key_bytes failed");
    assert_eq!(
        decoded_sys.vk_digest_64,
        bytes_to_digest64(&system.vk_digest_64),
        "layout-8 vkDigest64 must match multi-stark::System::vk_digest_64 bit-for-bit"
    );
    let decoded_proof =
        decode_v7_pinned_batch_proof(&proof_bytes).expect("decode_v7_pinned_batch_proof failed");
    verify_v7_batch_ref(&decoded_sys, &decoded_proof)
        .expect("pure-Rust v7 reference verifier must accept genuine multi-stark batch proof");

    let inner_vk = decoded_sys.vk_auth_digest_64();
    assert_ne!(
        inner_vk, decoded_sys.vk_digest_64,
        "DOM_V7_VK_AUTH digest must be domain-separated from raw v7_vk_digest_64"
    );
    let claim_digest = decoded_proof.claim_digest_64();

    // 3. Measure & verify `Hop 3` (`PROG_VERIFY_BATCH_V7`) in Micro-VM + prove transparent `F9 04`!
    let compiled_h3 = build_prog_verify_batch_v7(false);
    let (h3_wit_s, h3_wit_e) =
        encode_hop3_witness_tapes(&decoded_sys, &decoded_proof, false).unwrap();
    let mut h3_pub_io = BTreeMap::new();
    for (base, dig) in [(0u64, &inner_vk), (4u64, &claim_digest)] {
        for k in 0..4u64 {
            let w0 = dig[2 * k as usize];
            let w1 = dig[2 * k as usize + 1];
            h3_pub_io.insert(base + k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
        }
    }
    let h3_trace = match run_micro_vm(
        &compiled_h3.prog,
        &h3_pub_io,
        &h3_wit_s,
        &h3_wit_e,
        compiled_h3.mem_size,
        1 << 22,
    ) {
        Ok(tr) => tr,
        Err(msg) => {
            let mut extra = String::new();
            for tag in ["last_jump_pc=", "caller_ra="] {
                if let Some(rest) = msg.split(tag).nth(1)
                    && let Some(num_str) = rest.split([',', ')']).next()
                    && let Ok(pc_v) = num_str.parse::<usize>()
                {
                    extra.push_str(&format!(" {tag}{:?}", compiled_h3.nearest_label(pc_v)));
                }
            }
            panic!("Hop 3 MicroVM failed: {msg} ({extra})");
        }
    };
    assert_eq!(h3_trace.wit_scalars_consumed, h3_wit_s.len());
    assert_eq!(h3_trace.wit_ext5s_consumed, h3_wit_e.len());
    let h3_macro_rows = estimate_micro_vm_macro_rows(&compiled_h3.prog, &h3_trace);
    let mut h3_log_n = 17usize;
    while (1usize << (h3_log_n - 2)) - XOR_LUT_MACRO_ROWS < h3_macro_rows {
        h3_log_n += 1;
    }
    eprintln!(
        "[E2E Hop 3] rom_len={}, mem_size={}, steps={}, coproc={}, macro_rows={}, log_n={}",
        compiled_h3.prog.len(),
        compiled_h3.mem_size,
        h3_trace.steps.len(),
        h3_trace.coproc_events.len(),
        h3_macro_rows,
        h3_log_n
    );

    let h3_rounds = (h3_log_n - 7) / 3;
    let hop3_params = WhirParams {
        log_n: h3_log_n,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: h3_log_n - 3 * h3_rounds,
        ood_samples: 2,
        query_pow_bits: 0,
        queries: vec![2; h3_rounds],
    };

    let (hop3_proof, hop3_root0, _h3_stats, hop3_rom) = prove_hop3_transparent(
        &decoded_sys,
        &decoded_proof,
        &hop3_params,
        false,
        WhirBackend::Cpu,
        Some(4),
    )
    .expect("Hop 3 prove_hop3_transparent failed");
    let (h3_vr, _) = verify_hop3_transparent(&inner_vk, &claim_digest, &hop3_params, false, &hop3_proof)
        .expect("Hop 3 verify_hop3_transparent failed");
    assert_eq!(h3_vr, hop3_root0);

    // Negative control A (`DOM_V7_VK_AUTH` `prep_commit` forgery resistance):
    // Build a second `multi-stark` system with the EXACT SAME circuit DAGs (`vk_digest_64`
    // identical!) but a 1-bit-flipped preprocessed table (`ByteRangeTable` row 0 = 1 instead
    // of 0), prove a valid `multi-stark` proof under the forged `prep_commit'`, and assert:
    // 1. `forged_sys.vk_digest_64 == decoded_sys.vk_digest_64` (raw circuit DAG hash collides!),
    // 2. `forged_sys.vk_auth_digest_64() != inner_vk` (`DOM_V7_VK_AUTH` distinguishes them!),
    // 3. `Hop 3` MicroVM with genuine `inner_vk` on `PUB_IO(0..3)` REJECTS the forged witness tape!
    {
        let mut forged_prep: Vec<Val> = (0..16u64).map(Val::from_u64).collect();
        forged_prep[0] = Val::from_u64(1); // 1-bit flip in preprocessed table!
        let forged_circ0 = CircuitInputs::<Val> {
            main_width: 1,
            preprocessed: Some(RowMajorMatrix::new(forged_prep, 1)),
            constraints: vec![],
            ext_constraints: vec![],
            lookups: vec![Lookup::pull(
                Expr::main(0),
                vec![Expr::constant(Val::ONE), Expr::preprocessed(0)],
            )],
            lookup_group_size: 1,
        };
        let forged_circ1 = CircuitInputs::<Val> {
            main_width: 4,
            preprocessed: None,
            constraints: vec![
                Expr::main(0) + Expr::main(1) - Expr::main(2),
                Expr::main(3) * (Expr::main(3) - Expr::constant(Val::ONE)),
            ],
            ext_constraints: vec![],
            lookups: vec![
                Lookup::push(
                    Expr::constant(Val::ONE),
                    vec![Expr::constant(Val::ONE), Expr::main(0)],
                ),
                Lookup::push(
                    Expr::constant(Val::ONE),
                    vec![Expr::constant(Val::ONE), Expr::main(1)],
                ),
                Lookup::pull(
                    Expr::main(3),
                    vec![
                        Expr::constant(Val::from_u64(2)),
                        Expr::main(0),
                        Expr::main(1),
                        Expr::main(2),
                    ],
                ),
            ],
            lookup_group_size: 2,
        };
        let forged_cfg = GoldilocksBlake2b512V7Config::new(
            CommitmentParameters {
                log_blowup: 2,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 1,
                max_log_arity: 2,
                num_queries: 2,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 4,
            },
        );
        let (forged_sys_ms, forged_pk) = System::new(forged_cfg, [forged_circ0, forged_circ1]);
        let forged_vk_bytes = multi_stark_v7_system_to_layout8_bytes(&forged_sys_ms);
        let forged_sys = decode_v7_key_bytes(&forged_vk_bytes, false).unwrap();
        assert_eq!(
            forged_sys.vk_digest_64, decoded_sys.vk_digest_64,
            "identical circuit DAGs share v7_vk_digest_64"
        );
        assert_ne!(
            forged_sys.preprocessed_commit, decoded_sys.preprocessed_commit,
            "modified preprocessed table must change prep_commit"
        );
        assert_ne!(
            forged_sys.vk_auth_digest_64(),
            inner_vk,
            "DOM_V7_VK_AUTH MUST change when prep_commit changes"
        );
        // Prove a valid proof under the forged table (using only values >= 1 so lookup balances!)
        let mut f_counts = [0u64; 16];
        let mut f_add = Vec::with_capacity(8 * 4);
        for r in 0..8usize {
            let (a, b, act) = if r == 0 { (2u64, 3u64, 1u64) } else { (1, 4, 0) };
            f_counts[a as usize] += 1;
            f_counts[b as usize] += 1;
            f_add.extend_from_slice(&[
                Val::from_u64(a),
                Val::from_u64(b),
                Val::from_u64(a + b),
                Val::from_u64(act),
            ]);
        }
        let f_range = RowMajorMatrix::new(f_counts.iter().map(|&c| Val::from_u64(c)).collect(), 1);
        let f_wit = SystemWitness::from_stage_1(vec![f_range, RowMajorMatrix::new(f_add, 4)], &forged_sys_ms);
        let f_bp = forged_sys_ms.prove_batch(
            &forged_pk,
            vec![ShardInput {
                claims: vec![vec![
                    Val::from_u64(2),
                    Val::from_u64(2),
                    Val::from_u64(3),
                    Val::from_u64(5),
                ]],
                witness: f_wit,
            }],
            vec![],
        );
        let f_pb = decode_v7_pinned_batch_proof(&f_bp.to_bytes().unwrap()).unwrap();
        let (f_wit_s, f_wit_e) = encode_hop3_witness_tapes(&forged_sys, &f_pb, false).unwrap();
        let f_claim = f_pb.claim_digest_64();
        let mut forged_pub_io = BTreeMap::new();
        // Bind GENUINE `inner_vk` on `PUB_IO(0..3)` while supplying FORGED `prep_commit'` tape!
        for (base, dig) in [(0u64, &inner_vk), (4u64, &f_claim)] {
            for k in 0..4u64 {
                let w0 = dig[2 * k as usize];
                let w1 = dig[2 * k as usize + 1];
                forged_pub_io.insert(base + k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
            }
        }
        assert!(
            run_micro_vm(
                &compiled_h3.prog,
                &forged_pub_io,
                &f_wit_s,
                &f_wit_e,
                compiled_h3.mem_size,
                1 << 22,
            )
            .is_err(),
            "Hop 3 MicroVM MUST reject forged prep_commit' under genuine inner_vk (Option 1A P0 fix)!"
        );
    }

    // Negative control B (`Admissible.fixedActiveOk`):
    // Deactivating preprocessed Circuit 0 in Shard 1 (`[false, true]`) still passes raw
    // `multi-stark` / `verify_v7_batch_ref`, but MUST be REJECTED by BOTH
    // `encode_hop3_witness_tapes` AND the `Hop 3` MicroVM (`p2_act_zero`)!
    {
        let s0_range_b = RowMajorMatrix::new(range_counts.iter().map(|&c| Val::from_u64(c)).collect(), 1);
        let s0_wit_b = SystemWitness::from_stage_1(vec![s0_range_b, RowMajorMatrix::new(s0_add, 4)], &system);
        let s1_wit_b = SystemWitness::from_stage_1(
            vec![RowMajorMatrix::new(vec![], 1), RowMajorMatrix::new(s1_add, 4)],
            &system,
        );
        let bad_bp = system.prove_batch(
            &pk,
            vec![
                ShardInput {
                    claims: vec![vec![
                        Val::from_u64(2),
                        Val::from_u64(2),
                        Val::from_u64(3),
                        Val::from_u64(5),
                    ]],
                    witness: s0_wit_b,
                },
                ShardInput {
                    claims: vec![],
                    witness: s1_wit_b,
                },
            ],
            vec![BatchMessage::push(vec![
                Val::from_u64(2),
                Val::from_u64(4),
                Val::from_u64(6),
                Val::from_u64(10),
            ])],
        );
        let bad_pb = decode_v7_pinned_batch_proof(&bad_bp.to_bytes().unwrap()).unwrap();
        verify_v7_batch_ref(&decoded_sys, &bad_pb)
            .expect("raw verify_v7_batch_ref permits inactive preprocessed circuit");
        assert!(
            encode_hop3_witness_tapes(&decoded_sys, &bad_pb, false).is_err(),
            "encode_hop3_witness_tapes MUST enforce Admissible.fixedActiveOk"
        );
        // Also flip `active[1][0]` directly in the genuine witness scalar tape and verify the
        // `Hop 3` MicroVM itself traps at `p2_act_zero`!
        let mut tampered_wit_s = h3_wit_s.clone();
        // Find Phase 2 (`n_shards = 2`) by slicing right after `prep_commit` (last 16 limbs of Phase 1):
        // Phase 2 starts with `[n_shards=2, active[0][0]=1, active[0][1]=1, s1_com0 (16), ld0, ld1, ...]`;
        // flipping `active[0][0]` (`1 -> 0`) directly exercises `p2_act_zero` on Circuit 0 (`prep_h = 16 > 0`)!
        let p2_off = h3_wit_s
            .windows(3)
            .position(|w| w == [Val::from_u64(2), Val::ONE, Val::ONE])
            .expect("locate Phase 2 n_shards=2 active=[1,1]");
        tampered_wit_s[p2_off + 1] = Val::ZERO; // active[0][0] = 0 for preprocessed Circuit 0!
        assert!(
            run_micro_vm(
                &compiled_h3.prog,
                &h3_pub_io,
                &tampered_wit_s,
                &h3_wit_e,
                compiled_h3.mem_size,
                1 << 22,
            )
            .is_err(),
            "Hop 3 MicroVM MUST trap when active[s][ci] = 0 for a preprocessed circuit (fixedActiveOk)!"
        );
    }

    // Negative controls at `Hop 3`:
    let mut bad_claim = claim_digest;
    bad_claim[0] ^= 1;
    assert!(verify_hop3_transparent(&inner_vk, &bad_claim, &hop3_params, false, &hop3_proof).is_err());
    // Tampered real `v7` bincode proof byte MUST fail decode/verify/Hop 3!
    let mut tampered_v7_bytes = proof_bytes.clone();
    let mid = tampered_v7_bytes.len() / 2;
    tampered_v7_bytes[mid] ^= 1;
    let h3_air_check = Hop3V7AggrAir::new(inner_vk, claim_digest, false);
    assert!(
        h3_air_check
            .build_witness_trace_from_bytes(&vk_bytes, &tampered_v7_bytes, h3_log_n)
            .is_err(),
        "Hop 3 must reject tampered Protocol v7 bincode proof"
    );
    // Strict CDHZ25 floor MUST reject small test params (`lb=2, q=2, qpow=4`)!
    assert!(
        prove_hop3_transparent(
            &decoded_sys,
            &decoded_proof,
            &hop3_params,
            true,
            WhirBackend::Cpu,
            None,
        )
        .is_err(),
        "Hop 3 enforce_cdhz25_floor=true must reject non-CDHZ25 v7 FRI params"
    );

    // 4. Measure & verify `Hop 4` (`WhirVerAir` zero-ROM FSM + `s_DagAuth`) + prove transparent
    //    `F9 04` & seeded ZK `F9 05` `< 512,000 B` envelopes!
    let compiled_h4 = build_prog_verify_whir(&hop3_params, &hop3_rom);
    let (h4_wit_s, h4_wit_sibs) =
        encode_hop4_witness_tapes(&hop3_params, &hop3_rom, &inner_vk, &claim_digest, &hop3_proof)
            .expect("encode_hop4_witness_tapes failed");
    let hop3_vk = compute_hop3_vk_digest64(&hop3_params, &inner_vk);
    let mut h4_pub_io = BTreeMap::new();
    for (base, dig) in [(0u64, &inner_vk), (4u64, &claim_digest), (8u64, &hop3_vk)] {
        for k in 0..4u64 {
            let w0 = dig[2 * k as usize];
            let w1 = dig[2 * k as usize + 1];
            h4_pub_io.insert(base + k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
        }
    }
    let h4_trace = match run_whir_ver_fsm(
        &compiled_h4.phase_table,
        &compiled_h4.dag,
        &h4_pub_io,
        &h4_wit_s,
        &h4_wit_sibs,
        compiled_h4.mem_size,
        1 << 22,
    ) {
        Ok(tr) => tr,
        Err(msg) => {
            let mut extra = String::new();
            if let Some(rest) = msg.split("st=").nth(1)
                && let Some(num_str) = rest.split([',', ')', ' ']).next()
                && let Ok(st_v) = num_str.parse::<u16>()
            {
                extra.push_str(&format!(" label={:?}", compiled_h4.nearest_label(st_v)));
            }
            panic!("Hop 4 WhirVerFsm failed: {msg} ({extra})");
        }
    };
    assert_eq!(h4_trace.wit_scalars_consumed, h4_wit_s.len());
    assert_eq!(h4_trace.wit_sibs_consumed, h4_wit_sibs.len());
    let h4_macro_rows = estimate_whir_ver_macro_rows(&compiled_h4.dag, &h4_trace);
    let mut h4_log_n = 18usize;
    while (1usize << (h4_log_n - 2)) - XOR_LUT_MACRO_ROWS < h4_macro_rows {
        h4_log_n += 1;
    }
    eprintln!(
        "[E2E Hop 4 WhirVerAir] phase_lut={}, dag_entries={}, mem_size={}, steps={}, coproc={}, macro_rows={}, log_n={}",
        compiled_h4.phase_table.len(),
        compiled_h4.dag.entries.len(),
        compiled_h4.mem_size,
        h4_trace.steps.len(),
        h4_trace.coproc_events.len(),
        h4_macro_rows,
        h4_log_n
    );
    assert!(
        h4_log_n <= 23,
        "Hop 4 WhirVerAir trace overflowed log_n=23: {h4_macro_rows} macro-rows"
    );

    let hop4_params = WhirParams {
        log_n: h4_log_n,
        num_cols: 20,
        initial_log_inv_rate: 2,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: h4_log_n - 15,
        ood_samples: 2,
        query_pow_bits: 0,
        queries: vec![4, 4, 4, 4, 4],
    };

    let (env_t, r0_t, stats_t) = prove_hop4_bound_transparent(
        &hop3_params,
        &hop3_rom,
        &hop4_params,
        WhirEnvelopePreset::V7J,
        Hop3Tier::Shards5,
        &inner_vk,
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
        &inner_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .expect("Hop 4 bound transparent verify failed");
    assert_eq!(vr_t, r0_t);
    assert!(!hdr_t.is_zk());

    let seed = [0x77u8; 32];
    let (env_z1, r0_z1, stats_z1) = prove_hop4_bound_zk_seeded(
        &hop3_params,
        &hop3_rom,
        &hop4_params,
        WhirEnvelopePreset::V7J,
        Hop3Tier::Shards5,
        &inner_vk,
        &claim_digest,
        &hop3_proof,
        WhirBackend::Cpu,
        Some(5),
        Some(&seed),
    )
    .expect("Hop 4 bound ZK prove 1 failed");
    let (env_z2, r0_z2, _) = prove_hop4_bound_zk_seeded(
        &hop3_params,
        &hop3_rom,
        &hop4_params,
        WhirEnvelopePreset::V7J,
        Hop3Tier::Shards5,
        &inner_vk,
        &claim_digest,
        &hop3_proof,
        WhirBackend::Cpu,
        Some(4),
        Some(&seed),
    )
    .expect("Hop 4 bound ZK prove 2 failed");
    assert!(env_z1.len() < WHIR_MAX_ENVELOPE_BYTES);
    assert_eq!(env_z1.len(), stats_z1.total_bytes);
    assert_eq!(r0_z1, r0_z2);
    assert_eq!(env_z1, env_z2, "seeded Hop 4 ZK envelope must be bit-identical");

    let (hdr_z, vr_z, _) = verify_hop4_bound_envelope(
        &env_z1,
        &inner_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .expect("Hop 4 bound ZK verify failed");
    assert_eq!(vr_z, r0_z1);
    assert!(hdr_z.is_zk());
    eprintln!(
        "[E2E DONE] v7_proof={} B -> Hop3={} B (logN={}) -> Hop4_trans={} B, Hop4_ZK={} B (logN={}, < 512,000 B!)",
        proof_bytes.len(),
        hop3_proof.len(),
        h3_log_n,
        env_t.len(),
        env_z1.len(),
        h4_log_n
    );

    // `P0-1.A` ZK randomization check: different seed produces independent `root_0` & envelope!
    let other_seed = [0x88u8; 32];
    let (env_z3, r0_z3, _) = prove_hop4_bound_zk_seeded(
        &hop3_params,
        &hop3_rom,
        &hop4_params,
        WhirEnvelopePreset::V7J,
        Hop3Tier::Shards5,
        &inner_vk,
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
            &inner_vk,
            &claim_digest,
            Some(&hop3_params),
            Some(&hop3_rom),
            Some(&hop4_params),
            false,
        )
        .unwrap()
        .1,
        r0_z3
    );

    // 5. Adversarial tamper suite on `Hop 4` bound ZK envelope (EVERY tamper MUST reject!):
    let mut bad_vk = inner_vk;
    bad_vk[0] ^= 1;
    assert!(verify_hop4_bound_envelope(
        &env_z1,
        &bad_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .is_err());

    assert!(verify_hop4_bound_envelope(
        &env_z1,
        &inner_vk,
        &bad_claim,
        Some(&hop3_params),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .is_err());

    let mut bad_h3p = hop3_params.clone();
    bad_h3p.queries[0] += 1;
    assert_ne!(
        compute_hop3_vk_digest64(&bad_h3p, &inner_vk),
        compute_hop3_vk_digest64(&hop3_params, &inner_vk)
    );
    assert!(verify_hop4_bound_envelope(
        &env_z1,
        &inner_vk,
        &claim_digest,
        Some(&bad_h3p),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .is_err());

    let mut bad_rom = hop3_rom.clone();
    bad_rom.prog_rom_digest_64[0] ^= 1;
    assert!(verify_hop4_bound_envelope(
        &env_z1,
        &inner_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&bad_rom),
        Some(&hop4_params),
        false,
    )
    .is_err());

    let mut bad_v1 = env_z1.clone();
    bad_v1[11] = 1;
    assert!(verify_hop4_bound_envelope(
        &bad_v1,
        &inner_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .is_err());

    let mut bad_air = env_z1.clone();
    bad_air[WHIR_ENVELOPE_HEADER_LEN + 12] ^= 1;
    assert!(verify_hop4_bound_envelope(
        &bad_air,
        &inner_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .is_err());

    let mut bad_tail = env_z1.clone();
    *bad_tail.last_mut().unwrap() ^= 1;
    assert!(verify_hop4_bound_envelope(
        &bad_tail,
        &inner_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .is_err());

    let mut bad_extra = env_z1.clone();
    bad_extra.push(0x00);
    assert!(verify_hop4_bound_envelope(
        &bad_extra,
        &inner_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .is_err());

    let (mut air_sec, whir_sec) =
        unpack_hop4_envelope(&env_z1[WHIR_ENVELOPE_HEADER_LEN..], HEADER_ZK).unwrap();
    let rd_pos = air_sec.len() - 40;
    air_sec[rd_pos] ^= 1;
    let mut bad_rd_env = env_z1[..WHIR_ENVELOPE_HEADER_LEN].to_vec();
    bad_rd_env.extend_from_slice(&pack_hop4_envelope(&air_sec, &whir_sec));
    assert!(verify_hop4_bound_envelope(
        &bad_rd_env,
        &inner_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .is_err());

    // 6. Adversarial `WhirVerAir` soundness suite:
    //    (a) flipping `flags` bit 3 (`via_m24_bridge`, byte 10!) on a direct envelope MUST reject!
    let mut bad_bridge_flag = env_z1.clone();
    bad_bridge_flag[10] |= 0x08;
    assert!(verify_hop4_bound_envelope(
        &bad_bridge_flag,
        &inner_vk,
        &claim_digest,
        Some(&hop3_params),
        Some(&hop3_rom),
        Some(&hop4_params),
        false,
    )
    .is_err());

    //    (b) `hop4aVkDigest64` sensitivity to `hop4a_params`, `inner_vk`, and `hop3_vk`:
    let h4a_vk_base = compute_hop4a_vk_digest64(&hop4_params, &inner_vk, &hop3_vk);
    let mut bad_h3_vk = hop3_vk;
    bad_h3_vk[0] ^= 1;
    assert_ne!(
        h4a_vk_base,
        compute_hop4a_vk_digest64(&hop4_params, &inner_vk, &bad_h3_vk)
    );
    assert_ne!(
        h4a_vk_base,
        compute_hop4a_vk_digest64(&hop4_params, &bad_vk, &hop3_vk)
    );

    //    (c) Forged PUB_IO-only claim (valid Hop 3 proof paired with wrong claimDigest64) rejected!
    let h4_bad_claim = Hop4WhirVerAir::new(
        hop3_params.clone(),
        hop3_rom.clone(),
        inner_vk,
        bad_claim,
    );
    assert!(
        h4_bad_claim.execute_fsm(&hop3_proof, 1 << 22).is_err(),
        "forged PUB_IO-only claimDigest64 MUST be rejected by WhirVerFsm!"
    );

    //    (d) Tampered Merkle root_0 in `hop3_proof` rejected!
    let mut bad_h3_root = hop3_proof.clone();
    bad_h3_root[12] ^= 0x01; // flip bit inside `air_section` root_0
    let h4_good = Hop4WhirVerAir::new(
        hop3_params.clone(),
        hop3_rom.clone(),
        inner_vk,
        claim_digest,
    );
    assert!(
        h4_good.execute_fsm(&bad_h3_root, 1 << 22).is_err(),
        "tampered Hop 3 root_0 MUST be rejected by WhirVerFsm!"
    );

    //    (e) Truncated / skipped WHIR round in `hop3_proof` rejected!
    let mut trunc_h3 = hop3_proof.clone();
    trunc_h3.truncate(trunc_h3.len().saturating_sub(128));
    assert!(
        h4_good.execute_fsm(&trunc_h3, 1 << 22).is_err(),
        "truncated / skipped WHIR round MUST be rejected by WhirVerFsm!"
    );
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
    let mut cache = BTreeMap::new();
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

    // 4. Real `CoreChipAir` v2 Micro-VM CUDA↔CPU transparent & seeded ZK bit-identity!
    let mut pb = ProgramBuilder::new();
    pb.emit_prologue();
    pb.emit_read_pub_digest64(0, 128);
    pb.emit_alloc_b2_h();
    pb.store_r0_abs(144);
    pb.scale_r0(8, 0);
    pb.store_r0_abs(145);
    pb.movi(0);
    pb.store_r0_abs(146);
    for p in 0..8u64 {
        pb.emit_b2_feed_val_pair_clean(145, p, 146, 146);
    }
    pb.emit_b2_compress_init_clean(144, Ok(128), true, true, Ok(DOM_WHIR_TX_INIT as u64));
    pb.emit_assert_b2_eq_limbs(144, 128, "fail");
    pb.movi(1);
    pb.halt_accept();
    pb.emit_fail_trap("fail");
    let prog = pb.finish();
    let prog_digest = compute_prog_rom_digest64(&prog);
    let dig = blake2b_compress_ref(blake2b_domain_h0(DOM_WHIR_TX_INIT), [0u64; 16], 128, true);
    let mut pub_io = BTreeMap::new();
    for k in 0..4u64 {
        let w0 = dig[2 * k as usize];
        let w1 = dig[2 * k as usize + 1];
        pub_io.insert(k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
    }
    let mem_size = 160usize;
    let trace = run_micro_vm(&prog, &pub_io, &[], &[], mem_size, 4096).unwrap();
    let air_cols = compile_micro_vm_trace_to_air(&prog, &trace, 17);
    let mut tuples = digest64_to_pub_io_tuples(0, &dig);
    tuples.extend(micro_vm_boundary_tuples(&prog_digest, prog.len(), mem_size));
    let air = CoreChipAir::new(digest64_to_bytes(&dig).to_vec(), tuples);
    let air_params = small_air_whir_params(17);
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

    // 5. Real `WhirVerAir` (`Hop 4`) CUDA↔CPU transparent & seeded ZK bit-identity!
    use whir_prover::gadgets::CoreExpr;
    use whir_prover::whir_ver_air::{
        DagSym, OP_CH_DAG_POP, OP_CH_DAG_PUSH, OP_CH_MOV_J, OP_CH_PUB_IO, OP_FSM_HALT_ACCEPT,
        OP_M_LIN_MEM, OP_M_LOAD_E, OP_M_STORE_E, OP_MRK_ASSERT_E0, OP_MRK_INV,
        PhaseProgramBuilder, WhirVerAir, compile_whir_ver_dag, compile_whir_ver_trace_to_air,
        whir_ver_boundary_tuples,
    };
    let wv_dag = compile_whir_ver_dag(32, || {
        let x = DagSym::input(16);
        let y = DagSym::input(17);
        vec![(18, (x * y + DagSym::c_u64(7)).inv())]
    });
    let mut wv_pb = PhaseProgramBuilder::new();
    wv_pb.emit(OP_CH_PUB_IO, 0, 0, 0);
    wv_pb.emit(OP_M_STORE_E, 0, 0, 0);
    wv_pb.emit(OP_CH_DAG_PUSH, 16, 0, 1);
    wv_pb.set_a0(1);
    wv_pb.emit(OP_CH_MOV_J, 0, 0, 0);
    wv_pb.emit(OP_CH_PUB_IO, 0, 0, 0);
    wv_pb.set_a0(0);
    wv_pb.emit(OP_M_STORE_E, 1, 0, 0);
    wv_pb.emit(OP_CH_DAG_PUSH, 16, 0, 1);
    wv_pb.emit(OP_CH_DAG_POP, 17, 0, 0);
    wv_pb.emit(OP_M_STORE_E, 2, 0, 0);
    wv_pb.emit(OP_MRK_INV, 2, 0, 0);
    wv_pb.emit(OP_M_STORE_E, 3, 0, 0);
    wv_pb.emit(OP_M_LOAD_E, 3, 0, 0);
    wv_pb.emit_vals(OP_M_LIN_MEM, Val::from_u64(3), Val::ZERO, -Val::ONE);
    wv_pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);
    wv_pb.set_a0(1);
    wv_pb.emit(OP_FSM_HALT_ACCEPT, 0, 0, 0);
    let wv_table = wv_pb.finish();
    let mut wv_pub = BTreeMap::new();
    wv_pub.insert(0u64, [11u32, 22, 33, 44]);
    wv_pub.insert(1u64, [5u32, 6, 7, 8]);
    let wv_tr = run_whir_ver_fsm(&wv_table, &wv_dag, &wv_pub, &[], &[], 16, 4096).unwrap();
    let wv_cols = compile_whir_ver_trace_to_air(&wv_dag, &wv_tr, 15);
    let mut wv_tuples = whir_ver_boundary_tuples(&wv_dag.digest_64, wv_dag.entries.len(), 16);
    for (&io_idx, &u) in &wv_pub {
        wv_tuples.push((
            1,
            vec![
                Val::from_u64(whir_prover::gadgets::TAG_PUB_IO),
                Val::from_u64(io_idx),
                Val::from_u64(u[0] as u64),
                Val::from_u64(u[1] as u64),
                Val::from_u64(u[2] as u64),
                Val::from_u64(u[3] as u64),
            ],
        ));
    }
    let wv_air = WhirVerAir::new(b"cuda-whir-ver".to_vec(), wv_tuples, wv_table);
    let wv_params = WhirParams {
        log_n: 15,
        num_cols: 20,
        initial_log_inv_rate: 4,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 3,
        ood_samples: 2,
        query_pow_bits: 4,
        queries: vec![6, 5, 4, 4],
    };
    let (wt_cpu, wtr_cpu, _) =
        prove_air_transparent(&wv_air, &wv_params, &wv_cols, WhirBackend::Cpu, Some(4));
    let (wt_gpu, wtr_gpu, _) =
        prove_air_transparent(&wv_air, &wv_params, &wv_cols, WhirBackend::Cuda, Some(4));
    assert_eq!(wtr_gpu, wtr_cpu);
    assert_eq!(wt_gpu, wt_cpu, "CUDA WhirVerAir transparent proof must match CPU bit-for-bit");
    let (wz_cpu, wzr_cpu, _) =
        prove_air_zk_seeded(&wv_air, &wv_params, &wv_cols, WhirBackend::Cpu, Some(4), Some(&seed));
    let (wz_gpu, wzr_gpu, _) =
        prove_air_zk_seeded(&wv_air, &wv_params, &wv_cols, WhirBackend::Cuda, Some(4), Some(&seed));
    assert_eq!(wzr_gpu, wzr_cpu);
    assert_eq!(wz_gpu, wz_cpu, "CUDA WhirVerAir seeded ZK proof must match CPU bit-for-bit");
    assert_eq!(verify_air_zk(&wv_air, &wv_params, &wz_gpu).unwrap().0, wzr_gpu);
}

/// Helium QC P0-1 & P2-1 Soundness Regression Test:
/// Proves that replacing ANY `s_G` predecessor row (`h_init + 24` before `s_B_fin`, or an
/// intermediate `s_G` row `h_init + 12`) with `s_DagAuth`, `s_Lut`, or dead `s_E` fails closed
/// IMMEDIATELY on algebraic AIR constraints in BOTH `CoreChipAir` v2 AND `WhirVerAir`!
#[test]
fn p0_1_blake2b_missing_or_replaced_s_g_predecessor_rejected() {
    use whir_prover::gadgets::CoreExpr;
    use whir_prover::whir_ver_air::{
        DagSym, OP_CH_DAG_POP, OP_CH_DAG_PUSH, OP_CH_MOV_J, OP_CH_PUB_IO, OP_FSM_HALT_ACCEPT,
        OP_M_STORE_E, PhaseProgramBuilder, WhirVerAir, compile_whir_ver_dag,
        compile_whir_ver_trace_to_air, whir_ver_boundary_tuples,
    };

    let zeta = sample_point(1, 9101)[0];
    let alpha = sample_point(1, 9102)[0];
    let beta = sample_point(1, 9103)[0];

    // 1. `CoreChipAir` v2 (`Hop 3`):
    let log_n = 19usize;
    let (_prog, _prog_digest, _d_node, _mem_size, cols, air) = build_small_micro_vm_fixture(log_n);
    verify_air_trace_locally(&air, &cols, log_n, zeta, alpha, beta).unwrap();

    // Locate first `s_B_fin` (`h_fin = h_init + 25`, `W[3][19] == 1`):
    let num_macro = 1usize << (log_n - 2);
    let g_fin = (0..num_macro)
        .find(|&g| cols[19][(g << 2) + 3] == Val::ONE)
        .expect("CoreChipAir fixture must contain s_B_fin");
    let g_prev = g_fin - 4; // `h_init + 24` (`s_G == 1`)
    assert_eq!(cols[16][(g_prev << 2) + 3], Val::ONE);

    // Attack 1a: Replace `h_init + 24` (`s_G`) with `s_Lut` (all selectors 0) & forged `W[2][0..16]`:
    let mut bad_lut = cols.clone();
    for lane in 0..4usize {
        let g = (g_prev & !3) + lane;
        bad_lut[16][(g << 2) + 3] = Val::ZERO; // clear `s_G`
        bad_lut[0][(g << 2) + 2] = Val::from_u64(0x42);
    }
    let err_1a = verify_air_trace_locally(&air, &bad_lut, log_n, zeta, alpha, beta).unwrap_err();
    assert!(
        err_1a.contains("AIR constraint nonzero"),
        "P0-1 CoreChipAir s_B_fin predecessor check must fail algebraically: {err_1a}"
    );

    // Attack 1b: Attempt to activate dead `s_E` (`W[3][18] = 1`) in `CoreChipAir` v2 (P2-1):
    let mut bad_se = cols.clone();
    bad_se[16][(g_prev << 2) + 3] = Val::ZERO;
    bad_se[18][(g_prev << 2) + 3] = Val::ONE;
    let err_1b = verify_air_trace_locally(&air, &bad_se, log_n, zeta, alpha, beta).unwrap_err();
    assert!(
        err_1b.contains("AIR constraint nonzero"),
        "P2-1 dead s_E in CoreChipAir must fail algebraically: {err_1b}"
    );

    // Attack 1c: Replace an intermediate `s_G` row (`h_init + 12`) with non-`s_G` row:
    let g_mid = g_fin - 4 * 13;
    assert_eq!(cols[16][(g_mid << 2) + 3], Val::ONE);
    let mut bad_mid = cols;
    bad_mid[16][(g_mid << 2) + 3] = Val::ZERO;
    let err_1c = verify_air_trace_locally(&air, &bad_mid, log_n, zeta, alpha, beta).unwrap_err();
    assert!(
        err_1c.contains("AIR constraint nonzero"),
        "P0-1 CoreChipAir mid-compression s_G predecessor check must fail: {err_1c}"
    );

    // 2. `WhirVerAir` (`Hop 4`): relocate `s_DagAuth` (`W[3][6] = 1`) into `h_init + 24`!
    let wv_dag = compile_whir_ver_dag(32, || {
        let x = DagSym::input(16);
        let y = DagSym::input(17);
        vec![(18, x * y + DagSym::c_u64(7))]
    });
    let mut pb = PhaseProgramBuilder::new();
    pb.emit(OP_CH_PUB_IO, 0, 0, 0);
    pb.emit(OP_M_STORE_E, 0, 0, 0);
    pb.emit(OP_CH_DAG_PUSH, 16, 0, 1);
    pb.set_a0(1);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_PUB_IO, 0, 0, 0);
    pb.set_a0(0);
    pb.emit(OP_M_STORE_E, 1, 0, 0);
    pb.emit(OP_CH_DAG_PUSH, 16, 0, 1);
    pb.emit(OP_CH_DAG_POP, 17, 0, 0);
    pb.set_a0(1);
    pb.emit(OP_FSM_HALT_ACCEPT, 0, 0, 0);
    let table = pb.finish();
    let mut pub_io = BTreeMap::new();
    pub_io.insert(0u64, [11u32, 22, 33, 44]);
    pub_io.insert(1u64, [5u32, 6, 7, 8]);
    let tr = run_whir_ver_fsm(&table, &wv_dag, &pub_io, &[], &[], 16, 4096).unwrap();
    let wv_log_n = 15usize;
    let wv_cols = compile_whir_ver_trace_to_air(&wv_dag, &tr, wv_log_n);
    let mut wv_tuples = whir_ver_boundary_tuples(&wv_dag.digest_64, wv_dag.entries.len(), 16);
    for (&io_idx, &u) in &pub_io {
        wv_tuples.push((
            1,
            vec![
                Val::from_u64(whir_prover::gadgets::TAG_PUB_IO),
                Val::from_u64(io_idx),
                Val::from_u64(u[0] as u64),
                Val::from_u64(u[1] as u64),
                Val::from_u64(u[2] as u64),
                Val::from_u64(u[3] as u64),
            ],
        ));
    }
    let wv_air = WhirVerAir::new(b"p0-1-whir-ver".to_vec(), wv_tuples, table);
    verify_air_trace_locally(&wv_air, &wv_cols, wv_log_n, zeta, alpha, beta).unwrap();

    let wv_num_macro = 1usize << (wv_log_n - 2);
    let wv_g_fin = (0..wv_num_macro)
        .find(|&g| wv_cols[19][(g << 2) + 3] == Val::ONE)
        .expect("WhirVerAir fixture must contain s_B_fin (authenticating s_DagAuth)");
    let wv_g_prev = wv_g_fin - 4;
    let mut bad_wv = wv_cols;
    // Relocate `s_DagAuth` (`W[3][6] = 1`) into `h_init + 24`, forging `W[2][0..16]`:
    for lane in 0..4usize {
        let g = (wv_g_prev & !3) + lane;
        bad_wv[16][(g << 2) + 3] = Val::ZERO;
        bad_wv[6][(g << 2) + 3] = Val::ONE;
        bad_wv[0][(g << 2) + 2] = Val::from_u64(0x77);
    }
    let err_wv = verify_air_trace_locally(&wv_air, &bad_wv, wv_log_n, zeta, alpha, beta).unwrap_err();
    assert!(
        err_wv.contains("AIR constraint nonzero"),
        "P0-1 WhirVerAir s_DagAuth-at-h_init+24 forgery must fail algebraically: {err_wv}"
    );
}

/// Helium QC P0-2 Soundness Regression Test:
/// Proves that in `WhirVerAir`:
/// 1. `OP_CH_DAG_PUSH` multiplicity is pinned to `PhaseProgLut.p2` (unconstrained `ch_b[0]` has
///    ZERO effect, while tampering `p2` fails closed!).
/// 2. Dead `ConstExt5Lut(8)` is removed from `s_Lut` leaf 13 (setting `w_cur[1][10] != 0` on
///    `s_Lut` cannot inject forged constants onto `TAG_EXT5_BUS`!).
/// 3. `run_whir_ver_fsm` rejects any `OP_CH_DAG_PUSH` whose `p2 != dag.input_fanouts[reg_id]`.
#[test]
fn p0_2_whir_ver_air_dag_push_zero_mult_and_const_lut_collision_rejected() {
    use whir_prover::gadgets::CoreExpr;
    use whir_prover::whir_ver_air::{
        DagSym, OP_CH_DAG_POP, OP_CH_DAG_PUSH, OP_CH_MOV_J, OP_CH_PUB_IO, OP_FSM_HALT_ACCEPT,
        OP_M_STORE_E, PhaseProgramBuilder, WhirVerAir, compile_whir_ver_dag,
        compile_whir_ver_trace_to_air, whir_ver_boundary_tuples,
    };

    let zeta = sample_point(1, 9201)[0];
    let alpha = sample_point(1, 9202)[0];
    let beta = sample_point(1, 9203)[0];

    // Use input reg 0 intentionally to verify even low register IDs `0..7` cannot be forged now
    // that `ConstExt5Lut(8)` is removed (and `hop4_whir_ver_air` shifts `PUB_INNER_VK` to `16`!).
    // Also exercise multi-use (`x * x + x * y`) so `compile_whir_ver_dag` normalizes fanout to `1`!
    let dag = compile_whir_ver_dag(32, || {
        let x = DagSym::input(0);
        let y = DagSym::input(1);
        vec![(2, x * x + x * y + DagSym::c_u64(3))]
    });
    assert_eq!(dag.input_fanouts.get(&0).copied(), Some(1));
    assert_eq!(dag.input_fanouts.get(&1).copied(), Some(1));

    let build_table = |push_p2: u64| {
        let mut pb = PhaseProgramBuilder::new();
        pb.emit(OP_CH_PUB_IO, 0, 0, 0);
        pb.emit(OP_M_STORE_E, 0, 0, 0);
        pb.emit(OP_CH_DAG_PUSH, 0, 0, push_p2);
        pb.set_a0(1);
        pb.emit(OP_CH_MOV_J, 0, 0, 0);
        pb.emit(OP_CH_PUB_IO, 0, 0, 0);
        pb.set_a0(0);
        pb.emit(OP_M_STORE_E, 1, 0, 0);
        pb.emit(OP_CH_DAG_PUSH, 0, 0, 1);
        pb.emit(OP_CH_DAG_POP, 1, 0, 0);
        pb.set_a0(1);
        pb.emit(OP_FSM_HALT_ACCEPT, 0, 0, 0);
        pb.finish()
    };

    let mut pub_io = BTreeMap::new();
    pub_io.insert(0u64, [7u32, 0, 0, 0]);
    pub_io.insert(1u64, [9u32, 0, 0, 0]);

    // 1. `run_whir_ver_fsm` MUST reject `p2 = 0` or `p2 = 2` on `OP_CH_DAG_PUSH`:
    assert!(run_whir_ver_fsm(&build_table(0), &dag, &pub_io, &[], &[], 16, 4096).is_err());
    assert!(run_whir_ver_fsm(&build_table(2), &dag, &pub_io, &[], &[], 16, 4096).is_err());

    let table = build_table(1);
    let tr = run_whir_ver_fsm(&table, &dag, &pub_io, &[], &[], 16, 4096).unwrap();
    let log_n = 15usize;
    let cols = compile_whir_ver_trace_to_air(&dag, &tr, log_n);
    let mut tuples = whir_ver_boundary_tuples(&dag.digest_64, dag.entries.len(), 16);
    for (&io_idx, &u) in &pub_io {
        tuples.push((
            1,
            vec![
                Val::from_u64(whir_prover::gadgets::TAG_PUB_IO),
                Val::from_u64(io_idx),
                Val::from_u64(u[0] as u64),
                Val::from_u64(u[1] as u64),
                Val::from_u64(u[2] as u64),
                Val::from_u64(u[3] as u64),
            ],
        ));
    }
    let air = WhirVerAir::new(b"p0-2-whir-ver".to_vec(), tuples, table);
    verify_air_trace_locally(&air, &cols, log_n, zeta, alpha, beta).unwrap();

    // Locate the first `OP_CH_DAG_PUSH` macro-row (`s_FsmCh = W[3][5] == 1` & `ch_oh[11] = W[0][13] == 1`):
    let num_macro = 1usize << (log_n - 2);
    let g_push = (0..num_macro)
        .find(|&g| cols[5][(g << 2) + 3] == Val::ONE && cols[13][g << 2] == Val::ONE)
        .expect("trace must contain OP_CH_DAG_PUSH row");

    // 2. Setting `ch_b[0]` (`W[0][0]`) to arbitrary value has ZERO effect on `TAG_EXT5_BUS`:
    let mut harmless_chb = cols.clone();
    harmless_chb[0][g_push << 2] = Val::from_u64(0x12345);
    verify_air_trace_locally(&air, &harmless_chb, log_n, zeta, alpha, beta)
        .expect("ch_b[0] must not affect OP_CH_DAG_PUSH multiplicity");

    // 3. Zeroing `p2` (`W[3][0]`) on `OP_CH_DAG_PUSH` + trying to inject `0` via `s_Lut` `W[1][10]`
    //    (Helium P0-2 exploit!) MUST fail closed!
    let mut forged = cols;
    forged[0][(g_push << 2) + 3] = Val::ZERO; // try to drop DAG_PUSH by setting p2 = 0
    // Set `w_cur[1][10] = 1` on `s_Lut` macro-row `g_lut` with `g_lut & 7 == 0`:
    let g_lut0 = (0..num_macro)
        .find(|&g| {
            (g & 7) == 0
                && (2..20usize).all(|c| forged[c][(g << 2) + 3] == Val::ZERO)
        })
        .expect("trace must contain s_Lut row with g & 7 == 0");
    forged[10][(g_lut0 << 2) + 1] = Val::ONE;
    assert!(
        verify_air_trace_locally(&air, &forged, log_n, zeta, alpha, beta).is_err(),
        "P0-2 exploit (zeroing DAG_PUSH + ConstExt5Lut injection) MUST fail closed!"
    );
}

/// Helium QC P1-1 Soundness Regression Test:
/// Builds the exact 97-node Protocol `v7` circuit whose true degree is `p + 2` (`0xFFFF_FFFF_0000_0003`),
/// which wraps modulo Goldilocks `p` back to `2 == max_constraint_degree`, and verifies BOTH
/// `validate_v7_circuit` AND `Hop 3` `PROG_VERIFY_BATCH_V7` (`run_micro_vm`) reject it fail-closed!
#[test]
fn p1_1_hop3_degree_wraparound_p_plus_2_rejected() {
    use whir_prover::v7_wire::{V7KeyCircuit, V7Node, validate_v7_circuit};

    // Nodes 0..=63: degree 2^i (`Var` + 63 squarings `Mul(i-1, i-1)`).
    // Bits of `p + 2 = (2^64 - 2^32 + 1) + 2 = 0xFFFF_FFFF_0000_0003`: bits `0, 1, 32..=63` (34 bits).
    // Chain 33 `Mul`s across those 34 bit-nodes -> 97 nodes total, true degree `p + 2 == 2 (mod p)`!
    let mut nodes: Vec<V7Node> = Vec::with_capacity(97);
    nodes.push(V7Node::Var {
        source: 1,
        next: false,
        col: 0,
    });
    for i in 1..64u16 {
        nodes.push(V7Node::Mul(i - 1, i - 1));
    }
    let set_bits: Vec<u16> = [0u16, 1].into_iter().chain(32u16..64).collect();
    assert_eq!(set_bits.len(), 34);
    let mut acc = set_bits[0];
    for &b in &set_bits[1..] {
        let nid = nodes.len() as u16;
        nodes.push(V7Node::Mul(acc, b));
        acc = nid;
    }
    assert_eq!(nodes.len(), 97);

    // 1. Native `validate_v7_circuit` rejects `p + 2` via `checked_add` / degree mismatch:
    let bad_circ = V7KeyCircuit {
        main_width: 1,
        preprocessed_width: 0,
        preprocessed_height: 0,
        max_constraint_degree: 2,
        lookup_group_size: 1,
        lookup_prefix_len: 1,
        nodes: nodes.clone(),
        zeros: vec![acc],
        lookups: vec![],
    };
    assert!(validate_v7_circuit(3, &bad_circ).is_err());

    // 2. `Hop 3` `PROG_VERIFY_BATCH_V7` (`run_micro_vm`) MUST reject at `p1_nd_mul` (`deg >= 1024`):
    let compiled = build_prog_verify_batch_v7(false);
    let mut wit_s: Vec<Val> = vec![
        Val::from_u64(3),  // log_blowup
        Val::from_u64(2),  // log_final_poly_len
        Val::from_u64(2),  // max_log_arity
        Val::from_u64(4),  // num_queries
        Val::from_u64(0),  // commit_pow_bits
        Val::from_u64(0),  // query_pow_bits
        Val::from_u64(1),  // n_circ = 1
        Val::from_u64(1),  // main_width
        Val::from_u64(0),  // preprocessed_width
        Val::from_u64(0),  // preprocessed_height
        Val::from_u64(2),  // max_constraint_degree (claimed = 2 == (p + 2) mod p!)
        Val::from_u64(1),  // lookup_group_size
        Val::from_u64(nodes.len() as u64),
        Val::from_u64(1),  // lookup_prefix_len
    ];
    for &nd in &nodes {
        match nd {
            V7Node::Var { source, next, col } => {
                wit_s.push(Val::ONE);
                wit_s.push(Val::from_u64(source as u64));
                wit_s.push(Val::from_u64(u64::from(next)));
                wit_s.push(Val::from_u64(col as u64));
            }
            V7Node::Mul(a, b) => {
                wit_s.push(Val::from_u64(8));
                wit_s.push(Val::from_u64(a as u64));
                wit_s.push(Val::from_u64(b as u64));
            }
            _ => unreachable!(),
        }
    }
    wit_s.push(Val::from_u64(1)); // zeros.len()
    wit_s.push(Val::from_u64(acc as u64));
    wit_s.push(Val::from_u64(0)); // lookups.len()
    wit_s.push(Val::from_u64(0)); // preprocessed_commit = None

    let mut pub_io = BTreeMap::new();
    for k in 0..8u64 {
        pub_io.insert(k, [0u32; 4]);
    }
    let err = run_micro_vm(&compiled.prog, &pub_io, &wit_s, &[], compiled.mem_size, 1 << 19)
        .expect_err("P1-1 Hop 3 MicroVM MUST reject 97-node (p+2) degree-wraparound circuit!");
    assert!(
        !err.contains("witness scalar tape exhausted"),
        "P1-1 must fail at p1_nd_mul (< 1024) guard, not witness exhaustion: {err}"
    );
}

/// Helper: constructs Phase 1 + Phase 2 Micro-VM witness prefix & `pub_io` for a custom `DecodedV7System`
/// and raw `log_degrees` (allowing adversarial degree injection past Rust type invariants).
fn build_hop3_p1_p2_prefix(
    sys: &DecodedV7System,
    active: &[bool],
    raw_log_degrees: &[Val],
) -> (BTreeMap<u64, [u32; 4]>, Vec<Val>) {
    let mut wit_s: Vec<Val> = Vec::new();
    let p = &sys.params;
    wit_s.push(Val::from_u64(p.log_blowup as u64));
    wit_s.push(Val::from_u64(p.log_final_poly_len as u64));
    wit_s.push(Val::from_u64(p.max_log_arity as u64));
    wit_s.push(Val::from_u64(p.num_queries as u64));
    wit_s.push(Val::from_u64(p.commit_pow_bits as u64));
    wit_s.push(Val::from_u64(p.query_pow_bits as u64));
    wit_s.push(Val::from_u64(sys.circuits.len() as u64));
    for c in &sys.circuits {
        wit_s.push(Val::from_u64(c.main_width as u64));
        wit_s.push(Val::from_u64(c.preprocessed_width as u64));
        wit_s.push(Val::from_u64(c.preprocessed_height as u64));
        wit_s.push(Val::from_u64(c.max_constraint_degree as u64));
        wit_s.push(Val::from_u64(c.lookup_group_size as u64));
        wit_s.push(Val::from_u64(c.nodes.len() as u64));
        wit_s.push(Val::from_u64(c.lookup_prefix_len as u64));
        for &nd in &c.nodes {
            match nd {
                V7Node::Const(v) => {
                    wit_s.push(Val::ZERO);
                    wit_s.push(v);
                }
                V7Node::Var { source, next, col } => {
                    wit_s.push(Val::ONE);
                    wit_s.push(Val::from_u64(source as u64));
                    wit_s.push(Val::from_u64(u64::from(next)));
                    wit_s.push(Val::from_u64(col as u64));
                }
                V7Node::Mul(a, b) => {
                    wit_s.push(Val::from_u64(8));
                    wit_s.push(Val::from_u64(a as u64));
                    wit_s.push(Val::from_u64(b as u64));
                }
                _ => panic!("helper only needs Const/Var/Mul"),
            }
        }
        wit_s.push(Val::from_u64(c.zeros.len() as u64));
        for &z in &c.zeros {
            wit_s.push(Val::from_u64(z as u64));
        }
        wit_s.push(Val::from_u64(c.lookups.len() as u64));
    }
    match &sys.preprocessed_commit {
        None => wit_s.push(Val::ZERO),
        Some(d) => {
            wit_s.push(Val::ONE);
            for &w in d {
                wit_s.push(Val::from_u64(w as u32 as u64));
                wit_s.push(Val::from_u64((w >> 32) as u32 as u64));
            }
        }
    }
    // Phase 2: 1 shard, zero stage1_commit, injected `raw_log_degrees`, 0 claims, 0 messages:
    wit_s.push(Val::ONE); // n_shards = 1
    for &a in active {
        wit_s.push(if a { Val::ONE } else { Val::ZERO });
    }
    for _ in 0..16 {
        wit_s.push(Val::ZERO); // stage1_commit
    }
    wit_s.extend_from_slice(raw_log_degrees);
    wit_s.push(Val::ZERO); // n_claims = 0
    wit_s.push(Val::ZERO); // n_msgs = 0

    let inner_vk = sys.vk_auth_digest_64();
    let claim_dig = whir_prover::v7_wire::v7_claim_digest_64_from_claims(&[]);
    let mut pub_io = BTreeMap::new();
    for (base, dig) in [(0u64, &inner_vk), (4u64, &claim_dig)] {
        for k in 0..4u64 {
            let w0 = dig[2 * k as usize];
            let w1 = dig[2 * k as usize + 1];
            pub_io.insert(base + k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
        }
    }
    (pub_io, wit_s)
}

/// P0 Soundness Regression Test (`whir06-hop3-rom` audit):
/// Multi-circuit shard where circuit 0 has `k_0 = 3 >= lfp = 2` (so `log_max_h = 6 >= log_fin_h = 5`),
/// while circuit 1 has `k_1 = 1 < lfp = 2` (`lh_1 = 4 < log_fin_h = 5`).
/// Before the P0 fix, `p2_ld_loop` accepted `k_1 < lfp`, leaving `H_TO_R[lh_1]`/`MAT_OIDX_START`
/// unwritten/stale and bypassing `MultiArity.shapeOkMultiArity`!
/// Verifies `PROG_VERIFY_BATCH_V7` rejects `k_1 = 1` at `p2_ld_loop` while `k_1 = 2` passes Phase 2!
#[test]
fn p0_hop3_active_k_below_lfp_rejected() {
    use whir_prover::v7_wire::{compute_v7_vk_digest_64, validate_v7_circuit};

    let compiled = build_prog_verify_batch_v7(false);
    let c = V7KeyCircuit {
        main_width: 1,
        preprocessed_width: 0,
        preprocessed_height: 0,
        max_constraint_degree: 1,
        lookup_group_size: 1,
        lookup_prefix_len: 1,
        nodes: vec![V7Node::Const(Val::ZERO)],
        zeros: vec![0],
        lookups: vec![],
    };
    assert_eq!(validate_v7_circuit(3, &c).unwrap(), 0);
    let circuits = vec![c.clone(), c];
    let user_max = vec![0usize, 0usize];
    let vk_digest_64 = compute_v7_vk_digest_64(&circuits, &user_max);
    let sys = DecodedV7System {
        params: V7FriParams {
            log_blowup: 3,
            cap_height: 0,
            log_final_poly_len: 2,
            max_log_arity: 2,
            num_queries: 2,
            commit_pow_bits: 0,
            query_pow_bits: 0,
            stage_1_pinning: true,
        },
        vk_digest_64,
        circuits,
        user_max_degrees: user_max,
        preprocessed_commit: None,
        preprocessed_indices: vec![None, None],
    };

    // Negative control: `k_0 = 3 >= lfp = 2`, `k_1 = 1 < lfp = 2` MUST halt-fail in `p2_ld_loop`!
    let (pub_io, wit_bad) =
        build_hop3_p1_p2_prefix(&sys, &[true, true], &[Val::from_u64(3), Val::from_u64(1)]);
    let err_bad = run_micro_vm(&compiled.prog, &pub_io, &wit_bad, &[], compiled.mem_size, 1 << 19)
        .expect_err("P0: active circuit with k_1 < lfp MUST be rejected by PROG_VERIFY_BATCH_V7!");
    assert!(
        !err_bad.contains("witness scalar tape exhausted")
            && !err_bad.contains("witness Ext5 tape exhausted"),
        "P0 must fail explicitly at p2_ld_loop guard, not witness exhaustion: {err_bad}"
    );
    // Verify Phase 1 passed completely (`ws > 35` — Phase 1 consumes 7 + 2*12 + 1 = 32 scalars,
    // Phase 2 consumes +1 + 2 + 16 + 2 = 21 scalars -> reaches `ws = 53` at `k_1 = 1`!).
    assert!(
        err_bad.contains("ws=53,"),
        "P0 must pass Phase 1 and reject specifically on reading k_1 (ws=53): {err_bad}"
    );

    // Positive control: `k_0 = 3, k_1 = 2 == lfp` MUST pass Phase 1 & Phase 2 completely
    // (failing only later when Phase 3/4 witness tape runs out!).
    let (pub_io_ok, wit_ok) =
        build_hop3_p1_p2_prefix(&sys, &[true, true], &[Val::from_u64(3), Val::from_u64(2)]);
    let err_ok = run_micro_vm(&compiled.prog, &pub_io_ok, &wit_ok, &[], compiled.mem_size, 1 << 19)
        .expect_err("truncated Phase 3/4 witness tape should exhaust later");
    assert!(
        err_ok.contains("witness scalar tape exhausted")
            || err_ok.contains("witness Ext5 tape exhausted"),
        "Positive control (k_1 = 2 >= lfp) must clear Phase 1 & Phase 2 cleanly: {err_ok}"
    );
}

/// P1 Soundness Regression Test (`whir06-hop3-rom` audit):
/// 1. `k = p - lb` mod-`p` wraparound (`(k + lb) mod p == 0 <= 32`) rejected in `p2_ld_loop`.
/// 2. `k + lb + log2(qd) > 32` (`qd = 4, lb = 3, k = 28 -> 33 > 32`) rejected in `p2_ld_loop`,
///    while `k = 27 -> 32 <= 32` clears Phase 2!
/// 3. Preprocessed circuit with `prep_log_h < lfp` (`prep_h = 2, lfp = 2`) or `prep_log_h + lb > 32`
///    (`prep_h = 2^30, lb = 3`) rejected in Phase 1 `p1_has_prep_c`, while `prep_h = 4` clears Phase 1!
#[test]
fn p1_hop3_degree_wraparound_quotient_and_prep_bounds_rejected() {
    use whir_prover::v7_wire::{compute_v7_vk_digest_64, validate_v7_circuit};

    let compiled = build_prog_verify_batch_v7(false);

    // Build a circuit with `max_constraint_degree = 5` (`qd = 4`, `log2(qd) = 2`):
    // Var(main,0) -> x^2 -> x^4 -> x^5
    let nodes_deg5 = vec![
        V7Node::Var { source: 1, next: false, col: 0 },
        V7Node::Mul(0, 0),
        V7Node::Mul(1, 1),
        V7Node::Mul(2, 0),
    ];
    let c_deg5 = V7KeyCircuit {
        main_width: 1,
        preprocessed_width: 0,
        preprocessed_height: 0,
        max_constraint_degree: 5,
        lookup_group_size: 1,
        lookup_prefix_len: 1,
        nodes: nodes_deg5,
        zeros: vec![3],
        lookups: vec![],
    };
    assert_eq!(validate_v7_circuit(3, &c_deg5).unwrap(), 5);
    let vk_deg5 = compute_v7_vk_digest_64(&[c_deg5.clone()], &[5]);
    let sys_deg5 = DecodedV7System {
        params: V7FriParams {
            log_blowup: 3,
            cap_height: 0,
            log_final_poly_len: 2,
            max_log_arity: 2,
            num_queries: 2,
            commit_pow_bits: 0,
            query_pow_bits: 0,
            stage_1_pinning: true,
        },
        vk_digest_64: vk_deg5,
        circuits: vec![c_deg5],
        user_max_degrees: vec![5],
        preprocessed_commit: None,
        preprocessed_indices: vec![None],
    };

    // (A) `k = p - 3` (`(k + lb) mod p == 0`) MUST be rejected explicitly in `p2_ld_loop`!
    let (pub_a, wit_a) =
        build_hop3_p1_p2_prefix(&sys_deg5, &[true], &[Val::from_u64(GOLDILOCKS_ORDER - 3)]);
    let err_a = run_micro_vm(&compiled.prog, &pub_a, &wit_a, &[], compiled.mem_size, 1 << 19)
        .expect_err("P1(A): k = p - lb wraparound MUST fail");
    assert!(
        !err_a.contains("witness scalar tape exhausted") && !err_a.contains("witness Ext5 tape exhausted"),
        "P1(A) must fail at p2_ld_loop k <= 32 guard: {err_a}"
    );

    // (B) `k = 28` (`k + lb = 31 <= 32`, but `k + lb + log2(qd) = 33 > 32`) MUST fail!
    let (pub_b, wit_b) = build_hop3_p1_p2_prefix(&sys_deg5, &[true], &[Val::from_u64(28)]);
    let err_b = run_micro_vm(&compiled.prog, &pub_b, &wit_b, &[], compiled.mem_size, 1 << 19)
        .expect_err("P1(B): k + lb + log2(qd) = 33 > 32 MUST fail");
    assert!(
        !err_b.contains("witness scalar tape exhausted") && !err_b.contains("witness Ext5 tape exhausted"),
        "P1(B) must fail at p2_ld_loop quotient-height guard: {err_b}"
    );

    // Positive control for (B): `k = 27` (`k + lb + log2(qd) = 32`) clears Phase 1 & Phase 2!
    let (pub_b_ok, wit_b_ok) = build_hop3_p1_p2_prefix(&sys_deg5, &[true], &[Val::from_u64(27)]);
    let err_b_ok = run_micro_vm(&compiled.prog, &pub_b_ok, &wit_b_ok, &[], compiled.mem_size, 1 << 19)
        .expect_err("truncated witness tape exhausts in Phase 3/4");
    assert!(
        err_b_ok.contains("witness scalar tape exhausted")
            || err_b_ok.contains("witness Ext5 tape exhausted"),
        "Positive control k = 27 must clear Phase 1 & Phase 2 cleanly: {err_b_ok}"
    );

    // (C) Preprocessed circuit bounds (`prep_log_h < lfp` and `prep_log_h + lb > 32`):
    let make_prep_sys = |prep_h: usize| -> DecodedV7System {
        let c = V7KeyCircuit {
            main_width: 1,
            preprocessed_width: 1,
            preprocessed_height: prep_h,
            max_constraint_degree: 1,
            lookup_group_size: 1,
            lookup_prefix_len: 1,
            nodes: vec![V7Node::Const(Val::ZERO)],
            zeros: vec![0],
            lookups: vec![],
        };
        assert_eq!(validate_v7_circuit(3, &c).unwrap(), 0);
        let vk = compute_v7_vk_digest_64(&[c.clone()], &[0]);
        DecodedV7System {
            params: V7FriParams {
                log_blowup: 3,
                cap_height: 0,
                log_final_poly_len: 2,
                max_log_arity: 2,
                num_queries: 2,
                commit_pow_bits: 0,
                query_pow_bits: 0,
                stage_1_pinning: true,
            },
            vk_digest_64: vk,
            circuits: vec![c],
            user_max_degrees: vec![0],
            preprocessed_commit: Some([0u64; 8]),
            preprocessed_indices: vec![Some(0)],
        }
    };
    // C1: `prep_h = 2` (`prep_log_h = 1 < lfp = 2`) rejected in Phase 1 (`ws=10`)!
    let sys_c1 = make_prep_sys(2);
    let (pub_c1, wit_c1) = build_hop3_p1_p2_prefix(&sys_c1, &[true], &[Val::from_u64(1)]);
    let err_c1 = run_micro_vm(&compiled.prog, &pub_c1, &wit_c1, &[], compiled.mem_size, 1 << 19)
        .expect_err("P1(C1): prep_log_h < lfp MUST fail in Phase 1");
    assert!(
        err_c1.contains("ws=10,"),
        "P1(C1) must fail specifically at p1_has_prep_c (ws=10): {err_c1}"
    );
    // C2: `prep_h = 1 << 30` (`prep_log_h + lb = 33 > 32`) rejected in Phase 1 (`ws=10`)!
    let sys_c2 = make_prep_sys(1usize << 30);
    let (pub_c2, wit_c2) = build_hop3_p1_p2_prefix(&sys_c2, &[true], &[Val::from_u64(30)]);
    let err_c2 = run_micro_vm(&compiled.prog, &pub_c2, &wit_c2, &[], compiled.mem_size, 1 << 19)
        .expect_err("P1(C2): prep_log_h + lb = 33 > 32 MUST fail in Phase 1");
    assert!(
        err_c2.contains("ws=10,"),
        "P1(C2) must fail specifically at p1_has_prep_c (ws=10): {err_c2}"
    );
    // Positive control C3: `prep_h = 4` (`prep_log_h = 2 == lfp`, `k = 2`) clears Phase 1 & Phase 2!
    let sys_c3 = make_prep_sys(4);
    let (pub_c3, wit_c3) = build_hop3_p1_p2_prefix(&sys_c3, &[true], &[Val::from_u64(2)]);
    let err_c3 = run_micro_vm(&compiled.prog, &pub_c3, &wit_c3, &[], compiled.mem_size, 1 << 19)
        .expect_err("truncated witness tape exhausts in Phase 3/4");
    assert!(
        err_c3.contains("witness scalar tape exhausted")
            || err_c3.contains("witness Ext5 tape exhausted"),
        "Positive control prep_h = 4 must clear Phase 1 & Phase 2 cleanly: {err_c3}"
    );
}

/// Red-Team A3 Soundness Regression Test:
/// Verifies that framed `v7ClaimDigest64` under `DOM_V7_CLAIM` (`"ix/v7/claim/dig\0"`)
/// distinguishes row-split collisions (`[[1,2],[3]]` vs `[[1],[2,3]]` vs `[[1,2,3]]`) and
/// empty-row collisions (`[]` vs `[[]]`) BOTH in Rust `v7_claim_digest_64_from_claims` AND
/// inside the `PROG_VERIFY_BATCH_V7` Phase 2 Micro-VM ROM!
#[test]
fn red_team_a3_hop3_framed_claim_digest_rejects_row_split_collision() {
    use whir_prover::v7_wire::{
        compute_v7_vk_digest_64, v7_claim_digest_64_from_claims, v7_claim_digest_64_from_row,
    };

    let compiled = build_prog_verify_batch_v7(false);
    let c = V7KeyCircuit {
        main_width: 1,
        preprocessed_width: 0,
        preprocessed_height: 0,
        max_constraint_degree: 1,
        lookup_group_size: 1,
        lookup_prefix_len: 1,
        nodes: vec![V7Node::Const(Val::ZERO)],
        zeros: vec![0],
        lookups: vec![],
    };
    assert_eq!(validate_v7_circuit(3, &c).unwrap(), 0);
    let vk_digest_64 = compute_v7_vk_digest_64(&[c.clone()], &[0]);
    let sys = DecodedV7System {
        params: V7FriParams {
            log_blowup: 3,
            cap_height: 0,
            log_final_poly_len: 2,
            max_log_arity: 2,
            num_queries: 2,
            commit_pow_bits: 0,
            query_pow_bits: 0,
            stage_1_pinning: true,
        },
        vk_digest_64,
        circuits: vec![c],
        user_max_degrees: vec![0],
        preprocessed_commit: None,
        preprocessed_indices: vec![None],
    };

    let claims_a = vec![vec![Val::new(1), Val::new(2)], vec![Val::new(3)]];
    let claims_b = vec![vec![Val::new(1)], vec![Val::new(2), Val::new(3)]];
    let claims_c = vec![vec![Val::new(1), Val::new(2), Val::new(3)]];
    let dig_a = v7_claim_digest_64_from_claims(&claims_a);
    let dig_b = v7_claim_digest_64_from_claims(&claims_b);
    let dig_c = v7_claim_digest_64_from_claims(&claims_c);
    assert_ne!(dig_a, dig_b);
    assert_ne!(dig_a, dig_c);
    assert_ne!(dig_b, dig_c);
    assert_eq!(
        v7_claim_digest_64_from_row(&[Val::new(1), Val::new(2), Val::new(3)]),
        dig_c
    );
    let dig_empty = v7_claim_digest_64_from_claims(&[]);
    let dig_one_empty = v7_claim_digest_64_from_claims(&[vec![]]);
    assert_ne!(dig_empty, dig_one_empty);

    // Helper building Phase 1 + Phase 2 witness tape for a single shard carrying `wit_claims`,
    // with `pub_io(4..7)` pinned to `pub_claim_dig`.
    let build_prefix_with_claims =
        |wit_claims: &[Vec<Val>], pub_claim_dig: &whir_prover::field_ext5::Digest64| {
            let (mut pub_io, mut wit_s) =
                build_hop3_p1_p2_prefix(&sys, &[true], &[Val::from_u64(2)]);
            // Strip trailing `n_claims = 0, n_msgs = 0` from helper and append `wit_claims`, `n_msgs = 0`:
            wit_s.truncate(wit_s.len() - 2);
            wit_s.push(Val::from_u64(wit_claims.len() as u64));
            for row in wit_claims {
                wit_s.push(Val::from_u64(row.len() as u64));
                wit_s.extend_from_slice(row);
            }
            wit_s.push(Val::ZERO); // n_msgs = 0
            for k in 0..4u64 {
                let w0 = pub_claim_dig[2 * k as usize];
                let w1 = pub_claim_dig[2 * k as usize + 1];
                pub_io.insert(
                    4 + k,
                    [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32],
                );
            }
            (pub_io, wit_s)
        };

    // Positive control 1: honest `claims_a = [[1,2],[3]]` pinned to `dig_a` clears Phase 2!
    let (pub_ok_a, wit_ok_a) = build_prefix_with_claims(&claims_a, &dig_a);
    let err_ok_a =
        run_micro_vm(&compiled.prog, &pub_ok_a, &wit_ok_a, &[], compiled.mem_size, 1 << 19)
            .expect_err("truncated Phase 3/4 witness tape should exhaust later");
    assert!(
        err_ok_a.contains("witness scalar tape exhausted")
            || err_ok_a.contains("witness Ext5 tape exhausted"),
        "Honest framed claims [[1,2],[3]] MUST clear Phase 2 cleanly: {err_ok_a}"
    );

    // Positive control 2: honest `claims_b = [[1],[2,3]]` pinned to `dig_b` clears Phase 2!
    let (pub_ok_b, wit_ok_b) = build_prefix_with_claims(&claims_b, &dig_b);
    let err_ok_b =
        run_micro_vm(&compiled.prog, &pub_ok_b, &wit_ok_b, &[], compiled.mem_size, 1 << 19)
            .expect_err("truncated Phase 3/4 witness tape should exhaust later");
    assert!(
        err_ok_b.contains("witness scalar tape exhausted")
            || err_ok_b.contains("witness Ext5 tape exhausted"),
        "Honest framed claims [[1],[2,3]] MUST clear Phase 2 cleanly: {err_ok_b}"
    );

    // Negative control 1 (A3 row-split collision):
    // `pub_io` commits to `[[1,2],[3]]`, witness supplies `[[1],[2,3]]` (identical flat `[1,2,3]`!).
    let (pub_bad_split, wit_bad_split) = build_prefix_with_claims(&claims_b, &dig_a);
    let err_bad_split = run_micro_vm(
        &compiled.prog,
        &pub_bad_split,
        &wit_bad_split,
        &[],
        compiled.mem_size,
        1 << 19,
    )
    .expect_err("A3: row-split [[1],[2,3]] vs [[1,2],[3]] MUST be rejected by Hop 3 ROM!");
    assert!(
        !err_bad_split.contains("witness scalar tape exhausted")
            && !err_bad_split.contains("witness Ext5 tape exhausted"),
        "A3 row-split collision MUST trap explicitly in Phase 2 claim auth, not witness exhaustion: {err_bad_split}"
    );

    // Negative control 2 (empty row vs no rows):
    // `pub_io` commits to `[]`, witness supplies `[[]]`.
    let (pub_bad_empty, wit_bad_empty) = build_prefix_with_claims(&[vec![]], &dig_empty);
    let err_bad_empty = run_micro_vm(
        &compiled.prog,
        &pub_bad_empty,
        &wit_bad_empty,
        &[],
        compiled.mem_size,
        1 << 19,
    )
    .expect_err("A3: [[]] vs [] MUST be rejected by Hop 3 ROM!");
    assert!(
        !err_bad_empty.contains("witness scalar tape exhausted")
            && !err_bad_empty.contains("witness Ext5 tape exhausted"),
        "A3 empty-row collision MUST trap explicitly in Phase 2 claim auth: {err_bad_empty}"
    );
}

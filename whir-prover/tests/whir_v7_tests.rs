use std::collections::HashSet;

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use whir_prover::field_ext5::{
    EXT5_ZETA1, Ext5, GOLDILOCKS_ORDER, Val, ext5_from_base, ext5_from_coeffs, ext5_from_le_bytes,
    ext5_to_le_bytes, horner_eval, univariate_to_ml_point, val_from_le_bytes, val_to_le_bytes,
};
use whir_prover::merkle::{MerkleTree, random_salt_seed, verify_pruned_opening};
use whir_prover::sumcheck::{ZookMaskPoly, eq_eval, eq_table, mle_eval, pow_weight_eval};
use whir_prover::transcript::{WhirChallenger, WhirDomain};
use whir_prover::whir::{WhirParams, prove_whir, verify_whir};
use whir_prover::wire::{HEADER_TRANSPARENT, HEADER_ZK, ProofReader, WireError};
use whir_prover::zook::{prove_whir_zk, prove_whir_zk_odd_coset, verify_whir_zk, verify_whir_zk_odd_coset};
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
    assert_eq!(val_from_le_bytes(&val_to_le_bytes(Val::new(42))).unwrap(), Val::new(42));
}

#[test]
fn univariate_ml_and_pow_weight_identities() {
    let m = 5usize;
    let n = 1usize << m;
    let coeffs: Vec<Ext5> = (0..n)
        .map(|i| ext5_from_coeffs([Val::from_u64(i as u64 + 1), Val::from_u64(2 * i as u64), Val::ZERO, Val::ZERO, Val::ZERO]))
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
    assert_eq!(eq_r.iter().enumerate().map(|(i, &e)| e * z.exp_u64(i as u64)).fold(Ext5::ZERO, |a, b| a + b), pow_weight_eval(z, &r));
    assert_eq!(eq_eval(&r, &r), eq_r.iter().enumerate().map(|(i, &e)| e * eq_r[i]).fold(Ext5::ZERO, |a, b| a + b));

    let g = ZookMaskPoly::sample_csprng(4, 2);
    let mut brute = Ext5::ZERO;
    for i in 0..16usize {
        let b: Vec<Ext5> = (0..4).map(|j| if ((i >> j) & 1) == 1 { Ext5::ONE } else { Ext5::ZERO }).collect();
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
    let mut c2 = WhirChallenger::new(b"test-seed");
    c1.observe_tagged_ext5(WhirDomain::Ood, ext5_from_base(Val::new(123)));
    c2.observe_tagged_ext5(WhirDomain::Ood, ext5_from_base(Val::new(123)));
    let a = c1.sample_ext5();
    let b = c2.sample_ext5();
    assert_eq!(a, b);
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
    let (vr, vt) = verify_whir(&params, &pf_cut, &pt).unwrap();
    assert_eq!((vr, vt), (root_cut, tgt_cut));

    let (zk_pf, zk_root, zk_wt, _zk_mt, _) = prove_whir_zk(&params, &cols, &pt, true);
    let (zvr, zvwt, _zvmt) = verify_whir_zk(&params, &zk_pf, &pt).unwrap();
    assert_eq!((zvr, zvwt), (zk_root, zk_wt));
    assert_eq!(&zk_pf[..4], &HEADER_ZK);

    let (zk2_pf, zk2_root, zk2_wt, _, _) = prove_whir_zk_odd_coset(&params, &cols, &pt, true);
    let (z2r, z2wt, _) = verify_whir_zk_odd_coset(&params, &zk2_pf, &pt).unwrap();
    assert_eq!((z2r, z2wt), (zk2_root, zk2_wt));
}

#[test]
fn whir_tamper_rejection_every_field() {
    let params = WhirParams::small_test(8);
    let cols = sample_cols(params.log_n, params.num_cols, 19);
    let pt = sample_point(params.log_n, 77);
    let (proof, _, _, _, stats) = prove_whir_zk(&params, &cols, &pt, true);

    // 1. Header version `[0x01, 0x00]`.
    let mut bad = proof.clone();
    bad[2] = 0x01;
    bad[3] = 0x00;
    assert!(matches!(
        verify_whir_zk(&params, &bad, &pt),
        Err(WireError::InvalidHeader { .. })
    ));

    // 2. Header mode byte (transparent header passed to ZK verifier).
    let mut bad = proof.clone();
    bad[1] = 0x04;
    assert!(matches!(
        verify_whir_zk(&params, &bad, &pt),
        Err(WireError::InvalidHeader { .. })
    ));

    // 3. Round-0 root (bytes 4..68).
    let mut bad = proof.clone();
    bad[4] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 4. maskTarget (bytes 68..108).
    let mut bad = proof.clone();
    bad[68] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 5. witness target (bytes 108..148).
    let mut bad = proof.clone();
    bad[108] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 6. Round-0 OOD eval (bytes 148..188).
    let mut bad = proof.clone();
    bad[148] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 7. Sumcheck round-0 c0 coeff (bytes 228..268).
    let mut bad = proof.clone();
    bad[228] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 8. PoW nonce (right after round-0 next_root + 2 oods).
    let r0_pow_off = 4 + 64 + 40 + 40 + 2 * 40 + 3 * 80 + 64 + 2 * 40;
    let mut bad = proof.clone();
    bad[r0_pow_off] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 9. Residual coeff (in last round front section).
    let res_off = 4 + stats.front_bytes - (4 * 80) - 8 - stats.residual_bytes;
    let mut bad = proof.clone();
    bad[res_off] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 10. ZK salt (very last 64 bytes of proof!).
    let mut bad = proof.clone();
    let last = bad.len() - 1;
    bad[last] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 11. Leaf data (just before the last 64 B salt!).
    let mut bad = proof.clone();
    let leaf_byte = bad.len() - 65;
    bad[leaf_byte] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 12. Merkle sibling (start of openings section).
    let mut bad = proof.clone();
    let sib_byte = 4 + stats.front_bytes + 4;
    bad[sib_byte] ^= 1;
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 13. Trailing byte.
    let mut bad = proof.clone();
    bad.push(0xAA);
    assert!(verify_whir_zk(&params, &bad, &pt).is_err());

    // 14. Truncated proof.
    let bad = &proof[..proof.len() - 1];
    assert!(verify_whir_zk(&params, bad, &pt).is_err());
}

#[test]
fn presets_validate_and_hop4_air_roundtrip_and_reject() {
    let v7j = WhirParams::v7_j_2p20(28);
    let cdhz = WhirParams::cdhz25_2p20(28);
    v7j.validate().unwrap();
    cdhz.validate().unwrap();
    assert_eq!(v7j.log_leaves_at_round(0), 22);
    assert_eq!(v7j.log_leaves_at_round(3), 19);
    assert_eq!(v7j.log_inv_rate_at_round(3), 11);

    let params = WhirParams {
        log_n: 10,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 4,
        ood_samples: 2,
        query_pow_bits: 8,
        queries: vec![12, 8],
    };
    let inst = Hop4Instance { params };
    let wit = Hop4Witness::generate_valid(10, 20);

    let (tp, tr, _) = prove_hop4_transparent(&inst, &wit);
    assert_eq!(verify_hop4_transparent(&inst, &tp).unwrap().0, tr);

    let (zp, zr, _) = prove_hop4_zk(&inst, &wit);
    assert_eq!(verify_hop4_zk(&inst, &zp).unwrap().0, zr);

    // Tamper proof trailing byte.
    let mut bad = zp.clone();
    bad.push(0);
    assert!(verify_hop4_zk(&inst, &bad).is_err());

    // Tamper witness gate output: verifier must reject invalid AIR constraint.
    let mut bad_wit = wit;
    bad_wit.cols[8][5] += Val::ONE;
    let (bad_pf, _, _) = prove_hop4_transparent(&inst, &bad_wit);
    assert!(verify_hop4_transparent(&inst, &bad_pf).is_err());
}

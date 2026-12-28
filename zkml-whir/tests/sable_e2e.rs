//! End-to-end correctness & adversarial 1-bit tamper test suite for `zkml-whir`
//! (Track C: "Verified Sable" — WeightCommit, ThalerSumcheck, Batched QKV, JaggedPCS).

use p3_field::PrimeCharacteristicRing;
use whir_prover::field_ext5::{Ext5, Val, ext5_from_coeffs};
use whir_prover::sumcheck::{eq_eval, eq_table};
use zkml_whir::{
    JaggedCommitment, SecurityPreset, TensorBlobError, WeightBindingCert, WeightCommitment,
    WeightDType, b2m16_root, compute_matmul_goldilocks, decode_fp8_e4m3fn_scaled,
    decode_tensor_blob_v1_2d, decode_weights_to_goldilocks, encode_tensor_blob_v1_2d,
    fp8_e4m3fn_to_val, int8_to_val, jagged_piece_eval, ml_whir_params, pad_matrix_row_major,
    prove_batched_qkv_matmul, prove_jagged_eval, prove_thaler_matmul_open,
    prove_thaler_matmul_private, verify_batched_qkv_matmul, verify_jagged_eval,
    verify_open_weight_mle, verify_private_weight_zook, verify_thaler_matmul_open,
    verify_thaler_matmul_private, verify_weight_binding_against_blob, verify_weight_binding_cert,
    MultiWeightCommitment,
};

fn deterministic_ext5(seed: u64) -> Ext5 {
    ext5_from_coeffs([
        Val::from_u64(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1)),
        Val::from_u64(seed.wrapping_mul(0xBF58_476D_1CE4_E5B9).wrapping_add(3)),
        Val::from_u64(seed.wrapping_mul(0x94D0_49BB_1331_11EB).wrapping_add(7)),
        Val::from_u64(seed.wrapping_mul(0xD6E8_FEB8_6659_FD93).wrapping_add(11)),
        Val::from_u64(seed.wrapping_mul(0xA5A3_564E_27F8_862D).wrapping_add(17)),
    ])
}

fn deterministic_point(len: usize, base: u64) -> Vec<Ext5> {
    (0..len)
        .map(|i| deterministic_ext5(base + i as u64))
        .collect()
}

fn deterministic_int8_bytes(len: usize, seed: u64) -> Vec<u8> {
    (0..len)
        .map(|i| {
            let x = (i as u64).wrapping_mul(37).wrapping_add(seed.wrapping_mul(13));
            ((x % 251) as i16 - 125) as i8 as u8
        })
        .collect()
}

fn deterministic_fp8_bytes(len: usize, seed: u64) -> Vec<u8> {
    (0..len)
        .map(|i| {
            let mut b = ((i as u64).wrapping_mul(53).wrapping_add(seed.wrapping_mul(19)) & 0xFF) as u8;
            if b == 0x7F || b == 0xFF {
                b = 0x38; // 1.0 in OCP FP8 E4M3FN
            }
            b
        })
        .collect()
}

#[test]
fn test_tensor_blob_v1_and_fp8_nan_rejection() {
    let payload = deterministic_fp8_bytes(32 * 16, 1);
    let blob = encode_tensor_blob_v1_2d(WeightDType::Fp8E4m3fn, 32, 16, &payload).unwrap();
    assert_eq!(&blob[0..4], &[0xE9, 0x14, 0x00, 0x06]);
    let decoded = decode_tensor_blob_v1_2d(&blob).unwrap();
    assert_eq!(decoded.dtype, WeightDType::Fp8E4m3fn);
    assert_eq!(decoded.rows, 32);
    assert_eq!(decoded.cols, 16);
    assert_eq!(decoded.payload, payload);

    // Reject FP8 NaN bytes (0x7F and 0xFF) fail-closed.
    assert_eq!(decode_fp8_e4m3fn_scaled(0x7F), None);
    assert_eq!(decode_fp8_e4m3fn_scaled(0xFF), None);
    assert_eq!(fp8_e4m3fn_to_val(0x7F), None);
    assert_eq!(fp8_e4m3fn_to_val(0xFF), None);
    // Max finite OCP FP8 E4M3FN is 0x7E = +448 -> 448 * 512 = 229376.
    assert_eq!(decode_fp8_e4m3fn_scaled(0x7E), Some(229_376));
    assert_eq!(decode_fp8_e4m3fn_scaled(0xFE), Some(-229_376));

    let mut bad_nan = payload.clone();
    bad_nan[7] = 0x7F;
    assert!(matches!(
        encode_tensor_blob_v1_2d(WeightDType::Fp8E4m3fn, 32, 16, &bad_nan),
        Err(TensorBlobError::NonFiniteFp8NaN { index: 7, byte: 0x7F })
    ));

    // Tamper header, pad byte, trailing byte -> fail closed.
    let mut bad_pad = blob.clone();
    bad_pad[40] = 1;
    assert_eq!(
        decode_tensor_blob_v1_2d(&bad_pad),
        Err(TensorBlobError::NonZeroAlignmentPad)
    );
    let mut bad_trail = blob.clone();
    bad_trail.push(0);
    assert_eq!(
        decode_tensor_blob_v1_2d(&bad_trail),
        Err(TensorBlobError::TrailingBytes(1))
    );
}

#[test]
fn test_weight_commit_non_depleting_open_private_and_b2m16_binding() {
    let rows = 16;
    let cols = 16;
    let payload = deterministic_fp8_bytes(rows * cols, 7);
    let (comm, blob) = WeightCommitment::commit_typed_matrix(
        WeightDType::Fp8E4m3fn,
        rows,
        cols,
        &payload,
        SecurityPreset::FastTest,
        true,
    )
    .unwrap();
    let root_w = comm.root();

    // 1. Multiple independent open-weight queries against the EXACT SAME offline `C_W`.
    for q in 0..4u64 {
        let pt = deterministic_point(comm.params().log_n, 100 + q * 31);
        let (proof, val, _stats) = comm.open_weight_mle(&pt, true);
        verify_open_weight_mle(comm.params(), &root_w, &pt, val, &proof)
            .expect("open-weight opening must accept");

        // Adversarial 1-bit tamper tests on open-weight opening.
        assert!(verify_open_weight_mle(comm.params(), &root_w, &pt, val + Ext5::ONE, &proof).is_err());
        let mut bad_root = root_w;
        bad_root[0] ^= 1;
        assert!(verify_open_weight_mle(comm.params(), &bad_root, &pt, val, &proof).is_err());
        let mut flipped = proof.clone();
        flipped[4 + 10] ^= 1; // flip root0 byte
        assert!(verify_open_weight_mle(comm.params(), &root_w, &pt, val, &flipped).is_err());
        let mut flipped_tail = proof.clone();
        let last = flipped_tail.len() - 1;
        flipped_tail[last] ^= 1; // flip Merkle opening byte
        assert!(verify_open_weight_mle(comm.params(), &root_w, &pt, val, &flipped_tail).is_err());
        let mut trailing = proof.clone();
        trailing.push(0);
        assert!(verify_open_weight_mle(comm.params(), &root_w, &pt, val, &trailing).is_err());
    }

    // 2. Multiple independent private-weight ZOOK openings against the EXACT SAME `C_W`:
    //    verify fresh `root_m` and fresh blinded target `u_W` every query!
    let pt_same = deterministic_point(comm.params().log_n, 500);
    let (p1, rm1, rho1, u1, _) = comm.open_private_weight_zook(&pt_same, true);
    let (p2, rm2, rho2, u2, _) = comm.open_private_weight_zook(&pt_same, true);
    assert_ne!(rm1, rm2, "fresh per-query mask root must differ across queries");
    assert_ne!(u1, u2, "blinded ZOOK evaluation must be freshly randomized even at the same point!");
    let (vrm1, vrho1, vu1) =
        verify_private_weight_zook(comm.params(), &root_w, &pt_same, None, &p1)
            .expect("private ZOOK opening 1 must accept");
    assert_eq!((vrm1, vrho1, vu1), (rm1, rho1, u1));
    let (vrm2, vrho2, vu2) =
        verify_private_weight_zook(comm.params(), &root_w, &pt_same, None, &p2)
            .expect("private ZOOK opening 2 must accept");
    assert_eq!((vrm2, vrho2, vu2), (rm2, rho2, u2));

    // Tamper private ZOOK opening: flip blinded_target, root_w, root_m, Merkle byte, trailing byte.
    for byte_idx in [4, 70, 140, p1.len() - 1] {
        let mut bad = p1.clone();
        bad[byte_idx] ^= 1;
        assert!(
            verify_private_weight_zook(comm.params(), &root_w, &pt_same, None, &bad).is_err(),
            "tamper at byte {byte_idx} must REJECT"
        );
    }
    let mut bad_trail = p1.clone();
    bad_trail.push(0x42);
    assert!(verify_private_weight_zook(comm.params(), &root_w, &pt_same, None, &bad_trail).is_err());

    // 3. `B2M16 ↔ CertiWHIR` offline binding certificate + `TensorBlobV1` audit.
    let cert = comm
        .create_binding_cert(WeightDType::Fp8E4m3fn, &blob, true)
        .unwrap();
    assert_eq!(cert.b2m16_root, b2m16_root(&blob));
    let cert_bytes = cert.to_bytes();
    let rt = WeightBindingCert::from_bytes(&cert_bytes).unwrap();
    assert_eq!(rt.b2m16_root, cert.b2m16_root);
    verify_weight_binding_cert(comm.params(), &cert_bytes)
        .expect("fast binding cert verify must accept");
    verify_weight_binding_against_blob(comm.params(), &cert_bytes, &blob)
        .expect("full TensorBlobV1 binding audit must accept");

    // 1-bit flip in raw TensorBlobV1 payload -> MUST REJECT!
    let mut bad_blob = blob.clone();
    let idx = bad_blob.len() - 5;
    bad_blob[idx] ^= 1;
    assert!(verify_weight_binding_against_blob(comm.params(), &cert_bytes, &bad_blob).is_err());

    // 1-bit flip in cert eval_at_z_bind -> MUST REJECT!
    let mut bad_cert = cert_bytes.clone();
    bad_cert[170] ^= 1;
    assert!(verify_weight_binding_cert(comm.params(), &bad_cert).is_err());
}

#[test]
fn test_thaler_matmul_open_and_private_with_adversarial_tampers() {
    let (m, k, n) = (16, 16, 16);
    let a_bytes = deterministic_int8_bytes(m * k, 3);
    let w_bytes = deterministic_int8_bytes(k * n, 11);
    let a_vals: Vec<Val> = a_bytes.iter().map(|&b| int8_to_val(b as i8)).collect();
    let w_vals: Vec<Val> = w_bytes.iter().map(|&b| int8_to_val(b as i8)).collect();
    let c_vals = compute_matmul_goldilocks(&a_vals, &w_vals, m, k, n);

    let (w_comm, _blob) = WeightCommitment::commit_typed_matrix(
        WeightDType::Int8,
        k,
        n,
        &w_bytes,
        SecurityPreset::FastTest,
        true,
    )
    .unwrap();
    let root_w = w_comm.root();

    // Open-weight Thaler matmul prove & verify.
    let (open_proof, _open_stats) =
        prove_thaler_matmul_open(&a_vals, &w_comm, &c_vals, m, k, n, true);
    verify_thaler_matmul_open(
        w_comm.params(),
        &a_vals,
        &c_vals,
        m,
        k,
        n,
        &root_w,
        &open_proof.bytes,
    )
    .expect("open Thaler matmul must accept");

    // Tamper output `C` by +1 -> REJECT!
    let mut bad_c = c_vals.clone();
    bad_c[5] += Val::ONE;
    assert!(verify_thaler_matmul_open(
        w_comm.params(),
        &a_vals,
        &bad_c,
        m,
        k,
        n,
        &root_w,
        &open_proof.bytes,
    )
    .is_err());

    // Tamper weight commitment root -> REJECT!
    let mut bad_root = root_w;
    bad_root[3] ^= 1;
    assert!(verify_thaler_matmul_open(
        w_comm.params(),
        &a_vals,
        &c_vals,
        m,
        k,
        n,
        &bad_root,
        &open_proof.bytes,
    )
    .is_err());

    // Tamper sumcheck round coeff & WHIR proof byte -> REJECT!
    for off in [8usize, 60, open_proof.bytes.len() - 3] {
        let mut bad_p = open_proof.bytes.clone();
        bad_p[off] ^= 1;
        assert!(verify_thaler_matmul_open(
            w_comm.params(),
            &a_vals,
            &c_vals,
            m,
            k,
            n,
            &root_w,
            &bad_p,
        )
        .is_err());
    }

    // Private-weight blinded `ZOOK` Thaler matmul prove & verify.
    let (priv_proof, _priv_stats) =
        prove_thaler_matmul_private(&a_vals, &w_comm, &c_vals, m, k, n, true);
    verify_thaler_matmul_private(
        w_comm.params(),
        &a_vals,
        &c_vals,
        m,
        k,
        n,
        &root_w,
        &priv_proof.bytes,
    )
    .expect("private ZOOK Thaler matmul must accept");

    // Re-run private proof on the same matrix: blinded `u_w` and `delta` MUST differ!
    let (priv_proof2, _) = prove_thaler_matmul_private(&a_vals, &w_comm, &c_vals, m, k, n, true);
    assert_ne!(priv_proof.root_m, priv_proof2.root_m);
    assert_ne!(priv_proof.u_w, priv_proof2.u_w);

    // Tamper private proof (C, root_m, delta, sumcheck, WHIR tail) -> ALL REJECT!
    assert!(verify_thaler_matmul_private(
        w_comm.params(),
        &a_vals,
        &bad_c,
        m,
        k,
        n,
        &root_w,
        &priv_proof.bytes,
    )
    .is_err());
    for off in [10usize, 50, 120, 200, priv_proof.bytes.len() - 2] {
        let mut bad_p = priv_proof.bytes.clone();
        bad_p[off] ^= 1;
        assert!(verify_thaler_matmul_private(
            w_comm.params(),
            &a_vals,
            &c_vals,
            m,
            k,
            n,
            &root_w,
            &bad_p,
        )
        .is_err());
    }
}

#[test]
fn test_batched_qkv_matmul_and_tamper_rejection() {
    let (m, k, n) = (16, 32, 32);
    let x_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &deterministic_fp8_bytes(m * k, 1)).unwrap();
    let wq_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &deterministic_fp8_bytes(k * n, 2)).unwrap();
    let wk_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &deterministic_fp8_bytes(k * n, 3)).unwrap();
    let wv_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &deterministic_fp8_bytes(k * n, 4)).unwrap();

    let q_out = compute_matmul_goldilocks(&x_vals, &wq_vals, m, k, n);
    let k_out = compute_matmul_goldilocks(&x_vals, &wk_vals, m, k, n);
    let v_out = compute_matmul_goldilocks(&x_vals, &wv_vals, m, k, n);

    let (wq_pad, lk, ln) = pad_matrix_row_major(&wq_vals, k, n);
    let (wk_pad, _, _) = pad_matrix_row_major(&wk_vals, k, n);
    let (wv_pad, _, _) = pad_matrix_row_major(&wv_vals, k, n);
    let params = ml_whir_params(lk + ln, 3, SecurityPreset::FastTest);
    let w_multi = MultiWeightCommitment::commit(params, vec![wq_pad, wk_pad, wv_pad], true);

    let ys: [&[Val]; 3] = [&q_out, &k_out, &v_out];
    let (proof, stats) = prove_batched_qkv_matmul(&x_vals, &w_multi, &ys, m, k, n, true);
    assert_eq!(stats.num_matrices, 3);
    verify_batched_qkv_matmul(
        &w_multi.params,
        &x_vals,
        &ys,
        m,
        k,
        n,
        &w_multi.root,
        &proof.bytes,
    )
    .expect("batched QKV matmul must accept");

    // Flip 1 entry in K output -> MUST REJECT!
    let mut bad_k = k_out.clone();
    bad_k[17] += Val::ONE;
    let bad_ys: [&[Val]; 3] = [&q_out, &bad_k, &v_out];
    assert!(verify_batched_qkv_matmul(
        &w_multi.params,
        &x_vals,
        &bad_ys,
        m,
        k,
        n,
        &w_multi.root,
        &proof.bytes,
    )
    .is_err());
}

#[test]
fn test_jagged_pcs_branching_program_and_e2e_tamper() {
    // 1. Direct brute-force cross-check of `jagged_piece_eval` across edge cases:
    //    non-power-of-2 heights (254, 17, 1, 300), arbitrary offsets, and full 2^m!
    let m_dense = 10usize;
    let r_dense = deterministic_point(m_dense, 777);
    let eq_r = eq_table(&r_dense);
    for (offset, height) in [(0usize, 1usize), (0, 254), (254, 17), (271, 508), (779, 245), (0, 1024)] {
        let log_h = height.next_power_of_two().trailing_zeros() as usize;
        let z_tbl = deterministic_point(log_h, 900 + offset as u64);
        let eq_z = eq_table(&z_tbl);
        let mut brute = Ext5::ZERO;
        for r in 0..height {
            brute += eq_z[r] * eq_r[offset + r];
        }
        let fast = jagged_piece_eval(&r_dense, &z_tbl, offset, height);
        assert_eq!(fast, brute, "jagged_piece_eval mismatch for ({offset}, {height})");
    }
    // Check full-table edge case `offset = 0, height = 2^m` equals `eq_eval(r_dense, z_tbl)`.
    let z_full = deterministic_point(m_dense, 1234);
    assert_eq!(
        jagged_piece_eval(&r_dense, &z_full, 0, 1 << m_dense),
        eq_eval(&r_dense, &z_full)
    );

    // 2. Full Jagged PCS commit + prove + verify over realistic ML heterogeneous stack:
    //    254-row Fp8QuireLut + 256-row int8_range + 512-row exp LUT + 300-elem bias + 768-elem slice!
    let heights = [254usize, 256, 512, 300, 768];
    let tables: Vec<Vec<Val>> = heights
        .iter()
        .enumerate()
        .map(|(ti, &h)| {
            (0..h)
                .map(|r| Val::from_u64((ti as u64 + 1) * 1009 + r as u64 * 17))
                .collect()
        })
        .collect();
    let comm = JaggedCommitment::commit(tables, SecurityPreset::FastTest, true).unwrap();
    let (jagged_cells, sum_pow2, rect_cells) = comm.layout.padding_comparison();
    assert_eq!(comm.layout.total_len, 254 + 256 + 512 + 300 + 768);
    assert!(jagged_cells <= rect_cells);
    assert!(sum_pow2 >= comm.layout.total_len);

    let points: Vec<Vec<Ext5>> = (0..heights.len())
        .map(|i| deterministic_point(comm.layout.table_log_height(i), 2000 + i as u64 * 50))
        .collect();
    let (claims, proof, _stats) = prove_jagged_eval(&comm, &points, true).unwrap();
    let root_dense = comm.root();
    verify_jagged_eval(comm.params(), &comm.layout, &root_dense, &claims, &proof.bytes)
        .expect("Jagged PCS opening must accept");

    // Adversarial tampers: claim value, table height, sumcheck byte, WHIR byte, trailing byte.
    let mut bad_claims = claims.clone();
    bad_claims[2].value += Ext5::ONE;
    assert!(
        verify_jagged_eval(comm.params(), &comm.layout, &root_dense, &bad_claims, &proof.bytes)
            .is_err()
    );
    let mut bad_layout = comm.layout.clone();
    bad_layout.heights[0] -= 1;
    assert!(
        verify_jagged_eval(comm.params(), &bad_layout, &root_dense, &claims, &proof.bytes).is_err()
    );
    for off in [8usize, 100, proof.bytes.len() - 2] {
        let mut bad_p = proof.bytes.clone();
        bad_p[off] ^= 1;
        assert!(verify_jagged_eval(
            comm.params(),
            &comm.layout,
            &root_dense,
            &claims,
            &bad_p
        )
        .is_err());
    }
    let mut trail = proof.bytes.clone();
    trail.push(0);
    assert!(verify_jagged_eval(comm.params(), &comm.layout, &root_dense, &claims, &trail).is_err());
}

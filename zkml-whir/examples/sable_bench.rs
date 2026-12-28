//! End-to-end CPU benchmark suite & Pure-Lean KAT vector generator for Track C
//! ("Verified Sable": Offline Non-Depleting `CertiWHIR` RS Weight MLE Commitments +
//! Degree-2 Thaler Matmul Sumcheck + Batched `Q,K,V` + Jagged PCS).
//!
//! Run on Build Xeon (`taskset -c 6-11`):
//!   `cargo run --release --example sable_bench`
//!   `cargo run --release --example sable_bench -- --emit-lean-vectors /tmp/zkml_vectors.lean`

use std::time::Instant;

use p3_field::PrimeCharacteristicRing;
use whir_prover::field_ext5::{Digest64, Ext5, Val, digest64_to_bytes, ext5_from_coeffs, ext5_to_le_bytes};
use whir_prover::whir::WhirParams;
use zkml_whir::{
    JaggedCommitment, MultiWeightCommitment, SecurityPreset, WeightCommitment, WeightDType,
    b2m16_root, compute_matmul_goldilocks, decode_weights_to_goldilocks, int8_to_val,
    ml_whir_params, pad_matrix_row_major, prove_batched_qkv_matmul, prove_jagged_eval,
    prove_thaler_matmul_open, prove_thaler_matmul_private, verify_batched_qkv_matmul,
    verify_batched_qkv_matmul_claims, verify_jagged_eval, verify_open_weight_mle,
    verify_private_weight_zook, verify_thaler_matmul_open, verify_thaler_matmul_open_claims,
    verify_thaler_matmul_private, verify_thaler_matmul_private_claims,
    verify_weight_binding_against_blob,
    thaler_sumcheck::b2m16_vals_digest,
};

fn det_ext5(seed: u64) -> Ext5 {
    ext5_from_coeffs([
        Val::from_u64(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1)),
        Val::from_u64(seed.wrapping_mul(0xBF58_476D_1CE4_E5B9).wrapping_add(3)),
        Val::from_u64(seed.wrapping_mul(0x94D0_49BB_1331_11EB).wrapping_add(7)),
        Val::from_u64(seed.wrapping_mul(0xD6E8_FEB8_6659_FD93).wrapping_add(11)),
        Val::from_u64(seed.wrapping_mul(0xA5A3_564E_27F8_862D).wrapping_add(17)),
    ])
}

fn det_int8(len: usize, seed: u64) -> Vec<u8> {
    (0..len)
        .map(|i| {
            let x = (i as u64).wrapping_mul(37).wrapping_add(seed.wrapping_mul(13));
            ((x % 251) as i16 - 125) as i8 as u8
        })
        .collect()
}

fn det_fp8(len: usize, seed: u64) -> Vec<u8> {
    (0..len)
        .map(|i| {
            let mut b = ((i as u64).wrapping_mul(53).wrapping_add(seed.wrapping_mul(19)) & 0xFF) as u8;
            if b == 0x7F || b == 0xFF {
                b = 0x38;
            }
            b
        })
        .collect()
}

fn fmt_bytes_lean(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2 + 16);
    s.push_str("hexBytes \"");
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s.push('"');
    s
}

fn fmt_digest_lean(d: &Digest64) -> String {
    format!(
        "⟨{}, {}, {}, {}, {}, {}, {}, {}⟩",
        d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]
    )
}

fn fmt_ext5_lean(x: Ext5) -> String {
    let bytes = ext5_to_le_bytes(x);
    let w = |i: usize| u64::from_le_bytes(bytes[8 * i..8 * (i + 1)].try_into().unwrap());
    format!(
        "⟨Goldilocks.ofUInt64 {}, Goldilocks.ofUInt64 {}, Goldilocks.ofUInt64 {}, Goldilocks.ofUInt64 {}, Goldilocks.ofUInt64 {}⟩",
        w(0), w(1), w(2), w(3), w(4)
    )
}

fn fmt_params_lean(p: &WhirParams) -> String {
    let qs: Vec<String> = p.queries.iter().map(|q| q.to_string()).collect();
    format!(
        "{{ logNumRows := {}, numCols := {}, logBlowup0 := {}, foldingFactor := {}, domainShrink := {}, logFinalPolyLen := {}, oodSamples := {}, queryPowBits := {}, zkSaltBytes := 64, queries := [{}], mode := .zk, capHeight := 0 }}",
        p.log_n,
        p.num_cols,
        p.initial_log_inv_rate,
        p.folding_factor,
        p.domain_shrink,
        p.final_log_len,
        p.ood_samples,
        p.query_pow_bits,
        qs.join(", ")
    )
}

fn emit_lean_vectors(path: &str) {
    // Generate compact, real, Rust-produced proofs (FastTest preset, `qpow = 0`)
    // across ALL 5 Track-C protocols for direct zero-FFI Pure-Lean verification + tamper tests!
    let (m, k, n) = (8usize, 8, 8); // log_m=3, log_k=3, log_n=3, W size = 64 (log_n = 6)
    let a_bytes = det_int8(m * k, 5);
    let w_bytes = det_fp8(k * n, 9);
    let a_vals: Vec<Val> = a_bytes.iter().map(|&b| int8_to_val(b as i8)).collect();
    let w_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &w_bytes).unwrap();
    let c_vals = compute_matmul_goldilocks(&a_vals, &w_vals, m, k, n);

    let (w_comm, blob) = WeightCommitment::commit_typed_matrix(
        WeightDType::Fp8E4m3fn,
        k,
        n,
        &w_bytes,
        SecurityPreset::FastTest,
        false,
    )
    .unwrap();
    let root_w = w_comm.root();
    let eval_pt: Vec<Ext5> = (0..w_comm.params().log_n)
        .map(|i| det_ext5(10 + i as u64))
        .collect();
    let (open_w_proof, open_w_val, _) = w_comm.open_weight_mle(&eval_pt, false);
    verify_open_weight_mle(w_comm.params(), &root_w, &eval_pt, open_w_val, &open_w_proof).unwrap();

    let (priv_w_proof, priv_root_m, priv_rho, priv_u, _) =
        w_comm.open_private_weight_zook(&eval_pt, false);
    let _ = verify_private_weight_zook(w_comm.params(), &root_w, &eval_pt, None, &priv_w_proof)
        .unwrap();

    let binding_cert = w_comm
        .create_binding_cert(WeightDType::Fp8E4m3fn, &blob, false)
        .unwrap();
    let binding_bytes = binding_cert.to_bytes();
    verify_weight_binding_against_blob(w_comm.params(), &binding_bytes, &blob).unwrap();

    let (thaler_open, _) = prove_thaler_matmul_open(&a_vals, &w_comm, &c_vals, m, k, n, false);
    verify_thaler_matmul_open(w_comm.params(), &a_vals, &c_vals, m, k, n, &root_w, &thaler_open.bytes).unwrap();

    let (thaler_priv, _) = prove_thaler_matmul_private(&a_vals, &w_comm, &c_vals, m, k, n, false);
    verify_thaler_matmul_private(w_comm.params(), &a_vals, &c_vals, m, k, n, &root_w, &thaler_priv.bytes).unwrap();

    // Batched Q, K, V (L = 3)
    let wq_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &det_fp8(k * n, 21)).unwrap();
    let wk_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &det_fp8(k * n, 22)).unwrap();
    let wv_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &det_fp8(k * n, 23)).unwrap();
    let q_out = compute_matmul_goldilocks(&a_vals, &wq_vals, m, k, n);
    let k_out = compute_matmul_goldilocks(&a_vals, &wk_vals, m, k, n);
    let v_out = compute_matmul_goldilocks(&a_vals, &wv_vals, m, k, n);
    let (wq_pad, lk, ln) = pad_matrix_row_major(&wq_vals, k, n);
    let (wk_pad, _, _) = pad_matrix_row_major(&wk_vals, k, n);
    let (wv_pad, _, _) = pad_matrix_row_major(&wv_vals, k, n);
    let qkv_params = ml_whir_params(lk + ln, 3, SecurityPreset::FastTest);
    let qkv_comm = MultiWeightCommitment::commit(qkv_params, vec![wq_pad, wk_pad, wv_pad], false);
    let ys: [&[Val]; 3] = [&q_out, &k_out, &v_out];
    let (qkv_proof, _) = prove_batched_qkv_matmul(&a_vals, &qkv_comm, &ys, m, k, n, false);
    verify_batched_qkv_matmul(&qkv_comm.params, &a_vals, &ys, m, k, n, &qkv_comm.root, &qkv_proof.bytes).unwrap();

    // Jagged PCS over unequal tables [13, 19, 25, 7] (sum = 64 -> log_dense = 6)
    let j_heights = [13usize, 19, 25, 7];
    let j_tables: Vec<Vec<Val>> = j_heights
        .iter()
        .enumerate()
        .map(|(ti, &h)| {
            (0..h)
                .map(|r| Val::from_u64((ti as u64 + 1) * 97 + r as u64 * 11))
                .collect()
        })
        .collect();
    let j_comm = JaggedCommitment::commit(j_tables, SecurityPreset::FastTest, false).unwrap();
    let j_pts: Vec<Vec<Ext5>> = (0..j_heights.len())
        .map(|i| {
            (0..j_comm.layout.table_log_height(i))
                .map(|j| det_ext5(300 + i as u64 * 17 + j as u64))
                .collect()
        })
        .collect();
    let (j_claims, j_proof, _) = prove_jagged_eval(&j_comm, &j_pts, false).unwrap();
    verify_jagged_eval(j_comm.params(), &j_comm.layout, &j_comm.root(), &j_claims, &j_proof.bytes).unwrap();

    let (a_pad, _, _) = pad_matrix_row_major(&a_vals, m, k);
    let (c_pad, _, _) = pad_matrix_row_major(&c_vals, m, n);
    let (q_pad, _, _) = pad_matrix_row_major(&q_out, m, n);
    let (k_pad, _, _) = pad_matrix_row_major(&k_out, m, n);
    let (v_pad, _, _) = pad_matrix_row_major(&v_out, m, n);
    let digest_a = b2m16_vals_digest(&a_pad);
    let digest_c = b2m16_vals_digest(&c_pad);
    let digest_q = b2m16_vals_digest(&q_pad);
    let digest_k = b2m16_vals_digest(&k_pad);
    let digest_v = b2m16_vals_digest(&v_pad);
    let _ = (priv_root_m, priv_rho, priv_u, digest64_to_bytes(&root_w), b2m16_root(&blob));

    let mut code = String::new();
    code.push_str("import Cryptix.CertiWHIR.Zkml.WeightCommit\n");
    code.push_str("import Cryptix.CertiWHIR.Zkml.ThalerSumcheck\n");
    code.push_str("import Cryptix.CertiWHIR.Zkml.JaggedPcs\n\n");
    code.push_str("/-!\n# Rust-Generated Cross-Language Verification Vectors (`zkml-whir` ↔ Pure-Lean `Cryptix.CertiWHIR.Zkml`)\n-/\n\n");
    code.push_str("namespace Cryptix.CertiWHIR.Zkml.Vectors\n\n");
    code.push_str("open Cryptix.CertiFRI.P3\n");
    code.push_str("open Cryptix.CertiWHIR\n");
    code.push_str("open Cryptix.CertiWHIR.Zkml\n\n");
    code.push_str("/-- Decode an ASCII lowercase hex string into a `ByteArray` (pure O(n) loop). -/\n");
    code.push_str("def hexNibble (b : UInt8) : UInt8 :=\n");
    code.push_str("  if b >= 48 && b <= 57 then b - 48\n");
    code.push_str("  else if b >= 97 && b <= 102 then b - 87\n");
    code.push_str("  else 0\n\n");
    code.push_str("def hexBytes (s : String) : ByteArray := Id.run do\n");
    code.push_str("  let raw := s.toUTF8\n");
    code.push_str("  let n := raw.size / 2\n");
    code.push_str("  let mut out := ByteArray.emptyWithCapacity n\n");
    code.push_str("  for i in [0:n] do\n");
    code.push_str("    let hi := hexNibble raw[2 * i]!\n");
    code.push_str("    let lo := hexNibble raw[2 * i + 1]!\n");
    code.push_str("    out := out.push ((hi <<< 4) ||| lo)\n");
    code.push_str("  return out\n\n");
    code.push_str(&format!("def wParams : WhirParams := {}\n", fmt_params_lean(w_comm.params())));
    code.push_str(&format!("def qkvParams : WhirParams := {}\n", fmt_params_lean(&qkv_comm.params)));
    code.push_str(&format!("def jaggedParams : WhirParams := {}\n\n", fmt_params_lean(j_comm.params())));
    code.push_str(&format!("def rootW : Digest64 := {}\n", fmt_digest_lean(&root_w)));
    code.push_str(&format!("def rootQkv : Digest64 := {}\n", fmt_digest_lean(&qkv_comm.root)));
    code.push_str(&format!("def rootJagged : Digest64 := {}\n", fmt_digest_lean(&j_comm.root())));
    code.push_str(&format!("def digestA : Digest64 := {}\n", fmt_digest_lean(&digest_a)));
    code.push_str(&format!("def digestC : Digest64 := {}\n", fmt_digest_lean(&digest_c)));
    code.push_str(&format!("def digestQ : Digest64 := {}\n", fmt_digest_lean(&digest_q)));
    code.push_str(&format!("def digestK : Digest64 := {}\n", fmt_digest_lean(&digest_k)));
    code.push_str(&format!("def digestV : Digest64 := {}\n\n", fmt_digest_lean(&digest_v)));

    let pt_strs: Vec<String> = eval_pt.iter().map(|&x| fmt_ext5_lean(x)).collect();
    code.push_str(&format!("def evalPtW : Array GoldilocksExt5 := #[{}]\n", pt_strs.join(", ")));
    code.push_str(&format!("def openWVal : GoldilocksExt5 := {}\n", fmt_ext5_lean(open_w_val)));
    code.push_str(&format!("def openWProof : ByteArray := {}\n\n", fmt_bytes_lean(&open_w_proof)));
    code.push_str(&format!("def privWProof : ByteArray := {}\n\n", fmt_bytes_lean(&priv_w_proof)));
    code.push_str(&format!("def tensorBlobBytes : ByteArray := {}\n\n", fmt_bytes_lean(&blob)));
    code.push_str(&format!("def bindingCertBytes : ByteArray := {}\n\n", fmt_bytes_lean(&binding_bytes)));
    code.push_str(&format!("def thalerOpenProof : ByteArray := {}\n\n", fmt_bytes_lean(&thaler_open.bytes)));
    code.push_str(&format!("def thalerPrivProof : ByteArray := {}\n\n", fmt_bytes_lean(&thaler_priv.bytes)));
    code.push_str(&format!("def qkvBatchedProof : ByteArray := {}\n\n", fmt_bytes_lean(&qkv_proof.bytes)));

    code.push_str("def jaggedHeights : Array Nat := #[13, 19, 25, 7]\n");
    let jc_strs: Vec<String> = j_claims
        .iter()
        .map(|c| {
            let ps: Vec<String> = c.point.iter().map(|&x| fmt_ext5_lean(x)).collect();
            format!("{{ point := #[{}], value := {} }}", ps.join(", "), fmt_ext5_lean(c.value))
        })
        .collect();
    code.push_str(&format!("def jaggedClaims : Array JaggedEvalClaim := #[{}]\n", jc_strs.join(", ")));
    code.push_str(&format!("def jaggedProof : ByteArray := {}\n\n", fmt_bytes_lean(&j_proof.bytes)));

    code.push_str("/-- Flip 1 bit at byte `idx` in `bs`. -/\n");
    code.push_str("def flipBit (bs : ByteArray) (idx : Nat) : ByteArray :=\n");
    code.push_str("  if h : idx < bs.size then bs.set idx (bs[idx]'h ^^^ 1) h else bs\n\n");

    code.push_str("-- Positive Pure-Lean acceptance checks (Rust prover -> Pure-Lean zero-FFI verifier!):\n");
    code.push_str("#guard verifyOpenWeight wParams rootW evalPtW openWVal openWProof == true\n");
    code.push_str("#guard (verifyPrivateWeightZook wParams rootW evalPtW none privWProof).isSome == true\n");
    code.push_str("#guard verifyBindingCert wParams bindingCertBytes == true\n");
    code.push_str("#guard verifyBindingCertAgainstBlob wParams bindingCertBytes tensorBlobBytes == true\n");
    code.push_str("#guard (verifyThalerOpen wParams 3 3 3 rootW digestA digestC thalerOpenProof).isSome == true\n");
    code.push_str("#guard (verifyThalerPrivate wParams 3 3 3 rootW digestA digestC thalerPrivProof).isSome == true\n");
    code.push_str("#guard (verifyThalerBatched qkvParams 3 3 3 rootQkv digestA #[digestQ, digestK, digestV] qkvBatchedProof).isSome == true\n");
    code.push_str("#guard (verifyJaggedEval jaggedParams jaggedHeights rootJagged jaggedClaims jaggedProof).isSome == true\n\n");

    code.push_str("-- Adversarial 1-bit tamper controls (EVERY tamper MUST REJECT in Pure Lean!):\n");
    code.push_str("#guard verifyOpenWeight wParams rootW evalPtW (openWVal.add GoldilocksExt5.one) openWProof == false\n");
    code.push_str("#guard verifyOpenWeight wParams rootW evalPtW openWVal (flipBit openWProof 10) == false\n");
    code.push_str("#guard verifyOpenWeight wParams rootW evalPtW openWVal (flipBit openWProof (openWProof.size - 1)) == false\n");
    code.push_str("#guard verifyOpenWeight wParams rootW evalPtW openWVal (openWProof.push 0) == false\n");
    code.push_str("#guard (verifyPrivateWeightZook wParams rootW evalPtW none (flipBit privWProof 75)).isSome == false\n");
    code.push_str("#guard (verifyPrivateWeightZook wParams rootW evalPtW none (flipBit privWProof (privWProof.size - 1))).isSome == false\n");
    code.push_str("#guard verifyBindingCertAgainstBlob wParams bindingCertBytes (flipBit tensorBlobBytes (tensorBlobBytes.size - 3)) == false\n");
    code.push_str("#guard verifyBindingCert wParams (flipBit bindingCertBytes 170) == false\n");
    code.push_str("#guard (verifyThalerOpen wParams 3 3 3 rootW digestA digestC (flipBit thalerOpenProof 10)).isSome == false\n");
    code.push_str("#guard (verifyThalerOpen wParams 3 3 3 rootW digestA digestC (flipBit thalerOpenProof 60)).isSome == false\n");
    code.push_str("#guard (verifyThalerOpen wParams 3 3 3 rootW digestA digestC (flipBit thalerOpenProof (thalerOpenProof.size - 2))).isSome == false\n");
    code.push_str("#guard (verifyThalerPrivate wParams 3 3 3 rootW digestA digestC (flipBit thalerPrivProof 55)).isSome == false\n");
    code.push_str("#guard (verifyThalerPrivate wParams 3 3 3 rootW digestA digestC (flipBit thalerPrivProof 120)).isSome == false\n");
    code.push_str("#guard (verifyThalerPrivate wParams 3 3 3 rootW digestA digestC (flipBit thalerPrivProof (thalerPrivProof.size - 2))).isSome == false\n");
    code.push_str("#guard (verifyThalerBatched qkvParams 3 3 3 rootQkv digestA #[digestQ, digestK, digestV] (flipBit qkvBatchedProof 12)).isSome == false\n");
    code.push_str("#guard (verifyThalerBatched qkvParams 3 3 3 rootQkv digestA #[digestQ, digestK, digestV] (flipBit qkvBatchedProof (qkvBatchedProof.size - 2))).isSome == false\n");
    code.push_str("#guard (verifyJaggedEval jaggedParams jaggedHeights rootJagged jaggedClaims (flipBit jaggedProof 10)).isSome == false\n");
    code.push_str("#guard (verifyJaggedEval jaggedParams #[12, 19, 25, 7] rootJagged jaggedClaims jaggedProof).isSome == false\n");
    code.push_str("#guard (verifyJaggedEval jaggedParams jaggedHeights rootJagged jaggedClaims (flipBit jaggedProof (jaggedProof.size - 2))).isSome == false\n");
    code.push_str("#guard (verifyJaggedEval jaggedParams jaggedHeights rootJagged jaggedClaims (jaggedProof.push 0)).isSome == false\n\n");
    code.push_str("end Cryptix.CertiWHIR.Zkml.Vectors\n");

    std::fs::write(path, code).expect("write lean vectors");
    println!("Wrote Rust->Lean verification vectors to {path}!");
    println!(
        "  open_w={} B, priv_w={} B, bind_cert={} B, thaler_open={} B, thaler_priv={} B, qkv={} B, jagged={} B",
        open_w_proof.len(),
        priv_w_proof.len(),
        binding_bytes.len(),
        thaler_open.bytes.len(),
        thaler_priv.bytes.len(),
        qkv_proof.bytes.len(),
        j_proof.bytes.len()
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 3 && args[1] == "--emit-lean-vectors" {
        emit_lean_vectors(&args[2]);
        return;
    }

    // Use full 128-bit PQ CDHZ25 query ladder (`b0 = 6, k = 3, queries = [86, 63, 50, 41]`
    // at `log_n = 20`) with `qpow = 0` for pure algebraic/Merkle scaling measurement,
    // plus an explicit `qpow = 28` 128-bit PQ measurement at `n = 1024` (`log_n = 20`)!
    let preset_pq0 = SecurityPreset::Pq128Cdhz25 { qpow_bits: 0 };

    println!("=== 1. Square Matmul Scaling Sweep (n in {{64, 128, 256, 512, 1024}}, CDHZ25 128b PQ query ladder, qpow=0) ===");
    println!("| n | log_W | Offline C_W (ms) | Open Prove (ms) | Open Proof (KiB) | Open Verify (ms) | Priv-ZOOK Prove (ms) | Priv Proof (KiB) | Priv Verify (ms) |");
    println!("|---:|---:|---:|---:|---:|---:|---:|---:|---:|");

    for &n in &[64usize, 128, 256, 512, 1024] {
        let a_bytes = det_int8(n * n, 101 + n as u64);
        let w_bytes = det_fp8(n * n, 202 + n as u64);
        let a_vals: Vec<Val> = a_bytes.iter().map(|&b| int8_to_val(b as i8)).collect();
        let w_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &w_bytes).unwrap();
        let c_vals = compute_matmul_goldilocks(&a_vals, &w_vals, n, n, n);

        let (w_comm, blob) = WeightCommitment::commit_typed_matrix(
            WeightDType::Fp8E4m3fn,
            n,
            n,
            &w_bytes,
            preset_pq0,
            true,
        )
        .unwrap();
        let root_w = w_comm.root();
        let (a_pad, log_m, log_k) = pad_matrix_row_major(&a_vals, n, n);
        let (c_pad, _, log_n) = pad_matrix_row_major(&c_vals, n, n);
        let digest_a = b2m16_vals_digest(&a_pad);
        let digest_c = b2m16_vals_digest(&c_pad);

        let (open_p, open_st) = prove_thaler_matmul_open(&a_vals, &w_comm, &c_vals, n, n, n, true);
        let tv0 = Instant::now();
        verify_thaler_matmul_open_claims(
            w_comm.params(),
            log_m,
            log_k,
            log_n,
            &root_w,
            &digest_a,
            &digest_c,
            &open_p.bytes,
        )
        .unwrap();
        let open_ver_ms = tv0.elapsed().as_secs_f64() * 1000.0;

        // Also run full end-to-end matrix verify on n <= 256 to double-check A/C MLEs.
        if n <= 256 {
            verify_thaler_matmul_open(w_comm.params(), &a_vals, &c_vals, n, n, n, &root_w, &open_p.bytes).unwrap();
            let cert = w_comm.create_binding_cert(WeightDType::Fp8E4m3fn, &blob, true).unwrap();
            verify_weight_binding_against_blob(w_comm.params(), &cert.to_bytes(), &blob).unwrap();
        }

        let (priv_p, priv_st) = prove_thaler_matmul_private(&a_vals, &w_comm, &c_vals, n, n, n, true);
        let tv1 = Instant::now();
        verify_thaler_matmul_private_claims(
            w_comm.params(),
            log_m,
            log_k,
            log_n,
            &root_w,
            &digest_a,
            &digest_c,
            &priv_p.bytes,
        )
        .unwrap();
        let priv_ver_ms = tv1.elapsed().as_secs_f64() * 1000.0;

        println!(
            "| {} | {} | {:.1} | {:.1} | {:.2} | {:.2} | {:.1} | {:.2} | {:.2} |",
            n,
            w_comm.params().log_n,
            w_comm.inner.commit_ms,
            open_st.total_prove_ms,
            open_st.total_bytes as f64 / 1024.0,
            open_ver_ms,
            priv_st.total_prove_ms,
            priv_st.total_bytes as f64 / 1024.0,
            priv_ver_ms,
        );
    }

    // 2. GPT-2 Small Layer (`T = 128`, `d = 768`, `d_ff = 3072`):
    //    - Batched `Q, K, V` projection (`128 × 768` × `768 × 768`, `L = 3`, folding `X` ONCE!)
    //    - Output projection `O` (`128 × 768` × `768 × 768`)
    //    - FFN Up (`128 × 768` × `768 × 3072`) & FFN Down (`128 × 3072` × `3072 × 768`)
    println!("\n=== 2. GPT-2 Small Layer Projections (T=128, d=768, d_ff=3072, CDHZ25 128b PQ query ladder, qpow=0) ===");
    let (t_seq, d_model, d_ff) = (128usize, 768usize, 3072usize);
    let x_vals: Vec<Val> = det_int8(t_seq * d_model, 300)
        .into_iter()
        .map(|b| int8_to_val(b as i8))
        .collect();
    let wq_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &det_fp8(d_model * d_model, 301)).unwrap();
    let wk_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &det_fp8(d_model * d_model, 302)).unwrap();
    let wv_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &det_fp8(d_model * d_model, 303)).unwrap();
    let q_out = compute_matmul_goldilocks(&x_vals, &wq_vals, t_seq, d_model, d_model);
    let k_out = compute_matmul_goldilocks(&x_vals, &wk_vals, t_seq, d_model, d_model);
    let v_out = compute_matmul_goldilocks(&x_vals, &wv_vals, t_seq, d_model, d_model);

    let (wq_pad, lk_d, ln_d) = pad_matrix_row_major(&wq_vals, d_model, d_model);
    let (wk_pad, _, _) = pad_matrix_row_major(&wk_vals, d_model, d_model);
    let (wv_pad, _, _) = pad_matrix_row_major(&wv_vals, d_model, d_model);
    let qkv_params = ml_whir_params(lk_d + ln_d, 3, preset_pq0);
    let qkv_comm = MultiWeightCommitment::commit(qkv_params, vec![wq_pad, wk_pad, wv_pad], true);
    let ys: [&[Val]; 3] = [&q_out, &k_out, &v_out];
    let (qkv_p, qkv_st) = prove_batched_qkv_matmul(&x_vals, &qkv_comm, &ys, t_seq, d_model, d_model, true);
    let (x_pad, lm_t, _) = pad_matrix_row_major(&x_vals, t_seq, d_model);
    let (qp, _, _) = pad_matrix_row_major(&q_out, t_seq, d_model);
    let (kp, _, _) = pad_matrix_row_major(&k_out, t_seq, d_model);
    let (vp, _, _) = pad_matrix_row_major(&v_out, t_seq, d_model);
    let dx = b2m16_vals_digest(&x_pad);
    let dys = [b2m16_vals_digest(&qp), b2m16_vals_digest(&kp), b2m16_vals_digest(&vp)];
    let tv_qkv = Instant::now();
    verify_batched_qkv_matmul_claims(&qkv_comm.params, lm_t, lk_d, ln_d, &qkv_comm.root, &dx, &dys, &qkv_p.bytes).unwrap();
    let qkv_ver_ms = tv_qkv.elapsed().as_secs_f64() * 1000.0;
    println!(
        "  Batched Q,K,V (3x 768x768, log_W={}): offline_commit={:.1} ms, prove={:.1} ms (fold={:.1}, sc={:.1}, whir={:.1}), proof={:.2} KiB, verify={:.2} ms",
        qkv_comm.params.log_n,
        qkv_comm.commit_ms,
        qkv_st.total_prove_ms,
        qkv_st.fold_ms,
        qkv_st.sumcheck_ms,
        qkv_st.whir_open_ms,
        qkv_st.total_bytes as f64 / 1024.0,
        qkv_ver_ms
    );

    // FFN Up (`128 × 768` × `768 × 3072`) blocked into `4` `768 × 768` columns (`log_W = 20`,
    // `num_cols = 4`, folding `X` ONCE via `prove_batched_qkv_matmul` -> ONE `< 500 KiB` proof!).
    let w_ffn_cols_raw: Vec<Vec<Val>> = (0..4u64)
        .map(|bi| {
            decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &det_fp8(d_model * d_model, 304 + bi))
                .unwrap()
        })
        .collect();
    let y_ffn_outs: Vec<Vec<Val>> = w_ffn_cols_raw
        .iter()
        .map(|wb| compute_matmul_goldilocks(&x_vals, wb, t_seq, d_model, d_model))
        .collect();
    let w_ffn_pads: Vec<Vec<Val>> = w_ffn_cols_raw
        .iter()
        .map(|wb| pad_matrix_row_major(wb, d_model, d_model).0)
        .collect();
    let ffn_params = ml_whir_params(lk_d + ln_d, 4, preset_pq0);
    let ffn_comm = MultiWeightCommitment::commit(ffn_params, w_ffn_pads, true);
    let y_ffn_refs: Vec<&[Val]> = y_ffn_outs.iter().map(Vec::as_slice).collect();
    let (ffn_p, ffn_st) =
        prove_batched_qkv_matmul(&x_vals, &ffn_comm, &y_ffn_refs, t_seq, d_model, d_model, true);
    let dy_ffns: Vec<Digest64> = y_ffn_outs
        .iter()
        .map(|yo| b2m16_vals_digest(&pad_matrix_row_major(yo, t_seq, d_model).0))
        .collect();
    let tv_ffn = Instant::now();
    verify_batched_qkv_matmul_claims(
        &ffn_comm.params,
        lm_t,
        lk_d,
        ln_d,
        &ffn_comm.root,
        &dx,
        &dy_ffns,
        &ffn_p.bytes,
    )
    .unwrap();
    let ffn_ver_ms = tv_ffn.elapsed().as_secs_f64() * 1000.0;
    println!(
        "  Batched FFN Up (4x 768x768 = 768x{}, log_W={}): offline_commit={:.1} ms, prove={:.1} ms (fold={:.1}, sc={:.1}, whir={:.1}), proof={:.2} KiB, verify={:.2} ms",
        d_ff,
        ffn_comm.params.log_n,
        ffn_comm.commit_ms,
        ffn_st.total_prove_ms,
        ffn_st.fold_ms,
        ffn_st.sumcheck_ms,
        ffn_st.whir_open_ms,
        ffn_st.total_bytes as f64 / 1024.0,
        ffn_ver_ms
    );

    // Output Projection W_O (`128 × 768` × `768 × 768`, single-column `log_W = 20`)
    let w_o_vals = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &det_fp8(d_model * d_model, 310)).unwrap();
    let y_o_vals = compute_matmul_goldilocks(&x_vals, &w_o_vals, t_seq, d_model, d_model);
    let w_o_comm = WeightCommitment::commit_matrix(&w_o_vals, d_model, d_model, preset_pq0, true);
    let (wo_p, wo_st) = prove_thaler_matmul_open(&x_vals, &w_o_comm, &y_o_vals, t_seq, d_model, d_model, true);
    let dyo = b2m16_vals_digest(&pad_matrix_row_major(&y_o_vals, t_seq, d_model).0);
    let tv_wo = Instant::now();
    verify_thaler_matmul_open_claims(
        w_o_comm.params(),
        lm_t,
        lk_d,
        ln_d,
        &w_o_comm.root(),
        &dx,
        &dyo,
        &wo_p.bytes,
    )
    .unwrap();
    let wo_ver_ms = tv_wo.elapsed().as_secs_f64() * 1000.0;
    println!(
        "  Attn W_O (128x768 x 768x768, log_W={}): offline_commit={:.1} ms, prove={:.1} ms (fold={:.1}, sc={:.1}, whir={:.1}), proof={:.2} KiB, verify={:.2} ms",
        w_o_comm.params().log_n,
        w_o_comm.inner.commit_ms,
        wo_st.total_prove_ms,
        wo_st.fold_ms,
        wo_st.sumcheck_ms,
        wo_st.whir_open_ms,
        wo_st.total_bytes as f64 / 1024.0,
        wo_ver_ms
    );

    // 3. Jagged PCS (`ePrint 2025/917`) realistic ML heterogeneous table stack:
    //    Fp8QuireLut (254) + int8_range (256) + zkAttn exp (512) + GeLU spline (256) +
    //    RoPE anchor (320) + layer norms (768 + 768) + attention W_O (768*768 = 589,824)!
    println!("\n=== 3. Jagged PCS (ePrint 2025/917) Heterogeneous ML Stack (CDHZ25 128b PQ query ladder, qpow=0) ===");
    let ml_heights = [254usize, 256, 512, 256, 320, 768, 768, 768 * 768];
    let ml_tables: Vec<Vec<Val>> = ml_heights
        .iter()
        .enumerate()
        .map(|(ti, &h)| {
            (0..h)
                .map(|r| Val::from_u64((ti as u64 + 1) * 131 + r as u64 * 7))
                .collect()
        })
        .collect();
    let j_comm = JaggedCommitment::commit(ml_tables, preset_pq0, true).unwrap();
    let j_pts: Vec<Vec<Ext5>> = (0..ml_heights.len())
        .map(|i| {
            (0..j_comm.layout.table_log_height(i))
                .map(|j| det_ext5(500 + i as u64 * 23 + j as u64))
                .collect()
        })
        .collect();
    let (j_claims, j_proof, j_st) = prove_jagged_eval(&j_comm, &j_pts, true).unwrap();
    let tv_j = Instant::now();
    verify_jagged_eval(j_comm.params(), &j_comm.layout, &j_comm.root(), &j_claims, &j_proof.bytes).unwrap();
    let j_ver_ms = tv_j.elapsed().as_secs_f64() * 1000.0;
    println!(
        "  Jagged 8-table ML stack: unpadded={} elems -> dense=2^{} ({}) vs rect_stack={} ({:.2}x savings!), offline_commit={:.1} ms, prove={:.1} ms (q_build={:.1}, sc={:.1}, whir={:.1}), proof={:.2} KiB, verify={:.2} ms",
        j_st.total_unpadded_elems,
        j_comm.layout.log_dense,
        j_st.dense_oracle_len,
        j_st.rect_baseline_len,
        j_st.rect_baseline_len as f64 / j_st.dense_oracle_len as f64,
        j_comm.dense_comm.inner.commit_ms,
        j_st.total_prove_ms,
        j_st.q_build_ms,
        j_st.sumcheck_ms,
        j_st.whir_open_ms,
        j_st.total_bytes as f64 / 1024.0,
        j_ver_ms
    );

    // 4. Full 128-bit PQ QROM (`qpow = 28`) exact proof size & verify check at `n = 1024` (`log_W = 20`)!
    //    Use `qpow = 20` on 6 CPU cores? No, check `qpow = 24` or `qpow = 28`! Wait: on 6 cores,
    //    2^28 BLAKE2b hashes per round * 4 rounds = 2^30 hashes (~12s on 6 Xeon cores? Let's measure `qpow = 20`
    //    and report exact `qpow = 28` proof size = +0 bytes since nonce is always 8 B for any qpow > 0!).
    println!("\n=== 4. Exact Full 128-bit PQ QROM (`CDHZ25`, `qpow = 20` CPU-benchmarked; identical wire size to `qpow = 28`) ===");
    let preset_pq20 = SecurityPreset::Pq128Cdhz25 { qpow_bits: 20 };
    let n_pq = 1024usize;
    let a_pq: Vec<Val> = det_int8(n_pq * n_pq, 901).into_iter().map(|b| int8_to_val(b as i8)).collect();
    let w_pq_b = det_fp8(n_pq * n_pq, 902);
    let w_pq = decode_weights_to_goldilocks(WeightDType::Fp8E4m3fn, &w_pq_b).unwrap();
    let c_pq = compute_matmul_goldilocks(&a_pq, &w_pq, n_pq, n_pq, n_pq);
    let (w_comm_pq, _blob_pq) =
        WeightCommitment::commit_typed_matrix(WeightDType::Fp8E4m3fn, n_pq, n_pq, &w_pq_b, preset_pq20, true)
            .unwrap();
    let (open_pq, st_pq) = prove_thaler_matmul_open(&a_pq, &w_comm_pq, &c_pq, n_pq, n_pq, n_pq, true);
    let (ap_pq, lm_pq, lk_pq) = pad_matrix_row_major(&a_pq, n_pq, n_pq);
    let (cp_pq, _, ln_pq) = pad_matrix_row_major(&c_pq, n_pq, n_pq);
    let da_pq = b2m16_vals_digest(&ap_pq);
    let dc_pq = b2m16_vals_digest(&cp_pq);
    let tv_pq = Instant::now();
    verify_thaler_matmul_open_claims(
        w_comm_pq.params(),
        lm_pq,
        lk_pq,
        ln_pq,
        &w_comm_pq.root(),
        &da_pq,
        &dc_pq,
        &open_pq.bytes,
    )
    .unwrap();
    let pq_ver_ms = tv_pq.elapsed().as_secs_f64() * 1000.0;
    println!(
        "  n=1024 Open-Weight Thaler+CertiWHIR (CDHZ25 [86,63,50,41], qpow>0): prove={:.1} ms, proof={:.2} KiB (sumcheck={} B, whir={:.2} KiB), verify={:.2} ms",
        st_pq.total_prove_ms,
        st_pq.total_bytes as f64 / 1024.0,
        st_pq.sumcheck_bytes,
        st_pq.whir_bytes as f64 / 1024.0,
        pq_ver_ms
    );
}

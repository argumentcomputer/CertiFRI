//! Emits small-domain transparent & `v7-zk` KAT vectors matching BOTH:
//! 1. Multi-column (`C = 2`): `Cryptix.CertiWHIR.verifyTransparentMulti` and `verifyZkMulti`
//! 2. Single-target (`C = 1`): `Cryptix.CertiWHIR.verifyTransparent` and `verifyZk`
//!
//! Bit-for-bit (`P0-1.1` strict FS order, `P0-1.2` MSB blinding, `P1-1.1` single-`TxInit`).
//!
//! Parameters: `logN = 8, b0 = 3, k = 2, shrink = 1, fln = 4, ood = 2, qpow = 4, queries = [6, 4]`.

use p3_field::PrimeCharacteristicRing;
use whir_prover::field_ext5::{
    Ext5, Val, digest64_to_bytes, ext5_from_coeffs, ext5_to_le_bytes,
};
use whir_prover::{
    WhirParams, prove_whir, prove_whir_multi, prove_whir_zk, prove_whir_zk_multi, verify_whir,
    verify_whir_multi, verify_whir_zk, verify_whir_zk_multi,
};

fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn main() {
    let params = WhirParams {
        log_n: 8,
        num_cols: 2,
        initial_log_inv_rate: 3,
        folding_factor: 2,
        domain_shrink: 1,
        final_log_len: 4,
        ood_samples: 2,
        query_pow_bits: 4,
        queries: vec![6, 4],
    };
    params.validate_zk().expect("valid KAT params");

    let n = 1usize << params.log_n;
    let cols: Vec<Vec<Val>> = (0..params.num_cols)
        .map(|c| {
            (0..n)
                .map(|r| Val::from_u64(((r * 17 + c * 31 + 5) % 10007) as u64))
                .collect()
        })
        .collect();
    let eval_point: Vec<Ext5> = (0..params.log_n)
        .map(|i| {
            ext5_from_coeffs(core::array::from_fn(|k| {
                Val::from_u64((i * 13 + k * 7 + 3) as u64)
            }))
        })
        .collect();

    // 1. Multi-column transparent & ZK (`C = 2`).
    let (tp, tr, tt) = prove_whir_multi(&params, &cols, &eval_point, true);
    let tvr = verify_whir_multi(&params, &tp, &eval_point, &tt).expect("Rust verify_whir_multi");
    assert_eq!(tvr, tr);

    let (zp, zr, zt, zmt) = prove_whir_zk_multi(&params, &cols, &eval_point, true);
    let (zvr, zvmt) =
        verify_whir_zk_multi(&params, &zp, &eval_point, &zt).expect("Rust verify_whir_zk_multi");
    assert_eq!((zvr, zvmt), (zr, zmt));
    assert_eq!(tt, zt);

    // 2. Single-target transparent & ZK (`C = 1`, via `prove_whir` / `prove_whir_zk`!).
    let single_params = WhirParams {
        num_cols: 1,
        ..params.clone()
    };
    single_params.validate_zk().expect("valid single KAT params");
    let single_col = vec![cols[0].clone()];
    let (stp, str0, stt, _) = prove_whir(&single_params, &single_col, &eval_point, true);
    let stvr = verify_whir(&single_params, &stp, &eval_point, &stt).expect("Rust verify_whir");
    assert_eq!(stvr, str0);
    assert_eq!(stt[0], tt[0]);

    let (szp, szr0, szt, szmt, _) = prove_whir_zk(&single_params, &single_col, &eval_point, true);
    let (szvr, szvmt) =
        verify_whir_zk(&single_params, &szp, &eval_point, &szt).expect("Rust verify_whir_zk");
    assert_eq!((szvr, szvmt), (szr0, szmt));
    assert_eq!(szt[0], tt[0]);

    println!("# WHIR v7/v7-zk Rust->Lean KAT vectors (multi + single-target exact parity)");
    println!("logN={}", params.log_n);
    println!("C={}", params.num_cols);
    println!("b0={}", params.initial_log_inv_rate);
    println!("k={}", params.folding_factor);
    println!("shrink={}", params.domain_shrink);
    println!("fln={}", params.final_log_len);
    println!("ood={}", params.ood_samples);
    println!("qpow={}", params.query_pow_bits);
    println!(
        "queries={}",
        params
            .queries
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",")
    );
    print!("evalPoint=");
    for (i, z) in eval_point.iter().enumerate() {
        if i > 0 {
            print!(",");
        }
        print!("{}", hex(&ext5_to_le_bytes(*z)));
    }
    println!();
    print!("targets=");
    for (i, t) in tt.iter().enumerate() {
        if i > 0 {
            print!(",");
        }
        print!("{}", hex(&ext5_to_le_bytes(*t)));
    }
    println!();
    println!("transparent.len={}", tp.len());
    println!("transparent.root0={}", hex(&digest64_to_bytes(&tr)));
    println!("transparent.proof={}", hex(&tp));
    println!("zk.len={}", zp.len());
    println!("zk.root0={}", hex(&digest64_to_bytes(&zr)));
    println!("zk.maskTarget={}", hex(&ext5_to_le_bytes(zmt)));
    println!("zk.proof={}", hex(&zp));
    println!("single.target={}", hex(&ext5_to_le_bytes(stt[0])));
    println!("single.transparent.len={}", stp.len());
    println!("single.transparent.proof={}", hex(&stp));
    println!("single.zk.len={}", szp.len());
    println!("single.zk.proof={}", hex(&szp));
}

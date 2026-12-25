//! Emits small-domain transparent & `v7-zk #430` KAT vectors matching
//! `CertiWhir.verifyTransparentMulti` and `CertiWhir.verifyZkMulti` bit-for-bit.
//!
//! Parameters: `logN = 8, C = 2, b0 = 3, k = 2, shrink = 1, fln = 4, ood = 2, qpow = 4`,
//! `queries = [6, 4]`.

use p3_field::PrimeCharacteristicRing;
use whir_prover::field_ext5::{
    Ext5, Val, digest64_to_bytes, ext5_from_coeffs, ext5_to_le_bytes,
};
use whir_prover::{
    WhirParams, prove_whir_multi, prove_whir_zk_multi, verify_whir_multi, verify_whir_zk_multi,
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
    params.validate().expect("valid KAT params");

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

    // 1. Transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`), matching `CertiWhir.verifyTransparentMulti`.
    let (tp, tr, tt) = prove_whir_multi(&params, &cols, &eval_point, true);
    let tvr = verify_whir_multi(&params, &tp, &eval_point, &tt).expect("Rust verify_whir_multi");
    assert_eq!(tvr, tr);

    // 2. Hiding `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`), matching `CertiWhir.verifyZkMulti`.
    let (zp, zr, zt, zmt) = prove_whir_zk_multi(&params, &cols, &eval_point, true);
    let (zvr, zvmt) =
        verify_whir_zk_multi(&params, &zp, &eval_point, &zt).expect("Rust verify_whir_zk_multi");
    assert_eq!((zvr, zvmt), (zr, zmt));
    assert_eq!(tt, zt);

    println!("# WHIR v7/v7-zk Rust->Lean KAT vectors (CertiWhir.verify{{Transparent,Zk}}Multi exact match)");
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
}

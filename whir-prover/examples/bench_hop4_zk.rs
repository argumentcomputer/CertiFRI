//! Empirical `N = 2^20, C = 20, b0 = 5, k = 3, fln = 8, qpow = 28` benchmark
//! for 1-tree `pre`-free Hop-4 AIR + LogUp WHIR (`v7-J` `[100, 70, 54, 44]` &
//! `CDHZ25` `[106, 73, 56, 46]`), measuring exact proof bytes (KiB), prover
//! wall time (ms), verifier wall time (ms), peak RSS, and tamper rejection.

use whir_prover::{
    Hop4Instance, Hop4Witness, WhirParams, prove_hop4_transparent, prove_hop4_zk,
    prove_hop4_zk_odd_coset, verify_hop4_transparent, verify_hop4_zk, verify_hop4_zk_odd_coset,
};

#[cfg(target_os = "linux")]
fn peak_rss_mib() -> f64 {
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
    let rc = unsafe { libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) };
    if rc == 0 {
        let ru = unsafe { usage.assume_init() };
        ru.ru_maxrss as f64 / 1024.0
    } else {
        -1.0
    }
}

#[cfg(not(target_os = "linux"))]
fn peak_rss_mib() -> f64 {
    -1.0
}

fn print_row(label: &str, bytes: usize, air_b: usize, front_b: usize, leaf_b: &[usize], salt_b: &[usize], sib_c: &[usize], res_b: usize, prove_ms: f64, verify_ms: f64) {
    let tot_leaf: usize = leaf_b.iter().sum();
    let tot_salt: usize = salt_b.iter().sum();
    let tot_sib: usize = sib_c.iter().sum::<usize>() * 64;
    let kib = bytes as f64 / 1024.0;
    let status = if kib < 500.0 { "PASS <500 KiB" } else { "OVER 500 KiB" };
    println!(
        "[{label}] {bytes} B ({kib:.2} KiB, {status}) | prove={prove_ms:.1} ms | verify={verify_ms:.2} ms | rss={:.1} MiB",
        peak_rss_mib()
    );
    println!(
        "  breakdown: air={:.2} KiB, whir_front={:.2} KiB (res={:.2} KiB), leaves={:.2} KiB, salts={:.2} KiB, siblings={:.2} KiB ({:?})",
        air_b as f64 / 1024.0,
        front_b as f64 / 1024.0,
        res_b as f64 / 1024.0,
        tot_leaf as f64 / 1024.0,
        tot_salt as f64 / 1024.0,
        tot_sib as f64 / 1024.0,
        sib_c
    );
}

fn main() {
    println!("Generating Hop-4 witness: N=2^20, C=20, b0=5, k=3, fln=8, qpow=28...");
    let wit = Hop4Witness::generate_valid(20, 20);
    println!("Witness generated (peak RSS: {:.1} MiB)\n", peak_rss_mib());

    let presets = [
        ("v7-J   [100,70,54,44]", WhirParams::v7_j_2p20(28)),
        ("CDHZ25 [106,73,56,46]", WhirParams::cdhz25_2p20(28)),
    ];

    for (name, params) in presets {
        let inst = Hop4Instance { params };

        // 1. Transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`).
        let (tp, tr, ts) = prove_hop4_transparent(&inst, &wit);
        let (tvr, tv_ms) = verify_hop4_transparent(&inst, &tp).expect("transparent verify failed");
        assert_eq!(tvr, tr);
        let mut bad = tp.clone();
        *bad.last_mut().unwrap() ^= 1;
        assert!(verify_hop4_transparent(&inst, &bad).is_err());
        print_row(
            &format!("{name} transparent"),
            ts.total_bytes,
            ts.air_sumcheck_bytes,
            ts.whir_stats.front_bytes,
            &ts.whir_stats.round_leaf_bytes,
            &ts.whir_stats.round_salt_bytes,
            &ts.whir_stats.round_sibling_count,
            ts.whir_stats.residual_bytes,
            ts.prove_ms,
            tv_ms,
        );
        drop(tp);

        // 2. Hiding `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`, #430 1-tree `C+5` + `64 B` salts).
        let (zp, zr, zs) = prove_hop4_zk(&inst, &wit);
        let (zvr, zv_ms) = verify_hop4_zk(&inst, &zp).expect("v7-zk verify failed");
        assert_eq!(zvr, zr);
        let mut bad = zp.clone();
        *bad.last_mut().unwrap() ^= 1;
        assert!(verify_hop4_zk(&inst, &bad).is_err());
        print_row(
            &format!("{name} v7-zk #430 "),
            zs.total_bytes,
            zs.air_sumcheck_bytes,
            zs.whir_stats.front_bytes,
            &zs.whir_stats.round_leaf_bytes,
            &zs.whir_stats.round_salt_bytes,
            &zs.whir_stats.round_sibling_count,
            zs.whir_stats.residual_bytes,
            zs.prove_ms,
            zv_ms,
        );
        drop(zp);

        // 3. Optional diagnostic: `v7-zk #430` + 2× odd-coset witness blinding (`m0 = 21`).
        let (op, or, os) = prove_hop4_zk_odd_coset(&inst, &wit);
        let (ovr, ov_ms) =
            verify_hop4_zk_odd_coset(&inst, &op).expect("v7-zk odd-coset verify failed");
        assert_eq!(ovr, or);
        let mut bad = op.clone();
        *bad.last_mut().unwrap() ^= 1;
        assert!(verify_hop4_zk_odd_coset(&inst, &bad).is_err());
        print_row(
            &format!("{name} v7-zk+2x   "),
            os.total_bytes,
            os.air_sumcheck_bytes,
            os.whir_stats.front_bytes,
            &os.whir_stats.round_leaf_bytes,
            &os.whir_stats.round_salt_bytes,
            &os.whir_stats.round_sibling_count,
            os.whir_stats.residual_bytes,
            os.prove_ms,
            ov_ms,
        );
        println!();
    }
}

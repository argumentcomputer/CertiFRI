//! Empirical `N = 2^20, C = 20, k = 3, fln = 8, qpow = 28` benchmark for
//! 1-tree `pre`-free Hop-4 AIR + genuine GKR Rational LogUp + WHIR / MSB-blinded WHIR-ZK:
//! - Transparent presets (`b0 = 5`): `v7-J [100, 70, 54, 44]` & `CDHZ25 [106, 73, 56, 46]`
//! - MSB-blinded `v7-zk` presets (`b0 = 6`, `m_ext = 21`, `fln_ext = 9`):
//!   `v7-J [82, 61, 49, 40]` & `CDHZ25 [86, 63, 50, 41]`
//!
//! Asserts BOTH `v7-J` and `CDHZ25` `v7-zk` proofs remain strictly **`< 500 KiB`**!

use whir_prover::{
    Hop4Instance, Hop4Witness, WhirParams, prove_hop4_transparent, prove_hop4_zk,
    verify_hop4_transparent, verify_hop4_zk,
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

fn print_row(
    label: &str,
    bytes: usize,
    air_b: usize,
    front_b: usize,
    leaf_b: &[usize],
    salt_b: &[usize],
    sib_c: &[usize],
    res_b: usize,
    prove_ms: f64,
    verify_ms: f64,
) {
    let tot_leaf: usize = leaf_b.iter().sum();
    let tot_salt: usize = salt_b.iter().sum();
    let tot_sib: usize = sib_c.iter().sum::<usize>() * 64;
    let kib = bytes as f64 / 1024.0;
    let status = if kib < 500.0 {
        "PASS <500 KiB"
    } else {
        "OVER 500 KiB"
    };
    println!(
        "[{label}] {bytes} B ({kib:.2} KiB, {status}) | prove={prove_ms:.1} ms | verify={verify_ms:.2} ms | rss={:.1} MiB",
        peak_rss_mib()
    );
    println!(
        "  breakdown: air+gkr_logup={:.2} KiB, whir_front={:.2} KiB (res={:.2} KiB), leaves={:.2} KiB, salts={:.2} KiB, siblings={:.2} KiB ({:?})",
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
    println!("Generating Hop-4 witness: N=2^20, C=20, k=3, fln=8, qpow=28...");
    let wit = Hop4Witness::generate_valid(20, 20);
    println!("Witness generated (peak RSS: {:.1} MiB)\n", peak_rss_mib());

    let presets = [
        (
            "v7-J  ",
            WhirParams::v7_j_2p20(28),
            WhirParams::v7_j_2p20_zk(28),
        ),
        (
            "CDHZ25",
            WhirParams::cdhz25_2p20(28),
            WhirParams::cdhz25_2p20_zk(28),
        ),
    ];

    for (name, p_trans, p_zk) in presets {
        // 1. Transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`, `b0 = 5`).
        let inst_t = Hop4Instance { params: p_trans };
        let (tp, tr, ts) = prove_hop4_transparent(&inst_t, &wit);
        let (tvr, tv_ms) = verify_hop4_transparent(&inst_t, &tp).expect("transparent verify failed");
        assert_eq!(tvr, tr);
        let mut bad = tp.clone();
        *bad.last_mut().unwrap() ^= 1;
        assert!(verify_hop4_transparent(&inst_t, &bad).is_err());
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
        assert!(
            ts.total_bytes < 500 * 1024,
            "{name} transparent exceeded 500 KiB: {} B",
            ts.total_bytes
        );
        drop(tp);

        // 2. Hiding MSB-blinded `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`, `b0 = 6`, `m_ext = 21`).
        let inst_z = Hop4Instance { params: p_zk };
        let (zp, zr, zs) = prove_hop4_zk(&inst_z, &wit);
        let (zvr, zv_ms) = verify_hop4_zk(&inst_z, &zp).expect("v7-zk verify failed");
        assert_eq!(zvr, zr);
        let mut bad = zp.clone();
        *bad.last_mut().unwrap() ^= 1;
        assert!(verify_hop4_zk(&inst_z, &bad).is_err());
        print_row(
            &format!("{name} v7-zk MSB  "),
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
        assert!(
            zs.total_bytes < 500 * 1024,
            "{name} v7-zk MSB exceeded 500 KiB: {} B",
            zs.total_bytes
        );
        drop(zp);
        println!();
    }
}

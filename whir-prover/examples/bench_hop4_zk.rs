//! Option D2 (`WHIR-in-WHIR`) `< 500 KiB` Bound `CertiWHIR` Benchmark (`m = 22` / small-domain).
//!
//! Benchmarks the unforgeable `CoreChipAir` v2 Micro-VM (`Blake2b512Chip` + algebraic
//! `ByteXorLut(2^16)` + `Carry4Lut(81)` + `s_CPU`/`s_Rom`/`s_Mem` + `4`-ary GKR Rational LogUp +
//! deg-5 banked outer AIR + deg-2 shift-batching sumcheck + panel-streamed Round-0 LDE +
//! `CutTree`) in BOTH transparent (`F9 04`) and hiding `v7-zk` (`F9 05`) modes, wrapped in
//! `WhirEnvelopeHeaderV2` (`141 B`), asserting strict `< 512,000 B`!
//!
//! Pass `WHIR_BENCH_LOG_N=19` (or `22` / `24` / `27` on high-RAM / Blackwell GPU hosts; defaults
//! to `19` for fast CPU runs so it completes in seconds on 8 cores).

use std::collections::BTreeMap;

use whir_prover::field_ext5::{Val, ext5_from_coeffs};
use whir_prover::gadgets::{
    CoreChipAir, DOM_WHIR_TX_INIT, digest64_to_pub_io_tuples, micro_vm_boundary_tuples,
};
use whir_prover::micro_vm::{
    ProgramBuilder, compile_micro_vm_trace_to_air, compute_prog_rom_digest64, ram, run_micro_vm,
};
use whir_prover::vm_stdlib::{emit_stdlib_init, emit_stdlib_subroutines_for_hop4, std_ram};
use whir_prover::{
    Hop3Tier, WHIR_ENVELOPE_HEADER_LEN, WHIR_MAX_ENVELOPE_BYTES, WhirBackend, WhirDomain,
    WhirEnvelopeHeaderV2, WhirEnvelopePreset, WhirParams, prove_air_transparent,
    prove_air_zk_seeded, verify_air_transparent, verify_air_zk,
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

fn main() {
    let log_n: usize = std::env::var("WHIR_BENCH_LOG_N")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(19);
    let backend = match std::env::var("WHIR_BACKEND").ok().as_deref() {
        Some("cpu") => WhirBackend::Cpu,
        _ => WhirBackend::best_available(),
    };
    let panel_cols = std::env::var("WHIR_PANEL_COLS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .or(Some(4usize));
    let seed = [0x42u8; 32];

    println!(
        "Building CoreChipAir v2 Micro-VM trace: N=2^{log_n}, C=20 (backend={}, panel_cols={panel_cols:?})...",
        backend.name()
    );
    let msg = b"ix/0.6.0/option-d2-hop4-bound-bench";
    let dig = WhirDomain::TxInit.hash_digest64(msg);
    let mut pb = ProgramBuilder::new();
    emit_stdlib_init(&mut pb);
    pb.emit_read_pub_digest64(0, std_ram::APP_BASE);
    pb.movi(DOM_WHIR_TX_INIT as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    for &b in msg {
        pb.movi(b as u64);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_byte");
    }
    pb.jal("sub_b2_finalize");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(std_ram::APP_BASE + 16);
    pb.emit_assert_b2_eq_limbs(std_ram::APP_BASE + 16, std_ram::APP_BASE, "fail");
    // Exercise `Ext5` mul + inv in Micro-VM:
    pb.read_wit_ext5();
    pb.store_abs(std_ram::APP_BASE + 20);
    pb.read_wit_ext5();
    pb.ext5_mul_abs(std_ram::APP_BASE + 20);
    pb.jal("sub_ext5_inv");
    pb.movi(1);
    pb.halt_accept();
    emit_stdlib_subroutines_for_hop4(&mut pb, "fail");
    pb.emit_fail_trap("fail");
    let prog = pb.finish();
    let rom_dig = compute_prog_rom_digest64(&prog);
    let mem_size = 512usize;

    let a = ext5_from_coeffs([Val::new(3), Val::new(5), Val::new(7), Val::new(11), Val::new(13)]);
    let b = ext5_from_coeffs([
        Val::new(17),
        Val::new(19),
        Val::new(23),
        Val::new(29),
        Val::new(31),
    ]);
    let inv = p3_field::Field::inverse(&(a * b));
    let mut pub_io_map = BTreeMap::new();
    for k in 0..4usize {
        pub_io_map.insert(
            k as u64,
            [
                dig[2 * k] as u32,
                (dig[2 * k] >> 32) as u32,
                dig[2 * k + 1] as u32,
                (dig[2 * k + 1] >> 32) as u32,
            ],
        );
    }
    let trace = run_micro_vm(&prog, &pub_io_map, &[], &[a, b, inv], mem_size, 1 << 20)
        .expect("bench MicroVM failed");
    let cols = compile_micro_vm_trace_to_air(&prog, &trace, log_n);
    let mut pub_tuples = digest64_to_pub_io_tuples(0, &dig);
    pub_tuples.extend(micro_vm_boundary_tuples(&rom_dig, prog.len(), mem_size));
    let air = CoreChipAir::new(msg.to_vec(), pub_tuples);
    println!("Trace finalized (peak RSS: {:.1} MiB)\n", peak_rss_mib());

    // `Hop 3` transparent-only large-domain benchmarks (`m = 24` S=1, `m = 26` S=5, `m = 27` S=8).
    if matches!(log_n, 24 | 26 | 27) {
        let m24_b8 = std::env::var("WHIR_BENCH_M24_B8").ok().as_deref() == Some("1");
        let (label, p_hop3) = match log_n {
            24 if m24_b8 => ("hop4a-m24-b8(m=24)", WhirParams::hop4_v7_j_m24_transparent(32)),
            24 => ("hop3-1sh(m=24)", WhirParams::hop3_v7_j_1sh(28)),
            26 => ("hop3-5sh(m=26)", WhirParams::hop3_v7_j_5sh(28)),
            _ => ("hop3-8sh(m=27)", WhirParams::hop3_v7_j_8sh(28)),
        };
        let (tp, tr, ts) = prove_air_transparent(&air, &p_hop3, &cols, backend, panel_cols);
        let (tvr, tv_ms) =
            verify_air_transparent(&air, &p_hop3, &tp).expect("Hop 3 transparent verify failed");
        assert_eq!(tvr, tr);
        println!(
            "[{label} transparent] {} B ({:.2} KiB, air={:.2} KiB) | prove={:.1} ms | verify={tv_ms:.2} ms | rss={:.1} MiB",
            tp.len(),
            tp.len() as f64 / 1024.0,
            ts.air_sumcheck_bytes as f64 / 1024.0,
            ts.prove_ms,
            peak_rss_mib()
        );
        return;
    }

    let presets: Vec<(&str, WhirEnvelopePreset, WhirParams, WhirParams)> = if log_n == 23 {
        vec![
            (
                "v7-J  ",
                WhirEnvelopePreset::V7J,
                WhirParams::hop4_v7_j_transparent(28),
                WhirParams::hop4_v7_j_zk(32),
            ),
            (
                "CDHZ25",
                WhirEnvelopePreset::Cdhz25,
                WhirParams::hop4_cdhz25_transparent(28),
                WhirParams::hop4_cdhz25_zk(34),
            ),
        ]
    } else {
        let p = WhirParams {
            log_n,
            num_cols: 20,
            initial_log_inv_rate: 4,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: log_n.saturating_sub(12).max(4),
            ood_samples: 2,
            query_pow_bits: 8,
            queries: vec![16, 12, 10, 8],
        };
        vec![("small ", WhirEnvelopePreset::V7J, p.clone(), p)]
    };

    let dump_dir = std::env::var("WHIR_DUMP_DIR").ok();
    for (name, preset, p_trans, p_zk) in presets {
        let (tp, tr, ts) = prove_air_transparent(&air, &p_trans, &cols, backend, panel_cols);
        let (tvr, tv_ms) =
            verify_air_transparent(&air, &p_trans, &tp).expect("transparent verify failed");
        assert_eq!(tvr, tr);
        let env_t_len = WHIR_ENVELOPE_HEADER_LEN + tp.len();
        assert!(env_t_len < whir_prover::WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES);
        println!(
            "[{name} transparent] {env_t_len} B ({:.2} KiB, air={:.2} KiB) | prove={:.1} ms | verify={tv_ms:.2} ms | rss={:.1} MiB",
            env_t_len as f64 / 1024.0,
            ts.air_sumcheck_bytes as f64 / 1024.0,
            ts.prove_ms,
            peak_rss_mib()
        );

        let (zp, zr, zs) =
            prove_air_zk_seeded(&air, &p_zk, &cols, backend, panel_cols, Some(&seed));
        let (zvr, zv_ms) = verify_air_zk(&air, &p_zk, &zp).expect("ZK verify failed");
        assert_eq!(zvr, zr);
        let hdr = WhirEnvelopeHeaderV2::new(
            true,
            preset,
            p_zk.log_n as u16,
            p_zk.query_pow_bits as u8,
            p_zk.num_cols as u8,
            true,
            Hop3Tier::Shard1,
            dig,
            dig,
        );
        let mut env_z = Vec::with_capacity(WHIR_ENVELOPE_HEADER_LEN + zp.len());
        env_z.extend_from_slice(&hdr.encode(log_n == 23).expect("envelope header encode"));
        env_z.extend_from_slice(&zp);
        assert!(
            env_z.len() < WHIR_MAX_ENVELOPE_BYTES,
            "{name} ZK envelope exceeded {WHIR_MAX_ENVELOPE_BYTES} B: {} B",
            env_z.len()
        );
        let dec_hdr =
            WhirEnvelopeHeaderV2::decode(&env_z, log_n == 23, true).expect("envelope header decode");
        assert_eq!(dec_hdr, hdr);
        if let Some(ref ddir) = dump_dir {
            let tag = match preset {
                WhirEnvelopePreset::V7J => "v7j",
                WhirEnvelopePreset::Cdhz25 => "cdhz25",
            };
            std::fs::create_dir_all(ddir).expect("create WHIR_DUMP_DIR");
            std::fs::write(format!("{ddir}/m{log_n}_{tag}_trans_inner.bin"), &tp)
                .expect("write trans dump");
            std::fs::write(format!("{ddir}/m{log_n}_{tag}_zk_inner.bin"), &zp)
                .expect("write zk dump");
            std::fs::write(format!("{ddir}/m{log_n}_{tag}_zk_env.bin"), &env_z)
                .expect("write zk env dump");
            let meta = format!(
                "{{\"log_n\":{log_n},\"preset\":\"{tag}\",\"rom_len\":{},\"mem_size\":{mem_size},\
                 \"rom_dig\":\"{rom_dig:?}\",\"dig\":\"{dig:?}\",\"trans_root0\":\"{tr:?}\",\"zk_root0\":\"{zr:?}\"}}\n",
                prog.len()
            );
            std::fs::write(format!("{ddir}/m{log_n}_{tag}_meta.json"), meta)
                .expect("write meta");
        }
        println!(
            "[{name} v7-zk MSB  ] {} B ({:.2} KiB, air={:.2} KiB) | prove={:.1} ms | verify={zv_ms:.2} ms | rss={:.1} MiB\n",
            env_z.len(),
            env_z.len() as f64 / 1024.0,
            zs.air_sumcheck_bytes as f64 / 1024.0,
            zs.prove_ms,
            peak_rss_mib()
        );
    }
}

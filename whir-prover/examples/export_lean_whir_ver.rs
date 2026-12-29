//! Exports:
//! 1. `<out_dir>/whir_ver_tables_export.lean`: Exact Lean 4 `PhaseEntry` tables + `WhirVerConfig`
//!    definitions + pinned §8.7 `Digest64` constants for ALL production Option D2 Path I / Option A
//!    `Hop 3` (`CoreChipAir` v2) and `Hop 4` / `Hop 4a` / `Hop 4b` (`WhirVerAir`) configurations.
//! 2. `<out_dir>/whir_e2e_kats/`:
//!    - `direct_f904.bin`: Genuine Rust-proved Direct `F9 04` Transparent `WhirVerAir` envelope
//!      (`141 B` `WhirEnvelopeHeaderV2` + `pack_hop4_envelope`, verifying a real `CoreChipAir` v2
//!      `Hop 3` proof with non-zero PoW `query_pow_bits = 4`).
//!    - `bridged_f905.bin`: Genuine Rust-proved Bridged `F9 05` ZK (`via_m24_bridge = true`)
//!      `WhirVerAir` envelope verifying `Hop 4a` -> `Hop 3` with `query_pow_bits = 4` and seeded ZK.
//!    - `kats_meta.json`: Expected `(innerVkDigest64, claimDigest64, hop3VkDigest64, hop4aVkDigest64?)`,
//!      `WhirParams`, `WhirVerConfig` metadata, `root0`, and byte sizes.
//!    - `kats_configs.lean`: Exact Lean 4 `WhirParams`, `WhirVerConfig` (full chunked `phaseTable`),
//!      and expected `Digest64`s so Pure-Lean `Cryptix.CertiWHIR.Hop4Air` can live-verify both `.bin`
//!      envelopes directly!
//!
//! Usage: `cargo run --release --example export_lean_whir_ver -- <out_dir>`

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use p3_field::PrimeField64;
use whir_prover::WhirBackend;
use whir_prover::field_ext5::{Digest64, digest64_to_bytes};
use whir_prover::gadgets::{
    CoreChipAir, digest64_to_pub_io_tuples, micro_vm_boundary_tuples,
};
use whir_prover::hop3_v7_aggr_air::{
    HOP3_PUB_IO_DOMAIN, Hop3RomSpec, build_prog_verify_batch_v7, compute_hop3_vk_digest64,
};
use whir_prover::hop4_air::{prove_air_transparent, verify_air_transparent};
use whir_prover::hop4_whir_ver_air::{
    CompiledHop4WhirVer, Hop4InnerSpec, Hop4WhirVerAir, build_hop4_whir_ver, build_prog_verify_whir,
    compute_hop4a_vk_digest64, hop3_params_for_tier, hop4a_m24_params_for_preset,
    prove_hop4_bound_transparent, prove_hop4_bound_zk_seeded, prove_hop4_bridged_zk_seeded,
    verify_hop4_bound_envelope, verify_hop4_bound_envelope_bridged,
};
use whir_prover::micro_vm::{
    ProgramBuilder, compile_micro_vm_trace_to_air, compute_prog_rom_digest64, run_micro_vm,
};
use whir_prover::transcript::WhirDomain;
use whir_prover::whir::WhirParams;
use whir_prover::whir_ver_air::PhaseEntry;
use whir_prover::wire::{Hop3Tier, WhirEnvelopePreset};

fn hex64(d: &Digest64) -> String {
    let mut s = String::with_capacity(128);
    for b in digest64_to_bytes(d) {
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn lean_digest64(d: &Digest64) -> String {
    format!(
        "⟨0x{:016x}, 0x{:016x}, 0x{:016x}, 0x{:016x}, 0x{:016x}, 0x{:016x}, 0x{:016x}, 0x{:016x}⟩",
        d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]
    )
}

fn emit_lean_phase_table(out: &mut String, def_name: &str, table: &[PhaseEntry]) {
    const CHUNK: usize = 128;
    let num_chunks = table.len().div_ceil(CHUNK);
    for (ci, chunk) in table.chunks(CHUNK).enumerate() {
        let _ = writeln!(out, "private def {def_name}_c{ci} : Array PhaseEntry := #[");
        for (idx, e) in chunk.iter().enumerate() {
            let comma = if idx + 1 == chunk.len() { "" } else { "," };
            let _ = writeln!(
                out,
                "  pe {} {} {} {} {}{comma}",
                e.op,
                e.p0.as_canonical_u64(),
                e.p1.as_canonical_u64(),
                e.p2.as_canonical_u64(),
                e.nxt
            );
        }
        let _ = writeln!(out, "]\n");
    }
    let _ = writeln!(out, "def {def_name} : Array PhaseEntry :=");
    let parts: Vec<String> = (0..num_chunks).map(|ci| format!("{def_name}_c{ci}")).collect();
    let _ = writeln!(out, "  {}\n", parts.join(" ++ "));
}

fn lean_whir_params(p: &WhirParams, zk: bool) -> String {
    let qs: Vec<String> = p.queries.iter().map(|q| q.to_string()).collect();
    let mode = if zk { ".zk" } else { ".transparent" };
    let salt = if zk { 64usize } else { 0usize };
    format!(
        "{{ logNumRows := {}, numCols := {}, logBlowup0 := {}, foldingFactor := {}, \
         domainShrink := {}, logFinalPolyLen := {}, oodSamples := {}, queryPowBits := {}, \
         zkSaltBytes := {}, queries := [{}], mode := {}, capHeight := 0 }}",
        p.log_n,
        p.num_cols,
        p.initial_log_inv_rate,
        p.folding_factor,
        p.domain_shrink,
        p.final_log_len,
        p.ood_samples,
        p.query_pow_bits,
        salt,
        qs.join(", "),
        mode
    )
}

fn json_whir_params(p: &WhirParams, zk: bool) -> String {
    let qs: Vec<String> = p.queries.iter().map(|q| q.to_string()).collect();
    format!(
        "{{\"log_n\":{},\"num_cols\":{},\"initial_log_inv_rate\":{},\"folding_factor\":{},\
         \"domain_shrink\":{},\"final_log_len\":{},\"ood_samples\":{},\"query_pow_bits\":{},\
         \"zk\":{},\"salt_bytes\":{},\"queries\":[{}]}}",
        p.log_n,
        p.num_cols,
        p.initial_log_inv_rate,
        p.folding_factor,
        p.domain_shrink,
        p.final_log_len,
        p.ood_samples,
        p.query_pow_bits,
        zk,
        if zk { 64 } else { 0 },
        qs.join(",")
    )
}

/// Builds a genuine transparent `CoreChipAir` v2 `Hop 3` proof at small domain `h3_params`
/// (executing `READ_PUB_IO(0..7)` + `BLAKE2b-512` ROM authentication + `s_Mem` + `HALT_ACCEPT`).
fn build_kat_hop3_proof(
    h3_params: &WhirParams,
    tag: &[u8],
) -> (Vec<u8>, Hop3RomSpec, Digest64, Digest64) {
    let fake_vk = WhirDomain::TxInit.hash_digest64(&[b"kat-inner-vk-", tag].concat());
    let fake_claim = WhirDomain::TxInit.hash_digest64(&[b"kat-claim-", tag].concat());
    let mut pb = ProgramBuilder::new();
    pb.emit_prologue();
    pb.emit_read_pub_digest64(0, 128);
    pb.emit_read_pub_digest64(4, 144);
    pb.movi(1);
    pb.halt_accept();
    let prog = pb.finish();
    let rom_dig = compute_prog_rom_digest64(&prog);
    let mem_size = 160usize;
    let mut pub_io = BTreeMap::new();
    for (base, dig) in [(0u64, &fake_vk), (4u64, &fake_claim)] {
        for k in 0..4u64 {
            let w0 = dig[2 * k as usize];
            let w1 = dig[2 * k as usize + 1];
            pub_io.insert(base + k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
        }
    }
    let tr = run_micro_vm(&prog, &pub_io, &[], &[], mem_size, 4096).unwrap();
    let cols = compile_micro_vm_trace_to_air(&prog, &tr, h3_params.log_n);
    let mut h3_pub = Vec::with_capacity(144);
    h3_pub.extend_from_slice(HOP3_PUB_IO_DOMAIN);
    h3_pub.extend_from_slice(&digest64_to_bytes(&fake_vk));
    h3_pub.extend_from_slice(&digest64_to_bytes(&fake_claim));
    let mut h3_tuples = digest64_to_pub_io_tuples(0, &fake_vk);
    h3_tuples.extend(digest64_to_pub_io_tuples(4, &fake_claim));
    h3_tuples.extend(micro_vm_boundary_tuples(&rom_dig, prog.len(), mem_size));
    let h3_air = CoreChipAir::new(h3_pub, h3_tuples);
    let (h3_proof, _, _) = prove_air_transparent(&h3_air, h3_params, &cols, WhirBackend::Cpu, None);
    verify_air_transparent(&h3_air, h3_params, &h3_proof).unwrap();
    let h3_rom = Hop3RomSpec {
        prog_rom_digest_64: rom_dig,
        rom_len: prog.len(),
        mem_size,
        enforce_cdhz25_floor: false,
    };
    (h3_proof, h3_rom, fake_vk, fake_claim)
}

fn main() {
    let out_dir = PathBuf::from(
        std::env::args()
            .nth(1)
            .expect("usage: export_lean_whir_ver <out_dir>"),
    );

    if std::env::var("WHIR_M23_GPU_KAT").ok().as_deref() == Some("1") {
        fs::create_dir_all(&out_dir).expect("create out_dir");
        let backend = WhirBackend::best_available();
        let h3_params = WhirParams {
            log_n: 17,
            num_cols: 20,
            initial_log_inv_rate: 2,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 5,
            ood_samples: 2,
            query_pow_bits: 4,
            queries: vec![2, 2, 2, 2],
        };
        let h4_params = WhirParams::hop4_v7_j_zk(32);
        eprintln!(
            "[M23-WHIRVER-KAT] proving Hop 3 + locked Option A m=23 F9 05 ZK WhirVerAir (backend={})...",
            backend.name()
        );
        let (h3_proof, h3_rom, inner_vk, claim_digest) =
            build_kat_hop3_proof(&h3_params, b"blackwell-m23-whir-ver-zk");
        let hop3_vk = compute_hop3_vk_digest64(&h3_params, &inner_vk);
        let zk_seed = [0xD2u8; 32];
        let (env, root0, stats) = prove_hop4_bound_zk_seeded(
            &h3_params,
            &h3_rom,
            &h4_params,
            WhirEnvelopePreset::V7J,
            Hop3Tier::Shard1,
            &inner_vk,
            &claim_digest,
            &h3_proof,
            backend,
            Some(4),
            Some(&zk_seed),
        )
        .expect("m=23 WhirVerAir ZK prove failed");
        let (hdr, vr, v_ms) = verify_hop4_bound_envelope(
            &env,
            &inner_vk,
            &claim_digest,
            Some(&h3_params),
            Some(&h3_rom),
            Some(&h4_params),
            true,
        )
        .expect("m=23 WhirVerAir ZK Rust verify failed");
        assert!(hdr.is_zk() && !hdr.via_m24_bridge && vr == root0);
        let air = Hop4WhirVerAir::new(h3_params.clone(), h3_rom, inner_vk, claim_digest);
        let bin_path = out_dir.join("m23_whir_ver_zk.bin");
        fs::write(&bin_path, &env).expect("write m23_whir_ver_zk.bin");

        let mut lean = String::new();
        lean.push_str(
            "import Cryptix.CertiWHIR.Hop4Air\n\
             open Cryptix.CertiFRI.P3\n\
             open Cryptix.CertiWHIR\n\
             open Cryptix.CertiWHIR.Hop4Air\n\n\
             private def pe (op p0 p1 p2 nxt : Nat) : PhaseEntry :=\n\
             \x20 PhaseEntry.ofNat op p0 p1 p2 nxt\n\n",
        );
        let _ = writeln!(lean, "def m23InnerVk : Digest64 := {}", lean_digest64(&inner_vk));
        let _ = writeln!(lean, "def m23Claim : Digest64 := {}", lean_digest64(&claim_digest));
        let _ = writeln!(lean, "def m23Hop3Vk : Digest64 := {}", lean_digest64(&hop3_vk));
        let _ = writeln!(lean, "def m23Root0 : Digest64 := {}\n", lean_digest64(&root0));
        emit_lean_phase_table(&mut lean, "m23PhaseTable", &air.compiled.phase_table);
        let _ = writeln!(
            lean,
            "def m23Cfg : WhirVerConfig :=\n\
             \x20 {{ innerDagDigest64 := {},\n\
             \x20   dagLen := {},\n\
             \x20   memSize := {},\n\
             \x20   phaseTable := m23PhaseTable }}\n\n\
             def flipByte (bs : ByteArray) (idx : Nat) : ByteArray :=\n\
             \x20 bs.set! idx (bs.get! idx ^^^ 0x01)\n\n\
             def checkEnv (env : ByteArray) : Bool :=\n\
             \x20 match decodeWhirEnvelopeV2 env true true with\n\
             \x20 | none => false\n\
             \x20 | some (hdr, innerBody) =>\n\
             \x20   if hdr.innerVkDigest64 != m23InnerVk || hdr.claimDigest64 != m23Claim then false\n\
             \x20   else\n\
             \x20     let p := hop4ParamsForHeader hdr\n\
             \x20     verifyBoundHop4ZkForWhirVerWith blake2bWhirOracle m23Cfg p m23InnerVk m23Claim m23Hop3Vk innerBody none\n\n\
             def main (args : List String) : IO Unit := do\n\
             \x20 let path := args.head!\n\
             \x20 let env ← IO.FS.readBinFile path\n\
             \x20 let t0 ← IO.monoMsNow\n\
             \x20 let ok := checkEnv env\n\
             \x20 let dt := (← IO.monoMsNow) - t0\n\
             \x20 if !ok then throw (IO.userError \"UNMODIFIED LEAN WhirVerAir m=23 F9 05 ZK REJECTED!\")\n\
             \x20 let bHdr := checkEnv (flipByte env 20)\n\
             \x20 let bAir := checkEnv (flipByte env 200)\n\
             \x20 let bWhir := checkEnv (flipByte env (env.size - 100))\n\
             \x20 if bHdr || bAir || bWhir then throw (IO.userError \"TAMPER ACCEPTED!\")\n\
             \x20 IO.println s!\"[UNMODIFIED-LEAN-WHIRVER-M23-ZK-ACCEPT] {{env.size}} B | verify={{dt}} ms | tamper(hdr/air/whir)=REJECT\"\n",
            lean_digest64(&air.compiled.dag.digest_64),
            air.compiled.dag.entries.len(),
            air.compiled.mem_size,
        );
        fs::write(out_dir.join("verify_m23_whir_ver.lean"), &lean)
            .expect("write verify_m23_whir_ver.lean");
        println!(
            "[M23-WHIRVER-ZK] {} B ({:.2} KiB, air={:.2} KiB) | prove={:.1} ms | verify={v_ms:.2} ms",
            env.len(),
            env.len() as f64 / 1024.0,
            stats.air_sumcheck_bytes as f64 / 1024.0,
            stats.prove_ms,
        );
        return;
    }

    let kats_dir = out_dir.join("whir_e2e_kats");
    fs::create_dir_all(&kats_dir).expect("create output dirs");

    // ------------------------------------------------------------------------
    // 1. Export ALL production Option D2 Path I / Option A `WhirVerConfig`s + §8.7 digests
    // ------------------------------------------------------------------------
    let h3_prod = build_prog_verify_batch_v7(true);
    let h3_spec = Hop3RomSpec::production_cdhz25();
    assert_eq!(h3_spec.prog_rom_digest_64, h3_prod.prog_rom_digest_64);

    let tiers = [
        ("s1", "Shard1", Hop3Tier::Shard1),
        ("s5", "Shards5", Hop3Tier::Shards5),
        ("s8", "Shards8", Hop3Tier::Shards8),
    ];
    let presets = [
        ("v7J", "V7J", WhirEnvelopePreset::V7J),
        ("cdhz25", "Cdhz25", WhirEnvelopePreset::Cdhz25),
    ];

    let mut direct_compiled: Vec<(&str, &str, Hop3Tier, CompiledHop4WhirVer)> = Vec::new();
    for &(t_lean, t_rust, tier) in &tiers {
        let hp = hop3_params_for_tier(tier);
        let c = build_prog_verify_whir(&hp, &h3_spec);
        eprintln!(
            "[EXPORT] direct {t_rust:7}: phase_lut={}, dag_entries={}, mem={}, digest={}",
            c.phase_table.len(),
            c.dag.entries.len(),
            c.mem_size,
            hex64(&c.dag.digest_64)
        );
        direct_compiled.push((t_lean, t_rust, tier, c));
    }

    let mut bridged_compiled: Vec<(&str, &str, &str, CompiledHop4WhirVer)> = Vec::new();
    for &(t_lean, t_rust, tier) in &tiers {
        let h3_p = hop3_params_for_tier(tier);
        let h4a_c = &direct_compiled
            .iter()
            .find(|x| x.2 == tier)
            .unwrap()
            .3;
        for &(p_lean, p_rust, preset) in &presets {
            let h4a_p = hop4a_m24_params_for_preset(preset);
            let c4b = build_hop4_whir_ver(
                &h4a_p,
                &Hop4InnerSpec::WhirVerHop4a {
                    hop3_params: h3_p.clone(),
                    hop4a_dag_digest_64: h4a_c.dag.digest_64,
                    hop4a_dag_len: h4a_c.dag.entries.len(),
                    hop4a_mem_size: h4a_c.mem_size,
                    hop4a_phase_table: h4a_c.phase_table.clone(),
                },
            );
            eprintln!(
                "[EXPORT] bridged {t_rust:7}/{p_rust:6}: phase_lut={}, dag_entries={}, mem={}, digest={}",
                c4b.phase_table.len(),
                c4b.dag.entries.len(),
                c4b.mem_size,
                hex64(&c4b.dag.digest_64)
            );
            bridged_compiled.push((t_lean, p_lean, t_rust, c4b));
        }
    }

    // Deduplicate identical `phase_table`s across all 9 configs!
    let mut unique_tables: Vec<(String, Vec<PhaseEntry>)> = Vec::new();
    let mut table_name_for = |hint: &str, tbl: &[PhaseEntry]| -> String {
        for (existing_name, existing_tbl) in &unique_tables {
            if existing_tbl.as_slice() == tbl {
                return existing_name.clone();
            }
        }
        let name = format!("whirVerPhaseTable_{hint}");
        unique_tables.push((name.clone(), tbl.to_vec()));
        name
    };

    let mut direct_tbl_names = Vec::new();
    for (t_lean, _, _, c) in &direct_compiled {
        direct_tbl_names.push(table_name_for(&format!("direct_{t_lean}"), &c.phase_table));
    }
    let mut bridged_tbl_names = Vec::new();
    for (t_lean, p_lean, _, c) in &bridged_compiled {
        bridged_tbl_names.push(table_name_for(
            &format!("bridged_{t_lean}_{p_lean}"),
            &c.phase_table,
        ));
    }

    let mut lean = String::new();
    lean.push_str(
        "/-!\n\
         # Auto-Generated Production Option D2 Path I / Option A `WhirVerAir` Tables & Pinned §8.7 Digests\n\
         \n\
         Generated directly by `whir-prover/examples/export_lean_whir_ver.rs` (post-Helium QC P0-1/P0-2/P1-1/P2-1).\n\
         Chunked into `<= 128`-entry sub-arrays for fast, low-RSS Lean 4 elaboration.\n\
         -/\n\
         import Cryptix.CertiWHIR.Hop4Air\n\
         \n\
         namespace Cryptix.CertiWHIR.WhirVerTables\n\
         \n\
         open Cryptix.CertiFRI.Fields\n\
         open Cryptix.CertiWHIR\n\
         open Cryptix.CertiWHIR.Hop4Air\n\
         \n\
         private def pe (op p0 p1 p2 nxt : Nat) : PhaseEntry :=\n\
         \x20 PhaseEntry.ofNat op p0 p1 p2 nxt\n\
         \n\
         /-- Pinned production `Hop 3` (`CoreChipAir` v2 `PROG_VERIFY_BATCH_V7`, `cdhz25 = true`) metadata & `progRomDigest64` (`§8.7`). -/\n",
    );
    let _ = writeln!(lean, "def hop3Cdhz25RomLen : Nat := {}", h3_prod.prog.len());
    let _ = writeln!(lean, "def hop3Cdhz25MemSize : Nat := {}", h3_prod.mem_size);
    let _ = writeln!(
        lean,
        "def hop3Cdhz25ProgRomDigest64 : Digest64 :=\n  {}\n",
        lean_digest64(&h3_prod.prog_rom_digest_64)
    );

    eprintln!(
        "[EXPORT] emitting {} deduplicated PhaseEntry tables (out of 9 prod configs)",
        unique_tables.len()
    );
    for (name, tbl) in &unique_tables {
        emit_lean_phase_table(&mut lean, name, tbl);
    }

    for (idx, (t_lean, _, _, c)) in direct_compiled.iter().enumerate() {
        let _ = writeln!(
            lean,
            "def hop4DirectConfig_{t_lean} : WhirVerConfig :=\n\
             \x20 {{ innerDagDigest64 := {},\n\
             \x20   dagLen := {},\n\
             \x20   memSize := {},\n\
             \x20   phaseTable := {} }}\n",
            lean_digest64(&c.dag.digest_64),
            c.dag.entries.len(),
            c.mem_size,
            direct_tbl_names[idx]
        );
    }

    for (idx, (t_lean, p_lean, _, c)) in bridged_compiled.iter().enumerate() {
        let _ = writeln!(
            lean,
            "def hop4BridgedConfig_{t_lean}_{p_lean} : WhirVerConfig :=\n\
             \x20 {{ innerDagDigest64 := {},\n\
             \x20   dagLen := {},\n\
             \x20   memSize := {},\n\
             \x20   phaseTable := {} }}\n",
            lean_digest64(&c.dag.digest_64),
            c.dag.entries.len(),
            c.mem_size,
            bridged_tbl_names[idx]
        );
    }

    lean.push_str(concat!(
        "/-- Selects the exact production compiled `WhirVerConfig` for any `(viaM24Bridge, hop3Tier, preset)`. -/\n",
        "def prodWhirVerConfig (hdr : WhirEnvelopeHeaderV2) : WhirVerConfig :=\n",
        "  if !hdr.viaM24Bridge then\n",
        "    match hdr.hop3Tier with\n",
        "    | .s1 => hop4DirectConfig_s1\n",
        "    | .s5 => hop4DirectConfig_s5\n",
        "    | .s8 => hop4DirectConfig_s8\n",
        "  else\n",
        "    match hdr.hop3Tier, hdr.preset with\n",
        "    | .s1, .v7J    => hop4BridgedConfig_s1_v7J\n",
        "    | .s1, .cdhz25 => hop4BridgedConfig_s1_cdhz25\n",
        "    | .s5, .v7J    => hop4BridgedConfig_s5_v7J\n",
        "    | .s5, .cdhz25 => hop4BridgedConfig_s5_cdhz25\n",
        "    | .s8, .v7J    => hop4BridgedConfig_s8_v7J\n",
        "    | .s8, .cdhz25 => hop4BridgedConfig_s8_cdhz25\n",
        "\n",
        "end Cryptix.CertiWHIR.WhirVerTables\n",
    ));

    let tables_path = out_dir.join("whir_ver_tables_export.lean");
    fs::write(&tables_path, &lean).expect("write whir_ver_tables_export.lean");
    eprintln!("[EXPORT] wrote {} ({} bytes)", tables_path.display(), lean.len());

    // ------------------------------------------------------------------------
    // 2. Prove & export 2 real Rust Option D2 envelopes (`direct_f904.bin` & `bridged_f905.bin`)
    // ------------------------------------------------------------------------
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
    let h4a_params = WhirParams {
        log_n: 21,
        num_cols: 20,
        initial_log_inv_rate: 2,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 6,
        ood_samples: 2,
        query_pow_bits: 4,
        queries: vec![2, 2, 2, 2, 2],
    };
    let h4b_params = WhirParams {
        log_n: 22,
        num_cols: 20,
        initial_log_inv_rate: 2,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 7,
        ood_samples: 2,
        query_pow_bits: 4,
        queries: vec![2, 2, 2, 2, 2],
    };

    eprintln!("[KAT] proving genuine Hop 3 CoreChipAir v2 proof...");
    let (h3_proof, h3_rom, inner_vk, claim_digest) =
        build_kat_hop3_proof(&h3_params, b"lean-e2e-kat-v2");
    let hop3_vk = compute_hop3_vk_digest64(&h3_params, &inner_vk);
    let hop4a_vk = compute_hop4a_vk_digest64(&h4a_params, &inner_vk, &hop3_vk);

    eprintln!("[KAT] proving Direct F9 04 Transparent WhirVerAir envelope...");
    let (direct_env, direct_root0, _) = prove_hop4_bound_transparent(
        &h3_params,
        &h3_rom,
        &h4a_params,
        WhirEnvelopePreset::V7J,
        Hop3Tier::Shard1,
        &inner_vk,
        &claim_digest,
        &h3_proof,
        WhirBackend::Cpu,
        Some(4),
    )
    .expect("direct F9 04 KAT prove failed");
    let (dhdr, dvr, _) = verify_hop4_bound_envelope(
        &direct_env,
        &inner_vk,
        &claim_digest,
        Some(&h3_params),
        Some(&h3_rom),
        Some(&h4a_params),
        false,
    )
    .expect("direct F9 04 KAT Rust verify failed");
    assert!(!dhdr.is_zk() && !dhdr.via_m24_bridge && dvr == direct_root0);

    eprintln!("[KAT] proving Bridged F9 05 ZK (via_m24_bridge=true) WhirVerAir envelope...");
    let zk_seed = [0xD2u8; 32];
    let (bridged_env, bridged_root0, _, _) = prove_hop4_bridged_zk_seeded(
        &h3_params,
        &h3_rom,
        &h4a_params,
        &h4b_params,
        WhirEnvelopePreset::V7J,
        Hop3Tier::Shards8,
        &inner_vk,
        &claim_digest,
        &h3_proof,
        WhirBackend::Cpu,
        Some(4),
        Some(&zk_seed),
    )
    .expect("bridged F9 05 ZK KAT prove failed");
    let (bhdr, bvr, _) = verify_hop4_bound_envelope_bridged(
        &bridged_env,
        &inner_vk,
        &claim_digest,
        Some(&h3_params),
        Some(&h3_rom),
        Some(&h4a_params),
        Some(&h4b_params),
        false,
    )
    .expect("bridged F9 05 ZK KAT Rust verify failed");
    assert!(bhdr.is_zk() && bhdr.via_m24_bridge && bvr == bridged_root0);

    let direct_air = Hop4WhirVerAir::new(h3_params.clone(), h3_rom.clone(), inner_vk, claim_digest);
    let bridged_air = Hop4WhirVerAir::new_with_spec(
        h4a_params.clone(),
        Hop4InnerSpec::WhirVerHop4a {
            hop3_params: h3_params.clone(),
            hop4a_dag_digest_64: direct_air.compiled.dag.digest_64,
            hop4a_dag_len: direct_air.compiled.dag.entries.len(),
            hop4a_mem_size: direct_air.compiled.mem_size,
            hop4a_phase_table: direct_air.compiled.phase_table.clone(),
        },
        inner_vk,
        claim_digest,
    );

    fs::write(kats_dir.join("direct_f904.bin"), &direct_env).expect("write direct_f904.bin");
    fs::write(kats_dir.join("bridged_f905.bin"), &bridged_env).expect("write bridged_f905.bin");

    let json = format!(
        "{{\n\
         \x20 \"innerVkDigest64\": \"{}\",\n\
         \x20 \"claimDigest64\": \"{}\",\n\
         \x20 \"hop3VkDigest64\": \"{}\",\n\
         \x20 \"hop4aVkDigest64\": \"{}\",\n\
         \x20 \"hop3Params\": {},\n\
         \x20 \"direct_f904\": {{\n\
         \x20   \"file\": \"direct_f904.bin\",\n\
         \x20   \"bytes\": {},\n\
         \x20   \"root0\": \"{}\",\n\
         \x20   \"viaM24Bridge\": false,\n\
         \x20   \"hop4Params\": {},\n\
         \x20   \"innerDagDigest64\": \"{}\",\n\
         \x20   \"dagLen\": {},\n\
         \x20   \"memSize\": {},\n\
         \x20   \"phaseTableLen\": {}\n\
         \x20 }},\n\
         \x20 \"bridged_f905\": {{\n\
         \x20   \"file\": \"bridged_f905.bin\",\n\
         \x20   \"bytes\": {},\n\
         \x20   \"root0\": \"{}\",\n\
         \x20   \"viaM24Bridge\": true,\n\
         \x20   \"hop4aParams\": {},\n\
         \x20   \"hop4bParams\": {},\n\
         \x20   \"innerDagDigest64\": \"{}\",\n\
         \x20   \"dagLen\": {},\n\
         \x20   \"memSize\": {},\n\
         \x20   \"phaseTableLen\": {}\n\
         \x20 }}\n\
         }}\n",
        hex64(&inner_vk),
        hex64(&claim_digest),
        hex64(&hop3_vk),
        hex64(&hop4a_vk),
        json_whir_params(&h3_params, false),
        direct_env.len(),
        hex64(&direct_root0),
        json_whir_params(&h4a_params, false),
        hex64(&direct_air.compiled.dag.digest_64),
        direct_air.compiled.dag.entries.len(),
        direct_air.compiled.mem_size,
        direct_air.compiled.phase_table.len(),
        bridged_env.len(),
        hex64(&bridged_root0),
        json_whir_params(&h4a_params, false),
        json_whir_params(&h4b_params, true),
        hex64(&bridged_air.compiled.dag.digest_64),
        bridged_air.compiled.dag.entries.len(),
        bridged_air.compiled.mem_size,
        bridged_air.compiled.phase_table.len(),
    );
    fs::write(kats_dir.join("kats_meta.json"), &json).expect("write kats_meta.json");

    let mut kat_lean = String::new();
    kat_lean.push_str(
        "/-!\n\
         # Live Rust → Pure-Lean E2E KAT Configs (`direct_f904.bin` & `bridged_f905.bin`)\n\
         -/\n\
         import Cryptix.CertiWHIR.Hop4Air\n\
         \n\
         namespace Cryptix.CertiWHIR.KatConfigs\n\
         \n\
         open Cryptix.CertiFRI.Fields\n\
         open Cryptix.CertiWHIR\n\
         open Cryptix.CertiWHIR.Hop4Air\n\
         \n\
         private def pe (op p0 p1 p2 nxt : Nat) : PhaseEntry :=\n\
         \x20 PhaseEntry.ofNat op p0 p1 p2 nxt\n\n",
    );
    let _ = writeln!(kat_lean, "def katInnerVk : Digest64 := {}", lean_digest64(&inner_vk));
    let _ = writeln!(kat_lean, "def katClaim : Digest64 := {}", lean_digest64(&claim_digest));
    let _ = writeln!(kat_lean, "def katHop3Vk : Digest64 := {}", lean_digest64(&hop3_vk));
    let _ = writeln!(kat_lean, "def katHop4aVk : Digest64 := {}", lean_digest64(&hop4a_vk));
    let _ = writeln!(kat_lean, "def katDirectRoot0 : Digest64 := {}", lean_digest64(&direct_root0));
    let _ = writeln!(kat_lean, "def katBridgedRoot0 : Digest64 := {}", lean_digest64(&bridged_root0));
    let _ = writeln!(kat_lean, "def katHop3Params : WhirParams := {}", lean_whir_params(&h3_params, false));
    let _ = writeln!(kat_lean, "def katDirectParams : WhirParams := {}", lean_whir_params(&h4a_params, false));
    let _ = writeln!(kat_lean, "def katBridgedParams : WhirParams := {}\n", lean_whir_params(&h4b_params, true));
    emit_lean_phase_table(&mut kat_lean, "katDirectPhaseTable", &direct_air.compiled.phase_table);
    emit_lean_phase_table(&mut kat_lean, "katBridgedPhaseTable", &bridged_air.compiled.phase_table);
    let _ = writeln!(
        kat_lean,
        "def katDirectConfig : WhirVerConfig :=\n\
         \x20 {{ innerDagDigest64 := {},\n\
         \x20   dagLen := {},\n\
         \x20   memSize := {},\n\
         \x20   phaseTable := katDirectPhaseTable }}\n\n\
         def katBridgedConfig : WhirVerConfig :=\n\
         \x20 {{ innerDagDigest64 := {},\n\
         \x20   dagLen := {},\n\
         \x20   memSize := {},\n\
         \x20   phaseTable := katBridgedPhaseTable }}\n\n\
         end Cryptix.CertiWHIR.KatConfigs\n",
        lean_digest64(&direct_air.compiled.dag.digest_64),
        direct_air.compiled.dag.entries.len(),
        direct_air.compiled.mem_size,
        lean_digest64(&bridged_air.compiled.dag.digest_64),
        bridged_air.compiled.dag.entries.len(),
        bridged_air.compiled.mem_size,
    );
    fs::write(kats_dir.join("kats_configs.lean"), &kat_lean).expect("write kats_configs.lean");

    eprintln!(
        "[KAT DONE] direct_f904={} B, bridged_f905={} B written to {}",
        direct_env.len(),
        bridged_env.len(),
        kats_dir.display()
    );
}

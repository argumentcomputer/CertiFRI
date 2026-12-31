//! Export the canonical production DAGs for the independent Lean checker.
use std::{collections::BTreeSet, env, fs, path::Path};
use whir_prover::{
    field_ext5::digest64_to_bytes,
    hop3_v7_aggr_air::Hop3RomSpec,
    hop4_whir_ver_air::{
        CompiledHop4WhirVer, Hop4InnerSpec, build_hop4_whir_ver, build_prog_verify_whir,
        hop3_params_for_tier, hop4a_m24_params_for_preset,
    },
    whir_ver_air::DagEntry,
    wire::{Hop3Tier, WhirEnvelopePreset},
};

fn emit(path: &Path, label: &str, prog: &CompiledHop4WhirVer) -> std::io::Result<()> {
    let mut bytes = Vec::with_capacity(16 * prog.dag.entries.len());
    let mut keys = BTreeSet::new();
    let mut out = |r: u16| {
        // Production tables must satisfy Lean's checkProductionDag. It also
        // excludes the low registers used by the generic padding convention.
        assert!((349..32768).contains(&r), "{label}: unexpected output {r}");
        assert!(keys.insert(r), "{label}: duplicate output {r}");
    };
    for e in &prog.dag.entries {
        match *e {
            DagEntry::Const { reg, .. } => out(reg),
            DagEntry::Ops(a, b) => {
                out(a.to);
                out(b.to);
            }
        }
        bytes.extend_from_slice(&e.encode_16b());
    }
    let hash = digest64_to_bytes(&prog.dag.digest_64);
    let digest: String = hash.iter().map(|b| format!("{b:02x}")).collect();
    println!(
        "{label} {} {} {} {} {digest}",
        prog.dag.entries.len(),
        keys.len(),
        keys.first().unwrap(),
        keys.last().unwrap()
    );
    fs::write(path.join(format!("{label}.bin")), bytes)
}

fn main() -> std::io::Result<()> {
    let path = env::args_os()
        .nth(1)
        .expect("provide a destination directory");
    let path = Path::new(&path);
    fs::create_dir_all(path)?;
    let h3 = Hop3RomSpec::production_cdhz25();
    for (name, tier) in [
        ("s1", Hop3Tier::Shard1),
        ("s5", Hop3Tier::Shards5),
        ("s8", Hop3Tier::Shards8),
    ] {
        let params = hop3_params_for_tier(tier);
        let direct = build_prog_verify_whir(&params, &h3);
        emit(path, &format!("direct_{name}"), &direct)?;
        for (p, preset) in [
            ("v7J", WhirEnvelopePreset::V7J),
            ("cdhz25", WhirEnvelopePreset::Cdhz25),
        ] {
            let bridge = build_hop4_whir_ver(
                &hop4a_m24_params_for_preset(preset),
                &Hop4InnerSpec::WhirVerHop4a {
                    hop3_params: params.clone(),
                    hop4a_dag_digest_64: direct.dag.digest_64,
                    hop4a_dag_len: direct.dag.entries.len(),
                    hop4a_mem_size: direct.mem_size,
                    hop4a_phase_table: direct.phase_table.clone(),
                },
            );
            emit(path, &format!("bridged_{name}_{p}"), &bridge)?;
        }
    }
    Ok(())
}

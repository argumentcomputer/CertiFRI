//! Report physical v7 verifier input sizes before allocating a trace.
//! This is a sizing utility. The key here is supplied by the caller.
use std::{env, fs, time::Instant};

use whir_prover::{
    AkitaExecution,
    akita_trace::{measure_hop25_execution, wide::WideInstance},
    field_ext5::{digest64_to_bytes, val_to_le_bytes},
    gadgets::{AIR_BANKS, BLAKE2B_MACRO_ROWS, XOR_LUT_MACRO_ROWS},
    hop3_v7_aggr_air::v7_claim_digest64,
    v7_wire::{V7Node, decode_v7_key_bytes, decode_v7_pinned_batch_proof, verify_v7_batch_ref},
};

fn report(result: &AkitaExecution) {
    let limit = (1usize << 22) / AIR_BANKS - XOR_LUT_MACRO_ROWS;
    let hash = result.runtime_compressions * (BLAKE2B_MACRO_ROWS + 4);
    let rom = (result.rom_len / 8) * (BLAKE2B_MACRO_ROWS + 4);
    let other = result.macros - result.steps - result.memory_cells - hash - rom;
    println!(
        "steps={} macros={} memory_cells={} runtime_b2={} runtime_b2_rows={hash} rom_b2_rows={rom} other_rows={other} lut_rows={XOR_LUT_MACRO_ROWS} log_n={} m22_capacity={limit} m22_excess={} m22_geometry_fits={}",
        result.steps,
        result.macros,
        result.memory_cells,
        result.runtime_compressions,
        result.log_n,
        result.macros.saturating_sub(limit),
        result.macros <= limit && result.air_dimensions_fit
    );
}

fn hex(d: &[u64; 8]) -> String {
    digest64_to_bytes(d)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn check_wide(air: WideInstance) -> Result<(), String> {
    report(air.execution());
    let tic = Instant::now();
    let stats = air.check(&[])?;
    println!(
        "host_wide_replay=true checked_macros={} lut_start={} cpu_start={} logup_points=1 replay_ms={:.3}",
        stats.total_macros,
        stats.lut_start,
        stats.cpu_start,
        tic.elapsed().as_secs_f64() * 1e3
    );
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut paths = env::args_os().skip(1).collect::<Vec<_>>();
    let wide = paths.first().is_some_and(|p| p == "--check-wide");
    if wide {
        paths.remove(0);
    }
    if let [mode, root_vk, original, vk, envelope, narrow] = paths.as_slice()
        && mode == "--hop25"
    {
        let root = fs::read(root_vk)?;
        let original = fs::read(original)?;
        let key = fs::read(vk)?;
        let proof = fs::read(envelope)?;
        let claim = fs::read(narrow)?;
        if wide {
            check_wide(WideInstance::hop25(&root, &original, &key, &proof, &claim)?)?;
            return Ok(());
        }
        let tic = Instant::now();
        let result = measure_hop25_execution(&root, &original, &key, &proof, &claim)?;
        println!(
            "hop25_pair_checked=true proof_bytes={} root_claim={} narrow_claim={} input_and_vm_ms={:.3} {result:?}",
            proof.len(),
            hex(&v7_claim_digest64(&original[16..])),
            hex(&v7_claim_digest64(&claim[16..])),
            tic.elapsed().as_secs_f64() * 1e3,
        );
        report(&result);
        return Ok(());
    }
    if paths.len() != 3 {
        return Err("expected [--check-wide] VK F900_ENVELOPE CLAIMS or [--check-wide] --hop25 ROOT_VK ROOT_CLAIMS HOP25_VK HOP25_F900 HOP25_CLAIMS".into());
    }
    let vk = fs::read(&paths[0])?;
    let bytes = fs::read(&paths[1])?;
    let claims = fs::read(&paths[2])?;
    if claims.len() != 160
        || claims[..8] != 1u64.to_le_bytes()
        || claims[8..16] != 18u64.to_le_bytes()
    {
        return Err("expected a single 18-word claim".into());
    }
    let tic = Instant::now();
    let sys = decode_v7_key_bytes(&vk, true).map_err(|e| format!("{e:?}"))?;
    let auth = sys.vk_auth_digest_64();
    let expected = env::var_os("AKITA_EXPECT_AUTH");
    if let Some(pin) = &expected {
        if hex(&auth) != pin.to_str().ok_or("invalid trusted key pin")? {
            return Err("wrong authentication pin".into());
        }
    } else if wide {
        return Err("direct --check-wide requires AKITA_EXPECT_AUTH".into());
    }
    let circuits = &sys.circuits;
    let sizes = |f: fn(&whir_prover::v7_wire::V7KeyCircuit) -> usize| {
        let max = circuits.iter().map(f).max().unwrap_or_default();
        (circuits.iter().map(f).sum::<usize>(), max)
    };
    println!(
        "vk_bytes={} circuits={} auth={}",
        vk.len(),
        circuits.len(),
        hex(&auth)
    );
    println!(
        "key totals and maxima: nodes={:?} constants={:?} zeros={:?} lookups={:?} args={:?}",
        sizes(|c| c.nodes.len()),
        sizes(|c| c
            .nodes
            .iter()
            .filter(|x| matches!(x, V7Node::Const(_)))
            .count()),
        sizes(|c| c.zeros.len()),
        sizes(|c| c.lookups.len()),
        sizes(|c| c.lookups.iter().map(|l| l.args.len()).sum())
    );
    println!(
        "trace widths: main={:?} stage2={:?} quotient={:?} fixed={:?}",
        sizes(|c| c.main_width),
        sizes(|c| c.stage2_width()),
        sizes(|c| c.quotient_degree() * 5),
        sizes(|c| c.preprocessed_width)
    );
    if bytes.len() <= 141
        || bytes[..4] != [0xf9, 0, 0, 6]
        || bytes[4] != 5
        || usize::from(bytes[5]) != sys.params.log_blowup
        || usize::from(u16::from_le_bytes([bytes[6], bytes[7]])) != sys.params.num_queries
        || usize::from(bytes[8]) != sys.params.query_pow_bits
        || usize::from(bytes[9]) != sys.params.max_log_arity
        || usize::from(bytes[10]) != sys.params.log_final_poly_len
        || bytes[11] > 1
        || bytes[12] != 0
        || bytes[13..77] != digest64_to_bytes(&sys.vk_digest_64)
        || bytes[77..141] != digest64_to_bytes(&v7_claim_digest64(&claims[16..]))
    {
        return Err("envelope, claim or circuit digest mismatch".into());
    }
    let batch = decode_v7_pinned_batch_proof(&bytes[141..]).map_err(|e| format!("{e:?}"))?;
    let actual = batch.flattened_claims();
    if actual.len() != 1
        || actual[0].len() != 18
        || !actual[0]
            .iter()
            .copied()
            .flat_map(val_to_le_bytes)
            .eq(claims[16..].iter().copied())
    {
        return Err("inner claims mismatch".into());
    }
    println!(
        "proof_bytes={} claims={} shards={} pinned={} queries={} pow={}",
        bytes.len(),
        claims.len(),
        batch.headers.len(),
        batch.pinned.iter().flatten().map(Vec::len).sum::<usize>(),
        sys.params.num_queries,
        sys.params.query_pow_bits
    );
    for h in &batch.headers {
        let mut rows = 0u64;
        let mut lookups = 0u64;
        let mut deg = h.log_degrees.iter();
        for (i, (c, active)) in sys.circuits.iter().zip(&h.active).enumerate() {
            if *active {
                let k = *deg.next().ok_or("missing degree")?;
                if usize::from(k) > sys.max_log_degree() || k > 32 {
                    return Err("invalid trace height".into());
                }
                let height = 1u64 << k;
                rows += height;
                lookups = lookups
                    .checked_add(height * c.lookups.len() as u64)
                    .ok_or("lookup count overflow")?;
                if c.preprocessed_height != 0 && c.preprocessed_height as u64 != height {
                    println!("fixed height mismatch {i}");
                }
            } else if c.preprocessed_height != 0 {
                println!("inactive preprocessed {i}");
            }
        }
        println!(
            "rows={rows} lookups={lookups} messages={} claims={:?} active_bitmap={} allowed_height={}",
            batch.messages.len(),
            h.claims.iter().map(Vec::len).collect::<Vec<_>>(),
            h.active.len(),
            sys.max_log_degree()
        );
    }
    for s in &batch.proofs {
        let ops = &s.opening_proof;
        println!("commit_pow={:?}", ops.commit_pow_witnesses);
        let claimed = [
            &s.stage1_opened,
            &s.stage2_opened,
            &s.quotient_opened,
            &s.preprocessed_opened,
        ]
        .into_iter()
        .flatten()
        .flatten()
        .map(Vec::len)
        .sum::<usize>();
        println!(
            "active={} matrices={} claimed_excl_pins={} folds={} final={} siblings={} degrees={:?}",
            s.active.iter().filter(|a| **a).count(),
            ops.input_openings
                .iter()
                .filter_map(|o| o.opened_values.first())
                .map(Vec::len)
                .sum::<usize>(),
            claimed,
            ops.commit_phase_commits.len(),
            ops.final_poly.len(),
            ops.input_openings
                .iter()
                .map(|o| o.sibling_hashes.len())
                .sum::<usize>(),
            s.log_degrees
        );
    }
    println!("decode_ms={:.3}", tic.elapsed().as_secs_f64() * 1e3);
    let t = Instant::now();
    verify_v7_batch_ref(&sys, &batch).map_err(|e| format!("{e:?}"))?;
    println!(
        "v7_checked=true verify_ms={:.3}",
        t.elapsed().as_secs_f64() * 1e3
    );
    if wide {
        check_wide(WideInstance::direct(
            &vk,
            &bytes,
            &claims,
            &digest64_to_bytes(&auth),
        )?)?;
    } else if expected.is_some() {
        let t = Instant::now();
        let result =
            whir_prover::measure_akita_execution(&vk, &bytes, &claims, &digest64_to_bytes(&auth))?;
        println!("vm_ms={:.3} {result:?}", t.elapsed().as_secs_f64() * 1e3);
        report(&result);
    }
    Ok(())
}

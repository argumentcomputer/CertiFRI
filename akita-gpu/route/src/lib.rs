//! Host-verified trace commitments for the Ix Route A CPU benchmark.
//! This crate makes no production or zero-knowledge verification claim.

#[path = "../../route_pcs.rs"]
pub mod pcs;
mod link;
pub mod link_math;
pub mod link_source;
pub mod link_wire;

mod packet;
mod trace;

use std::time::Instant;
use trace::Instance;
use whir_prover::{
    check_air_targets, field_ext5::bytes_to_digest64, hop3_params_for_tier, prove_air_external_cpu,
    verify_air_external, AkitaTrace, Hop3Tier, WhirParams,
};

pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum Mode {
    Tapes = 1,
    Air = 2,
}

pub struct Inputs {
    pub auth: [u8; 64],
    pub vk: Vec<u8>,
    pub envelope: Vec<u8>,
    pub claims: Vec<u8>,
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn params(trace: &AkitaTrace) -> Result<WhirParams> {
    // These parameters determine the transparent AIR challenge seed.
    // There is no WHIR prover or oracle in this experimental path.
    let tier = match trace.log_n {
        24 => Hop3Tier::Shard1,
        26 => Hop3Tier::Shards5,
        27 => Hop3Tier::Shards8,
        _ => return Err("no pinned Hop 3 transcript parameters for this trace height".into()),
    };
    let p = hop3_params_for_tier(tier);
    if p.log_n != trace.log_n {
        return Err("transcript height mismatch".into());
    }
    Ok(p)
}

fn verify_air(trace: &AkitaTrace, root: &[u8; 64], air: &[u8]) -> Result<()> {
    let start = Instant::now();
    let opening = verify_air_external(&trace.air, &params(trace)?, &bytes_to_digest64(root), air)
        .map_err(|e| format!("AIR rejected: {e:?}"))?;
    let verify = ms(start);
    let start = Instant::now();
    check_air_targets(&trace.cols, &opening).map_err(|e| format!("trace MLE rejected: {e:?}"))?;
    println!(
        "air_verified_ms={verify:.3} targets=20 targets_checked_ms={:.3}",
        ms(start)
    );
    Ok(())
}

fn instance(input: &Inputs, mode: Mode) -> Result<Instance> {
    let now = Instant::now();
    let t = Instance::build(input, mode)?;
    println!(
        "stage={mode:?} input_envelope_bytes={} witness_ms={:.3}",
        input.envelope.len(),
        ms(now)
    );
    Ok(t)
}

/// Return a public benchmark packet. A recipient must also receive the
/// original envelope and replay it. The AIR and PCS evaluate different fields.
pub fn prove(input: &Inputs, mode: Mode, controls: bool) -> Result<Vec<u8>> {
    let t = instance(input, mode)?;
    let start = Instant::now();
    let p = pcs::prove(t.nv, &t.words, &t.context)?;
    let elapsed = ms(start);
    println!("pcs_total_ms={elapsed:.3} setup_ms={:.3} import_ms={:.3} commit_ms={:.3} eval_ms={:.3} open_ms={:.3} group_bytes={} opening_bytes={} pcs_bytes={}",p.setup_ms,p.import_ms,p.commit_ms,p.evaluate_ms,p.open_ms,p.group_bytes,p.proof_bytes,p.wire.len());
    drop(t.words);
    let start = Instant::now();
    pcs::verify(t.nv, &t.context, &p.pins, &p.wire)?;
    println!("pcs_verified_ms={:.3}", ms(start));
    if controls {
        pcs::negative_checks(t.nv, &t.context, &p.pins, &p.wire)?;
        println!("rejected=value,opening,context,pin,trailing");
    }
    let mut air = Vec::new();
    if let Some(trace) = t.trace {
        let root = bytes_to_digest64(&p.pins.commitment);
        let start = Instant::now();
        let outer = prove_air_external_cpu(&trace.air, &params(&trace)?, &trace.cols, &root)
            .map_err(|e| format!("outer proving failed: {e:?}"))?;
        println!("air_prove_and_selfcheck_ms={:.3}", ms(start));
        air = outer.payload;
        verify_air(&trace, &p.pins.commitment, &air)?;
    }
    let out = packet::encode(mode, &p.wire, &air)?;
    println!(
        "air_bytes={} packet_bytes={} total_including_v7={} requires_v7_replay=true",
        air.len(),
        out.len(),
        input.envelope.len() + out.len()
    );
    Ok(out)
}

/// Independently execute the v7 verifier, reconstruct the source and
/// require its commitment to agree with the submitted public opening.
pub fn verify(input: &Inputs, mode: Mode, bytes: &[u8]) -> Result<()> {
    let packet = packet::parse(mode, bytes)?;
    let t = instance(input, mode)?;
    let header = pcs::inspect(t.nv, &t.context, packet.pcs)?;
    if header.word_count != t.words.len() {
        return Err("input shape mismatch".into());
    }
    let start = Instant::now();
    let pins = pcs::recommit(t.nv, &t.words, &t.context)?;
    if header != pins {
        return Err("unexpected committed trace".into());
    }
    drop(t.words);
    println!("recommit_ms={:.3}", ms(start));
    let start = Instant::now();
    pcs::verify(t.nv, &t.context, &pins, packet.pcs)?;
    println!("pcs_verified_ms={:.3}", ms(start));
    if let Some(trace) = t.trace {
        verify_air(&trace, &pins.commitment, packet.air)?;
    }
    println!("verified=true requires_v7_replay=true");
    Ok(())
}

//! Print the public diagnostic site records of the selected fp128
//! verifier. This is structural instrumentation on a public fixture.
//! It gives the parser no authority to select a schedule or an input.
use akita_transcript::{clear_thread_events, thread_events, ProtocolSiteId, TranscriptEvent};
use ix_prover_akita::{pcs, Result};
use std::{env, fs::File, io::Read, path::Path};

fn read(path: &Path, max: u64) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    File::open(path)?.take(max + 1).read_to_end(&mut out)?;
    if out.len() as u64 > max {
        return Err("oversize input".into());
    }
    Ok(out)
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if let [subcommand, n] = args.as_slice() {
        if subcommand == "profile" {
            let nv = n.to_str().ok_or("expected nv")?.parse::<usize>()?;
            if !matches!(nv, 28 | 30 | 32) {
                return Err("unsupported profile".into());
            }
            let (bytes, schedule) = pcs::transcript_profile(nv)?;
            for b in bytes {
                print!("{b:02x}");
            }
            println!("\n{schedule}");
            return Ok(());
        }
    }
    let [directory] = args.as_slice() else {
        return Err("usage: akita-transcript REPLAY_DIRECTORY".into());
    };
    let dir = Path::new(directory);
    let ctx = read(&dir.join("context.bin"), 264)?;
    let wire = read(&dir.join("pcs.bin"), 1 << 20)?;
    let nv = *wire.get(8).ok_or("short PCS packet")? as usize;
    if ctx.len() != 264 || !matches!(nv, 28 | 30) {
        return Err("unsupported fixture".into());
    }
    let pins = pcs::inspect(nv, &ctx, &wire)?;
    if pins.commitment.as_slice() != read(&dir.join("root.bin"), 64)? {
        return Err("wrong fixture commitment".into());
    }
    clear_thread_events();
    pcs::verify(nv, &ctx, &pins, &wire)?;
    let records = thread_events();
    if records.is_empty() {
        return Err("missing logging-transcript feature".into());
    }
    eprintln!("nv={nv} sites={}", records.len());
    println!("family invocation level stage round group limb detail kind atoms encoded challenge");
    for TranscriptEvent::Context(r) in records {
        let s = ProtocolSiteId::from_bytes(r.site_id);
        println!(
            "{} {} {} {} {} {} {} {} {} {} {} {}",
            s.family,
            s.invocation,
            s.level,
            s.stage,
            s.round,
            s.group,
            s.limb,
            s.detail,
            r.kind,
            r.atom_count,
            r.encoded_bytes,
            r.challenge_bytes
        );
    }
    Ok(())
}

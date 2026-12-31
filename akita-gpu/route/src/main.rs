use ix_prover_akita::{Inputs, Mode, Result};
use std::io::{Read, Write};
use std::path::Path;
use std::{env, fs, time::Instant};

fn load(path: &Path, limit: u64) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    fs::File::open(path)?
        .take(limit + 1)
        .read_to_end(&mut bytes)?;
    if bytes.is_empty() || bytes.len() as u64 > limit {
        return Err("invalid input size".into());
    }
    Ok(bytes)
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [cmd, vk, batch, claims, pin, path] = args.as_slice() else {
        return Err("usage: ix-prover-akita {prove-tapes|verify-tapes|prove-air|verify-air} VK ENVELOPE CLAIMS TRUSTED_AUTH_HEX PACKET".into());
    };
    let (mode, prove) = match cmd.to_str() {
        Some("prove-tapes") => (Mode::Tapes, true),
        Some("verify-tapes") => (Mode::Tapes, false),
        Some("prove-air") => (Mode::Air, true),
        Some("verify-air") => (Mode::Air, false),
        _ => return Err("unknown command".into()),
    };
    if prove && Path::new(path).exists() {
        return Err("refusing to overwrite packet".into());
    }
    let hex = pin
        .to_str()
        .filter(|s| s.len() == 128 && s.bytes().all(|b| b.is_ascii_hexdigit()))
        .ok_or("expected a 64-byte authenticator in hex")?;
    let mut auth = [0; 64];
    for (i, b) in auth.iter_mut().enumerate() {
        *b = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16)?;
    }
    let input = Inputs {
        auth,
        vk: load(vk.as_ref(), 1 << 24)?,
        envelope: load(batch.as_ref(), 1 << 28)?,
        claims: load(claims.as_ref(), 160)?,
    };
    let start = Instant::now();
    if prove {
        let proof =
            ix_prover_akita::prove(&input, mode, env::var_os("AKITA_BENCH_CONTROLS").is_some())?;
        let mut f = fs::File::create_new(path)?;
        f.write_all(&proof)?;
        f.sync_all()?;
    } else {
        ix_prover_akita::verify(&input, mode, &load(path.as_ref(), 1 << 20)?)?;
    }
    println!(
        "elapsed_ms={:.3} certified=false",
        start.elapsed().as_secs_f64() * 1e3
    );
    Ok(())
}

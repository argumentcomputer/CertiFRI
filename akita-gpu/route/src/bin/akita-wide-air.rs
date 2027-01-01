//! Public CPU replay benchmark for the wide v7 verifier.
//!
//! Proving and replay require the original transparent v7 statement. The PCS
//! opens a packed Fp128 table. The AIR uses Goldilocks extension targets.
//! Their correspondence is checked by host replay of every witness row.
//! No new Ix envelope or standalone verification path is introduced.

use ix_prover_akita::{pcs, Result};
use std::{
    env,
    ffi::OsString,
    fs::{self, File},
    io::{Read, Write},
    path::Path,
    time::Instant,
};
use whir_prover::{
    akita_trace::wide::WideInstance,
    check_air_targets,
    field_ext5::{bytes_to_digest64, push_ext5_le, val_to_le_bytes, EXT5_BYTES, GOLDILOCKS_ORDER},
    gadgets::{AIR_BANKS, AIR_NUM_COLS, XOR_LUT_MACRO_ROWS},
    hop3_params_for_tier, prove_air_external_cpu, verify_air_external, AirSpec, ExternalAirOpening,
    Hop3Tier, Val, WhirParams,
};

const USAGE: &str = "akita-wide-air {prove|prove-pcs|resume-air|verify|verify-pcs} DIR \
    (--hop25 ROOT_VK ROOT_CLAIMS HOP25_VK F900 HOP25_CLAIMS | --direct VK F900 CLAIMS AUTH_HEX)";
const WORDS_PER_MACRO: usize = AIR_BANKS * AIR_NUM_COLS / 2;
const MAX_PROOF: usize = 1 << 20;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Command {
    Prove,
    ProvePcs,
    ResumeAir,
    Verify,
    VerifyPcs,
}

impl Command {
    fn parse(s: &OsString) -> Result<Self> {
        Ok(match s.to_str() {
            Some("prove") => Self::Prove,
            Some("prove-pcs") => Self::ProvePcs,
            Some("resume-air") => Self::ResumeAir,
            Some("verify") => Self::Verify,
            Some("verify-pcs") => Self::VerifyPcs,
            _ => return Err(USAGE.into()),
        })
    }

    fn fresh(self) -> bool {
        matches!(self, Self::Prove | Self::ProvePcs)
    }

    fn pcs_only(self) -> bool {
        matches!(self, Self::ProvePcs | Self::VerifyPcs)
    }
}

fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
}

fn read(path: impl AsRef<Path>, max: usize) -> Result<Vec<u8>> {
    let path = path.as_ref();
    let mut data = Vec::new();
    File::open(path)?
        .take(max as u64 + 1)
        .read_to_end(&mut data)?;
    if data.is_empty() || data.len() > max {
        return Err(format!("invalid length for {}", path.display()).into());
    }
    Ok(data)
}

fn save(dir: &Path, name: &str, bytes: &[u8]) -> Result<()> {
    let mut file = File::create_new(dir.join(name))?;
    file.write_all(bytes)?;
    file.sync_all()?;
    Ok(())
}

fn sync_phase(dir: &Path) -> Result<()> {
    #[cfg(unix)]
    File::open(dir)?.sync_all()?;
    std::io::stdout().flush()?;
    Ok(())
}

fn decode_pin(hex: &OsString) -> Result<[u8; 64]> {
    let s = hex
        .to_str()
        .filter(|s| s.len() == 128 && s.bytes().all(|b| b.is_ascii_hexdigit()))
        .ok_or("expected a trusted 64-byte VK authenticator in hex")?;
    let mut pin = [0; 64];
    for (i, x) in pin.iter_mut().enumerate() {
        *x = u8::from_str_radix(&s[2 * i..2 * i + 2], 16)?;
    }
    Ok(pin)
}

fn instance(args: &[OsString]) -> Result<WideInstance> {
    let vk = |path: &OsString| read(path, 1 << 24);
    let proof = |path: &OsString| read(path, 1 << 28);
    match args {
        [mode, root, original, key, batch, claims] if mode == "--hop25" => Ok(WideInstance::hop25(
            &vk(root)?,
            &read(original, 160)?,
            &vk(key)?,
            &proof(batch)?,
            &read(claims, 176)?,
        )?),
        [mode, key, batch, claims, pin] if mode == "--direct" => {
            let auth = decode_pin(pin)?;
            Ok(WideInstance::direct(
                &vk(key)?,
                &proof(batch)?,
                &read(claims, 160)?,
                &auth,
            )?)
        }
        _ => Err(USAGE.into()),
    }
}

struct Layout {
    params: WhirParams,
    macros: usize,
    lut: usize,
    count: usize,
    nv: usize,
}

impl Layout {
    fn new(log_n: usize, macros: usize) -> Result<Self> {
        let tier = match log_n {
            24 => Hop3Tier::Shard1,
            26 => Hop3Tier::Shards5,
            27 => Hop3Tier::Shards8,
            _ => return Err("no supported wide AIR height for this input".into()),
        };
        let params = hop3_params_for_tier(tier);
        params
            .validate()
            .map_err(|e| format!("AIR parameters: {e:?}"))?;
        if params.log_n != log_n || params.num_cols != AIR_NUM_COLS {
            return Err("mismatched wide AIR geometry".into());
        }
        let lut = (1usize << (log_n - 2)) - XOR_LUT_MACRO_ROWS;
        if macros == 0 || macros > lut {
            return Err("compute rows overlap the lookup table".into());
        }
        let count = (macros + XOR_LUT_MACRO_ROWS) * WORDS_PER_MACRO;
        let nv = [24, 26, 28, 30]
            .into_iter()
            .find(|&n| count <= 1usize << n)
            .ok_or("live prefix exceeds the nv=30 schedule")?;
        Ok(Self {
            params,
            macros,
            lut,
            count,
            nv,
        })
    }

    fn total(&self) -> usize {
        self.lut + XOR_LUT_MACRO_ROWS
    }
}

fn live_words(air: &WideInstance, shape: &Layout) -> Result<Vec<u128>> {
    let mut words = Vec::new();
    words.try_reserve_exact(shape.count)?;
    let stats = air.stream(|g, row| {
        if (shape.macros..shape.lut).contains(&g) {
            if row.iter().flatten().any(|&x| x != Val::new(0)) {
                return Err(format!("nonzero omitted row {g}"));
            }
            return Ok(());
        }
        for bank in row {
            for pair in bank.chunks_exact(2) {
                let lo = u64::from_le_bytes(val_to_le_bytes(pair[0]));
                let hi = u64::from_le_bytes(val_to_le_bytes(pair[1]));
                if lo >= GOLDILOCKS_ORDER || hi >= GOLDILOCKS_ORDER {
                    return Err("noncanonical packed source".into());
                }
                words.push(u128::from(lo) | (u128::from(hi) << 64));
            }
        }
        Ok(())
    })?;
    if words.len() != shape.count
        || stats.total_macros != shape.total()
        || stats.macros != shape.macros
        || stats.lut_start != shape.lut
    {
        return Err("inconsistent live word count or trace layout".into());
    }
    Ok(words)
}

// Reconstruct in a separate pass after dropping the PCS prover's working
// set. Compare the inverse projection using absolute offsets for each bank.
fn columns(air: &WideInstance, shape: &Layout, words: &[u128]) -> Result<Vec<Vec<Val>>> {
    if words.len() != shape.count {
        return Err("wrong packed source length".into());
    }
    let height = 1usize << shape.params.log_n;
    let mut cols = Vec::with_capacity(AIR_NUM_COLS);
    for _ in 0..AIR_NUM_COLS {
        let mut col = Vec::new();
        col.try_reserve_exact(height)?;
        col.resize(height, Val::new(0));
        cols.push(col);
    }
    let mut checked = 0;
    let stats = air.stream(|g, row| {
        let live = if g < shape.macros {
            g
        } else if g >= shape.lut {
            shape.macros + g - shape.lut
        } else if row.iter().flatten().all(|&v| v == Val::new(0)) {
            return Ok(());
        } else {
            return Err("gap changed between packed and full replay".into());
        };
        for (bank, values) in row.iter().enumerate() {
            let start = (live * AIR_BANKS + bank) * AIR_NUM_COLS / 2;
            for (col, &value) in values.iter().enumerate() {
                let packed = words[start + col / 2];
                let expected = (packed >> (64 * (col % 2))) as u64;
                if expected != u64::from_le_bytes(val_to_le_bytes(value)) {
                    return Err(format!("projection mismatch at {g}/{bank}/{col}"));
                }
                cols[col][g * AIR_BANKS + bank] = value;
            }
        }
        checked += WORDS_PER_MACRO;
        Ok(())
    })?;
    if checked != shape.count
        || stats.macros != shape.macros
        || stats.lut_start != shape.lut
        || stats.total_macros != shape.total()
    {
        return Err("wide replay did not cover the expected trace".into());
    }
    Ok(cols)
}

fn prove_pcs(
    dir: &Path,
    layout: &Layout,
    context: &[u8],
    words: &[u128],
    controls: bool,
) -> Result<[u8; 64]> {
    let start = Instant::now();
    let p = pcs::prove(layout.nv, words, context)?;
    println!(
        "pcs_prove_ms={:.3} setup_ms={:.3} import_ms={:.3} commit_ms={:.3} eval_ms={:.3} open_ms={:.3} group_bytes={} opening_bytes={} pcs_bytes={}",
        ms(start), p.setup_ms, p.import_ms, p.commit_ms, p.evaluate_ms, p.open_ms,
        p.group_bytes, p.proof_bytes, p.wire.len(),
    );
    if p.wire.len() > MAX_PROOF
        || p.pins.word_count != words.len()
        || pcs::inspect(layout.nv, context, &p.wire)? != p.pins
    {
        return Err("unexpected PCS encoding or shape".into());
    }
    let start = Instant::now();
    pcs::verify(layout.nv, context, &p.pins, &p.wire)?;
    println!("pcs_selfcheck_ms={:.3}", ms(start));
    if controls {
        pcs::negative_checks(layout.nv, context, &p.pins, &p.wire)?;
        println!("pcs_rejected=value,opening,context,pin,trailing");
    }
    fs::create_dir(dir)?;
    save(dir, "context.bin", context)?;
    save(dir, "pcs.bin", &p.wire)?;
    save(dir, "root.bin", &p.pins.commitment)?;
    sync_phase(dir)?;
    Ok(p.pins.commitment)
}

fn verify_pcs(
    dir: &Path,
    layout: &Layout,
    context: &[u8],
    words: &[u128],
    controls: bool,
) -> Result<[u8; 64]> {
    let wire = read(dir.join("pcs.bin"), MAX_PROOF)?;
    let header = pcs::inspect(layout.nv, context, &wire)?;
    let root = read(dir.join("root.bin"), 64)?;
    if header.word_count != words.len() || root.as_slice() != header.commitment {
        return Err("wrong PCS word count or root".into());
    }
    let start = Instant::now();
    let pins = pcs::recommit(layout.nv, words, context)?;
    if header != pins {
        return Err("PCS commitment differs from replayed v7 trace".into());
    }
    println!("pcs_recommit_ms={:.3}", ms(start));
    let start = Instant::now();
    pcs::verify(layout.nv, context, &pins, &wire)?;
    println!("pcs_verify_ms={:.3} pcs_bytes={}", ms(start), wire.len());
    if controls {
        pcs::negative_checks(layout.nv, context, &pins, &wire)?;
        println!("pcs_rejected=value,opening,context,pin,trailing");
    }
    Ok(pins.commitment)
}

fn encode_opening(opening: &ExternalAirOpening) -> Vec<u8> {
    let mut bytes = Vec::with_capacity((opening.point.len() + AIR_NUM_COLS) * EXT5_BYTES);
    for &x in opening.point.iter().chain(&opening.targets) {
        push_ext5_le(&mut bytes, x);
    }
    bytes
}

fn air_phase(
    dir: &Path,
    air: &WideInstance,
    shape: &Layout,
    cols: &[Vec<Val>],
    root: &[u8; 64],
    prove: bool,
    controls: bool,
) -> Result<()> {
    let digest = bytes_to_digest64(root);
    let length = (shape.params.log_n + AIR_NUM_COLS) * EXT5_BYTES;
    let (payload, supplied) = if prove {
        let start = Instant::now();
        let proof = prove_air_external_cpu(air, &shape.params, cols, &digest)
            .map_err(|e| format!("wide AIR proving failed: {e:?}"))?;
        println!("air_prove_and_selfcheck_ms={:.3}", ms(start));
        if proof.opening.root0 != digest || proof.payload.len() > MAX_PROOF {
            return Err("wrong AIR root or oversized payload".into());
        }
        (proof.payload, encode_opening(&proof.opening))
    } else {
        (
            read(dir.join("air.bin"), MAX_PROOF)?,
            read(dir.join("opening.bin"), length)?,
        )
    };
    let start = Instant::now();
    let opening = verify_air_external(air, &shape.params, &digest, &payload)
        .map_err(|e| format!("wide AIR failed: {e:?}"))?;
    if opening.root0 != digest
        || opening.point.len() != shape.params.log_n
        || supplied.len() != length
        || supplied != encode_opening(&opening)
    {
        return Err("AIR opening differs from transcript".into());
    }
    println!("air_verify_ms={:.3} air_bytes={}", ms(start), payload.len());
    let start = Instant::now();
    check_air_targets(cols, &opening).map_err(|e| format!("trace MLE mismatch: {e:?}"))?;
    println!(
        "targets_checked_ms={:.3} opening_file_bytes={length}",
        ms(start)
    );
    if controls {
        let mut wrong = digest;
        wrong[0] ^= 1;
        let mut changed = payload.clone();
        let i = changed.len() / 2;
        changed[i] ^= 1;
        let mut longer = payload.clone();
        longer.push(0);
        if verify_air_external(air, &shape.params, &wrong, &payload).is_ok()
            || verify_air_external(air, &shape.params, &digest, &changed).is_ok()
            || verify_air_external(air, &shape.params, &digest, &longer).is_ok()
        {
            return Err("wide AIR accepted mutated proof data".into());
        }
        println!("air_rejected=root,payload,trailing");
    }
    if prove {
        save(dir, "air.bin", &payload)?;
        save(dir, "opening.bin", &supplied)?;
        sync_phase(dir)?;
    }
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if let [mode, path] = args.as_slice() {
        if mode == "request-bytes" {
            let dir = Path::new(path);
            let ctx = read(dir.join("context.bin"), 264)?;
            let wire = read(dir.join("pcs.bin"), MAX_PROOF)?;
            let nv = *wire.get(8).ok_or("truncated PCS packet")? as usize;
            if ctx.len() != 264 || !matches!(nv, 24 | 26 | 28 | 30) {
                return Err("unsupported public challenge profile".into());
            }
            std::io::stdout().write_all(&pcs::request_bytes(nv, &ctx, &wire)?)?;
            return Ok(());
        }
    }
    if args == [OsString::from("profiles")] {
        for nv in [24, 26, 28, 30, 32] {
            let profile = pcs::wide_profile(nv)?;
            let hex: String = profile.iter().map(|b| format!("{b:02x}")).collect();
            println!("{nv} {hex}");
        }
        return Ok(());
    }
    let [command, directory, inputs @ ..] = args.as_slice() else {
        return Err(USAGE.into());
    };
    let cmd = Command::parse(command)?;
    let dir = Path::new(directory);
    let controls = match env::var_os("AKITA_BENCH_CONTROLS") {
        Some(v) if v == "1" => true,
        Some(v) if v != "0" => return Err("AKITA_BENCH_CONTROLS must be 0 or 1".into()),
        _ => false,
    };
    if cmd.fresh() {
        if dir.try_exists()? {
            return Err("output directory must be new".into());
        }
    } else if !fs::symlink_metadata(dir)?.is_dir() {
        return Err("expected a replay directory".into());
    }
    if cmd == Command::ResumeAir
        && (dir.join("air.bin").try_exists()? || dir.join("opening.bin").try_exists()?)
    {
        return Err("resume-air requires a PCS checkpoint without AIR outputs".into());
    }

    let start = Instant::now();
    let air = instance(inputs)?;
    let n = air.execution();
    let shape = Layout::new(n.log_n, n.macros)?;
    let context = air.pub_io_bytes();
    if !cmd.fresh() && read(dir.join("context.bin"), context.len())? != context {
        return Err("public input context differs from verified v7 statement".into());
    }
    println!(
        "v7_measure_ms={:.3} steps={} m={} compute_macros={} lut_start={} nv={} live_words={} context_bytes={} cpu_threads={}",
        ms(start), n.steps, n.log_n, n.macros, shape.lut, shape.nv, shape.count,
        context.len(), rayon::current_num_threads(),
    );
    let stage = Instant::now();
    let words = live_words(&air, &shape)?;
    println!("pack_replay_ms={:.3}", ms(stage));
    let root = if cmd.fresh() {
        prove_pcs(dir, &shape, &context, &words, controls)?
    } else {
        verify_pcs(dir, &shape, &context, &words, controls)?
    };
    println!("pcs_checked=true needs_v7_replay=true certified=false");
    std::io::stdout().flush()?;
    if !cmd.pcs_only() {
        let stage = Instant::now();
        let cols = columns(&air, &shape, &words)?;
        drop(words);
        println!("air_materialize_and_compare_ms={:.3}", ms(stage));
        std::io::stdout().flush()?;
        air_phase(
            dir,
            &air,
            &shape,
            &cols,
            &root,
            cmd != Command::Verify,
            controls,
        )?;
        let pcs_size = fs::metadata(dir.join("pcs.bin"))?.len();
        let air_size = fs::metadata(dir.join("air.bin"))?.len();
        println!(
            "air_checked=true pcs_plus_air_bytes={}",
            pcs_size + air_size
        );
    }
    println!(
        "elapsed_ms={:.3} needs_v7_replay=true certified=false",
        ms(start)
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use whir_prover::field_ext5::ext5_from_coeffs;

    #[test]
    fn layout_excludes_only_the_padding_gap() {
        let small = Layout::new(24, 2_795_611).unwrap();
        assert_eq!((small.count, small.nv), (111_988_280, 28));
        let narrow = Layout::new(27, 22_293_264).unwrap();
        assert_eq!((narrow.count, narrow.nv), (891_894_400, 30));
        assert_eq!(narrow.total(), 1 << 25);
        let last = (1 << 30) / WORDS_PER_MACRO - XOR_LUT_MACRO_ROWS;
        assert_eq!(Layout::new(27, last).unwrap().nv, 30);
        assert!(Layout::new(27, last + 1).is_err());
        assert!(Layout::new(24, small.lut + 1).is_err());
        assert!(Layout::new(25, 1).is_err());
        assert!(Layout::new(30, 234_899_821).is_err());
    }

    #[test]
    fn opening_is_raw_point_followed_by_all_targets() {
        let coordinate =
            |i: usize| ext5_from_coeffs(std::array::from_fn(|j| Val::new((5 * i + j + 1) as u64)));
        let opening = ExternalAirOpening {
            root0: [123; 8],
            point: (0..27).map(coordinate).collect(),
            targets: std::array::from_fn(|j| coordinate(27 + j)),
        };
        let encoded = encode_opening(&opening);
        assert_eq!(encoded.len(), 47 * EXT5_BYTES);
        for (j, chunk) in encoded.chunks_exact(8).enumerate() {
            assert_eq!(chunk, (j as u64 + 1).to_le_bytes());
        }
    }
}

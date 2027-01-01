//! Experimental direct-coefficient A/B commitment and fresh AIR proof.
//! The public verifier checks the commitment encoding and root. Only
//! the full-source diagnostic can recompute the commitment and value.
//! No folding proof or SIS profile is selected by this tool.
use super::{candidate_only, decode, link, matrix, Result, Q};
use ix_prover_akita::link_source as source;
use std::{
    ffi::OsString,
    fs::{self, File},
    io::{self, Write},
    path::Path,
    time::Instant,
};
use whir_prover::{
    check_air_targets, field_ext5::bytes_to_digest64, prove_air_external_cpu, verify_air_external,
};

pub(super) const COMMITMENT: &str = "commitment.bin";
const TAG: &[u8; 16] = b"IX.Akita.QRoot01";
const MAGIC: &[u8; 16] = b"IX.Akita.QMat002";

fn geometry(nv: usize) -> Result<(usize, usize)> {
    match nv {
        30 => Ok((1024, 20 << 24)),
        32 => Ok((2048, 20 << 27)),
        _ => Err("unknown quadratic matrix profile".into()),
    }
}

// Profile 2 fixes direct coefficient order, the paged upstream seed,
// a single source, one unsliced outer row and two F/H compression levels.
// The suffix fixes D, the carrier, planes, compression shapes, shell
// weight and rank bits, link work and one admissible fold nonce.
fn descriptor(nv: usize) -> Result<Vec<u8>> {
    let (m, count) = geometry(nv)?;
    let mut out = MAGIC.to_vec();
    out.extend_from_slice(&Q.to_le_bytes());
    out.extend_from_slice(&akita_types::sample_akita_setup_seed().seed);
    for x in [
        2, nv, count, m, m, 1024, 1, 256, 1, 65536, 65536, 8, 8, 1, 2, 256, 1, 256, 2, 128, 32, 1,
        16, 1, 64, 267, 24, 1,
    ] {
        out.extend_from_slice(&u64::try_from(x)?.to_le_bytes());
    }
    Ok(out)
}

pub(super) fn root(nv: usize, ctx: &[u8], cm: &[u8]) -> Result<[u8; 64]> {
    if ctx.len() != 280 || !ctx.starts_with(source::PREFIX) || cm.len() != 256 {
        return Err("wrong matrix root input".into());
    }
    for chunk in cm.chunks_exact(16) {
        decode(chunk)?;
    }
    let profile = descriptor(nv)?;
    let mut h = blake2b_simd::Params::new()
        .hash_length(64)
        .personal(TAG)
        .to_state();
    for part in [ctx, profile.as_slice(), cm] {
        h.update(&(part.len() as u64).to_le_bytes()).update(part);
    }
    Ok(*h.finalize().as_array())
}

pub(super) fn commit(nv: usize, cells: &[i64]) -> Result<Vec<u8>> {
    let (m, count) = geometry(nv)?;
    if cells.len() != count {
        return Err("matrix source length does not match the selected profile".into());
    }
    super::compress::compress(&matrix::commit(cells, m, m)?)
}

pub(super) fn read_bound(
    dir: &Path,
    nv: usize,
    ctx: &[u8],
    expected: &[u8; 64],
) -> Result<Vec<u8>> {
    let cm = source::read(&dir.join(COMMITMENT), 256)?;
    if root(nv, ctx, &cm)? != *expected {
        return Err("wrong matrix commitment root".into());
    }
    Ok(cm)
}

pub(super) fn fixture(m: &OsString, n: &OsString, src: &OsString, dst: &OsString) -> Result<()> {
    candidate_only()?;
    let m: usize = m.to_str().ok_or("invalid position count")?.parse()?;
    let n: usize = n.to_str().ok_or("invalid block count")?.parse()?;
    if !(1..=8).contains(&m) || !(1..=8).contains(&n) {
        return Err("fixture dimensions outside 1..=8".into());
    }
    let data = source::read(Path::new(src), m * n * 1024 * 16)?;
    let out = matrix::fixture(m, n, &data)?;
    if out.len() != 16 * (8192 * m.max(n) + 1024 * n + 256) {
        return Err("wrong matrix output length".into());
    }
    let payload = super::compress::compress(&out[out.len() - 4096..])?;
    let mut f = File::create_new(dst)?;
    f.write_all(&out)?;
    f.write_all(&payload)?;
    f.sync_all()?;
    println!(
        "m={m} n={n} matrix_fixture_bytes={}",
        out.len() + payload.len()
    );
    Ok(())
}

pub(super) fn run(op: &str, dir: &Path, args: &[OsString]) -> Result<()> {
    candidate_only()?;
    match op {
        "public" => return link::public(dir, args, link::Stage::Matrix),
        "range-public" => return link::public(dir, args, link::Stage::Range),
        "range-proof-public" => return link::public(dir, args, link::Stage::RangeProof),
        "pack" if args.is_empty() => {
            let raw = source::read(&dir.join("tail.bin"), 20376)?;
            let bytes = super::transport::pack(&raw)?;
            if super::transport::unpack(&bytes)? != raw {
                return Err("link transport mismatch".into());
            }
            source::save(dir, super::transport::FILE, &bytes)?;
            println!(
                "original_tail={} packed_tail={} saved={}",
                raw.len(),
                bytes.len(),
                raw.len() - bytes.len()
            );
            return Ok(());
        }
        "packed-public" => return link::public(dir, args, link::Stage::Packed),
        "fusion-public" => return link::public(dir, args, link::Stage::Fusion),
        "fusion" => {
            if dir.join(super::fusion::FILE).try_exists()? {
                return Err("product proof already exists".into());
            }
            return link::run_source(true, dir, args, link::Stage::Fusion);
        }
        "range-proof" => {
            if dir.join(super::range_sum::FILE).try_exists()? {
                return Err("range sum-check already exists".into());
            }
            return link::run_source(true, dir, args, link::Stage::RangeProof);
        }
        "range" => {
            if dir.join(super::range::FILE).try_exists()? {
                return Err("range extension already exists".into());
            }
            return link::run_source(true, dir, args, link::Stage::Range);
        }
        "successor" => return link::run_source(true, dir, args, link::Stage::Successor),
        "response" => return link::run_source(true, dir, args, link::Stage::Response),
        "check" => return link::run_source(true, dir, args, link::Stage::Matrix),
        "finish" => {
            if dir.join("tail.bin").try_exists()? {
                return Err("tail already exists".into());
            }
            return link::run_source(false, dir, args, link::Stage::Matrix);
        }
        "begin" if dir.try_exists()? => return Err("use a new commitment directory".into()),
        "air" if dir.join("air.bin").try_exists()? => return Err("AIR already exists".into()),
        "begin" | "air" => (),
        _ => return Err(super::USAGE.into()),
    }
    let t = Instant::now();
    let instance = link::load(args)?;
    let ctx = source::context(&instance);
    let log_n = instance.execution().log_n;
    let nv = source::nv(log_n)?;
    let (width, count) = geometry(nv)?;
    println!("candidate_only=true m={log_n} nv={nv} cells={count} positions={width} blocks={width} threads={}",rayon::current_num_threads());
    io::stdout().flush()?;
    match op {
        "begin" => {
            let x = link::cells(source::materialize(&instance)?, count)?;
            println!("materialize_ms={:.2}", source::ms(t));
            io::stdout().flush()?;
            let start = Instant::now();
            let cm = commit(nv, &x)?;
            let digest = root(nv, &ctx, &cm)?;
            fs::create_dir(dir)?;
            source::save(dir, "context.bin", &ctx)?;
            source::save(dir, COMMITMENT, &cm)?;
            source::save(dir, "root.bin", &digest)?;
            println!(
                "commit_ms={:.2} commitment_bytes={} root_bytes=64",
                source::ms(start),
                cm.len()
            );
        }
        "air" => {
            let digest: [u8; 64] = source::read(&dir.join("root.bin"), 64)?[..].try_into()?;
            if source::read(&dir.join("context.bin"), 280)? != ctx {
                return Err("stale matrix context".into());
            }
            read_bound(dir, nv, &ctx, &digest)?;
            let root = bytes_to_digest64(&digest);
            let params = source::params(log_n)?;
            let cols = source::materialize(&instance)?;
            let start = Instant::now();
            let proof = prove_air_external_cpu(&instance, &params, &cols, &root)
                .map_err(|e| format!("matrix AIR failed: {e:?}"))?;
            let opening = verify_air_external(&instance, &params, &root, &proof.payload)
                .map_err(|e| format!("matrix AIR replay failed: {e:?}"))?;
            if opening != proof.opening {
                return Err("matrix AIR opening mismatch".into());
            }
            check_air_targets(&cols, &opening).map_err(|e| format!("matrix AIR targets: {e:?}"))?;
            source::save(dir, "air.bin", &proof.payload)?;
            println!(
                "air_bytes={} prove_and_replay_ms={:.2}",
                proof.payload.len(),
                source::ms(start)
            );
        }
        _ => unreachable!(),
    }
    println!("elapsed_ms={:.2} full_opening_pending=true", source::ms(t));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commitment_binds_context_profile_and_canonical_words() {
        let mut ctx = [0u8; 280];
        ctx[..16].copy_from_slice(source::PREFIX);
        let mut bytes = [0u8; 256];
        assert_eq!(descriptor(32).unwrap().len(), 288);
        let expected = root(32, &ctx, &bytes).unwrap();
        assert_ne!(expected, root(30, &ctx, &bytes).unwrap());
        assert!(root(31, &ctx, &bytes).is_err());
        assert!(root(32, &ctx, &bytes[1..]).is_err());
        ctx[279] = 1;
        assert_ne!(expected, root(32, &ctx, &bytes).unwrap());
        ctx[279] = 0;
        bytes[255] = 1;
        assert_ne!(expected, root(32, &ctx, &bytes).unwrap());
        bytes[240..].copy_from_slice(&Q.to_le_bytes());
        assert!(root(32, &ctx, &bytes).is_err());
    }
}

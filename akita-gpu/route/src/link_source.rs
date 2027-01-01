//! Column-major, one centered field element per Goldilocks cell.
//! The AIR and its signed public bus are unchanged. The PCS root has
//! a distinct context because both the table and opening point change.
use crate::{link, link_wire::Inputs, pcs, Result};
use rayon::prelude::*;
use std::{
    fs::File,
    io::{Read, Write},
    path::Path,
    time::Instant,
};
use whir_prover::akita_trace::wide::{verify_wide_public, WideMachine};
use whir_prover::{
    akita_trace::wide::WideInstance,
    check_air_targets,
    field_ext5::{bytes_to_digest64, push_ext5_le, val_to_le_bytes, GOLDILOCKS_ORDER},
    gadgets::{AIR_BANKS, AIR_NUM_COLS},
    hop3_params_for_tier, prove_air_external_cpu, verify_air_external, AirSpec, ExternalAirOpening,
    Hop3Tier, Val, WhirParams,
};

pub const PREFIX: &[u8; 16] = b"IX.Akita.Link.v1";
pub const Q: u128 = 0xffffffffffffffffffffffff95dc7fe1;
pub const P: u64 = GOLDILOCKS_ORDER;
pub const MAX_BODY: usize = 1 << 20;
pub fn ms(now: Instant) -> f64 {
    now.elapsed().as_secs_f64() * 1e3
}

pub fn read(path: &Path, max: usize) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    File::open(path)?
        .take(max as u64 + 1)
        .read_to_end(&mut bytes)?;
    if bytes.is_empty() || bytes.len() > max {
        return Err(format!("invalid input size for {}", path.display()).into());
    }
    Ok(bytes)
}
pub fn save(dir: &Path, name: &str, payload: &[u8]) -> Result<()> {
    let mut f = File::create_new(dir.join(name))?;
    f.write_all(payload)?;
    f.sync_all()?;
    Ok(())
}

pub fn params(m: usize) -> Result<WhirParams> {
    let tier = match m {
        24 => Hop3Tier::Shard1,
        27 => Hop3Tier::Shards8,
        _ => return Err("unsupported linked AIR height".into()),
    };
    let p = hop3_params_for_tier(tier);
    if p.log_n != m || p.num_cols != AIR_NUM_COLS {
        return Err("unexpected AIR geometry".into());
    }
    Ok(p)
}
pub fn nv(m: usize) -> Result<usize> {
    match m {
        24 => Ok(30),
        27 => Ok(32),
        _ => Err("unsupported linked profile".into()),
    }
}

pub fn context(air: &WideInstance) -> Vec<u8> {
    let mut ctx = PREFIX.to_vec();
    ctx.extend(air.pub_io_bytes());
    ctx
}

pub fn materialize(air: &WideInstance) -> Result<Vec<Vec<Val>>> {
    let m = air.execution().log_n;
    let _ = params(m)?;
    let mut cols = Vec::with_capacity(AIR_NUM_COLS);
    for _ in 0..AIR_NUM_COLS {
        let mut col = Vec::new();
        col.try_reserve_exact(1usize << m)?;
        cols.push(col);
    }
    let stats = air.stream(|g, row| {
        if g * AIR_BANKS != cols[0].len() {
            return Err("row index disagrees with column order".into());
        }
        for (c, col) in cols.iter_mut().enumerate() {
            for bank in row {
                col.push(bank[c]);
            }
        }
        Ok(())
    })?;
    if stats.total_macros * AIR_BANKS != 1usize << m
        || cols.iter().any(|col| col.len() != 1usize << m)
    {
        return Err("incomplete linked trace".into());
    }
    Ok(cols)
}

#[inline]
pub fn centered(x: Val) -> i64 {
    let v = u64::from_le_bytes(val_to_le_bytes(x));
    if v > P / 2 {
        -((P - v) as i64)
    } else {
        v as i64
    }
}
#[inline]
pub fn lift(x: i64) -> u128 {
    if x < 0 {
        Q - u128::from(x.unsigned_abs())
    } else {
        x as u128
    }
}

pub fn opening_bytes(opening: &ExternalAirOpening) -> Vec<u8> {
    let mut bytes = Vec::new();
    for &x in opening.point.iter().chain(&opening.targets) {
        push_ext5_le(&mut bytes, x);
    }
    bytes
}

/// Commit before drawing the AIR challenges. Release the commitment
/// workspace during GKR. The final stage recomputes this same root.
pub fn start(air: &WideInstance, dir: &Path) -> Result<()> {
    if dir.try_exists()? {
        return Err("use a fresh staging directory".into());
    }
    let m = air.execution().log_n;
    let n = nv(m)?;
    let p = params(m)?;
    let ctx = context(air);
    let now = Instant::now();
    let cols = materialize(air)?;
    println!("m={m} nv={n} materialize_ms={:.2}", ms(now));
    let now = Instant::now();
    let count = AIR_NUM_COLS << m;
    let values = (0..count).map(|i| lift(centered(cols[i >> m][i & ((1 << m) - 1)])));
    let pins = pcs::commit_columns(n, values, &ctx)?;
    if pins.word_count != count {
        return Err("wrong source size".into());
    }
    std::fs::create_dir(dir)?;
    save(dir, "context.bin", &ctx)?;
    save(dir, "root.bin", &pins.commitment)?;
    println!("live={count} commit_ms={:.2}", ms(now));
    std::io::stdout().flush()?;
    let now = Instant::now();
    let root = bytes_to_digest64(&pins.commitment);
    let out = prove_air_external_cpu(air, &p, &cols, &root)
        .map_err(|e| format!("linked AIR failed: {e:?}"))?;
    let opened = verify_air_external(air, &p, &root, &out.payload)
        .map_err(|e| format!("linked AIR rejected: {e:?}"))?;
    if opened != out.opening {
        return Err("opening disagreement".into());
    }
    check_air_targets(&cols, &opened).map_err(|e| format!("wrong target: {e:?}"))?;
    save(dir, "air.bin", &out.payload)?;
    save(dir, "opening.bin", &opening_bytes(&opened))?;
    println!(
        "air_bytes={} prove_and_replay_ms={:.2} committed_columns=true final_opening_pending=true",
        out.payload.len(),
        ms(now)
    );
    Ok(())
}

/// Complete a staged proof. Only the prover reads the original v7 proof.
/// Replaying the AIR and recomputing the PCS commitment protect against
/// accidentally mixing stages from two proving jobs.
pub fn finish(air: &WideInstance, dir: &Path) -> Result<()> {
    let m = air.execution().log_n;
    let n = nv(m)?;
    let ctx = context(air);
    let root: [u8; 64] = read(&dir.join("root.bin"), 64)?[..].try_into()?;
    if read(&dir.join("context.bin"), 280)? != ctx {
        return Err("stale staged statement".into());
    }
    for name in ["pcs.bin", "link.bin"] {
        if dir.join(name).try_exists()? {
            return Err("staging directory already contains a final section".into());
        }
    }
    let payload = read(&dir.join("air.bin"), MAX_BODY)?;
    let opened = verify_air_external(air, &params(m)?, &bytes_to_digest64(&root), &payload)
        .map_err(|e| format!("staged AIR rejected: {e:?}"))?;
    let inputs = Inputs {
        ctx: &ctx,
        root: &root,
        air: &payload,
        opening: &opened,
        nv: n,
    };
    let now = Instant::now();
    let cols = materialize(air)?;
    let mut x = Vec::new();
    x.try_reserve_exact(AIR_NUM_COLS << m)?;
    for col in cols {
        let offset = x.len();
        x.resize(offset + col.len(), 0i64);
        x[offset..]
            .par_iter_mut()
            .zip(&col)
            .for_each(|(dst, &v)| *dst = centered(v));
    }
    println!("reload_ms={:.2}", ms(now));
    let arg = link::prove(&inputs, &x)?;
    let now = Instant::now();
    let pcs = pcs::open_columns(
        x.into_iter().map(lift),
        &ctx,
        &root,
        arg.point,
        arg.session,
        arg.value,
    )?;
    println!(
        "recommit_and_open_ms={:.2} open_ms={:.2}",
        ms(now),
        pcs.open_ms
    );
    let now = Instant::now();
    link::verify(&inputs, &arg.wire, &pcs.wire)?;
    println!("link_and_pcs_check_ms={:.2}", ms(now));
    let packet = Packet {
        ctx,
        air: payload,
        link: arg.wire,
        pcs: pcs.wire,
    };
    save(dir, "link.bin", &packet.link)?;
    save(dir, "pcs.bin", &packet.pcs)?;
    packet.sizes();
    Ok(())
}

/// Four bounded public sections. No private trace, cached opening, root
/// file, supplied point, or production F9 tag enters the verifier.
#[derive(Clone)]
pub struct Packet {
    pub ctx: Vec<u8>,
    pub air: Vec<u8>,
    pub link: Vec<u8>,
    pub pcs: Vec<u8>,
}

impl Packet {
    pub fn load(dir: &Path) -> Result<Self> {
        Ok(Self {
            ctx: read(&dir.join("context.bin"), 280)?,
            air: read(&dir.join("air.bin"), MAX_BODY)?,
            link: read(&dir.join("link.bin"), crate::link_wire::HEADER + 32 * 32)?,
            pcs: read(&dir.join("pcs.bin"), MAX_BODY)?,
        })
    }

    fn sizes(&self) {
        let total = self.ctx.len() + self.air.len() + self.link.len() + self.pcs.len();
        println!(
            "context={} air={} link={} pcs={} unframed_bytes={total} below_100000={}",
            self.ctx.len(),
            self.air.len(),
            self.link.len(),
            self.pcs.len(),
            total < 100000
        );
    }

    pub fn verify(&self, mode: WideMachine, key: &[u8], output: &[u8; 32]) -> Result<()> {
        if self.ctx.len() != 280
            || !self.ctx.starts_with(PREFIX)
            || self.air.len() > MAX_BODY
            || self.pcs.len() > MAX_BODY
        {
            return Err("invalid link context or section length".into());
        }
        let ctx = &self.ctx[PREFIX.len()..];
        let m = usize::try_from(u64::from_le_bytes(ctx[224..232].try_into()?))?;
        let n = nv(m)?;
        let root = pcs::inspect(n, &self.ctx, &self.pcs)?.commitment;
        let opened = verify_wide_public(mode, key, output, ctx, &root, &self.air)?;
        if opened.point.len() != m {
            return Err("wrong AIR opening dimension".into());
        }
        let inputs = Inputs {
            ctx: &self.ctx,
            root: &root,
            air: &self.air,
            opening: &opened,
            nv: n,
        };
        link::verify(&inputs, &self.link, &self.pcs)
    }

    fn check_controls(&self, mode: WideMachine, key: &[u8], output: &[u8; 32]) -> Result<()> {
        let mut bad = *output;
        bad[0] ^= 1;
        if self.verify(mode, key, &bad).is_ok() {
            return Err("accepted wrong output digest".into());
        }
        let mut changed = key.to_vec();
        let byte = changed.last_mut().ok_or("empty key")?;
        *byte ^= 1;
        if self.verify(mode, &changed, output).is_ok() {
            return Err("accepted wrong root VK".into());
        }
        let other = match mode {
            WideMachine::FixedA => WideMachine::FixedC,
            WideMachine::FixedC => WideMachine::FixedA,
        };
        if self.verify(other, key, output).is_ok() {
            return Err("accepted wrong machine".into());
        }
        for (name, offset) in [
            ("ctx", 0),
            ("ctx", 16),
            ("ctx", 279),
            ("air", 4),
            ("air", self.air.len() - 1),
            ("link", 0),
            ("link", 4),
            ("link", 4 + 704 * 11),
            ("link", crate::link_wire::HEADER),
            ("link", self.link.len() - 1),
            ("pcs", 300),
            ("pcs", 556),
            ("pcs", self.pcs.len() - 1),
        ] {
            let mut changed = self.clone();
            let body = match name {
                "ctx" => &mut changed.ctx,
                "air" => &mut changed.air,
                "link" => &mut changed.link,
                _ => &mut changed.pcs,
            };
            body[offset] ^= 1;
            if changed.verify(mode, key, output).is_ok() {
                return Err(format!("accepted {name} mutation at {offset}").into());
            }
        }
        for i in 0..4 {
            let mut changed = self.clone();
            [
                &mut changed.ctx,
                &mut changed.air,
                &mut changed.link,
                &mut changed.pcs,
            ][i]
                .push(0);
            if changed.verify(mode, key, output).is_ok() {
                return Err(format!("accepted trailing byte in section {i}").into());
            }
        }
        println!("rejected_controls=20");
        Ok(())
    }
}

pub fn verify(
    dir: &Path,
    mode: WideMachine,
    key: &[u8],
    output: &[u8; 32],
    controls: bool,
) -> Result<()> {
    let pkt = Packet::load(dir)?;
    let start = Instant::now();
    pkt.verify(mode, key, output)?;
    println!(
        "public_verify_ms={:.2} verified_experimental_link=true",
        ms(start)
    );
    pkt.sizes();
    if controls {
        pkt.check_controls(mode, key, output)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn centered_boundary_and_sign() {
        for v in [0, 1, P / 2, P / 2 + 1, P - 1] {
            let x = centered(Val::new(v));
            assert_eq!((x as i128).rem_euclid(P as i128), v as i128);
            assert_eq!(
                lift(x),
                if v > P / 2 {
                    Q - (P - v) as u128
                } else {
                    v as u128
                }
            );
        }
    }
}

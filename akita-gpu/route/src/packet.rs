//! Experimental transcript framing. This format always requires host replay.
//! It is never dispatched as an Ix proof envelope.
use crate::{Mode, Result};

const MAGIC: &[u8; 8] = b"IxAkCPU1";
const HEADER: usize = 8 + 1 + 4 + 4;
pub const MAX_LEN: usize = 1 << 20;

pub struct Packet<'a> {
    pub pcs: &'a [u8],
    pub air: &'a [u8],
}

pub fn encode(mode: Mode, pcs: &[u8], air: &[u8]) -> Result<Vec<u8>> {
    let mut out = Vec::with_capacity(HEADER + pcs.len() + air.len());
    out.extend_from_slice(MAGIC);
    out.push(mode as u8);
    out.extend_from_slice(&u32::try_from(pcs.len())?.to_le_bytes());
    out.extend_from_slice(&u32::try_from(air.len())?.to_le_bytes());
    out.extend_from_slice(pcs);
    out.extend_from_slice(air);
    parse(mode, &out)?;
    Ok(out)
}

pub fn parse(mode: Mode, data: &[u8]) -> Result<Packet<'_>> {
    if data.len() < HEADER || data.len() > MAX_LEN || &data[..8] != MAGIC || data[8] != mode as u8 {
        return Err("invalid CPU benchmark packet or mode".into());
    }
    let pcs = u32::from_le_bytes(data[9..13].try_into()?) as usize;
    let air = u32::from_le_bytes(data[13..17].try_into()?) as usize;
    if pcs == 0
        || (air == 0) != (mode == Mode::Tapes)
        || HEADER.checked_add(pcs).and_then(|n| n.checked_add(air)) != Some(data.len())
    {
        return Err("inconsistent CPU packet lengths".into());
    }
    let (pcs, air) = data[HEADER..].split_at(pcs);
    Ok(Packet { pcs, air })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_frame() {
        let p = encode(Mode::Air, &[42], &[7, 8]).unwrap();
        let s = parse(Mode::Air, &p).unwrap();
        assert_eq!(s.pcs, [42]);
        assert_eq!(s.air, [7, 8]);
        assert!(parse(Mode::Tapes, &p).is_err());
        for n in 0..p.len() {
            assert!(parse(Mode::Air, &p[..n]).is_err());
        }
        assert!(parse(Mode::Air, &[p.as_slice(), &[7]].concat()).is_err());
        assert!(encode(Mode::Air, &[1], &[]).is_err());
        assert!(encode(Mode::Tapes, &[1], &[1]).is_err());
        for pos in [0, 8, 9, 12, 13, 16] {
            let mut changed = p.clone();
            changed[pos] ^= 1;
            assert!(parse(Mode::Air, &changed).is_err());
        }
    }
}

//! Public challenge extension for a single radix-16 commitment.
//! Neither generation nor replay is a recursive opening verifier.

use super::{append, decode, link, Result};
use std::time::Instant;

pub(super) const FILE: &str = "range16.bin";
const TAG: &[u8; 16] = b"IX.Akita.QRng016";
const VERSION: &[u8; 8] = b"IxQR1601";

// The direct second fold has a rectangular source and an identity gadget.
// Its domain is disjoint even when nv equals the first A layout's nv.
pub(super) const SECOND: &[u8; 16] = b"IX.Akita.Dir1602";

pub(super) struct Geometry {
    pub n: usize,
    pub main: usize,
    pub blocks: usize,
    pub identity: bool,
}

pub(super) fn geometry(nv: usize, domain: &[u8]) -> Result<Geometry> {
    if domain == SECOND {
        let (blocks, n) = match nv {
            27 => (128, 22),
            28 => (256, 23),
            _ => return Err("unsupported second fold".into()),
        };
        let main = (5 * 1024 * 1024 + 32 * 1536 * blocks) / 4;
        return Ok(Geometry {
            n,
            main,
            blocks,
            identity: true,
        });
    }
    let (blocks, n) = match nv {
        28 => (512, 25),
        30 => (1024, 26),
        32 => (2048, 27),
        _ => return Err("unsupported range profile".into()),
    };
    Ok(Geometry {
        n,
        main: 36864 * blocks,
        blocks,
        identity: false,
    })
}

fn size(nv: usize, packet: [&[u8]; 4]) -> Result<(usize, usize)> {
    let n = geometry(nv, packet[0])?.n;
    let bytes = packet
        .iter()
        .try_fold(264 + 4 * n, |total: usize, section| {
            total.checked_add(section.len())
        })
        .ok_or("range packet length overflow")?;
    if bytes >= 100000 {
        return Err("range request exceeds cap".into());
    }
    Ok((n, bytes))
}

fn run(
    nv: usize,
    packet: [&[u8]; 4],
    payload: &[u8],
    nonces: Option<&[u8]>,
) -> Result<(Vec<u8>, Vec<u8>, u64)> {
    let (n, _) = size(nv, packet)?;
    if payload.len() != 256 || nonces.is_some_and(|ns| ns.len() != 4 * n) {
        return Err("incorrect range extension width".into());
    }
    for x in payload.chunks_exact(16) {
        decode(x)?;
    }
    let mut point = Vec::with_capacity(32 * n);
    let mut tape = Vec::with_capacity(4 * n);
    let shape = (nv as u64).to_le_bytes();
    let mut attempts = 0u64;
    for i in 0..n {
        let step = (i as u64).to_le_bytes();
        let parts: [&[u8]; 9] = [
            packet[0], packet[1], packet[2], packet[3], VERSION, &shape, payload, &point, &step,
        ];
        let nonce = if let Some(ns) = nonces {
            ns[4 * i..4 * i + 4].try_into()?
        } else {
            let (x, trials) = link::range_nonce(TAG, &parts)?;
            attempts += trials;
            x.to_le_bytes()
        };
        let mut inputs = parts.to_vec();
        inputs.push(&nonce);
        let x = link::challenge(&link::hash(TAG, &inputs), true).ok_or("range draw rejected")?;
        append(&mut point, &x.coeffs)?;
        tape.extend_from_slice(&nonce);
    }
    Ok((point, tape, attempts))
}

pub(super) fn replay(nv: usize, packet: [&[u8]; 4], extension: &[u8]) -> Result<Vec<u8>> {
    let (n, bytes) = size(nv, packet)?;
    if extension.len() != 264 + 4 * n || !extension.starts_with(VERSION) {
        return Err("invalid range extension".into());
    }
    let (point, _, _) = run(nv, packet, &extension[8..264], Some(&extension[264..]))?;
    println!("range_request_only=true range_draws={n} range_request_bytes={bytes} point_blake2b512={} full_opening_pending=true",
        blake2b_simd::blake2b(&point).to_hex());
    Ok(point)
}

pub(super) fn generate(nv: usize, packet: [&[u8]; 4], payload: &[u8]) -> Result<Vec<u8>> {
    let before = Instant::now();
    let (point, ns, attempts) = run(nv, packet, payload, None)?;
    let ms = before.elapsed().as_secs_f64() * 1000.0;
    let ext = [VERSION.as_slice(), payload, ns.as_slice()].concat();
    if replay(nv, packet, &ext)? != point {
        return Err("range replay mismatch".into());
    }
    println!(
        "range_extension_bytes={} range_nonce_trials={attempts} range_grind_ms={ms:.2}",
        ext.len()
    );
    Ok(ext)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn header_and_cap() {
        let b = [&[][..]; 4];
        assert!(size(31, b).is_err());
        assert!(size(32, [&vec![0; 100000 - 372], b[1], b[2], b[3]]).is_err());
        assert_eq!(
            size(30, [&vec![0; 99999 - 368], b[1], b[2], b[3]])
                .unwrap()
                .1,
            99999
        );
        assert!(replay(30, b, &[0; 368]).is_err());
        let mut malformed = vec![255; 372];
        malformed[..8].copy_from_slice(VERSION);
        assert!(replay(32, b, &malformed).is_err());
        assert!(replay(30, b, &malformed).is_err());
        assert!(replay(32, b, &malformed[..371]).is_err());
    }
}

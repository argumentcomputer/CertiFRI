//! Canonical short transport for measured signed-link prefixes.
//! Reconstruct the original bytes before invoking any transcript call.

use super::Result;
pub(super) const FILE: &str = "tail-packed.bin";
pub(super) const SAVED: usize = 3729;
const MAGIC: &[u8; 8] = b"IxPk7892";
const REPORTS: usize = 704;
const MOMENTS: usize = 635;
const START: usize = 4 + 11 * REPORTS;
const END: usize = START + 16 * MOMENTS;
const BIAS: i128 = 1 << 83;
const MIDDLE: usize = 12 + REPORTS * 78 / 8;
const LAST: usize = MIDDLE + (MOMENTS * 92).div_ceil(8);
const _: () = assert!(END - LAST == SAVED);

fn push(out: &mut [u8], i: usize, bits: usize, x: i128) -> Result<()> {
    let top = 1i128 << (bits - 1);
    if !(-top..top).contains(&x) {
        return Err("link needs a wider signed transport".into());
    }
    let offset = i * bits;
    let encoded = ((x as u128) & ((1u128 << bits) - 1)) << (offset % 8);
    for j in 0..(bits + offset % 8).div_ceil(8) {
        out[offset / 8 + j] |= (encoded >> (8 * j)) as u8;
    }
    Ok(())
}

fn word(src: &[u8], i: usize, bits: usize) -> i128 {
    let offset = i * bits;
    let count = (offset % 8 + bits).div_ceil(8);
    let mut tmp = [0; 16];
    tmp[..count].copy_from_slice(&src[offset / 8..offset / 8 + count]);
    let value = u128::from_le_bytes(tmp) >> (offset % 8);
    ((value << (128 - bits)) as i128) >> (128 - bits)
}

pub(super) fn pack(tail: &[u8]) -> Result<Vec<u8>> {
    if !matches!(tail.len(), 20240 | 20376) {
        return Err("invalid link transport size".into());
    }
    let mut out = vec![0; LAST];
    out[..8].copy_from_slice(MAGIC);
    out[8..12].copy_from_slice(&tail[..4]);
    for (i, row) in tail[4..START].chunks_exact(11).enumerate() {
        let mut tmp = [0; 16];
        tmp[..11].copy_from_slice(row);
        push(&mut out[12..MIDDLE], i, 78, i128::from_le_bytes(tmp) - BIAS)?;
    }
    for (i, row) in tail[START..END].chunks_exact(16).enumerate() {
        push(
            &mut out[MIDDLE..],
            i,
            92,
            i128::from_le_bytes(row.try_into()?),
        )?;
    }
    out.extend_from_slice(&tail[END..]);
    Ok(out)
}

pub(super) fn unpack(src: &[u8]) -> Result<Vec<u8>> {
    if !src.starts_with(MAGIC) || !matches!(src.len(), 16511 | 16647) {
        return Err("bad packed link version or length".into());
    }
    let mut out = src[8..12].to_vec();
    for i in 0..REPORTS {
        out.extend_from_slice(&(word(&src[12..MIDDLE], i, 78) + BIAS).to_le_bytes()[..11]);
    }
    for i in 0..MOMENTS {
        out.extend_from_slice(&word(&src[MIDDLE..LAST], i, 92).to_le_bytes());
    }
    out.extend_from_slice(&src[LAST..]);
    if pack(&out)? != src {
        return Err("noncanonical signed prefix padding".into());
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signed_extremes_and_padding() {
        let mut data = vec![0; 20376];
        for (i, row) in data[4..START].chunks_exact_mut(11).enumerate() {
            let v = [-(1i128 << 77), (1 << 77) - 1, 0, -1, 11][i % 5];
            row.copy_from_slice(&(v + BIAS).to_le_bytes()[..11]);
        }
        for (i, row) in data[START..END].chunks_exact_mut(16).enumerate() {
            let v = [-(1i128 << 91), (1 << 91) - 1, 0, -1, 13][i % 5];
            row.copy_from_slice(&v.to_le_bytes());
        }
        let mut packed = pack(&data).unwrap();
        assert_eq!(packed.len(), data.len() - SAVED);
        assert_eq!(unpack(&packed).unwrap(), data);
        packed[LAST - 1] |= 128;
        assert!(unpack(&packed).is_err());
        assert!(unpack(&packed[1..]).is_err());
        data[START..START + 16].copy_from_slice(&(1i128 << 91).to_le_bytes());
        assert!(pack(&data).is_err());
        data[START..START + 16].fill(0);
        data[4..15].copy_from_slice(&(BIAS - (1i128 << 77) - 1).to_le_bytes()[..11]);
        assert!(pack(&data).is_err());
    }
}

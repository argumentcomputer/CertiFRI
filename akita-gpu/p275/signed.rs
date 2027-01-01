//! Shared D=256 signed colex decoder for a single BLAKE2b-512 digest.
use super::Result;
use num_bigint::BigUint;

pub(super) fn decode(d: &[u8; 64]) -> Result<[i8; 256]> {
    let mut signs = u64::from_le_bytes(d[..8].try_into()?);
    let mut rank = BigUint::from_bytes_le(&d[8..34]) & ((BigUint::from(1u8) << 203usize) - 1u8);
    let mut count = 64u32;
    let mut total = BigUint::from(1u8);
    for i in 1..=count {
        total = total * (192 + i) / i;
    }
    let mut out = [0i8; 256];
    for n in (1..=256u32).rev() {
        if count == 0 {
            break;
        }
        let yes = &total * count / n;
        let no = &total - &yes;
        if rank < no {
            total = no;
        } else {
            rank -= no;
            out[(n - 1) as usize] = 1;
            count -= 1;
            total = yes;
        }
    }
    for c in &mut out {
        if *c != 0 {
            if signs & 1 != 0 {
                *c = -1;
            }
            signs >>= 1;
        }
    }
    if count != 0 || signs != 0 || rank != BigUint::from(0u8) {
        return Err("invalid signed-unit slot".into());
    }
    Ok(out)
}

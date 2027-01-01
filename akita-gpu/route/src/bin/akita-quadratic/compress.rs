//! Two negative-binary maps over the common p275 setup. The raw B
//! and D images have 256 coefficients each. Their F and H payloads
//! transmit only the 16 coefficients produced by the second map.

use super::{append, decode, Result, F};
use akita_types::{derive_public_matrix_prefix, sample_akita_setup_seed};
use jolt_field::{CanonicalEncoding, Ring};

fn plane<const D: usize>(
    setup: &[F],
    words: &[F],
    mut digits: Option<&mut [i16]>,
) -> Result<[F; D]> {
    let len = words.len().checked_mul(128).ok_or("compression overflow")?;
    if len > setup.len() || words.is_empty() || !words.len().is_multiple_of(D) {
        return Err("invalid p275 compression layout".into());
    }
    if let Some(dst) = digits.as_mut() {
        if dst.len() != len {
            return Err("invalid binary destination".into());
        }
        dst.fill(0);
    }
    let mut out = [F::from_u64(0); D];
    for (i, &x) in words.iter().enumerate() {
        let mut negative = (-x)
            .to_u128_checked()
            .ok_or("p275 compression coefficient")?;
        while negative != 0 {
            let bit = negative.trailing_zeros() as usize;
            negative &= negative - 1;
            let dst = bit * words.len() + i;
            if let Some(buffer) = digits.as_mut() {
                buffer[dst] = -1;
            }
            let shift = dst % D;
            let start = dst - shift;
            // Each selected digit contributes -X^shift in R[X]/(X^D+1).
            for (k, &v) in setup[start..start + D].iter().enumerate() {
                if k + shift < D {
                    out[k + shift] -= v;
                } else {
                    out[k + shift - D] += v;
                }
            }
        }
    }
    Ok(out)
}

/// Save the exact negative-binary planes participating in both images.
pub(super) fn carried(
    setup: &[F],
    raw: &[F],
    first: &mut [i16],
    second: &mut [i16],
) -> Result<Vec<u8>> {
    if raw.len() != 256 {
        return Err("expected a 256-element carried row".into());
    }
    let middle = plane::<32>(setup, raw, Some(first))?;
    let payload = plane::<16>(setup, &middle, Some(second))?;
    let mut bytes = Vec::with_capacity(256);
    append(&mut bytes, &payload)?;
    Ok(bytes)
}

pub(super) fn compress(raw: &[u8]) -> Result<Vec<u8>> {
    if raw.len() != 4096 {
        return Err("expected a 256-element B or D row".into());
    }
    let values = raw
        .chunks_exact(16)
        .map(decode)
        .collect::<Result<Vec<_>>>()?;
    let setup = derive_public_matrix_prefix::<F>(32768, &sample_akita_setup_seed());
    let s = setup.as_field_slice();
    let first = plane::<32>(s, &values, None)?;
    let last = plane::<16>(s, &first, None)?;
    let mut out = Vec::with_capacity(256);
    append(&mut out, &last)?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn binary_plane_and_negacyclic_wrap() {
        let z = F::from_u64(0);
        let one = F::from_u64(1);
        let mut s = vec![z; 128 * 8];
        s[0] = one;
        s[8 + 3] = F::from_u64(3);
        s[127 * 8 + 4] = F::from_u64(5);
        let mut x = [z; 8];
        x[1] = -F::from_u64(3);
        x[4] = -F::from_u128_checked(1 << 127).unwrap();
        assert_eq!(
            plane::<4>(&s, &x, None).unwrap(),
            [-F::from_u64(2), -one, z, z]
        );
        assert_eq!(compress(&[0; 4096]).unwrap(), [0; 256]);
        assert!(compress(&[0; 4095]).is_err());
        assert!(compress(&[255; 4096]).is_err());
    }
}

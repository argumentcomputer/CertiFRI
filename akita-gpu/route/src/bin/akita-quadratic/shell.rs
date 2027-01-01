//! Challenge tree rooted in the public opening statement. All 64 bytes
//! of the seed feed each lane. The diagnostic hash of the expanded
//! coefficient bank is used only for the Rust/Lean comparison.

use super::{link::hash, Result};
#[path = "../../../../p275/signed.rs"]
mod signed;
use signed::decode;

pub(super) struct Issued {
    pub seed: [u8; 64],
    pub challenges: Vec<[i8; 256]>,
}

impl Issued {
    pub(super) fn new(root: &[u8; 64], request: &[u8], opening: &[u8]) -> Result<Self> {
        let n = match request.len() {
            1056 => 1024usize,
            1120 => 2048,
            _ => return Err("wrong extension request length".into()),
        };
        if opening.len() != 256 {
            return Err("wrong H payload length".into());
        }
        for word in opening.chunks_exact(16) {
            super::decode(word)?;
        }
        let seed = hash(
            b"IX.Akita.QFold01",
            &[root, request, opening, &0u32.to_le_bytes()],
        );
        let challenges = (0..n)
            .map(|i| {
                decode(&hash(
                    b"IX.Akita.QLane01",
                    &[&seed, &(i as u64).to_le_bytes()],
                ))
            })
            .collect::<Result<_>>()?;
        Ok(Self { seed, challenges })
    }

    pub(super) fn trace(&self) -> Vec<u8> {
        let mut h = blake2b_simd::Params::new().hash_length(64).to_state();
        for row in &self.challenges {
            h.update(&row.map(|x| x as u8));
        }
        [self.seed.as_slice(), h.finalize().as_bytes()].concat()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn colex_signs_and_last_slot() -> Result<()> {
        let mut raw = [0; 64];
        raw[0] = 1;
        raw[7] = 128;
        let x = decode(&raw)?;
        assert_eq!((x[0], x[1], x[63], x[64]), (-1, 1, -1, 0));
        raw[8] = 1;
        let x = decode(&raw)?;
        assert_eq!((x[62], x[63], x[64]), (1, 0, -1));
        let mut last = [255; 64];
        let y = decode(&last)?;
        assert_eq!(y.iter().filter(|&&v| v == -1).count(), 64);
        last[33] = 7;
        last[34..].fill(0);
        assert_eq!(y, decode(&last)?);
        Ok(())
    }
}

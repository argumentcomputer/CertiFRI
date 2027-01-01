//! Caller-provisioned roles for the full-width CheckEnv context.
//! No manifest or package identifier is read from the opening request.
use super::{wire::leaf, Digest, Input, Profile, Result};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pins {
    pub profile: Profile,
    pub vk_auth: Digest,
    pub package_id: Digest,
    pub standalone: Digest,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub live: usize,
    pub rank: usize,
    pub lookups: usize,
}

impl Pins {
    pub fn provision(profile: Profile, vk_auth: Digest, program: &[u8], key: &[u8]) -> Self {
        Self {
            profile,
            vk_auth,
            package_id: *blake2b_simd::blake2b(program).as_array(),
            standalone: *blake2b_simd::blake2b(key).as_array(),
        }
    }

    pub fn input(
        &self,
        layout: Layout,
        heights: &[u8],
        expected: Digest,
        statement: &[u8],
        claims: &[u8],
    ) -> Result<Input> {
        let a = self.profile;
        let fits = |n: usize, bits: u8| (1usize << (bits - 1)) < n && n <= 1usize << bits;
        if !fits(layout.rank, a.rank())
            || !fits(layout.lookups, a.lookup())
            || heights.len() != a.heights()
        {
            return Err("native layout mismatch".into());
        }
        let claim = leaf(statement, &expected, claims)?;
        let mut context = b"Ix.Akita.Native.v2".to_vec();
        for part in [
            b"IxVM::verify_claim".as_slice(),
            &self.package_id,
            &self.standalone,
            claims,
            heights,
        ] {
            context.extend((part.len() as u64).to_le_bytes());
            context.extend(part);
        }
        for n in [layout.live, layout.rank, layout.lookups, a.nv()] {
            context.extend((n as u64).to_le_bytes());
        }
        let arithmetic_size = match a {
            Profile::A26 => 28672,
            Profile::A27 => 28736,
            Profile::C30 => 34688,
        };
        let input = Input {
            profile: a,
            live: layout.live,
            arithmetic_size,
            statement: expected,
            vk_auth: self.vk_auth,
            claim,
            context,
        };
        input.prefix()?;
        Ok(input)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn package_and_key_are_raw_full_width_hashes() {
        let program = [91; 217];
        let key = [19; 416];
        let pins = Pins::provision(Profile::C30, [8; 64], &program, &key);
        assert_eq!(pins.package_id, *blake2b_simd::blake2b(&program).as_array());
        assert_eq!(pins.standalone, *blake2b_simd::blake2b(&key).as_array());
        assert_ne!(pins.package_id, pins.standalone);
        assert_ne!(pins.vk_auth, pins.standalone);
        let mut changed = program;
        changed[216] ^= 1;
        assert_ne!(
            pins.package_id,
            Pins::provision(Profile::C30, [8; 64], &changed, &key).package_id
        );
    }
}

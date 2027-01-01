//! Field 2 of Session A's IXOPREQ1 interchange. The stock 16-byte
//! arithmetic transcript is not admissible as a p275 request.

use super::{append, decode, hash, Digest, Image, Result, E, Q};
use akita_types::sample_akita_setup_seed;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Profile {
    A26,
    A27,
    C30,
}

impl Profile {
    pub fn nv(self) -> usize {
        match self {
            Self::C30 => 30,
            _ => 28,
        }
    }
    pub fn width(self) -> usize {
        1 << ((self.nv() - 10) / 2)
    }
    pub fn heights(self) -> usize {
        match self {
            Self::C30 => 232,
            _ => 277,
        }
    }
    pub fn tag(self) -> &'static [u8; 8] {
        match self {
            Self::A26 => b"IXP2LA01",
            Self::A27 => b"IXP2LA02",
            Self::C30 => b"IXP2LC01",
        }
    }
    pub fn rank(self) -> u8 {
        match self {
            Self::C30 => 30,
            Self::A27 => 27,
            Self::A26 => 26,
        }
    }
    pub fn lookup(self) -> u8 {
        match self {
            Self::C30 => 30,
            _ => 27,
        }
    }
    pub fn bytes(self) -> usize {
        360 + 32 * (self.nv() + 1)
    }

    fn descriptor(self) -> Vec<u8> {
        let mut d = b"IxP275m1".to_vec();
        d.extend_from_slice(&Q.to_le_bytes());
        d.extend_from_slice(&sample_akita_setup_seed().seed);
        for word in [
            self.nv(),
            self.width(),
            1024,
            256,
            65536,
            8,
            32,
            16,
            128,
            64,
            267,
        ] {
            d.extend_from_slice(&(word as u64).to_le_bytes());
        }
        d
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Input {
    pub profile: Profile,
    pub live: usize,
    pub arithmetic_size: usize,
    pub statement: Digest,
    pub vk_auth: Digest,
    pub claim: Digest,
    pub context: Vec<u8>,
}

/// The application supplies a verified Option 1A key pin independently
/// of the request. These checks only bind the public CheckEnv bytes.
pub fn leaf(statement: &[u8], expected: &Digest, claim: &[u8]) -> Result<Digest> {
    if statement.len() != 197
        || statement[..3] != [0xe5, 4, 3]
        || statement[131] != 0
        || statement[196] != 0
    {
        return Err("expected strict CheckEnv".into());
    }
    let mut salt = [0; 16];
    salt[8..12].copy_from_slice(&197u32.to_le_bytes());
    salt[12..].copy_from_slice(&1u32.to_le_bytes());
    let digest = blake2b_simd::Params::new()
        .hash_length(64)
        .personal(b"ix/b2m/leaf/v1")
        .salt(&salt)
        .hash(statement);
    if digest.as_array() != expected {
        return Err("unexpected CheckEnv digest".into());
    }
    let mut wire = Vec::with_capacity(160);
    for x in [1u64, 18, 1, 0] {
        wire.extend_from_slice(&x.to_le_bytes());
    }
    for word in expected.chunks_exact(4) {
        wire.extend_from_slice(word);
        wire.extend_from_slice(&[0; 4]);
    }
    if wire != claim {
        return Err("invalid full-width leaf row".into());
    }
    Ok(*blake2b_simd::Params::new()
        .hash_length(64)
        .personal(b"ix/v7/claim/dig")
        .hash(claim)
        .as_array())
}

impl Input {
    pub fn prefix(&self) -> Result<[u8; 232]> {
        let a = self.profile;
        if !(1..=1 << a.nv()).contains(&self.live)
            || !(1..100000 - a.heights() - 256).contains(&self.arithmetic_size)
            || !(1..=1 << 20).contains(&self.context.len())
        {
            return Err("unsupported direct layout or byte count".into());
        }
        let mut b = [0; 232];
        b[..8].copy_from_slice(b"IXOPREQ1");
        b[8..16].copy_from_slice(a.tag());
        b[16..20].copy_from_slice(&[2, a.nv() as u8, a.rank(), a.lookup()]);
        b[20..24].copy_from_slice(&(a.heights() as u32).to_le_bytes());
        b[24..28].copy_from_slice(&(self.arithmetic_size as u32).to_le_bytes());
        b[28..36].copy_from_slice(&(self.live as u64).to_le_bytes());
        b[40..104].copy_from_slice(&self.statement);
        b[104..168].copy_from_slice(&self.vk_auth);
        b[168..].copy_from_slice(&self.claim);
        Ok(b)
    }

    pub fn root(&self, cm: &Image) -> Result<Digest> {
        for word in cm.chunks_exact(16) {
            decode(word)?;
        }
        Ok(hash(
            b"IX.Akita.PRoot01",
            &[
                &self.profile.descriptor(),
                &self.prefix()?,
                &self.context,
                cm,
            ],
        ))
    }

    pub fn derive(
        &self,
        cm: &Image,
        arithmetic: &[u8],
        front: impl FnOnce(&Self, &[u8], &Digest) -> Result<OpeningRequestV1>,
    ) -> Result<OpeningRequestV1> {
        let root = self.root(cm)?;
        if arithmetic.len() != self.arithmetic_size {
            return Err("arithmetic length".into());
        }
        let q = front(self, arithmetic, &root)?;
        self.check(cm, &q)?;
        Ok(q)
    }

    pub fn check(&self, cm: &Image, q: &OpeningRequestV1) -> Result<()> {
        if q.point.len() != self.profile.nv() || q.root != self.root(cm)? {
            return Err("wrong commitment or opening dimension".into());
        }
        Ok(())
    }

    /// Conformance only. Do not call this in place of arithmetic replay.
    pub fn parse_fixture(&self, cm: &Image, b: &[u8]) -> Result<OpeningRequestV1> {
        if b.len() != self.profile.bytes() || b[..232] != self.prefix()? {
            return Err("profile, binding or exact byte length mismatch".into());
        }
        let off = 296 + 32 * self.profile.nv();
        let q = OpeningRequestV1 {
            root: b[232..296].try_into()?,
            point: b[296..off]
                .chunks_exact(32)
                .map(read_e)
                .collect::<Result<_>>()?,
            session: b[off..off + 64].try_into()?,
            value: read_e(&b[off + 64..])?,
        };
        self.check(cm, &q)?;
        if q.encode(self)? != b {
            return Err("request failed round trip".into());
        }
        Ok(q)
    }
}

fn read_e(b: &[u8]) -> Result<E> {
    Ok(E::new(decode(&b[..16])?, decode(&b[16..])?))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OpeningRequestV1 {
    pub root: Digest,
    pub point: Vec<E>,
    pub session: Digest,
    pub value: E,
}

impl OpeningRequestV1 {
    pub fn encode(&self, x: &Input) -> Result<Vec<u8>> {
        if self.point.len() != x.profile.nv() {
            return Err("wrong point length".into());
        }
        let mut b = x.prefix()?.to_vec();
        b.extend(self.root);
        for z in &self.point {
            append(&mut b, &z.coeffs)?;
        }
        b.extend(self.session);
        append(&mut b, &self.value.coeffs)?;
        Ok(b)
    }
    pub fn fold_seed(&self, x: &Input, opening: &Image) -> Result<Digest> {
        for v in opening.chunks_exact(16) {
            decode(v)?;
        }
        Ok(hash(
            b"IX.Akita.PFold01",
            &[&self.encode(x)?, opening, &0u32.to_le_bytes()],
        ))
    }
}

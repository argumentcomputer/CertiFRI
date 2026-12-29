//! Two-cursor wire framing (`Ix 0.6.0`, `IxVersion = [0x00, 0x06]`) inspired by
//! `leanVM/crates/verifier/src/transcript.rs` and `fiat_shamir_prover/src/transcript.rs`.
//!
//! Proof layout:
//! - Bytes `0..4`: header `[0xF9, mode, 0x00, 0x06]` where:
//!   - `mode = 0x04`: transparent `v7-whir-128`
//!   - `mode = 0x05`: hiding `v7-whir-128-zk` (ZOOK + `64 B` keyed leaf salts)
//! - Bytes `4..`: body read by two cursors meeting at `front == back`:
//!   - Front cursor reads absorbed transcript values sequentially from the start.
//!   - Back cursor reads unabsorbed pruned Merkle openings from the end (last
//!     opening written first, matching `leanVM`).

use crate::field_ext5::{
    DIGEST64_BYTES, Digest64, EXT5_BYTES, Ext5, VAL_BYTES, Val, bytes_to_digest64,
    digest64_to_bytes, ext5_from_le_bytes, ext5_to_le_bytes, val_from_le_bytes, val_to_le_bytes,
};

/// `Ix 0.6.0` exact-match wire version bytes.
pub const IX_VERSION: [u8; 2] = [0x00, 0x06];

/// Transparent `v7-whir-128` 4-byte header prefix.
pub const HEADER_TRANSPARENT: [u8; 4] = [0xF9, 0x04, 0x00, 0x06];

/// Hiding `v7-whir-128-zk` 4-byte header prefix.
pub const HEADER_ZK: [u8; 4] = [0xF9, 0x05, 0x00, 0x06];

/// Byte length of keyed `BLAKE2b-512` leaf salts in `v7-whir-128-zk`.
pub const ZK_LEAF_SALT_BYTES: usize = 64;

/// Fixed byte length of the `WhirEnvelopeHeader` v2 outer header (`141 B`).
pub const WHIR_ENVELOPE_HEADER_LEN: usize = 141;

/// Bound `CertiWHIR` envelope schema version (`2`, rejecting unbound `v1` stubs fail-closed).
pub const WHIR_ENVELOPE_VERSION_V2: u8 = 2;

/// Strict `< 550 KiB` (`< 560,000 B`) outer envelope size ceiling for `F9 05` ZK (`m_4 = 23`, Option A `#1295`).
pub const WHIR_MAX_ENVELOPE_BYTES: usize = 560_000;

/// Strict `< 500 KiB` (`< 512,000 B`) outer envelope size ceiling kept for `F9 04` Transparent (`#1295`).
pub const WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES: usize = 500 * 1024;

/// Extension degree byte for `GoldilocksExt5`.
pub const EXT_DEGREE_FP5: u8 = 5;

/// Locked 128-bit PQ `CertiWHIR` preset byte encoded in `WhirEnvelopeHeader` byte 5.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum WhirEnvelopePreset {
    V7J = 1,
    Cdhz25 = 2,
}

impl WhirEnvelopePreset {
    #[inline]
    pub const fn code(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_code(b: u8) -> Option<Self> {
        match b {
            1 => Some(Self::V7J),
            2 => Some(Self::Cdhz25),
            _ => None,
        }
    }
}

/// `Hop 3` shard-capacity tier encoded in `WhirEnvelopeHeader` v2 `flags` bits `1..2`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Hop3Tier {
    /// General `S <= 8` shards (`m = 27`).
    Shards8 = 0,
    /// Single-shard fast path `S = 1` (`m = 24`).
    Shard1 = 1,
    /// Mid-scale `S <= 5` shards (`m = 26`, covers `Init-32` & `Mathlib-128`).
    Shards5 = 2,
}

impl Hop3Tier {
    #[inline]
    pub const fn code(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_code(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Shards8),
            1 => Some(Self::Shard1),
            2 => Some(Self::Shards5),
            _ => None,
        }
    }
}

/// Canonical 141-byte `WhirEnvelopeHeader` v2 (`whir-d2-interface-spec.md` §5 & §8.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirEnvelopeHeaderV2 {
    pub zk: bool,
    pub preset: WhirEnvelopePreset,
    pub log_n: u16,
    pub query_pow_bits: u8,
    pub num_cols: u8,
    pub fixed_outer_shape: bool,
    pub hop3_tier: Hop3Tier,
    /// `flags` bit 3 (`0x08`): `true` when `Hop 4b` (`m=22` ZK) verifies `Hop 4a` (`m=24` trans).
    pub via_m24_bridge: bool,
    pub salt_bytes: u8,
    pub inner_vk_digest_64: Digest64,
    pub claim_digest_64: Digest64,
}

impl WhirEnvelopeHeaderV2 {
    /// Constructs a canonical direct (`via_m24_bridge = false`) v2 envelope header
    /// (deriving `salt_bytes` from `zk`).
    #[allow(clippy::too_many_arguments)]
    pub const fn new(
        zk: bool,
        preset: WhirEnvelopePreset,
        log_n: u16,
        query_pow_bits: u8,
        num_cols: u8,
        fixed_outer_shape: bool,
        hop3_tier: Hop3Tier,
        inner_vk_digest_64: Digest64,
        claim_digest_64: Digest64,
    ) -> Self {
        Self {
            zk,
            preset,
            log_n,
            query_pow_bits,
            num_cols,
            fixed_outer_shape,
            hop3_tier,
            via_m24_bridge: false,
            salt_bytes: if zk { ZK_LEAF_SALT_BYTES as u8 } else { 0 },
            inner_vk_digest_64,
            claim_digest_64,
        }
    }

    /// Returns a copy with `flags` bit 3 (`via_m24_bridge`) set to `via_m24_bridge`.
    #[inline]
    pub const fn with_m24_bridge(mut self, via_m24_bridge: bool) -> Self {
        self.via_m24_bridge = via_m24_bridge;
        self
    }

    #[inline]
    pub const fn is_zk(&self) -> bool {
        self.zk
    }

    /// Encodes the header into exact `141` canonical wire bytes.
    pub fn encode(&self, enforce_prod_geometry: bool) -> Result<[u8; WHIR_ENVELOPE_HEADER_LEN], WireError> {
        if self.zk && !self.fixed_outer_shape {
            return Err(WireError::InvalidEnvelope("ZK envelope requires fixedOuterShape=1"));
        }
        if self.zk && self.salt_bytes as usize != ZK_LEAF_SALT_BYTES {
            return Err(WireError::InvalidEnvelope("ZK envelope requires saltBytes=64"));
        }
        if !self.zk && self.salt_bytes != 0 {
            return Err(WireError::InvalidEnvelope("transparent envelope requires saltBytes=0"));
        }
        if enforce_prod_geometry {
            let valid = if self.zk {
                let expected_qpow = match self.preset {
                    WhirEnvelopePreset::V7J => 32,
                    WhirEnvelopePreset::Cdhz25 => 34,
                };
                self.log_n == 23 && self.num_cols == 20 && self.query_pow_bits == expected_qpow
            } else {
                self.num_cols == 20
                    && ((self.log_n == 23 && self.query_pow_bits == 28)
                        || (self.log_n == 24
                            && self.query_pow_bits == 32
                            && !self.via_m24_bridge))
            };
            if !valid {
                return Err(WireError::InvalidEnvelope(
                    "production Hop-4 v2 envelope requires (m=23, C=20, qpow=32/34 ZK or 28 trans) or (m=24, C=20, qpow=32 trans)",
                ));
            }
        } else if self.log_n == 0 || self.log_n > 30 || self.num_cols == 0 || self.query_pow_bits >= 64 {
            return Err(WireError::InvalidEnvelope("invalid non-prod envelope geometry"));
        }

        let mut out = [0u8; WHIR_ENVELOPE_HEADER_LEN];
        let hdr4 = if self.zk { HEADER_ZK } else { HEADER_TRANSPARENT };
        out[0..4].copy_from_slice(&hdr4);
        out[4] = EXT_DEGREE_FP5;
        out[5] = self.preset.code();
        out[6..8].copy_from_slice(&self.log_n.to_le_bytes());
        out[8] = self.query_pow_bits;
        out[9] = self.num_cols;
        out[10] = u8::from(self.fixed_outer_shape)
            | (self.hop3_tier.code() << 1)
            | (u8::from(self.via_m24_bridge) << 3);
        out[11] = WHIR_ENVELOPE_VERSION_V2;
        out[12] = self.salt_bytes;
        out[13..77].copy_from_slice(&digest64_to_bytes(&self.inner_vk_digest_64));
        out[77..141].copy_from_slice(&digest64_to_bytes(&self.claim_digest_64));
        Ok(out)
    }

    /// Decodes and validates a 141-byte `WhirEnvelopeHeaderV2` fail-closed.
    /// When `enforce_cap = true`, enforces **strict** `< 560,000 B` for `F9 05` ZK and
    /// **strict** `< 512,000 B` (`< 500 KiB`) for `F9 04` Transparent (Option A `#1295`).
    pub fn decode(
        bytes: &[u8],
        enforce_prod_geometry: bool,
        enforce_cap: bool,
    ) -> Result<Self, WireError> {
        if bytes.len() < WHIR_ENVELOPE_HEADER_LEN {
            return Err(WireError::TruncatedHeader);
        }
        let hdr4: [u8; 4] = bytes[0..4].try_into().unwrap();
        let zk = if hdr4 == HEADER_TRANSPARENT {
            false
        } else if hdr4 == HEADER_ZK {
            true
        } else {
            return Err(WireError::InvalidHeader {
                expected: HEADER_ZK,
                got: hdr4,
            });
        };
        let cap = if zk {
            WHIR_MAX_ENVELOPE_BYTES
        } else {
            WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES
        };
        if enforce_cap && bytes.len() >= cap {
            return Err(WireError::EnvelopeOversized {
                size: bytes.len(),
                cap,
            });
        }
        if bytes[4] != EXT_DEGREE_FP5 {
            return Err(WireError::InvalidEnvelope("extDegree != 5"));
        }
        let preset = WhirEnvelopePreset::from_code(bytes[5])
            .ok_or(WireError::InvalidEnvelope("unknown preset code"))?;
        let log_n = u16::from_le_bytes([bytes[6], bytes[7]]);
        let query_pow_bits = bytes[8];
        let num_cols = bytes[9];
        let flags = bytes[10];
        if (flags & !0x0F) != 0 {
            return Err(WireError::InvalidEnvelope("reserved header flag bits nonzero"));
        }
        let fixed_outer_shape = (flags & 0x01) != 0;
        let hop3_tier = Hop3Tier::from_code((flags >> 1) & 0x03)
            .ok_or(WireError::InvalidEnvelope("invalid hop3Tier code in flags"))?;
        let via_m24_bridge = (flags & 0x08) != 0;
        if enforce_prod_geometry {
            let valid = if zk {
                let expected_qpow = match preset {
                    WhirEnvelopePreset::V7J => 32,
                    WhirEnvelopePreset::Cdhz25 => 34,
                };
                log_n == 23 && num_cols == 20 && query_pow_bits == expected_qpow
            } else {
                num_cols == 20
                    && ((log_n == 23 && query_pow_bits == 28)
                        || (log_n == 24 && query_pow_bits == 32 && !via_m24_bridge))
            };
            if !valid {
                return Err(WireError::InvalidEnvelope(
                    "production Hop-4 v2 geometry mismatch",
                ));
            }
        } else if log_n == 0 || log_n > 30 || num_cols == 0 || query_pow_bits >= 64 {
            return Err(WireError::InvalidEnvelope("invalid non-prod geometry"));
        }
        if bytes[11] != WHIR_ENVELOPE_VERSION_V2 {
            return Err(WireError::InvalidEnvelope(
                "unsupported envelopeVersion (v1 stubs rejected fail-closed; expected v2)",
            ));
        }
        let salt_bytes = bytes[12];
        if zk && !fixed_outer_shape {
            return Err(WireError::InvalidEnvelope("ZK envelope missing fixedOuterShape"));
        }
        if zk && salt_bytes as usize != ZK_LEAF_SALT_BYTES {
            return Err(WireError::InvalidEnvelope("ZK envelope saltBytes != 64"));
        }
        if !zk && salt_bytes != 0 {
            return Err(WireError::InvalidEnvelope("transparent envelope saltBytes != 0"));
        }
        let vk_bytes: [u8; DIGEST64_BYTES] = bytes[13..77].try_into().unwrap();
        let cl_bytes: [u8; DIGEST64_BYTES] = bytes[77..141].try_into().unwrap();
        Ok(Self {
            zk,
            preset,
            log_n,
            query_pow_bits,
            num_cols,
            fixed_outer_shape,
            hop3_tier,
            via_m24_bridge,
            salt_bytes,
            inner_vk_digest_64: bytes_to_digest64(&vk_bytes),
            claim_digest_64: bytes_to_digest64(&cl_bytes),
        })
    }
}

/// Errors returned by wire decoding and verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WireError {
    /// Proof shorter than the 4-byte header.
    TruncatedHeader,
    /// Header prefix or `IxVersion` does not match expected mode/`[0x00, 0x06]`.
    InvalidHeader { expected: [u8; 4], got: [u8; 4] },
    /// Front or back cursor ran out of bytes.
    ProofExhausted,
    /// Front and back cursors did not meet cleanly (`remaining > 0`).
    TrailingBytes(usize),
    /// Deserialized Goldilocks word is `>= p`.
    NonCanonicalFieldElement(u64),
    /// Proof-of-work nonce failed the `qpow`-bit zero mask check.
    InvalidPow,
    /// Pruned Merkle opening root mismatch or malformed sibling stream.
    MerkleMismatch,
    /// Final residual evaluation did not match folded coset query.
    QueryMismatch { round: usize, query: usize },
    /// Terminal sumcheck / residual inner-product mismatch.
    TerminalMismatch,
    /// Hop-4 AIR or GKR-LogUp constraint check failed.
    Hop4ConstraintMismatch,
    /// Invalid or unsupported parameter set.
    InvalidParams(&'static str),
    /// Malformed or rejected v2 outer envelope header.
    InvalidEnvelope(&'static str),
    /// Outer envelope violated strict `< 500 KiB` (`512,000 B`) size cap.
    EnvelopeOversized { size: usize, cap: usize },
}

/// Prover-side two-cursor proof writer.
///
/// Writes absorbed transcript items to `front` and records unabsorbed Merkle
/// openings in protocol order inside `openings`; [`Self::into_proof`] emits
/// `header || front || openings.rev().flatten()` so the verifier reads `front`
/// forward and `openings` backward, meeting cleanly at `front == back`.
#[derive(Clone, Debug)]
pub struct ProofWriter {
    header: [u8; 4],
    front: Vec<u8>,
    openings: Vec<Vec<u8>>,
}

impl ProofWriter {
    pub fn new(header: [u8; 4]) -> Self {
        Self {
            header,
            front: Vec::new(),
            openings: Vec::new(),
        }
    }

    pub fn header(&self) -> [u8; 4] {
        self.header
    }

    pub fn front_len(&self) -> usize {
        self.front.len()
    }

    pub fn openings_bytes(&self) -> usize {
        self.openings.iter().map(Vec::len).sum()
    }

    pub fn push_digest64(&mut self, d: &Digest64) {
        self.front.extend_from_slice(&digest64_to_bytes(d));
    }

    pub fn push_val(&mut self, v: Val) {
        self.front.extend_from_slice(&val_to_le_bytes(v));
    }

    pub fn push_ext5(&mut self, x: Ext5) {
        self.front.extend_from_slice(&ext5_to_le_bytes(x));
    }

    pub fn push_ext5_slice(&mut self, xs: &[Ext5]) {
        for &x in xs {
            self.push_ext5(x);
        }
    }

    /// Records a Merkle opening buffer (encoded in reverse read order so the
    /// verifier's back cursor reads the first token from the end of the proof).
    pub fn push_opening(&mut self, opening: Vec<u8>) {
        self.openings.push(opening);
    }

    /// Finalizes the serialized wire proof (`header || front || reversed openings`).
    pub fn into_proof(self) -> Vec<u8> {
        let total = 4 + self.front.len() + self.openings_bytes();
        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(&self.header);
        out.extend_from_slice(&self.front);
        for op in self.openings.into_iter().rev() {
            out.extend_from_slice(&op);
        }
        out
    }
}

/// Verifier-side two-cursor proof reader over `&[u8]`.
#[derive(Clone, Debug)]
pub struct ProofReader<'a> {
    body: &'a [u8],
}

impl<'a> ProofReader<'a> {
    /// Checks the exact 4-byte header prefix (mode and `IxVersion = [0x00, 0x06]`)
    /// and returns a reader positioned at both ends of `proof[4..]`.
    pub fn new(proof: &'a [u8], expected_header: [u8; 4]) -> Result<Self, WireError> {
        if proof.len() < 4 {
            return Err(WireError::TruncatedHeader);
        }
        let got: [u8; 4] = proof[..4].try_into().unwrap();
        if got != expected_header {
            return Err(WireError::InvalidHeader {
                expected: expected_header,
                got,
            });
        }
        Ok(Self { body: &proof[4..] })
    }

    pub fn remaining(&self) -> usize {
        self.body.len()
    }

    pub fn read_front_bytes(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        if self.body.len() < n {
            return Err(WireError::ProofExhausted);
        }
        let (head, rest) = self.body.split_at(n);
        self.body = rest;
        Ok(head)
    }

    pub fn read_back_bytes(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        let at = self
            .body
            .len()
            .checked_sub(n)
            .ok_or(WireError::ProofExhausted)?;
        let (rest, tail) = self.body.split_at(at);
        self.body = rest;
        Ok(tail)
    }

    pub fn read_digest64(&mut self) -> Result<Digest64, WireError> {
        let bytes: [u8; DIGEST64_BYTES] = self
            .read_front_bytes(DIGEST64_BYTES)?
            .try_into()
            .unwrap();
        Ok(bytes_to_digest64(&bytes))
    }

    pub fn read_back_digest64(&mut self) -> Result<Digest64, WireError> {
        let bytes: [u8; DIGEST64_BYTES] = self
            .read_back_bytes(DIGEST64_BYTES)?
            .try_into()
            .unwrap();
        Ok(bytes_to_digest64(&bytes))
    }

    pub fn read_val(&mut self) -> Result<Val, WireError> {
        let bytes: [u8; VAL_BYTES] = self.read_front_bytes(VAL_BYTES)?.try_into().unwrap();
        val_from_le_bytes(&bytes)
    }

    pub fn read_ext5(&mut self) -> Result<Ext5, WireError> {
        let bytes: [u8; EXT5_BYTES] = self.read_front_bytes(EXT5_BYTES)?.try_into().unwrap();
        ext5_from_le_bytes(&bytes)
    }

    pub fn read_ext5_vec(&mut self, count: usize) -> Result<Vec<Ext5>, WireError> {
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push(self.read_ext5()?);
        }
        Ok(out)
    }

    /// Asserts exact cursor meeting (`front == back`, zero trailing bytes).
    pub fn finish(self) -> Result<(), WireError> {
        if !self.body.is_empty() {
            return Err(WireError::TrailingBytes(self.body.len()));
        }
        Ok(())
    }
}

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

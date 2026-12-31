//! Protocol `v7` (128-bit Post-Quantum QROM-Q1) cryptographic primitives:
//!
//! - Pure RFC 7693 `BLAKE2b-512` (512-bit internal state, 64-byte `[u64; 8]`
//!   little-endian digests matching `Cryptix.CertiFRI.P3.Digest64`), domain-separated
//!   via RFC 7693's 16-byte `personal` parameter block (zero extra message
//!   bytes, keeping every 128-byte 2-to-1 Merkle node a single compression).
//! - Fixed-state chained-absorb / counter-mode-squeeze Fiat-Shamir challenger
//!   ([`Blake2b512V7Challenger`]):
//!   - `state_{r} = BLAKE2b-512(absorb_dom, r_le || state_{r-1} || msg_r)`
//!   - `out_{r,c} = BLAKE2b-512(squeeze_dom, r_le || state_{r} || c_le)`
//!
//!   Each squeeze yields 8 little-endian `u64` words (enough for a full
//!   `Goldilocks^5` challenge in a single compression call, with zero
//!   multi-squeeze hash chaining).
//! - CPU Protocol `v7` STARK configuration ([`GoldilocksV7Config`],
//!   [`GoldilocksBlake2b512V7Config`]) over `Goldilocks^5 = Fp[X]/(X^5 - 3)`
//!   with `FriBatching::Tensor` and Stage-1 pinning enabled by default.

use core::marker::PhantomData;

use p3_challenger::{
    CanObserve, CanSample, CanSampleBits, CanSampleUniformBits, FieldChallenger,
    GrindingChallenger, ResamplingError,
};
use p3_commit::{
    BatchOpening, BatchOpeningRef, ExtensionMmcs, Mmcs, OpenedValues, Pcs, PeriodicLdeTable,
    PolynomialSpace,
};
use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{
    BasedVectorSpace, ExtensionField, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
    dot_product,
};
use p3_fri::verifier::FriError;
use p3_fri::{
    BatchMultiOpening, CommitmentWithOpeningPoints, FriParameters as InnerFriParameters, FriProof,
    ProverDataWithOpeningPoints, TwoAdicFriFolding, TwoAdicFriFoldingForMmcs,
    build_periodic_lde_table_two_adic, prover,
};
use p3_matrix::bitrev::{BitReversedMatrixView, BitReversibleMatrix};
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixCow};
use p3_matrix::interpolation::{Interpolate, compute_adjusted_weights};
use p3_matrix::{Dimensions, Matrix};
use p3_maybe_rayon::prelude::*;
use p3_merkle_tree::{MerkleTreeMmcs, PrunedMerklePaths};
use p3_symmetric::{
    CryptographicHasher, Hash, MerkleCap, PseudoCompressionFunction, SerializingHasher,
};
use p3_util::linear_map::LinearMap;
use p3_util::log2_strict_usize;

use crate::config::{BatchRowBudget, ProofConfig, ProtocolVersion, TranscriptMode};
use crate::p3_adapter::cap::{
    CapValidatingMmcs, validate_fri_commitment_caps, verify_merkle_cap_len,
    verify_merkle_cap_len_for_log_height,
};
use crate::p3_adapter::domain::DomainMappedPcs;
use crate::p3_adapter::fri_batching::{
    FriBatching, FriBatchingSchedule, pack_ext_weights, verify_fri_with_batching,
};
use crate::p3_adapter::pcs::FriPcs;
use crate::p3_adapter::spill::{build_bitrev_coset, compute_inverse_denominators_from_dims};
use crate::traits::{ExtensionModulus, ExtensionOf, Transcript};
use crate::types::{CommitmentParameters, ExtVal5, FriParameters, Val};

/// 64-byte `BLAKE2b-512` Merkle digest as 8 little-endian `u64` words,
/// matching `Cryptix.CertiFRI.P3.Digest64` (`|Digest64| = 2^512`).
pub type Digest64 = [u64; 8];

/// 64-byte `BLAKE2b-512` Merkle cap commitment.
pub type Commitment64 = MerkleCap<Val, Digest64>;

/// Canonical Protocol `v7` inner-layer commitment parameters (IxVM, Recursion,
/// Aggregation): `log_blowup = 3`, `cap_height = 0`.
pub const V7_INNER_COMMIT_PARAMS: CommitmentParameters = CommitmentParameters {
    log_blowup: 3,
    cap_height: 0,
};

/// Canonical Protocol `v7` inner-layer FRI parameters (128-bit QROM-Q1 under
/// `CDHZ25` up to `4,096` shards): contractive 16-ary folding (`max_log_arity = 4`),
/// `log_final_poly_len = 8`, `num_queries = 187`, `query_proof_of_work_bits = 28`.
pub const V7_INNER_FRI_PARAMS: FriParameters = FriParameters {
    log_final_poly_len: 8,
    max_log_arity: 4,
    num_queries: 187,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 28,
};

/// Canonical Protocol `v7` inner-layer `log_blowup = 4` CDHZ25 commitment parameters.
pub const V7_INNER_LB4_COMMIT_PARAMS: CommitmentParameters = CommitmentParameters {
    log_blowup: 4,
    cap_height: 0,
};

/// Canonical Protocol `v7` inner-layer `log_blowup = 4` CDHZ25 FRI parameters:
/// contractive 16-ary folding (`max_log_arity = 4`), `log_final_poly_len = 8`,
/// `num_queries = 142`, `query_proof_of_work_bits = 28`.
pub const V7_INNER_LB4_FRI_PARAMS: FriParameters = FriParameters {
    log_final_poly_len: 8,
    max_log_arity: 4,
    num_queries: 142,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 28,
};

/// Canonical Protocol `v7` Endpoint 1 commitment parameters: `log_blowup = 4`,
/// `cap_height = 0`.
pub const V7_EP1_COMMIT_PARAMS: CommitmentParameters = CommitmentParameters {
    log_blowup: 4,
    cap_height: 0,
};

/// Canonical Protocol `v7` Endpoint 1 CDHZ25 FRI parameters: 8-ary folding
/// (`max_log_arity = 3`), `log_final_poly_len = 8`, `num_queries = 136`,
/// `query_proof_of_work_bits = 28`.
pub const V7_EP1_FRI_PARAMS: FriParameters = FriParameters {
    log_final_poly_len: 8,
    max_log_arity: 3,
    num_queries: 136,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 28,
};

/// Maximum number of batch shards permitted by Protocol `v7` / `v7-zk` on `Fp^5` (`CDHZ25`).
pub const V7_MAX_BATCH_SHARDS_FP5: usize = 4_096;

/// Maximum number of batch shards permitted by Protocol `v7` / `v7-zk` on `Fp^6` (`CDHZ25`).
pub const V7_MAX_BATCH_SHARDS_FP6: usize = 4_096;

/// Domain-separation roles for RFC 7693 `BLAKE2b-512` in Protocol `v7` / `v7-zk`.
///
/// Every variant maps to a unique 16-byte `personal` block XORed into the
/// BLAKE2b parameter words `h[6..8]` (RFC 7693 Section 2.5), incurring zero
/// message-byte overhead.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Blake2bDomain {
    /// Unpersonalized RFC 7693 `BLAKE2b-512` (matches KAT vectors).
    Plain,
    /// Protocol `v7` Merkle leaf row hashing.
    V7MerkleLeaf,
    /// Protocol `v7` Merkle internal 2-to-1 node compression.
    V7MerkleCompress,
    /// Protocol `v7` single-proof transcript absorb step.
    V7TranscriptAbsorbSingle,
    /// Protocol `v7` single-proof transcript counter-mode squeeze step.
    V7TranscriptSqueezeSingle,
    /// Protocol `v7` batch-proof transcript absorb step.
    V7TranscriptAbsorbBatch,
    /// Protocol `v7` batch-proof transcript counter-mode squeeze step.
    V7TranscriptSqueezeBatch,
    /// Protocol `v7` canonical verifying-key / constraint-graph digest.
    V7VerifyingKey,
    /// Protocol `v7` framed public-claims digest (`"ix/v7/claim/dig\0"`).
    V7Claim,
    /// Protocol `v7-zk` salted Merkle leaf row hashing.
    V7ZkMerkleLeaf,
    /// Protocol `v7-zk` Merkle internal 2-to-1 node compression.
    V7ZkMerkleCompress,
    /// Protocol `v7-zk` single-proof transcript absorb step.
    V7ZkTranscriptAbsorbSingle,
    /// Protocol `v7-zk` single-proof transcript counter-mode squeeze step.
    V7ZkTranscriptSqueezeSingle,
    /// Protocol `v7-zk` batch-proof transcript absorb step.
    V7ZkTranscriptAbsorbBatch,
    /// Protocol `v7-zk` batch-proof transcript counter-mode squeeze step.
    V7ZkTranscriptSqueezeBatch,
    /// Protocol `v7-zk` canonical verifying-key / constraint-graph digest.
    V7ZkVerifyingKey,
}

impl Blake2bDomain {
    /// Returns the exact 16-byte RFC 7693 `personal` field for this domain
    /// (`[0; 16]` for [`Self::Plain`]). All non-plain domains are pairwise
    /// distinct ASCII tags padded with `\0` to 16 bytes.
    #[inline]
    pub const fn personal(self) -> [u8; 16] {
        match self {
            Self::Plain => [0u8; 16],
            Self::V7MerkleLeaf => *b"ix/v7/merkle/lf\0",
            Self::V7MerkleCompress => *b"ix/v7/merkle/nd\0",
            Self::V7TranscriptAbsorbSingle => *b"ix/v7/fs/abs/sg\0",
            Self::V7TranscriptSqueezeSingle => *b"ix/v7/fs/sqz/sg\0",
            Self::V7TranscriptAbsorbBatch => *b"ix/v7/fs/abs/bt\0",
            Self::V7TranscriptSqueezeBatch => *b"ix/v7/fs/sqz/bt\0",
            Self::V7VerifyingKey => *b"ix/v7/vk/digest\0",
            Self::V7Claim => *b"ix/v7/claim/dig\0",
            Self::V7ZkMerkleLeaf => *b"ix/v7zk/mrk/lf\0\0",
            Self::V7ZkMerkleCompress => *b"ix/v7zk/mrk/nd\0\0",
            Self::V7ZkTranscriptAbsorbSingle => *b"ix/v7zk/abs/sg\0\0",
            Self::V7ZkTranscriptSqueezeSingle => *b"ix/v7zk/sqz/sg\0\0",
            Self::V7ZkTranscriptAbsorbBatch => *b"ix/v7zk/abs/bt\0\0",
            Self::V7ZkTranscriptSqueezeBatch => *b"ix/v7zk/sqz/bt\0\0",
            Self::V7ZkVerifyingKey => *b"ix/v7zk/vk/digs\0",
        }
    }

    #[inline]
    fn params(self) -> blake2b_simd::Params {
        let mut p = blake2b_simd::Params::new();
        p.hash_length(64);
        if self != Self::Plain {
            p.personal(&self.personal());
        }
        p
    }

    /// Creates a streaming `BLAKE2b-512` state initialized with this domain's
    /// RFC 7693 `personal` parameter.
    #[inline]
    pub fn state(self) -> blake2b_simd::State {
        self.params().to_state()
    }

    /// Hashes `input` into 64 raw bytes under this domain.
    #[inline]
    pub fn hash_bytes(self, input: &[u8]) -> [u8; 64] {
        let hash = self.params().hash(input);
        let mut out = [0u8; 64];
        out.copy_from_slice(hash.as_bytes());
        out
    }

    /// Hashes `input` into 8 little-endian `u64` words ([`Digest64`]).
    #[inline]
    pub fn hash_words(self, input: &[u8]) -> Digest64 {
        bytes_to_digest64(&self.hash_bytes(input))
    }

    /// Compresses two 64-byte digests (`left || right`, 128 bytes = 1 BLAKE2b
    /// block) into a single 64-byte parent digest.
    #[inline]
    pub fn compress_words(self, left: &Digest64, right: &Digest64) -> Digest64 {
        let mut buf = [0u8; 128];
        for (i, &w) in left.iter().enumerate() {
            buf[8 * i..8 * (i + 1)].copy_from_slice(&w.to_le_bytes());
        }
        for (i, &w) in right.iter().enumerate() {
            buf[64 + 8 * i..64 + 8 * (i + 1)].copy_from_slice(&w.to_le_bytes());
        }
        self.hash_words(&buf)
    }
}

/// Converts 64 bytes into 8 little-endian `u64` words.
#[inline]
pub fn bytes_to_digest64(bytes: &[u8; 64]) -> Digest64 {
    core::array::from_fn(|i| {
        u64::from_le_bytes([
            bytes[8 * i],
            bytes[8 * i + 1],
            bytes[8 * i + 2],
            bytes[8 * i + 3],
            bytes[8 * i + 4],
            bytes[8 * i + 5],
            bytes[8 * i + 6],
            bytes[8 * i + 7],
        ])
    })
}

/// Converts 8 little-endian `u64` words into 64 bytes.
#[inline]
pub fn digest64_to_bytes(words: &Digest64) -> [u8; 64] {
    let mut out = [0u8; 64];
    for (i, &w) in words.iter().enumerate() {
        out[8 * i..8 * (i + 1)].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// Domain-separated `BLAKE2b-512` byte-stream hasher implementing Plonky3's
/// [`CryptographicHasher`] with `[u64; 8]` output digests.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct DomainBlake2b512 {
    domain: Blake2bDomain,
}

impl DomainBlake2b512 {
    #[inline]
    pub const fn new(domain: Blake2bDomain) -> Self {
        Self { domain }
    }

    #[inline]
    pub const fn domain(self) -> Blake2bDomain {
        self.domain
    }
}

impl CryptographicHasher<u8, Digest64> for DomainBlake2b512 {
    fn hash_iter<I>(&self, input: I) -> Digest64
    where
        I: IntoIterator<Item = u8>,
    {
        let mut st = self.domain.state();
        let mut buf = [0u8; 256];
        let mut len = 0usize;
        for byte in input {
            buf[len] = byte;
            len += 1;
            if len == buf.len() {
                st.update(&buf);
                len = 0;
            }
        }
        if len > 0 {
            st.update(&buf[..len]);
        }
        let h = st.finalize();
        let mut out = [0u8; 64];
        out.copy_from_slice(h.as_bytes());
        bytes_to_digest64(&out)
    }

    fn hash_iter_slices<'a, I>(&self, input: I) -> Digest64
    where
        I: IntoIterator<Item = &'a [u8]>,
    {
        let mut st = self.domain.state();
        for slice in input {
            st.update(slice);
        }
        let h = st.finalize();
        let mut out = [0u8; 64];
        out.copy_from_slice(h.as_bytes());
        bytes_to_digest64(&out)
    }
}

impl CryptographicHasher<u64, Digest64> for DomainBlake2b512 {
    fn hash_iter<I>(&self, input: I) -> Digest64
    where
        I: IntoIterator<Item = u64>,
    {
        let mut st = self.domain.state();
        let mut buf = [0u8; 256];
        let mut len = 0usize;
        for word in input {
            buf[len..len + 8].copy_from_slice(&word.to_le_bytes());
            len += 8;
            if len == buf.len() {
                st.update(&buf);
                len = 0;
            }
        }
        if len > 0 {
            st.update(&buf[..len]);
        }
        let h = st.finalize();
        let mut out = [0u8; 64];
        out.copy_from_slice(h.as_bytes());
        bytes_to_digest64(&out)
    }

    fn hash_iter_slices<'a, I>(&self, input: I) -> Digest64
    where
        I: IntoIterator<Item = &'a [u64]>,
    {
        let mut st = self.domain.state();
        let mut buf = [0u8; 256];
        let mut len = 0usize;
        for slice in input {
            for &word in slice {
                buf[len..len + 8].copy_from_slice(&word.to_le_bytes());
                len += 8;
                if len == buf.len() {
                    st.update(&buf);
                    len = 0;
                }
            }
        }
        if len > 0 {
            st.update(&buf[..len]);
        }
        let h = st.finalize();
        let mut out = [0u8; 64];
        out.copy_from_slice(h.as_bytes());
        bytes_to_digest64(&out)
    }
}

/// Domain-separated 2-to-1 `BLAKE2b-512` Merkle node compression function
/// (`128` input bytes = 1 single BLAKE2b compression per internal node).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Blake2b512Compression {
    domain: Blake2bDomain,
}

impl Blake2b512Compression {
    #[inline]
    pub const fn new(domain: Blake2bDomain) -> Self {
        Self { domain }
    }
}

impl PseudoCompressionFunction<Digest64, 2> for Blake2b512Compression {
    #[inline]
    fn compress(&self, input: [Digest64; 2]) -> Digest64 {
        self.domain.compress_words(&input[0], &input[1])
    }
}

/// Protocol `v7` fixed-state chained-absorb / counter-mode-squeeze Fiat-Shamir
/// challenger backed by RFC 7693 `BLAKE2b-512`.
///
/// ## Transcript specification
/// - **Initialization:** `state = H_absorb(seed)`, `round_id = 0`, `dirty = false`,
///   `squeeze_ctr = 0`, `squeeze_pos = 8`.
/// - **Observe (`observe_bytes`):** appends to `absorb_buf`, marks `dirty = true`,
///   and invalidates any unread squeeze words (`squeeze_pos = 8, squeeze_ctr = 0`).
/// - **Absorb flush (on first squeeze after any observe):**
///   `state' = H_absorb(round_id_le || state || absorb_buf)`,
///   `round_id += 1`, `absorb_buf.clear()`, `dirty = false`, `squeeze_ctr = 0`.
/// - **Counter-mode squeeze (when `squeeze_pos == 8`):**
///   flushes pending absorbs if `dirty`; computes
///   `out = H_squeeze(round_id_le || state || squeeze_ctr_le)`,
///   unpacks `out` into 8 little-endian `u64` words, increments `squeeze_ctr`.
#[derive(Clone, Debug)]
pub struct Blake2b512V7Challenger<EF> {
    absorb_domain: Blake2bDomain,
    squeeze_domain: Blake2bDomain,
    state: [u8; 64],
    round_id: u64,
    absorb_buf: Vec<u8>,
    dirty: bool,
    squeeze_ctr: u64,
    squeeze_buf: [u64; 8],
    squeeze_pos: usize,
    _marker: PhantomData<EF>,
}

impl<EF> Blake2b512V7Challenger<EF> {
    /// Creates a fresh Protocol `v7` challenger seeded with `seed` under the
    /// specified `(absorb_domain, squeeze_domain)` pair.
    pub fn new(seed: &[u8], absorb_domain: Blake2bDomain, squeeze_domain: Blake2bDomain) -> Self {
        let mut init_msg = Vec::with_capacity(72 + seed.len());
        init_msg.extend_from_slice(&0u64.to_le_bytes());
        init_msg.extend_from_slice(&[0u8; 64]);
        init_msg.extend_from_slice(seed);
        let state = absorb_domain.hash_bytes(&init_msg);
        Self {
            absorb_domain,
            squeeze_domain,
            state,
            round_id: 0,
            absorb_buf: Vec::new(),
            dirty: false,
            squeeze_ctr: 0,
            squeeze_buf: [0u64; 8],
            squeeze_pos: 8,
            _marker: PhantomData,
        }
    }

    /// Returns the current 64-byte chained state (after flushing pending absorbs
    /// on a clone; useful for diagnostics and Lean differential vectors).
    pub fn current_state_after_flush(&self) -> ([u8; 64], u64)
    where
        EF: Clone,
    {
        let mut copy = self.clone();
        copy.flush_absorb();
        (copy.state, copy.round_id)
    }

    #[inline]
    fn observe_bytes(&mut self, bytes: &[u8]) {
        self.absorb_buf.extend_from_slice(bytes);
        self.dirty = true;
        self.squeeze_ctr = 0;
        self.squeeze_pos = 8;
    }

    #[inline]
    fn flush_absorb(&mut self) {
        if !self.dirty {
            return;
        }
        let next_round = self.round_id.wrapping_add(1);
        let mut st = self.absorb_domain.state();
        st.update(&next_round.to_le_bytes());
        st.update(&self.state);
        st.update(&self.absorb_buf);
        let h = st.finalize();
        self.state.copy_from_slice(h.as_bytes());
        self.round_id = next_round;
        self.absorb_buf.clear();
        self.dirty = false;
        self.squeeze_ctr = 0;
        self.squeeze_pos = 8;
    }

    #[inline]
    fn refill_squeeze(&mut self) {
        self.flush_absorb();
        let mut buf = [0u8; 80];
        buf[..8].copy_from_slice(&self.round_id.to_le_bytes());
        buf[8..72].copy_from_slice(&self.state);
        buf[72..80].copy_from_slice(&self.squeeze_ctr.to_le_bytes());
        self.squeeze_buf = self.squeeze_domain.hash_words(&buf);
        self.squeeze_ctr = self.squeeze_ctr.wrapping_add(1);
        self.squeeze_pos = 0;
    }

    #[inline]
    fn sample_u64(&mut self) -> u64 {
        if self.squeeze_pos == 8 {
            self.refill_squeeze();
        }
        let w = self.squeeze_buf[self.squeeze_pos];
        self.squeeze_pos += 1;
        w
    }
}

impl<EF> CanObserve<Val> for Blake2b512V7Challenger<EF> {
    #[inline]
    fn observe(&mut self, value: Val) {
        self.observe_bytes(&value.to_unique_u64().to_le_bytes());
    }
}

impl<EF, const N: usize> CanObserve<Hash<Val, u8, N>> for Blake2b512V7Challenger<EF> {
    #[inline]
    fn observe(&mut self, values: Hash<Val, u8, N>) {
        if N > 0 {
            let bytes: [u8; N] = values.into();
            self.observe_bytes(&bytes);
        }
    }
}

impl<EF, const N: usize> CanObserve<Hash<Val, u64, N>> for Blake2b512V7Challenger<EF> {
    #[inline]
    fn observe(&mut self, values: Hash<Val, u64, N>) {
        for v in values {
            self.observe_bytes(&v.to_le_bytes());
        }
    }
}

impl<EF, const N: usize> CanObserve<&MerkleCap<Val, [u64; N]>> for Blake2b512V7Challenger<EF> {
    #[inline]
    fn observe(&mut self, cap: &MerkleCap<Val, [u64; N]>) {
        for digest in cap.roots() {
            for w in digest {
                self.observe_bytes(&w.to_le_bytes());
            }
        }
    }
}

impl<EF, const N: usize> CanObserve<MerkleCap<Val, [u64; N]>> for Blake2b512V7Challenger<EF> {
    #[inline]
    fn observe(&mut self, cap: MerkleCap<Val, [u64; N]>) {
        self.observe(&cap);
    }
}

impl<EF, Out: BasedVectorSpace<Val>> CanSample<Out> for Blake2b512V7Challenger<EF> {
    fn sample(&mut self) -> Out {
        let modulus = Val::ORDER_U64;
        Out::from_basis_coefficients_fn(|_| {
            loop {
                let v = self.sample_u64();
                if v < modulus {
                    return Val::new(v);
                }
            }
        })
    }
}

impl<EF> CanSampleBits<usize> for Blake2b512V7Challenger<EF> {
    fn sample_bits(&mut self, bits: usize) -> usize {
        assert!(bits < (usize::BITS as usize));
        assert!((1u64 << bits) < Val::ORDER_U64);
        let rand_u64 = self.sample_u64();
        usize::try_from(rand_u64 & ((1u64 << bits) - 1)).expect("bits < usize::BITS")
    }
}

impl<EF> CanSampleUniformBits<Val> for Blake2b512V7Challenger<EF> {
    fn sample_uniform_bits<const RESAMPLE: bool>(
        &mut self,
        bits: usize,
    ) -> Result<usize, ResamplingError> {
        Ok(self.sample_bits(bits))
    }
}

impl<EF: Clone + Send + Sync> FieldChallenger<Val> for Blake2b512V7Challenger<EF> {}

fn v7_grind_window(bits: usize) -> u64 {
    (1u64 << bits.min(40)).div_ceil(16).clamp(64, 1 << 16)
}

impl<EF: Clone + Send + Sync> GrindingChallenger for Blake2b512V7Challenger<EF> {
    type Witness = Val;

    /// Deterministic smallest-witness parallel PoW grinding.
    ///
    /// Semantically identical to `observe(w); sample_bits(bits) == 0`, while
    /// pre-hashing the pending absorb prefix into a `blake2b_simd::State` once
    /// before searching candidate witnesses in parallel.
    fn grind(&mut self, bits: usize) -> Self::Witness {
        if bits == 0 {
            let w = Val::new(0);
            assert!(self.check_witness(bits, w));
            return w;
        }
        assert!(bits < (usize::BITS as usize));
        #[cfg(feature = "cuda")]
        if bits >= 16
            && let Some(w) = crate::cuda::v7_pcs::try_v7_blake2b_grind(
                self.absorb_domain,
                self.squeeze_domain,
                self.round_id.wrapping_add(1),
                &self.state,
                &self.absorb_buf,
                bits,
                Val::ORDER_U64,
            )
        {
            let found = Val::new(w);
            assert!(
                self.check_witness(bits, found),
                "v7 CUDA grind returned witness rejected by check_witness"
            );
            return found;
        }
        let mask = (1u64 << bits) - 1;
        // Pre-compute the absorb prefix state: `round_id || state || absorb_buf`
        // so each candidate `w` only hashes the final 8 bytes + 1 squeeze call.
        let next_round_le = self.round_id.wrapping_add(1).to_le_bytes();
        let mut base_absorb = self.absorb_domain.state();
        base_absorb.update(&next_round_le);
        base_absorb.update(&self.state);
        base_absorb.update(&self.absorb_buf);
        let squeeze_dom = self.squeeze_domain;

        let window = v7_grind_window(bits);
        let mut start = 0u64;
        let found = loop {
            let end = start.saturating_add(window).min(Val::ORDER_U64);
            let hit = (start..end)
                .into_par_iter()
                .filter(|&w| {
                    let mut st = base_absorb.clone();
                    st.update(&w.to_le_bytes());
                    let new_state = st.finalize();
                    let mut sq_buf = [0u8; 80];
                    sq_buf[..8].copy_from_slice(&next_round_le);
                    sq_buf[8..72].copy_from_slice(new_state.as_bytes());
                    // squeeze_ctr = 0 (bytes 72..80 are already 0)
                    let out = squeeze_dom.hash_bytes(&sq_buf);
                    let word0 = u64::from_le_bytes([
                        out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7],
                    ]);
                    (word0 & mask) == 0
                })
                .min();
            if let Some(w) = hit {
                break Val::new(w);
            }
            assert!(
                end < Val::ORDER_U64,
                "exhausted Goldilocks field searching for {bits}-bit PoW witness"
            );
            start = end;
        };
        assert!(
            self.check_witness(bits, found),
            "v7 grind returned witness rejected by check_witness"
        );
        found
    }
}

impl<EF> Transcript for Blake2b512V7Challenger<EF>
where
    EF: ExtensionField<Val> + BasedVectorSpace<Val> + Clone + Send + Sync,
{
    type F = Val;
    type Challenge = EF;
    type Commitment = Commitment64;

    #[inline]
    fn observe_field(&mut self, x: Val) {
        self.observe(x);
    }

    #[inline]
    fn observe_field_slice(&mut self, xs: &[Val]) {
        self.observe_slice(xs);
    }

    #[inline]
    fn observe_challenge(&mut self, x: EF) {
        self.observe_algebra_element(x);
    }

    #[inline]
    fn observe_commitment(&mut self, c: Commitment64) {
        self.observe(c);
    }

    #[inline]
    fn observe_digest(&mut self, digest: [u8; 32]) {
        self.observe_bytes(&digest);
    }

    #[inline]
    fn observe_digest64(&mut self, digest: [u8; 64]) {
        self.observe_bytes(&digest);
    }

    #[inline]
    fn sample_challenge(&mut self) -> EF {
        self.sample_algebra_element()
    }
}

/// Underlying Plonky3 Merkle-tree MMCS using `BLAKE2b-512` with `[u64; 8]` digests.
pub type V7InnerFieldMmcs =
    MerkleTreeMmcs<Val, u64, SerializingHasher<DomainBlake2b512>, Blake2b512Compression, 2, 8>;

/// CPU `BLAKE2b-512` MMCS over Goldilocks base-field matrices (`[u64; 8]` digests)
/// with strict `MerkleCap` root-count validation.
#[derive(Clone, Debug)]
pub struct V7FieldMmcs {
    inner: V7InnerFieldMmcs,
    cap_height: usize,
}

impl V7FieldMmcs {
    #[inline]
    pub const fn new(
        hash: SerializingHasher<DomainBlake2b512>,
        compress: Blake2b512Compression,
        cap_height: usize,
    ) -> Self {
        Self {
            inner: V7InnerFieldMmcs::new(hash, compress, cap_height),
            cap_height,
        }
    }

    #[inline]
    pub const fn cap_height(&self) -> usize {
        self.cap_height
    }
}

impl Mmcs<Val> for V7FieldMmcs {
    type ProverData<M> = <V7InnerFieldMmcs as Mmcs<Val>>::ProverData<M>;
    type Commitment = <V7InnerFieldMmcs as Mmcs<Val>>::Commitment;
    type Proof = <V7InnerFieldMmcs as Mmcs<Val>>::Proof;
    type MultiProof = <V7InnerFieldMmcs as Mmcs<Val>>::MultiProof;
    type Error = <V7InnerFieldMmcs as Mmcs<Val>>::Error;

    #[inline]
    fn commit<M: Matrix<Val>>(&self, inputs: Vec<M>) -> (Self::Commitment, Self::ProverData<M>) {
        self.inner.commit(inputs)
    }

    #[inline]
    fn open_batch<M: Matrix<Val>>(
        &self,
        index: usize,
        prover_data: &Self::ProverData<M>,
    ) -> BatchOpening<Val, Self> {
        let (opened_values, opening_proof) = self.inner.open_batch(index, prover_data).unpack();
        BatchOpening::new(opened_values, opening_proof)
    }

    #[inline]
    fn get_matrices<'a, M: Matrix<Val>>(&self, prover_data: &'a Self::ProverData<M>) -> Vec<&'a M> {
        self.inner.get_matrices(prover_data)
    }

    #[inline]
    fn verify_batch(
        &self,
        commit: &Self::Commitment,
        dimensions: &[Dimensions],
        index: usize,
        batch_opening: BatchOpeningRef<'_, Val, Self>,
    ) -> Result<(), Self::Error> {
        verify_merkle_cap_len(self.cap_height, commit, dimensions)?;
        self.inner.verify_batch(
            commit,
            dimensions,
            index,
            BatchOpeningRef::new(batch_opening.opened_values, batch_opening.opening_proof),
        )
    }

    #[inline]
    fn open_multi_batch<M: Matrix<Val>>(
        &self,
        indices: &[usize],
        prover_data: &Self::ProverData<M>,
    ) -> (Vec<Vec<Vec<Val>>>, Self::MultiProof) {
        self.inner.open_multi_batch(indices, prover_data)
    }

    #[inline]
    fn verify_multi_batch<R: AsRef<[Val]> + PartialEq>(
        &self,
        commit: &Self::Commitment,
        dimensions: &[Dimensions],
        indices: &[usize],
        opened_values: &[Vec<R>],
        proof: &Self::MultiProof,
    ) -> Result<(), Self::Error> {
        verify_merkle_cap_len(self.cap_height, commit, dimensions)?;
        self.inner
            .verify_multi_batch(commit, dimensions, indices, opened_values, proof)
    }
}

impl CapValidatingMmcs<Val> for V7FieldMmcs {
    #[inline]
    fn validate_commitment_cap_for_log_height(
        &self,
        commit: &Self::Commitment,
        log_max_height: usize,
    ) -> Result<(), Self::Error> {
        verify_merkle_cap_len_for_log_height(self.cap_height, commit, log_max_height)
    }

    #[inline]
    fn empty_multi_proof() -> Self::MultiProof {
        PrunedMerklePaths {
            sibling_hashes: Vec::new(),
        }
    }
}

/// CPU `BLAKE2b-512` MMCS over extension-field matrices (`EF`).
pub type V7ChallengeMmcs<EF> = ExtensionMmcs<Val, EF, V7FieldMmcs>;

/// In-memory two-adic FRI PCS using `BLAKE2b-512` MMCS and mandatory
/// multilinear tensor FRI batching (`FriBatching::Tensor`).
pub struct V7TensorTwoAdicFriPcs<Dft, FriMmcs> {
    dft: Dft,
    mmcs: V7FieldMmcs,
    fri: InnerFriParameters<FriMmcs>,
}

impl<Dft: TwoAdicSubgroupDft<Val>, FriMmcs> V7TensorTwoAdicFriPcs<Dft, FriMmcs> {
    pub const fn new(dft: Dft, mmcs: V7FieldMmcs, fri: InnerFriParameters<FriMmcs>) -> Self {
        Self { dft, mmcs, fri }
    }

    fn compute_lde(
        &self,
        domain: TwoAdicMultiplicativeCoset<Val>,
        evals: RowMajorMatrix<Val>,
    ) -> RowMajorMatrix<Val> {
        let shift = Val::GENERATOR / domain.shift();
        self.dft
            .coset_lde_batch(evals, self.fri.log_blowup, shift)
            .bit_reverse_rows()
            .to_row_major_matrix()
    }

    fn re_evaluate_from_lde<'a>(
        &self,
        lde_mat: RowMajorMatrix<Val>,
        poly_height: usize,
        domain: TwoAdicMultiplicativeCoset<Val>,
    ) -> BitReversedMatrixView<RowMajorMatrixCow<'a, Val>> {
        let mut coeffs = self.dft.coset_idft_batch(lde_mat, Val::GENERATOR);
        let width = coeffs.width();
        coeffs.values.truncate(poly_height * width);
        coeffs.values.resize(domain.size() * width, Val::ZERO);
        let result = self
            .dft
            .coset_dft_batch(coeffs, domain.shift())
            .bit_reverse_rows()
            .to_row_major_matrix();
        let result_width = result.width();
        RowMajorMatrixCow::new(std::borrow::Cow::Owned(result.values), result_width)
            .bit_reverse_rows()
    }
}

impl<EF, Dft, FriMmcs, Challenger> Pcs<EF, Challenger> for V7TensorTwoAdicFriPcs<Dft, FriMmcs>
where
    EF: TwoAdicField + ExtensionField<Val> + ExtensionOf<Val>,
    Dft: TwoAdicSubgroupDft<Val>,
    FriMmcs: CapValidatingMmcs<EF>,
    Challenger:
        FieldChallenger<Val> + CanObserve<FriMmcs::Commitment> + GrindingChallenger<Witness = Val>,
{
    type Domain = TwoAdicMultiplicativeCoset<Val>;
    type Commitment = <V7FieldMmcs as Mmcs<Val>>::Commitment;
    type ProverData = <V7FieldMmcs as Mmcs<Val>>::ProverData<RowMajorMatrix<Val>>;
    type EvaluationsOnDomain<'a> = BitReversedMatrixView<RowMajorMatrixCow<'a, Val>>;
    type Proof = FriProof<EF, FriMmcs, Val, Vec<BatchMultiOpening<Val, V7FieldMmcs>>>;
    type Error = FriError<FriMmcs::Error, <V7FieldMmcs as Mmcs<Val>>::Error>;
    const ZK: bool = false;

    fn natural_domain_for_degree(&self, degree: usize) -> Self::Domain {
        TwoAdicMultiplicativeCoset::new(Val::ONE, log2_strict_usize(degree)).unwrap()
    }

    fn log_max_lde_height(&self) -> usize {
        Val::TWO_ADICITY
    }

    fn commit(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
    ) -> (Self::Commitment, Self::ProverData) {
        let ldes: Vec<_> = evaluations
            .into_iter()
            .map(|(domain, evals)| self.compute_lde(domain, evals))
            .collect();
        self.mmcs.commit(ldes)
    }

    fn get_quotient_ldes(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
        _num_chunks: usize,
    ) -> Vec<RowMajorMatrix<Val>> {
        evaluations
            .into_iter()
            .map(|(domain, evals)| self.compute_lde(domain, evals))
            .collect()
    }

    fn commit_ldes(&self, ldes: Vec<RowMajorMatrix<Val>>) -> (Self::Commitment, Self::ProverData) {
        self.mmcs.commit(ldes)
    }

    fn get_evaluations_on_domain<'a>(
        &self,
        prover_data: &'a Self::ProverData,
        idx: usize,
        domain: Self::Domain,
    ) -> Self::EvaluationsOnDomain<'a> {
        let lde = self.mmcs.get_matrices(prover_data)[idx];
        let domain_size = PolynomialSpace::size(&domain);
        if domain.shift() == Val::GENERATOR && lde.height() >= domain_size {
            return lde.split_rows(domain_size).0.as_cow().bit_reverse_rows();
        }
        let poly_height = lde.height() >> self.fri.log_blowup;
        let lde_mat = lde.as_view().bit_reverse_rows().to_row_major_matrix();
        self.re_evaluate_from_lde(lde_mat, poly_height, domain)
    }

    fn open(
        &self,
        commitment_data_with_opening_points: Vec<
            ProverDataWithOpeningPoints<'_, EF, Self::ProverData>,
        >,
        challenger: &mut Challenger,
    ) -> (OpenedValues<EF>, Self::Proof) {
        let dims_and_points: Vec<(Vec<Dimensions>, &Vec<Vec<EF>>)> =
            commitment_data_with_opening_points
                .iter()
                .map(|(data, points)| {
                    let dims = self
                        .mmcs
                        .get_matrices(data)
                        .into_iter()
                        .map(|m| m.dimensions())
                        .collect();
                    (dims, points)
                })
                .collect();

        let global_max_height = dims_and_points
            .iter()
            .flat_map(|(dims, _)| dims.iter().map(|d| d.height))
            .max()
            .expect("No matrices supplied");
        let mut opened_max_width = 0usize;
        let mut openings_per_height = [0usize; 33];
        for (dims, points) in &dims_and_points {
            for (dim, pts) in dims.iter().zip(*points) {
                if !pts.is_empty() {
                    opened_max_width = opened_max_width.max(dim.width);
                    openings_per_height[log2_strict_usize(dim.height)] += pts.len();
                }
            }
        }
        let max_openings_per_height = openings_per_height.into_iter().max().unwrap_or(0);
        let log_global_max_height = log2_strict_usize(global_max_height);

        let coset = build_bitrev_coset(log_global_max_height);
        let inv_denoms = compute_inverse_denominators_from_dims(&dims_and_points, &coset);
        drop(coset);

        let adjusted_weights: LinearMap<EF, Vec<EF>> = inv_denoms
            .iter()
            .map(|(point, denoms)| (*point, compute_adjusted_weights(*point, denoms)))
            .collect();

        let all_opened_values: OpenedValues<EF> = commitment_data_with_opening_points
            .iter()
            .zip(&dims_and_points)
            .map(|((data, points), (dims, _))| {
                points
                    .iter()
                    .enumerate()
                    .map(|(mat_idx, points_for_mat)| {
                        if points_for_mat.is_empty() {
                            return Vec::new();
                        }
                        let h = dims[mat_idx].height >> self.fri.log_blowup;
                        let mat = self.mmcs.get_matrices(data)[mat_idx];
                        let mat_view = mat.as_view();
                        let (low_coset, _) = mat_view.split_rows(h);
                        points_for_mat
                            .iter()
                            .map(|&point| {
                                let adj = &adjusted_weights.get(&point).unwrap()[..h];
                                let ys = low_coset.interpolate_coset_with_precomputation(
                                    Val::GENERATOR,
                                    point,
                                    adj,
                                );
                                challenger.observe_algebra_slice(&ys);
                                ys
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();
        drop(adjusted_weights);

        let schedule = FriBatchingSchedule::<EF>::sample(
            FriBatching::Tensor,
            opened_max_width,
            max_openings_per_height,
            challenger,
        );
        let (col_weights, open_weights) = match &schedule {
            FriBatchingSchedule::Tensor {
                col_weights,
                open_weights,
            } => (col_weights.as_slice(), open_weights.as_slice()),
            FriBatchingSchedule::Horner { .. } => unreachable!(),
        };
        let packed_col_weights = pack_ext_weights::<Val, EF>(col_weights);

        let mut opening_idx_by_height = [0usize; 33];
        let mut reduced_openings: [Option<Vec<EF>>; 33] = core::array::from_fn(|_| None);

        for (((data, points), (dims, _)), openings_for_round) in commitment_data_with_opening_points
            .iter()
            .zip(&dims_and_points)
            .zip(&all_opened_values)
        {
            for (mat_idx, (points_for_mat, openings_for_mat)) in
                points.iter().zip(openings_for_round).enumerate()
            {
                if points_for_mat.is_empty() || openings_for_mat.is_empty() {
                    continue;
                }
                let dim = dims[mat_idx];
                let log_height = log2_strict_usize(dim.height);
                let reduced_opening_for_log_height = reduced_openings[log_height]
                    .get_or_insert_with(|| {
                        crate::hugepage::alloc_hugepage_p3_zero_vec::<EF>(dim.height)
                    });

                let mut point_params = Vec::with_capacity(points_for_mat.len());
                for (&point, openings) in points_for_mat.iter().zip(openings_for_mat) {
                    let w_open = open_weights[opening_idx_by_height[log_height]];
                    opening_idx_by_height[log_height] += 1;
                    let rv: EF = dot_product(col_weights.iter().copied(), openings.iter().copied());
                    let inv_denom = inv_denoms.get(&point).unwrap().as_slice();
                    point_params.push((w_open, rv, inv_denom));
                }

                let mat = self.mmcs.get_matrices(data)[mat_idx];
                let mat_compressed: Vec<EF> = mat
                    .as_view()
                    .rowwise_packed_dot_product::<EF>(&packed_col_weights)
                    .collect();
                for &(w_open, rv, inv_denom) in &point_params {
                    mat_compressed
                        .par_iter()
                        .zip(reduced_opening_for_log_height.par_iter_mut())
                        .zip(inv_denom.par_iter())
                        .for_each(|((&reduced_row, ro), &inv_d)| {
                            *ro += w_open * (rv - reduced_row) * inv_d;
                        });
                }
            }
        }
        drop(inv_denoms);
        drop(packed_col_weights);

        let fri_input: Vec<Vec<EF>> = reduced_openings.into_iter().rev().flatten().collect();
        let folding: TwoAdicFriFoldingForMmcs<Val, V7FieldMmcs> = TwoAdicFriFolding(PhantomData);
        let fri_proof = prover::prove_fri(
            &folding,
            &self.fri,
            fri_input,
            challenger,
            log_global_max_height,
            &commitment_data_with_opening_points,
            &self.mmcs,
        );

        (all_opened_values, fri_proof)
    }

    fn verify(
        &self,
        commitments_with_opening_points: Vec<
            CommitmentWithOpeningPoints<EF, Self::Commitment, Self::Domain>,
        >,
        proof: &Self::Proof,
        challenger: &mut Challenger,
    ) -> Result<(), Self::Error> {
        validate_fri_commitment_caps(
            &self.fri,
            proof,
            &commitments_with_opening_points,
            &self.mmcs,
        )?;
        for (_, round) in &commitments_with_opening_points {
            for (_, mat) in round {
                for (_, point) in mat {
                    challenger.observe_algebra_slice(point);
                }
            }
        }
        let folding: TwoAdicFriFoldingForMmcs<Val, V7FieldMmcs> = TwoAdicFriFolding(PhantomData);
        verify_fri_with_batching(
            &folding,
            &self.fri,
            proof,
            challenger,
            &commitments_with_opening_points,
            &self.mmcs,
            FriBatching::Tensor,
        )?;
        Ok(())
    }

    fn build_periodic_lde_table(
        &self,
        periodic_cols: &[Vec<Val>],
        trace_domain: Self::Domain,
        quotient_domain: Self::Domain,
    ) -> PeriodicLdeTable<Val> {
        build_periodic_lde_table_two_adic(&self.dft, periodic_cols, &trace_domain, &quotient_domain)
    }
}

/// Domain-mapped inner PCS for Protocol `v7`.
pub type V7InnerPcs<EF> =
    DomainMappedPcs<V7TensorTwoAdicFriPcs<Radix2DitParallel<Val>, V7ChallengeMmcs<EF>>>;

/// Protocol `v7` CPU FRI PCS over Goldilocks and extension field `EF`.
pub type V7Pcs<EF> = FriPcs<
    Val,
    EF,
    Blake2b512V7Challenger<EF>,
    Radix2DitParallel<Val>,
    V7FieldMmcs,
    V7ChallengeMmcs<EF>,
    V7InnerPcs<EF>,
>;

/// Protocol `v7` STARK configuration over Goldilocks, `BLAKE2b-512`,
/// `FriBatching::Tensor`, and Stage-1 pinning (enabled by default).
pub struct GoldilocksV7Config<EF>
where
    EF: TwoAdicField
        + ExtensionField<Val>
        + ExtensionOf<Val>
        + BasedVectorSpace<Val>
        + Clone
        + Send
        + Sync,
{
    pcs: V7Pcs<EF>,
    commitment_params: CommitmentParameters,
    fri_params: FriParameters,
    max_log_degree: usize,
    max_quotient_degree: usize,
    stage_1_pinning: bool,
    batch_row_budget: Option<BatchRowBudget>,
}

/// Canonical Protocol `v7` post-quantum STARK configuration:
/// `Goldilocks^5` (`X^5 - 3`) + `BLAKE2b-512` + `FriBatching::Tensor` + Stage-1 pinning.
pub type GoldilocksBlake2b512V7Config = GoldilocksV7Config<ExtVal5>;
/// Protocol `v7` post-quantum STARK configuration over `Goldilocks^6 = Fp[X]/(X^6 - 7)`.
pub type GoldilocksBlake2b512V7Fp6Config = GoldilocksV7Config<crate::p3_adapter::fp6::ExtVal6>;

impl<EF> GoldilocksV7Config<EF>
where
    EF: TwoAdicField
        + ExtensionField<Val>
        + ExtensionOf<Val>
        + BasedVectorSpace<Val>
        + Clone
        + Send
        + Sync,
{
    /// Constructs a Protocol `v7` configuration with Stage-1 pinning enabled
    /// and mandatory `FriBatching::Tensor`.
    pub fn new(commitment_params: CommitmentParameters, fri_params: FriParameters) -> Self {
        let leaf_hasher =
            SerializingHasher::new(DomainBlake2b512::new(Blake2bDomain::V7MerkleLeaf));
        let compress = Blake2b512Compression::new(Blake2bDomain::V7MerkleCompress);
        let val_mmcs = V7FieldMmcs::new(leaf_hasher, compress, commitment_params.cap_height);
        let challenge_mmcs = V7ChallengeMmcs::new(val_mmcs.clone());
        let inner_fri = InnerFriParameters {
            log_blowup: commitment_params.log_blowup,
            log_final_poly_len: fri_params.log_final_poly_len,
            max_log_arity: fri_params.max_log_arity,
            num_queries: fri_params.num_queries,
            commit_proof_of_work_bits: fri_params.commit_proof_of_work_bits,
            query_proof_of_work_bits: fri_params.query_proof_of_work_bits,
            mmcs: challenge_mmcs,
        };
        let inner_pcs = DomainMappedPcs::new(V7TensorTwoAdicFriPcs::new(
            Radix2DitParallel::default(),
            val_mmcs,
            inner_fri,
        ));
        let pcs = V7Pcs::new(inner_pcs, commitment_params, fri_params);
        Self {
            pcs,
            commitment_params,
            fri_params,
            max_log_degree: Val::TWO_ADICITY - commitment_params.log_blowup,
            max_quotient_degree: 1usize << commitment_params.log_blowup,
            stage_1_pinning: true,
            batch_row_budget: None,
        }
    }

    /// Canonical Protocol `v7` inner-layer preset (IxVM, Recursion, Aggregation):
    /// `(lb=3, q=174, cpow=0, qpow=28, max_log_arity=1, lfp=0, cap=0)`, pinned.
    pub fn inner_default() -> Self {
        Self::new(V7_INNER_COMMIT_PARAMS, V7_INNER_FRI_PARAMS)
    }

    /// Canonical Protocol `v7` inner-layer `log_blowup = 4` CDHZ25 preset `(4, 140)`.
    pub fn inner_lb4_default() -> Self {
        Self::new(V7_INNER_LB4_COMMIT_PARAMS, V7_INNER_LB4_FRI_PARAMS)
    }

    /// Canonical Protocol `v7` Endpoint 1 preset:
    /// `(lb=4, q=130, cpow=0, qpow=28, max_log_arity=3, lfp=8, cap=0)`, pinned.
    pub fn ep1_default() -> Self {
        Self::new(V7_EP1_COMMIT_PARAMS, V7_EP1_FRI_PARAMS)
    }

    /// Enables or disables Stage-1 out-of-domain pinning (`true` by default in
    /// Protocol `v7`). The flag is bound into the challenger seed.
    #[must_use]
    pub const fn with_stage_1_pinning(mut self, enabled: bool) -> Self {
        self.stage_1_pinning = enabled;
        self
    }

    /// Configures a batch row budget enforced by the pinned batch verifier.
    #[must_use]
    pub const fn with_batch_row_budget(mut self, budget: BatchRowBudget) -> Self {
        self.batch_row_budget = Some(budget);
        self
    }

    /// Returns the commitment parameters.
    #[inline]
    pub const fn commitment_params(&self) -> CommitmentParameters {
        self.commitment_params
    }

    /// Returns the FRI parameters.
    #[inline]
    pub const fn fri_params(&self) -> FriParameters {
        self.fri_params
    }

    fn challenger_seed(&self) -> Vec<u8> {
        let mut seed = Vec::with_capacity(96);
        seed.extend_from_slice(b"multi-stark/v7");
        seed.extend_from_slice(&[1u8]); // FriBatching::Tensor = 1
        seed.extend_from_slice(
            &u64::try_from(<EF as ExtensionOf<Val>>::D)
                .expect("ext degree fits u64")
                .to_le_bytes(),
        );
        let modulus = <EF as ExtensionOf<Val>>::MODULUS;
        seed.push(modulus.tag());
        if let ExtensionModulus::Binomial { w } = modulus {
            seed.extend_from_slice(&w.as_canonical_u64().to_le_bytes());
        }
        seed.push(u8::from(self.stage_1_pinning));
        for v in [
            self.commitment_params.log_blowup,
            self.commitment_params.cap_height,
            self.fri_params.log_final_poly_len,
            self.fri_params.max_log_arity,
            self.fri_params.num_queries,
            self.fri_params.commit_proof_of_work_bits,
            self.fri_params.query_proof_of_work_bits,
        ] {
            seed.extend_from_slice(&u64::try_from(v).expect("param fits u64").to_le_bytes());
        }
        seed
    }
}

impl<EF> ProofConfig for GoldilocksV7Config<EF>
where
    EF: TwoAdicField
        + ExtensionField<Val>
        + ExtensionOf<Val>
        + BasedVectorSpace<Val>
        + Clone
        + Send
        + Sync,
{
    type Pcs = V7Pcs<EF>;
    type Challenge = EF;
    type Challenger = Blake2b512V7Challenger<EF>;
    const NEEDS_CANONICALIZATION: bool = false;

    fn pcs(&self) -> &Self::Pcs {
        &self.pcs
    }

    fn protocol_version(&self) -> ProtocolVersion {
        ProtocolVersion::V7
    }

    fn initialise_challenger(&self) -> Self::Challenger {
        self.initialise_challenger_for_mode(TranscriptMode::Single)
    }

    fn initialise_challenger_for_mode(&self, mode: TranscriptMode) -> Self::Challenger {
        let (abs_dom, sqz_dom) = match mode {
            TranscriptMode::Single => (
                Blake2bDomain::V7TranscriptAbsorbSingle,
                Blake2bDomain::V7TranscriptSqueezeSingle,
            ),
            TranscriptMode::Batch => (
                Blake2bDomain::V7TranscriptAbsorbBatch,
                Blake2bDomain::V7TranscriptSqueezeBatch,
            ),
        };
        Blake2b512V7Challenger::new(&Self::challenger_seed(self), abs_dom, sqz_dom)
    }

    fn max_log_degree(&self) -> usize {
        self.max_log_degree
    }

    fn max_quotient_degree(&self) -> usize {
        self.max_quotient_degree
    }

    fn log_blowup(&self) -> usize {
        self.commitment_params.log_blowup
    }

    fn validate_commitment_cap(
        &self,
        commit: &crate::config::Com<Self>,
        max_log_lde_height: usize,
    ) -> bool {
        crate::p3_adapter::cap::expected_merkle_cap_roots(
            self.commitment_params.cap_height,
            max_log_lde_height,
        ) == Some(commit.num_roots())
    }

    fn stage_1_pinning(&self) -> bool {
        self.stage_1_pinning
    }

    fn batch_row_budget(&self) -> Option<BatchRowBudget> {
        self.batch_row_budget
    }

    fn commit_preprocessed_root_only_shared(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                std::sync::Arc<RowMajorMatrix<Val>>,
                bool,
            ),
        >,
    ) -> Option<crate::config::Com<Self>> {
        let items: Vec<(TwoAdicMultiplicativeCoset<Val>, std::sync::Arc<RowMajorMatrix<Val>>)> =
            evaluations
                .map(|(domain, mat, _)| (domain.into_inner(), mat))
                .collect();
        if items.is_empty() {
            return None;
        }
        Some(v7_stream_commit_root_only_shared(
            &items,
            self.commitment_params.log_blowup,
            self.commitment_params.cap_height,
        ))
    }
}

#[inline]
fn reverse_bits_len_usize(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// Coset-by-coset streaming Merkle commitment for Protocol `v7` preprocessed
/// matrices (deduplicating shared `Arc` matrices and evaluating only one
/// `1 / 2^log_blowup` coset at a time so `2^25 × 105` `lb=4` `Hop 2.5` VK
/// generation runs in `~57 GiB` instead of `1.68 TiB`).
///
/// Produces a 100% bit-for-bit identical [`Commitment64`] to
/// `TwoAdicFriPcs::commit` over `V7FieldMmcs` (`Blake2bDomain::V7MerkleLeaf` +
/// `Blake2bDomain::V7MerkleCompress`).
fn v7_stream_commit_root_only_shared(
    items: &[(TwoAdicMultiplicativeCoset<Val>, std::sync::Arc<RowMajorMatrix<Val>>)],
    log_blowup: usize,
    cap_height: usize,
) -> Commitment64 {
    assert!(!items.is_empty());
    let dft = Radix2DitParallel::<Val>::default();
    let num_cosets = 1usize << log_blowup;

    // 1. Deduplicate unique `(domain.shift(), Arc::as_ptr)` matrices and run IFFT ONCE each.
    let mut unique_keys: Vec<(Val, usize)> = Vec::new();
    let mut unique_coeffs: Vec<(RowMajorMatrix<Val>, Val, usize)> = Vec::new();
    let mut item_to_unique: Vec<usize> = Vec::with_capacity(items.len());
    for (domain, mat) in items {
        let h = mat.height();
        assert!(h.is_power_of_two(), "preprocessed height {h} must be power of two");
        let log_h = log2_strict_usize(h);
        let shift = Val::GENERATOR / domain.shift();
        let key = (shift, std::sync::Arc::as_ptr(mat) as usize);
        if let Some(pos) = unique_keys.iter().position(|&k| k == key) {
            item_to_unique.push(pos);
        } else {
            let coeffs = dft.idft_batch(mat.as_ref().clone());
            let idx = unique_coeffs.len();
            unique_keys.push(key);
            unique_coeffs.push((coeffs, shift, log_h));
            item_to_unique.push(idx);
        }
    }

    // 2. Group items by height descending (stable sort preserves original input order within ties,
    //    matching `p3_merkle_tree::MerkleTree::new`).
    let mut order: Vec<usize> = (0..items.len()).collect();
    order.sort_by_key(|&i| core::cmp::Reverse(items[i].1.height()));
    let max_h = items[order[0]].1.height();
    let log_max_h = log2_strict_usize(max_h);
    let max_lde_log_h = log_max_h + log_blowup;
    let eff_cap_height = cap_height.min(max_lde_log_h);

    let hash_group_rows = |group: &[usize],
                           unique_evals: &[(RowMajorMatrix<Val>, usize)],
                           h: usize|
     -> Vec<Digest64> {
        (0..h)
            .into_par_iter()
            .map(|j| {
                let mut st = Blake2bDomain::V7MerkleLeaf.state();
                let mut buf = [0u8; 256];
                let mut pos = 0usize;
                for &item_idx in group {
                    let u = item_to_unique[item_idx];
                    let row = unique_evals[u].0.row_slice(j).expect("row in bounds");
                    for v in row.iter() {
                        let b = v.as_canonical_u64().to_le_bytes();
                        buf[pos..pos + 8].copy_from_slice(&b);
                        pos += 8;
                        if pos == buf.len() {
                            st.update(&buf);
                            pos = 0;
                        }
                    }
                }
                if pos > 0 {
                    st.update(&buf[..pos]);
                }
                let h_out = st.finalize();
                let mut raw = [0u8; 64];
                raw.copy_from_slice(h_out.as_bytes());
                bytes_to_digest64(&raw)
            })
            .collect()
    };

    let subtree_stop_h = if eff_cap_height > log_blowup {
        1usize << (eff_cap_height - log_blowup)
    } else {
        1usize
    };

    // 3. Stream one coset `c in 0..num_cosets` at a time (`rev_c = reverse_bits_len(c, lb)`).
    let mut coset_caps: Vec<Digest64> = Vec::with_capacity(num_cosets * subtree_stop_h);
    for c in 0..num_cosets {
        let r = reverse_bits_len_usize(c, log_blowup);
        let unique_evals: Vec<(RowMajorMatrix<Val>, usize)> = unique_coeffs
            .iter()
            .map(|(coeffs, shift, log_h)| {
                let g_lde = Val::two_adic_generator(log_h + log_blowup);
                let coset_shift = *shift * g_lde.exp_u64(r as u64);
                let evals = dft.coset_dft_batch(coeffs.clone(), coset_shift).inner;
                (evals, *log_h)
            })
            .collect();

        let tallest_end = order
            .iter()
            .take_while(|&&idx| items[idx].1.height() == max_h)
            .count();
        let mut cursor = tallest_end;
        let mut layer = hash_group_rows(&order[..tallest_end], &unique_evals, max_h);

        while layer.len() > subtree_stop_h {
            let next_h = layer.len() / 2;
            let inject_start = cursor;
            while cursor < order.len() && items[order[cursor]].1.height() == next_h {
                cursor += 1;
            }
            let inject_group = &order[inject_start..cursor];
            if inject_group.is_empty() {
                layer = (0..next_h)
                    .into_par_iter()
                    .map(|k| {
                        Blake2bDomain::V7MerkleCompress
                            .compress_words(&layer[2 * k], &layer[2 * k + 1])
                    })
                    .collect();
            } else {
                let row_digests = hash_group_rows(inject_group, &unique_evals, next_h);
                layer = (0..next_h)
                    .into_par_iter()
                    .map(|k| {
                        let parent = Blake2bDomain::V7MerkleCompress
                            .compress_words(&layer[2 * k], &layer[2 * k + 1]);
                        Blake2bDomain::V7MerkleCompress
                            .compress_words(&parent, &row_digests[k])
                    })
                    .collect();
            }
        }
        coset_caps.extend_from_slice(&layer);
        drop(unique_evals);
    }

    // 4. Fold the `num_cosets` subtree roots up to `1 << eff_cap_height`.
    let mut cap_layer = coset_caps;
    let target_roots = 1usize << eff_cap_height;
    while cap_layer.len() > target_roots {
        let next_len = cap_layer.len() / 2;
        cap_layer = (0..next_len)
            .map(|k| {
                Blake2bDomain::V7MerkleCompress
                    .compress_words(&cap_layer[2 * k], &cap_layer[2 * k + 1])
            })
            .collect();
    }
    MerkleCap::new(cap_layer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::batch::ShardInput;
    use crate::expr::Expr;
    use crate::lookup::Lookup;
    use crate::system::{CircuitInputs, System, SystemWitness};
    use p3_field::PrimeCharacteristicRing;

    #[test]
    fn blake2b512_rfc7693_kats() {
        // Exact 6 KAT vectors matching `Cryptix/CertiFRI/P3/Blake2b.lean`.
        let k0 = Blake2bDomain::Plain.hash_bytes(b"");
        assert_eq!(
            hex(&k0),
            "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce"
        );
        let k1 = Blake2bDomain::Plain.hash_bytes(b"abc");
        assert_eq!(
            hex(&k1),
            "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923"
        );
        let k2 = Blake2bDomain::Plain.hash_bytes(b"The quick brown fox jumps over the lazy dog");
        assert_eq!(
            hex(&k2),
            "a8add4bdddfd93e4877d2746e62817b116364a1fa7bc148d95090bc7333b3673f82401cf7aa2e4cb1ecd90296e3f14cb5413f8ed77be73045b13914cdcd6a918"
        );
        let k3 = Blake2bDomain::Plain.hash_bytes(&[0u8; 128]);
        assert_eq!(
            hex(&k3),
            "865939e120e6805438478841afb739ae4250cf372653078a065cdcfffca4caf798e6d462b65d658fc165782640eded70963449ae1500fb0f24981d7727e22c41"
        );
        let k4 = Blake2bDomain::Plain.hash_bytes(&[0u8; 129]);
        assert_eq!(
            hex(&k4),
            "a60edba343e7a6933c14d203d2e535f35e6deb6c8a4f8e624c1a6f6e2612860447cb4c37e5aa11bcf03b7c3eea7228eb8b998f922794f2d1b8f2dc63f03bd3fa"
        );
        let k5 = Blake2bDomain::Plain.hash_bytes(&[0x61u8; 256]);
        assert_eq!(
            hex(&k5),
            "0eee13d0c73a2710c5015a8b4be0a16120bb88f826b662951ffe4b3b81441cfdce1f712c58e237dba72a0dad7f9c86b9745ea0b4b3b850ff3a260fb7df9d3e81"
        );
    }

    #[test]
    fn blake2b_domains_are_pairwise_distinct() {
        let all = [
            Blake2bDomain::Plain,
            Blake2bDomain::V7MerkleLeaf,
            Blake2bDomain::V7MerkleCompress,
            Blake2bDomain::V7TranscriptAbsorbSingle,
            Blake2bDomain::V7TranscriptSqueezeSingle,
            Blake2bDomain::V7TranscriptAbsorbBatch,
            Blake2bDomain::V7TranscriptSqueezeBatch,
            Blake2bDomain::V7VerifyingKey,
            Blake2bDomain::V7Claim,
            Blake2bDomain::V7ZkMerkleLeaf,
            Blake2bDomain::V7ZkMerkleCompress,
            Blake2bDomain::V7ZkTranscriptAbsorbSingle,
            Blake2bDomain::V7ZkTranscriptSqueezeSingle,
            Blake2bDomain::V7ZkTranscriptAbsorbBatch,
            Blake2bDomain::V7ZkTranscriptSqueezeBatch,
            Blake2bDomain::V7ZkVerifyingKey,
        ];
        assert_eq!(Blake2bDomain::V7Claim.personal(), *b"ix/v7/claim/dig\0");
        for i in 0..all.len() {
            for j in (i + 1)..all.len() {
                assert_ne!(
                    all[i].personal(),
                    all[j].personal(),
                    "domain collision between {:?} and {:?}",
                    all[i],
                    all[j]
                );
            }
        }
    }

    #[test]
    fn v7_challenger_chained_absorb_counter_squeeze_and_pow() {
        let mut c1 = Blake2b512V7Challenger::<ExtVal5>::new(
            b"v7-test-seed",
            Blake2bDomain::V7TranscriptAbsorbBatch,
            Blake2bDomain::V7TranscriptSqueezeBatch,
        );
        c1.observe_field(Val::from_u64(42));
        let e1: ExtVal5 = c1.sample_challenge();
        let e2: ExtVal5 = c1.sample_challenge();
        assert_ne!(e1, e2);

        // Deterministic PoW grind at 10 bits matches check_witness on fresh clone
        let mut c2 = c1.clone();
        let w = c1.grind(10);
        assert!(c2.check_witness(10, w));
        // Transcript states after grind vs check_witness must be identical!
        assert_eq!(c1.sample_challenge(), c2.sample_challenge());
    }

    #[test]
    fn v7_pinned_multishard_and_multi_arity_roundtrip() {
        // Simple 2-circuit AIR with degree-3 constraints and cross-circuit LogUp lookups.
        let h = 64usize;
        let c0 = CircuitInputs {
            main_width: 4,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::Const(Val::ONE),
                args: vec![Expr::main(0), Expr::main(2)],
            }],
            lookup_group_size: 2,
        };
        let c1 = CircuitInputs {
            main_width: 2,
            preprocessed: None,
            constraints: vec![],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::Const(Val::ZERO - Val::ONE),
                args: vec![Expr::main(0), Expr::main(1)],
            }],
            lookup_group_size: 2,
        };
        let mut v0 = Vec::with_capacity(h * 4);
        let mut v1 = Vec::with_capacity(h * 2);
        for r in 0..h {
            let a = Val::from_u64((r as u64) + 3);
            let b = Val::from_u64((r as u64) * 5 + 7);
            let ab = a * b;
            v0.extend_from_slice(&[a, b, ab, Val::ZERO]);
            v1.extend_from_slice(&[a, ab]);
        }
        let traces = vec![RowMajorMatrix::new(v0, 4), RowMajorMatrix::new(v1, 2)];

        // 1. Binary-arity pinned 2-shard batch proof (v7 inner style)
        let cfg_bin = GoldilocksBlake2b512V7Config::new(
            CommitmentParameters {
                log_blowup: 3,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries: 16,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 8,
            },
        );
        let (sys, pk) = System::new(cfg_bin, vec![c0.clone(), c1.clone()]);
        assert_ne!(sys.vk_digest_64, [0u8; 64]);
        let w = SystemWitness::from_stage_1(traces.clone(), &sys);
        let proof = sys.prove_batch(
            &pk,
            vec![
                ShardInput {
                    claims: vec![],
                    witness: w.clone(),
                },
                ShardInput {
                    claims: vec![],
                    witness: w,
                },
            ],
            vec![],
        );
        assert_eq!(proof.pinned.len(), 2);
        sys.verify_batch(&proof)
            .expect("v7 binary pinned 2-shard verify");

        // Tampering with a pinned evaluation at z0 must fail verification!
        let mut bad = proof.clone();
        bad.pinned[0][0][0] += ExtVal5::ONE;
        assert!(sys.verify_batch(&bad).is_err());

        // 2. Multi-arity (8-ary) pinned proof (v7 EP1 style)
        let cfg_ep1 = GoldilocksBlake2b512V7Config::new(
            CommitmentParameters {
                log_blowup: 4,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 2,
                max_log_arity: 3,
                num_queries: 16,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 8,
            },
        );
        let (sys_ep1, pk_ep1) = System::new(cfg_ep1, vec![c0, c1]);
        let w_ep1 = SystemWitness::from_stage_1(traces, &sys_ep1);
        let s1_ep1 = sys_ep1.prove_stage_1(w_ep1);
        let proof_ep1 = sys_ep1
            .prove_one_shard(&pk_ep1, &[], s1_ep1)
            .expect("v7 multi-arity pinned prove");
        sys_ep1
            .verify_one_shard(&[], &proof_ep1)
            .expect("v7 multi-arity pinned verify");
    }


    #[test]
    fn v7_cdhz25_params_budget_and_fp6_roundtrip() {
        use crate::p3_adapter::fp6::ExtVal6;
        assert_eq!(V7_INNER_COMMIT_PARAMS.log_blowup, 3);
        assert_eq!(V7_INNER_FRI_PARAMS.num_queries, 187);
        assert_eq!(V7_INNER_FRI_PARAMS.max_log_arity, 4);
        assert_eq!(V7_INNER_FRI_PARAMS.log_final_poly_len, 8);
        assert_eq!(V7_INNER_LB4_COMMIT_PARAMS.log_blowup, 4);
        assert_eq!(V7_INNER_LB4_FRI_PARAMS.num_queries, 142);
        assert_eq!(V7_INNER_LB4_FRI_PARAMS.max_log_arity, 4);
        assert_eq!(V7_INNER_LB4_FRI_PARAMS.log_final_poly_len, 8);
        assert_eq!(V7_EP1_COMMIT_PARAMS.log_blowup, 4);
        assert_eq!(V7_EP1_FRI_PARAMS.num_queries, 136);
        assert_eq!(V7_MAX_BATCH_SHARDS_FP5, 4_096);
        assert_eq!(V7_MAX_BATCH_SHARDS_FP6, 4_096);
        let cfg = GoldilocksBlake2b512V7Fp6Config::inner_default();
        assert_eq!(cfg.commitment_params().log_blowup, 3);
        assert_eq!(cfg.fri_params().num_queries, 187);
        let cfg_lb4 = GoldilocksBlake2b512V7Config::inner_lb4_default();
        assert_eq!(cfg_lb4.commitment_params().log_blowup, 4);
        assert_eq!(cfg_lb4.fri_params().num_queries, 142);

        // Adaptive transcript vector for cross-checking Lean `Cryptix/CertiFRI/P3/V7Transcript.lean` & `Ix/Cert/V7/Transcript.lean`:
        let mut c = Blake2b512V7Challenger::<ExtVal6>::new(
            b"ix-v7-parity-seed",
            Blake2bDomain::V7TranscriptAbsorbBatch,
            Blake2bDomain::V7TranscriptSqueezeBatch,
        );
        let (s0, r0) = c.current_state_after_flush();
        assert_eq!(r0, 0);
        c.observe_field(Val::from_u64(42));
        let (s1, r1) = c.current_state_after_flush();
        assert_eq!(r1, 1);
        let ch: ExtVal6 = c.sample_challenge();
        let ch_bytes: Vec<u8> = ch.0
            .iter()
            .flat_map(|v| v.as_canonical_u64().to_le_bytes())
            .collect();
        // Cross-checked bit-for-bit against `Ix.Cert.V7.Transcript` (`Tests/Ix/Crypto/CertiFriV7.lean`).
        assert_eq!(
            hex(&s0),
            "158eedc2c2957beecfa46b2c667a021a62b527e294daf76018c8ddfd2a0ef3d651321716b1f62e790fc9b3e3a37b1a51f38bd58994a452b51c0eb4d2203f00be"
        );
        assert_eq!(
            hex(&s1),
            "1ed06ba1f0f9533ac1cbc7c35156fa35c529a43a9a8a08d25ff3a5cc7c259ad59cfdf2e3a729d719d0937cbad3eb71b950c077104165385f40124b02f8549d01"
        );
        assert_eq!(
            hex(&ch_bytes),
            "6022cddfd8b11dae5b307cd2a45b5474f0a64f4478e416d23c1b762d947c0c74c04b078bc16e1d442adb62f8f90bc265"
        );
        assert_ne!(s0, s1);

        // Quick ExtVal6 prove/verify roundtrip (2-circuit AIR)
        let h = 64usize;
        let c0 = CircuitInputs {
            main_width: 4,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::Const(Val::ONE),
                args: vec![Expr::main(0), Expr::main(2)],
            }],
            lookup_group_size: 2,
        };
        let c1 = CircuitInputs {
            main_width: 2,
            preprocessed: None,
            constraints: vec![],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::Const(Val::ZERO - Val::ONE),
                args: vec![Expr::main(0), Expr::main(1)],
            }],
            lookup_group_size: 2,
        };
        let mut v0 = Vec::with_capacity(h * 4);
        let mut v1 = Vec::with_capacity(h * 2);
        for r in 0..h {
            let a = Val::from_u64((r as u64) + 3);
            let b = Val::from_u64((r as u64) * 5 + 7);
            let ab = a * b;
            v0.extend_from_slice(&[a, b, ab, Val::ZERO]);
            v1.extend_from_slice(&[a, ab]);
        }
        let traces = vec![RowMajorMatrix::new(v0, 4), RowMajorMatrix::new(v1, 2)];
        let cfg6 = GoldilocksBlake2b512V7Fp6Config::new(
            CommitmentParameters { log_blowup: 3, cap_height: 0 },
            FriParameters { log_final_poly_len: 0, max_log_arity: 1, num_queries: 16, commit_proof_of_work_bits: 0, query_proof_of_work_bits: 8 },
        );
        let (sys6, pk6) = System::new(cfg6, vec![c0, c1]);
        let w6 = SystemWitness::from_stage_1(traces, &sys6);
        let s1_6 = sys6.prove_stage_1(w6);
        let p6 = sys6.prove_one_shard(&pk6, &[], s1_6).expect("v7 fp6 prove");
        sys6.verify_one_shard(&[], &p6).expect("v7 fp6 verify");
    }

    #[test]
    fn v7_stream_commit_root_only_shared_matches_pcs_commit() {
        use std::sync::Arc;
        use crate::system::SharedCircuitInputs;

        let mk_mat = |h: usize, w: usize, seed: u64| -> RowMajorMatrix<Val> {
            let vals: Vec<Val> = (0..(h * w))
                .map(|i| Val::from_u64((i as u64).wrapping_mul(seed).wrapping_add(17)))
                .collect();
            RowMajorMatrix::new(vals, w)
        };
        let shared_tall = Arc::new(mk_mat(256, 7, 13));
        let mid_mat = Arc::new(mk_mat(128, 4, 29));
        let short_mat = Arc::new(mk_mat(32, 5, 43));

        let mk_inputs = || {
            let ci = |_w: usize| CircuitInputs {
                main_width: 2,
                preprocessed: None,
                constraints: vec![Expr::main(0) - Expr::preprocessed(0)],
                ext_constraints: vec![],
                lookups: vec![],
                lookup_group_size: 2,
            };
            vec![
                SharedCircuitInputs { inputs: ci(7), preprocessed: Some(Arc::clone(&shared_tall)) },
                SharedCircuitInputs { inputs: ci(7), preprocessed: Some(Arc::clone(&shared_tall)) },
                SharedCircuitInputs { inputs: ci(7), preprocessed: Some(Arc::clone(&shared_tall)) },
                SharedCircuitInputs { inputs: ci(7), preprocessed: Some(Arc::clone(&shared_tall)) },
                SharedCircuitInputs { inputs: ci(4), preprocessed: Some(Arc::clone(&mid_mat)) },
                SharedCircuitInputs { inputs: ci(5), preprocessed: Some(Arc::clone(&short_mat)) },
                SharedCircuitInputs {
                    inputs: CircuitInputs {
                        main_width: 2,
                        preprocessed: None,
                        constraints: vec![],
                        ext_constraints: vec![],
                        lookups: vec![],
                        lookup_group_size: 2,
                    },
                    preprocessed: None,
                },
            ]
        };

        for log_blowup in [3usize, 4] {
            for cap_height in [0usize, 1, 2, 5] {
                let cp = CommitmentParameters { log_blowup, cap_height };
                let fp = FriParameters {
                    log_final_poly_len: 0,
                    max_log_arity: 1,
                    num_queries: 16,
                    commit_proof_of_work_bits: 0,
                    query_proof_of_work_bits: 8,
                };
                let (ref_sys, _pk) = System::new_shared(
                    GoldilocksBlake2b512V7Config::new(cp, fp),
                    mk_inputs(),
                );
                let vk_sys = System::new_vk_only_shared(
                    GoldilocksBlake2b512V7Config::new(cp, fp),
                    mk_inputs(),
                );
                assert_eq!(
                    vk_sys.preprocessed_commit, ref_sys.preprocessed_commit,
                    "preprocessed_commit mismatch at lb={log_blowup} cap={cap_height}"
                );
                assert_eq!(vk_sys.vk_digest_64, ref_sys.vk_digest_64);
                assert_eq!(vk_sys.preprocessed_indices, ref_sys.preprocessed_indices);
            }
        }
    }

    fn hex(bytes: &[u8]) -> String {
        let mut s = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            use core::fmt::Write;
            let _ = write!(&mut s, "{b:02x}");
        }
        s
    }
}

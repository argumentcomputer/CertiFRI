//! Unified `BLAKE2b-512` 16-byte `personal` domain tags (`ix/whir/*`) and
//! chained-absorb / counter-mode-squeeze Fiat-Shamir challenger matching
//! `Cryptix/CertiFRI/P3/V7Transcript.lean` bit-for-bit.

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use rayon::prelude::*;

use crate::field_ext5::{
    Digest64, Ext5, GOLDILOCKS_ORDER, Val, bytes_to_digest64, digest64_to_bytes, ext5_from_coeffs,
    ext5_to_le_bytes,
};
use crate::wire::WireError;

/// The 10 unified 16-byte RFC 7693 `personal` domain-separation tags for WHIR,
/// pairwise distinct from all 15 existing `ix/v7/*` / `ix/v7zk/*` tags.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum WhirDomain {
    TxInit,
    Absorb,
    Squeeze,
    Leaf,
    ZkLeaf,
    Node,
    Pow,
    Ood,
    Sumcheck,
    Shift,
}

impl WhirDomain {
    pub const ALL: [Self; 10] = [
        Self::TxInit,
        Self::Absorb,
        Self::Squeeze,
        Self::Leaf,
        Self::ZkLeaf,
        Self::Node,
        Self::Pow,
        Self::Ood,
        Self::Sumcheck,
        Self::Shift,
    ];

    /// Exact 16-byte RFC 7693 `personal` tag string matching `Cryptix/CertiFRI/P3/V7Transcript.lean`.
    #[inline]
    pub const fn personal(self) -> [u8; 16] {
        match self {
            Self::TxInit => *b"ix/whir/txinit00",
            Self::Absorb => *b"ix/whir/absorb00",
            Self::Squeeze => *b"ix/whir/squeez00",
            Self::Leaf => *b"ix/whir/leaf0000",
            Self::ZkLeaf => *b"ix/whir/zkleaf00",
            Self::Node => *b"ix/whir/node0000",
            Self::Pow => *b"ix/whir/pow00000",
            Self::Ood => *b"ix/whir/ood00000",
            Self::Sumcheck => *b"ix/whir/sumchk00",
            Self::Shift => *b"ix/whir/shift000",
        }
    }

    #[inline]
    pub fn params(self) -> blake2b_simd::Params {
        let mut p = blake2b_simd::Params::new();
        p.hash_length(64).personal(&self.personal());
        p
    }

    #[inline]
    pub fn state(self) -> blake2b_simd::State {
        self.params().to_state()
    }

    #[inline]
    pub fn hash_bytes(self, input: &[u8]) -> [u8; 64] {
        let h = self.params().hash(input);
        let mut out = [0u8; 64];
        out.copy_from_slice(h.as_bytes());
        out
    }

    #[inline]
    pub fn hash_digest64(self, input: &[u8]) -> Digest64 {
        bytes_to_digest64(&self.hash_bytes(input))
    }

    /// Single-block 128-byte 2-to-1 Merkle node compression (`left || right`).
    #[inline]
    pub fn compress_pair(self, left: &Digest64, right: &Digest64) -> Digest64 {
        let mut buf = [0u8; 128];
        buf[..64].copy_from_slice(&digest64_to_bytes(left));
        buf[64..].copy_from_slice(&digest64_to_bytes(right));
        self.hash_digest64(&buf)
    }
}

/// Fixed-state chained-absorb / counter-mode-squeeze Fiat-Shamir challenger
/// matching `Cryptix.CertiFRI.P3.V7.V7Challenger` (`Cryptix/CertiFRI/P3/V7Transcript.lean`):
/// - `state_0 = H(WHIR_ABSORB,  0_u64_le || 0^64 || seed)` (where `seed = H(WHIR_TX_INIT, ...)`)
/// - `state'  = H(WHIR_ABSORB,  round'_u64_le || state || pending)` on flush
/// - `out     = H(WHIR_SQUEEZE, round_u64_le || state || squeeze_ctr_u64_le)`
#[derive(Clone, Debug)]
pub struct WhirChallenger {
    state: [u8; 64],
    round_id: u64,
    pending: Vec<u8>,
    squeeze_ctr: u64,
    out_words: [u64; 8],
    out_pos: usize,
}

impl WhirChallenger {
    /// Matches `Cryptix.CertiFRI.P3.V7.V7Challenger.init seed .whirAbsorb .whirSqueeze`
    /// bit-for-bit (`state_0 = H(WHIR_ABSORB, 0_u64_le || 0^64 || seed)`).
    ///
    /// Note (`P1-1.1` fix): `new` and `new_v7_compat` are identical so both single-target
    /// and multi-target proofs use the single-`TxInit` Lean `V7Challenger.init` schedule.
    pub fn new(seed: &[u8]) -> Self {
        let mut msg = Vec::with_capacity(72 + seed.len());
        msg.extend_from_slice(&0u64.to_le_bytes());
        msg.extend_from_slice(&[0u8; 64]);
        msg.extend_from_slice(seed);
        let state = WhirDomain::Absorb.hash_bytes(&msg);
        Self {
            state,
            round_id: 0,
            pending: Vec::new(),
            squeeze_ctr: 0,
            out_words: [0u64; 8],
            out_pos: 8,
        }
    }

    /// Backwards-compatible alias for [`WhirChallenger::new`].
    #[inline]
    pub fn new_v7_compat(seed: &[u8]) -> Self {
        Self::new(seed)
    }

    #[inline]
    pub fn observe_bytes(&mut self, bytes: &[u8]) {
        self.pending.extend_from_slice(bytes);
        self.out_words = [0u64; 8];
        self.out_pos = 8;
    }

    #[inline]
    pub fn observe_digest64(&mut self, d: &Digest64) {
        self.observe_bytes(&digest64_to_bytes(d));
    }

    /// Sub-step domain-tagged observation matching #425:
    /// `ch.observe_digest64(dom.hash_digest64(payload))`.
    #[inline]
    pub fn observe_tagged(&mut self, dom: WhirDomain, payload: &[u8]) {
        let tag_digest = dom.hash_digest64(payload);
        self.observe_digest64(&tag_digest);
    }

    #[inline]
    pub fn observe_tagged_ext5(&mut self, dom: WhirDomain, x: Ext5) {
        self.observe_tagged(dom, &ext5_to_le_bytes(x));
    }

    #[inline]
    pub fn observe_tagged_ext5_slice(&mut self, dom: WhirDomain, xs: &[Ext5]) {
        let mut buf = Vec::with_capacity(xs.len() * 40);
        for &x in xs {
            buf.extend_from_slice(&ext5_to_le_bytes(x));
        }
        self.observe_tagged(dom, &buf);
    }

    #[inline]
    pub fn flush_if_pending(&mut self) {
        if self.pending.is_empty() {
            return;
        }
        let next_round = self.round_id.wrapping_add(1);
        let mut st = WhirDomain::Absorb.state();
        st.update(&next_round.to_le_bytes());
        st.update(&self.state);
        st.update(&self.pending);
        let h = st.finalize();
        self.state.copy_from_slice(h.as_bytes());
        self.round_id = next_round;
        self.pending.clear();
        self.squeeze_ctr = 0;
        self.out_words = [0u64; 8];
        self.out_pos = 8;
    }

    #[inline]
    fn refill_squeeze(&mut self) {
        self.flush_if_pending();
        let mut buf = [0u8; 80];
        buf[..8].copy_from_slice(&self.round_id.to_le_bytes());
        buf[8..72].copy_from_slice(&self.state);
        buf[72..80].copy_from_slice(&self.squeeze_ctr.to_le_bytes());
        self.out_words = WhirDomain::Squeeze.hash_digest64(&buf);
        self.squeeze_ctr = self.squeeze_ctr.wrapping_add(1);
        self.out_pos = 0;
    }

    #[inline]
    pub fn sample_u64(&mut self) -> u64 {
        self.flush_if_pending();
        if self.out_pos == 8 {
            self.refill_squeeze();
        }
        let w = self.out_words[self.out_pos];
        self.out_pos += 1;
        w
    }

    #[inline]
    pub fn sample_base(&mut self) -> Val {
        loop {
            let w = self.sample_u64();
            if w < GOLDILOCKS_ORDER {
                return Val::new(w);
            }
        }
    }

    #[inline]
    pub fn sample_ext5(&mut self) -> Ext5 {
        ext5_from_coeffs(core::array::from_fn(|_| self.sample_base()))
    }

    pub fn sample_ext5_vec(&mut self, n: usize) -> Vec<Ext5> {
        (0..n).map(|_| self.sample_ext5()).collect()
    }

    /// Samples `count` indices uniformly masked into `[0, 2^bits)`.
    pub fn sample_indices(&mut self, bits: usize, count: usize) -> Vec<usize> {
        assert!(bits > 0 && bits < 63);
        let mask = (1u64 << bits) - 1;
        (0..count)
            .map(|_| usize::try_from(self.sample_u64() & mask).expect("bits < 63"))
            .collect()
    }

    /// Computes `powHash = WHIR_POW.hash_digest64(nonce_le || state_after_flush)`.
    #[inline]
    fn pow_hash_for_state(state: &[u8; 64], nonce: u64) -> Digest64 {
        let mut msg = [0u8; 72];
        msg[..8].copy_from_slice(&nonce.to_le_bytes());
        msg[8..72].copy_from_slice(state);
        WhirDomain::Pow.hash_digest64(&msg)
    }

    /// Parallel smallest-witness PoW grinding via `rayon` matching #425:
    /// finds the smallest canonical `nonce < p` such that
    /// `(WHIR_POW.hash(nonce_le || state).w0 & ((1 << bits) - 1)) == 0`,
    /// then observes `powHash`.
    pub fn grind_pow(&mut self, bits: usize) -> Val {
        self.flush_if_pending();
        if bits == 0 {
            return Val::ZERO;
        }
        assert!(bits < 64);
        let mask = (1u64 << bits) - 1;
        let state = self.state;
        // Precompute window sizes scaled for ~64 threads; 1 << 28 takes ~0.5–1.5s on 64 cores.
        let window: u64 = (1u64 << bits.min(32)).div_ceil(4).clamp(256, 1 << 22);
        let mut start = 0u64;
        let found = loop {
            let end = start.saturating_add(window).min(GOLDILOCKS_ORDER);
            let hit = (start..end)
                .into_par_iter()
                .filter(|&nonce| (Self::pow_hash_for_state(&state, nonce)[0] & mask) == 0)
                .min();
            if let Some(nonce) = hit {
                break nonce;
            }
            assert!(
                end < GOLDILOCKS_ORDER,
                "exhausted Goldilocks field searching for {bits}-bit PoW"
            );
            start = end;
        };
        let pow_hash = Self::pow_hash_for_state(&state, found);
        self.observe_digest64(&pow_hash);
        Val::new(found)
    }

    /// Pluggable smallest-witness PoW grinding (used by the CUDA backend to run
    /// `WHIR_POW` grinding on GPU while preserving exact transcript absorption).
    pub fn grind_pow_with<F>(&mut self, bits: usize, finder: F) -> Val
    where
        F: FnOnce(&[u8; 64], usize) -> u64,
    {
        self.flush_if_pending();
        if bits == 0 {
            return Val::ZERO;
        }
        assert!(bits < 64);
        let mask = (1u64 << bits) - 1;
        let state = self.state;
        let found = finder(&state, bits);
        assert!(
            found < GOLDILOCKS_ORDER,
            "PoW finder returned non-canonical nonce {found}"
        );
        let pow_hash = Self::pow_hash_for_state(&state, found);
        assert_eq!(
            pow_hash[0] & mask,
            0,
            "PoW finder returned nonce failing {bits}-bit mask"
        );
        self.observe_digest64(&pow_hash);
        Val::new(found)
    }

    /// Verifies a `bits`-bit PoW witness and observes `powHash` on success.
    pub fn check_pow(&mut self, bits: usize, nonce: Val) -> Result<(), WireError> {
        self.flush_if_pending();
        if bits == 0 {
            return Ok(());
        }
        assert!(bits < 64);
        let mask = (1u64 << bits) - 1;
        let pow_hash = Self::pow_hash_for_state(&self.state, nonce.as_canonical_u64());
        if (pow_hash[0] & mask) != 0 {
            return Err(WireError::InvalidPow);
        }
        self.observe_digest64(&pow_hash);
        Ok(())
    }

    /// Returns the current 64-byte state after flushing pending observations (for KATs).
    pub fn state_after_flush(&mut self) -> ([u8; 64], u64) {
        self.flush_if_pending();
        (self.state, self.round_id)
    }
}

/// Builds the canonical `initSeed` matching #425:
/// `WHIR_TX_INIT.hashBytes(header4 || u64le(logN, C, b0, k, shrink, fln, ood, qpow, saltBytes, nRounds) || queries_u64le || evalPoint_ext5le || target_ext5le)`.
pub fn build_whir_init_seed(
    header: [u8; 4],
    scalars_u64: &[u64],
    queries: &[usize],
    eval_point: &[Ext5],
    target: Ext5,
) -> [u8; 64] {
    let mut buf = Vec::with_capacity(
        4 + scalars_u64.len() * 8 + queries.len() * 8 + eval_point.len() * 40 + 40,
    );
    buf.extend_from_slice(&header);
    for &s in scalars_u64 {
        buf.extend_from_slice(&s.to_le_bytes());
    }
    for &q in queries {
        buf.extend_from_slice(&(q as u64).to_le_bytes());
    }
    for &z in eval_point {
        buf.extend_from_slice(&ext5_to_le_bytes(z));
    }
    buf.extend_from_slice(&ext5_to_le_bytes(target));
    WhirDomain::TxInit.hash_bytes(&buf)
}

/// Builds the exact `initSeed` matching `Cryptix.CertiWHIR.initWhirChallengerMulti`:
/// `WHIR_TX_INIT.hashBytes(header4 || u64le(logN, C, b0, k, shrink, fln, ood, qpow, saltBytes, nRounds) || queries_u64le || evalPoint_ext5le || targets_ext5le)`.
pub fn build_whir_multi_init_seed(
    header: [u8; 4],
    scalars_u64: &[u64],
    queries: &[usize],
    eval_point: &[Ext5],
    targets: &[Ext5],
) -> [u8; 64] {
    let mut buf = Vec::with_capacity(
        4 + scalars_u64.len() * 8 + queries.len() * 8 + (eval_point.len() + targets.len()) * 40,
    );
    buf.extend_from_slice(&header);
    for &s in scalars_u64 {
        buf.extend_from_slice(&s.to_le_bytes());
    }
    for &q in queries {
        buf.extend_from_slice(&(q as u64).to_le_bytes());
    }
    for &z in eval_point {
        buf.extend_from_slice(&ext5_to_le_bytes(z));
    }
    for &t in targets {
        buf.extend_from_slice(&ext5_to_le_bytes(t));
    }
    WhirDomain::TxInit.hash_bytes(&buf)
}

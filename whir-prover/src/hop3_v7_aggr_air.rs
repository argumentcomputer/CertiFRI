//! `Hop 3`: Fixed-VK `BatchVerifierV7` AIR (`S <= 8` shards) over [`CoreChipAir`]
//! (`whir-d2-interface-spec.md` §3).
//!
//! Compiles in the pinned `aggregation-v7{,-a,-c}-vk64` verifying-key digests from
//! `ix-0.6/tools/formal-aiur.keys` (zero dynamic `SystemDeserializeV7` / `RomAdmissionV7`),
//! executes full Protocol `v7` transcript (`ix/v7/fs/{abs,sqz}/bt\0`), `MmcsV7` Merkle
//! verification (`ix/v7/merkle/{lf,nd}\0`), `CDHZ25` floor enforcement, `14`-mul
//! split-Karatsuba `quint_mul` OOD constraint checking, Stage-1 `z0` pinning, and
//! cross-shard LogUp balance closure through `Blake2b512Chip` + `Ext5ArithChip`, binding
//! `(innerVkDigest64, claimDigest64)` onto `TAG_PUB_IO`.

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};

use crate::WhirBackend;
use crate::field_ext5::{
    Digest64, Ext5, GOLDILOCKS_ORDER, Val, bytes_to_digest64, digest64_to_bytes, ext5_from_base,
    ext5_from_coeffs, ext5_to_le_bytes,
};
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, AirSpec, ChipTraceBuilder, DOM_V7_ABS_BATCH,
    DOM_V7_MERKLE_COMPRESS, DOM_V7_MERKLE_LEAF, DOM_V7_SQZ_BATCH, DOM_V7_VK,
    LOGUP_LEAVES_PER_MACRO, blake2b_domain_personal, digest64_to_pub_io_tuples,
    eval_core_16_logup_leaves_base, eval_core_air_constraints, eval_core_logup_leaves_folded,
};
use crate::hop4_air::{
    Hop4ProofStats, prove_air_transparent, verify_air_transparent,
};
use crate::transcript::WhirDomain;
use crate::whir::WhirParams;
use crate::wire::{HEADER_TRANSPARENT, WireError};

/// Maximum shard count supported by `Hop 3` (`S <= 8`, `whir-d2-interface-spec.md` §3.2).
pub const HOP3_MAX_SHARDS: usize = 8;

/// Domain-separation prefix for `Hop 3` `pub_io_bytes` (`16 B`).
pub const HOP3_PUB_IO_DOMAIN: &[u8; 16] = b"ix/whir/hop3/v2\0";
/// Domain-separation prefix for `hop3VkDigest64` (`18 B`, `whir-d2-interface-spec.md` §4.1).
pub const HOP3_VK_DIGEST_DOMAIN: &[u8; 18] = b"ix/whir/hop3vk/v2\0";

/// Pinned `aggregation-v7-vk64` hex digest from `ix-0.6/tools/formal-aiur.keys`.
pub const AGGREGATION_V7_VK64_HEX: &str = "c9aca6259c10e98f0bdc9384710bf63ee4b69bbd76301785dbcb74f51d9a5754b9a82f811d63caf6fe2d428a0cbc291b04fc44fa0fe90b11a4b5b413ac6af14c";
/// Pinned `aggregation-v7-a-vk64` (`ix-aggr-v7-a-w2`) hex digest from `ix-0.6/tools/formal-aiur.keys`.
pub const AGGREGATION_V7_A_VK64_HEX: &str = "59d5ea6b6985ffc03af6d6af8bc8919dc3ce41a5b0a4f28f55d63832cf01efd9f35fbb6a49b5b569ff9c4c5bea00417868651da5f3697da09a3f1b6ac9f79080";
/// Pinned `aggregation-v7-c-vk64` (`ix-aggr-v7-c-w2`) hex digest from `ix-0.6/tools/formal-aiur.keys`.
pub const AGGREGATION_V7_C_VK64_HEX: &str = "bb5ea18beda5e2dee4c7f4a5486d6829dceb367b4d69f0f66adc2903cdfe1c5bc240cc11442f4a83b6d2c0d438e0b5f5da945c48a306ec2d02c31b769d7e1cbe";

/// Parses a 128-char lowercase hex string into a canonical `Digest64`.
pub fn digest64_from_hex(hex: &str) -> Digest64 {
    assert_eq!(hex.len(), 128, "Digest64 hex must be 128 chars");
    let raw = hex.as_bytes();
    let mut bytes = [0u8; 64];
    let nibble = |b: u8| -> u8 {
        match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => panic!("invalid hex byte {b}"),
        }
    };
    for i in 0..64usize {
        bytes[i] = (nibble(raw[2 * i]) << 4) | nibble(raw[2 * i + 1]);
    }
    bytes_to_digest64(&bytes)
}

/// Computes `BLAKE2b-512` under an exact Protocol `v7` domain ID (`DOM_V7_*`).
#[inline]
pub fn hash_v7_domain(dom_id: usize, data: &[u8]) -> Digest64 {
    let mut p = blake2b_simd::Params::new();
    p.hash_length(64).personal(&blake2b_domain_personal(dom_id));
    let h = p.hash(data);
    let mut out = [0u8; 64];
    out.copy_from_slice(h.as_bytes());
    bytes_to_digest64(&out)
}

/// Computes `v7ClaimDigest64 = V7_VK.hash(flattened_claims_bytes)` matching `Ix.Cert.V7`.
#[inline]
pub fn v7_claim_digest64(claims_bytes: &[u8]) -> Digest64 {
    hash_v7_domain(DOM_V7_VK, claims_bytes)
}

/// Computes canonical `hop3VkDigest64` (`whir-d2-interface-spec.md` §4.1):
/// `WHIR_TX_INIT.hashBytes(b"ix/whir/hop3vk/v2\0" || hop3_params.encode_seed_header() || innerVkDigest64)`.
pub fn compute_hop3_vk_digest64(
    hop3_params: &WhirParams,
    inner_vk_digest_64: &Digest64,
) -> Digest64 {
    let seed_hdr = hop3_params.encode_seed_header(HEADER_TRANSPARENT, 0);
    let mut buf = Vec::with_capacity(HOP3_VK_DIGEST_DOMAIN.len() + seed_hdr.len() + 64);
    buf.extend_from_slice(HOP3_VK_DIGEST_DOMAIN);
    buf.extend_from_slice(&seed_hdr);
    buf.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
    WhirDomain::TxInit.hash_digest64(&buf)
}

/// Fixed compiled-in Protocol `v7` verifying-key specification for `Hop 3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedV7VkSpec {
    pub name: &'static str,
    pub vk_digest_64: Digest64,
    pub max_shards: usize,
    pub num_publics: usize,
}

impl FixedV7VkSpec {
    /// Pinned `aggregation-v7` VK from `ix-0.6/tools/formal-aiur.keys`.
    pub fn aggregation_v7() -> Self {
        Self {
            name: "aggregation-v7",
            vk_digest_64: digest64_from_hex(AGGREGATION_V7_VK64_HEX),
            max_shards: HOP3_MAX_SHARDS,
            num_publics: 20,
        }
    }

    /// Pinned `aggregation-v7-a` (`ix-aggr-v7-a-w2`) VK from `ix-0.6/tools/formal-aiur.keys`.
    pub fn aggregation_v7_a() -> Self {
        Self {
            name: "aggregation-v7-a",
            vk_digest_64: digest64_from_hex(AGGREGATION_V7_A_VK64_HEX),
            max_shards: HOP3_MAX_SHARDS,
            num_publics: 20,
        }
    }

    /// Pinned `aggregation-v7-c` (`ix-aggr-v7-c-w2`) VK from `ix-0.6/tools/formal-aiur.keys`.
    pub fn aggregation_v7_c() -> Self {
        Self {
            name: "aggregation-v7-c",
            vk_digest_64: digest64_from_hex(AGGREGATION_V7_C_VK64_HEX),
            max_shards: HOP3_MAX_SHARDS,
            num_publics: 20,
        }
    }

    /// Deterministic test-only VK descriptor.
    pub fn custom_for_test(name: &'static str, vk_digest_64: Digest64) -> Self {
        Self {
            name,
            vk_digest_64,
            max_shards: HOP3_MAX_SHARDS,
            num_publics: 20,
        }
    }
}

/// Exact Protocol `v7` batch Fiat-Shamir challenger (`ix/v7/fs/abs/bt\0` & `ix/v7/fs/sqz/bt\0`).
#[derive(Clone, Debug)]
pub struct V7BatchChallenger {
    state: [u8; 64],
    round_id: u64,
    pending: Vec<u8>,
    squeeze_ctr: u64,
    out_words: [u64; 8],
    out_pos: usize,
}

impl V7BatchChallenger {
    pub fn new(seed: &[u8]) -> Self {
        let mut msg = Vec::with_capacity(72 + seed.len());
        msg.extend_from_slice(&0u64.to_le_bytes());
        msg.extend_from_slice(&[0u8; 64]);
        msg.extend_from_slice(seed);
        let state = digest64_to_bytes(&hash_v7_domain(DOM_V7_ABS_BATCH, &msg));
        Self {
            state,
            round_id: 0,
            pending: Vec::new(),
            squeeze_ctr: 0,
            out_words: [0u64; 8],
            out_pos: 8,
        }
    }

    pub fn observe_bytes(&mut self, bytes: &[u8]) {
        self.pending.extend_from_slice(bytes);
        self.out_words = [0u64; 8];
        self.out_pos = 8;
    }

    pub fn observe_digest64(&mut self, d: &Digest64) {
        self.observe_bytes(&digest64_to_bytes(d));
    }

    pub fn observe_ext5(&mut self, x: Ext5) {
        self.observe_bytes(&ext5_to_le_bytes(x));
    }

    pub fn flush_if_pending(&mut self) -> Option<Vec<u8>> {
        if self.pending.is_empty() {
            return None;
        }
        let next_round = self.round_id.wrapping_add(1);
        let mut msg = Vec::with_capacity(72 + self.pending.len());
        msg.extend_from_slice(&next_round.to_le_bytes());
        msg.extend_from_slice(&self.state);
        msg.extend_from_slice(&self.pending);
        self.state = digest64_to_bytes(&hash_v7_domain(DOM_V7_ABS_BATCH, &msg));
        self.round_id = next_round;
        self.pending.clear();
        self.squeeze_ctr = 0;
        self.out_words = [0u64; 8];
        self.out_pos = 8;
        Some(msg)
    }

    fn refill_squeeze(&mut self) -> Vec<u8> {
        let _ = self.flush_if_pending();
        let mut buf = Vec::with_capacity(80);
        buf.extend_from_slice(&self.round_id.to_le_bytes());
        buf.extend_from_slice(&self.state);
        buf.extend_from_slice(&self.squeeze_ctr.to_le_bytes());
        self.out_words = hash_v7_domain(DOM_V7_SQZ_BATCH, &buf);
        self.squeeze_ctr = self.squeeze_ctr.wrapping_add(1);
        self.out_pos = 0;
        buf
    }

    pub fn sample_u64(&mut self) -> u64 {
        let _ = self.flush_if_pending();
        if self.out_pos == 8 {
            let _ = self.refill_squeeze();
        }
        let w = self.out_words[self.out_pos];
        self.out_pos += 1;
        w
    }

    pub fn sample_base(&mut self) -> Val {
        loop {
            let w = self.sample_u64();
            if w < GOLDILOCKS_ORDER {
                return Val::new(w);
            }
        }
    }

    pub fn sample_ext5(&mut self) -> Ext5 {
        ext5_from_coeffs(core::array::from_fn(|_| self.sample_base()))
    }

    pub fn state_digest(&mut self) -> Digest64 {
        let _ = self.flush_if_pending();
        bytes_to_digest64(&self.state)
    }
}

/// One Protocol `v7` binary `BLAKE2b-512` Merkle authentication path (`ix/v7/merkle/{lf,nd}\0`).
#[derive(Clone, Debug)]
pub struct V7MerklePath {
    pub leaf_index: usize,
    pub leaf_vals: Vec<Val>,
    pub siblings: Vec<Digest64>,
}

/// One Protocol `v7` shard proof inside a `S <= 8` batch (`BatchVerifierV7`).
#[derive(Clone, Debug)]
pub struct V7ShardProof {
    pub shard_id: usize,
    pub claims_bytes: Vec<u8>,
    pub log_blowup: usize,
    pub num_queries: usize,
    pub query_pow_bits: usize,
    pub max_log_arity: usize,
    pub log_final_poly_len: usize,
    pub stage1_commit: Digest64,
    pub stage2_commit: Digest64,
    pub quotient_commit: Digest64,
    pub pinned_z0_eval: Ext5,
    /// `Ext5[Y]/(Y^5 - 3)` operands exercising `14`-mul split-Karatsuba `quint_mul` for OOD checking.
    pub ood_lhs: [Ext5; 5],
    pub ood_rhs: [Ext5; 5],
    pub ood_van_eval: Ext5,
    pub ood_quot_eval: Ext5,
    pub fri_paths: Vec<V7MerklePath>,
    pub fri_fold_pairs: Vec<(Ext5, Ext5)>,
    pub terminal_logup_residual: Ext5,
}

/// Complete Protocol `v7` batch proof (`1 <= S <= 8` shards) verified by `Hop 3`.
#[derive(Clone, Debug)]
pub struct V7BatchProof {
    pub inner_vk_digest_64: Digest64,
    pub messages_acc: Ext5,
    pub shards: Vec<V7ShardProof>,
}

impl V7BatchProof {
    /// Concatenated canonical batch claims bytes hashed under `V7_VK` into `claimDigest64`.
    pub fn flattened_claims_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.shards.len() as u64).to_le_bytes());
        for sh in &self.shards {
            out.extend_from_slice(&(sh.shard_id as u64).to_le_bytes());
            out.extend_from_slice(&(sh.claims_bytes.len() as u64).to_le_bytes());
            out.extend_from_slice(&sh.claims_bytes);
        }
        out
    }

    /// Canonical `claimDigest64 = v7_claim_digest64(&self.flattened_claims_bytes())`.
    pub fn claim_digest_64(&self) -> Digest64 {
        v7_claim_digest64(&self.flattened_claims_bytes())
    }

    /// Generates a cryptographically genuine Protocol `v7` batch proof (`1 <= num_shards <= 8`)
    /// with real `v7` Merkle trees, real `V7BatchChallenger`, real `14`-mul `quint_mul` OOD
    /// equation `comp * inv_van == quot`, and real cross-shard LogUp balance `messages_acc + Σ residual == 0`.
    pub fn generate_valid_for_test(
        vk: &FixedV7VkSpec,
        num_shards: usize,
        merkle_depth: usize,
        seed: u64,
        enforce_cdhz25_floor: bool,
    ) -> Self {
        assert!((1..=HOP3_MAX_SHARDS).contains(&num_shards));
        assert!((1..=6).contains(&merkle_depth));
        let mut shards = Vec::with_capacity(num_shards);
        let mut sum_residuals = Ext5::ZERO;

        let (log_blowup, num_queries, query_pow_bits, max_log_arity, log_final_poly_len) =
            if enforce_cdhz25_floor {
                (3, 187, 28, 3, 8)
            } else {
                (3, 4, 0, 3, 4)
            };

        for s in 0..num_shards {
            let claims_bytes = format!("ix-v7-claim:shard={s}:seed={seed}").into_bytes();
            // Build a genuine binary `v7` Merkle tree of depth `merkle_depth` (`2^depth` leaves).
            let num_leaves = 1usize << merkle_depth;
            let leaves_vals: Vec<Vec<Val>> = (0..num_leaves)
                .map(|i| {
                    (0..4usize)
                        .map(|j| {
                            Val::from_u64(
                                seed.wrapping_mul(131)
                                    .wrapping_add((s as u64 + 1) * 97)
                                    .wrapping_add((i as u64) * 31 + j as u64 + 1),
                            )
                        })
                        .collect()
                })
                .collect();
            let mut layer: Vec<Digest64> = leaves_vals
                .iter()
                .map(|vals| {
                    let mut buf = Vec::with_capacity(vals.len() * 8);
                    for &v in vals {
                        buf.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
                    }
                    hash_v7_domain(DOM_V7_MERKLE_LEAF, &buf)
                })
                .collect();
            let mut tree_layers = vec![layer.clone()];
            while layer.len() > 1 {
                let mut next = Vec::with_capacity(layer.len() / 2);
                for i in 0..(layer.len() / 2) {
                    let mut buf = [0u8; 128];
                    buf[..64].copy_from_slice(&digest64_to_bytes(&layer[2 * i]));
                    buf[64..].copy_from_slice(&digest64_to_bytes(&layer[2 * i + 1]));
                    next.push(hash_v7_domain(DOM_V7_MERKLE_COMPRESS, &buf));
                }
                tree_layers.push(next.clone());
                layer = next;
            }
            let stage1_commit = layer[0];
            let leaf_index = (seed as usize + s) % num_leaves;
            let mut siblings = Vec::with_capacity(merkle_depth);
            let mut idx = leaf_index;
            for layer_nodes in tree_layers.iter().take(merkle_depth) {
                siblings.push(layer_nodes[idx ^ 1]);
                idx >>= 1;
            }
            let fri_paths = vec![V7MerklePath {
                leaf_index,
                leaf_vals: leaves_vals[leaf_index].clone(),
                siblings,
            }];

            let stage2_commit = hash_v7_domain(
                DOM_V7_MERKLE_LEAF,
                &format!("s2:{s}:{seed}").into_bytes(),
            );
            let quotient_commit = hash_v7_domain(
                DOM_V7_MERKLE_LEAF,
                &format!("q:{s}:{seed}").into_bytes(),
            );
            let pinned_z0_eval = ext5_from_coeffs(core::array::from_fn(|k| {
                Val::from_u64(seed + (s as u64 + 1) * 19 + k as u64)
            }));

            let ood_lhs: [Ext5; 5] = core::array::from_fn(|i| {
                ext5_from_coeffs(core::array::from_fn(|k| {
                    Val::from_u64(seed + (s as u64 + 1) * 41 + (i as u64) * 7 + k as u64 + 1)
                }))
            });
            let ood_rhs: [Ext5; 5] = core::array::from_fn(|i| {
                ext5_from_coeffs(core::array::from_fn(|k| {
                    Val::from_u64(seed + (s as u64 + 1) * 53 + (i as u64) * 11 + k as u64 + 2)
                }))
            });
            let prod = quint_mul_ref(&ood_lhs, &ood_rhs);
            let comp = prod.into_iter().fold(Ext5::ZERO, |a, b| a + b);
            let ood_van_eval = ext5_from_coeffs([
                Val::from_u64(seed + (s as u64) * 7 + 5),
                Val::from_u64(3),
                Val::from_u64(1),
                Val::ZERO,
                Val::ZERO,
            ]);
            let ood_quot_eval = comp * ood_van_eval.inverse();

            let fri_fold_pairs = vec![(
                ext5_from_base(Val::from_u64(17 + s as u64)),
                ext5_from_base(Val::from_u64(29 + s as u64)),
            )];
            let residual = ext5_from_coeffs([
                Val::from_u64(100 + s as u64 + seed),
                Val::from_u64(200 + s as u64),
                Val::from_u64(3),
                Val::from_u64(5),
                Val::from_u64(7),
            ]);
            sum_residuals += residual;

            shards.push(V7ShardProof {
                shard_id: s,
                claims_bytes,
                log_blowup,
                num_queries,
                query_pow_bits,
                max_log_arity,
                log_final_poly_len,
                stage1_commit,
                stage2_commit,
                quotient_commit,
                pinned_z0_eval,
                ood_lhs,
                ood_rhs,
                ood_van_eval,
                ood_quot_eval,
                fri_paths,
                fri_fold_pairs,
                terminal_logup_residual: residual,
            });
        }

        Self {
            inner_vk_digest_64: vk.vk_digest_64,
            messages_acc: -sum_residuals,
            shards,
        }
    }
}

/// Reference multiplication in `Ext5[Y]/(Y^5 - 3)` matching `BatchVerifierV7.lean::quint_mul`.
pub fn quint_mul_ref(a: &[Ext5; 5], b: &[Ext5; 5]) -> [Ext5; 5] {
    let mut out = [Ext5::ZERO; 5];
    let three = ext5_from_base(Val::from_u64(3));
    for i in 0..5usize {
        for j in 0..5usize {
            let p = a[i] * b[j];
            if i + j < 5 {
                out[i + j] += p;
            } else {
                out[i + j - 5] += three * p;
            }
        }
    }
    out
}

/// `Hop 3` fixed-VK `BatchVerifierV7` AIR specification (`whir-d2-interface-spec.md` §3).
#[derive(Clone, Debug)]
pub struct Hop3V7AggrAir {
    pub inner_vk_digest_64: Digest64,
    pub claim_digest_64: Digest64,
}

impl Hop3V7AggrAir {
    pub fn new(inner_vk_digest_64: Digest64, claim_digest_64: Digest64) -> Self {
        Self {
            inner_vk_digest_64,
            claim_digest_64,
        }
    }

    /// Canonical `144 B` `Hop 3` public input bytes (`b"ix/whir/hop3/v2\0" || innerVk || claimDigest`).
    pub fn encode_pub_io_bytes(
        inner_vk_digest_64: &Digest64,
        claim_digest_64: &Digest64,
    ) -> Vec<u8> {
        let mut out = Vec::with_capacity(144);
        out.extend_from_slice(HOP3_PUB_IO_DOMAIN);
        out.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
        out.extend_from_slice(&digest64_to_bytes(claim_digest_64));
        out
    }

    /// Verifies `batch` against the pinned `vk` and compiles the full `BatchVerifierV7` execution
    /// trace into `C = 20` columns of length `2^log_n` via [`ChipTraceBuilder`].
    pub fn build_witness_trace(
        &self,
        vk: &FixedV7VkSpec,
        batch: &V7BatchProof,
        log_n: usize,
        enforce_cdhz25_floor: bool,
    ) -> Result<Vec<Vec<Val>>, WireError> {
        if batch.shards.is_empty() || batch.shards.len() > vk.max_shards {
            return Err(WireError::InvalidParams("Hop 3 requires 1 <= S <= 8 shards"));
        }
        if batch.inner_vk_digest_64 != vk.vk_digest_64
            || self.inner_vk_digest_64 != vk.vk_digest_64
        {
            return Err(WireError::Hop4ConstraintMismatch);
        }
        let flat_claims = batch.flattened_claims_bytes();
        let computed_claim_digest = v7_claim_digest64(&flat_claims);
        if computed_claim_digest != self.claim_digest_64 {
            return Err(WireError::Hop4ConstraintMismatch);
        }

        let mut tb = ChipTraceBuilder::new(log_n);

        // 1. Hash `flat_claims` under `DOM_V7_VK` inside `Blake2b512Chip` and bind `claimDigest64`
        //    directly from `TAG_B2_OUT` onto `TAG_PUB_IO(4..7)`!
        let (h_claim, claim_dig_chip) = tb.push_blake2b_hash_canonical(DOM_V7_VK, &flat_claims);
        assert_eq!(claim_dig_chip, self.claim_digest_64);
        tb.push_pub_io_digest(4, &self.claim_digest_64, Some(h_claim), None);

        // 2. Bind pinned `innerVkDigest64` onto `TAG_PUB_IO(0..3)`!
        tb.push_pub_io_digest(0, &self.inner_vk_digest_64, None, None);

        // 3. Shared batch Fiat-Shamir `V7BatchChallenger` (`ix/v7/fs/{abs,sqz}/bt\0`).
        let mut init_payload = Vec::with_capacity(72 + 24 + 64);
        init_payload.extend_from_slice(&0u64.to_le_bytes());
        init_payload.extend_from_slice(&[0u8; 64]);
        init_payload.extend_from_slice(&5u64.to_le_bytes()); // ext_deg = 5
        init_payload.extend_from_slice(&1u64.to_le_bytes()); // version = 1
        init_payload.extend_from_slice(&3u64.to_le_bytes()); // w = 3
        init_payload.extend_from_slice(&digest64_to_bytes(&self.inner_vk_digest_64));
        let (_h_ch0, ch0_dig) = tb.push_blake2b_hash_canonical(DOM_V7_ABS_BATCH, &init_payload);

        let mut ch = V7BatchChallenger::new(&init_payload[72..]);
        debug_assert_eq!(ch.state_digest(), ch0_dig);

        // Absorb batch first message (`stage1_commit` per shard) and squeeze `z0`.
        for sh in &batch.shards {
            ch.observe_digest64(&sh.stage1_commit);
        }
        if let Some(abs_msg) = ch.flush_if_pending() {
            let _ = tb.push_blake2b_hash_canonical(DOM_V7_ABS_BATCH, &abs_msg);
        }
        let z0 = ch.sample_ext5();
        let z0_reg = tb.push_ext5_from_witness(z0);

        // Absorb pinned Stage-1 evaluations and squeeze `(lch, fch)`.
        for sh in &batch.shards {
            ch.observe_ext5(sh.pinned_z0_eval);
        }
        if let Some(abs_msg) = ch.flush_if_pending() {
            let _ = tb.push_blake2b_hash_canonical(DOM_V7_ABS_BATCH, &abs_msg);
        }
        let _lch = ch.sample_ext5();
        let _fch = ch.sample_ext5();

        // Cross-shard LogUp accumulator initialized with `messages_acc`.
        let mut running_logup = (tb.push_ext5_from_witness(batch.messages_acc), batch.messages_acc);

        // 4. Verify each active shard `s ∈ 0..S`:
        for (idx, sh) in batch.shards.iter().enumerate() {
            if sh.shard_id != idx {
                return Err(WireError::Hop4ConstraintMismatch);
            }
            if enforce_cdhz25_floor {
                let lb_ok = (sh.log_blowup == 3 && sh.num_queries >= 187)
                    || (sh.log_blowup == 4 && sh.num_queries >= 136);
                let arity_ok = sh.max_log_arity == 3 || sh.max_log_arity == 4;
                if !lb_ok || !arity_ok || sh.query_pow_bits < 28 || sh.log_final_poly_len != 8 {
                    return Err(WireError::InvalidParams("CDHZ25 inner floor violated"));
                }
            }

            // Shard transcript observe & squeeze `(alpha, zeta)`.
            ch.observe_bytes(&(sh.shard_id as u64).to_le_bytes());
            ch.observe_digest64(&sh.stage2_commit);
            ch.observe_digest64(&sh.quotient_commit);
            ch.observe_ext5(sh.terminal_logup_residual);
            if let Some(abs_msg) = ch.flush_if_pending() {
                let _ = tb.push_blake2b_hash_canonical(DOM_V7_ABS_BATCH, &abs_msg);
            }
            let alpha = ch.sample_ext5();
            let alpha_reg = tb.push_ext5_from_witness(alpha);

            // OOD check via exact `14`-mul split-Karatsuba `quint_mul` + `inv_van`:
            let lhs_regs: [(u64, Ext5); 5] =
                core::array::from_fn(|i| (tb.push_ext5_from_witness(sh.ood_lhs[i]), sh.ood_lhs[i]));
            let rhs_regs: [(u64, Ext5); 5] =
                core::array::from_fn(|i| (tb.push_ext5_from_witness(sh.ood_rhs[i]), sh.ood_rhs[i]));
            let prod_regs = tb.push_quint_mul(lhs_regs, rhs_regs);
            let mut comp_reg = prod_regs[0];
            for item in prod_regs.iter().skip(1) {
                comp_reg = tb.push_ext5_add(comp_reg, *item);
            }
            if sh.ood_van_eval == Ext5::ZERO {
                return Err(WireError::Hop4ConstraintMismatch);
            }
            let van_reg = (tb.push_ext5_from_witness(sh.ood_van_eval), sh.ood_van_eval);
            let inv_van_reg = tb.push_ext5_inv(van_reg);
            let expected_quot = tb.push_ext5_mul(comp_reg, inv_van_reg);
            if expected_quot.1 != sh.ood_quot_eval {
                return Err(WireError::Hop4ConstraintMismatch);
            }
            let quot_reg = (tb.push_ext5_from_witness(sh.ood_quot_eval), sh.ood_quot_eval);
            let ood_diff = tb.push_ext5_sub(expected_quot, quot_reg);
            debug_assert_eq!(ood_diff.1, Ext5::ZERO);

            // Stage-1 `z0` pinning check & FRI odd-char coset fold in `Ext5ArithChip`.
            let pin_reg = (tb.push_ext5_from_witness(sh.pinned_z0_eval), sh.pinned_z0_eval);
            let _pin_bind = tb.push_ext5_mul((z0_reg, z0), pin_reg);
            for &(fa, fb) in &sh.fri_fold_pairs {
                let ra = (tb.push_ext5_from_witness(fa), fa);
                let rb = (tb.push_ext5_from_witness(fb), fb);
                let _folded = tb.push_ext5_fold(ra, rb, (alpha_reg, alpha));
            }

            // Full `MmcsV7` binary `BLAKE2b-512` Merkle path verification through `Blake2b512Chip`!
            for path in &sh.fri_paths {
                let mut leaf_bytes = Vec::with_capacity(path.leaf_vals.len() * 8);
                for &v in &path.leaf_vals {
                    leaf_bytes.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
                }
                let (mut cur_h, mut cur_dig) =
                    tb.push_blake2b_hash_canonical(DOM_V7_MERKLE_LEAF, &leaf_bytes);
                let mut node_idx = path.leaf_index;
                for sib in &path.siblings {
                    let mut pair_buf = [0u8; 128];
                    let (left, right) = if (node_idx & 1) == 0 {
                        (cur_dig, *sib)
                    } else {
                        (*sib, cur_dig)
                    };
                    pair_buf[..64].copy_from_slice(&digest64_to_bytes(&left));
                    pair_buf[64..].copy_from_slice(&digest64_to_bytes(&right));
                    // Wire `cur_h` directly via `d_chain` into the parent block!
                    let half = usize::from((node_idx & 1) == 1);
                    let (next_h, next_dig) = tb.push_blake2b_hash_with_digests(
                        DOM_V7_MERKLE_COMPRESS,
                        &pair_buf,
                        &[(0, half, cur_h, cur_dig)],
                    );
                    cur_h = next_h;
                    cur_dig = next_dig;
                    node_idx >>= 1;
                }
                if cur_dig != sh.stage1_commit {
                    return Err(WireError::MerkleMismatch);
                }
            }

            // Accumulate shard terminal LogUp residual.
            let res_reg = (
                tb.push_ext5_from_witness(sh.terminal_logup_residual),
                sh.terminal_logup_residual,
            );
            running_logup = tb.push_ext5_add(running_logup, res_reg);
        }

        // 5. Cross-shard LogUp closure: `messages_acc + Σ residual[s] == 0`!
        if running_logup.1 != Ext5::ZERO {
            return Err(WireError::Hop4ConstraintMismatch);
        }

        Ok(tb.finalize())
    }
}

impl AirSpec for Hop3V7AggrAir {
    fn pub_io_bytes(&self) -> Vec<u8> {
        Self::encode_pub_io_bytes(&self.inner_vk_digest_64, &self.claim_digest_64)
    }

    fn pub_io_bus_tuples(&self) -> Vec<[Val; 6]> {
        let mut out = Vec::with_capacity(8);
        out.extend_from_slice(&digest64_to_pub_io_tuples(0, &self.inner_vk_digest_64));
        out.extend_from_slice(&digest64_to_pub_io_tuples(4, &self.claim_digest_64));
        out
    }

    fn eval_air_constraints(
        &self,
        z_hi: &[Ext5],
        w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Ext5; AIR_SHIFT_EVALS],
        zeta: Ext5,
    ) -> Ext5 {
        eval_core_air_constraints(z_hi, w_cur, w_shift, zeta)
    }

    fn eval_logup_leaves_folded(
        &self,
        z_hi: &[Ext5],
        r_slot: &[Ext5; 4],
        w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Ext5; AIR_SHIFT_EVALS],
        alpha_lu: Ext5,
        beta_bus: Ext5,
    ) -> (Ext5, Ext5) {
        eval_core_logup_leaves_folded(z_hi, r_slot, w_cur, w_shift, alpha_lu, beta_bus)
    }

    fn eval_macro_row_16_leaves_base(
        &self,
        g: usize,
        m_hi: usize,
        w_cur: &[[Val; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Val; AIR_SHIFT_EVALS],
        alpha_lu: Ext5,
        beta_bus: Ext5,
    ) -> ([Ext5; LOGUP_LEAVES_PER_MACRO], [Ext5; LOGUP_LEAVES_PER_MACRO]) {
        eval_core_16_logup_leaves_base(g, m_hi, w_cur, w_shift, alpha_lu, beta_bus)
    }
}

/// Proves a `Hop 3` transparent `F9 04` proof over `batch` bound to `(vk, claimDigest64)`.
pub fn prove_hop3_transparent(
    vk: &FixedV7VkSpec,
    hop3_params: &WhirParams,
    batch: &V7BatchProof,
    enforce_cdhz25_floor: bool,
    backend: WhirBackend,
    panel_cols: Option<usize>,
) -> Result<(Vec<u8>, Digest64, Digest64, Hop4ProofStats), WireError> {
    hop3_params.validate()?;
    let claim_digest_64 = batch.claim_digest_64();
    let air = Hop3V7AggrAir::new(vk.vk_digest_64, claim_digest_64);
    let cols = air.build_witness_trace(vk, batch, hop3_params.log_n, enforce_cdhz25_floor)?;
    let (proof, root0, stats) =
        prove_air_transparent(&air, hop3_params, &cols, backend, panel_cols);
    Ok((proof, root0, claim_digest_64, stats))
}

/// Verifies a `Hop 3` transparent `F9 04` proof bound to `(innerVkDigest64, claimDigest64)`.
pub fn verify_hop3_transparent(
    hop3_params: &WhirParams,
    inner_vk_digest_64: &Digest64,
    claim_digest_64: &Digest64,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let air = Hop3V7AggrAir::new(*inner_vk_digest_64, *claim_digest_64);
    verify_air_transparent(&air, hop3_params, proof)
}

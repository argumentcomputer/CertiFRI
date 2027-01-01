//! Canonical Protocol `v7` (`F9 00`) dense layout-8 verifying-key codec, bincode
//! `PinnedBatchProof` decoder, `V7BatchChallenger`, multi-arity `Tensor` FRI schedule,
//! and multi-height pruned `BLAKE2b-512` MMCS tracer (`v7InputMmcs` / `v7FriMmcs`).
//!
//! Matches `multi-stark` (`GoldilocksV7Config`), `Cryptix.CertiFRI.Stark.Pinned`,
//! `Cryptix.CertiFRI.MultiArity`, `Cryptix.CertiFRI.P3.Pruned`, and
//! `MultiStark.V7.PureVerifierV7` **100% byte-for-byte**.

use std::collections::BTreeMap;

use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64};
use p3_util::reverse_bits_len;

use crate::field_ext5::{
    Digest64, Ext5, GOLDILOCKS_GENERATOR, GOLDILOCKS_ORDER, Val, bytes_to_digest64,
    digest64_to_bytes, ext5_from_base, ext5_from_coeffs, ext5_to_le_bytes, horner_eval,
    two_adic_root, val_from_le_bytes,
};
use crate::gadgets::{
    DOM_V7_ABS_BATCH, DOM_V7_CLAIM, DOM_V7_MERKLE_COMPRESS, DOM_V7_MERKLE_LEAF, DOM_V7_SQZ_BATCH,
    DOM_V7_VK, DOM_V7_VK_AUTH, blake2b_domain_personal,
};
use crate::wire::WireError;

/// Exact number of public inputs in Protocol `v7` (`4 * 5 = 20` for `GoldilocksExt5`).
pub const V7_NUM_PUBLICS: usize = 20;
/// Maximum lookups per LogUp group in `multi-stark`.
pub const V7_MAX_LOOKUP_GROUP: usize = 8;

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

/// Compresses two 64-byte digests under `DOM_V7_MERKLE_COMPRESS`.
#[inline]
pub fn compress_v7_pair(left: &Digest64, right: &Digest64) -> Digest64 {
    let mut buf = [0u8; 128];
    buf[..64].copy_from_slice(&digest64_to_bytes(left));
    buf[64..].copy_from_slice(&digest64_to_bytes(right));
    hash_v7_domain(DOM_V7_MERKLE_COMPRESS, &buf)
}

/// Encodes `claims` into canonical framed little-endian bytes (byte-identical to canonical
/// bincode `Vec<Vec<Val>>` and `Cryptix.CertiFRI.P3.Wire.encodeClaims`):
/// `u64le(claims.len()) || concat_{row in claims} (u64le(row.len()) || concat_{v in row} u64le(v))`.
pub fn encode_v7_claims_bytes(claims: &[Vec<Val>]) -> Vec<u8> {
    let total_vals: usize = claims.iter().map(Vec::len).sum();
    let mut out = Vec::with_capacity(8 * (1 + claims.len() + total_vals));
    out.extend_from_slice(&(claims.len() as u64).to_le_bytes());
    for row in claims {
        out.extend_from_slice(&(row.len() as u64).to_le_bytes());
        for &v in row {
            out.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
        }
    }
    out
}

/// Computes canonical framed `v7ClaimDigest64 = DOM_V7_CLAIM.hash(encode_v7_claims_bytes(claims))`
/// under RFC 7693 `personal = b"ix/v7/claim/dig\0"`, matching
/// `Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64` and `MultiStark.V7.PureVerifierV7.v7ClaimDigest64`.
pub fn v7_claim_digest_64_from_claims(claims: &[Vec<Val>]) -> Digest64 {
    hash_v7_domain(DOM_V7_CLAIM, &encode_v7_claims_bytes(claims))
}

/// Computes canonical framed `v7ClaimDigest64` for a single claim row `row`:
/// `u64le(1) || u64le(row.len()) || concat_{v in row} u64le(v)` under `DOM_V7_CLAIM`.
pub fn v7_claim_digest_64_from_row(row: &[Val]) -> Digest64 {
    let mut out = Vec::with_capacity(8 * (2 + row.len()));
    out.extend_from_slice(&1u64.to_le_bytes());
    out.extend_from_slice(&(row.len() as u64).to_le_bytes());
    for &v in row {
        out.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
    }
    hash_v7_domain(DOM_V7_CLAIM, &out)
}

/// Constraint-graph node in a Protocol `v7` `System` (`PureVerifierV7.lean` / `multi-stark`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum V7Node {
    Const(Val),
    Var { source: u8, next: bool, col: u16 }, // source: 0=prep, 1=main, 2=stage2
    Public(u8),
    IsFirstRow,
    IsLastRow,
    IsTransition,
    Add(u16, u16),
    Sub(u16, u16),
    Mul(u16, u16),
    Neg(u16),
}

/// One lookup entry in a Protocol `v7` circuit graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct V7Lookup {
    pub multiplicity: u16,
    pub args: Vec<u16>,
}

/// One circuit record in a Protocol `v7` layout-8 verifying key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct V7KeyCircuit {
    pub main_width: usize,
    pub preprocessed_width: usize,
    pub preprocessed_height: usize,
    pub max_constraint_degree: usize,
    pub lookup_group_size: usize,
    pub lookup_prefix_len: usize,
    pub nodes: Vec<V7Node>,
    pub zeros: Vec<u16>,
    pub lookups: Vec<V7Lookup>,
}

impl V7KeyCircuit {
    #[inline]
    pub fn lookup_groups(&self) -> usize {
        let g = self.lookup_group_size.max(1);
        self.lookups.len().div_ceil(g).max(1)
    }

    #[inline]
    pub fn stage2_width(&self) -> usize {
        self.lookup_groups() * 5
    }

    #[inline]
    pub fn constraint_count(&self) -> usize {
        self.zeros.len() + self.stage2_width()
    }

    #[inline]
    pub fn quotient_degree(&self) -> usize {
        let d = self.max_constraint_degree;
        if d <= 2 {
            1
        } else {
            (d - 1).next_power_of_two()
        }
    }
}

/// Protocol `v7` commitment + FRI parameters.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct V7FriParams {
    pub log_blowup: usize,
    pub cap_height: usize,
    pub log_final_poly_len: usize,
    pub max_log_arity: usize,
    pub num_queries: usize,
    pub commit_pow_bits: usize,
    pub query_pow_bits: usize,
    pub stage_1_pinning: bool,
}

impl V7FriParams {
    #[inline]
    pub fn log_final_height(&self) -> usize {
        self.log_final_poly_len + self.log_blowup
    }

    #[inline]
    pub fn final_poly_len(&self) -> usize {
        1usize << self.log_final_poly_len
    }

    /// Strict contractive `CDHZ25` 128-bit PQ floor matching `PureVerifierV7.meetsCdhz25FloorFri`.
    #[inline]
    pub fn meets_cdhz25_floor(&self) -> bool {
        self.cap_height == 0
            && self.commit_pow_bits == 0
            && self.query_pow_bits == 28
            && self.log_final_poly_len == 8
            && ((self.log_blowup == 3
                && (self.max_log_arity == 3 || self.max_log_arity == 4)
                && self.num_queries >= 187)
                || (self.log_blowup == 4
                    && (self.max_log_arity == 3 || self.max_log_arity == 4)
                    && self.num_queries >= 142)
                || (self.log_blowup == 4
                    && self.max_log_arity == 3
                    && self.num_queries == 136))
    }

    /// Transparent profile limits from `PureVerifierV7.v7MaxLogDegree` and
    /// `stark_key::security::v7_max_log_degree(log_blowup, false)`.
    /// Small CPU tests use non-production parameters, including log_blowup 3.
    fn production_degree_cap(&self) -> Option<usize> {
        if !self.meets_cdhz25_floor() {
            return None;
        }
        match self.log_blowup {
            3 => Some(25),
            4 => Some(23),
            _ => None,
        }
    }

    /// Exact 89-byte `GoldilocksV7Config` challenger seed matching `SystemDeserializeV7.lean` & `PureVerifierV7.lean`.
    pub fn challenger_seed(&self) -> [u8; 89] {
        let mut out = [0u8; 89];
        let mut pos = 0usize;
        let mut push = |s: &[u8]| {
            out[pos..pos + s.len()].copy_from_slice(s);
            pos += s.len();
        };
        push(b"multi-stark/v7"); // 14
        push(&[1u8]); // FriBatching::Tensor = 1
        push(&5u64.to_le_bytes()); // ext_deg = 5
        push(&[1u8]); // Binomial = 1
        push(&3u64.to_le_bytes()); // w = 3
        push(&[u8::from(self.stage_1_pinning)]);
        push(&(self.log_blowup as u64).to_le_bytes());
        push(&(self.cap_height as u64).to_le_bytes());
        push(&(self.log_final_poly_len as u64).to_le_bytes());
        push(&(self.max_log_arity as u64).to_le_bytes());
        push(&(self.num_queries as u64).to_le_bytes());
        push(&(self.commit_pow_bits as u64).to_le_bytes());
        push(&(self.query_pow_bits as u64).to_le_bytes());
        debug_assert_eq!(pos, 89);
        out
    }
}

/// Validated Protocol `v7` verifying key (layout-8).
#[derive(Clone, Debug)]
pub struct DecodedV7System {
    pub params: V7FriParams,
    pub vk_digest_64: Digest64,
    pub circuits: Vec<V7KeyCircuit>,
    pub user_max_degrees: Vec<usize>,
    pub preprocessed_commit: Option<Digest64>,
    pub preprocessed_indices: Vec<Option<usize>>,
}

impl DecodedV7System {
    #[inline]
    pub fn max_log_degree(&self) -> usize {
        self.params
            .production_degree_cap()
            .unwrap_or_else(|| 32usize.saturating_sub(self.params.log_blowup))
    }

    #[inline]
    pub fn pinned_fixed_width(&self, ci: usize) -> usize {
        if self.preprocessed_indices[ci].is_some() {
            self.circuits[ci].preprocessed_width
        } else {
            0
        }
    }

    #[inline]
    pub fn pinned_width(&self, ci: usize) -> usize {
        self.pinned_fixed_width(ci) + self.circuits[ci].main_width
    }

    /// Full `Hop 3` authenticated verifying-key digest under dedicated domain
    /// `DOM_V7_VK_AUTH` (`"ix/v7/vk/auth\0\0\0"`), binding `vk_digest_64` together
    /// with ALL FRI params, `stage_1_pinning`, `cap_height`, per-circuit
    /// `(preprocessed_height, preprocessed_index, V7_NUM_PUBLICS)`, `has_prep`,
    /// and `preprocessed_commit` (zero unbound VK witness bytes!).
    #[inline]
    pub fn vk_auth_digest_64(&self) -> Digest64 {
        compute_v7_vk_auth_digest_64(self)
    }
}

/// Validates one circuit's structural bounds and recomputes `user_max_degree`, matching
/// `PureVerifierV7.lean::validateV7Circuit`.
pub fn validate_v7_circuit(log_blowup: usize, c: &V7KeyCircuit) -> Result<usize, WireError> {
    let err = || WireError::InvalidEnvelope("invalid Protocol v7 circuit");
    if c.main_width == 0 {
        return Err(err());
    }
    if c.preprocessed_height == 0 {
        if c.preprocessed_width != 0 {
            return Err(err());
        }
    } else if !c.preprocessed_height.is_power_of_two() || c.preprocessed_width == 0 {
        return Err(err());
    }
    if !(1..=V7_MAX_LOOKUP_GROUP).contains(&c.lookup_group_size) {
        return Err(err());
    }
    if c.lookup_prefix_len > c.nodes.len() {
        return Err(err());
    }
    let s2w = c.stage2_width();
    let mut degs: Vec<usize> = Vec::with_capacity(c.nodes.len());
    for (idx, &nd) in c.nodes.iter().enumerate() {
        let in_pref = idx < c.lookup_prefix_len;
        let d = match nd {
            V7Node::Const(_) => 0usize,
            V7Node::Var { source, col, .. } => {
                let col_u = col as usize;
                match source {
                    0 => {
                        if col_u >= c.preprocessed_width {
                            return Err(err());
                        }
                    }
                    1 => {
                        if col_u >= c.main_width {
                            return Err(err());
                        }
                    }
                    2 => {
                        if in_pref || col_u >= s2w {
                            return Err(err());
                        }
                    }
                    _ => return Err(err()),
                }
                1
            }
            V7Node::Public(i) => {
                if in_pref || (i as usize) >= V7_NUM_PUBLICS {
                    return Err(err());
                }
                0
            }
            V7Node::IsFirstRow | V7Node::IsLastRow => {
                if in_pref {
                    return Err(err());
                }
                1
            }
            V7Node::IsTransition => {
                if in_pref {
                    return Err(err());
                }
                0
            }
            V7Node::Add(a, b) | V7Node::Sub(a, b) => {
                let (au, bu) = (a as usize, b as usize);
                if au >= idx || bu >= idx {
                    return Err(err());
                }
                degs[au].max(degs[bu])
            }
            V7Node::Mul(a, b) => {
                let (au, bu) = (a as usize, b as usize);
                if au >= idx || bu >= idx {
                    return Err(err());
                }
                degs[au].checked_add(degs[bu]).ok_or_else(err)?
            }
            V7Node::Neg(a) => {
                let au = a as usize;
                if au >= idx {
                    return Err(err());
                }
                degs[au]
            }
        };
        degs.push(d);
    }
    let mut user_max = 0usize;
    for &z in &c.zeros {
        let zu = z as usize;
        if zu >= c.nodes.len() {
            return Err(err());
        }
        user_max = user_max.max(degs[zu]);
    }
    for lk in &c.lookups {
        if (lk.multiplicity as usize) >= c.lookup_prefix_len {
            return Err(err());
        }
        for &a in &lk.args {
            if (a as usize) >= c.lookup_prefix_len {
                return Err(err());
            }
        }
    }
    // Derive lookup degree across groups:
    let mut lkp_max = 1usize;
    let gsize = c.lookup_group_size.max(1);
    for chunk in c.lookups.chunks(gsize) {
        let mds: Vec<usize> = chunk
            .iter()
            .map(|lk| {
                lk.args
                    .iter()
                    .map(|&a| degs[a as usize])
                    .max()
                    .unwrap_or(0)
            })
            .collect();
        let total: usize = mds.iter().sum();
        lkp_max = lkp_max.max(total + 1);
        for (lk, &md_l) in chunk.iter().zip(&mds) {
            lkp_max = lkp_max.max(degs[lk.multiplicity as usize] + (total - md_l));
        }
    }
    if user_max.max(lkp_max) != c.max_constraint_degree {
        return Err(err());
    }
    if c.quotient_degree() > (1usize << log_blowup) {
        return Err(err());
    }
    Ok(user_max)
}

/// Computes exact `v7VkDigestPreimage` bytes matching `multi-stark::system::compute_vk_digest_v7`
/// and `PureVerifierV7.lean::v7VkDigestPreimage`.
pub fn v7_vk_digest_preimage(circuits: &[V7KeyCircuit], user_max: &[usize]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&5u64.to_le_bytes());
    out.push(1u8);
    out.extend_from_slice(&3u64.to_le_bytes());
    out.extend_from_slice(&(circuits.len() as u64).to_le_bytes());
    for (c, &um) in circuits.iter().zip(user_max.iter()) {
        out.extend_from_slice(&(c.main_width as u64).to_le_bytes());
        out.extend_from_slice(&(c.preprocessed_width as u64).to_le_bytes());
        out.extend_from_slice(&(c.preprocessed_height as u64).to_le_bytes());
        out.extend_from_slice(&(c.lookups.len() as u64).to_le_bytes());
        out.extend_from_slice(&(c.stage2_width() as u64).to_le_bytes());
        out.extend_from_slice(&(V7_NUM_PUBLICS as u64).to_le_bytes());
        out.extend_from_slice(&(c.lookup_group_size as u64).to_le_bytes());
        out.extend_from_slice(&(c.constraint_count() as u64).to_le_bytes());
        out.extend_from_slice(&(c.max_constraint_degree as u64).to_le_bytes());
        out.extend_from_slice(&(c.lookup_prefix_len as u64).to_le_bytes());
        out.extend_from_slice(&(um as u32).to_le_bytes());
        out.extend_from_slice(&(c.nodes.len() as u64).to_le_bytes());
        for &nd in &c.nodes {
            match nd {
                V7Node::Const(v) => {
                    out.push(0);
                    out.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
                }
                V7Node::Var { source, next, col } => {
                    out.push(1);
                    out.push(source);
                    out.push(u8::from(next));
                    out.extend_from_slice(&(col as u32).to_le_bytes());
                }
                V7Node::Public(i) => {
                    out.push(2);
                    out.extend_from_slice(&(i as u32).to_le_bytes());
                }
                V7Node::IsFirstRow => out.push(3),
                V7Node::IsLastRow => out.push(4),
                V7Node::IsTransition => out.push(5),
                V7Node::Add(a, b) => {
                    out.push(6);
                    out.extend_from_slice(&(a as u32).to_le_bytes());
                    out.extend_from_slice(&(b as u32).to_le_bytes());
                }
                V7Node::Sub(a, b) => {
                    out.push(7);
                    out.extend_from_slice(&(a as u32).to_le_bytes());
                    out.extend_from_slice(&(b as u32).to_le_bytes());
                }
                V7Node::Mul(a, b) => {
                    out.push(8);
                    out.extend_from_slice(&(a as u32).to_le_bytes());
                    out.extend_from_slice(&(b as u32).to_le_bytes());
                }
                V7Node::Neg(a) => {
                    out.push(9);
                    out.extend_from_slice(&(a as u32).to_le_bytes());
                }
            }
        }
        out.extend_from_slice(&(c.zeros.len() as u64).to_le_bytes());
        for &z in &c.zeros {
            out.extend_from_slice(&(z as u32).to_le_bytes());
        }
        out.extend_from_slice(&(c.lookups.len() as u64).to_le_bytes());
        for lk in &c.lookups {
            out.extend_from_slice(&(lk.multiplicity as u32).to_le_bytes());
            out.extend_from_slice(&(lk.args.len() as u64).to_le_bytes());
            for &a in &lk.args {
                out.extend_from_slice(&(a as u32).to_le_bytes());
            }
        }
    }
    out
}

/// Computes canonical `vkDigest64` under `DOM_V7_VK`.
pub fn compute_v7_vk_digest_64(circuits: &[V7KeyCircuit], user_max: &[usize]) -> Digest64 {
    hash_v7_domain(DOM_V7_VK, &v7_vk_digest_preimage(circuits, user_max))
}

/// Computes the exact `Hop 3` authenticated verifying-key preimage matching
/// `Cryptix.CertiWHIR.Hop3Air.v7VkAuthPreimage` and `emit_phase1_system_vk` byte-for-byte:
/// `vk_digest_64 (64 B) || u8(stage_1_pinning) || u64(cap_height) || u64(lb, lfp, mla, nq, cpow, qpow)
///  || u64(n_circ) || [u64(prep_h) || u64(prep_idx_or_0xFFFF) || u64(20)]_{ci=0..n_circ}
///  || u8(has_prep) || [prep_commit (64 B)]`.
pub fn v7_vk_auth_preimage(sys: &DecodedV7System) -> Vec<u8> {
    assert!(
        sys.params.stage_1_pinning && sys.params.cap_height == 0,
        "v7_vk_auth_preimage requires stage_1_pinning == true and cap_height == 0"
    );
    let mut out = Vec::with_capacity(192 + sys.circuits.len() * 24);
    out.extend_from_slice(&digest64_to_bytes(&sys.vk_digest_64));
    out.push(1u8);
    for v in [
        0usize,
        sys.params.log_blowup,
        sys.params.log_final_poly_len,
        sys.params.max_log_arity,
        sys.params.num_queries,
        sys.params.commit_pow_bits,
        sys.params.query_pow_bits,
        sys.circuits.len(),
    ] {
        out.extend_from_slice(&(v as u64).to_le_bytes());
    }
    for (ci, c) in sys.circuits.iter().enumerate() {
        out.extend_from_slice(&(c.preprocessed_height as u64).to_le_bytes());
        let prep_idx = sys.preprocessed_indices[ci].map_or(0xFFFFu64, |idx| idx as u64);
        out.extend_from_slice(&prep_idx.to_le_bytes());
        out.extend_from_slice(&(V7_NUM_PUBLICS as u64).to_le_bytes());
    }
    match &sys.preprocessed_commit {
        None => out.push(0u8),
        Some(pc) => {
            out.push(1u8);
            out.extend_from_slice(&digest64_to_bytes(pc));
        }
    }
    out
}

/// Computes the exact `Hop 3` authenticated verifying-key digest under dedicated
/// domain `DOM_V7_VK_AUTH` (`"ix/v7/vk/auth\0\0\0"`).
pub fn compute_v7_vk_auth_digest_64(sys: &DecodedV7System) -> Digest64 {
    hash_v7_domain(DOM_V7_VK_AUTH, &v7_vk_auth_preimage(sys))
}

/// Enforces `Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk`: every shard activates
/// every circuit with a preprocessed trace (`preprocessed_indices[ci].is_some()` or
/// `preprocessed_height != 0`).
pub fn check_v7_fixed_active_ok(
    sys: &DecodedV7System,
    pb_proof: &V7PinnedBatchProof,
) -> bool {
    pb_proof.headers.iter().all(|h| {
        sys.circuits.iter().enumerate().all(|(ci, c)| {
            h.active.get(ci).copied().unwrap_or(false)
                || (sys.preprocessed_indices[ci].is_none() && c.preprocessed_height == 0)
        })
    })
}

/// Encodes a Protocol `v7` verifying key in canonical dense layout-8 wire format matching
/// `PureVerifierV7.lean::decodeV7Key`.
pub fn encode_v7_key_bytes(sys: &DecodedV7System) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&8u16.to_le_bytes()); // layout version 8
    out.extend_from_slice(&5u16.to_le_bytes()); // extDeg = 5
    out.extend_from_slice(&1u16.to_le_bytes()); // FriBatching::Tensor = 1
    out.extend_from_slice(&digest64_to_bytes(&sys.vk_digest_64));
    out.extend_from_slice(&(sys.params.log_blowup as u16).to_le_bytes());
    out.extend_from_slice(&(sys.params.cap_height as u16).to_le_bytes());
    out.extend_from_slice(&(sys.params.log_final_poly_len as u16).to_le_bytes());
    out.extend_from_slice(&(sys.params.max_log_arity as u16).to_le_bytes());
    out.extend_from_slice(&(sys.params.num_queries as u16).to_le_bytes());
    out.extend_from_slice(&(sys.params.commit_pow_bits as u16).to_le_bytes());
    out.extend_from_slice(&(sys.params.query_pow_bits as u16).to_le_bytes());
    out.extend_from_slice(&(u16::from(sys.params.stage_1_pinning)).to_le_bytes());
    out.extend_from_slice(&(sys.circuits.len() as u16).to_le_bytes());
    for c in &sys.circuits {
        out.extend_from_slice(&(c.main_width as u16).to_le_bytes());
        out.extend_from_slice(&(c.preprocessed_width as u16).to_le_bytes());
        out.extend_from_slice(&(c.preprocessed_height as u32).to_le_bytes());
        out.extend_from_slice(&(c.max_constraint_degree as u16).to_le_bytes());
        out.push(c.lookup_group_size as u8);
        out.extend_from_slice(&(c.nodes.len() as u16).to_le_bytes());
        out.extend_from_slice(&(c.lookup_prefix_len as u16).to_le_bytes());
        for &nd in &c.nodes {
            match nd {
                V7Node::Const(v) => {
                    let u = v.as_canonical_u64();
                    if u < 65536 {
                        out.push(0);
                        out.extend_from_slice(&(u as u16).to_le_bytes());
                    } else {
                        out.push(1);
                        out.extend_from_slice(&u.to_le_bytes());
                    }
                }
                V7Node::Public(i) => {
                    out.push(2);
                    out.push(i);
                }
                V7Node::IsFirstRow => out.push(3),
                V7Node::IsLastRow => out.push(4),
                V7Node::IsTransition => out.push(5),
                V7Node::Add(a, b) => {
                    out.push(6);
                    out.extend_from_slice(&a.to_le_bytes());
                    out.extend_from_slice(&b.to_le_bytes());
                }
                V7Node::Sub(a, b) => {
                    out.push(7);
                    out.extend_from_slice(&a.to_le_bytes());
                    out.extend_from_slice(&b.to_le_bytes());
                }
                V7Node::Mul(a, b) => {
                    out.push(8);
                    out.extend_from_slice(&a.to_le_bytes());
                    out.extend_from_slice(&b.to_le_bytes());
                }
                V7Node::Neg(a) => {
                    out.push(9);
                    out.extend_from_slice(&a.to_le_bytes());
                }
                V7Node::Var { source, next, col } => {
                    out.push(10 + 2 * source + u8::from(next));
                    out.extend_from_slice(&col.to_le_bytes());
                }
            }
        }
        out.extend_from_slice(&(c.zeros.len() as u16).to_le_bytes());
        for &z in &c.zeros {
            out.extend_from_slice(&z.to_le_bytes());
        }
        out.extend_from_slice(&(c.lookups.len() as u16).to_le_bytes());
        for lk in &c.lookups {
            out.extend_from_slice(&lk.multiplicity.to_le_bytes());
            out.extend_from_slice(&(lk.args.len() as u16).to_le_bytes());
            for &a in &lk.args {
                out.extend_from_slice(&a.to_le_bytes());
            }
        }
    }
    match &sys.preprocessed_commit {
        None => out.push(0),
        Some(d) => {
            out.push(1);
            out.extend_from_slice(&1u16.to_le_bytes());
            out.extend_from_slice(&digest64_to_bytes(d));
        }
    }
    for idx in &sys.preprocessed_indices {
        let raw = idx.map_or(0xFFFFu16, |v| v as u16);
        out.extend_from_slice(&raw.to_le_bytes());
    }
    out
}

/* ============================================================================
 * Byte Cursor & Decoders (`decode_v7_key_bytes` & `decode_v7_pinned_batch_proof`)
 * ============================================================================ */

struct Cursor<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        if self.pos.checked_add(n).is_none_or(|e| e > self.data.len()) {
            return Err(WireError::ProofExhausted);
        }
        let s = &self.data[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    fn u8(&mut self) -> Result<u8, WireError> {
        Ok(self.take(1)?[0])
    }

    fn bool_u8(&mut self) -> Result<bool, WireError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(WireError::InvalidEnvelope("invalid bool byte")),
        }
    }

    fn u16(&mut self) -> Result<u16, WireError> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().unwrap()))
    }

    fn u32(&mut self) -> Result<u32, WireError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn u64(&mut self) -> Result<u64, WireError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    fn val(&mut self) -> Result<Val, WireError> {
        let bytes: [u8; 8] = self.take(8)?.try_into().unwrap();
        val_from_le_bytes(&bytes)
    }

    fn ext5(&mut self) -> Result<Ext5, WireError> {
        let c0 = self.val()?;
        let c1 = self.val()?;
        let c2 = self.val()?;
        let c3 = self.val()?;
        let c4 = self.val()?;
        Ok(ext5_from_coeffs([c0, c1, c2, c3, c4]))
    }

    fn digest64(&mut self) -> Result<Digest64, WireError> {
        let b: [u8; 64] = self.take(64)?.try_into().unwrap();
        Ok(bytes_to_digest64(&b))
    }

    fn cap64_1(&mut self) -> Result<Digest64, WireError> {
        let n = self.u64()?;
        if n != 1 {
            return Err(WireError::InvalidEnvelope("expected cap_height=0 (1 root)"));
        }
        self.digest64()
    }

    fn vec_with<T, F>(&mut self, mut f: F) -> Result<Vec<T>, WireError>
    where
        F: FnMut(&mut Self) -> Result<T, WireError>,
    {
        let n = usize::try_from(self.u64()?).map_err(|_| WireError::ProofExhausted)?;
        let mut out = Vec::with_capacity(n.min(4096));
        for _ in 0..n {
            out.push(f(self)?);
        }
        Ok(out)
    }

    fn finish(self) -> Result<(), WireError> {
        if self.pos != self.data.len() {
            return Err(WireError::TrailingBytes(self.data.len() - self.pos));
        }
        Ok(())
    }
}

/// Decodes and validates a dense layout-8 Protocol `v7` verifying key, matching
/// `MultiStark.V7.PureVerifierV7.decodeV7Key` bit-for-bit!
pub fn decode_v7_key_bytes(
    bytes: &[u8],
    enforce_cdhz25_floor: bool,
) -> Result<DecodedV7System, WireError> {
    let mut c = Cursor::new(bytes);
    if c.u16()? != 8 || c.u16()? != 5 || c.u16()? != 1 {
        return Err(WireError::InvalidEnvelope(
            "expected Protocol v7 layout=8, extDeg=5, Tensor=1",
        ));
    }
    let vk_digest_64 = c.digest64()?;
    let log_blowup = c.u16()? as usize;
    let cap_height = c.u16()? as usize;
    let log_final_poly_len = c.u16()? as usize;
    let max_log_arity = c.u16()? as usize;
    let num_queries = c.u16()? as usize;
    let commit_pow_bits = c.u16()? as usize;
    let query_pow_bits = c.u16()? as usize;
    let pinning = c.u16()?;
    if cap_height != 0 || pinning != 1 || !(1..=32).contains(&log_blowup) || max_log_arity == 0 {
        return Err(WireError::InvalidEnvelope("invalid v7 key params"));
    }
    let params = V7FriParams {
        log_blowup,
        cap_height,
        log_final_poly_len,
        max_log_arity,
        num_queries,
        commit_pow_bits,
        query_pow_bits,
        stage_1_pinning: true,
    };
    let degree_cap = params.production_degree_cap();
    if enforce_cdhz25_floor && degree_cap.is_none() {
        return Err(WireError::InvalidParams("v7 key violates CDHZ25 floor"));
    }

    let n_circ = c.u16()? as usize;
    if n_circ == 0 {
        return Err(WireError::InvalidEnvelope("v7 key has 0 circuits"));
    }
    let mut circuits = Vec::with_capacity(n_circ);
    let mut user_max_degrees = Vec::with_capacity(n_circ);
    for _ in 0..n_circ {
        let main_width = c.u16()? as usize;
        let preprocessed_width = c.u16()? as usize;
        let preprocessed_height = c.u32()? as usize;
        if degree_cap.is_some_and(|cap| preprocessed_height > (1usize << cap)) {
            return Err(WireError::InvalidEnvelope(
                "v7 preprocessed height exceeds transparent degree cap",
            ));
        }
        let max_constraint_degree = c.u16()? as usize;
        let lookup_group_size = c.u8()? as usize;
        let node_count = c.u16()? as usize;
        let lookup_prefix_len = c.u16()? as usize;
        let mut nodes = Vec::with_capacity(node_count);
        for _ in 0..node_count {
            let tag = c.u8()?;
            let nd = match tag {
                0 => V7Node::Const(Val::from_u64(c.u16()? as u64)),
                1 => {
                    let v = c.val()?;
                    if v.as_canonical_u64() < 65536 {
                        return Err(WireError::InvalidEnvelope("ConstBig < 65536"));
                    }
                    V7Node::Const(v)
                }
                2 => V7Node::Public(c.u8()?),
                3 => V7Node::IsFirstRow,
                4 => V7Node::IsLastRow,
                5 => V7Node::IsTransition,
                6 => V7Node::Add(c.u16()?, c.u16()?),
                7 => V7Node::Sub(c.u16()?, c.u16()?),
                8 => V7Node::Mul(c.u16()?, c.u16()?),
                9 => V7Node::Neg(c.u16()?),
                10..=15 => {
                    let col = c.u16()?;
                    V7Node::Var {
                        source: (tag - 10) / 2,
                        next: ((tag - 10) & 1) == 1,
                        col,
                    }
                }
                _ => return Err(WireError::InvalidEnvelope("unknown v7 node tag")),
            };
            nodes.push(nd);
        }
        let zero_count = c.u16()? as usize;
        let mut zeros = Vec::with_capacity(zero_count);
        for _ in 0..zero_count {
            zeros.push(c.u16()?);
        }
        let lookup_count = c.u16()? as usize;
        let mut lookups = Vec::with_capacity(lookup_count);
        for _ in 0..lookup_count {
            let multiplicity = c.u16()?;
            let ac = c.u16()? as usize;
            let mut args = Vec::with_capacity(ac);
            for _ in 0..ac {
                args.push(c.u16()?);
            }
            lookups.push(V7Lookup { multiplicity, args });
        }
        let circ = V7KeyCircuit {
            main_width,
            preprocessed_width,
            preprocessed_height,
            max_constraint_degree,
            lookup_group_size,
            lookup_prefix_len,
            nodes,
            zeros,
            lookups,
        };
        let um = validate_v7_circuit(log_blowup, &circ)?;
        circuits.push(circ);
        user_max_degrees.push(um);
    }

    let prep_commit = match c.u8()? {
        0 => None,
        1 => {
            if c.u16()? != 1 {
                return Err(WireError::InvalidEnvelope("expected prep cap len 1"));
            }
            Some(c.digest64()?)
        }
        _ => return Err(WireError::InvalidEnvelope("invalid prep commit tag")),
    };
    let mut prep_indices = Vec::with_capacity(n_circ);
    let mut ranked = 0usize;
    for circ in &circuits {
        let raw = c.u16()?;
        let has_prep = circ.preprocessed_height != 0;
        if raw == 0xFFFF {
            if has_prep {
                return Err(WireError::InvalidEnvelope("missing prep index"));
            }
            prep_indices.push(None);
        } else {
            if !has_prep || raw as usize != ranked {
                return Err(WireError::InvalidEnvelope("invalid prep index"));
            }
            prep_indices.push(Some(ranked));
            ranked += 1;
        }
    }
    if prep_commit.is_some() != (ranked > 0) {
        return Err(WireError::InvalidEnvelope("prep commit / index mismatch"));
    }
    c.finish()?;

    if compute_v7_vk_digest_64(&circuits, &user_max_degrees) != vk_digest_64 {
        return Err(WireError::InvalidEnvelope("v7 vk_digest_64 mismatch"));
    }

    Ok(DecodedV7System {
        params,
        vk_digest_64,
        circuits,
        user_max_degrees,
        preprocessed_commit: prep_commit,
        preprocessed_indices: prep_indices,
    })
}

/// Decoded Protocol `v7` bincode `BatchOpening` (`openedValues`, `siblingHashes`).
#[derive(Clone, Debug)]
pub struct V7BatchOpening {
    pub opened_values: Vec<Vec<Vec<Val>>>, // [query][matrix][col]
    pub sibling_hashes: Vec<Digest64>,
}

/// Decoded Protocol `v7` bincode `CommitPhaseStep`.
#[derive(Clone, Debug)]
pub struct V7CommitPhaseStep {
    pub log_arity: u8,
    pub sibling_values: Vec<Vec<Ext5>>, // [query][2^a - 1]
    pub sibling_hashes: Vec<Digest64>,
}

/// Decoded Protocol `v7` bincode `FriProof`.
#[derive(Clone, Debug)]
pub struct V7FriProof {
    pub commit_phase_commits: Vec<Digest64>,
    pub commit_pow_witnesses: Vec<Val>,
    pub input_openings: Vec<V7BatchOpening>,
    pub commit_phase_openings: Vec<V7CommitPhaseStep>,
    pub final_poly: Vec<Ext5>,
    pub query_pow_witness: Val,
}

/// Decoded Protocol `v7` bincode shard `Proof`.
#[derive(Clone, Debug)]
pub struct V7ShardProofWire {
    pub active: Vec<bool>,
    pub stage1_commit: Digest64,
    pub stage2_commit: Digest64,
    pub quotient_commit: Digest64,
    pub intermediate_accumulators: Vec<Ext5>,
    pub log_degrees: Vec<u8>,
    pub opening_proof: V7FriProof,
    pub quotient_opened: Vec<Vec<Vec<Ext5>>>,
    pub preprocessed_opened: Vec<Vec<Vec<Ext5>>>,
    pub stage1_opened: Vec<Vec<Vec<Ext5>>>,
    pub stage2_opened: Vec<Vec<Vec<Ext5>>>,
}

/// Decoded Protocol `v7` bincode `ShardHeader`.
#[derive(Clone, Debug)]
pub struct V7ShardHeader {
    pub active: Vec<bool>,
    pub stage1_commit: Digest64,
    pub log_degrees: Vec<u8>,
    pub claims: Vec<Vec<Val>>,
}

/// Decoded Protocol `v7` bincode `BatchMessage`.
#[derive(Clone, Debug)]
pub struct V7BatchMessage {
    pub args: Vec<Val>,
    pub multiplicity: Val,
}

/// Decoded Protocol `v7` bincode `PinnedBatchProof` matching `multi-stark::batch::BatchProof::to_bytes()`.
#[derive(Clone, Debug)]
pub struct V7PinnedBatchProof {
    pub headers: Vec<V7ShardHeader>,
    pub messages: Vec<V7BatchMessage>,
    pub proofs: Vec<V7ShardProofWire>,
    pub pinned: Vec<Vec<Vec<Ext5>>>,
}

impl V7PinnedBatchProof {
    /// Returns all shard header claims flattened in shard order (matching `PureVerifierV7.v7BatchClaims`).
    pub fn flattened_claims(&self) -> Vec<Vec<Val>> {
        let mut out = Vec::new();
        for h in &self.headers {
            out.extend(h.claims.iter().cloned());
        }
        out
    }

    /// Computes canonical `claimDigest64` matching `PureVerifierV7.v7ClaimDigest64`.
    pub fn claim_digest_64(&self) -> Digest64 {
        v7_claim_digest_64_from_claims(&self.flattened_claims())
    }
}

fn read_opened_round5(c: &mut Cursor<'_>) -> Result<Vec<Vec<Vec<Ext5>>>, WireError> {
    c.vec_with(|c| c.vec_with(|c| c.vec_with(|c| c.ext5())))
}

/// Decodes a canonical bincode `multi-stark` `GoldilocksV7Config` `PinnedBatchProof`
/// (`BatchProof::to_bytes()`), matching `PureVerifierV7.lean::pinnedBatch64With prunedPaths64Dec`.
pub fn decode_v7_pinned_batch_proof(bytes: &[u8]) -> Result<V7PinnedBatchProof, WireError> {
    let mut c = Cursor::new(bytes);
    let headers = c.vec_with(|c| {
        let active = c.vec_with(|c| c.bool_u8())?;
        let stage1_commit = c.cap64_1()?;
        let log_degrees = c.vec_with(|c| c.u8())?;
        let claims = c.vec_with(|c| c.vec_with(|c| c.val()))?;
        Ok(V7ShardHeader {
            active,
            stage1_commit,
            log_degrees,
            claims,
        })
    })?;
    let messages = c.vec_with(|c| {
        let args = c.vec_with(|c| c.val())?;
        let multiplicity = c.val()?;
        Ok(V7BatchMessage { args, multiplicity })
    })?;
    let proofs = c.vec_with(|c| {
        let active = c.vec_with(|c| c.bool_u8())?;
        let stage1_commit = c.cap64_1()?;
        let stage2_commit = c.cap64_1()?;
        let quotient_commit = c.cap64_1()?;
        let intermediate_accumulators = c.vec_with(|c| c.ext5())?;
        let log_degrees = c.vec_with(|c| c.u8())?;
        let commit_phase_commits = c.vec_with(|c| c.cap64_1())?;
        let commit_pow_witnesses = c.vec_with(|c| c.val())?;
        let input_openings = c.vec_with(|c| {
            let opened_values = c.vec_with(|c| c.vec_with(|c| c.vec_with(|c| c.val())))?;
            let sibling_hashes = c.vec_with(|c| c.digest64())?;
            Ok(V7BatchOpening {
                opened_values,
                sibling_hashes,
            })
        })?;
        let commit_phase_openings = c.vec_with(|c| {
            let log_arity = c.u8()?;
            let sibling_values = c.vec_with(|c| c.vec_with(|c| c.ext5()))?;
            let sibling_hashes = c.vec_with(|c| c.digest64())?;
            Ok(V7CommitPhaseStep {
                log_arity,
                sibling_values,
                sibling_hashes,
            })
        })?;
        let final_poly = c.vec_with(|c| c.ext5())?;
        let query_pow_witness = c.val()?;
        let opening_proof = V7FriProof {
            commit_phase_commits,
            commit_pow_witnesses,
            input_openings,
            commit_phase_openings,
            final_poly,
            query_pow_witness,
        };
        let quotient_opened = read_opened_round5(c)?;
        let preprocessed_opened = match c.u8()? {
            0 => Vec::new(),
            1 => {
                let r = read_opened_round5(c)?;
                if r.is_empty() {
                    return Err(WireError::InvalidEnvelope("empty Some preprocessedOpened"));
                }
                r
            }
            _ => return Err(WireError::InvalidEnvelope("invalid prep option tag")),
        };
        let stage1_opened = read_opened_round5(c)?;
        let stage2_opened = read_opened_round5(c)?;
        Ok(V7ShardProofWire {
            active,
            stage1_commit,
            stage2_commit,
            quotient_commit,
            intermediate_accumulators,
            log_degrees,
            opening_proof,
            quotient_opened,
            preprocessed_opened,
            stage1_opened,
            stage2_opened,
        })
    })?;
    let pinned = c.vec_with(|c| c.vec_with(|c| c.vec_with(|c| c.ext5())))?;
    c.finish()?;
    Ok(V7PinnedBatchProof {
        headers,
        messages,
        proofs,
        pinned,
    })
}

/* ============================================================================
 * Exact `V7BatchChallenger`, Multi-Arity Schedule & Multi-Height Pruned MMCS Tracer
 * ============================================================================ */

/// Exact Protocol `v7` batch Fiat-Shamir challenger (`ix/v7/fs/{abs,sqz}/bt\0`).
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

    pub fn observe_val(&mut self, x: Val) {
        self.observe_bytes(&x.as_canonical_u64().to_le_bytes());
    }

    pub fn observe_usize(&mut self, n: usize) {
        self.observe_val(Val::from_u64(n as u64));
    }

    pub fn observe_digest64(&mut self, d: &Digest64) {
        self.observe_bytes(&digest64_to_bytes(d));
    }

    pub fn observe_ext5(&mut self, x: Ext5) {
        self.observe_bytes(&ext5_to_le_bytes(x));
    }

    pub fn flush_if_pending(&mut self) {
        if self.pending.is_empty() {
            return;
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
    }

    fn refill_squeeze(&mut self) {
        self.flush_if_pending();
        let mut buf = [0u8; 80];
        buf[..8].copy_from_slice(&self.round_id.to_le_bytes());
        buf[8..72].copy_from_slice(&self.state);
        buf[72..80].copy_from_slice(&self.squeeze_ctr.to_le_bytes());
        self.out_words = hash_v7_domain(DOM_V7_SQZ_BATCH, &buf);
        self.squeeze_ctr = self.squeeze_ctr.wrapping_add(1);
        self.out_pos = 0;
    }

    pub fn sample_u64(&mut self) -> u64 {
        self.flush_if_pending();
        if self.out_pos == 8 {
            self.refill_squeeze();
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

    pub fn sample_bits(&mut self, bits: usize) -> usize {
        if bits == 0 {
            return 0;
        }
        let mask = (1u64 << bits) - 1;
        (self.sample_u64() & mask) as usize
    }

    pub fn check_witness(&mut self, bits: usize, witness: Val) -> bool {
        if bits == 0 {
            witness == Val::ZERO
        } else {
            self.observe_val(witness);
            self.sample_bits(bits) == 0
        }
    }
}

/// Canonical `multi-stark` / `Cryptix.CertiFRI.foldSchedule` per-round log-arity schedule!
pub fn v7_fold_schedule(
    distinct_desc_log_heights: &[usize],
    log_final_height: usize,
    max_log_arity: usize,
) -> Vec<usize> {
    if distinct_desc_log_heights.is_empty() {
        return Vec::new();
    }
    let mut cur_h = distinct_desc_log_heights[0];
    let mut pending = &distinct_desc_log_heights[1..];
    let mut out = Vec::new();
    while cur_h > log_final_height {
        let to_target = cur_h - log_final_height;
        let to_next = pending.first().map_or(to_target, |&nh| cur_h - nh);
        let a = max_log_arity.min(to_target).min(to_next);
        assert!(a >= 1);
        out.push(a);
        cur_h -= a;
        if pending.first().copied() == Some(cur_h) {
            pending = &pending[1..];
        }
    }
    out
}

/// Exact `tensorNumChallenges(count) = count <= 1 ? 0 : ceil(log2(count))`.
#[inline]
pub fn tensor_num_challenges(count: usize) -> usize {
    if count <= 1 {
        0
    } else {
        (count - 1).ilog2() as usize + 1
    }
}

/// Expands tensor multilinear weights by iterative doubling (matching `TensorBatching.lean`).
pub fn tensor_weights(challenges: &[Ext5], len: usize) -> Vec<Ext5> {
    if len == 0 {
        return Vec::new();
    }
    let mut acc = vec![Ext5::ONE];
    for &r in challenges {
        let cur_len = acc.len();
        for i in 0..cur_len {
            if acc.len() == len {
                break;
            }
            let v = r * acc[i];
            acc.push(v);
        }
    }
    acc.truncate(len);
    acc
}

/// One traced bottom-up merge in a multi-height pruned `v7` Merkle tree (`v7InputMmcs` / `v7FriMmcs`).
#[derive(Clone, Debug)]
pub struct V7PrunedMergeStep {
    pub level: usize, // child level (`0` = tallest leaves, `top - 1` -> `top` = root)
    pub parent_idx: usize,
    pub kind: u8, // 0 = both computed, 1 = left computed + right sib, 2 = left sib + right computed
    pub left_slot: usize,
    pub right_slot: usize,
    pub sibling_digest: Digest64,
    /// Optional shorter-matrix injection at parent level (`top - (level + 1)`):
    /// concatenated `Val`s of all matrices of height `top - (level + 1)` at `parent_idx`!
    pub inject_vals: Vec<Val>,
}

/// Traced multi-height pruned `v7` Merkle opening (compatible with our single-root unforgeable
/// Micro-VM DAG verifier!).
#[derive(Clone, Debug)]
pub struct V7PrunedMmcsTrace {
    pub top: usize,
    pub unique_leaves: Vec<(usize, Vec<Val>, Digest64)>, // (tallest_idx, tallest_concat_vals, leaf_dig)
    pub merges: Vec<V7PrunedMergeStep>,
    pub root_slot: usize,
    pub query_to_leaf_slot: Vec<usize>,
}

/// Verifies and traces a multi-height `v7` pruned Merkle multi-opening (`v7InputMmcs` or `v7FriMmcs`)
/// where `dims` holds `(width, log_height)` per matrix and `opened_rows[q][m]` holds the flattened
/// base-field `Val` row of matrix `m` at query `q` (`indices[q]` is the query index at height `top`).
///
/// Matches `Cryptix.CertiFRI.P3.Pruned` + `Cryptix.CertiFRI.Merkle` **100% bit-for-bit**!
pub fn trace_v7_pruned_mmcs(
    root: &Digest64,
    dims: &[(usize, usize)], // (width, log_height)
    indices: &[usize],       // query indices at `top`
    opened_rows: &[Vec<Vec<Val>>],
    sibling_hashes: &[Digest64],
) -> Result<V7PrunedMmcsTrace, WireError> {
    if dims.is_empty() || indices.is_empty() || opened_rows.len() != indices.len() {
        return Err(WireError::MerkleMismatch);
    }
    let top = dims.iter().map(|&(_, lh)| lh).max().unwrap_or(0);
    if top >= usize::BITS as usize {
        return Err(WireError::MerkleMismatch);
    }
    let max_idx = 1usize << top;
    if indices.iter().any(|&idx| idx >= max_idx) {
        return Err(WireError::MerkleMismatch);
    }
    for rows in opened_rows {
        if rows.len() != dims.len() {
            return Err(WireError::MerkleMismatch);
        }
        for (row, &(w, _)) in rows.iter().zip(dims.iter()) {
            if row.len() != w {
                return Err(WireError::MerkleMismatch);
            }
        }
    }

    let hash_vals = |vals: &[Val]| -> Digest64 {
        let mut buf = Vec::with_capacity(vals.len() * 8);
        for &v in vals {
            buf.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
        }
        hash_v7_domain(DOM_V7_MERKLE_LEAF, &buf)
    };
    let concat_height = |rows: &[Vec<Val>], h: usize| -> Vec<Val> {
        let mut out = Vec::new();
        for (row, &(_, lh)) in rows.iter().zip(dims.iter()) {
            if lh == h {
                out.extend_from_slice(row);
            }
        }
        out
    };
    let has_height = |h: usize| dims.iter().any(|&(_, lh)| lh == h);

    // Group queries by unique ascending index at `top` (checking identical rows on duplicates!).
    let mut by_idx: BTreeMap<usize, Vec<Vec<Val>>> = BTreeMap::new();
    for (&idx, rows) in indices.iter().zip(opened_rows.iter()) {
        if let Some(prev) = by_idx.get(&idx) {
            if prev != rows {
                return Err(WireError::MerkleMismatch);
            }
        } else {
            by_idx.insert(idx, rows.clone());
        }
    }

    let mut unique_leaves = Vec::with_capacity(by_idx.len());
    let mut slot_of_idx: BTreeMap<usize, usize> = BTreeMap::new();
    let mut frontier: Vec<(usize, usize, Digest64, Vec<Vec<Val>>)> = Vec::with_capacity(by_idx.len());
    for (u, (idx, rows)) in by_idx.into_iter().enumerate() {
        let tallest_vals = concat_height(&rows, top);
        let dig = hash_vals(&tallest_vals);
        unique_leaves.push((idx, tallest_vals, dig));
        slot_of_idx.insert(idx, u);
        frontier.push((idx, u, dig, rows));
    }

    let query_to_leaf_slot: Vec<usize> = indices.iter().map(|idx| slot_of_idx[idx]).collect();
    let mut next_slot = unique_leaves.len();
    let mut sib_pos = 0usize;
    let mut merges = Vec::new();

    for lvl in 0..top {
        let par_h = top - 1 - lvl;
        let inject_here = has_height(par_h);
        let mut next_frontier = Vec::new();
        let mut i = 0usize;
        while i < frontier.len() {
            let (idx_a, slot_a, dig_a, ref rows_a) = frontier[i];
            let par_idx = idx_a >> 1;
            let (kind, left_slot, right_slot, sib_dig, mut par_dig) =
                if i + 1 < frontier.len() && (frontier[i + 1].0 >> 1) == par_idx {
                    let (idx_b, slot_b, dig_b, ref rows_b) = frontier[i + 1];
                    debug_assert_eq!(idx_a & 1, 0);
                    debug_assert_eq!(idx_b, idx_a + 1);
                    // Verify injected rows at `par_h` agree across both children!
                    if inject_here && concat_height(rows_a, par_h) != concat_height(rows_b, par_h) {
                        return Err(WireError::MerkleMismatch);
                    }
                    i += 2;
                    (0u8, slot_a, slot_b, [0u64; 8], compress_v7_pair(&dig_a, &dig_b))
                } else {
                    if sib_pos >= sibling_hashes.len() {
                        return Err(WireError::MerkleMismatch);
                    }
                    let sib = sibling_hashes[sib_pos];
                    sib_pos += 1;
                    i += 1;
                    if (idx_a & 1) == 0 {
                        (1u8, slot_a, 0, sib, compress_v7_pair(&dig_a, &sib))
                    } else {
                        (2u8, slot_a, 0, sib, compress_v7_pair(&sib, &dig_a))
                    }
                };
            let inject_vals = if inject_here {
                let iv = concat_height(rows_a, par_h);
                let inj_dig = hash_vals(&iv);
                par_dig = compress_v7_pair(&par_dig, &inj_dig);
                iv
            } else {
                Vec::new()
            };
            let par_slot = next_slot;
            next_slot += 1;
            merges.push(V7PrunedMergeStep {
                level: lvl,
                parent_idx: par_idx,
                kind,
                left_slot,
                right_slot,
                sibling_digest: sib_dig,
                inject_vals,
            });
            next_frontier.push((par_idx, par_slot, par_dig, rows_a.clone()));
        }
        frontier = next_frontier;
    }

    if sib_pos != sibling_hashes.len()
        || frontier.len() != 1
        || frontier[0].0 != 0
        || &frontier[0].2 != root
    {
        return Err(WireError::MerkleMismatch);
    }

    Ok(V7PrunedMmcsTrace {
        top,
        unique_leaves,
        merges,
        root_slot: frontier[0].1,
        query_to_leaf_slot,
    })
}

/// Reference multiplication in `Ext5[Y]/(Y^5 - 3)` matching `Cryptix.CertiFRI.Stark.Logup.coordMul`.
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

/// Computes `fromExtBasis(coords[0..5]) = Σ_j coords[j] * X^j` in `GoldilocksExt5`.
#[inline]
pub fn from_ext_basis_5(coords: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for j in 0..5usize {
        let mut basis = [Val::ZERO; 5];
        basis[j] = Val::ONE;
        acc += coords[j] * ext5_from_coeffs(basis);
    }
    acc
}

/// Evaluates `domainPoint(n, j, idx) = omega_n^{2^j * bitrev(idx, n - j)}`.
#[inline]
pub fn v7_domain_point(n: usize, j: usize, idx: usize) -> Val {
    let g = two_adic_root(n).exp_u64(1u64 << j);
    let rev = if n == j {
        0
    } else {
        reverse_bits_len(idx, n - j) as u64
    };
    g.exp_u64(rev)
}

/// Evaluates `cosetPoint(n, j, idx) = 7 * domainPoint(n, j, idx)`.
#[inline]
pub fn v7_coset_point(n: usize, j: usize, idx: usize) -> Val {
    Val::new(GOLDILOCKS_GENERATOR) * v7_domain_point(n, j, idx)
}

/// Host-side verification of a transparent v7 batch before Hop 3 trace generation.
/// Production degree caps are determined by the authenticated key parameters.
pub fn verify_v7_batch_ref(
    sys: &DecodedV7System,
    pb: &V7PinnedBatchProof,
) -> Result<(), WireError> {
    let err = || WireError::Hop4ConstraintMismatch;
    let s_cnt = pb.headers.len();
    if s_cnt == 0 || pb.proofs.len() != s_cnt || pb.pinned.len() != s_cnt {
        return Err(err());
    }
    // Check the header degrees before observing them, and bind the proof to
    // the same active circuits and degrees before using them in domain arithmetic.
    let max_ld = sys.max_log_degree();
    for ((h, proof), pins) in pb.headers.iter().zip(&pb.proofs).zip(&pb.pinned) {
        if h.active.len() != sys.circuits.len()
            || h.active != proof.active
            || h.stage1_commit != proof.stage1_commit
            || h.log_degrees != proof.log_degrees
        {
            return Err(err());
        }
        let act: Vec<usize> = h
            .active
            .iter()
            .enumerate()
            .filter_map(|(i, &b)| b.then_some(i))
            .collect();
        if act.is_empty() || h.log_degrees.len() != act.len() || pins.len() != act.len() {
            return Err(err());
        }
        for ((&ci, &ld), row) in act.iter().zip(&h.log_degrees).zip(pins) {
            if ld == 0 || usize::from(ld) > max_ld {
                return Err(WireError::InvalidEnvelope("invalid shard circuit log_degree"));
            }
            if row.len() != sys.pinned_width(ci) {
                return Err(err());
            }
        }
    }

    // `v7BatchInit` + `batchFirstMessage`:
    let seed = sys.params.challenger_seed();
    let mut ch = V7BatchChallenger::new(&seed);
    ch.observe_usize(5);
    ch.observe_usize(1);
    ch.observe_usize(3);
    ch.observe_digest64(&sys.vk_digest_64);
    ch.observe_usize(sys.circuits.len());
    for c in &sys.circuits {
        ch.observe_usize(c.constraint_count());
        ch.observe_usize(c.max_constraint_degree);
        ch.observe_usize(c.preprocessed_height);
        ch.observe_usize(c.preprocessed_width);
        ch.observe_usize(c.main_width);
        ch.observe_usize(c.stage2_width());
        ch.observe_usize(c.lookup_group_size);
    }
    if let Some(ref pc) = sys.preprocessed_commit {
        ch.observe_digest64(pc);
    }
    ch.observe_usize(s_cnt);
    for h in &pb.headers {
        for &a in &h.active {
            ch.observe_val(if a { Val::ONE } else { Val::ZERO });
        }
        ch.observe_digest64(&h.stage1_commit);
        ch.observe_usize(h.log_degrees.len());
        for &ld in &h.log_degrees {
            ch.observe_usize(ld as usize);
        }
        ch.observe_usize(h.claims.len());
        for cl in &h.claims {
            ch.observe_usize(cl.len());
            for &v in cl {
                ch.observe_val(v);
            }
        }
    }
    ch.observe_usize(pb.messages.len());
    for m in &pb.messages {
        ch.observe_usize(m.args.len());
        for &v in &m.args {
            ch.observe_val(v);
        }
        ch.observe_val(m.multiplicity);
    }

    let z0 = ch.sample_ext5();
    for shard_pins in &pb.pinned {
        for row in shard_pins {
            for &v in row {
                ch.observe_ext5(v);
            }
        }
    }
    let beta = ch.sample_ext5();
    ch.observe_ext5(beta);
    let gamma = ch.sample_ext5();
    ch.observe_ext5(gamma);

    let fp_msg = |args: &[Val]| -> Ext5 {
        let mut acc = Ext5::ZERO;
        for &a in args.iter().rev() {
            acc = acc * gamma + ext5_from_base(a);
        }
        acc
    };

    let mut total_logup = Ext5::ZERO;
    for m in &pb.messages {
        let den = beta + fp_msg(&m.args);
        if den == Ext5::ZERO {
            return Err(err());
        }
        total_logup += den.inverse() * ext5_from_base(m.multiplicity);
    }

    for (shard_idx, ((header, proof), pins)) in pb
        .headers
        .iter()
        .zip(&pb.proofs)
        .zip(&pb.pinned)
        .enumerate()
    {
        let act: Vec<usize> = proof
            .active
            .iter()
            .enumerate()
            .filter_map(|(i, &b)| b.then_some(i))
            .collect();
        if proof.stage1_opened.len() != act.len()
            || proof.stage2_opened.len() != act.len()
            || proof.quotient_opened.len() != act.len()
            || proof.intermediate_accumulators.len() != act.len()
        {
            return Err(err());
        }
        for (pos, &ci) in act.iter().enumerate() {
            let circ = &sys.circuits[ci];
            let s1 = &proof.stage1_opened[pos];
            if s1.len() != 2 || s1.iter().any(|r| r.len() != circ.main_width) {
                return Err(WireError::InvalidEnvelope("stage1_opened shape mismatch"));
            }
            let s2 = &proof.stage2_opened[pos];
            if s2.len() != 2 || s2.iter().any(|r| r.len() != circ.stage2_width()) {
                return Err(WireError::InvalidEnvelope("stage2_opened shape mismatch"));
            }
            let q = &proof.quotient_opened[pos];
            if q.len() != 1 || q[0].len() != circ.quotient_degree() * 5 {
                return Err(WireError::InvalidEnvelope("quotient_opened shape mismatch"));
            }
        }
        let expected_prep_slots = if sys.preprocessed_commit.is_some() {
            sys.preprocessed_indices.iter().flatten().count()
        } else {
            0
        };
        if proof.preprocessed_opened.len() != expected_prep_slots {
            return Err(WireError::InvalidEnvelope("preprocessed_opened count mismatch"));
        }
        if sys.preprocessed_commit.is_some() {
            for (ci, circ) in sys.circuits.iter().enumerate() {
                if let Some(slot) = sys.preprocessed_indices[ci] {
                    let expected_rows = if act.contains(&ci) { 2 } else { 1 };
                    let pr = &proof.preprocessed_opened[slot];
                    if pr.len() != expected_rows
                        || pr.iter().any(|r| r.len() != circ.preprocessed_width)
                    {
                        return Err(WireError::InvalidEnvelope("preprocessed_opened shape mismatch"));
                    }
                }
            }
        }
        let mut shard_acc = Ext5::ZERO;
        for cl in &header.claims {
            let den = beta + fp_msg(cl);
            if den == Ext5::ZERO {
                return Err(err());
            }
            shard_acc += den.inverse();
        }

        let mut sch = ch.clone();
        sch.observe_usize(shard_idx);
        sch.observe_digest64(&proof.stage2_commit);
        for &ia in &proof.intermediate_accumulators {
            sch.observe_ext5(ia);
        }
        let alpha = sch.sample_ext5();
        sch.observe_digest64(&proof.quotient_commit);
        let zeta = sch.sample_ext5();

        if zeta == Ext5::ZERO || z0 == Ext5::ZERO {
            return Err(err());
        }
        let unshifted_z0 = z0 * ext5_from_base(Val::new(GOLDILOCKS_GENERATOR).inverse());
        for &ld in &proof.log_degrees {
            let k = ld as usize;
            if zeta.exp_power_of_2(k) == Ext5::ONE
                || z0.exp_power_of_2(k) == Ext5::ONE
                || unshifted_z0.exp_power_of_2(k + sys.params.log_blowup) == Ext5::ONE
            {
                return Err(err());
            }
        }

        // Build `openingClaimsPinned`:
        type MatOpening = (usize, Vec<Ext5>, Vec<Vec<Ext5>>);
        let mut commits: Vec<Digest64> = Vec::new();
        let mut batch_mats: Vec<Vec<MatOpening>> = Vec::new();
        // Batch 0: stage1 (zeta, zeta*g_k, z0)
        commits.push(proof.stage1_commit);
        let mut m0 = Vec::new();
        for (pos, &ci) in act.iter().enumerate() {
            let k = proof.log_degrees[pos] as usize;
            let nxt = zeta * ext5_from_base(two_adic_root(k));
            let pfw = sys.pinned_fixed_width(ci);
            let mut rows = proof.stage1_opened[pos].clone();
            rows.push(pins[pos][pfw..].to_vec());
            m0.push((k, vec![zeta, nxt, z0], rows));
        }
        batch_mats.push(m0);
        // Batch 1: stage2 (zeta, zeta*g_k)
        commits.push(proof.stage2_commit);
        let mut m1 = Vec::new();
        for (pos, _) in act.iter().enumerate() {
            let k = proof.log_degrees[pos] as usize;
            let nxt = zeta * ext5_from_base(two_adic_root(k));
            m1.push((k, vec![zeta, nxt], proof.stage2_opened[pos].clone()));
        }
        batch_mats.push(m1);
        // Batch 2: quotient (zeta)
        commits.push(proof.quotient_commit);
        let mut m2 = Vec::new();
        for (pos, _) in act.iter().enumerate() {
            let k = proof.log_degrees[pos] as usize;
            m2.push((k, vec![zeta], proof.quotient_opened[pos].clone()));
        }
        batch_mats.push(m2);
        // Batch 3 (optional): preprocessed
        if let Some(pc) = sys.preprocessed_commit {
            commits.push(pc);
            let mut m3 = Vec::new();
            for ci in 0..sys.circuits.len() {
                if let Some(slot) = sys.preprocessed_indices[ci] {
                    let mut rows = proof.preprocessed_opened[slot].clone();
                    if let Some(pos) = act.iter().position(|&c| c == ci) {
                        let k = proof.log_degrees[pos] as usize;
                        let nxt = zeta * ext5_from_base(two_adic_root(k));
                        let pfw = sys.pinned_fixed_width(ci);
                        rows.push(pins[pos][..pfw].to_vec());
                        m3.push((k, vec![zeta, nxt, z0], rows));
                    } else {
                        let k = sys.circuits[ci].preprocessed_height.trailing_zeros() as usize;
                        m3.push((k, vec![zeta], rows));
                    }
                }
            }
            batch_mats.push(m3);
        }

        // Observe all claimed values in `(batch, matrix, point, col)` order:
        for mats in &batch_mats {
            for (_, _, rows) in mats {
                for row in rows {
                    for &v in row {
                        sch.observe_ext5(v);
                    }
                }
            }
        }

        // Compute `max_width`, `max_openings_per_height`, `log_max_height`, and `arities`:
        let lb = sys.params.log_blowup;
        let mut max_w = 0usize;
        let mut hist: BTreeMap<usize, usize> = BTreeMap::new();
        let mut distinct_h: Vec<usize> = Vec::new();
        for mats in &batch_mats {
            for (k, pts, rows) in mats {
                let lh = k + lb;
                if !distinct_h.contains(&lh) {
                    distinct_h.push(lh);
                }
                let w = rows[0].len();
                max_w = max_w.max(w);
                *hist.entry(lh).or_insert(0) += pts.len();
            }
        }
        distinct_h.sort_by(|a, b| b.cmp(a));
        let log_max_h = distinct_h[0];
        let max_open = hist.values().copied().max().unwrap_or(0);
        let arities = v7_fold_schedule(&distinct_h, sys.params.log_final_height(), sys.params.max_log_arity);
        let rounds = arities.len();
        let fp = &proof.opening_proof;
        if fp.commit_phase_commits.len() != rounds
            || fp.commit_pow_witnesses.len() != rounds
            || fp.commit_phase_openings.len() != rounds
            || fp.final_poly.len() != sys.params.final_poly_len()
            || fp.input_openings.len() != commits.len()
        {
            return Err(err());
        }

        let k_col = tensor_num_challenges(max_w);
        let k_open = tensor_num_challenges(max_open);
        let col_ch: Vec<Ext5> = (0..k_col).map(|_| sch.sample_ext5()).collect();
        let open_ch: Vec<Ext5> = (0..k_open).map(|_| sch.sample_ext5()).collect();
        let col_w = tensor_weights(&col_ch, max_w);
        let open_w = tensor_weights(&open_ch, max_open);

        let mut betas = Vec::with_capacity(rounds);
        for r in 0..rounds {
            sch.observe_digest64(&fp.commit_phase_commits[r]);
            if !sch.check_witness(sys.params.commit_pow_bits, fp.commit_pow_witnesses[r]) {
                return Err(WireError::InvalidPow);
            }
            betas.push(sch.sample_ext5());
        }
        for &c in &fp.final_poly {
            sch.observe_ext5(c);
        }
        for &a in &arities {
            sch.observe_usize(a);
        }
        if !sch.check_witness(sys.params.query_pow_bits, fp.query_pow_witness) {
            return Err(WireError::InvalidPow);
        }
        let q_indices: Vec<usize> = (0..sys.params.num_queries)
            .map(|_| sch.sample_bits(log_max_h))
            .collect();

        // Check `v7InputMmcs` for each commitment batch:
        for (b, (com, mats)) in commits.iter().zip(&batch_mats).enumerate() {
            let dims: Vec<(usize, usize)> = mats.iter().map(|(k, _, rows)| (rows[0].len(), k + lb)).collect();
            let b_top = dims.iter().map(|&(_, lh)| lh).max().unwrap_or(0);
            let b_indices: Vec<usize> = q_indices.iter().map(|&idx| idx >> (log_max_h - b_top)).collect();
            let _ = trace_v7_pruned_mmcs(
                com,
                &dims,
                &b_indices,
                &fp.input_openings[b].opened_values,
                &fp.input_openings[b].sibling_hashes,
            )?;
        }

        // Check every query `t`:
        let mut cum = vec![0usize; rounds + 1];
        for r in 0..rounds {
            cum[r + 1] = cum[r] + arities[r];
        }
        let mut fri_rows: Vec<Vec<Vec<Ext5>>> = vec![Vec::with_capacity(sys.params.num_queries); rounds];
        for (t, &idx) in q_indices.iter().enumerate() {
            let mut ros = vec![Ext5::ZERO; rounds + 1];
            for r in 0..=rounds {
                let j = cum[r];
                let x = ext5_from_base(v7_coset_point(log_max_h, j, idx >> j));
                let mut o_idx = 0usize;
                for (b, mats) in batch_mats.iter().enumerate() {
                    for (m, (k, pts, rows)) in mats.iter().enumerate() {
                        if k + lb + j != log_max_h {
                            continue;
                        }
                        let opened = &fp.input_openings[b].opened_values[t][m];
                        for (&z, claimed) in pts.iter().zip(rows.iter()) {
                            let den = z - x;
                            if den == Ext5::ZERO {
                                return Err(err());
                            }
                            let mut c_acc = Ext5::ZERO;
                            for (ci, (&cl_v, &op_v)) in claimed.iter().zip(opened.iter()).enumerate() {
                                c_acc += col_w[ci] * (cl_v - ext5_from_base(op_v));
                            }
                            ros[r] += open_w[o_idx] * c_acc * den.inverse();
                            o_idx += 1;
                        }
                    }
                }
            }
            if sys.params.log_final_poly_len == 0 && ros[rounds] != Ext5::ZERO {
                return Err(err());
            }
            let mut folded = ros[0];
            for r in 0..rounds {
                let a = arities[r];
                let arity = 1usize << a;
                let step_op = &fp.commit_phase_openings[r];
                if step_op.log_arity as usize != a
                    || step_op.sibling_values.len() != sys.params.num_queries
                    || step_op.sibling_values[t].len() != arity - 1
                {
                    return Err(err());
                }
                let group_idx = idx >> (cum[r] + a);
                let idx_in_group = (idx >> cum[r]) & (arity - 1);
                let mut row = Vec::with_capacity(arity);
                for slot in 0..arity {
                    if slot == idx_in_group {
                        row.push(folded);
                    } else if slot < idx_in_group {
                        row.push(step_op.sibling_values[t][slot]);
                    } else {
                        row.push(step_op.sibling_values[t][slot - 1]);
                    }
                }
                fri_rows[r].push(row.clone());
                let mut cur = row;
                let mut beta_cur = betas[r];
                for s in 0..a {
                    let half = 1usize << (a - 1 - s);
                    let mut next = Vec::with_capacity(half);
                    for u in 0..half {
                        let x_f = v7_domain_point(log_max_h, cum[r] + s, 2 * (group_idx * half + u));
                        let inv_neg2x = ext5_from_base((-(x_f + x_f)).inverse());
                        let e0 = cur[2 * u];
                        let e1 = cur[2 * u + 1];
                        next.push(e0 + (beta_cur - ext5_from_base(x_f)) * (e1 - e0) * inv_neg2x);
                    }
                    cur = next;
                    beta_cur = beta_cur.square();
                }
                folded = cur[0] + beta_cur * ros[r + 1];
            }
            let fin_x = ext5_from_base(v7_domain_point(log_max_h, cum[rounds], idx >> cum[rounds]));
            if folded != horner_eval(&fp.final_poly, fin_x) {
                return Err(WireError::QueryMismatch { round: rounds, query: t });
            }
        }

        // Check `v7FriMmcs` for each commit round:
        for r in 0..rounds {
            let arity = 1usize << arities[r];
            let r_indices: Vec<usize> = q_indices.iter().map(|&idx| idx >> cum[r + 1]).collect();
            let r_opened: Vec<Vec<Vec<Val>>> = fri_rows[r]
                .iter()
                .map(|row| {
                    let mut flat = Vec::with_capacity(arity * 5);
                    for &e in row {
                        flat.extend_from_slice(BasedVectorSpace::<Val>::as_basis_coefficients_slice(&e));
                    }
                    vec![flat]
                })
                .collect();
            let _ = trace_v7_pruned_mmcs(
                &fp.commit_phase_commits[r],
                &[(arity * 5, log_max_h - cum[r + 1])],
                &r_indices,
                &r_opened,
                &fp.commit_phase_openings[r].sibling_hashes,
            )?;
        }

        // Check `constraintsOk` for every active circuit:
        let beta_c: [Ext5; 5] = core::array::from_fn(|j| {
            ext5_from_base(BasedVectorSpace::<Val>::as_basis_coefficients_slice(&beta)[j])
        });
        let gamma_c: [Ext5; 5] = core::array::from_fn(|j| {
            ext5_from_base(BasedVectorSpace::<Val>::as_basis_coefficients_slice(&gamma)[j])
        });
        for (pos, &ci) in act.iter().enumerate() {
            let circ = &sys.circuits[ci];
            let k = proof.log_degrees[pos] as usize;
            let acc_in = if pos == 0 {
                shard_acc
            } else {
                proof.intermediate_accumulators[pos - 1]
            };
            let acc_out = proof.intermediate_accumulators[pos];
            let zeta_pow_n = zeta.exp_power_of_2(k);
            let van = zeta_pow_n - Ext5::ONE;
            let g_k = two_adic_root(k);
            let last = ext5_from_base(g_k.inverse());
            let is_first = van * (zeta - Ext5::ONE).inverse();
            let is_last = van * (zeta - last).inverse();
            let is_trans = zeta - last;
            let inv_van = van.inverse();

            let mut publics = [Ext5::ZERO; 20];
            for (slot, e) in [beta, gamma, acc_in, acc_out].iter().enumerate() {
                let s = BasedVectorSpace::<Val>::as_basis_coefficients_slice(e);
                for j in 0..5usize {
                    publics[5 * slot + j] = ext5_from_base(s[j]);
                }
            }
            let prep_rows = sys.preprocessed_indices[ci]
                .map(|sl| proof.preprocessed_opened[sl].as_slice())
                .unwrap_or(&[]);
            let main_rows = &proof.stage1_opened[pos];
            let s2_rows = &proof.stage2_opened[pos];

            let mut buf: Vec<Ext5> = Vec::with_capacity(circ.nodes.len());
            for &nd in &circ.nodes {
                let v = match nd {
                    V7Node::Const(c) => ext5_from_base(c),
                    V7Node::Var { source, next, col } => {
                        let r_idx = usize::from(next);
                        match source {
                            0 => prep_rows[r_idx][col as usize],
                            1 => main_rows[r_idx][col as usize],
                            2 => s2_rows[r_idx][col as usize],
                            _ => unreachable!(),
                        }
                    }
                    V7Node::Public(i) => publics[i as usize],
                    V7Node::IsFirstRow => is_first,
                    V7Node::IsLastRow => is_last,
                    V7Node::IsTransition => is_trans,
                    V7Node::Add(a, b) => buf[a as usize] + buf[b as usize],
                    V7Node::Sub(a, b) => buf[a as usize] - buf[b as usize],
                    V7Node::Mul(a, b) => buf[a as usize] * buf[b as usize],
                    V7Node::Neg(a) => -buf[a as usize],
                };
                buf.push(v);
            }

            let mut comp = Ext5::ZERO;
            for &z in &circ.zeros {
                comp = comp * alpha + buf[z as usize];
            }
            // LogUp constraints in `Ext5[Y]/(Y^5 - 3)`:
            let inv_last_row = ext5_from_base((Val::from_u64(1u64 << k) * g_k).inverse());
            let delta_scaled: [Ext5; 5] =
                core::array::from_fn(|j| (publics[15 + j] - publics[10 + j]) * inv_last_row);
            let wrap: [Ext5; 5] =
                core::array::from_fn(|j| s2_rows[1][j] + is_last * delta_scaled[j]);
            let groups = circ.lookup_groups();
            let gsize = circ.lookup_group_size.max(1);
            for g in 0..groups {
                let start = g * gsize;
                let end = (start + gsize).min(circ.lookups.len());
                let chunk = if start < circ.lookups.len() {
                    &circ.lookups[start..end]
                } else {
                    &[]
                };
                let diff: [Ext5; 5] = core::array::from_fn(|j| {
                    let nxt_v = if g + 1 < groups {
                        s2_rows[0][(g + 1) * 5 + j]
                    } else {
                        wrap[j]
                    };
                    nxt_v - s2_rows[0][g * 5 + j]
                });
                let msgs: Vec<[Ext5; 5]> = chunk
                    .iter()
                    .map(|lk| {
                        let mut acc = [Ext5::ZERO; 5];
                        for &arg in lk.args.iter().rev() {
                            acc = quint_mul_ref(&acc, &gamma_c);
                            acc[0] += buf[arg as usize];
                        }
                        core::array::from_fn(|j| acc[j] + beta_c[j])
                    })
                    .collect();
                let mut all = [Ext5::ONE, Ext5::ZERO, Ext5::ZERO, Ext5::ZERO, Ext5::ZERO];
                for m in &msgs {
                    all = quint_mul_ref(&all, m);
                }
                let mut gc = quint_mul_ref(&all, &diff);
                for (j_idx, lk) in chunk.iter().enumerate() {
                    let mut others = [Ext5::ONE, Ext5::ZERO, Ext5::ZERO, Ext5::ZERO, Ext5::ZERO];
                    for (i_idx, m) in msgs.iter().enumerate() {
                        if i_idx != j_idx {
                            others = quint_mul_ref(&others, m);
                        }
                    }
                    let mult = buf[lk.multiplicity as usize];
                    for c in 0..5usize {
                        gc[c] -= others[c] * mult;
                    }
                }
                for &g_elem in &gc {
                    comp = comp * alpha + g_elem;
                }
            }

            // `quotientValue`:
            let qrow = &proof.quotient_opened[pos][0];
            let qd = circ.quotient_degree();
            let mut quot = Ext5::ZERO;
            let mut zpn_pow = Ext5::ONE;
            for chunk_i in 0..qd {
                quot += zpn_pow * from_ext_basis_5(&qrow[chunk_i * 5..(chunk_i + 1) * 5]);
                zpn_pow *= zeta_pow_n;
            }
            if comp * inv_van != quot {
                return Err(err());
            }
        }

        total_logup += *proof.intermediate_accumulators.last().unwrap();
    }

    if total_logup != Ext5::ZERO {
        return Err(err());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn v7_claim_digest_framed_rejects_row_split_and_empty_row_collisions() {
        let a = vec![vec![Val::new(1), Val::new(2)], vec![Val::new(3)]];
        let b = vec![vec![Val::new(1)], vec![Val::new(2), Val::new(3)]];
        let c = vec![vec![Val::new(1), Val::new(2), Val::new(3)]];
        let d_a = v7_claim_digest_64_from_claims(&a);
        let d_b = v7_claim_digest_64_from_claims(&b);
        let d_c = v7_claim_digest_64_from_claims(&c);
        assert_ne!(d_a, d_b, "row-split [[1,2],[3]] vs [[1],[2,3]] MUST NOT collide");
        assert_ne!(d_a, d_c, "row-split [[1,2],[3]] vs [[1,2,3]] MUST NOT collide");
        assert_ne!(d_b, d_c, "row-split [[1],[2,3]] vs [[1,2,3]] MUST NOT collide");

        let d_empty = v7_claim_digest_64_from_claims(&[]);
        let d_one_empty = v7_claim_digest_64_from_claims(&[vec![]]);
        assert_ne!(d_empty, d_one_empty, "[] vs [[]] MUST NOT collide");

        // Single-row helper matches 1-row claims digest identically.
        assert_eq!(
            v7_claim_digest_64_from_row(&[Val::new(1), Val::new(2), Val::new(3)]),
            d_c
        );

        // Domain separation from DOM_V7_VK on identical preimage bytes.
        let bytes_a = encode_v7_claims_bytes(&a);
        assert_eq!(blake2b_domain_personal(DOM_V7_CLAIM), *b"ix/v7/claim/dig\0");
        assert_ne!(d_a, hash_v7_domain(DOM_V7_VK, &bytes_a));

        // Exact bincode Vec<Vec<u64>> framing layout check.
        let mut expected = Vec::new();
        for w in [2u64, 2, 1, 2, 1, 3] {
            expected.extend_from_slice(&w.to_le_bytes());
        }
        assert_eq!(bytes_a, expected);
    }
}

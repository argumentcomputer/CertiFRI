//! CPU adapter from a transparent v7 batch to the existing Hop 3 verifier AIR.
//!
//! The caller supplies the trusted VK authentication pin and original claim.
//! A successful trace still needs an outer prover and its own certificate.
//! The separate interpreter-only measurement path never returns AIR columns.

use std::collections::BTreeMap;

use p3_field::PrimeCharacteristicRing;

use crate::field_ext5::{
    Digest64, Ext5, Val, bytes_to_digest64, digest64_to_bytes, val_from_le_bytes,
};
use crate::gadgets::{AIR_BANKS, AIR_NUM_COLS, XOR_LUT_MACRO_ROWS};
use crate::hop3_v7_aggr_air::{
    AGGREGATION_V7_A_VK64_HEX, AGGREGATION_V7_C_VK64_HEX_OPT, HOP25_TILING2_V7_A_VK64_HEX,
    HOP25_TILING2_V7_C_VK64_HEX_OPT, Hop3V7AggrAir, build_prog_verify_batch_v7,
    build_prog_verify_batch_v7_akita, digest64_from_hex, encode_hop3_witness_tapes,
    v7_claim_digest64,
};
use crate::micro_vm::{
    compile_micro_vm_trace_to_air, count_micro_vm, estimate_micro_vm_macro_rows, run_micro_vm,
};
use crate::v7_wire::{
    DecodedV7System, V7PinnedBatchProof, decode_v7_key_bytes, decode_v7_pinned_batch_proof,
};
use crate::wire::{EXT_DEGREE_FP5, IX_VERSION, WireError};

#[path = "akita_wide.rs"]
pub mod wide;

const CLAIM_WORDS: usize = 18;
const NARROW_WORDS: usize = 20;
const HEADER_LEN: usize = 141;
const MAX_AIR_STEPS: usize = (1 << 24) - 1;
const MAX_TRACE_LOG_N: usize = 27;
const PINNED_ROM_CIRCUITS: usize = 32;

/// CPU witness for the unmodified, floor-enforcing Hop 3 ROM.
pub struct AkitaTrace {
    pub air: Hop3V7AggrAir,
    pub cols: Vec<Vec<Val>>,
    pub log_n: usize,
    pub steps: usize,
    /// Compute macro-rows, excluding the final XOR lookup table.
    pub macros: usize,
}

/// Resource measurements from a complete interpreter run.
///
/// The reported dimensions extrapolate the current row layout. An extended
/// program is outside the pinned AIR even when the v7 verifier accepts.
#[derive(Clone, Debug)]
pub struct AkitaExecution {
    /// Underlying v7 AIR rows and lookups, distinct from the verifier ROM.
    pub v7_rows: u64,
    pub v7_lookups: u64,
    pub steps: usize,
    pub macros: usize,
    pub log_n: usize,
    pub memory_cells: usize,
    pub rom_len: usize,
    pub rom_digest: [u8; 64],
    pub runtime_compressions: usize,
    pub coproc_events: usize,
    pub wit_scalars: usize,
    pub wit_ext5s: usize,
    pub messages: usize,
    pub max_message_args: usize,
    pub extended: bool,
    pub air_dimensions_fit: bool,
}

struct Input {
    v7_rows: u64,
    v7_lookups: u64,
    vk_auth: Digest64,
    claim: Digest64,
    extended: bool,
    messages: usize,
    max_message_args: usize,
    scalars: Vec<Val>,
    ext: Vec<Ext5>,
}

fn original_claim(bytes: &[u8]) -> Result<([Val; CLAIM_WORDS], Digest64), WireError> {
    // Bincode Vec<Vec<Goldilocks>> with exactly one row of 18 words.
    if bytes.len() != 16 + 8 * CLAIM_WORDS
        || bytes[..8] != 1u64.to_le_bytes()
        || bytes[8..16] != (CLAIM_WORDS as u64).to_le_bytes()
    {
        return Err(WireError::InvalidEnvelope(
            "expected one canonical 18-word claim",
        ));
    }
    let mut row = [Val::ZERO; CLAIM_WORDS];
    for (v, word) in row.iter_mut().zip(bytes[16..].chunks_exact(8)) {
        *v = val_from_le_bytes(word.try_into().map_err(|_| WireError::ProofExhausted)?)?;
    }
    // Ix hashes the canonical field words without the two length prefixes.
    Ok((row, v7_claim_digest64(&bytes[16..])))
}

// Ix hop25_narrow_claims_from_inner_claims for the pinned FixedHopV7Full
// layout. Only the field words enter the v7 hash, never the bincode lengths.
fn narrow_claim(original: &[u8]) -> Result<[u8; 16 + 8 * NARROW_WORDS], WireError> {
    let (_, digest) = original_claim(original)?;
    let mut out = [0u8; 16 + 8 * NARROW_WORDS];
    out[..8].copy_from_slice(&1u64.to_le_bytes());
    out[8..16].copy_from_slice(&(NARROW_WORDS as u64).to_le_bytes());
    out[16..24].copy_from_slice(&1u64.to_le_bytes()); // request bus
    for (word, limb) in out[24..]
        .chunks_exact_mut(8)
        .zip(digest64_to_bytes(&digest).chunks_exact(4))
    {
        word[..4].copy_from_slice(limb);
    }
    Ok(out)
}

fn paired_auth(root: Digest64) -> Result<Digest64, WireError> {
    if root == digest64_from_hex(AGGREGATION_V7_A_VK64_HEX) {
        return Ok(digest64_from_hex(HOP25_TILING2_V7_A_VK64_HEX));
    }
    if let (Some(c), Some(narrow)) = (
        AGGREGATION_V7_C_VK64_HEX_OPT,
        HOP25_TILING2_V7_C_VK64_HEX_OPT,
    ) && root == digest64_from_hex(c)
    {
        return Ok(digest64_from_hex(narrow));
    }
    Err(WireError::InvalidEnvelope(
        "no pinned Hop 2.5 key for this root",
    ))
}

fn body<'a>(
    batch: &'a [u8],
    sys: &DecodedV7System,
    claim: &Digest64,
) -> Result<&'a [u8], WireError> {
    if let Some(raw) = batch.strip_prefix(b"IXV7AG0\0") {
        return Ok(raw);
    }
    if batch.first() != Some(&0xf9) {
        return Ok(batch);
    }
    let (h, raw) = batch
        .split_at_checked(HEADER_LEN)
        .ok_or(WireError::ProofExhausted)?;
    let p = sys.params;
    if h[..2] != [0xf9, 0]
        || h[2..4] != IX_VERSION
        || h[4] != EXT_DEGREE_FP5
        || usize::from(h[5]) != p.log_blowup
        || usize::from(u16::from_le_bytes([h[6], h[7]])) != p.num_queries
        || usize::from(h[8]) != p.query_pow_bits
        || usize::from(h[9]) != p.max_log_arity
        || usize::from(h[10]) != p.log_final_poly_len
        || h[11] > 1
        || h[12] != 0
        || h[13..77] != digest64_to_bytes(&sys.vk_digest_64)
        || h[77..141] != digest64_to_bytes(claim)
    {
        return Err(WireError::InvalidEnvelope(
            "inconsistent transparent v7 header",
        ));
    }
    Ok(raw)
}

enum Profile {
    Direct,
    DirectSizing,
    FixedCSizing,
    Hop25Sizing,
}

fn check_profile(
    sys: &DecodedV7System,
    proof: &V7PinnedBatchProof,
    expected: &[Val],
    profile: Profile,
) -> Result<(u64, u64), WireError> {
    let invalid = || WireError::InvalidEnvelope("v7 batch outside the one-shard claim profile");
    let [h] = proof.headers.as_slice() else {
        return Err(invalid());
    };
    let [shard] = proof.proofs.as_slice() else {
        return Err(invalid());
    };
    let [claim] = h.claims.as_slice() else {
        return Err(invalid());
    };
    if claim.as_slice() != expected
        || proof.pinned.len() != 1
        || h.active.len() != sys.circuits.len()
        || h.active != shard.active
        || h.log_degrees != shard.log_degrees
        || h.stage1_commit != shard.stage1_commit
        || shard
            .opening_proof
            .commit_pow_witnesses
            .iter()
            .any(|&v| v != Val::ZERO)
    {
        return Err(invalid());
    }
    let lookup_limit = if matches!(profile, Profile::FixedCSizing) {
        if proof.messages.len() > 64 || proof.messages.iter().any(|msg| msg.args.len() > 256) {
            return Err(WireError::InvalidEnvelope(
                "fixed-C message budget exceeded",
            ));
        }
        1u64 << 31
    } else {
        if !proof.messages.is_empty() {
            return Err(WireError::InvalidEnvelope("unexpected batch messages"));
        }
        // The pinned narrow A1d key has 5,487,198,208 lookup rows.
        // Its separate sizing budget never applies to the direct prover.
        if matches!(profile, Profile::Hop25Sizing) {
            1u64 << 33
        } else {
            1u64 << 29
        }
    };

    // Match the dynamic header and lookup row budgets before indexing the
    // witness tapes. Each active fixed circuit must use its committed height.
    let mut degrees = h.log_degrees.iter();
    let mut rows = 0u64;
    let mut lookups = 0u64;
    let max_log = if sys.params.log_blowup == 4 && sys.params.num_queries == 136 {
        27
    } else {
        sys.max_log_degree()
    };
    for (c, active) in sys.circuits.iter().zip(&h.active) {
        if !active {
            if c.preprocessed_height != 0 {
                return Err(invalid());
            }
            continue;
        }
        let k = usize::from(*degrees.next().ok_or_else(invalid)?);
        if !(sys.params.log_final_poly_len..=max_log).contains(&k) {
            return Err(invalid());
        }
        let height = 1u64 << k;
        if c.preprocessed_height != 0 && c.preprocessed_height as u64 != height {
            return Err(invalid());
        }
        rows += height;
        lookups += height * c.lookups.len() as u64;
        if rows > 1 << 30 || lookups > lookup_limit {
            return Err(invalid());
        }
    }
    if rows == 0 || degrees.next().is_some() {
        return Err(invalid());
    }
    Ok((rows, lookups))
}

fn prepare(
    vk: &[u8],
    batch: &[u8],
    claims: &[u8],
    expected_vk_auth: &[u8; 64],
    sizing: bool,
) -> Result<Input, WireError> {
    let (expected, claim) = original_claim(claims)?;
    let auth = bytes_to_digest64(expected_vk_auth);
    let profile = if sizing
        && AGGREGATION_V7_C_VK64_HEX_OPT.is_some_and(|hex| digest64_from_hex(hex) == auth)
    {
        Profile::FixedCSizing
    } else if sizing {
        Profile::DirectSizing
    } else {
        Profile::Direct
    };
    prepare_checked(vk, batch, &expected, claim, auth, profile)
}

fn prepare_checked(
    vk: &[u8],
    batch: &[u8],
    expected: &[Val],
    claim: Digest64,
    vk_auth: Digest64,
    profile: Profile,
) -> Result<Input, WireError> {
    let sys = decode_v7_key_bytes(vk, true)?;
    if vk_auth != sys.vk_auth_digest_64() {
        return Err(WireError::InvalidEnvelope(
            "unexpected v7 VK authentication digest",
        ));
    }
    let raw = body(batch, &sys, &claim)?;
    if !raw.starts_with(&1u64.to_le_bytes()) {
        return Err(WireError::InvalidEnvelope("expected a single v7 header"));
    }
    let proof = decode_v7_pinned_batch_proof(raw)?;
    let extended = sys.circuits.len() > PINNED_ROM_CIRCUITS;
    if extended && matches!(profile, Profile::Direct | Profile::Hop25Sizing) {
        return Err(WireError::InvalidParams(
            "key exceeds pinned Hop 3 ROM circuit capacity",
        ));
    }
    let (v7_rows, v7_lookups) = check_profile(&sys, &proof, expected, profile)?;
    // Includes the host reference verifier, fixed activity and the FRI floor.
    let (scalars, ext) = encode_hop3_witness_tapes(&sys, &proof, true)?;
    let messages = proof.messages.len();
    let max_message_args = proof
        .messages
        .iter()
        .map(|m| m.args.len())
        .max()
        .unwrap_or(0);
    Ok(Input {
        v7_rows,
        v7_lookups,
        vk_auth,
        claim,
        extended,
        messages,
        max_message_args,
        scalars,
        ext,
    })
}

/// A checked witness and the resource counts from executing those exact tapes.
/// Counting does not certify the existing AIR for larger ROMs.
pub struct AkitaTapes {
    pub scalars: Vec<Val>,
    pub extensions: Vec<Ext5>,
    pub execution: AkitaExecution,
}

/// Decode and run once so the PCS receives precisely the consumed witness.
pub fn akita_tapes(
    vk: &[u8],
    batch: &[u8],
    claims: &[u8],
    expected_vk_auth: &[u8; 64],
) -> Result<AkitaTapes, String> {
    let input = prepare(vk, batch, claims, expected_vk_auth, true)
        .map_err(|e| format!("v7 input rejected: {e:?}"))?;
    let execution = measure(&input)?;
    Ok(AkitaTapes {
        scalars: input.scalars,
        extensions: input.ext,
        execution,
    })
}

impl Input {
    fn public_io(&self) -> BTreeMap<u64, [u32; 4]> {
        let mut slots = BTreeMap::new();
        for (i, digest) in [self.vk_auth, self.claim].iter().enumerate() {
            for (j, pair) in digest.chunks_exact(2).enumerate() {
                slots.insert(
                    (4 * i + j) as u64,
                    [
                        pair[0] as u32,
                        (pair[0] >> 32) as u32,
                        pair[1] as u32,
                        (pair[1] >> 32) as u32,
                    ],
                );
            }
        }
        slots
    }
}

fn trace_log_n(macros: usize) -> Result<usize, WireError> {
    macros
        .checked_add(XOR_LUT_MACRO_ROWS)
        .and_then(|n| n.checked_mul(AIR_BANKS))
        .and_then(usize::checked_next_power_of_two)
        .map(|n| (n.ilog2() as usize).max(15))
        .ok_or(WireError::InvalidParams("Hop 3 trace size overflow"))
}

/// Validate a raw, IXV7AG0-prefixed or transparent F9 00 batch against
/// independent inputs, run the verifier once, then materialize its witness.
/// The wire-format and public input checks precede any trace allocation.
pub fn build_akita_trace(
    vk: &[u8],
    batch: &[u8],
    claims: &[u8],
    expected_vk_auth: &[u8; 64],
) -> Result<AkitaTrace, WireError> {
    let input = prepare(vk, batch, claims, expected_vk_auth, false)?;
    let air = Hop3V7AggrAir::new(input.vk_auth, input.claim, true);
    let trace = run_micro_vm(
        &air.compiled.prog,
        &input.public_io(),
        &input.scalars,
        &input.ext,
        air.compiled.mem_size,
        MAX_AIR_STEPS,
    )
    .map_err(|_| WireError::Hop4ConstraintMismatch)?;
    if trace.wit_scalars_consumed != input.scalars.len()
        || trace.wit_ext5s_consumed != input.ext.len()
    {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    drop(input);
    let steps = trace.steps.len();
    let macros = estimate_micro_vm_macro_rows(&air.compiled.prog, &trace);
    let log_n = trace_log_n(macros)?;
    if log_n > MAX_TRACE_LOG_N {
        return Err(WireError::InvalidParams(
            "trace exceeds the largest Hop 3 AIR tier",
        ));
    }
    let cols = compile_micro_vm_trace_to_air(&air.compiled.prog, &trace, log_n);
    if cols.len() != AIR_NUM_COLS || cols.iter().any(|c| c.len() != 1usize << log_n) {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    Ok(AkitaTrace {
        air,
        cols,
        log_n,
        steps,
        macros,
    })
}

/// Run the same verifier instructions in counting mode. Larger aggregation
/// keys select a separate ROM with wider RAM. A successful measurement does
/// not imply any AIR, compression, privacy or QROM certificate.
pub fn measure_akita_execution(
    vk: &[u8],
    batch: &[u8],
    claims: &[u8],
    expected_vk_auth: &[u8; 64],
) -> Result<AkitaExecution, String> {
    Ok(akita_tapes(vk, batch, claims, expected_vk_auth)?.execution)
}

/// Size the pinned A1d Hop 2.5 boundary under the original Ix root claim.
/// Both key identities come from the manifest pairs. This only returns
/// counts and never admits a 20-word statement to the direct prover.
pub fn measure_hop25_execution(
    root_vk: &[u8],
    root_claims: &[u8],
    narrow_vk: &[u8],
    envelope: &[u8],
    claims: &[u8],
) -> Result<AkitaExecution, String> {
    let checked = prepare_hop25(root_vk, root_claims, narrow_vk, envelope, claims)
        .map_err(|e| format!("Hop 2.5 input rejected: {e:?}"))?;
    measure(&checked)
}

fn prepare_hop25(
    root_vk: &[u8],
    root_claims: &[u8],
    narrow_vk: &[u8],
    envelope: &[u8],
    claims: &[u8],
) -> Result<Input, WireError> {
    let root = decode_v7_key_bytes(root_vk, true)?.vk_auth_digest_64();
    let auth = paired_auth(root)?;
    let expected = narrow_claim(root_claims)?;
    if claims != expected || !envelope.starts_with(&[0xf9, 0]) {
        return Err(WireError::InvalidEnvelope(
            "expected derived Hop 2.5 claim and F9 00",
        ));
    }
    let mut row = [Val::ZERO; NARROW_WORDS];
    for (value, word) in row.iter_mut().zip(expected[16..].chunks_exact(8)) {
        *value = val_from_le_bytes(word.try_into().map_err(|_| WireError::ProofExhausted)?)?;
    }
    prepare_checked(
        narrow_vk,
        envelope,
        &row,
        v7_claim_digest64(&expected[16..]),
        auth,
        Profile::Hop25Sizing,
    )
}

fn measure(input: &Input) -> Result<AkitaExecution, String> {
    let program = if input.extended {
        build_prog_verify_batch_v7_akita()
    } else {
        build_prog_verify_batch_v7(true)
    };
    let counts = count_micro_vm(
        &program.prog,
        &input.public_io(),
        &input.scalars,
        &input.ext,
        program.mem_size,
        u32::MAX as usize,
    )?;
    let log_n = trace_log_n(counts.compute_macro_rows).map_err(|e| format!("{e:?}"))?;
    Ok(AkitaExecution {
        v7_rows: input.v7_rows,
        v7_lookups: input.v7_lookups,
        steps: counts.steps,
        macros: counts.compute_macro_rows,
        log_n,
        memory_cells: program.mem_size,
        rom_len: program.prog.len(),
        rom_digest: digest64_to_bytes(&program.prog_rom_digest_64),
        runtime_compressions: counts.runtime_compressions,
        coproc_events: counts.coproc_events,
        wit_scalars: input.scalars.len(),
        wit_ext5s: input.ext.len(),
        messages: input.messages,
        max_message_args: input.max_message_args,
        extended: input.extended,
        air_dimensions_fit: !input.extended
            && program.mem_size <= 65536
            && counts.steps <= MAX_AIR_STEPS
            && log_n <= MAX_TRACE_LOG_N,
    })
}

#[cfg(test)]
#[path = "akita_cut_tests.rs"]
mod cuts;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_ext5::GOLDILOCKS_ORDER;
    use crate::hop3_v7_aggr_air::{
        HOP3_CDHZ25_MEM_SIZE, HOP3_CDHZ25_PROG_ROM_DIGEST64_HEX, HOP3_CDHZ25_PROG_ROM_LEN,
    };
    use crate::micro_vm::{ProgramBuilder, SPLIT_MODE_BYTE};
    use crate::v7_wire::V7FriParams;

    #[test]
    fn hop25_derives_exact_little_endian_claim_and_pinned_key_pair() {
        let mut original = [0u8; 160];
        original[0] = 1;
        original[8] = 18;
        let encoded = narrow_claim(&original).unwrap();
        let mut expected = vec![1u64, 20, 1];
        for x in v7_claim_digest64(&original[16..]) {
            expected.extend([x & 0xffff_ffff, x >> 32]);
        }
        expected.extend([0, 0, 0]);
        assert_eq!(
            encoded.as_slice(),
            expected
                .into_iter()
                .flat_map(u64::to_le_bytes)
                .collect::<Vec<_>>()
        );
        assert!(original_claim(&encoded).is_err());
        original[16] = 1;
        assert_ne!(encoded, narrow_claim(&original).unwrap());
        original[16..24].copy_from_slice(&GOLDILOCKS_ORDER.to_le_bytes());
        assert!(narrow_claim(&original).is_err());
        let a = digest64_from_hex(AGGREGATION_V7_A_VK64_HEX);
        let c = digest64_from_hex(AGGREGATION_V7_C_VK64_HEX_OPT.unwrap());
        assert_eq!(
            paired_auth(a).unwrap(),
            digest64_from_hex(HOP25_TILING2_V7_A_VK64_HEX)
        );
        assert_eq!(
            paired_auth(c).unwrap(),
            digest64_from_hex(HOP25_TILING2_V7_C_VK64_HEX_OPT.unwrap())
        );
        assert_ne!(paired_auth(a).unwrap(), paired_auth(c).unwrap());
        assert!(paired_auth([0; 8]).is_err());
        assert!(paired_auth(paired_auth(a).unwrap()).is_err());
    }

    #[test]
    fn claim_shape_and_canonical_words() {
        let mut claims = [0u8; 160];
        claims[0] = 1;
        claims[8] = 18;
        claims[16..24].copy_from_slice(&(GOLDILOCKS_ORDER - 1).to_le_bytes());
        let (row, pin) = original_claim(&claims).unwrap();
        assert_eq!(row[0], Val::new(GOLDILOCKS_ORDER - 1));
        assert_eq!(pin, v7_claim_digest64(&claims[16..]));
        assert_ne!(pin, v7_claim_digest64(&claims));
        assert!(original_claim(&claims[..159]).is_err());
        for i in [0, 8] {
            claims[i] ^= 1;
            assert!(original_claim(&claims).is_err());
            claims[i] ^= 1;
        }
        claims[16..24].copy_from_slice(&GOLDILOCKS_ORDER.to_le_bytes());
        assert!(original_claim(&claims).is_err());
    }

    #[test]
    fn v7_header_binds_the_embedded_key_and_claim() {
        let sys = DecodedV7System {
            params: V7FriParams {
                log_blowup: 3,
                cap_height: 0,
                log_final_poly_len: 8,
                max_log_arity: 4,
                num_queries: 187,
                commit_pow_bits: 0,
                query_pow_bits: 28,
                stage_1_pinning: true,
            },
            vk_digest_64: [11; 8],
            circuits: vec![],
            user_max_degrees: vec![],
            preprocessed_commit: None,
            preprocessed_indices: vec![],
        };
        let claim = [22; 8];
        let mut envelope = vec![0xf9, 0, 0, 6, 5, 3, 187, 0, 28, 4, 8, 0, 0];
        envelope.extend_from_slice(&digest64_to_bytes(&sys.vk_digest_64));
        envelope.extend_from_slice(&digest64_to_bytes(&claim));
        let raw = 1u64.to_le_bytes();
        envelope.extend_from_slice(&raw);
        assert_eq!(body(&envelope, &sys, &claim).unwrap(), &raw);
        assert_eq!(body(&raw, &sys, &claim).unwrap(), &raw);
        let mut aggregate = b"IXV7AG0\0".to_vec();
        aggregate.extend_from_slice(&raw);
        assert_eq!(body(&aggregate, &sys, &claim).unwrap(), &raw);
        assert!(body(&envelope[..140], &sys, &claim).is_err());
        envelope[11] = 1;
        assert_eq!(body(&envelope, &sys, &claim).unwrap(), &raw);
        for i in 1..HEADER_LEN {
            envelope[i] ^= 2;
            assert!(body(&envelope, &sys, &claim).is_err(), "offset {i}");
            envelope[i] ^= 2;
        }
    }

    #[test]
    fn sizing_includes_lookup_rows_and_four_banks() {
        let limit = (1 << 20) - XOR_LUT_MACRO_ROWS;
        assert_eq!(trace_log_n(0).unwrap(), 15);
        assert_eq!(trace_log_n(limit).unwrap(), 22);
        assert_eq!(trace_log_n(limit + 1).unwrap(), 23);
        assert!(trace_log_n(usize::MAX).is_err());
    }

    #[test]
    fn counting_mode_preserves_acceptance_and_cost() {
        let mut pb = ProgramBuilder::new();
        pb.read_wit_scalar();
        pb.split_u64(SPLIT_MODE_BYTE);
        pb.halt_accept();
        let program = pb.finish();
        let io = BTreeMap::new();
        let words = [Val::new(257)];
        let trace = run_micro_vm(&program, &io, &words, &[], 128, 8).unwrap();
        let count = count_micro_vm(&program, &io, &words, &[], 128, 8).unwrap();
        assert_eq!(count.steps, trace.steps.len());
        assert_eq!(count.coproc_events, trace.coproc_events.len());
        assert_eq!(
            count.compute_macro_rows,
            estimate_micro_vm_macro_rows(&program, &trace)
        );
        assert!(count_micro_vm(&program, &io, &[], &[], 128, 8).is_err());
        assert!(count_micro_vm(&program, &io, &[Val::ZERO], &[], 128, 8).is_err());
        assert!(count_micro_vm(&program, &io, &[Val::ONE; 2], &[], 128, 8).is_err());
        assert!(count_micro_vm(&program, &io, &words, &[], 128, 2).is_err());
    }

    #[test]
    fn sizing_rom_is_distinct_and_pinned_rom_stays_fixed() {
        let original = build_prog_verify_batch_v7(true);
        let larger = build_prog_verify_batch_v7_akita();
        assert_eq!(
            original.prog_rom_digest_64,
            digest64_from_hex(HOP3_CDHZ25_PROG_ROM_DIGEST64_HEX)
        );
        assert_eq!(original.mem_size, HOP3_CDHZ25_MEM_SIZE);
        assert_eq!(original.prog.len(), HOP3_CDHZ25_PROG_ROM_LEN);
        assert_eq!(original.prog.len(), larger.prog.len());
        assert_ne!(original.prog_rom_digest_64, larger.prog_rom_digest_64);
        assert!(larger.mem_size > 65536);
        assert!(larger.enforce_cdhz25_floor);
    }
}

//! Transparent v7 profile admission at the key and batch boundaries.

use p3_field::PrimeCharacteristicRing;
use whir_prover::v7_wire::{V7FriProof, V7ShardHeader, V7ShardProofWire, compute_v7_vk_digest_64};
use whir_prover::{
    DecodedV7System, Ext5, V7FriParams, V7KeyCircuit, V7Node, V7PinnedBatchProof, Val, WireError,
    decode_v7_key_bytes, encode_v7_key_bytes, verify_v7_batch_ref,
};

fn profile(log_blowup: usize, max_log_arity: usize, num_queries: usize) -> V7FriParams {
    V7FriParams {
        log_blowup,
        cap_height: 0,
        log_final_poly_len: 8,
        max_log_arity,
        num_queries,
        commit_pow_bits: 0,
        query_pow_bits: 28,
        stage_1_pinning: true,
    }
}

fn key_bytes(params: V7FriParams, height: usize) -> Vec<u8> {
    let fixed = height != 0;
    let circuits = vec![V7KeyCircuit {
        main_width: 1,
        preprocessed_width: usize::from(fixed),
        preprocessed_height: height,
        max_constraint_degree: 1,
        lookup_group_size: 1,
        lookup_prefix_len: 1,
        nodes: vec![V7Node::Const(Val::ZERO)],
        zeros: vec![0],
        lookups: vec![],
    }];
    encode_v7_key_bytes(&DecodedV7System {
        params,
        vk_digest_64: compute_v7_vk_digest_64(&circuits, &[0]),
        circuits,
        user_max_degrees: vec![0],
        preprocessed_commit: fixed.then_some([0; 8]),
        preprocessed_indices: vec![fixed.then_some(0)],
    })
}

// Deliberately stop at the next shape check. No large trace or valid opening
// is required to distinguish the inclusive boundary from a rejected degree.
fn batch_prefix(ld: u8) -> V7PinnedBatchProof {
    V7PinnedBatchProof {
        headers: vec![V7ShardHeader {
            active: vec![true],
            stage1_commit: [0; 8],
            log_degrees: vec![ld],
            claims: vec![],
        }],
        messages: vec![],
        proofs: vec![V7ShardProofWire {
            active: vec![true],
            stage1_commit: [0; 8],
            stage2_commit: [0; 8],
            quotient_commit: [0; 8],
            intermediate_accumulators: vec![Ext5::ZERO],
            log_degrees: vec![ld],
            opening_proof: V7FriProof {
                commit_phase_commits: vec![],
                commit_pow_witnesses: vec![],
                input_openings: vec![],
                commit_phase_openings: vec![],
                final_poly: vec![],
                query_pow_witness: Val::ZERO,
            },
            quotient_opened: vec![vec![]],
            preprocessed_opened: vec![],
            stage1_opened: vec![vec![]],
            stage2_opened: vec![vec![]],
        }],
        pinned: vec![vec![vec![Ext5::ZERO]]],
    }
}

#[test]
fn transparent_profile_degree_boundaries() {
    for (lb, arity, queries, cap) in [
        (3, 3, 187, 25u8),
        (3, 4, 188, 25),
        (4, 3, 136, 23),
        (4, 3, 142, 23),
        (4, 4, 143, 23),
    ] {
        let params = profile(lb, arity, queries);
        decode_v7_key_bytes(&key_bytes(params, 1 << cap), true).unwrap();
        assert_eq!(
            decode_v7_key_bytes(&key_bytes(params, 1 << (cap + 1)), true).unwrap_err(),
            WireError::InvalidEnvelope("v7 preprocessed height exceeds transparent degree cap")
        );
        for strict in [true, false] {
            let sys = decode_v7_key_bytes(&key_bytes(params, 0), strict).unwrap();
            assert_eq!(sys.max_log_degree(), usize::from(cap));
            assert_eq!(
                verify_v7_batch_ref(&sys, &batch_prefix(cap)),
                Err(WireError::InvalidEnvelope("stage1_opened shape mismatch"))
            );
            assert_eq!(
                verify_v7_batch_ref(&sys, &batch_prefix(cap + 1)),
                Err(WireError::InvalidEnvelope("invalid shard circuit log_degree"))
            );
        }
    }
}

#[test]
fn batch_header_and_proof_must_agree_before_degree_use() {
    let sys = decode_v7_key_bytes(&key_bytes(profile(3, 3, 187), 0), true).unwrap();
    let mut mismatch = batch_prefix(25);
    mismatch.proofs[0].log_degrees[0] = 26;
    assert_eq!(
        verify_v7_batch_ref(&sys, &mismatch),
        Err(WireError::Hop4ConstraintMismatch)
    );
    let mut wrong_mask = batch_prefix(25);
    wrong_mask.headers[0].active = vec![false, true];
    wrong_mask.proofs[0].active = vec![false, true];
    assert_eq!(
        verify_v7_batch_ref(&sys, &wrong_mask),
        Err(WireError::Hop4ConstraintMismatch)
    );
}

#[test]
fn small_cpu_profiles_keep_their_geometry_only_in_non_production_mode() {
    for lb in [2, 3, 4] {
        let params = V7FriParams {
            query_pow_bits: 0,
            log_final_poly_len: 2,
            ..profile(lb, 2, 2)
        };
        let key = key_bytes(params, 0);
        assert!(decode_v7_key_bytes(&key, true).is_err());
        let sys = decode_v7_key_bytes(&key, false).unwrap();
        assert_eq!(sys.max_log_degree(), 32 - lb);
    }
}

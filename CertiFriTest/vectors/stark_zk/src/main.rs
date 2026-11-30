//! Generator of the `v6-zk` STARK test vectors read by the Lean tests of
//! `CertiFri.Stark.verifyZk` (`CertiFriTest/Stark/Zk*.lean`).
//!
//! For each case it proves a statement with multi-stark's prover under
//! `GoldilocksBlake3V6ZkConfig` (2x odd-coset hiding PCS, 16-byte leaf salts,
//! `W_R = 4` randomizer columns, masked accumulators, tensor FRI batching),
//! checks the proof with multi-stark's own verifier, replays the transcript up
//! to the out-of-domain point, applies every named tamper of `TAMPERS` and
//! records multi-stark's verdict on each, and writes everything as JSON.
//!
//! The proofs are randomized (hiding), so a run does not reproduce the files
//! byte for byte; the verdicts and the challenges are recomputed by the Lean
//! side from the file alone.
//!
//! `cargo run --release -- --out <dir> [case ...]` writes `<dir>/<case>.json`;
//! with no case, every case.

mod circuits;
mod encode;
mod json;

use std::path::PathBuf;

use multi_stark::config::{ProofConfig, TranscriptMode};
use multi_stark::p3_field::PrimeCharacteristicRing;
use multi_stark::p3_matrix::dense::RowMajorMatrix;
use multi_stark::prover::{Proof, observe_claims, sample_lookup_challenges};
use multi_stark::system::{CircuitInputs, System, SystemWitness};
use multi_stark::traits::Transcript;
use multi_stark::types::{
    CommitmentParameters, ExtVal3, FriParameters, GoldilocksBlake3V6ZkConfig as Cfg, Val,
};
use p3_symmetric::MerkleCap;

use encode::{Commitment, j_claims, j_ext, j_proof, j_system, root};
use json::Json;

#[derive(Clone, Copy, Debug)]
struct Params {
    log_blowup: usize,
    log_final_poly_len: usize,
    max_log_arity: usize,
    num_queries: usize,
    commit_pow: usize,
    query_pow: usize,
}

impl Params {
    /// `FriParams.ultraCompact400KBZk` (Endpoint 1 `--compact`).
    const ULTRA_COMPACT_400KB_ZK: Self = Self {
        log_blowup: 4,
        log_final_poly_len: 8,
        max_log_arity: 3,
        num_queries: 55,
        commit_pow: 0,
        query_pow: 30,
    };
    /// `FriParams.compact400KBBalanced` (Endpoint 1 default).
    const COMPACT_400KB_BALANCED: Self = Self {
        log_blowup: 4,
        log_final_poly_len: 8,
        max_log_arity: 3,
        num_queries: 58,
        commit_pow: 0,
        query_pow: 28,
    };

    fn config(self) -> Cfg {
        Cfg::new(
            CommitmentParameters { log_blowup: self.log_blowup, cap_height: 0 },
            FriParameters {
                log_final_poly_len: self.log_final_poly_len,
                max_log_arity: self.max_log_arity,
                num_queries: self.num_queries,
                commit_proof_of_work_bits: self.commit_pow,
                query_proof_of_work_bits: self.query_pow,
            },
        )
    }
}

struct Case {
    name: &'static str,
    note: &'static str,
    params: Params,
    circuits: Vec<CircuitInputs<Val>>,
    traces: Vec<RowMajorMatrix<Val>>,
    claims: Vec<Vec<Val>>,
}

fn cases() -> Vec<Case> {
    let mut out = Vec::new();
    // Small: binary folding, constant final polynomial, no grinding, 32 rows.
    {
        let (traces, claims) = circuits::private_sum_witness(32, 500, 11);
        out.push(Case {
            name: "zk_single_small",
            note: "1 circuit, no preprocessed trace, 32 rows; lb 2, mla 1, lfp 0, q 6, no PoW",
            params: Params {
                log_blowup: 2,
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries: 6,
                commit_pow: 0,
                query_pow: 0,
            },
            circuits: circuits::private_sum(32),
            traces,
            claims,
        });
    }
    // Multi-circuit with masked accumulators, mixed heights, grouped lookups,
    // extension constraints, 4-ary folding and grinding.
    {
        let (traces, claims) = circuits::multi_witness(256, 256, 128, true, 7);
        out.push(Case {
            name: "zk_multi",
            note: "4 circuits all active (masked accumulators), heights 256/256/256/128; lb 2, mla 2, lfp 1, q 16, cpow 1, qpow 3",
            params: Params {
                log_blowup: 2,
                log_final_poly_len: 1,
                max_log_arity: 2,
                num_queries: 16,
                commit_pow: 1,
                query_pow: 3,
            },
            circuits: circuits::multi(2, 256, 256),
            traces,
            claims,
        });
    }
    // The same system with the auxiliary table inactive: three active circuits,
    // an inactive preprocessed trace opened at zeta alone.
    {
        let (traces, claims) = circuits::multi_witness(256, 256, 128, false, 3);
        out.push(Case {
            name: "zk_multi_sparse",
            note: "4 circuits, circuit 1 inactive (3 masked), heights 256/-/256/128; lb 2, mla 2, lfp 1, q 16, cpow 1, qpow 3",
            params: Params {
                log_blowup: 2,
                log_final_poly_len: 1,
                max_log_arity: 2,
                num_queries: 16,
                commit_pow: 1,
                query_pow: 3,
            },
            circuits: circuits::multi(2, 256, 256),
            traces,
            claims,
        });
    }
    // The Endpoint 1 profiles on a one-circuit preprocessed system.
    for (name, note, params) in [
        (
            "zk_ep1_ultra",
            "Endpoint 1 ultraCompact400KBZk: 1 circuit with preprocessed trace, 2^12 rows; lb 4, mla 3, lfp 8, q 55, cpow 0, qpow 30",
            Params::ULTRA_COMPACT_400KB_ZK,
        ),
        (
            "zk_ep1_balanced",
            "Endpoint 1 compact400KBBalanced (v6-zk variant of the default): 1 circuit with preprocessed trace, 2^12 rows; lb 4, mla 3, lfp 8, q 58, cpow 0, qpow 28",
            Params::COMPACT_400KB_BALANCED,
        ),
    ] {
        let rows = 1 << 12;
        let (traces, claims) = circuits::ep1_like_witness(rows, 1_000_003, 5);
        out.push(Case { name, note, params, circuits: circuits::ep1_like(rows), traces, claims });
    }
    out
}

/// The challenges up to the out-of-domain point, replayed with multi-stark's
/// public transcript helpers (`System::verify_multiple_claims`).
fn replay(system: &System<Cfg>, claims: &[&[Val]], proof: &Proof<Cfg>) -> [ExtVal3; 4] {
    let mut ch = system.config.initialise_challenger_for_mode(TranscriptMode::Single);
    system.observe_shape(&mut ch);
    for &a in &proof.active {
        ch.observe_field(Val::from_bool(a));
    }
    if let Some(c) = &system.preprocessed_commit {
        ch.observe_commitment(c.clone());
    }
    ch.observe_commitment(proof.commitments.stage_1_trace.clone());
    for &d in &proof.log_degrees {
        ch.observe_field(Val::from_u8(d));
    }
    observe_claims::<Cfg>(&mut ch, claims);
    let (beta, gamma) = sample_lookup_challenges::<Cfg>(&mut ch);
    ch.observe_commitment(proof.commitments.stage_2_trace.clone());
    for acc in &proof.intermediate_accumulators {
        ch.observe_challenge(*acc);
    }
    let alpha: ExtVal3 = ch.sample_challenge();
    ch.observe_commitment(proof.commitments.quotient_chunks.clone());
    let zeta: ExtVal3 = ch.sample_challenge();
    [beta, gamma, alpha, zeta]
}

fn flip_root(c: &Commitment) -> Commitment {
    let mut r = root(c);
    r[0] ^= 1;
    MerkleCap::new(vec![r])
}

/// The named tampers. The Lean tests apply the same names with the same
/// meaning (`CertiFriTest/Stark/ZkVector.lean`, `tamper`). `None`: the tamper
/// does not apply to this proof.
fn tamper(name: &str, claims: &mut Vec<Vec<Val>>, proof: &mut Proof<Cfg>) -> Option<()> {
    let one = ExtVal3::ONE;
    let num_active = proof.log_degrees.len();
    let fri = &mut proof.opening_proof;
    match name {
        "claim" => *claims.first_mut()?.last_mut()? += Val::ONE,
        "accumulator" => *proof.intermediate_accumulators.first_mut()? += one,
        "log_degree" => *proof.log_degrees.first_mut()? += 1,
        "active" => {
            let a = proof.active.iter_mut().find(|a| !**a)?;
            *a = true;
        }
        "stage1_commit" => proof.commitments.stage_1_trace = flip_root(&proof.commitments.stage_1_trace),
        "stage2_commit" => proof.commitments.stage_2_trace = flip_root(&proof.commitments.stage_2_trace),
        "quotient_commit" => {
            proof.commitments.quotient_chunks = flip_root(&proof.commitments.quotient_chunks)
        }
        "stage1_opened" => *proof.stage_1_opened_values.first_mut()?.first_mut()?.first_mut()? += one,
        "stage1_opened_next" => *proof.stage_1_opened_values.first_mut()?.get_mut(1)?.first_mut()? += one,
        "stage2_opened" => *proof.stage_2_opened_values.first_mut()?.get_mut(1)?.first_mut()? += one,
        "mask_opened" => {
            *proof.stage_2_opened_values.get_mut(num_active)?.first_mut()?.first_mut()? += one
        }
        "quotient_opened" => *proof.quotient_opened_values.first_mut()?.first_mut()?.last_mut()? += one,
        "randomizer_opened" => {
            *proof.quotient_opened_values.get_mut(num_active)?.first_mut()?.first_mut()? += one
        }
        "preprocessed_opened" => {
            *proof.preprocessed_opened_values.as_mut()?.first_mut()?.first_mut()?.first_mut()? += one
        }
        "input_value" => *fri.input_openings.first_mut()?.opened_values.first_mut()?.first_mut()?.first_mut()? += Val::ONE,
        "quotient_input_value" => {
            *fri.input_openings.get_mut(2)?.opened_values.first_mut()?.last_mut()?.first_mut()? += Val::ONE
        }
        "input_salt" => fri.input_openings.first_mut()?.opening_proof.salts.first_mut()?.first_mut()?[0] ^= 1,
        "input_salt_extra" => fri.input_openings.first_mut()?.opening_proof.salts.first_mut()?.push([0; 16]),
        "input_sibling" => fri.input_openings.first_mut()?.opening_proof.pruned.sibling_hashes.first_mut()?[0] ^= 1,
        "fri_salt" => fri.commit_phase_openings.first_mut()?.opening_proof.salts.first_mut()?.first_mut()?[0] ^= 1,
        "fri_sibling_value" => *fri.commit_phase_openings.first_mut()?.sibling_values.first_mut()?.first_mut()? += one,
        "fri_commit" => {
            let c = fri.commit_phase_commits.first_mut()?;
            *c = flip_root(c);
        }
        "final_poly" => *fri.final_poly.first_mut()? += one,
        "query_pow" => fri.query_pow_witness += Val::ONE,
        "commit_pow" => *fri.commit_pow_witnesses.first_mut()? += Val::ONE,
        _ => panic!("unknown tamper {name}"),
    }
    Some(())
}

const TAMPERS: &[&str] = &[
    "claim",
    "accumulator",
    "log_degree",
    "active",
    "stage1_commit",
    "stage2_commit",
    "quotient_commit",
    "stage1_opened",
    "stage1_opened_next",
    "stage2_opened",
    "mask_opened",
    "quotient_opened",
    "randomizer_opened",
    "preprocessed_opened",
    "input_value",
    "quotient_input_value",
    "input_salt",
    "input_salt_extra",
    "input_sibling",
    "fri_salt",
    "fri_sibling_value",
    "fri_commit",
    "final_poly",
    "query_pow",
    "commit_pow",
];

fn run(case: Case) -> Json {
    let (system, key) = System::new(case.params.config(), case.circuits);
    let claim_refs: Vec<&[Val]> = case.claims.iter().map(Vec::as_slice).collect();
    let witness = SystemWitness::from_stage_1(case.traces, &system);
    let t0 = std::time::Instant::now();
    let proof = system.prove_multiple_claims(&key, &claim_refs, witness);
    let prove_ms = t0.elapsed().as_millis();
    let t1 = std::time::Instant::now();
    system
        .verify_multiple_claims(&claim_refs, &proof)
        .unwrap_or_else(|e| panic!("{}: multi-stark rejects its own proof: {e:?}", case.name));
    let verify_us = t1.elapsed().as_micros();
    let [beta, gamma, alpha, zeta] = replay(&system, &claim_refs, &proof);
    let mut verdicts = Vec::new();
    for &name in TAMPERS {
        let mut claims = case.claims.clone();
        let mut tampered = proof.clone();
        if tamper(name, &mut claims, &mut tampered).is_none() {
            continue;
        }
        let refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
        let accepts = system.verify_multiple_claims(&refs, &tampered).is_ok();
        verdicts.push(Json::Obj(vec![("tamper", Json::str(name)), ("accepts", Json::Bool(accepts))]));
    }
    let bytes = proof.to_bytes().expect("bincode");
    eprintln!(
        "{}: prove {} ms, verify {} us, bincode {} bytes, {} tampers",
        case.name,
        prove_ms,
        verify_us,
        bytes.len(),
        verdicts.len()
    );
    Json::Obj(vec![
        ("name", Json::str(case.name)),
        ("note", Json::str(case.note)),
        ("system", j_system(&system)),
        ("claims", j_claims(&case.claims)),
        ("proof", j_proof(&proof)),
        (
            "debug",
            Json::Obj(vec![
                ("lookup_challenge", j_ext(beta)),
                ("fingerprint_challenge", j_ext(gamma)),
                ("constraint_challenge", j_ext(alpha)),
                ("zeta", j_ext(zeta)),
                ("bincode_len", Json::num(bytes.len())),
                ("vk_digest_hex", Json::str(&hex(&system.vk_digest))),
            ]),
        ),
        ("tampers", Json::Arr(verdicts)),
    ])
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mut out_dir = PathBuf::from(".");
    let mut wanted: Vec<String> = Vec::new();
    while let Some(a) = args.next() {
        if a == "--out" {
            out_dir = PathBuf::from(args.next().expect("--out <dir>"));
        } else {
            wanted.push(a);
        }
    }
    std::fs::create_dir_all(&out_dir).expect("create output directory");
    for case in cases() {
        if !wanted.is_empty() && !wanted.iter().any(|w| w == case.name) {
            continue;
        }
        let name = case.name;
        let json = run(case);
        let path = out_dir.join(format!("{name}.json"));
        std::fs::write(&path, json.to_file_text()).expect("write vector");
        eprintln!("wrote {}", path.display());
    }
}

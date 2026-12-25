//! The `v6-zk` single-proof fixtures of the Lean hiding verifier
//! (`CryptixTest/CertiFRI/vectors/stark/v6-zk-single`): hiding verifying keys
//! (`system.bin`), expected claims (`claims.bin`) and hiding single proofs
//! (`proof.bin`), with a description of how each was made (`claims.json`).
//!
//! A single proof is what `System::prove_multiple_claims` writes and
//! `System::verify_multiple_claims` reads under a `v6-zk` configuration: one
//! `Proof` (`Proof::to_bytes`), under the single-proof transcript domain
//! (`TranscriptMode::Single`, `multi-stark/v6-zk/transcript/single`). Ix ships
//! its hiding proofs in this form. The key and the claims have the formats of
//! `v6_zk_byte_fixtures.rs`; there are no messages.
//!
//! `cargo test --release --features parallel --test v6_zk_single_fixtures --
//! --ignored` checks the checked-in files: the keys and claims must be those
//! of the fixture's system and witness byte for byte, and the checked-in proof
//! must decode, re-encode to the same bytes and verify. It also checks that the
//! proof, wrapped as a batch of one shard with the same claims, is rejected by
//! the batch verifier: the two protocols have different transcripts. A hiding
//! proof draws its blinding and its leaf salts from the operating system's
//! random source, so a proof is never reproduced byte for byte; with
//! `CERTIFRI_REGEN_FIXTURES=1` the test proves every fixture afresh and
//! rewrites all files. The test is ignored by default because the fixture at
//! `ultraCompact400KBZk` grinds 30 bits of proof of work.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use multi_stark::batch::{BatchPreamble, BatchProof, ShardHeader};
use multi_stark::config::ProofConfig;
use multi_stark::expr::{Expr, RowOffset, Source};
use multi_stark::graph::{Node, NodeId};
use multi_stark::lookup::Lookup;
use multi_stark::prover::Proof;
use multi_stark::system::{Circuit, CircuitInputs, System, SystemWitness};
use multi_stark::types::{CommitmentParameters, FriParameters, GoldilocksBlake3V6ZkConfig, Val};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_matrix::dense::RowMajorMatrix;

type Config = GoldilocksBlake3V6ZkConfig;

/* ---------------------------------------------------------------------- */
/* The key and the claims                                                 */
/* ---------------------------------------------------------------------- */

fn push_u16(buf: &mut Vec<u8>, v: usize) {
    buf.extend_from_slice(&u16::try_from(v).expect("fits a u16").to_le_bytes());
}

fn push_node_id(buf: &mut Vec<u8>, id: NodeId) {
    buf.extend_from_slice(
        &u16::try_from(id.0)
            .expect("node id fits a u16")
            .to_le_bytes(),
    );
}

fn push_node(buf: &mut Vec<u8>, node: &Node<Val>) {
    match node {
        Node::Const(c) => {
            let v = c.as_canonical_u64();
            if let Ok(small) = u16::try_from(v) {
                buf.push(0);
                buf.extend_from_slice(&small.to_le_bytes());
            } else {
                buf.push(1);
                buf.extend_from_slice(&v.to_le_bytes());
            }
        }
        Node::Var(col) => {
            let source = match col.source {
                Source::Preprocessed => 0u8,
                Source::Main => 1,
                Source::Stage2 => 2,
            };
            let offset = match col.offset {
                RowOffset::Current => 0u8,
                RowOffset::Next => 1,
            };
            buf.push(10 + 2 * source + offset);
            buf.extend_from_slice(&u16::try_from(col.index).expect("column").to_le_bytes());
        }
        Node::Public(i) => {
            buf.push(2);
            buf.push(u8::try_from(*i).expect("public index fits a byte"));
        }
        Node::IsFirstRow => buf.push(3),
        Node::IsLastRow => buf.push(4),
        Node::IsTransition => buf.push(5),
        Node::Add(a, b) => {
            buf.push(6);
            push_node_id(buf, *a);
            push_node_id(buf, *b);
        }
        Node::Sub(a, b) => {
            buf.push(7);
            push_node_id(buf, *a);
            push_node_id(buf, *b);
        }
        Node::Mul(a, b) => {
            buf.push(8);
            push_node_id(buf, *a);
            push_node_id(buf, *b);
        }
        Node::Neg(a) => {
            buf.push(9);
            push_node_id(buf, *a);
        }
    }
}

fn push_circuit(buf: &mut Vec<u8>, circuit: &Circuit<Val>) {
    let graph = &circuit.graph;
    push_u16(buf, circuit.main_width);
    push_u16(buf, circuit.preprocessed_width);
    buf.extend_from_slice(
        &u32::try_from(circuit.preprocessed_height)
            .expect("height fits a u32")
            .to_le_bytes(),
    );
    push_u16(buf, circuit.max_constraint_degree);
    buf.push(u8::try_from(circuit.lookup_group_size).expect("group size fits a byte"));
    push_u16(buf, graph.nodes.len());
    push_u16(buf, graph.lookup_prefix_len);
    for node in &graph.nodes {
        push_node(buf, node);
    }
    push_u16(buf, graph.zeros.len());
    for &zero in &graph.zeros {
        push_node_id(buf, zero);
    }
    push_u16(buf, graph.lookups.len());
    for lookup in &graph.lookups {
        push_node_id(buf, lookup.multiplicity);
        push_u16(buf, lookup.args.len());
        for &arg in &lookup.args {
            push_node_id(buf, arg);
        }
    }
}

/// The dense hiding key of `system` (the format of `v6_zk_byte_fixtures.rs`).
fn key_bytes(system: &System<Config>, cp: CommitmentParameters, fp: FriParameters) -> Vec<u8> {
    assert!(system.config.is_zk());
    let mut buf = Vec::new();
    for header in [6, 3, 1] {
        push_u16(&mut buf, header);
    }
    buf.extend_from_slice(&system.vk_digest);
    for param in [
        cp.log_blowup,
        cp.cap_height,
        fp.log_final_poly_len,
        fp.max_log_arity,
        fp.num_queries,
        fp.commit_proof_of_work_bits,
        fp.query_proof_of_work_bits,
        system.config.randomizer_width(),
        system.config.min_log_degree(),
    ] {
        push_u16(&mut buf, param);
    }
    push_u16(&mut buf, system.circuits.len());
    for circuit in &system.circuits {
        push_circuit(&mut buf, circuit);
    }
    match &system.preprocessed_commit {
        None => buf.push(0),
        Some(commit) => {
            buf.push(1);
            push_u16(&mut buf, commit.roots().len());
            for root in commit.roots() {
                buf.extend_from_slice(root);
            }
        }
    }
    for index in &system.preprocessed_indices {
        push_u16(&mut buf, index.unwrap_or(0xFFFF));
    }
    buf
}

fn push_vals(buf: &mut Vec<u8>, vals: &[Val]) {
    buf.extend_from_slice(&(vals.len() as u64).to_le_bytes());
    for v in vals {
        buf.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
    }
}

/// Claims as a bincode `Vec<Vec<Val>>` with fixed-width little-endian
/// integers.
fn claims_bytes(claims: &[Vec<Val>]) -> Vec<u8> {
    let mut buf = Vec::new();
    buf.extend_from_slice(&(claims.len() as u64).to_le_bytes());
    for claim in claims {
        push_vals(&mut buf, claim);
    }
    buf
}

/* ---------------------------------------------------------------------- */
/* Writing and checking                                                   */
/* ---------------------------------------------------------------------- */

fn fixture_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../CryptixTest/CertiFRI/vectors/stark/v6-zk-single")
}

fn regenerating() -> bool {
    std::env::var_os("CERTIFRI_REGEN_FIXTURES").is_some()
}

fn read(path: &Path) -> Vec<u8> {
    std::fs::read(path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()))
}

/// Writes `bytes` to `path` under `CERTIFRI_REGEN_FIXTURES`, and otherwise
/// requires the file to hold exactly `bytes`.
fn write_or_compare(path: &Path, bytes: &[u8]) {
    if regenerating() {
        std::fs::create_dir_all(path.parent().expect("fixture directory")).unwrap();
        std::fs::write(path, bytes).unwrap();
    } else {
        assert!(
            read(path) == bytes,
            "{} differs from the fixture's",
            path.display()
        );
    }
}

fn digest_hex(bytes: &[u8]) -> String {
    blake3::hash(bytes).to_hex().to_string()
}

/// One fixture: a system, its parameters, the claims and the witness to
/// prove.
struct Spec {
    dir: &'static str,
    description: &'static str,
    system: System<Config>,
    key: multi_stark::system::ProverKey<Config>,
    params: (CommitmentParameters, FriParameters),
    claims: Vec<Vec<Val>>,
    witness: SystemWitness<Val>,
}

/// The single proof wrapped as a batch of one shard with the same claims and
/// no messages: the same shard proof under the batch transcript.
fn as_batch(proof: &Proof<Config>, claims: &[Vec<Val>]) -> BatchProof<Config> {
    BatchProof {
        preamble: BatchPreamble {
            headers: vec![ShardHeader {
                active: proof.active.clone(),
                stage_1_trace: proof.commitments.stage_1_trace.clone(),
                log_degrees: proof.log_degrees.clone(),
                claims: claims.to_vec(),
            }],
            messages: vec![],
        },
        proofs: vec![proof.clone()],
        pinned: vec![],
    }
}

/// Writes the fixture (under `CERTIFRI_REGEN_FIXTURES`, after proving and
/// verifying it), or checks the checked-in files against the system and the
/// claims, and verifies the checked-in proof.
fn fixture(spec: Spec) {
    let Spec {
        dir,
        description,
        system,
        key,
        params: (cp, fp),
        claims,
        witness,
    } = spec;
    let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
    let system_enc = key_bytes(&system, cp, fp);
    let claims_enc = claims_bytes(&claims);
    let path = fixture_root().join(dir);
    let proof_bytes = if regenerating() {
        let proof = system.prove_multiple_claims(&key, &claim_refs, witness);
        system
            .verify_multiple_claims(&claim_refs, &proof)
            .unwrap_or_else(|e| panic!("{dir}: verify_multiple_claims: {e:?}"));
        let bytes = proof.to_bytes().unwrap();
        let decoded = Proof::<Config>::from_bytes(&bytes).unwrap();
        assert_eq!(decoded.to_bytes().unwrap(), bytes);
        std::fs::create_dir_all(&path).unwrap();
        std::fs::write(path.join("proof.bin"), &bytes).unwrap();
        bytes
    } else {
        read(&path.join("proof.bin"))
    };
    let proof = Proof::<Config>::from_bytes(&proof_bytes)
        .unwrap_or_else(|e| panic!("{dir}: decoding proof.bin: {e:?}"));
    assert_eq!(proof.to_bytes().unwrap(), proof_bytes);
    system
        .verify_multiple_claims(&claim_refs, &proof)
        .unwrap_or_else(|e| panic!("{dir}: verify_multiple_claims of proof.bin: {e:?}"));
    assert!(
        system.verify_batch(&as_batch(&proof, &claims)).is_err(),
        "{dir}: the batch verifier accepts the single proof as a batch of one shard"
    );

    let mut json = String::new();
    let claims_text: Vec<String> = claims
        .iter()
        .map(|c| {
            let items: Vec<String> = c.iter().map(|v| v.as_canonical_u64().to_string()).collect();
            format!("[{}]", items.join(", "))
        })
        .collect();
    let active: Vec<&str> = proof
        .active
        .iter()
        .map(|&a| if a { "1" } else { "0" })
        .collect();
    let log_degrees: Vec<String> = proof.log_degrees.iter().map(u8::to_string).collect();
    writeln!(json, "{{").unwrap();
    writeln!(json, "  \"description\": \"{description}\",").unwrap();
    writeln!(json, "  \"claims\": [{}],", claims_text.join(", ")).unwrap();
    writeln!(json, "  \"active\": \"{}\",", active.join("")).unwrap();
    writeln!(json, "  \"log_degrees\": [{}],", log_degrees.join(", ")).unwrap();
    for (name, value) in [
        ("log_blowup", cp.log_blowup),
        ("cap_height", cp.cap_height),
        ("log_final_poly_len", fp.log_final_poly_len),
        ("max_log_arity", fp.max_log_arity),
        ("num_queries", fp.num_queries),
        ("commit_proof_of_work_bits", fp.commit_proof_of_work_bits),
        ("query_proof_of_work_bits", fp.query_proof_of_work_bits),
        ("randomizer_width", system.config.randomizer_width()),
        ("min_log_degree", system.config.min_log_degree()),
        ("num_circuits", system.circuits.len()),
        ("system_bytes_len", system_enc.len()),
        ("proof_bytes_len", proof_bytes.len()),
        ("claims_bytes_len", claims_enc.len()),
    ] {
        writeln!(json, "  \"{name}\": {value},").unwrap();
    }
    for (name, bytes) in [
        ("system_digest", &system_enc),
        ("claims_digest", &claims_enc),
    ] {
        writeln!(json, "  \"{name}\": \"{}\",", digest_hex(bytes)).unwrap();
    }
    writeln!(json, "  \"proof_digest\": \"{}\"", digest_hex(&proof_bytes)).unwrap();
    writeln!(json, "}}").unwrap();

    write_or_compare(&path.join("system.bin"), &system_enc);
    write_or_compare(&path.join("claims.bin"), &claims_enc);
    write_or_compare(&path.join("claims.json"), json.as_bytes());
}

/* ---------------------------------------------------------------------- */
/* Parameters                                                             */
/* ---------------------------------------------------------------------- */

const fn params(
    log_blowup: usize,
    log_final_poly_len: usize,
    max_log_arity: usize,
    num_queries: usize,
    commit_proof_of_work_bits: usize,
    query_proof_of_work_bits: usize,
) -> (CommitmentParameters, FriParameters) {
    (
        CommitmentParameters {
            log_blowup,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len,
            max_log_arity,
            num_queries,
            commit_proof_of_work_bits,
            query_proof_of_work_bits,
        },
    )
}

/// Toy parameters folding by two: blowup `4`, `8` queries (least trace height
/// `32`), `2` bits of commit grinding, `4` bits of query grinding.
const BINARY: (CommitmentParameters, FriParameters) = params(2, 0, 1, 8, 2, 4);

/// Toy parameters folding by eight: blowup `4`, `8` queries (least trace
/// height `128`), a final polynomial of `4` coefficients, `4` bits of query
/// grinding.
const OCTAL: (CommitmentParameters, FriParameters) = params(2, 2, 3, 8, 0, 4);

/// `FriParams.ultraCompact400KBZk`: blowup `16`, folding by eight, `55`
/// queries (least trace height `512`), a final polynomial of `256`
/// coefficients, `30` bits of query grinding, cap height `0`.
const ULTRA_COMPACT_ZK: (CommitmentParameters, FriParameters) = params(4, 8, 3, 55, 0, 30);

fn config((cp, fp): (CommitmentParameters, FriParameters)) -> Config {
    Config::new(cp, fp)
}

/* ---------------------------------------------------------------------- */
/* Circuits and witnesses                                                 */
/* ---------------------------------------------------------------------- */

fn v(x: u64) -> Val {
    Val::from_u64(x)
}

/// One circuit: `x² = y`, a boolean selector, and a pull of `(1, 0, x, y)`
/// where the selector is set.
fn one_circuit(config: Config) -> (System<Config>, multi_stark::system::ProverKey<Config>) {
    let x = Expr::main(0);
    let y = Expr::main(1);
    let sel = Expr::main(2);
    let one = Expr::constant(Val::ONE);
    System::new(
        config,
        vec![CircuitInputs {
            main_width: 3,
            constraints: vec![
                x.clone() * x.clone() - y.clone(),
                sel.clone() * (sel.clone() - one.clone()),
            ],
            lookups: vec![Lookup::pull(
                sel,
                vec![one, Expr::constant(Val::ZERO), x, y],
            )],
            lookup_group_size: 1,
            ..Default::default()
        }],
    )
}

/// `rows` rows `(x, x², [x = 3])` for `x = 3, 4, …`.
fn one_circuit_trace(rows: u64) -> RowMajorMatrix<Val> {
    RowMajorMatrix::new(
        (0..rows)
            .flat_map(|r| [v(r + 3), v((r + 3) * (r + 3)), v(u64::from(r == 0))])
            .collect(),
        3,
    )
}

/// Three circuits:
///
/// * `A` (main `x, y, s, f`): `x` counts up from `1`, `y = x²`, `s` and `f`
///   boolean, `f` set on the first row only; grouped lookups (two per step)
///   pull the claim `(1, x, y)` where `f` is set and push `(2, x, y)` where `s`
///   is set;
/// * `T`: a fixed table of `table_rows` rows `(i, i²)`, `i = 1, 2, …`, whose
///   main column is the multiplicity with which it pulls `(2, i, i²)`;
/// * `C` (main `u, w`): `w = u²`, no lookups.
fn three_circuits(
    config: Config,
    table_rows: u64,
) -> (System<Config>, multi_stark::system::ProverKey<Config>) {
    let x = Expr::main(0);
    let y = Expr::main(1);
    let s = Expr::main(2);
    let f = Expr::main(3);
    let one = Expr::constant(Val::ONE);
    let a = CircuitInputs {
        main_width: 4,
        constraints: vec![
            x.clone() * x.clone() - y.clone(),
            s.clone() * (s.clone() - one.clone()),
            f.clone() * (f.clone() - one.clone()),
            Expr::IsFirstRow * (f.clone() - one.clone()),
            Expr::IsTransition * Expr::main_next(3),
            Expr::IsFirstRow * (x.clone() - one.clone()),
            Expr::IsTransition * (Expr::main_next(0) - x.clone() - one.clone()),
        ],
        lookups: vec![
            Lookup::pull(f, vec![one.clone(), x.clone(), y.clone()]),
            Lookup::push(s, vec![Expr::constant(v(2)), x, y]),
        ],
        lookup_group_size: 2,
        ..Default::default()
    };
    let p0 = Expr::preprocessed(0);
    let p1 = Expr::preprocessed(1);
    let t = CircuitInputs {
        main_width: 1,
        preprocessed: Some(RowMajorMatrix::new(
            (1..=table_rows).flat_map(|i| [v(i), v(i * i)]).collect(),
            2,
        )),
        constraints: vec![p0.clone() * p0.clone() - p1.clone()],
        lookups: vec![Lookup::pull(
            Expr::main(0),
            vec![Expr::constant(v(2)), p0, p1],
        )],
        lookup_group_size: 1,
        ..Default::default()
    };
    let u = Expr::main(0);
    let c = CircuitInputs {
        main_width: 2,
        constraints: vec![u.clone() * u - Expr::main(1)],
        lookup_group_size: 1,
        ..Default::default()
    };
    System::new(config, vec![a, t, c])
}

/// `rows` rows of `A`, pushing `(2, x, x²)` for `x ≤ pushed`.
fn trace_a(rows: u64, pushed: u64) -> RowMajorMatrix<Val> {
    RowMajorMatrix::new(
        (1..=rows)
            .flat_map(|x| {
                [
                    v(x),
                    v(x * x),
                    v(u64::from(x <= pushed)),
                    v(u64::from(x == 1)),
                ]
            })
            .collect(),
        4,
    )
}

/// `rows` rows of `T`, each pulled once.
fn trace_t(rows: u64) -> RowMajorMatrix<Val> {
    RowMajorMatrix::new(vec![Val::ONE; usize::try_from(rows).unwrap()], 1)
}

/// `rows` rows `(u, u²)` of `C` for `u = 5, 6, …`.
fn trace_c(rows: u64) -> RowMajorMatrix<Val> {
    RowMajorMatrix::new(
        (0..rows)
            .flat_map(|r| [v(r + 5), v((r + 5) * (r + 5))])
            .collect(),
        2,
    )
}

/// The three circuits, all active, with trace heights `a_rows`, `t_rows` (the
/// table) and `c_rows`, and the claim `(1, 1, 1)`.
fn three_circuit_spec(
    dir: &'static str,
    description: &'static str,
    params: (CommitmentParameters, FriParameters),
    (a_rows, t_rows, c_rows): (u64, u64, u64),
) -> Spec {
    let (system, key) = three_circuits(config(params), t_rows);
    let witness = SystemWitness::from_stage_1(
        vec![trace_a(a_rows, t_rows), trace_t(t_rows), trace_c(c_rows)],
        &system,
    );
    Spec {
        dir,
        description,
        system,
        key,
        params,
        claims: vec![vec![v(1), v(1), v(1)]],
        witness,
    }
}

/* ---------------------------------------------------------------------- */
/* The fixtures                                                           */
/* ---------------------------------------------------------------------- */

fn one_circuit_binary() -> Spec {
    let (system, key) = one_circuit(config(BINARY));
    let witness = SystemWitness::from_stage_1(vec![one_circuit_trace(32)], &system);
    Spec {
        dir: "one_circuit",
        description: "1 circuit, 32 rows, folding by two",
        system,
        key,
        params: BINARY,
        claims: vec![vec![v(1), v(0), v(3), v(9)]],
        witness,
    }
}

fn three_circuit_binary() -> Spec {
    three_circuit_spec(
        "three_circuit",
        "3 circuits active (grouped lookups, a fixed table, no lookups), heights 64, 32, 128, \
         with the boundary mask; folding by two",
        BINARY,
        (64, 32, 128),
    )
}

fn three_circuit_octal() -> Spec {
    three_circuit_spec(
        "three_circuit_8ary",
        "3 circuits active, heights 256, 128, 512, with the boundary mask; folding by eight",
        OCTAL,
        (256, 128, 512),
    )
}

fn ultra_compact() -> Spec {
    three_circuit_spec(
        "ultra_compact_400kb_zk",
        "3 circuits active, heights 512, 512, 1024, with the boundary mask, at \
         ultraCompact400KBZk",
        ULTRA_COMPACT_ZK,
        (512, 512, 1024),
    )
}

#[test]
#[ignore = "grinds 30 bits of proof of work; run with --release -- --ignored"]
fn v6_zk_single_fixtures() {
    for spec in [
        one_circuit_binary(),
        three_circuit_binary(),
        three_circuit_octal(),
        ultra_compact(),
    ] {
        fixture(spec);
    }
}

/* ---------------------------------------------------------------------- */
/* Compact hiding proofs (Ix's Endpoint 1 wire format)                    */
/* ---------------------------------------------------------------------- */

mod compact_zk;

/// The three Endpoint 1 presets of the Lean verifier at the hiding shape:
/// blowup `16`, folding by eight, a final polynomial of `256` coefficients,
/// and `(queries, query grinding bits)` of `(58, 28)` (`compact400KBBalanced`),
/// `(55, 30)` (`ultraCompact400KBZk`) and `(62, 24)` (`compact400KBFast`).
const COMPACT_PRESETS: [(&str, (CommitmentParameters, FriParameters)); 3] = [
    ("balanced", params(4, 8, 3, 58, 0, 28)),
    ("ultra", params(4, 8, 3, 55, 0, 30)),
    ("fast", params(4, 8, 3, 62, 0, 24)),
];

/// The three-circuit system of `ultra_compact_400kb_zk` (a fixed table and the
/// boundary mask) at each preset: the key, the claims, and a hiding single
/// proof in the compact format (`compact.bin`) and in bincode (`proof.bin`).
/// Under `CERTIFRI_REGEN_FIXTURES` the proofs are made afresh; otherwise the
/// checked-in compact proof must decode, re-encode to the same bytes, equal
/// the checked-in bincode proof and verify.
fn compact_zk_fixture(name: &str, preset: (CommitmentParameters, FriParameters)) {
    let Spec {
        system,
        key,
        params: (cp, fp),
        claims,
        witness,
        ..
    } = three_circuit_spec("", "", preset, (512, 512, 1024));
    let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
    let path = fixture_root().join("../v6-zk-compact").join(name);
    let compact = if regenerating() {
        let proof = system.prove_multiple_claims(&key, &claim_refs, witness);
        system
            .verify_multiple_claims(&claim_refs, &proof)
            .unwrap_or_else(|e| panic!("{name}: verify_multiple_claims: {e:?}"));
        let compact = compact_zk::encode_v6_zk(&system, &proof).unwrap();
        std::fs::create_dir_all(&path).unwrap();
        std::fs::write(path.join("compact.bin"), &compact).unwrap();
        std::fs::write(path.join("proof.bin"), proof.to_bytes().unwrap()).unwrap();
        compact
    } else {
        read(&path.join("compact.bin"))
    };
    write_or_compare(&path.join("system.bin"), &key_bytes(&system, cp, fp));
    write_or_compare(&path.join("claims.bin"), &claims_bytes(&claims));
    let decoded = compact_zk::decode_v6_zk(&system, &compact)
        .unwrap_or_else(|e| panic!("{name}: decoding compact.bin: {e}"));
    assert_eq!(
        compact_zk::encode_v6_zk(&system, &decoded).unwrap(),
        compact
    );
    assert_eq!(decoded.to_bytes().unwrap(), read(&path.join("proof.bin")));
    system
        .verify_multiple_claims(&claim_refs, &decoded)
        .unwrap_or_else(|e| panic!("{name}: verify_multiple_claims of compact.bin: {e:?}"));
}

#[test]
#[ignore = "grinds 24 to 30 bits of proof of work; run with --release -- --ignored"]
fn v6_zk_compact_fixtures() {
    for (name, preset) in COMPACT_PRESETS {
        compact_zk_fixture(name, preset);
    }
}

/// A nonzero commit grinding witness under parameters without commit grinding.
/// The challenger neither absorbs nor checks the witness at zero bits, so it
/// would be a byte of the proof that changes nothing; the verifier requires it
/// to be zero (`pow_witnesses_admissible`). For every fixture without commit
/// grinding (the three-circuit octal and `ultraCompact400KBZk` fixtures and
/// the three compact presets), the checked-in proof with its first commit
/// witness set to `1` is written next to it in bincode (`commit_pow.bin`)
/// and, for the compact presets, in the compact format
/// (`commit_pow_compact.bin`), for the Lean verifiers to reject the same
/// bytes; the verifier rejects both with `FriError::InvalidPowWitness`.
#[test]
fn nonzero_commit_pow_witness_is_rejected() {
    let mut cases: Vec<(PathBuf, bool, Spec)> = COMPACT_PRESETS
        .iter()
        .map(|&(name, preset)| {
            (
                fixture_root().join("../v6-zk-compact").join(name),
                true,
                three_circuit_spec("", "", preset, (512, 512, 1024)),
            )
        })
        .collect();
    cases.push((
        fixture_root().join("three_circuit_8ary"),
        false,
        three_circuit_octal(),
    ));
    cases.push((
        fixture_root().join("ultra_compact_400kb_zk"),
        false,
        ultra_compact(),
    ));
    for (path, compact, spec) in cases {
        let Spec {
            system,
            params: (_, fp),
            claims,
            ..
        } = spec;
        assert_eq!(fp.commit_proof_of_work_bits, 0, "{}", path.display());
        let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
        let mut proof = Proof::<Config>::from_bytes(&read(&path.join("proof.bin")))
            .unwrap_or_else(|e| panic!("{}: decoding proof.bin: {e:?}", path.display()));
        system
            .verify_multiple_claims(&claim_refs, &proof)
            .unwrap_or_else(|e| panic!("{}: verify_multiple_claims: {e:?}", path.display()));
        proof.opening_proof.commit_pow_witnesses[0] = Val::ONE;
        let bytes = proof.to_bytes().unwrap();
        write_or_compare(&path.join("commit_pow.bin"), &bytes);
        let rejected = |p: &Proof<Config>| {
            let err = system
                .verify_multiple_claims(&claim_refs, p)
                .expect_err("a nonzero commit witness at zero commit grinding bits is accepted");
            assert!(
                format!("{err:?}").contains("InvalidPowWitness"),
                "{}: rejected for another reason: {err:?}",
                path.display()
            );
        };
        rejected(&Proof::<Config>::from_bytes(&bytes).unwrap());
        if compact {
            let compact_bytes = compact_zk::encode_v6_zk(&system, &proof).unwrap();
            write_or_compare(&path.join("commit_pow_compact.bin"), &compact_bytes);
            let decoded = compact_zk::decode_v6_zk(&system, &compact_bytes)
                .unwrap_or_else(|e| panic!("{}: decoding the compact proof: {e}", path.display()));
            assert_eq!(decoded.to_bytes().unwrap(), bytes);
            rejected(&decoded);
        }
    }
}

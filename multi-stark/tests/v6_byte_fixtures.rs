//! The `v6` byte fixtures of the Lean verifier
//! (`CryptixTest/CertiFRI/vectors/stark/v6-bytes`): verifying keys (`system.bin`),
//! expected claims (`claims.bin`) and batch proofs (`proof.bin`), with a
//! description of how each was made (`claims.json`).
//!
//! `cargo test --release --test v6_byte_fixtures -- --ignored` proves every
//! fixture and compares it with the checked-in files; with
//! `CERTIFRI_REGEN_FIXTURES=1` it rewrites them. The test is ignored by
//! default because the fixtures at the Endpoint 1 parameters grind 28 and 30
//! bits of proof of work. `-- --ignored v6_hypothesis_fixtures` makes only
//! the batches with claims and messages at the FRI presets of the Lean
//! soundness theorems.
//!
//! The key is the dense `v6` format of Ix's `stark-key` crate in layout
//! version [`KEY_VERSION`], as the Lean decoder (`Cryptix/CertiFRI/P3/Wire.lean`)
//! reads it: `u16` header fields (the layout version, the extension degree,
//! the FRI batching), the digest of the circuits, eight `u16` parameters (the
//! seven commitment and FRI parameters, then the stage-1 pinning flag, `0` or
//! `1`), the circuit records, and the preprocessed trailer. Layout version
//! `6` has seven parameters and no flag; `legacy_v6_keys/` holds keys in it,
//! which the decoders must reject by their version.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use multi_stark::batch::{BatchMessage, BatchProof, ShardInput};
use multi_stark::config::ProofConfig;
use multi_stark::expr::{Expr, RowOffset, Source};
use multi_stark::graph::{Node, NodeId};
use multi_stark::lookup::Lookup;
use multi_stark::system::{Circuit, CircuitInputs, ProverKey, System, SystemWitness};
use multi_stark::types::{CommitmentParameters, FriParameters, GoldilocksBlake3V6Config, Val};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_matrix::dense::RowMajorMatrix;

type Config = GoldilocksBlake3V6Config;

/* ---------------------------------------------------------------------- */
/* The key and the claims                                                 */
/* ---------------------------------------------------------------------- */

/// The layout version of the key: the header of layout `6` with the stage-1
/// pinning flag as an eighth parameter. Neither the digest of the circuits
/// nor the challenger seed depends on it.
const KEY_VERSION: u16 = 7;

/// Byte length of the header up to the circuit count: three `u16` fields,
/// the 32-byte digest, eight `u16` parameters.
const KEY_HEADER_LEN: usize = 3 * 2 + 32 + 8 * 2;

/// The header checks of the key decoder (`Cryptix/CertiFRI/P3/Wire.lean`, `key`):
/// the layout version, the extension degree, the FRI batching and the
/// pinning flag. Returns the flag.
fn key_header(bytes: &[u8]) -> Result<bool, String> {
    let u16_at = |at: usize| -> Result<usize, String> {
        bytes
            .get(at..at + 2)
            .map(|b| usize::from(u16::from_le_bytes([b[0], b[1]])))
            .ok_or_else(|| "truncated header".to_string())
    };
    let version = u16_at(0)?;
    if version != usize::from(KEY_VERSION) {
        return Err(format!("unsupported key layout version {version}"));
    }
    if u16_at(2)? != 3 || u16_at(4)? != 1 {
        return Err("unsupported extension degree or FRI batching".to_string());
    }
    if bytes.len() < KEY_HEADER_LEN + 2 {
        return Err("truncated header".to_string());
    }
    match u16_at(KEY_HEADER_LEN - 2)? {
        0 => Ok(false),
        1 => Ok(true),
        flag => Err(format!("bad stage-1 pinning flag {flag}")),
    }
}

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

/// The dense `v6` key of `system`.
fn key_bytes(system: &System<Config>, cp: CommitmentParameters, fp: FriParameters) -> Vec<u8> {
    let mut buf = Vec::new();
    for header in [usize::from(KEY_VERSION), 3, 1] {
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
        usize::from(system.config.stage_1_pinning()),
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

/// Claims as a bincode `Vec<Vec<Val>>` with fixed-width little-endian
/// integers.
fn claims_bytes(claims: &[Vec<Val>]) -> Vec<u8> {
    let mut buf = Vec::new();
    buf.extend_from_slice(&(claims.len() as u64).to_le_bytes());
    for claim in claims {
        buf.extend_from_slice(&(claim.len() as u64).to_le_bytes());
        for v in claim {
            buf.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
        }
    }
    buf
}

/* ---------------------------------------------------------------------- */
/* Writing and comparing                                                  */
/* ---------------------------------------------------------------------- */

fn fixture_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../CryptixTest/CertiFRI/vectors/stark/v6-bytes")
}

/// Writes `bytes` to `path` under `CERTIFRI_REGEN_FIXTURES`, and otherwise
/// requires the file to hold exactly `bytes`.
fn write_or_compare(path: &Path, bytes: &[u8]) {
    if std::env::var_os("CERTIFRI_REGEN_FIXTURES").is_some() {
        std::fs::create_dir_all(path.parent().expect("fixture directory")).unwrap();
        std::fs::write(path, bytes).unwrap();
    } else {
        let existing =
            std::fs::read(path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()));
        assert!(
            existing == bytes,
            "{} differs from the prover's output",
            path.display()
        );
    }
}

struct Made<'a> {
    dir: &'a str,
    description: &'a str,
    system: &'a System<Config>,
    cp: CommitmentParameters,
    fp: FriParameters,
    batch: &'a BatchProof<Config>,
    claims: &'a [Vec<Val>],
}

fn digest_hex(bytes: &[u8]) -> String {
    blake3::hash(bytes).to_hex().to_string()
}

/// Verifies the batch, round-trips it through bytes, and writes or compares
/// the key, the claims, the proof and their description.
fn dump(made: &Made<'_>) {
    let Made {
        dir,
        description,
        system,
        cp,
        fp,
        batch,
        claims,
    } = made;
    system
        .verify_batch(batch)
        .unwrap_or_else(|e| panic!("{dir}: verify_batch: {e:?}"));
    let system_bytes = key_bytes(system, *cp, *fp);
    let proof_bytes = batch.to_bytes().unwrap();
    let claims_bytes = claims_bytes(claims);
    let decoded = BatchProof::<Config>::from_bytes(&proof_bytes).unwrap();
    assert_eq!(decoded.to_bytes().unwrap(), proof_bytes);
    system.verify_batch(&decoded).unwrap();

    let mut json = String::new();
    let claims_text: Vec<String> = claims
        .iter()
        .map(|c| {
            let items: Vec<String> = c.iter().map(|v| v.as_canonical_u64().to_string()).collect();
            format!("[{}]", items.join(", "))
        })
        .collect();
    writeln!(json, "{{").unwrap();
    writeln!(json, "  \"description\": \"{description}\",").unwrap();
    writeln!(json, "  \"claims\": [{}],", claims_text.join(", ")).unwrap();
    for (name, value) in [
        ("log_blowup", cp.log_blowup),
        ("cap_height", cp.cap_height),
        ("log_final_poly_len", fp.log_final_poly_len),
        ("max_log_arity", fp.max_log_arity),
        ("num_queries", fp.num_queries),
        ("commit_proof_of_work_bits", fp.commit_proof_of_work_bits),
        ("query_proof_of_work_bits", fp.query_proof_of_work_bits),
        (
            "stage_1_pinning",
            usize::from(system.config.stage_1_pinning()),
        ),
        ("num_shards", batch.proofs.len()),
        ("num_circuits", system.circuits.len()),
        ("num_messages", batch.preamble.messages.len()),
        ("system_bytes_len", system_bytes.len()),
        ("proof_bytes_len", proof_bytes.len()),
        ("claims_bytes_len", claims_bytes.len()),
    ] {
        writeln!(json, "  \"{name}\": {value},").unwrap();
    }
    writeln!(
        json,
        "  \"system_digest\": \"{}\",",
        digest_hex(&system_bytes)
    )
    .unwrap();
    writeln!(
        json,
        "  \"proof_digest\": \"{}\",",
        digest_hex(&proof_bytes)
    )
    .unwrap();
    writeln!(
        json,
        "  \"claims_digest\": \"{}\"",
        digest_hex(&claims_bytes)
    )
    .unwrap();
    writeln!(json, "}}").unwrap();

    let dir = fixture_root().join(dir);
    write_or_compare(&dir.join("system.bin"), &system_bytes);
    write_or_compare(&dir.join("claims.bin"), &claims_bytes);
    write_or_compare(&dir.join("proof.bin"), &proof_bytes);
    write_or_compare(&dir.join("claims.json"), json.as_bytes());
}

/* ---------------------------------------------------------------------- */
/* Parameters                                                             */
/* ---------------------------------------------------------------------- */

const fn params(
    log_blowup: usize,
    max_log_arity: usize,
    num_queries: usize,
    query_proof_of_work_bits: usize,
) -> (CommitmentParameters, FriParameters) {
    (
        CommitmentParameters {
            log_blowup,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 0,
            max_log_arity,
            num_queries,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits,
        },
    )
}

/// The parameters of the original fixtures: blowup `16`, folding by two,
/// `77` queries, `10` bits of query grinding.
const SMALL: (CommitmentParameters, FriParameters) = params(4, 1, 77, 10);

/// The multi-circuit profile (IxVM, recursion, aggregation): blowup `4`,
/// folding by two, `128` queries, `20` bits of query grinding.
const MULTI_CIRCUIT: (CommitmentParameters, FriParameters) = params(2, 1, 128, 20);

/// Endpoint 1, balanced: blowup `16`, folding by eight, `58` queries, `28`
/// bits of query grinding.
const EP1_BALANCED: (CommitmentParameters, FriParameters) = params(4, 3, 58, 28);

/// Endpoint 1, compact (non-hiding shape): blowup `16`, folding by eight,
/// `55` queries, `30` bits of query grinding.
const EP1_COMPACT: (CommitmentParameters, FriParameters) = params(4, 3, 55, 30);

/* ---------------------------------------------------------------------- */
/* Circuits and witnesses                                                 */
/* ---------------------------------------------------------------------- */

fn v(x: u64) -> Val {
    Val::from_u64(x)
}

/// Two circuits: circuit `A` (three main columns, grouped lookups, every
/// node kind) pulls the claim `(1, 1, 1)` on its first row and pushes
/// `(2, x, y)` on every row and `(3, x, y)` on its first row; circuit `B`
/// (a fixed table of four rows `(i, i²)`) pulls both. With `prep_first` the
/// circuit with the fixed table comes first.
fn two_circuits(config: Config, prep_first: bool) -> (System<Config>, ProverKey<Config>) {
    let x = Expr::main(0);
    let y = Expr::main(1);
    let sel = Expr::main(2);
    let one = Expr::constant(Val::ONE);
    let a = CircuitInputs {
        main_width: 3,
        constraints: vec![
            -y.clone() + x.clone() * x.clone(),
            Expr::IsFirstRow
                * ((x.clone() + Expr::constant(v(100_000))) - Expr::constant(v(100_001))),
            Expr::IsLastRow * (x.clone() - Expr::constant(v(4))),
            Expr::IsTransition * (Expr::main_next(0) - x.clone() - one.clone()),
            sel.clone() * (sel.clone() - one.clone()),
            Expr::IsFirstRow * (sel.clone() - one.clone()),
            Expr::IsTransition * Expr::main_next(2),
        ],
        lookups: vec![
            Lookup::pull(sel.clone(), vec![one.clone(), x.clone(), y.clone()]),
            Lookup::push(one, vec![Expr::constant(v(2)), x.clone(), y.clone()]),
            Lookup::push(sel, vec![Expr::constant(v(3)), x, y]),
        ],
        lookup_group_size: 2,
        ..Default::default()
    };
    let p0 = Expr::preprocessed(0);
    let p1 = Expr::preprocessed(1);
    let b = CircuitInputs {
        main_width: 2,
        preprocessed: Some(RowMajorMatrix::new(
            [1, 1, 2, 4, 3, 9, 4, 16].into_iter().map(v).collect(),
            2,
        )),
        constraints: vec![p0.clone() * p0.clone() - p1.clone()],
        lookups: vec![
            Lookup::pull(
                Expr::main(0),
                vec![Expr::constant(v(2)), p0.clone(), p1.clone()],
            ),
            Lookup::pull(Expr::main(1), vec![Expr::constant(v(3)), p0, p1]),
        ],
        lookup_group_size: 1,
        ..Default::default()
    };
    let circuits = if prep_first { vec![b, a] } else { vec![a, b] };
    System::new(config, circuits)
}

fn trace_a() -> RowMajorMatrix<Val> {
    RowMajorMatrix::new(
        [1, 1, 1, 2, 4, 0, 3, 9, 0, 4, 16, 0]
            .into_iter()
            .map(v)
            .collect(),
        3,
    )
}

fn trace_b() -> RowMajorMatrix<Val> {
    RowMajorMatrix::new([1, 1, 1, 0, 1, 0, 1, 0].into_iter().map(v).collect(), 2)
}

fn empty(width: usize) -> RowMajorMatrix<Val> {
    RowMajorMatrix::new(Vec::new(), width)
}

/// One circuit: `x² = y`, a boolean selector, and a pull of
/// `(1, 0, x, y)` where the selector is set.
fn one_circuit(config: Config) -> (System<Config>, ProverKey<Config>) {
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

fn one_circuit_trace() -> RowMajorMatrix<Val> {
    RowMajorMatrix::new(
        [3, 9, 1, 4, 16, 0, 5, 25, 0, 6, 36, 0]
            .into_iter()
            .map(v)
            .collect(),
        3,
    )
}

fn one_circuit_claims() -> Vec<Vec<Val>> {
    vec![vec![v(1), v(0), v(3), v(9)]]
}

fn config((cp, fp): (CommitmentParameters, FriParameters), pinning: bool) -> Config {
    Config::new(cp, fp).with_stage_1_pinning(pinning)
}

/* ---------------------------------------------------------------------- */
/* The fixtures                                                           */
/* ---------------------------------------------------------------------- */

/// The two-circuit system in three shards: both circuits, circuit `A`
/// alone, circuit `B` alone.
fn three_shards(system: &System<Config>) -> Vec<ShardInput<Config>> {
    let claim = vec![v(1), v(1), v(1)];
    vec![
        ShardInput {
            claims: vec![claim.clone()],
            witness: SystemWitness::from_stage_1(vec![trace_a(), trace_b()], system),
        },
        ShardInput {
            claims: vec![claim],
            witness: SystemWitness::from_stage_1(vec![trace_a(), empty(2)], system),
        },
        ShardInput {
            claims: vec![],
            witness: SystemWitness::from_stage_1(vec![empty(3), trace_b()], system),
        },
    ]
}

fn flat_claims(shards: &[ShardInput<Config>]) -> Vec<Vec<Val>> {
    shards.iter().flat_map(|s| s.claims.clone()).collect()
}

/// A batch whose transcript is pinned but whose shard proofs do not open
/// the stage-1 columns at `z₀`.
fn without_pin_openings(
    system: &System<Config>,
    key: &ProverKey<Config>,
    batch: &BatchProof<Config>,
    shards: Vec<ShardInput<Config>>,
) -> BatchProof<Config> {
    let proofs = shards
        .into_iter()
        .enumerate()
        .map(|(shard, input)| {
            let (mut challenger, _, beta, gamma) =
                system.pinned_batch_challenger(&batch.preamble, &batch.pinned);
            multi_stark::traits::Transcript::observe_field(&mut challenger, Val::from_usize(shard));
            let claims: Vec<BatchMessage<Config>> = input
                .claims
                .iter()
                .cloned()
                .map(BatchMessage::push)
                .collect();
            let acc = System::<Config>::messages_accumulator(beta, &gamma, &claims);
            let stage_1 = system.prove_stage_1(input.witness);
            system.prove_after_challenges(key, stage_1, challenger, beta, gamma, acc)
        })
        .collect();
    BatchProof {
        preamble: batch.preamble.clone(),
        proofs,
        pinned: batch.pinned.clone(),
    }
}

fn pinned_fixtures() {
    // The multi-circuit profile with pinning.
    let (cp, fp) = MULTI_CIRCUIT;
    let (system, key) = two_circuits(config(MULTI_CIRCUIT, true), false);
    let shards = three_shards(&system);
    let claims = flat_claims(&shards);
    let batch = system.prove_batch(&key, shards, vec![]);
    assert_eq!(batch.proofs[1].active, vec![true, false]);
    dump(&Made {
        dir: "pinned_three_shard",
        description: "2 circuits (fixed table, grouped lookups), 3 shards, stage-1 pinning, \
                      multi-circuit profile",
        system: &system,
        cp,
        fp,
        batch: &batch,
        claims: &claims,
    });
    let unopened = without_pin_openings(&system, &key, &batch, three_shards(&system));
    assert!(system.verify_batch(&unopened).is_err());
    write_or_compare(
        &fixture_root().join("pinned_three_shard/no_z0_opening/proof.bin"),
        &unopened.to_bytes().unwrap(),
    );

    // The same batch folding by eight.
    let ep = params(4, 3, 58, 8);
    let (system, key) = two_circuits(config(ep, true), false);
    let shards = three_shards(&system);
    let claims = flat_claims(&shards);
    let batch = system.prove_batch(&key, shards, vec![]);
    dump(&Made {
        dir: "pinned_three_shard_8ary",
        description: "2 circuits (fixed table, grouped lookups), 3 shards, stage-1 pinning, \
                      folding by eight",
        system: &system,
        cp: ep.0,
        fp: ep.1,
        batch: &batch,
        claims: &claims,
    });
}

/// Proofs of one shard under stage-1 pinning ([`System::prove_one_shard`]): the
/// two-circuit system with both circuits active, at the multi-circuit
/// profile's parameters and folding by eight.
fn one_shard_fixtures() {
    for (dir, description, p) in [
        (
            "pinned_one_shard",
            "2 circuits (fixed table, grouped lookups), 1 shard, stage-1 pinning, \
             multi-circuit profile",
            MULTI_CIRCUIT,
        ),
        (
            "pinned_one_shard_8ary",
            "2 circuits (fixed table, grouped lookups), 1 shard, stage-1 pinning, \
             folding by eight",
            params(4, 3, 58, 8),
        ),
    ] {
        let (system, key) = two_circuits(config(p, true), false);
        let claims = vec![vec![v(1), v(1), v(1)]];
        let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
        let stage_1 = system.prove_stage_1(SystemWitness::from_stage_1(
            vec![trace_a(), trace_b()],
            &system,
        ));
        let batch = system.prove_one_shard(&key, &claim_refs, stage_1).unwrap();
        system.verify_one_shard(&claim_refs, &batch).unwrap();
        dump(&Made {
            dir,
            description,
            system: &system,
            cp: p.0,
            fp: p.1,
            batch: &batch,
            claims: &claims,
        });
    }
}

fn endpoint_1_fixtures() {
    for (dir, description, p) in [
        (
            "ep1_balanced",
            "1 circuit, 1 shard, Endpoint 1 balanced parameters",
            EP1_BALANCED,
        ),
        (
            "ep1_compact",
            "1 circuit, 1 shard, Endpoint 1 compact parameters (non-hiding)",
            EP1_COMPACT,
        ),
    ] {
        let (system, key) = one_circuit(config(p, false));
        let claims = one_circuit_claims();
        let batch = system.prove_batch(
            &key,
            vec![ShardInput {
                claims: claims.clone(),
                witness: SystemWitness::from_stage_1(vec![one_circuit_trace()], &system),
            }],
            vec![],
        );
        dump(&Made {
            dir,
            description,
            system: &system,
            cp: p.0,
            fp: p.1,
            batch: &batch,
            claims: &claims,
        });
    }
}

/// `FriParams.ultraCompact400KBZk` of the Lean verifier: blowup `16`, a final
/// polynomial of `256` coefficients, folding by eight, `55` queries, `30` bits
/// of query grinding.
const EP1_ULTRA: (CommitmentParameters, FriParameters) = (
    CommitmentParameters {
        log_blowup: 4,
        cap_height: 0,
    },
    FriParameters {
        log_final_poly_len: 8,
        max_log_arity: 3,
        num_queries: 55,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 30,
    },
);

/// The trace of [`one_circuit`] with `2^9` rows, `x = i + 3`, `y = x²`, the
/// selector set on the first row only: FRI under [`EP1_ULTRA`] needs every
/// committed height above the final polynomial (`2^8` coefficients) times
/// the blowup.
fn one_circuit_trace_512() -> RowMajorMatrix<Val> {
    let values = (0..512u64)
        .flat_map(|i| {
            let x = i + 3;
            [x, x * x, u64::from(i == 0)]
        })
        .map(v)
        .collect();
    RowMajorMatrix::new(values, 3)
}

/// Proofs of one shard without stage-1 pinning, at the parameters of the
/// unpinned one-shard soundness theorems: the two-circuit system at the
/// multi-circuit profile (binary folding, blowup `4`, `128` queries, `20`
/// bits), and the one-circuit system at `FriParams.ultraCompact400KBZk`.
fn unpinned_one_shard_fixtures() {
    let (system, key) = two_circuits(config(MULTI_CIRCUIT, false), false);
    assert_eq!(system.config.max_log_degree(), 29);
    let claims = vec![vec![v(1), v(1), v(1)]];
    let batch = system.prove_batch(
        &key,
        vec![ShardInput {
            claims: claims.clone(),
            witness: SystemWitness::from_stage_1(vec![trace_a(), trace_b()], &system),
        }],
        vec![],
    );
    dump(&Made {
        dir: "unpinned_one_shard",
        description: "2 circuits (fixed table, grouped lookups), 1 shard, no pinning, \
                      multi-circuit profile",
        system: &system,
        cp: MULTI_CIRCUIT.0,
        fp: MULTI_CIRCUIT.1,
        batch: &batch,
        claims: &claims,
    });

    let (system, key) = one_circuit(config(EP1_ULTRA, false));
    assert_eq!(system.config.max_log_degree(), 27);
    let claims = one_circuit_claims();
    let batch = system.prove_batch(
        &key,
        vec![ShardInput {
            claims: claims.clone(),
            witness: SystemWitness::from_stage_1(vec![one_circuit_trace_512()], &system),
        }],
        vec![],
    );
    dump(&Made {
        dir: "ep1_ultra_one_shard",
        description: "1 circuit of 512 rows, 1 shard, no pinning, ultraCompact400KBZk parameters",
        system: &system,
        cp: EP1_ULTRA.0,
        fp: EP1_ULTRA.1,
        batch: &batch,
        claims: &claims,
    });
}

/// The fixtures made downstream with Ix's generator, from the same circuits
/// and parameters: the proofs must come out byte for byte.
fn original_fixtures() {
    let (cp, fp) = SMALL;
    let claim = vec![vec![v(1), v(1), v(1)]];

    let (system, key) = two_circuits(config(SMALL, false), false);
    let batch = system.prove_batch(
        &key,
        vec![ShardInput {
            claims: claim.clone(),
            witness: SystemWitness::from_stage_1(vec![trace_a(), trace_b()], &system),
        }],
        vec![],
    );
    dump(&Made {
        dir: "grouped_prep",
        description: "2 circuits (with preprocessed table + cross-circuit grouped lookups), 1 shard",
        system: &system,
        cp,
        fp,
        batch: &batch,
        claims: &claim,
    });

    let batch = system.prove_batch(
        &key,
        vec![
            ShardInput {
                claims: claim.clone(),
                witness: SystemWitness::from_stage_1(vec![trace_a(), empty(2)], &system),
            },
            ShardInput {
                claims: vec![],
                witness: SystemWitness::from_stage_1(vec![empty(3), trace_b()], &system),
            },
        ],
        vec![],
    );
    dump(&Made {
        dir: "two_shard",
        description: "2 circuits (with preprocessed table + cross-circuit grouped lookups), 2 shards",
        system: &system,
        cp,
        fp,
        batch: &batch,
        claims: &claim,
    });

    let (system, key) = two_circuits(config(SMALL, false), true);
    let batch = system.prove_batch(
        &key,
        vec![ShardInput {
            claims: claim.clone(),
            witness: SystemWitness::from_stage_1(vec![trace_b(), trace_a()], &system),
        }],
        vec![],
    );
    dump(&Made {
        dir: "prep_first",
        description: "2 circuits, the one with a fixed table first, 1 shard",
        system: &system,
        cp,
        fp,
        batch: &batch,
        claims: &claim,
    });

    let (system, key) = one_circuit(config(SMALL, false));
    let claims = one_circuit_claims();
    let batch = system.prove_batch(
        &key,
        vec![ShardInput {
            claims: claims.clone(),
            witness: SystemWitness::from_stage_1(vec![one_circuit_trace()], &system),
        }],
        vec![],
    );
    dump(&Made {
        dir: "single_no_prep",
        description: "1 circuit (no preprocessed table), 1 lookup, 1 shard",
        system: &system,
        cp,
        fp,
        batch: &batch,
        claims: &claims,
    });
    let mut nonzero_cpow = batch.clone();
    nonzero_cpow.proofs[0].opening_proof.commit_pow_witnesses[0] = Val::ONE;
    write_or_compare(
        &fixture_root().join("single_no_prep/nonzero_cpow/proof.bin"),
        &nonzero_cpow.to_bytes().unwrap(),
    );

    let low = (
        CommitmentParameters {
            log_blowup: 2,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 4,
            commit_proof_of_work_bits: 1,
            query_proof_of_work_bits: 2,
        },
    );
    let (system, key) = one_circuit(config(low, false));
    let batch = system.prove_batch(
        &key,
        vec![ShardInput {
            claims: claims.clone(),
            witness: SystemWitness::from_stage_1(vec![one_circuit_trace()], &system),
        }],
        vec![],
    );
    system.verify_batch(&batch).unwrap();
    let dir = fixture_root().join("single_no_prep/below_floor");
    write_or_compare(&dir.join("system.bin"), &key_bytes(&system, low.0, low.1));
    write_or_compare(&dir.join("claims.bin"), &claims_bytes(&claims));
    write_or_compare(&dir.join("proof.bin"), &batch.to_bytes().unwrap());

    let start = Expr::main(0);
    let end = Expr::main(1);
    let active = Expr::main(2);
    let memseg = Expr::constant(v(16));
    let width_one = Expr::constant(Val::ONE);
    let (system, key) = System::new(
        config(SMALL, false),
        vec![CircuitInputs {
            main_width: 3,
            constraints: vec![
                active.clone() * (active.clone() - Expr::constant(Val::ONE)),
                active.clone() * (end.clone() - start.clone() - Expr::constant(v(2))),
            ],
            lookups: vec![
                Lookup::push(
                    active.clone(),
                    vec![memseg.clone(), width_one.clone(), start],
                ),
                Lookup::pull(active, vec![memseg, width_one, end]),
            ],
            lookup_group_size: 2,
            ..Default::default()
        }],
    );
    let segment = |from: u64, to: u64| {
        let mut values = vec![Val::ZERO; 12];
        values[0] = v(from);
        values[1] = v(to);
        values[2] = Val::ONE;
        SystemWitness::from_stage_1(vec![RowMajorMatrix::new(values, 3)], &system)
    };
    let batch = system.prove_batch(
        &key,
        vec![
            ShardInput {
                claims: vec![],
                witness: segment(0, 2),
            },
            ShardInput {
                claims: vec![],
                witness: segment(2, 4),
            },
        ],
        vec![
            BatchMessage::pull(vec![v(16), Val::ONE, Val::ZERO]),
            BatchMessage::push(vec![v(16), Val::ONE, v(4)]),
        ],
    );
    dump(&Made {
        dir: "memseg_two_shard",
        description: "1 circuit, 2 shards with valid MEMSEG=16 closure-pair BatchMessages",
        system: &system,
        cp,
        fp,
        batch: &batch,
        claims: &[],
    });
}

/* ---------------------------------------------------------------------- */
/* Fixtures at the presets of the soundness theorems                      */
/* ---------------------------------------------------------------------- */

/// `FriParams.compact400KBBalanced` of the Lean verifier: blowup `16`, a final
/// polynomial of `256` coefficients, folding by eight, `58` queries, `28` bits
/// of query grinding.
const BALANCED: (CommitmentParameters, FriParameters) = (
    CommitmentParameters {
        log_blowup: 4,
        cap_height: 0,
    },
    FriParameters {
        log_final_poly_len: 8,
        max_log_arity: 3,
        num_queries: 58,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 28,
    },
);

/// `FriParams.compact400KBFast` of the Lean verifier: blowup `16`, a final
/// polynomial of `256` coefficients, folding by eight, `62` queries, `24` bits
/// of query grinding.
const FAST: (CommitmentParameters, FriParameters) = (
    CommitmentParameters {
        log_blowup: 4,
        cap_height: 0,
    },
    FriParameters {
        log_final_poly_len: 8,
        max_log_arity: 3,
        num_queries: 62,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 24,
    },
);

/// The two circuits of [`two_circuits`] over `n` rows: circuit `A` counts
/// `x = 1, …, n` with `y = x²`, and circuit `B` holds the fixed table
/// `(i, i²)` for `i = 1, …, n`. At `n = 4` this is `two_circuits(config,
/// false)`.
fn two_circuits_n(config: Config, n: u64) -> (System<Config>, ProverKey<Config>) {
    let x = Expr::main(0);
    let y = Expr::main(1);
    let sel = Expr::main(2);
    let one = Expr::constant(Val::ONE);
    let a = CircuitInputs {
        main_width: 3,
        constraints: vec![
            -y.clone() + x.clone() * x.clone(),
            Expr::IsFirstRow
                * ((x.clone() + Expr::constant(v(100_000))) - Expr::constant(v(100_001))),
            Expr::IsLastRow * (x.clone() - Expr::constant(v(n))),
            Expr::IsTransition * (Expr::main_next(0) - x.clone() - one.clone()),
            sel.clone() * (sel.clone() - one.clone()),
            Expr::IsFirstRow * (sel.clone() - one.clone()),
            Expr::IsTransition * Expr::main_next(2),
        ],
        lookups: vec![
            Lookup::pull(sel.clone(), vec![one.clone(), x.clone(), y.clone()]),
            Lookup::push(one, vec![Expr::constant(v(2)), x.clone(), y.clone()]),
            Lookup::push(sel, vec![Expr::constant(v(3)), x, y]),
        ],
        lookup_group_size: 2,
        ..Default::default()
    };
    let p0 = Expr::preprocessed(0);
    let p1 = Expr::preprocessed(1);
    let b = CircuitInputs {
        main_width: 2,
        preprocessed: Some(RowMajorMatrix::new(
            (1..=n).flat_map(|i| [i, i * i]).map(v).collect(),
            2,
        )),
        constraints: vec![p0.clone() * p0.clone() - p1.clone()],
        lookups: vec![
            Lookup::pull(
                Expr::main(0),
                vec![Expr::constant(v(2)), p0.clone(), p1.clone()],
            ),
            Lookup::pull(Expr::main(1), vec![Expr::constant(v(3)), p0, p1]),
        ],
        lookup_group_size: 1,
        ..Default::default()
    };
    System::new(config, vec![a, b])
}

/// The trace of circuit `A` of [`two_circuits_n`]: rows `(i, i², [i = 1])`.
fn trace_a_n(n: u64) -> RowMajorMatrix<Val> {
    let values = (1..=n)
        .flat_map(|i| [i, i * i, u64::from(i == 1)])
        .map(v)
        .collect();
    RowMajorMatrix::new(values, 3)
}

/// The multiplicities of circuit `B` of [`two_circuits_n`]: `B` pulls
/// `(2, i, i²)` once on every row but the first, where it pulls `(2, 1, 1)`
/// `first_2` times, and pulls `(3, 1, 1)` `first_3` times.
fn trace_b_n(n: u64, first_2: u64, first_3: u64) -> RowMajorMatrix<Val> {
    let values = (0..n)
        .flat_map(|row| if row == 0 { [first_2, first_3] } else { [1, 0] })
        .map(v)
        .collect();
    RowMajorMatrix::new(values, 2)
}

/// The messages that close [`three_shards_with_messages`] and
/// [`one_shard_with_messages`]: a push of `(2, 1, 1)` for the extra pull of it
/// by circuit `B`, and a pull of `(3, 1, 1)` for the push of it by circuit `A`
/// that no circuit pulls.
fn closing_messages() -> Vec<BatchMessage<Config>> {
    vec![
        BatchMessage::push(vec![v(2), v(1), v(1)]),
        BatchMessage::pull(vec![v(3), v(1), v(1)]),
    ]
}

/// The system of [`two_circuits_n`] in three shards, balanced only together
/// with [`closing_messages`]: shard `0` runs both circuits and balances by
/// itself; shard `1` runs circuit `A` alone; shard `2` runs circuit `B` alone,
/// pulling `(2, 1, 1)` twice and `(3, 1, 1)` not at all.
fn three_shards_with_messages(system: &System<Config>, n: u64) -> Vec<ShardInput<Config>> {
    let claim = vec![v(1), v(1), v(1)];
    vec![
        ShardInput {
            claims: vec![claim.clone()],
            witness: SystemWitness::from_stage_1(vec![trace_a_n(n), trace_b_n(n, 1, 1)], system),
        },
        ShardInput {
            claims: vec![claim],
            witness: SystemWitness::from_stage_1(vec![trace_a_n(n), empty(2)], system),
        },
        ShardInput {
            claims: vec![],
            witness: SystemWitness::from_stage_1(vec![empty(3), trace_b_n(n, 2, 0)], system),
        },
    ]
}

/// The system of [`two_circuits_n`] in one shard, balanced only together with
/// [`closing_messages`]: circuit `B` pulls `(2, 1, 1)` twice and `(3, 1, 1)`
/// not at all.
fn one_shard_with_messages(system: &System<Config>, n: u64) -> Vec<ShardInput<Config>> {
    vec![ShardInput {
        claims: vec![vec![v(1), v(1), v(1)]],
        witness: SystemWitness::from_stage_1(vec![trace_a_n(n), trace_b_n(n, 2, 0)], system),
    }]
}

/// Batches with nonzero claims and messages at the FRI presets of the Lean
/// soundness theorems: three pinned shards at the multi-circuit profile,
/// `compact400KBBalanced` and `ultraCompact400KBZk`, and one unpinned shard at
/// `compact400KBBalanced`, `compact400KBFast` and `ultraCompact400KBZk`. The
/// presets that fold by eight need traces of at least `2^9` rows.
fn hypothesis_fixtures() {
    for (dir, description, p, n) in [
        (
            "pinned_three_shard_messages",
            "2 circuits of 4 rows (fixed table, grouped lookups), 3 shards, stage-1 pinning, \
             2 BatchMessages, multi-circuit profile",
            MULTI_CIRCUIT,
            4,
        ),
        (
            "pinned_three_shard_balanced",
            "2 circuits of 512 rows (fixed table, grouped lookups), 3 shards, stage-1 pinning, \
             2 BatchMessages, compact400KBBalanced parameters",
            BALANCED,
            512,
        ),
        (
            "pinned_three_shard_ultra",
            "2 circuits of 512 rows (fixed table, grouped lookups), 3 shards, stage-1 pinning, \
             2 BatchMessages, ultraCompact400KBZk parameters",
            EP1_ULTRA,
            512,
        ),
    ] {
        let (system, key) = two_circuits_n(config(p, true), n);
        let shards = three_shards_with_messages(&system, n);
        let claims = flat_claims(&shards);
        let batch = system.prove_batch(&key, shards, closing_messages());
        assert_eq!(batch.proofs[1].active, vec![true, false]);
        assert_eq!(batch.proofs[2].active, vec![false, true]);
        dump(&Made {
            dir,
            description,
            system: &system,
            cp: p.0,
            fp: p.1,
            batch: &batch,
            claims: &claims,
        });
    }

    for (dir, description, p) in [
        (
            "unpinned_one_shard_balanced",
            "2 circuits of 512 rows (fixed table, grouped lookups), 1 shard, no pinning, \
             2 BatchMessages, compact400KBBalanced parameters",
            BALANCED,
        ),
        (
            "unpinned_one_shard_fast",
            "2 circuits of 512 rows (fixed table, grouped lookups), 1 shard, no pinning, \
             2 BatchMessages, compact400KBFast parameters",
            FAST,
        ),
        (
            "unpinned_one_shard_ultra_keyed",
            "2 circuits of 512 rows (fixed table, grouped lookups), 1 shard, no pinning, \
             2 BatchMessages, ultraCompact400KBZk parameters",
            EP1_ULTRA,
        ),
    ] {
        let (system, key) = two_circuits_n(config(p, false), 512);
        assert_eq!(system.config.max_log_degree(), 27);
        let shards = one_shard_with_messages(&system, 512);
        let claims = flat_claims(&shards);
        let batch = system.prove_batch(&key, shards, closing_messages());
        dump(&Made {
            dir,
            description,
            system: &system,
            cp: p.0,
            fp: p.1,
            batch: &batch,
            claims: &claims,
        });
    }
}

#[test]
#[ignore = "grinds 28 and 30 bits of proof of work; run with --release -- --ignored"]
fn v6_byte_fixtures() {
    original_fixtures();
    pinned_fixtures();
    one_shard_fixtures();
    endpoint_1_fixtures();
    unpinned_one_shard_fixtures();
    hypothesis_fixtures();
}

#[test]
#[ignore = "grinds 24, 28 and 30 bits of proof of work; run with --release -- --ignored"]
fn v6_hypothesis_fixtures() {
    hypothesis_fixtures();
}

#[test]
#[ignore = "grinds 30 bits of proof of work; run with --release -- --ignored"]
fn v6_unpinned_one_shard_fixtures() {
    unpinned_one_shard_fixtures();
}

#[test]
fn pinned_flag_is_the_eighth_parameter() {
    let (cp, fp) = SMALL;
    let (plain, _) = one_circuit(config(SMALL, false));
    let (pinned, _) = one_circuit(config(SMALL, true));
    let plain_bytes = key_bytes(&plain, cp, fp);
    let pinned_bytes = key_bytes(&pinned, cp, fp);
    let flag = KEY_HEADER_LEN - 2;
    assert_eq!(&plain_bytes[flag..flag + 2], &[0, 0]);
    assert_eq!(&pinned_bytes[flag..flag + 2], &[1, 0]);
    assert_eq!(key_header(&plain_bytes), Ok(false));
    assert_eq!(key_header(&pinned_bytes), Ok(true));
    let mut expected = plain_bytes;
    expected[flag] = 1;
    assert_eq!(expected, pinned_bytes);
}

/// Every checked-in key is in the current layout, and the keys of layout `6`
/// (seven parameters, no pinning flag) are rejected by their version, not
/// read with their circuit count taken for the flag.
#[test]
fn key_layout_version_is_checked() {
    let root = fixture_root();
    let current = [
        "ep1_balanced",
        "ep1_compact",
        "grouped_prep",
        "memseg_two_shard",
        "pinned_one_shard",
        "pinned_one_shard_8ary",
        "pinned_three_shard",
        "pinned_three_shard_8ary",
        "pinned_three_shard_balanced",
        "pinned_three_shard_messages",
        "pinned_three_shard_ultra",
        "prep_first",
        "single_no_prep",
        "single_no_prep/below_floor",
        "two_shard",
        "unpinned_one_shard_balanced",
        "unpinned_one_shard_fast",
        "unpinned_one_shard_ultra_keyed",
    ];
    for dir in current {
        let bytes = std::fs::read(root.join(dir).join("system.bin")).unwrap();
        assert!(
            key_header(&bytes).is_ok(),
            "{dir}: {:?}",
            key_header(&bytes)
        );
    }
    for name in [
        "grouped_prep",
        "memseg_two_shard",
        "prep_first",
        "single_no_prep",
        "two_shard",
    ] {
        let bytes = std::fs::read(root.join("legacy_v6_keys").join(format!("{name}.bin"))).unwrap();
        assert_eq!(&bytes[..2], &[6, 0], "{name}");
        let err = key_header(&bytes).expect_err(name);
        assert!(err.contains("layout version"), "{name}: {err}");
        // The same key relabelled with the current version is still not a
        // key of the current layout: its circuit count lands on the flag.
        let mut relabelled = bytes.clone();
        relabelled[..2].copy_from_slice(&KEY_VERSION.to_le_bytes());
        let current = std::fs::read(root.join(name).join("system.bin")).unwrap();
        assert_ne!(relabelled, current, "{name}");
        assert_eq!(
            &current[..KEY_HEADER_LEN - 2],
            &relabelled[..KEY_HEADER_LEN - 2]
        );
        assert_eq!(
            &current[KEY_HEADER_LEN..],
            &relabelled[KEY_HEADER_LEN - 2..],
            "{name}: the current layout is layout 6 with the flag inserted"
        );
    }
}

#[test]
fn pinned_batch_requires_the_z0_openings() {
    let quick = params(2, 1, 16, 0);
    let (system, key) = two_circuits(config(quick, true), false);
    let batch = system.prove_batch(&key, three_shards(&system), vec![]);
    system.verify_batch(&batch).unwrap();
    let unopened = without_pin_openings(&system, &key, &batch, three_shards(&system));
    assert!(system.verify_batch(&unopened).is_err());
    for shard in 0..3 {
        assert!(
            system
                .verify_batch_shard(
                    &unopened.preamble,
                    &unopened.pinned,
                    shard,
                    &unopened.proofs[shard]
                )
                .is_err()
        );
    }
}

/// The batches of [`hypothesis_fixtures`], pinned or not, verify with both
/// closing messages and fail with either one dropped.
#[test]
fn closing_messages_are_all_needed() {
    let quick = params(2, 1, 16, 0);
    for pinning in [true, false] {
        let (system, key) = two_circuits_n(config(quick, pinning), 4);
        for shards in [three_shards_with_messages, one_shard_with_messages] {
            let messages = closing_messages();
            let batch = system.prove_batch(&key, shards(&system, 4), messages.clone());
            system.verify_batch(&batch).unwrap();
            for dropped in 0..messages.len() {
                let mut fewer = messages.clone();
                fewer.remove(dropped);
                let batch = system.prove_batch(&key, shards(&system, 4), fewer);
                assert!(
                    system.verify_batch(&batch).is_err(),
                    "message {dropped} dropped"
                );
            }
        }
    }
}

/// [`two_circuits_n`] at four rows is [`two_circuits`].
#[test]
fn two_circuits_n_extends_two_circuits() {
    let quick = params(2, 1, 16, 0);
    let (four, _) = two_circuits_n(config(quick, true), 4);
    let (fixed, _) = two_circuits(config(quick, true), false);
    let (cp, fp) = quick;
    assert_eq!(key_bytes(&four, cp, fp), key_bytes(&fixed, cp, fp));
    assert_eq!(trace_a_n(4), trace_a());
    assert_eq!(trace_b_n(4, 1, 1), trace_b());
}

#[test]
fn one_shard_proofs_are_one_shard_batches() {
    let quick = params(2, 1, 16, 0);
    let (system, key) = two_circuits(config(quick, true), false);
    let claims = [vec![v(1), v(1), v(1)]];
    let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
    let witness = || SystemWitness::from_stage_1(vec![trace_a(), trace_b()], &system);
    let one = system
        .prove_one_shard(&key, &claim_refs, system.prove_stage_1(witness()))
        .unwrap();
    system.verify_one_shard(&claim_refs, &one).unwrap();
    let batch = system.prove_batch(
        &key,
        vec![ShardInput {
            claims: claims.to_vec(),
            witness: witness(),
        }],
        vec![],
    );
    assert_eq!(one.to_bytes().unwrap(), batch.to_bytes().unwrap());
}

/// Encodings of a valid proof that the verifier must reject because they are
/// not the canonical encoding of it: a nonzero grinding witness where no
/// grinding is configured, and a present but empty round of fixed-trace
/// openings for a key without fixed traces. The Lean verifier reads the same
/// files (`noncanonical/`) and must reject the same ones.
#[test]
fn noncanonical_encodings_are_rejected() {
    let no_grinding = params(4, 1, 77, 0);
    let (cp, fp) = no_grinding;
    let (system, key) = one_circuit(config(no_grinding, false));
    let claims = one_circuit_claims();
    let batch = system.prove_batch(
        &key,
        vec![ShardInput {
            claims: claims.clone(),
            witness: SystemWitness::from_stage_1(vec![one_circuit_trace()], &system),
        }],
        vec![],
    );
    system.verify_batch(&batch).unwrap();
    assert!(batch.proofs[0].preprocessed_opened_values.is_none());

    let mut commit_pow = batch.clone();
    commit_pow.proofs[0].opening_proof.commit_pow_witnesses[0] = Val::ONE;
    let mut query_pow = batch.clone();
    query_pow.proofs[0].opening_proof.query_pow_witness = Val::ONE;
    let mut empty_prep = batch.clone();
    empty_prep.proofs[0].preprocessed_opened_values = Some(vec![]);

    let dir = fixture_root().join("noncanonical");
    write_or_compare(&dir.join("system.bin"), &key_bytes(&system, cp, fp));
    write_or_compare(&dir.join("claims.bin"), &claims_bytes(&claims));
    write_or_compare(&dir.join("proof.bin"), &batch.to_bytes().unwrap());
    for (name, mutant) in [
        ("commit_pow.bin", &commit_pow),
        ("query_pow.bin", &query_pow),
        ("empty_prep.bin", &empty_prep),
    ] {
        let bytes = mutant.to_bytes().unwrap();
        let decoded = BatchProof::<Config>::from_bytes(&bytes).unwrap();
        assert!(system.verify_batch(&decoded).is_err(), "{name} verified");
        write_or_compare(&dir.join(name), &bytes);
    }
}

/* ---------------------------------------------------------------------- */
/* Compact proofs (Ix's Endpoint 1 wire format)                           */
/* ---------------------------------------------------------------------- */

mod compact;

/// The three Endpoint 1 presets of the Lean verifier (`FriParams.compact400KBBalanced`,
/// `FriParams.ultraCompact400KBZk`, `compact400KBFast`): blowup `16`, folding by eight, a final
/// polynomial of `256` coefficients, and `(queries, query grinding bits)` of `(58, 28)`,
/// `(55, 30)` and `(62, 24)`.
const fn ep1_preset(
    num_queries: usize,
    query_proof_of_work_bits: usize,
) -> (CommitmentParameters, FriParameters) {
    (
        CommitmentParameters {
            log_blowup: 4,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 8,
            max_log_arity: 3,
            num_queries,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits,
        },
    )
}

/// One circuit with a fixed column `p` of `2^9` rows, `p_i = i + 3`: the main trace
/// `(x, y, sel)` of [`one_circuit`] with `x = p`, and its pull of `(1, 0, x, y)`.
fn one_fixed_circuit(config: Config) -> (System<Config>, ProverKey<Config>) {
    let x = Expr::main(0);
    let y = Expr::main(1);
    let sel = Expr::main(2);
    let one = Expr::constant(Val::ONE);
    let column = (0..512u64).map(|i| v(i + 3)).collect();
    System::new(
        config,
        vec![CircuitInputs {
            main_width: 3,
            preprocessed: Some(RowMajorMatrix::new(column, 1)),
            constraints: vec![
                x.clone() - Expr::preprocessed(0),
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

/// For one system: the key, the claims, the compact encoding of a single proof
/// (`System::prove`, the protocol Ix ships) and the compact encoding of the
/// shard proof of a batch of one shard (`prove_one_shard`). Both decode back to
/// the proofs they encode, re-encode to the same bytes, and verify.
fn dump_compact(
    dir: &str,
    system: &System<Config>,
    key: &ProverKey<Config>,
    (cp, fp): (CommitmentParameters, FriParameters),
    trace: &RowMajorMatrix<Val>,
) {
    let claims = one_circuit_claims();
    let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
    let witness = || SystemWitness::from_stage_1(vec![trace.clone()], system);

    let single = system.prove(key, &claims[0], witness());
    system.verify(&claims[0], &single).unwrap();
    let single_bytes = compact::encode_v6(system, &single).unwrap();
    let decoded = compact::decode_v6(system, &single_bytes).unwrap();
    assert_eq!(compact::encode_v6(system, &decoded).unwrap(), single_bytes);
    system.verify(&claims[0], &decoded).unwrap();

    let batch = system
        .prove_one_shard(key, &claim_refs, system.prove_stage_1(witness()))
        .unwrap();
    system.verify_one_shard(&claim_refs, &batch).unwrap();
    let shard_bytes = compact::encode_v6(system, &batch.proofs[0]).unwrap();
    let decoded_shard = compact::decode_v6(system, &shard_bytes).unwrap();
    assert_eq!(
        compact::encode_v6(system, &decoded_shard).unwrap(),
        shard_bytes
    );
    let mut rebuilt = batch.clone();
    rebuilt.proofs[0] = decoded_shard;
    system.verify_one_shard(&claim_refs, &rebuilt).unwrap();

    // The two transcripts differ: neither proof verifies under the other protocol.
    assert!(system.verify(&claims[0], &batch.proofs[0]).is_err());
    let mut swapped = batch.clone();
    swapped.proofs[0] = single;
    assert!(system.verify_one_shard(&claim_refs, &swapped).is_err());

    let root = fixture_root().join(dir);
    write_or_compare(&root.join("system.bin"), &key_bytes(system, cp, fp));
    write_or_compare(&root.join("claims.bin"), &claims_bytes(&claims));
    write_or_compare(&root.join("single.bin"), &single_bytes);
    write_or_compare(&root.join("one_shard.bin"), &shard_bytes);
}

fn compact_fixtures() {
    for (name, preset) in [
        ("balanced", ep1_preset(58, 28)),
        ("ultra", ep1_preset(55, 30)),
        ("fast", ep1_preset(62, 24)),
    ] {
        let (system, key) = one_circuit(config(preset, false));
        assert_eq!(system.config.max_log_degree(), 27);
        dump_compact(
            &format!("compact_{name}"),
            &system,
            &key,
            preset,
            &one_circuit_trace_512(),
        );
        let (system, key) = one_fixed_circuit(config(preset, false));
        dump_compact(
            &format!("compact_{name}_fixed"),
            &system,
            &key,
            preset,
            &one_circuit_trace_512(),
        );
    }
}

#[test]
#[ignore = "grinds 24 to 30 bits of proof of work; run with --release -- --ignored"]
fn v6_compact_fixtures() {
    compact_fixtures();
}

//! The JSON encoding of a vector. The schema is documented in the README.

use multi_stark::config::{PcsProof, ProofConfig};
use multi_stark::expr::{RowOffset, Source};
use multi_stark::graph::{ConstraintGraph, Node, NodeId};
use multi_stark::p3_field::{BasedVectorSpace, PrimeField64};
use p3_symmetric::MerkleCap;
use multi_stark::prover::Proof;
use multi_stark::system::{Circuit, System};
use multi_stark::types::{ExtVal3, GoldilocksBlake3V6ZkConfig as Cfg, Val};

use crate::json::Json;

pub type Commitment = MerkleCap<Val, [u8; 32]>;

/// The single root of a commitment (cap height 0).
pub fn root(c: &Commitment) -> [u8; 32] {
    assert_eq!(c.num_roots(), 1, "cap height 0 gives one root");
    c.roots()[0]
}

pub fn j_val(x: Val) -> Json {
    Json::Num(x.as_canonical_u64())
}

pub fn j_ext(e: ExtVal3) -> Json {
    let c: &[Val] = e.as_basis_coefficients_slice();
    Json::Arr(c.iter().map(|&x| j_val(x)).collect())
}

pub fn j_bytes(bytes: &[u8]) -> Json {
    Json::arr(bytes, |b| Json::Num(*b as u64))
}

pub fn j_vals(xs: &[Val]) -> Json {
    Json::arr(xs, |x| j_val(*x))
}

pub fn j_exts(es: &[ExtVal3]) -> Json {
    Json::arr(es, |e| j_ext(*e))
}

pub fn j_nums(ns: &[usize]) -> Json {
    Json::arr(ns, |n| Json::num(*n))
}

pub fn j_commitment(c: &Commitment) -> Json {
    j_bytes(&root(c))
}

fn j_id(id: NodeId) -> Json {
    Json::num(id.index())
}

fn j_node(node: &Node<Val>) -> Json {
    let op = |name: &str| ("op", Json::str(name));
    match *node {
        Node::Const(value) => Json::Obj(vec![op("const"), ("value", j_val(value))]),
        Node::Var(col) => Json::Obj(vec![
            op("var"),
            (
                "source",
                Json::str(match col.source {
                    Source::Preprocessed => "preprocessed",
                    Source::Main => "main",
                    Source::Stage2 => "stage2",
                }),
            ),
            ("next", Json::Bool(col.offset == RowOffset::Next)),
            ("index", Json::num(col.index as usize)),
        ]),
        Node::Public(index) => Json::Obj(vec![op("public"), ("index", Json::num(index as usize))]),
        Node::IsFirstRow => Json::Obj(vec![op("is_first_row")]),
        Node::IsLastRow => Json::Obj(vec![op("is_last_row")]),
        Node::IsTransition => Json::Obj(vec![op("is_transition")]),
        Node::Add(a, b) => Json::Obj(vec![op("add"), ("a", j_id(a)), ("b", j_id(b))]),
        Node::Sub(a, b) => Json::Obj(vec![op("sub"), ("a", j_id(a)), ("b", j_id(b))]),
        Node::Mul(a, b) => Json::Obj(vec![op("mul"), ("a", j_id(a)), ("b", j_id(b))]),
        Node::Neg(a) => Json::Obj(vec![op("neg"), ("a", j_id(a))]),
    }
}

fn j_graph(graph: &ConstraintGraph<Val>) -> Json {
    Json::Obj(vec![
        ("nodes", Json::arr(&graph.nodes, j_node)),
        ("zeros", Json::arr(&graph.zeros, |id| j_id(*id))),
        (
            "lookups",
            Json::arr(&graph.lookups, |lookup| {
                Json::Obj(vec![
                    ("multiplicity", j_id(lookup.multiplicity)),
                    ("args", Json::arr(&lookup.args, |id| j_id(*id))),
                ])
            }),
        ),
    ])
}

fn j_circuit(circuit: &Circuit<Val>) -> Json {
    Json::Obj(vec![
        ("main_width", Json::num(circuit.main_width)),
        ("preprocessed_width", Json::num(circuit.preprocessed_width)),
        ("preprocessed_height", Json::num(circuit.preprocessed_height)),
        ("num_lookups", Json::num(circuit.num_lookups)),
        ("stage_2_width", Json::num(circuit.stage_2_width)),
        ("num_publics", Json::num(circuit.num_publics)),
        ("lookup_group_size", Json::num(circuit.lookup_group_size)),
        ("constraint_count", Json::num(circuit.constraint_count())),
        ("max_constraint_degree", Json::num(circuit.max_constraint_degree())),
        ("quotient_degree", Json::num(circuit.quotient_degree())),
        ("quotient_degree_zk", Json::num(circuit.quotient_degree_for(true))),
        ("graph", j_graph(&circuit.graph)),
    ])
}

/// The verifying key, with the `v6-zk` configuration values the transcript binds.
pub fn j_system(system: &System<Cfg>) -> Json {
    let cfg = &system.config;
    let fri = cfg.fri_parameters();
    Json::Obj(vec![
        (
            "params",
            Json::Obj(vec![
                ("log_blowup", Json::num(cfg.log_blowup())),
                ("cap_height", Json::num(cfg.cap_height())),
                ("log_final_poly_len", Json::num(fri.log_final_poly_len)),
                ("max_log_arity", Json::num(fri.max_log_arity)),
                ("num_queries", Json::num(fri.num_queries)),
                ("commit_proof_of_work_bits", Json::num(fri.commit_proof_of_work_bits)),
                ("query_proof_of_work_bits", Json::num(fri.query_proof_of_work_bits)),
            ]),
        ),
        (
            "zk",
            Json::Obj(vec![
                ("randomizer_width", Json::num(cfg.zk_randomizer_width())),
                ("min_log_degree", Json::num(cfg.min_log_degree())),
                ("max_log_degree", Json::num(cfg.max_log_degree())),
                ("max_log_quotient_domain", Json::num(cfg.max_log_quotient_domain())),
                ("max_quotient_degree", Json::num(cfg.max_quotient_degree())),
                ("challenger_seed", j_bytes(cfg.challenger_seed())),
            ]),
        ),
        ("vk_digest", j_bytes(&system.vk_digest)),
        (
            "preprocessed_commit",
            Json::opt(system.preprocessed_commit.as_ref(), j_commitment),
        ),
        (
            "preprocessed_indices",
            Json::arr(&system.preprocessed_indices, |slot| Json::opt(*slot, Json::num)),
        ),
        ("circuits", Json::arr(&system.circuits, j_circuit)),
    ])
}

fn j_hiding(salts: &[Vec<[u8; 16]>], siblings: &[[u8; 32]]) -> Json {
    Json::Obj(vec![
        ("salts", Json::arr(salts, |group| Json::arr(group, |s| j_bytes(s)))),
        ("sibling_hashes", Json::arr(siblings, |d| j_bytes(d))),
    ])
}

fn j_fri_proof(proof: &PcsProof<Cfg>) -> Json {
    Json::Obj(vec![
        ("commit_phase_commits", Json::arr(&proof.commit_phase_commits, j_commitment)),
        ("commit_pow_witnesses", j_vals(&proof.commit_pow_witnesses)),
        ("final_poly", j_exts(&proof.final_poly)),
        ("query_pow_witness", j_val(proof.query_pow_witness)),
        (
            "input_openings",
            Json::arr(&proof.input_openings, |opening| {
                Json::Obj(vec![
                    (
                        "opened_values",
                        Json::arr(&opening.opened_values, |rows| Json::arr(rows, |row| j_vals(row))),
                    ),
                    (
                        "opening_proof",
                        j_hiding(&opening.opening_proof.salts, &opening.opening_proof.pruned.sibling_hashes),
                    ),
                ])
            }),
        ),
        (
            "commit_phase_openings",
            Json::arr(&proof.commit_phase_openings, |opening| {
                Json::Obj(vec![
                    ("log_arity", Json::num(opening.log_arity as usize)),
                    ("sibling_values", Json::arr(&opening.sibling_values, |v| j_exts(v))),
                    (
                        "opening_proof",
                        j_hiding(&opening.opening_proof.salts, &opening.opening_proof.pruned.sibling_hashes),
                    ),
                ])
            }),
        ),
    ])
}

/// `[matrix][point][column]`.
fn j_opened(round: &[Vec<Vec<ExtVal3>>]) -> Json {
    Json::arr(round, |matrix| Json::arr(matrix, |point| j_exts(point)))
}

pub fn j_proof(proof: &Proof<Cfg>) -> Json {
    let log_degrees: Vec<usize> = proof.log_degrees.iter().map(|&d| d as usize).collect();
    Json::Obj(vec![
        ("active", Json::arr(&proof.active, |b| Json::Bool(*b))),
        (
            "commitments",
            Json::Obj(vec![
                ("stage_1_trace", j_commitment(&proof.commitments.stage_1_trace)),
                ("stage_2_trace", j_commitment(&proof.commitments.stage_2_trace)),
                ("quotient_chunks", j_commitment(&proof.commitments.quotient_chunks)),
            ]),
        ),
        ("intermediate_accumulators", j_exts(&proof.intermediate_accumulators)),
        ("log_degrees", j_nums(&log_degrees)),
        ("quotient_opened_values", j_opened(&proof.quotient_opened_values)),
        (
            "preprocessed_opened_values",
            Json::opt(proof.preprocessed_opened_values.as_deref(), j_opened),
        ),
        ("stage_1_opened_values", j_opened(&proof.stage_1_opened_values)),
        ("stage_2_opened_values", j_opened(&proof.stage_2_opened_values)),
        ("opening_proof", j_fri_proof(&proof.opening_proof)),
    ])
}

pub fn j_claims(claims: &[Vec<Val>]) -> Json {
    Json::arr(claims, |claim| j_vals(claim))
}

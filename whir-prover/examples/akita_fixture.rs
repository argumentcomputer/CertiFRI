//! Generate a public CPU fixture for the Akita trace adapter.
//!
//! This key is specific to one test circuit. It has no IxVM deployment
//! authority. Usage: akita_fixture NEW_DIRECTORY [--trace]

use std::{env, fs, path::PathBuf};

use multi_stark::batch::ShardInput;
use multi_stark::expr::Expr;
use multi_stark::lookup::Lookup;
use multi_stark::p3_matrix::dense::RowMajorMatrix;
use multi_stark::system::{CircuitInputs, System, SystemWitness};
use multi_stark::types::{CommitmentParameters, FriParameters, GoldilocksBlake2b512V7Config};
use p3_field::PrimeCharacteristicRing;
use whir_prover::field_ext5::{bytes_to_digest64, digest64_to_bytes, push_val_le};
use whir_prover::v7_wire::{
    DecodedV7System, V7FriParams, V7KeyCircuit, V7Lookup, V7Node, decode_v7_key_bytes,
    decode_v7_pinned_batch_proof, encode_v7_key_bytes, validate_v7_circuit, verify_v7_batch_ref,
};
use whir_prover::{Val, build_akita_trace, measure_akita_execution, v7_claim_digest64};

// Same graph conversion as the live multi-stark test in whir_v7_tests.rs.
fn layout8(sys: &System<GoldilocksBlake2b512V7Config>) -> Vec<u8> {
    use multi_stark::expr::{RowOffset, Source};
    use multi_stark::graph::Node;
    let cp = sys.config.commitment_params();
    let fp = sys.config.fri_params();
    let params = V7FriParams {
        log_blowup: cp.log_blowup,
        cap_height: cp.cap_height,
        log_final_poly_len: fp.log_final_poly_len,
        max_log_arity: fp.max_log_arity,
        num_queries: fp.num_queries,
        commit_pow_bits: fp.commit_proof_of_work_bits,
        query_pow_bits: fp.query_proof_of_work_bits,
        stage_1_pinning: true,
    };
    let circuits: Vec<V7KeyCircuit> = sys
        .circuits
        .iter()
        .map(|c| {
            let nodes: Vec<V7Node> = c
                .graph
                .nodes
                .iter()
                .map(|nd| match *nd {
                    Node::Const(v) => V7Node::Const(v),
                    Node::Var(cr) => V7Node::Var {
                        source: match cr.source {
                            Source::Preprocessed => 0,
                            Source::Main => 1,
                            Source::Stage2 => 2,
                        },
                        next: matches!(cr.offset, RowOffset::Next),
                        col: u16::try_from(cr.index).unwrap(),
                    },
                    Node::Public(i) => V7Node::Public(u8::try_from(i).unwrap()),
                    Node::IsFirstRow => V7Node::IsFirstRow,
                    Node::IsLastRow => V7Node::IsLastRow,
                    Node::IsTransition => V7Node::IsTransition,
                    Node::Add(a, b) => {
                        V7Node::Add(u16::try_from(a.0).unwrap(), u16::try_from(b.0).unwrap())
                    }
                    Node::Sub(a, b) => {
                        V7Node::Sub(u16::try_from(a.0).unwrap(), u16::try_from(b.0).unwrap())
                    }
                    Node::Mul(a, b) => {
                        V7Node::Mul(u16::try_from(a.0).unwrap(), u16::try_from(b.0).unwrap())
                    }
                    Node::Neg(a) => V7Node::Neg(u16::try_from(a.0).unwrap()),
                })
                .collect();
            let zeros: Vec<u16> = c
                .graph
                .zeros
                .iter()
                .map(|z| u16::try_from(z.0).unwrap())
                .collect();
            let lookups: Vec<V7Lookup> = c
                .graph
                .lookups
                .iter()
                .map(|lk| V7Lookup {
                    multiplicity: u16::try_from(lk.multiplicity.0).unwrap(),
                    args: lk
                        .args
                        .iter()
                        .map(|a| u16::try_from(a.0).unwrap())
                        .collect(),
                })
                .collect();
            V7KeyCircuit {
                main_width: c.main_width,
                preprocessed_width: c.preprocessed_width,
                preprocessed_height: c.preprocessed_height,
                max_constraint_degree: c.max_constraint_degree,
                lookup_group_size: c.lookup_group_size,
                lookup_prefix_len: c.graph.lookup_prefix_len,
                nodes,
                zeros,
                lookups,
            }
        })
        .collect();
    let user_max_degrees: Vec<usize> = circuits
        .iter()
        .map(|c| validate_v7_circuit(params.log_blowup, c).unwrap())
        .collect();
    let preprocessed_commit = sys.preprocessed_commit.as_ref().map(|cap| cap.roots()[0]);
    let decoded = DecodedV7System {
        params,
        vk_digest_64: bytes_to_digest64(&sys.vk_digest_64),
        circuits,
        user_max_degrees,
        preprocessed_commit,
        preprocessed_indices: sys.preprocessed_indices.clone(),
    };
    encode_v7_key_bytes(&decoded)
}

fn main() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let usage = "akita_fixture NEW_DIRECTORY [--trace]";
    let out = PathBuf::from(args.next().ok_or(usage)?);
    let trace = match args.next() {
        None => false,
        Some(flag) if flag == "--trace" => true,
        _ => return Err(usage.into()),
    };
    if args.next().is_some() || out.exists() {
        return Err(usage.into());
    }

    let cfg = GoldilocksBlake2b512V7Config::new(
        CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 8,
            max_log_arity: 4,
            num_queries: 187,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 28,
        },
    );
    let row: Vec<Val> = (1u64..=18).map(Val::from_u64).collect();
    let circuit = CircuitInputs::<Val> {
        main_width: 1,
        preprocessed: None,
        constraints: vec![Expr::main(0) * (Expr::main(0) - Expr::constant(Val::ONE))],
        ext_constraints: vec![],
        lookups: vec![Lookup::pull(
            Expr::main(0),
            row.iter().copied().map(Expr::constant).collect(),
        )],
        lookup_group_size: 1,
    };
    let (system, pk) = System::new(cfg, [circuit]);
    let vk = layout8(&system);
    let sys = decode_v7_key_bytes(&vk, true).map_err(|e| format!("key: {e:?}"))?;
    let auth = digest64_to_bytes(&sys.vk_auth_digest_64());
    let mut claims = Vec::with_capacity(160);
    claims.extend_from_slice(&1u64.to_le_bytes());
    claims.extend_from_slice(&18u64.to_le_bytes());
    for v in &row {
        push_val_le(&mut claims, *v);
    }
    let claim_digest = digest64_to_bytes(&v7_claim_digest64(&claims[16..]));

    // One active lookup balances the original claim. A 512-row trace
    // exercises a fold above the final polynomial degree bound 256.
    let mut selector = vec![Val::ZERO; 512];
    selector[0] = Val::ONE;
    let witness = SystemWitness::from_stage_1(vec![RowMajorMatrix::new(selector, 1)], &system);
    let shard = ShardInput {
        claims: vec![row],
        witness,
    };
    let batch = system.prove_batch(&pk, vec![shard], vec![]);
    system
        .verify_batch(&batch)
        .map_err(|e| format!("native batch: {e:?}"))?;
    let raw = batch
        .to_bytes()
        .map_err(|e| format!("batch encoding: {e:?}"))?;
    let proof = decode_v7_pinned_batch_proof(&raw).map_err(|e| format!("batch: {e:?}"))?;
    verify_v7_batch_ref(&sys, &proof).map_err(|e| format!("reference batch: {e:?}"))?;
    if digest64_to_bytes(&proof.claim_digest_64()) != claim_digest {
        return Err("claim digest differs".into());
    }

    let mut transparent = vec![0xf9, 0, 0, 6, 5, 3, 187, 0, 28, 4, 8, 0, 0];
    transparent.extend_from_slice(&digest64_to_bytes(&sys.vk_digest_64));
    transparent.extend_from_slice(&claim_digest);
    transparent.extend_from_slice(&raw);
    let mut aggregate = b"IXV7AG0\0".to_vec();
    aggregate.extend_from_slice(&raw);

    fs::create_dir(&out).map_err(|e| e.to_string())?;
    for (name, bytes) in [
        ("key.vk", vk.as_slice()),
        ("batch.bin", raw.as_slice()),
        ("claims.bin", claims.as_slice()),
        ("auth.bin", auth.as_slice()),
        ("claim-digest.bin", claim_digest.as_slice()),
        ("transparent.bin", transparent.as_slice()),
        ("aggregate.bin", aggregate.as_slice()),
    ] {
        fs::write(out.join(name), bytes).map_err(|e| e.to_string())?;
    }
    println!(
        "fixture key={} proof={} claims={}",
        vk.len(),
        raw.len(),
        claims.len()
    );
    if trace {
        let work = measure_akita_execution(&vk, &aggregate, &claims, &auth)?;
        println!("interpreter {work:?}");
        let result = build_akita_trace(&vk, &transparent, &claims, &auth)
            .map_err(|e| format!("trace: {e:?}"))?;
        assert!(work.air_dimensions_fit);
        assert_eq!(work.steps, result.steps);
        assert_eq!(work.macros, result.macros);
        assert_eq!(work.log_n, result.log_n);
        assert_eq!(
            work.rom_digest,
            digest64_to_bytes(&result.air.compiled.prog_rom_digest_64)
        );
        println!(
            "AIR columns={} rows={}",
            result.cols.len(),
            result.cols[0].len()
        );
        drop(result);
        let mut wrong_key = auth;
        wrong_key[17] ^= 1;
        assert!(build_akita_trace(&vk, &raw, &claims, &wrong_key).is_err());
        let mut wrong_claim = claims.clone();
        wrong_claim[16] ^= 1;
        assert!(build_akita_trace(&vk, &raw, &wrong_claim, &auth).is_err());
        for idx in [1, 2, 4, 6, 8, 9, 10, 12, 13, 77] {
            transparent[idx] ^= 1;
            assert!(build_akita_trace(&vk, &transparent, &claims, &auth).is_err());
            transparent[idx] ^= 1;
        }
        let mut invalid = raw;
        invalid[17] ^= 1;
        assert!(build_akita_trace(&vk, &invalid, &claims, &auth).is_err());
        println!("rejected wrong key, claim, ten header mutations and a body mutation");
    }
    Ok(())
}

//! The fixed traces of the `pinned_three_shard` key of the Lean verifier's
//! `v6` byte fixtures (`CryptixTest/CertiFRI/vectors/stark/v6-bytes`).
//!
//! The test builds the two-circuit system of `v6_byte_fixtures.rs` at the
//! multi-circuit profile with stage-1 pinning, writes the fixed traces the
//! system retains to `pinned_three_shard/fixed_trace.bin` under
//! `CERTIFRI_REGEN_FIXTURES` (and otherwise requires the file to hold them),
//! and checks that the circuit digest and the root of the preprocessed
//! commitment are the ones in the checked-in key `system.bin`. The Lean test
//! `CryptixTest/CertiFRI/Stark/FixedKeygen.lean` recomputes that root from
//! `fixed_trace.bin`.
//!
//! `fixed_trace.bin` holds little-endian `u64` words: the number of circuits,
//! then for each circuit the number of rows and of columns of its fixed trace
//! (both `0` when it has none) followed by its entries, row by row, as
//! canonical representatives.

use std::path::{Path, PathBuf};

use multi_stark::expr::Expr;
use multi_stark::lookup::Lookup;
use multi_stark::system::{CircuitInputs, System};
use multi_stark::types::{CommitmentParameters, FriParameters, GoldilocksBlake3V6Config, Val};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;

type Config = GoldilocksBlake3V6Config;

fn v(x: u64) -> Val {
    Val::from_u64(x)
}

/// The multi-circuit profile (blowup `4`, folding by two, `128` queries,
/// `20` bits of query grinding) with stage-1 pinning.
fn multi_circuit_pinned() -> Config {
    Config::new(
        CommitmentParameters {
            log_blowup: 2,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 128,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 20,
        },
    )
    .with_stage_1_pinning(true)
}

/// The two circuits of `two_circuits(_, false)` in `v6_byte_fixtures.rs`:
/// circuit `A` without a fixed table, then circuit `B` with the fixed table
/// of four rows `(i, i²)`.
fn two_circuits(config: Config) -> System<Config> {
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
    System::new(config, vec![a, b]).0
}

fn push_u64(buf: &mut Vec<u8>, x: u64) {
    buf.extend_from_slice(&x.to_le_bytes());
}

/// The fixed traces the system retains, in the format of `fixed_trace.bin`.
fn fixed_trace_bytes(system: &System<Config>) -> Vec<u8> {
    let mut buf = Vec::new();
    push_u64(&mut buf, system.circuits.len() as u64);
    for circuit in &system.circuits {
        match &circuit.preprocessed {
            None => {
                push_u64(&mut buf, 0);
                push_u64(&mut buf, 0);
            }
            Some(trace) => {
                push_u64(&mut buf, trace.height() as u64);
                push_u64(&mut buf, trace.width() as u64);
                for x in &trace.values {
                    push_u64(&mut buf, x.as_canonical_u64());
                }
            }
        }
    }
    buf
}

fn fixture_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../CryptixTest/CertiFRI/vectors/stark/v6-bytes/pinned_three_shard")
}

/// Writes `bytes` to `path` under `CERTIFRI_REGEN_FIXTURES`, and otherwise
/// requires the file to hold exactly `bytes`.
fn write_or_compare(path: &Path, bytes: &[u8]) {
    if std::env::var_os("CERTIFRI_REGEN_FIXTURES").is_some() {
        std::fs::write(path, bytes).unwrap();
    } else {
        let existing =
            std::fs::read(path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()));
        assert!(
            existing == bytes,
            "{} differs from the fixed traces of the system",
            path.display()
        );
    }
}

#[test]
fn pinned_three_shard_fixed_trace() {
    let system = two_circuits(multi_circuit_pinned());
    assert_eq!(system.preprocessed_indices, vec![None, Some(0)]);
    let dir = fixture_dir();
    write_or_compare(&dir.join("fixed_trace.bin"), &fixed_trace_bytes(&system));

    // The key: a 6-byte header, the 32-byte circuit digest, ..., then the
    // preprocessed trailer `1, u16 root count, roots` and one `u16` index
    // per circuit.
    let key = std::fs::read(dir.join("system.bin")).unwrap();
    assert_eq!(&key[6..38], &system.vk_digest[..]);
    let commit = system
        .preprocessed_commit
        .as_ref()
        .expect("a preprocessed commitment");
    let roots = commit.roots();
    assert_eq!(roots.len(), 1);
    let indices = 2 * system.circuits.len();
    let root_end = key.len() - indices;
    let root_start = root_end - 32;
    assert_eq!(&key[root_start - 3..root_start], &[1, 1, 0]);
    assert_eq!(&key[root_start..root_end], &roots[0][..]);
}

/// Entry `(row, col)` of the fixed trace of circuit `circuit` of
/// [`synthetic_system`]: a pseudo-random word, wrapping in 64 bits, reduced
/// modulo the order. The Lean test computes the same entries.
fn synthetic_entry(circuit: u64, row: u64, col: u64) -> Val {
    Val::from_u64(
        row.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(col.wrapping_mul(0xc2b2_ae3d_27d4_eb4f))
            .wrapping_add(circuit.wrapping_mul(0xd6e8_feb8_6659_fd93))
            .wrapping_add(row.wrapping_mul(row)),
    )
}

/// The fixed (height, width) of the circuits of [`synthetic_system`].
const SYNTHETIC_SHAPES: [(usize, usize); 2] = [(1 << 10, 3), (1 << 8, 2)];

/// Two circuits with fixed traces of `2^10 × 3` and `2^8 × 2` synthetic
/// entries ([`synthetic_entry`]), at the multi-circuit profile with stage-1
/// pinning: the commitment holds two matrices of different heights.
fn synthetic_system() -> System<Config> {
    let circuits = SYNTHETIC_SHAPES
        .iter()
        .enumerate()
        .map(|(ci, &(height, width))| {
            let values = (0..height as u64)
                .flat_map(|r| (0..width as u64).map(move |c| synthetic_entry(ci as u64, r, c)))
                .collect();
            CircuitInputs {
                main_width: 1,
                preprocessed: Some(RowMajorMatrix::new(values, width)),
                constraints: vec![
                    Expr::main(0) * Expr::preprocessed(0) - Expr::main(0) * Expr::preprocessed(0),
                ],
                ..Default::default()
            }
        });
    System::new(multi_circuit_pinned(), circuits).0
}

/// The root of the commitment to the synthetic fixed traces, which
/// `CryptixTest/CertiFRI/Stark/FixedKeygen.lean` recomputes with `FixedKeygen.fixedRoot`, is
/// `fixed-keygen/synthetic_root.bin` (written under `CERTIFRI_REGEN_FIXTURES`).
#[test]
fn synthetic_fixed_root() {
    let system = synthetic_system();
    assert_eq!(system.preprocessed_indices, vec![Some(0), Some(1)]);
    for (circuit, &(height, width)) in system.circuits.iter().zip(&SYNTHETIC_SHAPES) {
        let trace = circuit.preprocessed.as_ref().expect("a fixed trace");
        assert_eq!((trace.height(), trace.width()), (height, width));
    }
    let roots = system
        .preprocessed_commit
        .as_ref()
        .expect("a preprocessed commitment")
        .roots();
    assert_eq!(roots.len(), 1);
    let dir =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../CryptixTest/CertiFRI/vectors/stark/fixed-keygen");
    if std::env::var_os("CERTIFRI_REGEN_FIXTURES").is_some() {
        std::fs::create_dir_all(&dir).unwrap();
    }
    write_or_compare(&dir.join("synthetic_root.bin"), &roots[0][..]);
}

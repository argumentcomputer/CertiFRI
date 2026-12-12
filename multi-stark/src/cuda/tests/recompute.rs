use std::sync::Arc;

use p3_commit::{ExtensionMmcs, Mmcs, Pcs, PolynomialSpace};
use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing};
use p3_fri::FriParameters as InnerFriParameters;
use p3_goldilocks::Goldilocks;
use p3_matrix::Matrix;
use p3_matrix::bitrev::BitReversibleMatrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_symmetric::MerkleCap;
use p3_util::log2_strict_usize;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use super::*;
use crate::config::ProofConfig;
use crate::cuda::mmcs::{CudaCommitMmcs, CudaMatrixSource, CudaMmcs, CudaMmcsData};
use crate::cuda::pcs::CudaTwoAdicFriPcs;
use crate::cuda::recompute::{LdeStorage, RecomputeLde, hash_height_group};
use crate::expr::Expr;
use crate::lookup::Lookup;
use crate::p3_adapter::blake3_simd;
use crate::p3_adapter::domain_blake3::Blake3Domain;
use crate::p3_adapter::fri_batching::FriBatching;
use crate::system::{CircuitInputs, System};
use crate::types::{
    CommitmentParameters, DomainChallenger, ExtVal3, FriParameters, GoldilocksBlake3Config,
    GoldilocksBlake3V6Config,
};

fn random_matrix(seed: u64, height: usize, width: usize) -> RowMajorMatrix<Goldilocks> {
    let mut rng = SmallRng::seed_from_u64(seed);
    RowMajorMatrix::new(
        (0..height * width)
            .map(|_| Goldilocks::from_u64(rng.random::<u64>() % Goldilocks::ORDER_U64))
            .collect(),
        width,
    )
}

fn stored_lde(
    trace: &RowMajorMatrix<Goldilocks>,
    log_blowup: usize,
    shift: Goldilocks,
) -> RowMajorMatrix<Goldilocks> {
    Radix2DitParallel::<Goldilocks>::default()
        .coset_lde_batch(trace.clone(), log_blowup, shift)
        .bit_reverse_rows()
        .to_row_major_matrix()
}

/// Serializes the tests that set or read process-wide prover state: the
/// transform-domain cap, forced admission failures and the path counters.
static NTT_CAP: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn ntt_cap_lock() -> std::sync::MutexGuard<'static, ()> {
    NTT_CAP
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

fn rows_of(matrix: &RowMajorMatrix<Goldilocks>, start: usize, count: usize) -> Vec<Goldilocks> {
    let width = matrix.width();
    matrix.values[start * width..(start + count) * width].to_vec()
}

/// Row blocks, column panels, sampled rows, prefixes, the full LDE and
/// commit-time leaf digests regenerated from a trace equal the stored LDE.
#[test]
fn cuda_recompute_lde_regions_match_stored() {
    let _lock = ntt_cap_lock();
    let device = configured_device();
    let dft = CudaDft::without_auxiliary_devices(device);
    let log_blowup = 3;
    let shift = Goldilocks::GENERATOR;
    let trace = random_matrix(0x7e00, 512, 7);
    let expected = stored_lde(&trace, log_blowup, shift);
    let source = RecomputeLde::new(dft.clone(), Arc::new(trace.clone()), shift, log_blowup);
    assert_eq!(source.height(), expected.height());

    // Row blocks transformed from the uploaded trace while it is held, and
    // from the host trace once the hold is released.
    for held in [true, false] {
        let hold = held.then(|| {
            source
                .hold_device_trace(usize::MAX)
                .expect("an unbounded budget holds the trace")
        });
        assert!(held || source.hold_device_trace(0).is_none());
        for added_bits in 0..=log_blowup {
            let block_rows = trace.height() << added_bits;
            for block in 0..1 << (log_blowup - added_bits) {
                let full = source
                    .block_panel(added_bits, block, 0..trace.width())
                    .to_row_major_matrix();
                assert_eq!(
                    full.values,
                    rows_of(&expected, block * block_rows, block_rows),
                    "block {block} with {added_bits} added bits"
                );
                let panel = source
                    .block_panel(added_bits, block, 2..5)
                    .to_row_major_matrix();
                let expected_panel = extract_column_panel(
                    &RowMajorMatrix::new(rows_of(&expected, block * block_rows, block_rows), 7),
                    2,
                    3,
                );
                assert_eq!(panel, expected_panel, "panel of block {block}");
            }
        }
        drop(hold);
    }

    // Rows interpolated from the trace and rows of regenerated blocks, for
    // few rows and for more than are interpolated, under the commitment's
    // shift, another coset shift, and the trace subgroup itself (where some
    // rows are trace rows and interpolation does not apply).
    let indices = [0usize, 1, 2, 511, 512, 1000, 4095, 2049, 1000];
    let many: Vec<usize> = (0..300).map(|i| (i * 37) % 4096).collect();
    for row_shift in [
        shift,
        Goldilocks::GENERATOR.square() * Goldilocks::two_adic_generator(14),
        Goldilocks::ONE,
    ] {
        let row_expected = stored_lde(&trace, log_blowup, row_shift);
        for regenerated in [false, true] {
            crate::cuda::recompute::FORCE_REGENERATED_ROWS
                .store(regenerated, std::sync::atomic::Ordering::SeqCst);
            for request in [&indices[..], &many[..]] {
                let fresh =
                    RecomputeLde::new(dft.clone(), Arc::new(trace.clone()), row_shift, log_blowup);
                let rows = fresh.rows(request);
                for (row, &index) in rows.iter().zip(request) {
                    assert_eq!(
                        row,
                        &rows_of(&row_expected, index, 1),
                        "row {index} (shift {row_shift}, regenerated {regenerated})"
                    );
                }
            }
        }
        crate::cuda::recompute::FORCE_REGENERATED_ROWS
            .store(false, std::sync::atomic::Ordering::SeqCst);
    }

    for rows in [512usize, 1024, 4096] {
        let resident = source
            .prefix_resident(rows, usize::MAX)
            .expect("unbounded budget admits the prefix")
            .to_row_major_matrix();
        assert_eq!(resident.values, rows_of(&expected, 0, rows));
        assert!(source.prefix_resident(rows, 0).is_none());
        assert_eq!(source.prefix_host(rows).values, rows_of(&expected, 0, rows));
    }
    assert_eq!(source.materialize(), expected);

    // A height group of one LDE twice and another LDE of the same height,
    // hashed on the device (v6 and plain leaves) and on the host (a leaf
    // domain the device hasher does not serve).
    let other_trace = random_matrix(0x7e01, 512, 3);
    let other_expected = stored_lde(&other_trace, log_blowup, shift);
    let other = RecomputeLde::new(dft, Arc::new(other_trace), shift, log_blowup);
    let duplicate = source.clone();
    for domain in [
        Blake3Domain::MerkleLeaf,
        Blake3Domain::Plain,
        Blake3Domain::ZkMerkleLeaf,
    ] {
        let digests = hash_height_group(&[&source, &other, &duplicate], domain);
        let mut expected_digests = vec![[0u8; 32]; expected.height()];
        blake3_simd::hash_matrix_rows(
            &[&expected, &other_expected, &expected],
            0,
            &mut expected_digests,
            domain,
        );
        assert_eq!(digests, expected_digests, "leaf digests under {domain:?}");
    }

    // With transforms capped at 2^10 rows, only row blocks of at most one
    // added bit exist; every region is assembled from them.
    let _cap = crate::cuda::recompute::cap_max_ntt_log(10);
    assert_eq!(source.max_added_bits(), 1);
    let rows = source.rows(&indices);
    for (row, &index) in rows.iter().zip(&indices) {
        assert_eq!(row, &rows_of(&expected, index, 1), "capped row {index}");
    }
    assert_eq!(
        source
            .prefix_resident(1024, usize::MAX)
            .expect("a one-block prefix is resident")
            .to_row_major_matrix()
            .values,
        rows_of(&expected, 0, 1024)
    );
    assert!(source.prefix_resident(4096, usize::MAX).is_none());
    assert_eq!(source.prefix_host(4096).values, rows_of(&expected, 0, 4096));
    assert_eq!(source.materialize(), expected);
    for domain in [Blake3Domain::MerkleLeaf, Blake3Domain::ZkMerkleLeaf] {
        let digests = hash_height_group(&[&source, &other, &duplicate], domain);
        let mut expected_digests = vec![[0u8; 32]; expected.height()];
        blake3_simd::hash_matrix_rows(
            &[&expected, &other_expected, &expected],
            0,
            &mut expected_digests,
            domain,
        );
        assert_eq!(
            digests, expected_digests,
            "capped leaf digests under {domain:?}"
        );
    }
}

type V6Pcs =
    CudaTwoAdicFriPcs<Goldilocks, CudaDft, CudaMmcs, ExtensionMmcs<Goldilocks, ExtVal3, CudaMmcs>>;

fn v6_pcs(device: i32, log_blowup: usize) -> (GoldilocksBlake3V6Config, CudaMmcs, V6Pcs) {
    let config = GoldilocksBlake3V6Config::with_device(
        CommitmentParameters {
            log_blowup,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 1,
            max_log_arity: 3,
            num_queries: 8,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        },
        FriBatching::Tensor,
        Some(device),
    );
    let mmcs = CudaMmcs::new_v6(0, device);
    let fri = InnerFriParameters {
        log_blowup,
        log_final_poly_len: 1,
        max_log_arity: 3,
        num_queries: 8,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 0,
        mmcs: ExtensionMmcs::<Goldilocks, ExtVal3, CudaMmcs>::new(mmcs.clone()),
    };
    let pcs = CudaTwoAdicFriPcs::new(
        CudaDft::without_auxiliary_devices(device),
        mmcs.clone(),
        fri,
    )
    .with_batching(FriBatching::Tensor);
    (config, mmcs, pcs)
}

/// A commitment whose LDEs are regenerated from traces has the stored
/// commitment's root, query openings, quotient-domain prefixes, evaluations
/// on other domains, opened values and FRI proof, with its Merkle tree kept
/// whole or truncated, and with transforms capped below the LDE height.
#[test]
fn cuda_recompute_commitment_openings_and_fri_match_stored() {
    let _lock = ntt_cap_lock();
    let device = configured_device();
    let log_blowup = 3;
    let (config, mmcs, pcs) = v6_pcs(device, log_blowup);
    let (n0, n1) = (512usize, 256usize);
    let t0 = random_matrix(0x7f00, n0, 9);
    let t1 = random_matrix(0x7f01, n1, 4);
    let d0 = TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, log2_strict_usize(n0)).unwrap();
    let d1 = TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, log2_strict_usize(n1)).unwrap();
    let commit = |storage| {
        let mut items = vec![
            (d0, t0.clone(), false),
            (d1, t1.clone(), false),
            (d0, t0.clone(), false),
        ]
        .into_iter();
        pcs.commit_streaming_with_originals_storage(&mut items, storage)
            .expect("non-empty commitment")
    };
    let (stored_commit, stored_data) = commit(LdeStorage::Stored);
    // The default tree is kept whole; a 4 KiB bound truncates it. A 2^10
    // transform cap leaves the 2^9-row trace one added bit per block. Opened
    // rows come from the trace by interpolation, or from regenerated blocks.
    // The FRI reduction transforms alpha-combined traces, or every column.
    for (tree_bytes, ntt_cap, regenerated, column_reduction) in [
        (None, None, false, false),
        (None, None, true, true),
        (Some(4096), None, false, true),
        (Some(4096), None, true, false),
        (Some(4096), Some(10), false, false),
        (Some(4096), Some(10), true, true),
    ] {
        let _cap = ntt_cap.map(crate::cuda::recompute::cap_max_ntt_log);
        crate::cuda::recompute::FORCE_REGENERATED_ROWS
            .store(regenerated, std::sync::atomic::Ordering::SeqCst);
        crate::cuda::recompute::FORCE_COLUMN_REDUCTION
            .store(column_reduction, std::sync::atomic::Ordering::SeqCst);
        crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(|bytes| bytes.set(tree_bytes));
        let (recompute_commit, recompute_data) = commit(LdeStorage::Recompute);
        crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(|bytes| bytes.set(None));
        assert_eq!(recompute_data.has_truncated_tree(), tree_bytes.is_some());
        if ntt_cap.is_some() {
            assert_eq!(
                recompute_data.recompute_source(0).unwrap().max_added_bits(),
                1
            );
        }
        check_recomputed_commitment(
            &config,
            &mmcs,
            &pcs,
            log_blowup,
            (&t0, d0, n0),
            (&stored_commit, &stored_data),
            (&recompute_commit, &recompute_data),
            true,
        );
    }
    crate::cuda::recompute::FORCE_REGENERATED_ROWS
        .store(false, std::sync::atomic::Ordering::SeqCst);
    crate::cuda::recompute::FORCE_COLUMN_REDUCTION
        .store(false, std::sync::atomic::Ordering::SeqCst);
}

/// Resident LDEs that a recompute-capable commitment evicts are dropped and
/// regenerated from their retained host traces or their trace generators,
/// matching the stored commitment in every opening.
#[test]
fn cuda_evicted_ldes_are_regenerated_from_traces() {
    use crate::cuda::witness::commit_with;
    use crate::witness::TraceSource;

    let _lock = ntt_cap_lock();
    let device = configured_device();
    let log_blowup = 3;
    let (config, mmcs, mut pcs) = v6_pcs(device, log_blowup);
    let (n0, n1) = (512usize, 256usize);
    let t0 = random_matrix(0x8000, n0, 9);
    let t1 = random_matrix(0x8001, n1, 4);
    let t2 = random_matrix(0x8002, n0, 3);
    let d0 = TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, log2_strict_usize(n0)).unwrap();
    let d1 = TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, log2_strict_usize(n1)).unwrap();
    let evaluations = || {
        vec![
            (d0, TraceSource::Host(t0.clone())),
            (
                d1,
                TraceSource::Generated(Arc::new(witness::HostRows::new(t1.clone(), None))),
            ),
            (d0, TraceSource::Host(t2.clone())),
        ]
    };
    let commit = |pcs: &V6Pcs| {
        commit_with::<ExtVal3, DomainChallenger<ExtVal3>>(pcs, evaluations(), Some(true))
    };
    // Stored storage evicts to host copies.
    pcs.lde_storage = Some(LdeStorage::Stored);
    let (stored_commit, stored_data) = commit(&pcs);
    crate::cuda::recompute::FORCE_DROP_ON_EVICT.with(|force| force.set(true));
    mmcs.ensure_device_headroom(&stored_data, usize::MAX, None, "test");
    crate::cuda::recompute::FORCE_DROP_ON_EVICT.with(|force| force.set(false));
    for index in 0..3 {
        assert!(
            stored_data.resident(index).is_none(),
            "stored matrix {index} evicted"
        );
    }

    pcs.lde_storage = Some(LdeStorage::Auto);
    let (evicted_commit, evicted_data) = commit(&pcs);
    for index in 0..3 {
        assert!(
            evicted_data.resident(index).is_some(),
            "matrix {index} starts resident"
        );
    }
    crate::cuda::recompute::FORCE_DROP_ON_EVICT.with(|force| force.set(true));
    mmcs.ensure_device_headroom(&evicted_data, usize::MAX, None, "test");
    crate::cuda::recompute::FORCE_DROP_ON_EVICT.with(|force| force.set(false));
    for index in 0..3 {
        assert!(
            evicted_data.resident(index).is_none(),
            "matrix {index} evicted"
        );
    }
    check_recomputed_commitment(
        &config,
        &mmcs,
        &pcs,
        log_blowup,
        (&t0, d0, n0),
        (&stored_commit, &stored_data),
        (&evicted_commit, &evicted_data),
        false,
    );
}

#[allow(clippy::too_many_arguments)]
fn check_recomputed_commitment(
    config: &GoldilocksBlake3V6Config,
    mmcs: &CudaMmcs,
    pcs: &V6Pcs,
    log_blowup: usize,
    (t0, d0, n0): (
        &RowMajorMatrix<Goldilocks>,
        TwoAdicMultiplicativeCoset<Goldilocks>,
        usize,
    ),
    (stored_commit, stored_data): (
        &MerkleCap<Goldilocks, [u8; 32]>,
        &CudaMmcsData<RowMajorMatrix<Goldilocks>>,
    ),
    (recompute_commit, recompute_data): (
        &MerkleCap<Goldilocks, [u8; 32]>,
        &CudaMmcsData<RowMajorMatrix<Goldilocks>>,
    ),
    shares_first_and_last: bool,
) {
    assert_eq!(stored_commit, recompute_commit, "commitment root");
    for index in 0..3 {
        assert!(recompute_data.recompute_source(index).is_some());
        assert!(stored_data.recompute_source(index).is_none());
    }
    assert_eq!(
        recompute_data
            .recompute_source(0)
            .unwrap()
            .same_lde(recompute_data.recompute_source(2).unwrap()),
        shares_first_and_last,
        "identical traces share one regenerated LDE"
    );

    let lde_height = n0 << log_blowup;
    let indices = [0usize, 1, 5, 777, lde_height / 2, lde_height - 1, 3001];
    let (stored_rows, stored_proof) = mmcs.open_multi_batch(&indices, stored_data);
    let (recompute_rows, recompute_proof) = mmcs.open_multi_batch(&indices, recompute_data);
    assert_eq!(stored_rows, recompute_rows, "query rows");
    assert_eq!(stored_proof.sibling_hashes, recompute_proof.sibling_hashes);
    let stored_single = mmcs.open_batch(777, stored_data);
    let recompute_single = mmcs.open_batch(777, recompute_data);
    assert_eq!(stored_single.opened_values, recompute_single.opened_values);
    assert_eq!(stored_single.opening_proof, recompute_single.opening_proof);

    let expected0 = stored_lde(t0, log_blowup, Goldilocks::GENERATOR);
    let max_bits = recompute_data.recompute_source(0).unwrap().max_added_bits();
    for quotient_size in [n0, 2 * n0, 4 * n0] {
        let fits_transform = quotient_size <= n0 << max_bits;
        for (budget, on_device) in [(usize::MAX, fits_transform), (0, false)] {
            let prefix =
                mmcs.with_matrix_source_rows(recompute_data, 0, quotient_size, budget, |source| {
                    match source {
                        CudaMatrixSource::Resident(lde) => {
                            assert!(on_device);
                            lde.to_row_major_matrix()
                        }
                        CudaMatrixSource::Host(matrix) => {
                            assert!(!on_device);
                            matrix.clone()
                        }
                        CudaMatrixSource::Spilled(_) => panic!("recomputed prefix spilled"),
                    }
                });
            assert_eq!(
                prefix.values,
                rows_of(&expected0, 0, quotient_size),
                "quotient prefix of {quotient_size} rows"
            );
        }
    }

    for domain in [
        d0,
        d0.create_disjoint_domain(n0),
        d0.create_disjoint_domain(4 * n0),
    ] {
        let stored = <V6Pcs as Pcs<ExtVal3, DomainChallenger<ExtVal3>>>::get_evaluations_on_domain(
            pcs,
            stored_data,
            0,
            domain,
        )
        .to_row_major_matrix();
        let recomputed =
            <V6Pcs as Pcs<ExtVal3, DomainChallenger<ExtVal3>>>::get_evaluations_on_domain(
                pcs,
                recompute_data,
                0,
                domain,
            )
            .to_row_major_matrix();
        assert_eq!(stored, recomputed, "evaluations on {domain:?}");
    }

    let zeta = ExtVal3::from_basis_coefficients_slice(&[
        Goldilocks::from_u64(23),
        Goldilocks::from_u64(29),
        Goldilocks::from_u64(37),
    ])
    .unwrap();
    let points = vec![
        vec![zeta, zeta * d0.subgroup_generator()],
        vec![zeta],
        vec![zeta, zeta * d0.subgroup_generator()],
    ];
    let mut stored_challenger = config.initialise_challenger();
    let (stored_opened, stored_fri) = <V6Pcs as Pcs<ExtVal3, _>>::open(
        pcs,
        vec![(stored_data, points.clone())],
        &mut stored_challenger,
    );
    // Recomputed LDEs are reduced on the device in row-block panels even
    // when the open's device admission fails, never materialized.
    let mut recompute_challenger = config.initialise_challenger();
    let materialized =
        crate::cuda::recompute::MATERIALIZED.load(std::sync::atomic::Ordering::SeqCst);
    crate::cuda::recompute::FAIL_FRI_ADMISSION.store(true, std::sync::atomic::Ordering::SeqCst);
    let (recompute_opened, recompute_fri) = <V6Pcs as Pcs<ExtVal3, _>>::open(
        pcs,
        vec![(recompute_data, points)],
        &mut recompute_challenger,
    );
    crate::cuda::recompute::FAIL_FRI_ADMISSION.store(false, std::sync::atomic::Ordering::SeqCst);
    assert_eq!(
        crate::cuda::recompute::MATERIALIZED.load(std::sync::atomic::Ordering::SeqCst),
        materialized,
        "the open materialized a recomputed LDE"
    );
    assert_eq!(stored_opened, recompute_opened, "opened values");
    let wire = bincode::config::standard()
        .with_little_endian()
        .with_fixed_int_encoding();
    assert_eq!(
        bincode::serde::encode_to_vec(&stored_fri, wire).unwrap(),
        bincode::serde::encode_to_vec(&recompute_fri, wire).unwrap(),
        "FRI proof bytes"
    );
}

fn lookup_circuit(
    n: usize,
) -> (
    Vec<CircuitInputs<Goldilocks>>,
    Vec<RowMajorMatrix<Goldilocks>>,
) {
    let mut prep_vals = Vec::with_capacity(n * 4);
    let mut main_vals = Vec::with_capacity(n * 5);
    for row in 0..n {
        let a = Goldilocks::from_usize(row + 1);
        let b = Goldilocks::from_usize(2 * row + 3);
        let c = a * b;
        let d = a + b;
        prep_vals.extend([Goldilocks::from_usize(row + 7), a, b, d]);
        main_vals.extend([a, b, c, d, c + d]);
    }
    let inputs = vec![
        CircuitInputs {
            main_width: 5,
            preprocessed: Some(RowMajorMatrix::new(prep_vals.clone(), 4)),
            constraints: vec![
                Expr::main(0) * Expr::main(1) - Expr::main(2),
                Expr::main(0) + Expr::main(1) - Expr::main(3),
                Expr::main(2) + Expr::main(3) - Expr::main(4),
                Expr::main(0) - Expr::preprocessed(1),
            ],
            lookups: vec![
                Lookup::push(
                    Expr::constant(Goldilocks::ONE),
                    vec![Expr::main(0), Expr::preprocessed(0)],
                ),
                Lookup::pull(
                    Expr::constant(Goldilocks::ONE),
                    vec![Expr::main(0), Expr::preprocessed(0)],
                ),
            ],
            lookup_group_size: 2,
            ..Default::default()
        },
        // The same fixed trace again: its LDE is shared within the commitment.
        // Its main trace is the first one shifted by one.
        CircuitInputs {
            main_width: 5,
            preprocessed: Some(RowMajorMatrix::new(prep_vals, 4)),
            constraints: vec![
                Expr::main(0) - Expr::preprocessed(1) - Expr::constant(Goldilocks::ONE),
            ],
            ..Default::default()
        },
    ];
    let main = RowMajorMatrix::new(main_vals, 5);
    let half = n / 2;
    let mut small_prep = Vec::with_capacity(half * 2);
    let mut small_main = Vec::with_capacity(half * 3);
    for row in 0..half {
        let a = Goldilocks::from_usize(3 * row + 5);
        small_prep.extend([a, a * a]);
        small_main.extend([a, a * a, a * a * a]);
    }
    let mut inputs = inputs;
    inputs.push(CircuitInputs {
        main_width: 3,
        preprocessed: Some(RowMajorMatrix::new(small_prep, 2)),
        constraints: vec![
            Expr::main(0) - Expr::preprocessed(0),
            Expr::main(0) * Expr::main(0) - Expr::main(1),
            Expr::main(1) * Expr::main(0) - Expr::main(2),
            Expr::main(1) - Expr::preprocessed(1),
        ],
        ..Default::default()
    });
    let mut second = main.clone();
    second
        .values
        .iter_mut()
        .for_each(|value| *value += Goldilocks::ONE);
    (
        inputs,
        vec![main, second, RowMajorMatrix::new(small_main, 3)],
    )
}

/// Proofs whose preprocessed, main, stage-2 and quotient commitments are
/// regenerated from traces are byte-identical to proofs over stored LDEs,
/// for systems that keep or drop their fixed matrices, under protocols v5
/// and v6, whether the quotient reads its regenerated sources on the device
/// or from host memory and whether the Merkle trees are kept whole or
/// truncated.
#[test]
fn cuda_recompute_preprocessed_proofs_are_byte_identical() {
    let _lock = ntt_cap_lock();
    let device = configured_device();
    let n = 4096usize;
    let comm = CommitmentParameters {
        log_blowup: 2,
        cap_height: 0,
    };
    let fri = FriParameters {
        log_final_poly_len: 1,
        max_log_arity: 2,
        num_queries: 8,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 0,
    };
    for keep_fixed in [true, false] {
        let mut v6_proofs = Vec::new();
        let mut v5_proofs = Vec::new();
        // A 2^13 transform cap leaves the 2^12-row traces one added bit per
        // row block, which Auto must then regenerate rather than store.
        for (storage, host_prefixes, tree_bytes, ntt_cap) in [
            (LdeStorage::Stored, false, None, None),
            (LdeStorage::Recompute, false, None, None),
            (LdeStorage::Recompute, true, None, None),
            (LdeStorage::Recompute, false, Some(4096), None),
            (LdeStorage::Recompute, false, None, Some(13)),
            (LdeStorage::Recompute, true, Some(4096), Some(13)),
            (LdeStorage::Auto, false, None, Some(13)),
        ] {
            let _cap = ntt_cap.map(crate::cuda::recompute::cap_max_ntt_log);
            crate::cuda::recompute::FORCE_HOST_PREFIXES.with(|force| force.set(host_prefixes));
            // One variant regenerates every quotient source coset block by
            // coset block instead of keeping quotient-domain prefixes.
            crate::cuda::recompute::QUOTIENT_BLOCKS_ONLY.with(|blocks| {
                blocks.set(storage == LdeStorage::Recompute && ntt_cap.is_some() && !host_prefixes)
            });
            crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE
                .with(|bytes| bytes.set(tree_bytes));
            let config =
                GoldilocksBlake3V6Config::with_device(comm, fri, FriBatching::Tensor, Some(device))
                    .without_disk_spill()
                    .with_lde_storage(storage);
            let (inputs, traces) = lookup_circuit(n);
            let (system, key) = if keep_fixed {
                System::new(config, inputs)
            } else {
                System::new_without_preprocessed(config, inputs)
            };
            let proof = system.prove_multiple_claims_streaming(&key, &[], traces);
            system
                .verify_multiple_claims(&[], &proof)
                .unwrap_or_else(|e| panic!("v6 {storage:?} proof must verify: {e:?}"));
            v6_proofs.push(proof.to_bytes().unwrap());

            let config = GoldilocksBlake3Config::with_device(comm, fri, Some(device))
                .without_disk_spill()
                .with_lde_storage(storage);
            let (inputs, traces) = lookup_circuit(n);
            let (system, key) = if keep_fixed {
                System::new(config, inputs)
            } else {
                System::new_without_preprocessed(config, inputs)
            };
            // The two circuits with one fixed table share a single copy of it
            // with the commitment that regenerates its LDE.
            if storage == LdeStorage::Recompute {
                let data = key.preprocessed_data.as_ref().unwrap();
                let first = data.recompute_source(0).expect("regenerated fixed table");
                let second = data.recompute_source(1).expect("regenerated fixed table");
                assert!(Arc::ptr_eq(first.trace(), second.trace()));
                if keep_fixed {
                    for circuit in &system.circuits[..2] {
                        assert!(Arc::ptr_eq(
                            circuit.preprocessed.as_ref().unwrap(),
                            first.trace()
                        ));
                    }
                }
            }
            let proof = system.prove_multiple_claims_streaming(&key, &[], traces);
            system
                .verify_multiple_claims(&[], &proof)
                .unwrap_or_else(|e| panic!("v5 {storage:?} proof must verify: {e:?}"));
            v5_proofs.push(proof.to_bytes().unwrap());
        }
        crate::cuda::recompute::FORCE_HOST_PREFIXES.with(|force| force.set(false));
        crate::cuda::recompute::QUOTIENT_BLOCKS_ONLY.with(|blocks| blocks.set(false));
        crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(|bytes| bytes.set(None));
        for variant in 1..v6_proofs.len() {
            assert_eq!(
                v6_proofs[0], v6_proofs[variant],
                "v6 proof bytes (keep_fixed={keep_fixed}, variant={variant})"
            );
            assert_eq!(
                v5_proofs[0], v5_proofs[variant],
                "v5 proof bytes (keep_fixed={keep_fixed}, variant={variant})"
            );
        }
    }
}

/// Two circuits share one fixed table but differ in quotient degree, and the
/// one with the smaller quotient domain is evaluated first: the later job
/// must not read the shorter device prefix of the shared table kept from the
/// earlier one. Proofs under regenerated LDEs verify and are byte-identical
/// to proofs over stored LDEs.
#[test]
fn cuda_recompute_shared_fixed_table_growing_quotient_degree() {
    let _lock = ntt_cap_lock();
    let device = configured_device();
    let n = 4096usize;
    let comm = CommitmentParameters {
        log_blowup: 2,
        cap_height: 0,
    };
    let fri = FriParameters {
        log_final_poly_len: 1,
        max_log_arity: 2,
        num_queries: 8,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 0,
    };
    let circuits = || {
        let mut prep = Vec::with_capacity(n * 4);
        let mut low = Vec::with_capacity(n * 2);
        let mut high = Vec::with_capacity(n * 2);
        for row in 0..n {
            let a = Goldilocks::from_usize(row + 1);
            let b = Goldilocks::from_usize(2 * row + 3);
            prep.extend([Goldilocks::from_usize(row + 7), a, b, a + b]);
            low.extend([a, a + Goldilocks::ONE]);
            high.extend([a, a * a * a]);
        }
        // Four columns of 2^12 rows reach the size at which identical fixed
        // tables are shared.
        let prep = RowMajorMatrix::new(prep, 4);
        let inputs = vec![
            CircuitInputs {
                main_width: 2,
                preprocessed: Some(prep.clone()),
                constraints: vec![
                    Expr::main(0) - Expr::preprocessed(1),
                    Expr::main(1) - Expr::main(0) - Expr::constant(Goldilocks::ONE),
                ],
                ..Default::default()
            },
            CircuitInputs {
                main_width: 2,
                preprocessed: Some(prep),
                constraints: vec![
                    Expr::main(0) - Expr::preprocessed(1),
                    Expr::main(0) * Expr::main(0) * Expr::main(0) - Expr::main(1),
                ],
                ..Default::default()
            },
        ];
        (
            inputs,
            vec![RowMajorMatrix::new(low, 2), RowMajorMatrix::new(high, 2)],
        )
    };
    crate::cuda::recompute::FORCE_HOST_PREFIXES.with(|force| force.set(false));
    crate::cuda::recompute::QUOTIENT_BLOCKS_ONLY.with(|blocks| blocks.set(false));
    crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(|bytes| bytes.set(None));
    let mut proofs = Vec::new();
    for storage in [LdeStorage::Stored, LdeStorage::Recompute] {
        let config =
            GoldilocksBlake3V6Config::with_device(comm, fri, FriBatching::Tensor, Some(device))
                .without_disk_spill()
                .with_lde_storage(storage);
        let (inputs, traces) = circuits();
        let (system, key) = System::new(config, inputs);
        assert!(
            system.circuits[0].quotient_degree() < system.circuits[1].quotient_degree(),
            "the first circuit has the smaller quotient domain"
        );
        if storage == LdeStorage::Recompute {
            let data = key.preprocessed_data.as_ref().unwrap();
            let first = data.recompute_source(0).expect("regenerated fixed table");
            let second = data.recompute_source(1).expect("regenerated fixed table");
            assert!(first.same_lde(second), "the circuits share one fixed LDE");
        }
        let proof = system.prove_multiple_claims_streaming(&key, &[], traces);
        system
            .verify_multiple_claims(&[], &proof)
            .unwrap_or_else(|e| panic!("{storage:?} proof must verify: {e:?}"));
        proofs.push(proof.to_bytes().unwrap());
    }
    assert_eq!(proofs[0], proofs[1], "proof bytes");
}

/// Many small-to-medium circuits with shape-only lookups over generated
/// traces at blowup 4, the shape of a leaf claim proof: every lookup job fits
/// on the device. Returns the proof bytes and the stage-two seconds.
fn many_lookup_circuits_proof(
    storage: Option<LdeStorage>,
    circuits_keep_tables: bool,
) -> (Vec<u8>, f64) {
    use crate::witness::{PreparedWitness, TraceSource};
    let device = configured_device();
    let mut config = GoldilocksBlake3V6Config::with_device(
        CommitmentParameters {
            log_blowup: 2,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 3,
            num_queries: 32,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        },
        FriBatching::Tensor,
        Some(device),
    )
    .without_disk_spill();
    if let Some(storage) = storage {
        config = config.with_lde_storage(storage);
    }
    let count: usize = 120;
    let inputs: Vec<CircuitInputs<Goldilocks>> = (0..count)
        .map(|circuit| {
            let width: usize = 4 + circuit % 5;
            let last = u32::try_from(width - 1).unwrap();
            let height = 1usize << (12 + circuit % 6);
            // Every third circuit reads a fixed column in its lookups.
            let fixed = circuit % 3 == 0;
            let mut args = vec![Expr::main(0), Expr::main(1), Expr::main(last)];
            if fixed {
                args.push(Expr::preprocessed(0));
            }
            CircuitInputs {
                main_width: width,
                preprocessed: fixed.then(|| {
                    RowMajorMatrix::new(
                        (0..height * 2)
                            .map(|index| Goldilocks::from_usize(index * 3 + circuit))
                            .collect(),
                        2,
                    )
                }),
                constraints: vec![Expr::main(2) - Expr::main(0) * Expr::main(1)],
                lookups: vec![
                    Lookup::push(Expr::constant(Goldilocks::ONE), args.clone()),
                    Lookup::pull(Expr::constant(Goldilocks::ONE), args),
                ],
                lookup_group_size: 2,
                ..Default::default()
            }
        })
        .collect();
    let (system, key) = if circuits_keep_tables {
        System::new(config, inputs)
    } else {
        System::new_without_preprocessed(config, inputs)
    };
    let traces: Vec<RowMajorMatrix<Goldilocks>> = (0..count)
        .map(|circuit| {
            let width = 4 + circuit % 5;
            let height = 1usize << (12 + circuit % 6);
            let mut values = Vec::with_capacity(height * width);
            for row in 0..height {
                let a = Goldilocks::from_usize(row * 7 + circuit + 1);
                let b = Goldilocks::from_usize(row * 13 + 2 * circuit + 3);
                values.extend([a, b, a * b]);
                values.extend((3..width).map(|column| a + Goldilocks::from_usize(column)));
            }
            RowMajorMatrix::new(values, width)
        })
        .collect();
    let shapes = || {
        traces
            .iter()
            .enumerate()
            .map(|(circuit, trace)| {
                let width = if circuit % 3 == 0 { 4 } else { 3 };
                crate::lookup::LookupValues::shape_only(trace.height(), &[width, width])
            })
            .collect::<Vec<_>>()
    };
    let no_claims: &[&[Goldilocks]] = &[];
    let stage_1 = system.prove_stage_1(PreparedWitness {
        lookups: shapes(),
        traces: traces
            .iter()
            .map(|trace| {
                TraceSource::Generated(Arc::new(witness::HostRows::new(trace.clone(), None)))
            })
            .collect(),
    });
    // Another shard's stage one is committed before this one is proved.
    let other = system.prove_stage_1(PreparedWitness {
        lookups: shapes(),
        traces: traces.iter().cloned().map(TraceSource::Host).collect(),
    });
    drop(other);
    let started = std::time::Instant::now();
    let proof = system.prove_committed(&key, no_claims, stage_1);
    let seconds = started.elapsed().as_secs_f64();
    system.verify_multiple_claims(no_claims, &proof).unwrap();
    (proof.to_bytes().unwrap(), seconds)
}

/// A leaf-claim-shaped system whose lookups all fit on the device takes the
/// resident graph path under every storage policy, with identical proofs.
/// Its fixed tables are committed with retained traces and read from the
/// commitment, as when circuits keep none.
#[test]
fn cuda_many_lookup_circuits_stay_resident() {
    let _lock = ntt_cap_lock();
    let baseline = crate::types::LOOKUP_GRAPH_JOBS.load(std::sync::atomic::Ordering::SeqCst);
    let mut proofs = Vec::new();
    for circuits_keep_tables in [false, true] {
        for storage in [Some(LdeStorage::Stored), None] {
            let (bytes, seconds) = many_lookup_circuits_proof(storage, circuits_keep_tables);
            eprintln!(
                "many lookup circuits after stage one: storage={storage:?} circuits_keep_tables={circuits_keep_tables} {seconds:.3}s digest={}",
                blake3::hash(&bytes)
            );
            proofs.push(bytes);
        }
    }
    assert!(proofs.windows(2).all(|pair| pair[0] == pair[1]));
    assert!(
        crate::types::LOOKUP_GRAPH_JOBS.load(std::sync::atomic::Ordering::SeqCst)
            >= baseline + 4 * 120,
        "every lookup job runs on the resident graph path"
    );
}

/// Leaf digests of a height group regenerated in several row blocks are the
/// same whether the traces stay on the device across blocks or are uploaded
/// once per block; prints both timings.
#[test]
#[ignore = "timing comparison; run explicitly"]
fn cuda_recompute_hash_held_traces_timing() {
    let _lock = ntt_cap_lock();
    let device = configured_device();
    let dft = CudaDft::without_auxiliary_devices(device);
    let log_blowup = 4;
    let traces: Vec<_> = (0..6)
        .map(|seed| {
            RecomputeLde::new(
                dft.clone(),
                Arc::new(random_matrix(0x900 + seed, 1 << 22, 16)),
                Goldilocks::GENERATOR,
                log_blowup,
            )
        })
        .collect();
    let refs: Vec<&RecomputeLde> = traces.iter().collect();
    let _cap = crate::cuda::recompute::cap_max_ntt_log(24);
    let mut digests = Vec::new();
    for no_hold in [true, false, true, false] {
        crate::cuda::recompute::FORCE_NO_TRACE_HOLD
            .store(no_hold, std::sync::atomic::Ordering::SeqCst);
        let started = std::time::Instant::now();
        digests.push(hash_height_group(&refs, Blake3Domain::MerkleLeaf));
        eprintln!(
            "hash height group held={}: {:.3}s",
            !no_hold,
            started.elapsed().as_secs_f64()
        );
    }
    crate::cuda::recompute::FORCE_NO_TRACE_HOLD.store(false, std::sync::atomic::Ordering::SeqCst);
    assert!(digests.windows(2).all(|pair| pair[0] == pair[1]));
}

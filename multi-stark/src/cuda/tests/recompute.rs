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

#[test]
fn cuda_recompute_shared_fixed_table_multi_shard_holds() {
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
    let build = || {
        let mut prep = Vec::with_capacity(n * 4);
        let mut traces = Vec::new();
        for row in 0..n {
            let a = Goldilocks::from_usize(row + 1);
            let b = Goldilocks::from_usize(2 * row + 3);
            prep.extend([Goldilocks::from_usize(row + 7), a, b, a + b]);
        }
        let prep = RowMajorMatrix::new(prep, 4);
        let mut inputs = Vec::new();
        for s in 0..3usize {
            let mut vals = Vec::with_capacity(n * 2);
            let k = Goldilocks::from_usize(s + 1);
            for row in 0..n {
                let a = Goldilocks::from_usize(row + 1);
                vals.extend([a, a * a * a + k]);
            }
            traces.push(RowMajorMatrix::new(vals, 2));
            inputs.push(CircuitInputs {
                main_width: 2,
                preprocessed: Some(prep.clone()),
                constraints: vec![
                    Expr::main(0) - Expr::preprocessed(1),
                    Expr::main(0) * Expr::main(0) * Expr::main(0) + Expr::constant(k)
                        - Expr::main(1),
                ],
                ..Default::default()
            });
        }
        (inputs, traces)
    };
    crate::cuda::recompute::FORCE_HOST_PREFIXES.with(|force| force.set(false));
    crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(|bytes| bytes.set(None));
    let mut proofs = Vec::new();
    for (storage, blocks_only) in [
        (LdeStorage::Stored, false),
        (LdeStorage::Recompute, false),
        (LdeStorage::Recompute, true),
    ] {
        crate::cuda::recompute::QUOTIENT_BLOCKS_ONLY.with(|b| b.set(blocks_only));
        let config =
            GoldilocksBlake3V6Config::with_device(comm, fri, FriBatching::Tensor, Some(device))
                .without_disk_spill()
                .with_lde_storage(storage);
        let (inputs, traces) = build();
        let (system, key) = System::new(config, inputs);
        let proof = system.prove_multiple_claims_streaming(&key, &[], traces);
        system
            .verify_multiple_claims(&[], &proof)
            .unwrap_or_else(|e| panic!("{storage:?} blocks_only={blocks_only} must verify: {e:?}"));
        proofs.push(proof.to_bytes().unwrap());
    }
    crate::cuda::recompute::QUOTIENT_BLOCKS_ONLY.with(|b| b.set(false));
    assert_eq!(proofs[0], proofs[1], "shared prefix proof bytes");
    assert_eq!(proofs[0], proofs[2], "shared trace hold proof bytes");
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

/// Shifted-coefficient `RecomputeLde::from_shifted_coeffs` (forward NTT only)
/// and salted `hash_height_group_salted` (`ZkMerkleLeaf` + `derive_leaf_salt`)
/// match CPU bit-for-bit across single-block, multi-block (`cap_max_ntt_log`),
/// held-trace, sub-panel, and host-hashed wide-row paths at `log_blowup = 4`
/// and `5`.
#[test]
fn cuda_recompute_v6zk_salted_hashing_and_shifted_coeffs_match_cpu() {
    use p3_field::PrimeField64;

    use crate::cuda::recompute::hash_height_group_salted;
    use crate::p3_adapter::pcs::lde_from_shifted_coefficients;
    use crate::p3_adapter::zk::derive_leaf_salt;

    let _lock = ntt_cap_lock();
    let device = configured_device();
    let dft = CudaDft::without_auxiliary_devices(device);
    let cpu_dft = Radix2DitParallel::<Goldilocks>::default();
    let salt_seed = [0x5Au8; 32];

    let cpu_salted_digests = |mats: &[&RowMajorMatrix<Goldilocks>], seed: &[u8; 32]| {
        let h = mats[0].height();
        (0..h)
            .map(|row| {
                let mut hasher = Blake3Domain::ZkMerkleLeaf.hasher();
                for mat in mats {
                    for elem in mat.row(row).unwrap() {
                        hasher.update(&elem.as_canonical_u64().to_le_bytes());
                    }
                }
                hasher.update(&derive_leaf_salt(seed, h, row));
                let digest: [u8; 32] = hasher.finalize().into();
                digest
            })
            .collect::<Vec<_>>()
    };

    for log_blowup in [4usize, 5] {
        let coeff_height = 128usize;
        let shifted = random_matrix(0x6c00 + log_blowup as u64, coeff_height, 7);
        let expected = lde_from_shifted_coefficients(&cpu_dft, shifted.clone(), log_blowup);
        let source =
            RecomputeLde::from_shifted_coeffs(dft.clone(), Arc::new(shifted.clone()), log_blowup);
        assert!(source.is_shifted_coeffs());
        assert_eq!(source.height(), expected.height());

        for held in [true, false] {
            let hold = held.then(|| {
                source
                    .hold_device_trace(usize::MAX)
                    .expect("unbounded budget holds shifted coeffs")
            });
            for added_bits in 0..=log_blowup {
                let block_rows = coeff_height << added_bits;
                for block in 0..(1usize << (log_blowup - added_bits)) {
                    let full = source
                        .block_panel(added_bits, block, 0..shifted.width())
                        .to_row_major_matrix();
                    assert_eq!(
                        full.values,
                        rows_of(&expected, block * block_rows, block_rows),
                        "shifted lb={log_blowup} held={held} added_bits={added_bits} block={block}"
                    );
                    let panel = source
                        .block_panel(added_bits, block, 2..5)
                        .to_row_major_matrix();
                    let expected_panel = extract_column_panel(
                        &RowMajorMatrix::new(rows_of(&expected, block * block_rows, block_rows), 7),
                        2,
                        3,
                    );
                    assert_eq!(panel, expected_panel);
                }
            }
            drop(hold);
        }

        let indices = [
            0usize,
            1,
            coeff_height - 1,
            coeff_height,
            expected.height() / 2 + 13,
            expected.height() - 1,
            1,
        ];
        let rows = source.rows(&indices);
        for (row, &index) in rows.iter().zip(&indices) {
            assert_eq!(row, &rows_of(&expected, index, 1), "shifted row {index}");
        }
        for prefix_rows in [coeff_height, coeff_height * 4, expected.height()] {
            let resident = source
                .prefix_resident(prefix_rows, usize::MAX)
                .expect("unbounded budget admits shifted prefix")
                .to_row_major_matrix();
            assert_eq!(resident.values, rows_of(&expected, 0, prefix_rows));
            assert_eq!(
                source.prefix_host(prefix_rows).values,
                rows_of(&expected, 0, prefix_rows)
            );
        }
        assert_eq!(source.materialize(), expected);

        // Salted height group with duplicate + distinct shifted-coeff source,
        // both uncapped and multi-block capped (`cap_max_ntt_log`).
        let other_shifted = random_matrix(0x6c80 + log_blowup as u64, coeff_height, 4);
        let other_expected =
            lde_from_shifted_coefficients(&cpu_dft, other_shifted.clone(), log_blowup);
        let other =
            RecomputeLde::from_shifted_coeffs(dft.clone(), Arc::new(other_shifted), log_blowup);
        let dup = source.clone();
        let expected_digests =
            cpu_salted_digests(&[&expected, &other_expected, &expected], &salt_seed);

        let uncapped_digests = hash_height_group_salted(
            &[&source, &other, &dup],
            Blake3Domain::ZkMerkleLeaf,
            &salt_seed,
        );
        assert_eq!(
            uncapped_digests, expected_digests,
            "uncapped GPU salted digests lb={log_blowup}"
        );

        // Cap transform domain to 2^9 rows so lb=4 uses 4 blocks and lb=5 uses 8 blocks,
        // exercising non-zero global `start_row` leaf-salt derivation on GPU.
        let _cap = crate::cuda::recompute::cap_max_ntt_log(9);
        assert_eq!(source.max_added_bits(), 2);
        let capped_digests = hash_height_group_salted(
            &[&source, &other, &dup],
            Blake3Domain::ZkMerkleLeaf,
            &salt_seed,
        );
        assert_eq!(
            capped_digests, expected_digests,
            "multi-block GPU salted digests lb={log_blowup}"
        );
        assert_eq!(source.prefix_host(expected.height()), expected);
        drop(_cap);
    }

    // Host-hashed salted fallback path (row_bytes > MAX_DEVICE_LEAF_ROW_BYTES_ZK).
    let wide_cols = hiding_mmcs::MAX_DEVICE_LEAF_ROW_BYTES_ZK / size_of::<Goldilocks>() + 8;
    let wide_trace = random_matrix(0x6cff, 32, wide_cols);
    let wide_expected = stored_lde(&wide_trace, 3, Goldilocks::GENERATOR);
    let wide_source = RecomputeLde::new(dft, Arc::new(wide_trace), Goldilocks::GENERATOR, 3);
    let _cap = crate::cuda::recompute::cap_max_ntt_log(6);
    let wide_digests =
        hash_height_group_salted(&[&wide_source], Blake3Domain::ZkMerkleLeaf, &salt_seed);
    let expected_wide = cpu_salted_digests(&[&wide_expected], &salt_seed);
    assert_eq!(
        wide_digests, expected_wide,
        "host-fallback salted digests must match CPU across multi-block recompute"
    );
}

/// `HidingCudaTwoAdicFriPcs` + `HidingCudaMmcs` recompute commitments,
/// truncated Merkle trees (`ZkMerkleCompress` + on-demand salted subtree
/// rehashing), `get_evaluations_on_domain`, `commit_shifted_coeffs_zk`, and
/// FRI `open`/`verify` (both `reduce_combined` and `reduce_regenerated`) match
/// CPU bit-for-bit with zero LDE materializations at `log_blowup = 4` and `5`.
#[test]
fn cuda_recompute_v6zk_pcs_mmcs_truncated_and_fri_match_stored() {
    use p3_commit::BatchOpeningRef;
    use p3_field::TwoAdicField;

    use crate::cuda::hiding_mmcs::HidingCudaMmcs;
    use crate::cuda::hiding_pcs::HidingCudaTwoAdicFriPcs;
    use crate::p3_adapter::pcs::lde_from_shifted_coefficients;
    use crate::p3_adapter::zk::{interleave_random_rows, preprocessed_salt_seed};
    use crate::types::GoldilocksBlake3V6ZkConfig;

    let _lock = ntt_cap_lock();
    let device = configured_device();
    let cpu_dft = Radix2DitParallel::<Goldilocks>::default();

    for log_blowup in [4usize, 5] {
        let comm = CommitmentParameters {
            log_blowup,
            cap_height: 0,
        };
        let fri = FriParameters {
            log_final_poly_len: 1,
            max_log_arity: 3,
            num_queries: 12,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        };
        let config =
            GoldilocksBlake3V6ZkConfig::with_device(comm, fri, FriBatching::Tensor, Some(device));
        let mmcs = HidingCudaMmcs::new_v6_zk(0, device);
        let inner_fri = InnerFriParameters {
            log_blowup,
            log_final_poly_len: fri.log_final_poly_len,
            max_log_arity: fri.max_log_arity,
            num_queries: fri.num_queries,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
            mmcs: ExtensionMmcs::<Goldilocks, ExtVal3, HidingCudaMmcs>::new(mmcs.clone()),
        };
        let pcs = HidingCudaTwoAdicFriPcs::new(
            CudaDft::without_auxiliary_devices(device),
            mmcs.clone(),
            inner_fri,
        )
        .with_batching(FriBatching::Tensor)
        .with_lde_storage(LdeStorage::Recompute);

        let n_big = 256usize;
        let n_small = 128usize;
        let dom_big =
            TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, log2_strict_usize(n_big)).unwrap();
        let dom_small =
            TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, log2_strict_usize(n_small)).unwrap();

        let prep_big = Arc::new(random_matrix(0x7100 + log_blowup as u64, n_big, 4));
        let prep_small = Arc::new(random_matrix(0x7101 + log_blowup as u64, n_small, 3));
        let wit_big = random_matrix(0x7102 + log_blowup as u64, n_big, 5);
        let wit_small = random_matrix(0x7103 + log_blowup as u64, n_small, 3);
        let shifted_big = random_matrix(0x7104 + log_blowup as u64, 2 * n_big, 6);
        let shifted_small = random_matrix(0x7105 + log_blowup as u64, 2 * n_small, 4);

        // Expected CPU preprocessed commitment under deterministic `preprocessed_salt_seed()`.
        let expected_prep_ldes = vec![
            stored_lde(&prep_big, log_blowup + 1, Goldilocks::GENERATOR),
            stored_lde(&prep_small, log_blowup + 1, Goldilocks::GENERATOR),
        ];
        let (cpu_prep_commit, cpu_prep_data) =
            mmcs.commit_cpu_with_seed(expected_prep_ldes.clone(), preprocessed_salt_seed());

        // Expected CPU blinded witness commitment for a fixed deterministic seed.
        let wit_seed = [0x42u8; 32];
        let blinded_big = interleave_random_rows(&wit_big);
        let blinded_small = interleave_random_rows(&wit_small);
        let expected_wit_ldes = vec![
            stored_lde(&blinded_big, log_blowup, Goldilocks::GENERATOR),
            stored_lde(&blinded_small, log_blowup, Goldilocks::GENERATOR),
        ];
        let (cpu_wit_commit, cpu_wit_data) = mmcs.commit_cpu_with_seed(expected_wit_ldes, wit_seed);

        // Force multi-block recompute (`2^11 = 2048`, while LDE heights are `2^13..2^14`)
        // AND truncated Merkle trees (`1024` bytes).
        let _cap = crate::cuda::recompute::cap_max_ntt_log(11);
        for tree_override in [None, Some(1024usize)] {
            crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(|b| b.set(tree_override));
            let baseline =
                crate::cuda::recompute::MATERIALIZED.load(std::sync::atomic::Ordering::SeqCst);

            let (prep_commit, prep_data) = pcs
                .commit_preprocessed_shared(&[
                    (dom_big, Arc::clone(&prep_big), true),
                    (dom_small, Arc::clone(&prep_small), false),
                ])
                .expect("non-empty preprocessed batch");
            assert_eq!(
                prep_commit, cpu_prep_commit,
                "preprocessed root lb={log_blowup}"
            );
            assert!(prep_data.recompute_source(0).is_some());
            assert!(prep_data.recompute_source(1).is_some());
            if tree_override.is_some() {
                assert!(
                    prep_data.has_truncated_tree(),
                    "expected truncated prep tree"
                );
            }

            let (wit_commit, wit_data) = pcs.commit_prepared_blinded_with_seed(
                vec![
                    (
                        TwoAdicMultiplicativeCoset::new(
                            Goldilocks::ONE,
                            log2_strict_usize(blinded_big.height()),
                        )
                        .unwrap(),
                        blinded_big.clone(),
                    ),
                    (
                        TwoAdicMultiplicativeCoset::new(
                            Goldilocks::ONE,
                            log2_strict_usize(blinded_small.height()),
                        )
                        .unwrap(),
                        blinded_small.clone(),
                    ),
                ],
                wit_seed,
            );
            assert_eq!(wit_commit, cpu_wit_commit, "witness root lb={log_blowup}");
            assert!(wit_data.recompute_source(0).is_some());
            if tree_override.is_some() {
                assert!(wit_data.has_truncated_tree(), "expected truncated wit tree");
            }

            let (q_commit, q_data) =
                pcs.commit_shifted_coeffs_zk(vec![shifted_big.clone(), shifted_small.clone()], &[]);
            assert!(
                q_data
                    .recompute_source(0)
                    .is_some_and(|s| s.is_shifted_coeffs())
            );
            assert!(
                q_data
                    .recompute_source(1)
                    .is_some_and(|s| s.is_shifted_coeffs())
            );
            if tree_override.is_some() {
                assert!(
                    q_data.has_truncated_tree(),
                    "expected truncated quotient tree"
                );
            }

            // Single-batch and multi-batch MMCS openings match CPU bit-for-bit
            // under both trace-interpolated and block-regenerated rows.
            let max_h = expected_prep_ldes[0].height();
            let dims = mmcs.matrix_dimensions(&prep_data);
            let query_indices = [0usize, 1, 7, max_h / 2 + 3, max_h - 1, 7];
            for regen in [false, true] {
                crate::cuda::recompute::FORCE_REGENERATED_ROWS
                    .store(regen, std::sync::atomic::Ordering::SeqCst);
                for &idx in &[0usize, 13, max_h - 1] {
                    let got_prep = mmcs.open_batch(idx, &prep_data);
                    let exp_prep = mmcs.open_batch(idx, &cpu_prep_data);
                    assert_eq!(got_prep.opened_values, exp_prep.opened_values);
                    assert_eq!(got_prep.opening_proof, exp_prep.opening_proof);
                    mmcs.verify_batch(
                        &prep_commit,
                        &dims,
                        idx,
                        BatchOpeningRef::new(&got_prep.opened_values, &got_prep.opening_proof),
                    )
                    .unwrap();
                }
                let (got_rows, got_proof) = mmcs.open_multi_batch(&query_indices, &wit_data);
                let (exp_rows, exp_proof) = mmcs.open_multi_batch(&query_indices, &cpu_wit_data);
                assert_eq!(got_rows, exp_rows);
                assert_eq!(got_proof, exp_proof);

                // Shifted-coeffs openings verify against q_commit and match CPU shifted LDE rows.
                let q_dims = mmcs.matrix_dimensions(&q_data);
                let (q_rows, q_proof) = mmcs.open_multi_batch(&query_indices, &q_data);
                mmcs.verify_multi_batch(&q_commit, &q_dims, &query_indices, &q_rows, &q_proof)
                    .expect("shifted-coeff recompute multi-batch opening must verify");
                let expected_q0 =
                    lde_from_shifted_coefficients(&cpu_dft, shifted_big.clone(), log_blowup);
                for (opened, &idx) in q_rows.iter().zip(&query_indices) {
                    assert_eq!(opened[0], rows_of(&expected_q0, idx, 1));
                }
            }
            crate::cuda::recompute::FORCE_REGENERATED_ROWS
                .store(false, std::sync::atomic::Ordering::SeqCst);

            // `get_evaluations_on_domain` on H_N, g*H_{2N}, g*H_{4N}, and arbitrary coset.
            type ZkPcs = HidingCudaTwoAdicFriPcs<
                Goldilocks,
                CudaDft,
                HidingCudaMmcs,
                ExtensionMmcs<Goldilocks, ExtVal3, HidingCudaMmcs>,
            >;
            type ZkChallenger = <GoldilocksBlake3V6ZkConfig as ProofConfig>::Challenger;
            let got_prep_nat = <ZkPcs as Pcs<ExtVal3, ZkChallenger>>::get_evaluations_on_domain(
                &pcs, &prep_data, 0, dom_big,
            )
            .to_row_major_matrix();
            assert_eq!(got_prep_nat, *prep_big);
            let got_wit_nat = <ZkPcs as Pcs<ExtVal3, ZkChallenger>>::get_evaluations_on_domain(
                &pcs, &wit_data, 0, dom_big,
            )
            .to_row_major_matrix();
            assert_eq!(got_wit_nat, wit_big);
            let q_dom = TwoAdicMultiplicativeCoset::new(
                Goldilocks::GENERATOR,
                log2_strict_usize(4 * n_big),
            )
            .unwrap();
            let got_wit_q = <ZkPcs as Pcs<ExtVal3, ZkChallenger>>::get_evaluations_on_domain(
                &pcs, &wit_data, 0, q_dom,
            )
            .to_row_major_matrix();
            let exp_wit_q = <ZkPcs as Pcs<ExtVal3, ZkChallenger>>::get_evaluations_on_domain(
                &pcs,
                &cpu_wit_data,
                0,
                q_dom,
            )
            .to_row_major_matrix();
            assert_eq!(got_wit_q, exp_wit_q);

            // Full FRI open + verify across all 3 commitments (preprocessed, blinded
            // witness, and shifted-coeffs quotient) under both combined and column paths.
            let z0 = ExtVal3::from_basis_coefficients_slice(&[
                Goldilocks::from_u64(17),
                Goldilocks::from_u64(29),
                Goldilocks::from_u64(43),
            ])
            .unwrap();
            let z1 = z0 * Goldilocks::two_adic_generator(log2_strict_usize(n_big));
            for col_only in [false, true] {
                crate::cuda::recompute::FORCE_COLUMN_REDUCTION
                    .store(col_only, std::sync::atomic::Ordering::SeqCst);
                let mut p_ch = config.initialise_challenger();
                let (opened, fri_proof) = <ZkPcs as Pcs<ExtVal3, ZkChallenger>>::open(
                    &pcs,
                    vec![
                        (&prep_data, vec![vec![z0, z1], vec![z0]]),
                        (&wit_data, vec![vec![z0, z1], vec![z0]]),
                        (&q_data, vec![vec![z0], vec![z0]]),
                    ],
                    &mut p_ch,
                );
                let mut v_ch = config.initialise_challenger();
                <ZkPcs as Pcs<ExtVal3, ZkChallenger>>::verify(
                    &pcs,
                    vec![
                        (
                            prep_commit.clone(),
                            vec![
                                (
                                    dom_big,
                                    vec![(z0, opened[0][0][0].clone()), (z1, opened[0][0][1].clone())],
                                ),
                                (dom_small, vec![(z0, opened[0][1][0].clone())]),
                            ],
                        ),
                        (
                            wit_commit.clone(),
                            vec![
                                (
                                    dom_big,
                                    vec![(z0, opened[1][0][0].clone()), (z1, opened[1][0][1].clone())],
                                ),
                                (dom_small, vec![(z0, opened[1][1][0].clone())]),
                            ],
                        ),
                        (
                            q_commit.clone(),
                            vec![
                                (dom_big, vec![(z0, opened[2][0][0].clone())]),
                                (dom_small, vec![(z0, opened[2][1][0].clone())]),
                            ],
                        ),
                    ],
                    &fri_proof,
                    &mut v_ch,
                )
                .unwrap_or_else(|e| {
                    panic!(
                        "v6-zk recompute FRI verify failed (lb={log_blowup}, tree={tree_override:?}, col_only={col_only}): {e:?}"
                    )
                });
            }
            crate::cuda::recompute::FORCE_COLUMN_REDUCTION
                .store(false, std::sync::atomic::Ordering::SeqCst);

            let materialized =
                crate::cuda::recompute::MATERIALIZED.load(std::sync::atomic::Ordering::SeqCst);
            assert_eq!(
                materialized, baseline,
                "v6-zk recompute PCS/MMCS/FRI must not materialize LDEs (lb={log_blowup}, tree={tree_override:?})"
            );
        }
        crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(|b| b.set(None));
    }
}

/// End-to-end `GoldilocksBlake3V6ZkConfig::with_lde_storage(LdeStorage::Recompute)`
/// prove + verify + serialization round-trips at `log_blowup = 4` (`q = 55`) and
/// `log_blowup = 5` (`q = 44, 45, 47`, `mla = 3`), covering single-circuit and
/// multi-circuit mismatched-height systems with shared preprocessed tables and
/// lookups under forced multi-block recompute (`cap_max_ntt_log`) and truncated
/// Merkle trees (`RECOMPUTE_TREE_BYTES_OVERRIDE`), asserting zero full LDE
/// materializations.
#[test]
fn cuda_recompute_v6zk_full_prove_verify_lb4_and_lb5() {
    use crate::prover::Proof;
    use crate::system::SystemWitness;
    use crate::types::GoldilocksBlake3V6ZkConfig;

    let _lock = ntt_cap_lock();
    let device = configured_device();

    let n_small = 512usize;
    let n_big = 1024usize;
    let build_multi_system_and_traces = || {
        let mut prep_small = Vec::with_capacity(n_small * 2);
        let mut main_small = Vec::with_capacity(n_small * 3);
        for row in 0..n_small {
            let a = Goldilocks::from_usize(row + 1);
            let b = Goldilocks::from_usize(2 * row + 5);
            prep_small.extend([a, b]);
            main_small.extend([a, b, a * b]);
        }
        let prep_small = RowMajorMatrix::new(prep_small, 2);

        let mut main_big = Vec::with_capacity(n_big * 3);
        for row in 0..n_big {
            let x = Goldilocks::from_usize(row + 3);
            let y = Goldilocks::from_usize(3 * row + 7);
            main_big.extend([x, y, x * x + y]);
        }

        let inputs = vec![
            CircuitInputs {
                main_width: 3,
                preprocessed: Some(prep_small.clone()),
                constraints: vec![
                    Expr::main(0) - Expr::preprocessed(0),
                    Expr::main(1) - Expr::preprocessed(1),
                    Expr::main(2) - Expr::main(0) * Expr::main(1),
                ],
                lookups: vec![
                    Lookup::push(
                        Expr::constant(Goldilocks::ONE),
                        vec![Expr::main(0), Expr::preprocessed(1)],
                    ),
                    Lookup::pull(
                        Expr::constant(Goldilocks::ONE),
                        vec![Expr::main(0), Expr::main(1)],
                    ),
                ],
                lookup_group_size: 2,
                ..Default::default()
            },
            CircuitInputs {
                main_width: 3,
                preprocessed: Some(prep_small),
                constraints: vec![
                    Expr::main(0) - Expr::preprocessed(0),
                    Expr::main(2) - Expr::main(0) * Expr::main(1),
                ],
                ..Default::default()
            },
            CircuitInputs {
                main_width: 3,
                preprocessed: None,
                constraints: vec![Expr::main(2) - Expr::main(0) * Expr::main(0) - Expr::main(1)],
                lookups: vec![
                    Lookup::push(Expr::constant(Goldilocks::ONE), vec![Expr::main(0)]),
                    Lookup::pull(Expr::constant(Goldilocks::ONE), vec![Expr::main(0)]),
                ],
                lookup_group_size: 1,
                ..Default::default()
            },
        ];
        let traces = vec![
            RowMajorMatrix::new(main_small.clone(), 3),
            RowMajorMatrix::new(main_small, 3),
            RowMajorMatrix::new(main_big, 3),
        ];
        (inputs, traces)
    };

    // Cap NTT domain to 2^13 rows (LDE heights are 2^14..2^16) and truncate
    // Merkle trees to 4 KiB to exercise multi-block coset recompute and salted
    // truncated subtree rehashing on every commitment.
    let _cap = crate::cuda::recompute::cap_max_ntt_log(13);
    crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(|b| b.set(Some(4096)));

    let configs = [(4usize, 55usize), (5, 44), (5, 45), (5, 47)];
    for (log_blowup, num_queries) in configs {
        let comm = CommitmentParameters {
            log_blowup,
            cap_height: 0,
        };
        let fri = FriParameters {
            log_final_poly_len: 8,
            max_log_arity: 3,
            num_queries,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        };
        let config =
            GoldilocksBlake3V6ZkConfig::with_device(comm, fri, FriBatching::Tensor, Some(device))
                .without_disk_spill()
                .with_lde_storage(LdeStorage::Recompute);

        let (inputs, traces) = build_multi_system_and_traces();
        let baseline =
            crate::cuda::recompute::MATERIALIZED.load(std::sync::atomic::Ordering::SeqCst);

        // 1. Streaming path (`new_without_preprocessed` + unmaterialized lookups ->
        //    `commit_preprocessed_shared`, `accelerated_lookup_commit`,
        //    `accelerated_quotient_commit`).
        let (system, key) = System::new_without_preprocessed(config, inputs);
        let prep_data = key.preprocessed_data.as_ref().unwrap();
        let first = prep_data
            .recompute_source(0)
            .expect("recomputed preprocessed table 0");
        let second = prep_data
            .recompute_source(1)
            .expect("recomputed preprocessed table 1");
        assert!(
            first.same_lde(second),
            "identical preprocessed tables must share one recompute source"
        );
        assert!(prep_data.has_truncated_tree());

        let proof_stream = system.prove_multiple_claims_streaming(&key, &[], traces);
        system
            .verify_multiple_claims(&[], &proof_stream)
            .unwrap_or_else(|e| {
                panic!("v6-zk recompute streaming verify failed (lb={log_blowup}, q={num_queries}): {e:?}")
            });
        let bytes = proof_stream.to_bytes().unwrap();
        let decoded = Proof::<GoldilocksBlake3V6ZkConfig>::from_bytes(&bytes).unwrap();
        system.verify_multiple_claims(&[], &decoded).unwrap();

        // 2. Standard `System::new` + `SystemWitness::from_stage_1` prove path.
        let config_std =
            GoldilocksBlake3V6ZkConfig::with_device(comm, fri, FriBatching::Tensor, Some(device))
                .without_disk_spill()
                .with_lde_storage(LdeStorage::Recompute);
        let (inputs_std, traces_std) = build_multi_system_and_traces();
        let (system_std, key_std) = System::new(config_std, inputs_std);
        let proof_std = system_std.prove_multiple_claims(
            &key_std,
            &[],
            SystemWitness::from_stage_1(traces_std, &system_std),
        );
        system_std
            .verify_multiple_claims(&[], &proof_std)
            .unwrap_or_else(|e| {
                panic!("v6-zk recompute standard verify failed (lb={log_blowup}, q={num_queries}): {e:?}")
            });

        let materialized =
            crate::cuda::recompute::MATERIALIZED.load(std::sync::atomic::Ordering::SeqCst);
        assert_eq!(
            materialized, baseline,
            "full v6-zk recompute prove+verify must not materialize any LDE (lb={log_blowup}, q={num_queries})"
        );
    }

    crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(|b| b.set(None));
}

/// Verifies bit-exact parity between `quotient_eval_regenerated_zk` (both raw
/// evaluations and GPU `forward_transform = true`) and CPU `quotient_values`
/// across a 3-circuit mismatched-height `v6-zk` system with cross-circuit
/// non-zero lookups (so `d_tilde != 0` and `mask != 0` simultaneously), both
/// with and without lookups/preprocessed columns, and exercises end-to-end
/// `Recompute` / `Auto` / `Stored` prove+verify over `Fp^3` and `Fp^2` at
/// `lb = 4` and `lb = 5`.
#[test]
fn cuda_recompute_v6zk_multicircuit_quotient_matches_cpu() {
    use crate::config::ProofConfig as _;
    use crate::p3_adapter::zk::interleave_random_rows;
    use crate::system::SystemWitness;
    use crate::traits::{EvaluationDomain, Pcs as _, flatten_to_base};
    use crate::types::{ExtVal3, GoldilocksBlake3V6ZkConfig, GoldilocksBlake3V6ZkFp2Config};
    use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft as _};
    use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing};
    use p3_matrix::bitrev::BitReversibleMatrix as _;
    use p3_util::log2_strict_usize;

    let _lock = ntt_cap_lock();
    let device = configured_device();
    let dft = CudaDft::new(device);
    let cpu_dft = Radix2DitParallel::<Goldilocks>::default();

    let n_small = 512usize;
    let n_big = 1024usize;
    let build_cross_lookup_system = || {
        let mut prep_small = Vec::with_capacity(n_small * 2);
        let mut main_0 = Vec::with_capacity(n_small * 3);
        let mut main_1 = Vec::with_capacity(n_small * 3);
        for row in 0..n_small {
            let a = Goldilocks::from_usize(row + 1);
            let b = Goldilocks::from_usize(2 * row + 5);
            prep_small.extend([a, b]);
            main_0.extend([a, b, a * b]);
            main_1.extend([a, b, a * a * a]);
        }
        let prep_small = RowMajorMatrix::new(prep_small, 2);

        // Circuit 2 (height 2 * n_small) pulls every value pushed by circuit 0
        // on even rows (multiplicity 1) and 0 on odd rows, yielding non-zero
        // intermediate accumulators across all 3 circuits.
        let mut main_2 = Vec::with_capacity(n_big * 3);
        for row in 0..n_big {
            let src = row / 2;
            let a = Goldilocks::from_usize(src + 1);
            let b = Goldilocks::from_usize(2 * src + 5);
            let mult = if row % 2 == 0 {
                Goldilocks::ONE
            } else {
                Goldilocks::ZERO
            };
            main_2.extend([a, b, mult]);
        }

        let inputs = vec![
            // pos = 0: has preprocessed + push lookup (delta != 0)
            CircuitInputs {
                main_width: 3,
                preprocessed: Some(prep_small.clone()),
                constraints: vec![
                    Expr::main(0) - Expr::preprocessed(0),
                    Expr::main(2) - Expr::main(0) * Expr::main(1),
                ],
                lookups: vec![Lookup::push(
                    Expr::constant(Goldilocks::ONE),
                    vec![Expr::main(0), Expr::preprocessed(1)],
                )],
                lookup_group_size: 2,
                ..Default::default()
            },
            // pos = 1: has preprocessed + NO lookups (tests lookup_count == 0 wrap path) + deg-3 constraint
            CircuitInputs {
                main_width: 3,
                preprocessed: Some(prep_small),
                constraints: vec![
                    Expr::main(0) - Expr::preprocessed(0),
                    Expr::main(2) - Expr::main(0) * Expr::main(0) * Expr::main(0),
                ],
                ..Default::default()
            },
            // pos = 2: NO preprocessed + pull lookup + taller height (`n_big = 2 * n_small`)
            CircuitInputs {
                main_width: 3,
                preprocessed: None,
                constraints: vec![
                    Expr::main(2) * (Expr::main(2) - Expr::constant(Goldilocks::ONE)),
                ],
                lookups: vec![Lookup::pull(
                    Expr::main(2),
                    vec![Expr::main(0), Expr::main(1)],
                )],
                lookup_group_size: 1,
                ..Default::default()
            },
        ];
        let traces = vec![
            RowMajorMatrix::new(main_0, 3),
            RowMajorMatrix::new(main_1, 3),
            RowMajorMatrix::new(main_2, 3),
        ];
        (inputs, traces)
    };

    // 1. Direct row-for-row parity check of `quotient_eval_regenerated_zk`
    //    (both `forward_transform = false` and `true`) vs CPU `quotient_values`.
    {
        let (inputs, traces) = build_cross_lookup_system();
        let log_blowup = 5usize;
        let comm = CommitmentParameters {
            log_blowup,
            cap_height: 0,
        };
        let fri = FriParameters {
            log_final_poly_len: 8,
            max_log_arity: 3,
            num_queries: 44,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        };
        let config =
            GoldilocksBlake3V6ZkConfig::with_device(comm, fri, FriBatching::Tensor, Some(device))
                .without_disk_spill()
                .with_lde_storage(LdeStorage::Recompute);
        let (system, _key) = System::new(config, inputs);
        let witness = SystemWitness::from_stage_1(traces.clone(), &system);
        let circuits = &system.circuits;
        let num_active = circuits.len();
        let beta = ExtVal3::from_basis_coefficients_slice(&[
            Goldilocks::from_u64(17),
            Goldilocks::from_u64(29),
            Goldilocks::from_u64(43),
        ])
        .unwrap();
        let gamma = ExtVal3::from_basis_coefficients_slice(&[
            Goldilocks::from_u64(59),
            Goldilocks::from_u64(71),
            Goldilocks::from_u64(89),
        ])
        .unwrap();
        let alpha = ExtVal3::from_basis_coefficients_slice(&[
            Goldilocks::from_u64(101),
            Goldilocks::from_u64(131),
            Goldilocks::from_u64(157),
        ])
        .unwrap();
        let ext_d = 3usize;
        let min_height = n_small;

        let mut acc = ExtVal3::ZERO;
        let mut s2_blinded = Vec::new();
        let mut intermediates = Vec::new();
        let mu_base = crate::p3_adapter::zk::csprng_field_vec((num_active - 1) * ext_d);
        for (pos, (circuit, lookup_vals)) in circuits.iter().zip(&witness.lookups).enumerate() {
            let (mut s2_ext, delta) = if circuit.graph.lookups.is_empty() {
                (
                    RowMajorMatrix::new(vec![ExtVal3::ZERO; traces[pos].height()], 1),
                    ExtVal3::ZERO,
                )
            } else {
                lookup_vals.stage_2_trace(circuit.lookup_group_size, beta, &gamma)
            };
            acc += delta;
            let n = s2_ext.height();
            let w = s2_ext.width();
            for r in 0..n {
                for c in 0..w {
                    s2_ext.values[r * w + c] += delta;
                }
            }
            if pos + 1 < num_active {
                let mu = ExtVal3::from_basis_coefficients_slice(
                    &mu_base[pos * ext_d..(pos + 1) * ext_d],
                )
                .unwrap();
                intermediates.push(acc + mu);
            } else {
                intermediates.push(acc);
            }
            let s2_base = flatten_to_base::<Goldilocks, ExtVal3>(s2_ext);
            s2_blinded.push(interleave_random_rows(&s2_base));
        }

        let mask_cols = (num_active - 1) * ext_d;
        let mut mask_vals = Vec::with_capacity(min_height * mask_cols);
        mask_vals.extend_from_slice(&mu_base);
        mask_vals.extend(crate::p3_adapter::zk::csprng_field_vec(
            (min_height - 1) * mask_cols,
        ));
        let mask_blinded = interleave_random_rows(&RowMajorMatrix::new(mask_vals, mask_cols));
        let pcs = system.config.pcs();

        let mut prev_acc = ExtVal3::ZERO;
        for (pos, ((circuit, trace), &next_acc)) in
            circuits.iter().zip(&traces).zip(&intermediates).enumerate()
        {
            let trace_height = trace.height();
            let q_zk = circuit.quotient_degree_for(true);
            let trace_domain = pcs.natural_domain_for_degree(trace_height);
            let quotient_domain =
                EvaluationDomain::create_disjoint_domain(&trace_domain, 2 * trace_height * q_zk);
            let quotient_size = EvaluationDomain::size(&quotient_domain);
            let block_rows = 2 * trace_height;
            let next_step = quotient_size / trace_height;
            let mut lookup_publics = Vec::new();
            for ef in [beta, gamma, prev_acc, next_acc] {
                lookup_publics.extend_from_slice(ef.as_basis_coefficients_slice());
            }

            let main_blinded = interleave_random_rows(trace);
            let main_lde = RecomputeLde::new(
                dft.clone(),
                Arc::new(main_blinded.clone()),
                Goldilocks::GENERATOR,
                log_blowup,
            );
            let s2_lde = RecomputeLde::new(
                dft.clone(),
                Arc::new(s2_blinded[pos].clone()),
                Goldilocks::GENERATOR,
                log_blowup,
            );
            let prep_lde = circuit.preprocessed.as_ref().map(|p| {
                RecomputeLde::new(
                    dft.clone(),
                    Arc::clone(p),
                    Goldilocks::GENERATOR,
                    log_blowup + 1,
                )
            });

            // Build `d_eff_lde`.
            let m = mask_blinded.height();
            let inv_n = Goldilocks::from_usize(trace_height).inverse();
            let mut d_eff = Vec::with_capacity(m * ext_d);
            for r in 0..m {
                let row = &mask_blinded.values[r * mask_cols..(r + 1) * mask_cols];
                for k in 0..ext_d {
                    let mut v = lookup_publics[3 * ext_d + k] - lookup_publics[2 * ext_d + k];
                    if pos + 1 < num_active {
                        v -= row[pos * ext_d + k];
                    }
                    if pos > 0 {
                        v += row[(pos - 1) * ext_d + k];
                    }
                    d_eff.push(v * inv_n);
                }
            }
            let d_eff_lde = RecomputeLde::new(
                dft.clone(),
                Arc::new(RowMajorMatrix::new(d_eff, ext_d)),
                Goldilocks::GENERATOR,
                log2_strict_usize(quotient_size) - log2_strict_usize(m),
            );

            // Compute CPU reference `quotient_values` on `quotient_domain`.
            let eval_on_q = |mat: &RowMajorMatrix<Goldilocks>| {
                let added = log2_strict_usize(quotient_size) - log2_strict_usize(mat.height());
                let bitrev = cpu_dft
                    .coset_lde_batch(mat.clone(), added, Goldilocks::GENERATOR)
                    .bit_reverse_rows()
                    .to_row_major_matrix();
                p3_matrix::dense::RowMajorMatrixCow::new(
                    std::borrow::Cow::Owned(bitrev.values),
                    mat.width(),
                )
                .bit_reverse_rows()
            };
            let prep_evals = circuit.preprocessed.as_deref().map(eval_on_q);
            let main_evals = eval_on_q(&main_blinded);
            let s2_evals = eval_on_q(&s2_blinded[pos]);
            let mask_evals = eval_on_q(&mask_blinded);
            let cpu_q = crate::prover::quotient_values::<GoldilocksBlake3V6ZkConfig>(
                circuit,
                &lookup_publics,
                trace_domain,
                quotient_domain,
                &prep_evals,
                &main_evals,
                &s2_evals,
                Some((&mask_evals, pos, num_active)),
                alpha,
                circuit.constraint_count(),
            );
            let cpu_q_flat = flatten_to_base::<Goldilocks, ExtVal3>(RowMajorMatrix::new_col(cpu_q));

            // Prepare GPU inputs.
            let selectors = CudaCosetSelectors {
                coset_shift: EvaluationDomain::first_point(&quotient_domain),
                coset_generator: Goldilocks::two_adic_generator(log2_strict_usize(quotient_size)),
                trace_last: Goldilocks::two_adic_generator(log2_strict_usize(trace_height))
                    .inverse(),
                vanishing_start: EvaluationDomain::first_point(&quotient_domain)
                    .exp_u64(trace_height as u64),
                vanishing_step: Goldilocks::two_adic_generator(log2_strict_usize(quotient_size))
                    .exp_u64(trace_height as u64),
            };
            let mut powers: Vec<ExtVal3> =
                alpha.powers().take(circuit.constraint_count()).collect();
            powers.reverse();
            let mut alpha_flat = Vec::with_capacity(ext_d * circuit.constraint_count());
            for c in 0..ext_d {
                alpha_flat.extend(powers.iter().map(|v| {
                    <ExtVal3 as BasedVectorSpace<Goldilocks>>::as_basis_coefficients_slice(v)[c]
                }));
            }
            let dummy_delta = [Goldilocks::ZERO; 3];

            let (_, gpu_raw) = quotient_eval_regenerated_zk(
                &dft,
                &circuit.graph,
                prep_lde.as_ref().map(QuotientBlockSource::Regenerated),
                QuotientBlockSource::Regenerated(&main_lde),
                QuotientBlockSource::Regenerated(&s2_lde),
                Some(QuotientBlockSource::Regenerated(&d_eff_lde)),
                &lookup_publics,
                selectors,
                &alpha_flat,
                &dummy_delta,
                Goldilocks::ZERO,
                ext_d,
                quotient_size,
                next_step,
                block_rows,
                true,
                circuit.lookup_group_size,
                false,
            );
            let gpu_raw = gpu_raw.expect("forward_transform=false returns raw matrix");
            assert_eq!(
                gpu_raw, cpu_q_flat,
                "GPU raw multi-circuit v6-zk quotient must match CPU bit-for-bit on circuit {pos}"
            );

            let (gpu_fwd, _) = quotient_eval_regenerated_zk(
                &dft,
                &circuit.graph,
                prep_lde.as_ref().map(QuotientBlockSource::Regenerated),
                QuotientBlockSource::Regenerated(&main_lde),
                QuotientBlockSource::Regenerated(&s2_lde),
                Some(QuotientBlockSource::Regenerated(&d_eff_lde)),
                &lookup_publics,
                selectors,
                &alpha_flat,
                &dummy_delta,
                Goldilocks::ZERO,
                ext_d,
                quotient_size,
                next_step,
                block_rows,
                true,
                circuit.lookup_group_size,
                true,
            );
            let gpu_storage = gpu_fwd
                .expect("forward_transform=true returns CudaLde")
                .to_row_major_matrix();
            let cpu_storage = cpu_dft
                .dft_batch(cpu_q_flat)
                .bit_reverse_rows()
                .to_row_major_matrix();
            assert_eq!(
                gpu_storage, cpu_storage,
                "GPU forward-transformed multi-circuit v6-zk quotient must match CPU bit-for-bit on circuit {pos}"
            );

            prev_acc = next_acc;
        }
    }

    // 2. End-to-end multi-circuit cross-lookup prove+verify across Recompute,
    //    Auto, and Stored for both Fp^3 and Fp^2 at lb=4 and lb=5.
    for (log_blowup, num_queries) in [(4usize, 55usize), (5, 44)] {
        let comm = CommitmentParameters {
            log_blowup,
            cap_height: 0,
        };
        let fri = FriParameters {
            log_final_poly_len: 8,
            max_log_arity: 3,
            num_queries,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        };
        for storage in [LdeStorage::Recompute, LdeStorage::Auto, LdeStorage::Stored] {
            let (inputs, traces) = build_cross_lookup_system();
            let config = GoldilocksBlake3V6ZkConfig::with_device(
                comm,
                fri,
                FriBatching::Tensor,
                Some(device),
            )
            .without_disk_spill()
            .with_lde_storage(storage);
            let (system, key) = System::new_without_preprocessed(config, inputs);
            let proof = system.prove_multiple_claims_streaming(&key, &[], traces);
            system
                .verify_multiple_claims(&[], &proof)
                .unwrap_or_else(|e| {
                    panic!(
                        "v6-zk Fp^3 cross-lookup verify failed (lb={log_blowup}, {storage:?}): {e:?}"
                    )
                });
        }

        let (inputs_fp2, traces_fp2) = build_cross_lookup_system();
        let config_fp2 = GoldilocksBlake3V6ZkFp2Config::with_device(
            comm,
            fri,
            FriBatching::Tensor,
            Some(device),
        )
        .without_disk_spill()
        .with_lde_storage(LdeStorage::Recompute);
        let (system_fp2, key_fp2) = System::new_without_preprocessed(config_fp2, inputs_fp2);
        let proof_fp2 = system_fp2.prove_multiple_claims_streaming(&key_fp2, &[], traces_fp2);
        system_fp2
            .verify_multiple_claims(&[], &proof_fp2)
            .unwrap_or_else(|e| {
                panic!("v6-zk Fp^2 cross-lookup verify failed (lb={log_blowup}): {e:?}")
            });
    }
}

/// Header-only Round-1 recompute commits (`TraceSource::Generated` + `Host` +
/// a `height=1` circuit) produce bit-for-bit identical roots, retained trees
/// (both full and truncated), and Round-2 proofs as `LdeStorage::Stored`,
/// while rejecting tampered Round-2 witnesses fail-closed.
#[test]
fn cuda_recompute_header_only_and_retained_tree_match_stored() {
    use crate::witness::{PreparedWitness, TraceSource};

    let _lock = ntt_cap_lock();
    let device = configured_device();
    // 16384 * 5 = 81,920 cells (> 65,536) exercises the host barycentric
    // spot-check path as well as device-generated shifted-coeff hashing.
    let n = 16384usize;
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
    let build = || {
        let (mut inputs, mut traces) = lookup_circuit(n);
        // Include a small-height circuit (height=4 > 2^log_final_poly_len)
        // alongside the large height groups.
        inputs.push(CircuitInputs {
            main_width: 2,
            constraints: vec![Expr::main(0) - Expr::main(1)],
            ..Default::default()
        });
        traces.push(RowMajorMatrix::new(
            vec![
                Goldilocks::from_u64(42),
                Goldilocks::from_u64(42),
                Goldilocks::from_u64(43),
                Goldilocks::from_u64(43),
                Goldilocks::from_u64(44),
                Goldilocks::from_u64(44),
                Goldilocks::from_u64(45),
                Goldilocks::from_u64(45),
            ],
            2,
        ));
        (inputs, traces)
    };
    let make_sources = |traces: &[RowMajorMatrix<Goldilocks>]| -> Vec<TraceSource<Goldilocks>> {
        vec![
            TraceSource::Generated(Arc::new(witness::HostRows::new(traces[0].clone(), None))),
            TraceSource::Host(traces[1].clone()),
            TraceSource::Generated(Arc::new(witness::HostRows::new(traces[2].clone(), None))),
            TraceSource::Host(traces[3].clone()),
        ]
    };

    let (inputs_stored, traces_stored) = build();
    let stored_config =
        GoldilocksBlake3V6Config::with_device(comm, fri, FriBatching::Tensor, Some(device))
            .without_disk_spill()
            .with_lde_storage(LdeStorage::Stored);
    let (stored_system, stored_key) = System::new(stored_config, inputs_stored);
    let stored_stage1 = stored_system.prove_stage_1(PreparedWitness::from_stage_1_lazy(
        make_sources(&traces_stored),
        &stored_system,
    ));
    let stored_commit = stored_stage1.stage_1_trace_commit.clone();
    let stored_proof = stored_system
        .prove_committed(&stored_key, &[], stored_stage1)
        .to_bytes()
        .unwrap();

    for (tree_bytes, no_hold) in [(None, false), (Some(4096), true)] {
        let (inputs_rec, traces_rec) = build();
        let rec_config =
            GoldilocksBlake3V6Config::with_device(comm, fri, FriBatching::Tensor, Some(device))
                .without_disk_spill()
                .with_lde_storage(LdeStorage::Recompute);
        let (rec_system, rec_key) = System::new(rec_config, inputs_rec);

        crate::cuda::recompute::FORCE_NO_TRACE_HOLD
            .store(no_hold, std::sync::atomic::Ordering::SeqCst);
        crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE
            .with(|bytes| bytes.set(tree_bytes));
        let r1_stage1 = rec_system.prove_stage_1_header_only(PreparedWitness::from_stage_1_lazy(
            make_sources(&traces_rec),
            &rec_system,
        ));
        crate::cuda::recompute::RECOMPUTE_TREE_BYTES_OVERRIDE.with(|bytes| bytes.set(None));
        assert_eq!(
            r1_stage1.stage_1_trace_commit, stored_commit,
            "Round-1 header-only root (tree_bytes={tree_bytes:?}, no_hold={no_hold})"
        );
        let retained = rec_system
            .extract_stage_1_tree(&r1_stage1)
            .expect("header-only recompute stage1 must extract a retained tree");
        let retained_for_tampered = rec_system
            .extract_stage_1_tree(&r1_stage1)
            .expect("header-only recompute stage1 must extract a second retained tree");
        drop(r1_stage1);

        let r2_stage1 = rec_system.prove_stage_1_with_retained_tree(
            PreparedWitness::from_stage_1_lazy(make_sources(&traces_rec), &rec_system),
            Some(retained),
        );
        assert_eq!(
            r2_stage1.stage_1_trace_commit, stored_commit,
            "Round-2 retained-tree root (tree_bytes={tree_bytes:?}, no_hold={no_hold})"
        );
        let proof = rec_system.prove_committed(&rec_key, &[], r2_stage1);
        crate::cuda::recompute::FORCE_NO_TRACE_HOLD
            .store(false, std::sync::atomic::Ordering::SeqCst);
        rec_system
            .verify_multiple_claims(&[], &proof)
            .unwrap_or_else(|e| {
                panic!("verify failed (tree_bytes={tree_bytes:?}, no_hold={no_hold}): {e:?}")
            });
        assert_eq!(
            proof.to_bytes().unwrap(),
            stored_proof,
            "Round-2 proof bytes (tree_bytes={tree_bytes:?}, no_hold={no_hold})"
        );

        // Tampering a single cell in Round 2 must fail the spot-check and fall
        // back to full recomputation matching the tampered trace's true root.
        let mut tampered = traces_rec.clone();
        tampered[0].values[37] += Goldilocks::ONE;
        let expected_tampered = stored_system
            .prove_stage_1(PreparedWitness::from_stage_1_lazy(
                make_sources(&tampered),
                &stored_system,
            ))
            .stage_1_trace_commit;
        assert_ne!(expected_tampered, stored_commit);
        let fallback_stage1 = rec_system.prove_stage_1_with_retained_tree(
            PreparedWitness::from_stage_1_lazy(make_sources(&tampered), &rec_system),
            Some(retained_for_tampered),
        );
        assert_eq!(
            fallback_stage1.stage_1_trace_commit, expected_tampered,
            "tampered Round-2 witness must fall back fail-closed (tree_bytes={tree_bytes:?})"
        );
    }
}

/// Exhaustively tests `barycentric_ext_sums` across heights `2^0..2^20`,
/// widths `1..512`, `query_count = 1..=4`, `Ext2` and `Ext3`, held and unheld
/// (including multi-chunk double-buffered streaming) against exact CPU
/// subgroup barycentric interpolation.
#[test]
fn cuda_recompute_barycentric_ext_sums_stress() {
    use crate::cuda::{barycentric_ext_sums, pcs};
    use crate::types::ExtVal2;

    let _lock = ntt_cap_lock();
    let device = configured_device();
    let dft = CudaDft::without_auxiliary_devices(device);

    let check_ext = |height: usize, width: usize, query_count: usize, use_ext3: bool| {
        let trace = random_matrix(
            (height as u64)
                .wrapping_mul(0x9e37_79b9)
                ^ (width as u64).wrapping_mul(0x517c_c1b7)
                ^ (query_count as u64),
            height,
            width,
        );
        let log_n = log2_strict_usize(height);
        let omega = Goldilocks::two_adic_generator(log_n);
        let dev_trace = dft.upload_trace(&trace);
        if use_ext3 {
            let ext_degree = 3usize;
            let ext_w = Goldilocks::ZERO;
            let mut pt_rng = SmallRng::seed_from_u64(0xdead_beef_cafe ^ (height as u64));
            let points: Vec<ExtVal3> = (0..query_count)
                .map(|_| {
                    ExtVal3::from_basis_coefficients_slice(&[
                        Goldilocks::from_u64(pt_rng.random::<u64>() % Goldilocks::ORDER_U64),
                        Goldilocks::from_u64(pt_rng.random::<u64>() % Goldilocks::ORDER_U64),
                        Goldilocks::from_u64(pt_rng.random::<u64>() % Goldilocks::ORDER_U64),
                    ])
                    .unwrap()
                })
                .collect();
            let mut points_flat = Vec::with_capacity(query_count * ext_degree);
            for &p in &points {
                let (buf, d) = pcs::ext_to_goldilocks::<Goldilocks, ExtVal3>(p, ext_degree);
                points_flat.extend_from_slice(&buf[..d]);
            }
            // Exact CPU reference on a subset of columns (first 4 and last 4)
            // when the matrix is huge, or all columns when small.
            let check_cols: Vec<usize> = if height * width <= (1 << 17) {
                (0..width).collect()
            } else {
                let mut cols: Vec<usize> = (0..width.min(4)).collect();
                for c in width.saturating_sub(4)..width {
                    if !cols.contains(&c) {
                        cols.push(c);
                    }
                }
                cols
            };
            let mut expected = vec![vec![ExtVal3::ZERO; check_cols.len()]; query_count];
            let mut omegas = Vec::with_capacity(height);
            let mut w = Goldilocks::ONE;
            for _ in 0..height {
                omegas.push(w);
                w *= omega;
            }
            for (q, &pt) in points.iter().enumerate() {
                let denoms: Vec<ExtVal3> = omegas.iter().map(|&oj| pt - ExtVal3::from(oj)).collect();
                let invs = p3_field::batch_multiplicative_inverse(&denoms);
                for (j, (&oj, inv_d)) in omegas.iter().zip(invs).enumerate() {
                    let wt = inv_d * oj;
                    let row = &trace.values[j * width..(j + 1) * width];
                    for (ci, &c) in check_cols.iter().enumerate() {
                        expected[q][ci] += wt * row[c];
                    }
                }
            }
            for (label, resident) in [("held", Some(&dev_trace)), ("unheld", None)] {
                let raw = barycentric_ext_sums(
                    device,
                    ext_degree,
                    ext_w,
                    resident,
                    resident.is_none().then_some(&trace),
                    &points_flat,
                );
                for q in 0..query_count {
                    for (ci, &c) in check_cols.iter().enumerate() {
                        let base = (q * width + c) * ext_degree;
                        let got = pcs::ext_from_goldilocks::<Goldilocks, ExtVal3>(
                            &raw[base..base + ext_degree],
                        );
                        assert_eq!(
                            got, expected[q][ci],
                            "Ext3 {label} mismatch at h={height} w={width} q={q}/{query_count} col={c}"
                        );
                    }
                }
            }
        } else {
            let ext_degree = 2usize;
            let ext_w = Goldilocks::from_u64(7);
            let points: Vec<ExtVal2> = (0..query_count)
                .map(|q| {
                    ExtVal2::from_basis_coefficients_slice(&[
                        Goldilocks::from_u64(17 + 13 * q as u64),
                        Goldilocks::from_u64(29 + 19 * q as u64),
                    ])
                    .unwrap()
                })
                .collect();
            let mut points_flat = Vec::with_capacity(query_count * ext_degree);
            for &p in &points {
                let (buf, d) = pcs::ext_to_goldilocks::<Goldilocks, ExtVal2>(p, ext_degree);
                points_flat.extend_from_slice(&buf[..d]);
            }
            let check_cols: Vec<usize> = if height * width <= (1 << 17) {
                (0..width).collect()
            } else {
                (0..width.min(4)).collect()
            };
            let mut expected = vec![vec![ExtVal2::ZERO; check_cols.len()]; query_count];
            let mut omegas = Vec::with_capacity(height);
            let mut w = Goldilocks::ONE;
            for _ in 0..height {
                omegas.push(w);
                w *= omega;
            }
            for (q, &pt) in points.iter().enumerate() {
                let denoms: Vec<ExtVal2> = omegas.iter().map(|&oj| pt - ExtVal2::from(oj)).collect();
                let invs = p3_field::batch_multiplicative_inverse(&denoms);
                for (j, (&oj, inv_d)) in omegas.iter().zip(invs).enumerate() {
                    let wt = inv_d * oj;
                    let row = &trace.values[j * width..(j + 1) * width];
                    for (ci, &c) in check_cols.iter().enumerate() {
                        expected[q][ci] += wt * row[c];
                    }
                }
            }
            for (label, resident) in [("held", Some(&dev_trace)), ("unheld", None)] {
                let raw = barycentric_ext_sums(
                    device,
                    ext_degree,
                    ext_w,
                    resident,
                    resident.is_none().then_some(&trace),
                    &points_flat,
                );
                for q in 0..query_count {
                    for (ci, &c) in check_cols.iter().enumerate() {
                        let base = (q * width + c) * ext_degree;
                        let got = pcs::ext_from_goldilocks::<Goldilocks, ExtVal2>(
                            &raw[base..base + ext_degree],
                        );
                        assert_eq!(
                            got, expected[q][ci],
                            "Ext2 {label} mismatch at h={height} w={width} q={q}/{query_count} col={c}"
                        );
                    }
                }
            }
        }
    };

    for use_ext3 in [true, false] {
        for height in [1, 2, 4, 8, 16, 32, 64, 4096] {
            for width in [1, 7, 64] {
                for query_count in [1, 2, 3, 4] {
                    check_ext(height, width, query_count, use_ext3);
                }
            }
        }
    }
    // Multi-chunk double-buffered and multi-chunk resident cases:
    // - 2^20 * 128 * 8 = 1 GiB (4 chunks unheld, 1 chunk held)
    // - 2^22 * 8 * 8 = 256 MiB, 2^22 * 3 * 24 = 288 MiB > 256 MiB (2 chunks even when held!)
    // - 2^23 * 4 * 8 = 256 MiB, 2^23 * 3 * 24 = 576 MiB > 256 MiB (4 chunks even when held!)
    check_ext(1 << 20, 128, 3, true);
    check_ext(1 << 18, 512, 3, true);
    check_ext(1 << 16, 2382, 3, true);
    check_ext(1 << 22, 8, 3, true);
}

#[test]
fn cuda_recompute_back_to_back_multichunk_async_streams_exact() {
    use crate::cuda::{CombineTerm, barycentric_ext_sums, barycentric_sums, fri_combine_traces};

    let device = configured_device();
    // 2^19 * 128 * 8 = 512 MiB > 256 MiB chunk cap -> 2+ chunks with double-buffered copy_stream.
    let height = 1usize << 19;
    let width = 128usize;
    let trace_a = random_matrix(0x9a01, height, width);
    let trace_b = random_matrix(0x9a02, height, width);

    let ext_degree = 3usize;
    let ext_w = Goldilocks::from_u64(3);
    let mut state = 0x51a7_9b11_cafe_1234u64;
    let mut next_u64 = || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        state
    };
    let ext_points: Vec<Goldilocks> = (0..3 * ext_degree)
        .map(|_| Goldilocks::from_u64(next_u64()))
        .collect();
    let base_points: Vec<Goldilocks> = (0u64..16)
        .map(|i| {
            Goldilocks::GENERATOR
                * Goldilocks::two_adic_generator(log2_strict_usize(height) + 2)
                    .exp_u64(i * 17 + 3)
        })
        .collect();

    // Baseline via resident device handles (zero copy_stream).
    let dft = CudaDft::without_auxiliary_devices(device);
    let dev_a = dft.upload_trace(&trace_a);
    let dev_b = dft.upload_trace(&trace_b);
    let expected_ext_a =
        barycentric_ext_sums(device, ext_degree, ext_w, Some(&dev_a), None, &ext_points);
    let expected_ext_b =
        barycentric_ext_sums(device, ext_degree, ext_w, Some(&dev_b), None, &ext_points);
    let expected_base_a = barycentric_sums(device, Some(&dev_a), None, &base_points);
    let expected_base_b = barycentric_sums(device, Some(&dev_b), None, &base_points);

    let weights: Vec<Goldilocks> = (0..width * ext_degree)
        .map(|_| Goldilocks::from_u64(next_u64()))
        .collect();
    let offset_a: Vec<Goldilocks> = (0..ext_degree)
        .map(|_| Goldilocks::from_u64(next_u64()))
        .collect();
    let y_a: Vec<Goldilocks> = (0..ext_degree)
        .map(|_| Goldilocks::from_u64(next_u64()))
        .collect();
    let offset_b: Vec<Goldilocks> = (0..ext_degree)
        .map(|_| Goldilocks::from_u64(next_u64()))
        .collect();
    let y_b: Vec<Goldilocks> = (0..ext_degree)
        .map(|_| Goldilocks::from_u64(next_u64()))
        .collect();
    let expected_combine = fri_combine_traces(
        device,
        ext_degree,
        ext_w,
        &[
            (
                Some(&dev_a),
                None,
                vec![CombineTerm {
                    slot: 0,
                    offset: &offset_a,
                    y: &y_a,
                }],
            ),
            (
                Some(&dev_b),
                None,
                vec![CombineTerm {
                    slot: 0,
                    offset: &offset_b,
                    y: &y_b,
                }],
            ),
        ],
        &weights,
        1,
    );
    drop(dev_a);
    drop(dev_b);

    // Back-to-back unheld calls exercise stream-ordered pool reuse across copy_stream.
    for iter in 0..8 {
        let (trace, exp_ext, exp_base) = if iter % 2 == 0 {
            (&trace_a, &expected_ext_a, &expected_base_a)
        } else {
            (&trace_b, &expected_ext_b, &expected_base_b)
        };
        let got_ext =
            barycentric_ext_sums(device, ext_degree, ext_w, None, Some(trace), &ext_points);
        assert_eq!(got_ext, *exp_ext, "unheld barycentric_ext_sums iter={iter}");
        let got_base = barycentric_sums(device, None, Some(trace), &base_points);
        assert_eq!(got_base, *exp_base, "unheld barycentric_sums iter={iter}");
    }
    for iter in 0..4 {
        let got_combine = fri_combine_traces(
            device,
            ext_degree,
            ext_w,
            &[
                (
                    None,
                    Some(&trace_a),
                    vec![CombineTerm {
                        slot: 0,
                        offset: &offset_a,
                        y: &y_a,
                    }],
                ),
                (
                    None,
                    Some(&trace_b),
                    vec![CombineTerm {
                        slot: 0,
                        offset: &offset_b,
                        y: &y_b,
                    }],
                ),
            ],
            &weights,
            1,
        );
        assert_eq!(
            got_combine, expected_combine,
            "unheld fri_combine_traces iter={iter}"
        );
    }
}

#[test]
fn cuda_recompute_rows_from_trace_handles_subgroup_hits() {
    let device = configured_device();
    let dft = CudaDft::without_auxiliary_devices(device);
    let log_blowup = 2usize;
    for height in [1usize, 16, 4096] {
        let width = 12usize;
        let log_lde = log2_strict_usize(height) + log_blowup;
        let omega_lde = Goldilocks::two_adic_generator(log_lde);
        let trace = Arc::new(random_matrix(0x8b00 + height as u64, height, width));
        // Shifts of the form ω_N^{-k} (as used by quotient chunks) land 1/2^log_blowup
        // of committed LDE rows directly on the trace subgroup H (vanishing == 0).
        for shift in [
            Goldilocks::ONE,
            omega_lde.inverse(),
            omega_lde.exp_u64(3).inverse(),
        ] {
            let expected = stored_lde(&trace, log_blowup, shift);
            let source = RecomputeLde::new(dft.clone(), Arc::clone(&trace), shift, log_blowup);
            let lde_height = height << log_blowup;
            let indices: Vec<usize> = (0..lde_height.min(128))
                .map(|i| (i * 13 + 5) % lde_height)
                .collect();
            // Exercise both unheld and held-raw fast paths.
            for held in [false, true] {
                let _hold = held
                    .then(|| source.hold_raw_device_trace(usize::MAX))
                    .flatten();
                let fast = source
                    .rows_from_trace(&indices)
                    .expect("shifted trace with subgroup hits must use rows_from_trace");
                assert_eq!(fast.len(), indices.len());
                for (&idx, row) in indices.iter().zip(&fast) {
                    let expected_row = &expected.values[idx * width..(idx + 1) * width];
                    assert_eq!(
                        row.as_slice(),
                        expected_row,
                        "subgroup-hit row mismatch h={height} shift={shift:?} idx={idx} held={held}"
                    );
                }
            }
        }
    }
}

#[test]
fn cuda_recompute_device_digests_match_host_merkle_tree() {
    use crate::cuda::CudaMixedMerkleTree;
    use crate::cuda::recompute::{
        hash_header_only_height_group, hash_header_only_height_group_device, hash_height_group,
        hash_height_group_device,
    };
    use crate::p3_adapter::domain_blake3::Blake3Domain;
    use crate::witness::TraceSource;

    let _lock = ntt_cap_lock();
    let device = configured_device();
    let dft = CudaDft::without_auxiliary_devices(device);
    let log_blowup = 2usize;

    let t_big = Arc::new(random_matrix(0xaa01, 512, 7));
    let t_big_2 = Arc::new(random_matrix(0xaa02, 512, 5));
    let t_mid = Arc::new(random_matrix(0xaa03, 128, 9));
    let t_small = Arc::new(random_matrix(0xaa04, 16, 4));

    let s_big = RecomputeLde::new(dft.clone(), Arc::clone(&t_big), Goldilocks::GENERATOR, log_blowup);
    let s_big_2 = RecomputeLde::new(
        dft.clone(),
        Arc::clone(&t_big_2),
        Goldilocks::GENERATOR,
        log_blowup,
    );
    let s_mid = RecomputeLde::new(dft.clone(), Arc::clone(&t_mid), Goldilocks::GENERATOR, log_blowup);
    let s_small = RecomputeLde::new(
        dft.clone(),
        Arc::clone(&t_small),
        Goldilocks::GENERATOR,
        log_blowup,
    );

    // Exercise both single-block and multi-block (ntt cap = 10 -> 1024 < 2048) hashing.
    for ntt_cap in [None, Some(10usize)] {
        let _cap = ntt_cap.map(crate::cuda::recompute::cap_max_ntt_log);
        for (domain, domain_v6) in [
            (Blake3Domain::Plain, false),
            (Blake3Domain::MerkleLeaf, true),
        ] {
            let host_big = hash_height_group(&[&s_big, &s_big_2], domain);
            let host_mid = hash_height_group(&[&s_mid], domain);
            let host_small = hash_height_group(&[&s_small], domain);

            let dev_big = hash_height_group_device(&[&s_big, &s_big_2], domain)
                .expect("device height-group hash must succeed");
            let dev_mid = hash_height_group_device(&[&s_mid], domain)
                .expect("device height-group hash must succeed");
            let dev_small = hash_height_group_device(&[&s_small], domain)
                .expect("device height-group hash must succeed");

            assert_eq!(dev_big.to_host(), host_big);
            assert_eq!(dev_mid.to_host(), host_mid);
            assert_eq!(dev_small.to_host(), host_small);

            let header_src_1 = TraceSource::Host((*t_big).clone());
            let header_src_2 = TraceSource::Host((*t_big_2).clone());
            let items = [
                (Goldilocks::GENERATOR, &header_src_1),
                (Goldilocks::GENERATOR, &header_src_2),
            ];
            let host_hdr = hash_header_only_height_group(&dft, &items, log_blowup, domain)
                .expect("header-only host hash");
            let dev_hdr = hash_header_only_height_group_device(&dft, &items, log_blowup, domain)
                .expect("header-only device hash");
            assert_eq!(dev_hdr.to_host(), host_hdr);
            assert_eq!(host_hdr, host_big);

            let dims = [
                Dimensions { width: 7, height: 2048 },
                Dimensions { width: 5, height: 2048 },
                Dimensions { width: 9, height: 512 },
                Dimensions { width: 4, height: 64 },
            ];
            let host_tree = CudaMixedMerkleTree::from_hybrid_with_domain(
                device,
                &[None; 4],
                &[None; 4],
                &dims.map(Some),
                &[
                    (2048, host_big),
                    (512, host_mid),
                    (64, host_small),
                ],
                domain_v6,
            );
            let dev_tree = CudaMixedMerkleTree::from_device_digests(
                device,
                &[(2048, dev_big), (512, dev_mid), (64, dev_small)],
                domain_v6,
            );
            assert_eq!(
                dev_tree.root(),
                host_tree.root(),
                "device-digest Merkle root mismatch domain_v6={domain_v6} cap={ntt_cap:?}"
            );
            for idx in [0usize, 1, 7, 513, 2047] {
                assert_eq!(
                    dev_tree.open_siblings(idx),
                    host_tree.open_siblings(idx),
                    "opening mismatch idx={idx} domain_v6={domain_v6} cap={ntt_cap:?}"
                );
            }
        }
    }
}

#[test]
fn cuda_recompute_stage2_device_traces_matches_stored() {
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
    // Verify both v6 (Ext3) and v5 (Ext2) produce bit-identical proofs when
    // stage-2 stays device-resident as 1× recomputable traces.
    let (inputs_stored, traces_stored) = lookup_circuit(n);
    let config_stored =
        GoldilocksBlake3V6Config::with_device(comm, fri, FriBatching::Tensor, Some(device))
            .without_disk_spill()
            .with_lde_storage(LdeStorage::Stored);
    let (sys_stored, key_stored) = System::new(config_stored, inputs_stored);
    let proof_stored = sys_stored.prove_multiple_claims_streaming(&key_stored, &[], traces_stored);
    sys_stored
        .verify_multiple_claims(&[], &proof_stored)
        .expect("stored v6 verifies");
    let stored_bytes = proof_stored.to_bytes().expect("serialize stored v6");

    crate::cuda::recompute::FORCE_DEVICE_TRACES_RECOMPUTE.with(|f| f.set(true));
    let (inputs_dev, traces_dev) = lookup_circuit(n);
    let config_dev =
        GoldilocksBlake3V6Config::with_device(comm, fri, FriBatching::Tensor, Some(device))
            .without_disk_spill()
            .with_lde_storage(LdeStorage::Recompute);
    let (sys_dev, key_dev) = System::new(config_dev, inputs_dev);
    let proof_dev = sys_dev.prove_multiple_claims_streaming(&key_dev, &[], traces_dev);
    crate::cuda::recompute::FORCE_DEVICE_TRACES_RECOMPUTE.with(|f| f.set(false));
    sys_dev
        .verify_multiple_claims(&[], &proof_dev)
        .expect("device-traces v6 verifies");
    let dev_bytes = proof_dev.to_bytes().expect("serialize device-traces v6");
    assert_eq!(
        dev_bytes, stored_bytes,
        "v6 stage-2 device-traces recompute proof must be byte-identical to stored"
    );

    // Also verify v5 (Ext2).
    let (inputs_v5_stored, traces_v5_stored) = lookup_circuit(n);
    let config_v5_stored = GoldilocksBlake3Config::with_device(comm, fri, Some(device))
        .without_disk_spill()
        .with_lde_storage(LdeStorage::Stored);
    let (sys_v5_stored, key_v5_stored) = System::new(config_v5_stored, inputs_v5_stored);
    let proof_v5_stored =
        sys_v5_stored.prove_multiple_claims_streaming(&key_v5_stored, &[], traces_v5_stored);
    sys_v5_stored
        .verify_multiple_claims(&[], &proof_v5_stored)
        .expect("stored v5 verifies");
    let stored_v5_bytes = proof_v5_stored.to_bytes().expect("serialize stored v5");

    crate::cuda::recompute::FORCE_DEVICE_TRACES_RECOMPUTE.with(|f| f.set(true));
    let (inputs_v5_dev, traces_v5_dev) = lookup_circuit(n);
    let config_v5_dev = GoldilocksBlake3Config::with_device(comm, fri, Some(device))
        .without_disk_spill()
        .with_lde_storage(LdeStorage::Recompute);
    let (sys_v5_dev, key_v5_dev) = System::new(config_v5_dev, inputs_v5_dev);
    let proof_v5_dev = sys_v5_dev.prove_multiple_claims_streaming(&key_v5_dev, &[], traces_v5_dev);
    crate::cuda::recompute::FORCE_DEVICE_TRACES_RECOMPUTE.with(|f| f.set(false));
    sys_v5_dev
        .verify_multiple_claims(&[], &proof_v5_dev)
        .expect("device-traces v5 verifies");
    let dev_v5_bytes = proof_v5_dev.to_bytes().expect("serialize device-traces v5");
    assert_eq!(
        dev_v5_bytes, stored_v5_bytes,
        "v5 stage-2 device-traces recompute proof must be byte-identical to stored"
    );
}

#[test]
fn cuda_recompute_shared_host_matrix_zero_copy() {
    use crate::witness::{TraceGenerator, TraceSource};

    struct SharedMatrixGen(Arc<RowMajorMatrix<Goldilocks>>);

    impl TraceGenerator<Goldilocks> for SharedMatrixGen {
        fn height(&self) -> usize {
            self.0.height()
        }
        fn width(&self) -> usize {
            self.0.width()
        }
        fn write_rows(&self, first: usize, output: &mut [Goldilocks]) {
            let w = self.0.width();
            let start = first * w;
            output.copy_from_slice(&self.0.values[start..start + output.len()]);
        }
        fn write_device_rows(&self, _output: DeviceTraceView<'_>) -> Result<(), String> {
            Err("host-backed".to_string())
        }
        fn shared_host_matrix(&self) -> Option<Arc<RowMajorMatrix<Goldilocks>>> {
            Some(Arc::clone(&self.0))
        }
    }

    let matrix = Arc::new(random_matrix(0xdead_beef, 128, 7));
    let source = TraceSource::Generated(Arc::new(SharedMatrixGen(Arc::clone(&matrix))));
    let materialized = source.materialize_arc();
    assert!(
        Arc::ptr_eq(&materialized, &matrix),
        "materialize_arc must reuse shared_host_matrix without allocating a second copy"
    );
}

#[test]
fn cuda_recompute_block_panel_zero_blowup_in_place_matches_reference() {
    let _lock = ntt_cap_lock();
    let device = configured_device();
    let dft = CudaDft::new(device);
    let trace_height = 512usize;
    let width = 13usize;
    let trace = Arc::new(random_matrix(0x55aa_1234, trace_height, width));

    for log_blowup in [2usize, 4usize] {
        let full_lde = dft
            .coset_lde_batch_resident(&trace, log_blowup, Goldilocks::GENERATOR)
            .to_row_major_matrix();
        let source = RecomputeLde::new(
            dft.clone(),
            Arc::clone(&trace),
            Goldilocks::GENERATOR,
            log_blowup,
        );

        // Full-width `added_bits == 0` runs in place on one 1× buffer, so the
        // device-byte budget must not charge an extra copy of the trace.
        let one_x_bytes = trace_height * width * size_of::<Goldilocks>();
        let panel_bytes = source.panel_device_bytes(width, 0);
        let plan = dft.lde_plan(trace_height, width, 0, Goldilocks::GENERATOR);
        let expected_upper = one_x_bytes
            + plan.scratch_bytes()
            + plan.constant_bytes()
            + minimum_free_bytes()
            + (128 << 20);
        assert_eq!(
            panel_bytes, expected_upper,
            "full-width added_bits=0 panel_device_bytes must charge 1x output without duplicate trace"
        );

        let blocks = 1usize << log_blowup;
        for block in 0..blocks {
            let full_panel = source.block_panel(0, block, 0..width).to_row_major_matrix();
            let row_start = block * trace_height;
            assert_eq!(
                full_panel.values,
                full_lde.values[row_start * width..(row_start + trace_height) * width],
                "full-width added_bits=0 in-place block mismatch (lb={log_blowup}, block={block})"
            );

            let sub = source.block_panel(0, block, 3..10).to_row_major_matrix();
            for r in 0..trace_height {
                let expected_row = &full_lde.values[(row_start + r) * width + 3..(row_start + r) * width + 10];
                let got_row = &sub.values[r * 7..(r + 1) * 7];
                assert_eq!(
                    got_row, expected_row,
                    "partial-width added_bits=0 in-place block mismatch (lb={log_blowup}, block={block}, row={r})"
                );
            }
        }
    }
}

#[test]
fn cuda_recompute_header_only_in_place_matches_host() {
    use crate::cuda::recompute::{
        FORCE_HEADER_ONLY_IN_PLACE, hash_header_only_height_group_device, hash_height_group,
    };
    use crate::p3_adapter::domain_blake3::Blake3Domain;
    use crate::witness::TraceSource;

    let _lock = ntt_cap_lock();
    let device = configured_device();
    let dft = CudaDft::new(device);
    let t1 = Arc::new(random_matrix(0x1357_9bdf, 512, 9));
    let t2 = Arc::new(random_matrix(0x2468_ace0, 512, 5));

    for log_blowup in [2usize, 4usize] {
        let s1 = RecomputeLde::new(dft.clone(), Arc::clone(&t1), Goldilocks::GENERATOR, log_blowup);
        let s2 = RecomputeLde::new(dft.clone(), Arc::clone(&t2), Goldilocks::GENERATOR, log_blowup);
        let src1 = TraceSource::Host((*t1).clone());
        let src2 = TraceSource::Host((*t2).clone());
        let items = [
            (Goldilocks::GENERATOR, &src1),
            (Goldilocks::GENERATOR, &src2),
        ];

        for domain in [Blake3Domain::Plain, Blake3Domain::MerkleLeaf] {
            let expected = hash_height_group(&[&s1, &s2], domain);
            FORCE_HEADER_ONLY_IN_PLACE.with(|f| f.set(true));
            let in_place = hash_header_only_height_group_device(&dft, &items, log_blowup, domain);
            FORCE_HEADER_ONLY_IN_PLACE.with(|f| f.set(false));
            let got = in_place
                .expect("1x in-place header-only device hash must succeed")
                .to_host();
            assert_eq!(
                got, expected,
                "1x in-place header-only digests mismatch (lb={log_blowup}, domain={domain:?})"
            );
        }
    }
}

#[test]
fn cuda_recompute_barycentric_rows_and_device_demotion_match_lde() {
    use crate::cuda::barycentric_sums;

    let _lock = ntt_cap_lock();
    let device = configured_device();
    let dft = CudaDft::new(device);
    let height = 1024usize;
    let log_blowup = 2usize;
    let t1 = Arc::new(random_matrix(0xabc1_2345, height, 11));
    let t2 = Arc::new(random_matrix(0xdef6_7890, height, 7));

    let lde1 = dft
        .coset_lde_batch_resident(&t1, log_blowup, Goldilocks::GENERATOR)
        .to_row_major_matrix();
    let lde2 = dft
        .coset_lde_batch_resident(&t2, log_blowup, Goldilocks::GENERATOR)
        .to_row_major_matrix();
    let s1 = RecomputeLde::new(dft.clone(), Arc::clone(&t1), Goldilocks::GENERATOR, log_blowup);

    // Build a device-backed RecomputeLde (DeviceTracesRecompute path) and verify
    // parity before and after demote_device_to_host.
    let dev2 = dft.upload_trace(&t2);
    let s2 = RecomputeLde::from_device_trace(dft.clone(), dev2, Goldilocks::GENERATOR, log_blowup);
    assert!(s2.is_device_backed());

    // 37 queries cross BARYCENTRIC_QUERY_GROUP=8 boundaries (8*4+5) and
    // height=1024 crosses BARYCENTRIC_SEGMENT=16 segments.
    let indices: Vec<usize> = (0..37).map(|i| (i * 97 + 13) % (height << log_blowup)).collect();
    let dev1 = dft.upload_trace(&t1);
    let pts: Vec<Goldilocks> = indices
        .iter()
        .map(|&idx| {
            let log_h = p3_util::log2_strict_usize(height << log_blowup);
            Goldilocks::GENERATOR
                * Goldilocks::two_adic_generator(log_h)
                    .exp_u64(p3_util::reverse_bits_len(idx, log_h) as u64)
        })
        .collect();
    let sums_dev = barycentric_sums(device, Some(&dev1), None, &pts);
    let sums_host = barycentric_sums(device, None, Some(&t1), &pts);
    assert_eq!(sums_dev, sums_host);

    let rows1 = s1.rows(&indices);
    let rows2_dev = s2.rows(&indices);
    assert!(s2.demote_device_to_host());
    assert!(!s2.is_device_backed());
    assert!(!s2.demote_device_to_host());
    // Use a fresh query index after demotion so recent_rows cache does not mask it.
    let extra_idx = 31usize;
    let extra_row = s2.rows(&[extra_idx]);
    assert_eq!(
        extra_row[0].as_slice(),
        &lde2.values[extra_idx * 7..(extra_idx + 1) * 7],
        "post-demotion row mismatch on s2"
    );
    for (&idx, (r1, r2)) in indices.iter().zip(rows1.iter().zip(&rows2_dev)) {
        assert_eq!(
            r1.as_slice(),
            &lde1.values[idx * 11..(idx + 1) * 11],
            "barycentric row mismatch on s1 idx={idx}"
        );
        assert_eq!(
            r2.as_slice(),
            &lde2.values[idx * 7..(idx + 1) * 7],
            "device-backed row mismatch on s2 idx={idx}"
        );
    }
}

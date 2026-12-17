use super::*;
use crate::config::ProofConfig;
use crate::cuda::witness::commit_with;
use crate::types::{CommitmentParameters, FriParameters, GoldilocksBlake3Config};
use crate::witness::{TraceGenerator, TraceSource};
use p3_field::coset::TwoAdicMultiplicativeCoset;

/// Device memory owned by a test, freed on drop.
fn device_allocation(bytes: usize) -> CudaLde {
    let width = 2;
    let height = (bytes / (8 * width)).next_power_of_two();
    let device = configured_device();
    let mut handle = core::ptr::null_mut();
    // SAFETY: the out-pointer is valid for writing; success transfers the
    // allocation to the returned handle.
    let status = unsafe { multi_stark_cuda_zero_lde_create(device, &mut handle, height, width) };
    check_cuda(status, "test device allocation");
    CudaLde::from_raw(
        device,
        NonNull::new(handle).expect("null test allocation"),
        height,
        width,
    )
}

/// Device state several generated sources share, released on request and
/// allocated again by the next tile, as a population record is.
pub(super) struct SharedState {
    bytes: usize,
    resident: std::sync::Mutex<Option<CudaLde>>,
    releases: std::sync::atomic::AtomicUsize,
    restores: std::sync::atomic::AtomicUsize,
}

impl SharedState {
    fn new(bytes: usize) -> Arc<Self> {
        Arc::new(Self {
            bytes,
            resident: std::sync::Mutex::new(None),
            releases: std::sync::atomic::AtomicUsize::new(0),
            restores: std::sync::atomic::AtomicUsize::new(0),
        })
    }
}

/// A generated source serving the rows of a host matrix. Each tile write
/// allocates the workspace it declares, and the shared state if released.
pub(super) struct HostRows {
    matrix: RowMajorMatrix<Goldilocks>,
    state: Option<Arc<SharedState>>,
}

const WRITER_WORKSPACE: usize = 1 << 20;

impl HostRows {
    pub(super) fn new(matrix: RowMajorMatrix<Goldilocks>, state: Option<Arc<SharedState>>) -> Self {
        Self { matrix, state }
    }

    fn runs(
        &self,
        first: usize,
        rows: usize,
        mut copy: impl FnMut(usize, &[Goldilocks]) -> Result<(), String>,
    ) -> Result<(), String> {
        let (width, height) = (self.matrix.width(), self.matrix.height());
        let mut done = 0;
        while done < rows {
            let row = (first + done) % height;
            let run = (height - row).min(rows - done);
            copy(
                done * width,
                &self.matrix.values[row * width..(row + run) * width],
            )?;
            done += run;
        }
        Ok(())
    }
}

impl TraceGenerator<Goldilocks> for HostRows {
    fn height(&self) -> usize {
        self.matrix.height()
    }

    fn width(&self) -> usize {
        self.matrix.width()
    }

    fn write_rows(&self, first: usize, output: &mut [Goldilocks]) {
        self.runs(
            first,
            output.len() / self.matrix.width(),
            |offset, values| {
                output[offset..offset + values.len()].copy_from_slice(values);
                Ok(())
            },
        )
        .unwrap();
    }

    fn device_workspace_bytes(&self) -> usize {
        WRITER_WORKSPACE
    }

    fn device_state_bytes(&self) -> usize {
        self.state.as_ref().map_or(0, |state| state.bytes)
    }

    fn device_state_resident(&self) -> bool {
        self.state
            .as_ref()
            .is_none_or(|state| state.resident.lock().unwrap().is_some())
    }

    fn release_device(&self, _device_id: i32) {
        if let Some(state) = &self.state
            && state.resident.lock().unwrap().take().is_some()
        {
            state
                .releases
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    }

    fn write_device_rows(&self, view: DeviceTraceView<'_>) -> Result<(), String> {
        if let Some(state) = &self.state {
            let mut resident = state.resident.lock().unwrap();
            if resident.is_none() {
                *resident = Some(device_allocation(state.bytes));
                state
                    .restores
                    .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
        }
        let _workspace = device_allocation(WRITER_WORKSPACE);
        self.runs(view.first_row(), view.rows(), |offset, values| {
            // SAFETY: the tile holds `rows * width` words from `as_mut_ptr`,
            // and `offset + values.len()` stays within it.
            let status = unsafe {
                multi_stark_cuda_copy_to_device(
                    view.device_id(),
                    view.as_mut_ptr().add(offset),
                    values.as_ptr().cast(),
                    values.len(),
                )
            };
            if status == 0 {
                Ok(())
            } else {
                Err(format!("tile upload failed with CUDA status {status}"))
            }
        })
    }
}

#[test]
#[ignore = "requires a CUDA GPU; commits generated and host sources through both prepared constructions"]
fn generated_sources_commit_like_host_matrices() {
    let config = GoldilocksBlake3Config::with_device(
        CommitmentParameters {
            log_blowup: 1,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 8,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        },
        Some(configured_device()),
    );
    let pcs: &crate::types::InnerPcs = config.pcs();
    // Without an override the batch fits resident on any CUDA device.
    // Heights repeat so that height groups mix both kinds of source. The
    // 2^20 x 10 matrix puts the batch over the concurrent-construction
    // threshold, and the 4100-column group is hashed on the host.
    let shapes = [
        (1 << 4, 3),
        (1 << 10, 7),
        (1 << 10, 2),
        (1 << 6, 4100),
        (1 << 16, 5),
        (1 << 20, 10),
        (1 << 12, 1),
    ];
    let matrices: Vec<_> = shapes
        .iter()
        .enumerate()
        .map(|(seed, &(height, width))| {
            RowMajorMatrix::new(
                (0..height * width)
                    .map(|index| Goldilocks::from_u64((index as u64 * 0x9e37_79b9) ^ seed as u64))
                    .collect(),
                width,
            )
        })
        .collect();
    const STATE: usize = 8 << 20;
    let state = SharedState::new(STATE);
    let evaluations = |generated: &dyn Fn(usize) -> bool| {
        matrices
            .iter()
            .enumerate()
            .map(|(index, matrix)| {
                let domain = TwoAdicMultiplicativeCoset::new(
                    Goldilocks::ONE,
                    log2_strict_usize(matrix.height()),
                )
                .unwrap();
                let source = if generated(index) {
                    TraceSource::Generated(Arc::new(HostRows::new(
                        matrix.clone(),
                        Some(Arc::clone(&state)),
                    )))
                } else {
                    TraceSource::Host(matrix.clone())
                };
                (domain, source)
            })
            .collect::<Vec<_>>()
    };
    let (expected, _) = commit_with::<crate::types::ExtVal, crate::types::Challenger>(
        pcs,
        evaluations(&|_| false),
        None,
    );
    let patterns: [&dyn Fn(usize) -> bool; 3] =
        [&|index| index % 2 == 0, &|index| index % 2 == 1, &|_| true];
    for keep_traces in [None, Some(true), Some(false)] {
        for generated in patterns {
            let (commitment, data) = commit_with::<crate::types::ExtVal, crate::types::Challenger>(
                pcs,
                evaluations(generated),
                keep_traces,
            );
            assert_eq!(commitment, expected, "keep_traces={keep_traces:?}");
            for (index, &(height, width)) in shapes.iter().enumerate() {
                let host_hashed = width * size_of::<Goldilocks>() > mmcs::MAX_DEVICE_LEAF_ROW_BYTES;
                let Some(lde) = data.resident(index) else {
                    assert!(
                        host_hashed,
                        "matrix {index} of height {height} left the device"
                    );
                    continue;
                };
                assert_eq!(
                    lde.has_device_trace(),
                    keep_traces != Some(false),
                    "matrix {index}: device trace residency"
                );
                // A released trace regenerates through its generator, which
                // only needs its workspace while the shared state stays
                // resident on the device.
                let regeneration = if keep_traces == Some(false) && generated(index) {
                    WRITER_WORKSPACE
                } else {
                    0
                };
                assert_eq!(data.regeneration_bytes(index), regeneration);
            }
            // Releasing the shared state makes regeneration account for
            // restoring it again (and makes the next generated commitment
            // restore it).
            data.resident(0)
                .into_iter()
                .chain(data.resident(1))
                .for_each(CudaLde::release_generator_device);
            for (index, _) in shapes.iter().enumerate() {
                if data.resident(index).is_none() {
                    continue;
                }
                let regeneration = if keep_traces == Some(false) && generated(index) {
                    STATE + WRITER_WORKSPACE
                } else {
                    0
                };
                assert_eq!(data.regeneration_bytes(index), regeneration);
            }
        }
    }
    assert!(state.releases.load(std::sync::atomic::Ordering::Relaxed) > 0);
}

/// A batch whose lookups run short of device memory releases the generators'
/// shared state during lookup admission. Lookups that then regenerate a
/// trace must admit restoring that state, or fall back to the host, rather
/// than fail to allocate it; the proof must equal host population's.
#[test]
#[ignore = "requires exclusive access to a CUDA device: fills most of its memory"]
fn generated_traces_prove_identically_under_lookup_pressure() {
    use crate::expr::Expr;
    use crate::lookup::Lookup;
    use crate::system::{CircuitInputs, System, SystemWitness};
    use crate::witness::PreparedWitness;
    let config = GoldilocksBlake3Config::with_device(
        CommitmentParameters {
            log_blowup: 1,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 8,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        },
        Some(configured_device()),
    );
    let inputs = [false, true].map(|pull| {
        let args = vec![Expr::main(0), Expr::main_next(1)];
        CircuitInputs {
            main_width: 2,
            lookups: vec![if pull {
                Lookup::pull(Expr::constant(Goldilocks::ONE), args)
            } else {
                Lookup::push(Expr::constant(Goldilocks::ONE), args)
            }],
            ..Default::default()
        }
    });
    let (system, key) = System::new(config, inputs);
    let height: usize = 1 << 20;
    let trace = RowMajorMatrix::new(
        (0..2 * height)
            .map(|index| Goldilocks::from_u64(index as u64 * 0x9e37_79b9))
            .collect(),
        2,
    );
    let traces = vec![trace.clone(), trace];
    let no_claims: &[&[Goldilocks]] = &[];
    let host = SystemWitness::from_stage_1(traces.clone(), &system);
    let lookups = host.lookups.clone();
    let expected = system.prove_multiple_claims(&key, no_claims, host);

    let (_, total) = device_memory_info(configured_device());
    let state = SharedState::new(total / 32);
    let witness = PreparedWitness {
        traces: traces
            .into_iter()
            .map(|trace| {
                TraceSource::Generated(Arc::new(HostRows::new(trace, Some(Arc::clone(&state)))))
            })
            .collect(),
        lookups,
    };
    let stage_1 = system.prove_stage_1(witness);
    // Without their device traces the graph lookups regenerate rows, which
    // restores the shared state once lookup admission has released it.
    for index in 0..2 {
        let lde = stage_1.stage_1_trace_data.resident(index).unwrap();
        // SAFETY: commitment is complete and nothing reads the trace until
        // the lookups regenerate it.
        unsafe { lde.release_trace() };
    }
    // Leave less free than one lookup job's output and temporaries, so that
    // admission releases the state and restoring it could not fit.
    let (free, _) = device_memory_info(configured_device());
    let mut ballast = Vec::new();
    let mut remaining = free.saturating_sub(total / 4096);
    while remaining >= 1 << 20 {
        let chunk = (remaining / 2 + 1).next_power_of_two() / 2;
        let chunk = chunk.min(1 << 30);
        ballast.push(device_allocation(chunk));
        remaining -= chunk;
    }
    let proof = system.prove_committed(&key, no_claims, stage_1);
    drop(ballast);
    assert!(state.releases.load(std::sync::atomic::Ordering::Relaxed) > 0);
    system.verify_multiple_claims(no_claims, &proof).unwrap();
    assert_eq!(
        bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap(),
        bincode::serde::encode_to_vec(&expected, bincode::config::standard()).unwrap()
    );
}

/// Regression test for the heavy-shard lookup double-count and mid-shard
/// shared-generator eviction loop:
/// 1. With a large resident shared generator and 1× device traces already
///    released, `regeneration_bytes` must not double-count resident state,
///    so lookup admission admits cleanly with zero generator releases/re-uploads
///    even when `free < target + state_bytes`.
/// 2. Under real pass-1 `"lookup"` pressure (`allow_generator_release = false`),
///    unprotected LDEs spill without evicting the shared generator.
/// 3. Post-lookup admission (`"quotient"`) still reclaims the dead generator
///    cache cleanly — even while `protected_index` keeps its LDE resident.
#[test]
#[ignore = "requires exclusive access to a CUDA device: fills most of its memory"]
fn generated_traces_avoid_mid_shard_thrash_and_release_post_lookup() {
    use crate::cuda::mmcs::CudaCommitMmcs;
    use crate::expr::Expr;
    use crate::lookup::Lookup;
    use crate::system::{CircuitInputs, System, SystemWitness};
    use crate::witness::PreparedWitness;
    use std::sync::atomic::Ordering;

    let device = configured_device();
    let config = GoldilocksBlake3Config::with_device(
        CommitmentParameters {
            log_blowup: 1,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 8,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        },
        Some(device),
    );
    let inputs = [false, true].map(|pull| {
        let args = vec![Expr::main(0), Expr::main_next(1)];
        CircuitInputs {
            main_width: 2,
            lookups: vec![if pull {
                Lookup::pull(Expr::constant(Goldilocks::ONE), args)
            } else {
                Lookup::push(Expr::constant(Goldilocks::ONE), args)
            }],
            ..Default::default()
        }
    });
    let (system, key) = System::new(config, inputs);
    let height: usize = 1 << 20;
    let trace = RowMajorMatrix::new(
        (0..2 * height)
            .map(|index| Goldilocks::from_u64(index as u64 * 0x9e37_79b9))
            .collect(),
        2,
    );
    let traces = vec![trace.clone(), trace];
    let no_claims: &[&[Goldilocks]] = &[];
    let host = SystemWitness::from_stage_1(traces.clone(), &system);
    let lookups = host.lookups.clone();
    let expected = system.prove_multiple_claims(&key, no_claims, host);

    let (_, total) = device_memory_info(device);
    let state_bytes = (total / 16).next_power_of_two();

    // Part 1: Resident shared generator in the double-count danger zone
    // (`target < free < target + state_bytes`) must prove with 0 releases and
    // 1 total upload (stage-1 only), producing a byte-identical proof.
    let state = SharedState::new(state_bytes);
    let witness = PreparedWitness {
        traces: traces
            .iter()
            .map(|trace| {
                TraceSource::Generated(Arc::new(HostRows::new(
                    trace.clone(),
                    Some(Arc::clone(&state)),
                )))
            })
            .collect(),
        lookups: lookups.clone(),
    };
    let stage_1 = system.prove_stage_1(witness);
    assert_eq!(state.restores.load(Ordering::Relaxed), 1);
    assert_eq!(state.releases.load(Ordering::Relaxed), 0);
    for index in 0..2 {
        let lde = stage_1.stage_1_trace_data.resident(index).unwrap();
        // SAFETY: commitment is complete and nothing reads the trace until
        // the lookups regenerate it.
        unsafe { lde.release_trace() };
        assert_eq!(
            stage_1.stage_1_trace_data.regeneration_bytes(index),
            WRITER_WORKSPACE,
            "resident shared state must not be double-counted for circuit {index}"
        );
    }
    let target_free = (total / 64).saturating_add(state_bytes / 2);
    let mut ballast = Vec::new();
    loop {
        let free = device_memory_info(device).0;
        let remaining = free.saturating_sub(target_free);
        if remaining < 4 << 20 {
            break;
        }
        let chunk = (remaining / 2 + 1).next_power_of_two().min(1 << 30);
        ballast.push(device_allocation(chunk));
    }
    let free_before_prove = device_memory_info(device).0;
    assert!(
        free_before_prove < (total / 64).saturating_add(state_bytes),
        "ballast must place free memory ({free_before_prove}) below the double-counted threshold"
    );
    let proof = system.prove_committed(&key, no_claims, stage_1);
    drop(ballast);
    assert_eq!(
        state.releases.load(Ordering::Relaxed),
        0,
        "lookup admission must not evict resident shared generator when actual job fits"
    );
    assert_eq!(
        state.restores.load(Ordering::Relaxed),
        1,
        "shared generator must not be re-uploaded during lookup"
    );
    system.verify_multiple_claims(no_claims, &proof).unwrap();
    assert_eq!(
        bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap(),
        bincode::serde::encode_to_vec(&expected, bincode::config::standard()).unwrap()
    );

    // Part 2: Under real pass-1 lookup pressure, `allow_generator_release = false`
    // spills unprotected LDEs while keeping the shared generator resident;
    // post-lookup `"quotient"` admission then reclaims the shared generator even
    // when `protected_index` keeps its LDE resident.
    let state2 = SharedState::new(state_bytes);
    let witness2 = PreparedWitness {
        traces: traces
            .into_iter()
            .map(|trace| {
                TraceSource::Generated(Arc::new(HostRows::new(trace, Some(Arc::clone(&state2)))))
            })
            .collect(),
        lookups,
    };
    let stage_1 = system.prove_stage_1(witness2);
    for index in 0..2 {
        let lde = stage_1.stage_1_trace_data.resident(index).unwrap();
        // SAFETY: commitment is complete and no CUDA operation reads the trace.
        unsafe { lde.release_trace() };
    }
    let pcs: &crate::types::InnerPcs = system.config.pcs();
    let free_before_pass1 = device_memory_info(device).0;
    let _ = pcs.mmcs.ensure_device_headroom_with_policy(
        &stage_1.stage_1_trace_data,
        free_before_pass1.saturating_add(16 << 20),
        Some(0),
        false,
        "lookup",
    );
    assert_eq!(
        state2.releases.load(Ordering::Relaxed),
        0,
        "pass-1 lookup eviction must not release the shared generator"
    );
    assert!(stage_1.stage_1_trace_data.resident(0).is_some());
    assert!(stage_1.stage_1_trace_data.resident(1).is_none());
    assert_eq!(
        stage_1.stage_1_trace_data.regeneration_bytes(0),
        WRITER_WORKSPACE
    );

    let free_before_quotient = device_memory_info(device).0;
    let free_after_quotient = pcs.mmcs.ensure_device_headroom(
        &stage_1.stage_1_trace_data,
        free_before_quotient.saturating_add(state_bytes / 2),
        Some(0),
        "quotient",
    );
    assert_eq!(
        state2.releases.load(Ordering::Relaxed),
        1,
        "post-lookup quotient admission must reclaim the shared generator cache"
    );
    assert!(
        stage_1.stage_1_trace_data.resident(0).is_some(),
        "protected LDE values must stay resident while its dead generator cache is reclaimed"
    );
    assert_eq!(
        stage_1.stage_1_trace_data.regeneration_bytes(0),
        state_bytes + WRITER_WORKSPACE
    );
    assert!(
        free_after_quotient > free_before_quotient,
        "reclaiming generator cache must increase free device memory"
    );
}

/// A small generated source whose first tile allocates `bytes` of device
/// memory that commitment admission never charged, as a shard image
/// uploaded by another thread while the commitment runs does. With a
/// reservation, it drops it once that memory is allocated.
struct ConcurrentAllocation {
    rows: HostRows,
    bytes: usize,
    held: std::sync::Mutex<Vec<CudaLde>>,
    reservation: std::sync::Mutex<Option<DeviceMemoryReservation>>,
}

impl TraceGenerator<Goldilocks> for ConcurrentAllocation {
    fn height(&self) -> usize {
        self.rows.height()
    }

    fn width(&self) -> usize {
        self.rows.width()
    }

    fn write_rows(&self, first: usize, output: &mut [Goldilocks]) {
        self.rows.write_rows(first, output);
    }

    fn device_workspace_bytes(&self) -> usize {
        self.rows.device_workspace_bytes()
    }

    fn write_device_rows(&self, view: DeviceTraceView<'_>) -> Result<(), String> {
        let mut held = self.held.lock().unwrap();
        if held.is_empty() {
            let mut remaining = self.bytes;
            while remaining != 0 {
                let chunk = (remaining / 2 + 1).next_power_of_two().min(1 << 30);
                held.push(device_allocation(chunk));
                remaining -= chunk;
            }
            drop(self.reservation.lock().unwrap().take());
        }
        drop(held);
        self.rows.write_device_rows(view)
    }
}

/// Fills the device until the stage-one commitment of `hosts` beside a tiny
/// generated source fits resident with `slack` bytes to spare, then commits
/// while that source allocates `external` bytes admission did not see.
fn commit_beside_concurrent_allocation(reserve: bool) {
    let config = GoldilocksBlake3Config::with_device(
        CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 8,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        },
        Some(configured_device()),
    );
    let pcs: &crate::types::InnerPcs = config.pcs();
    let device = configured_device();
    let blowup = 3;
    let (height, width, hosts) = (1usize << 20, 8usize, 8usize);
    let matrices: Vec<_> = (0..hosts)
        .map(|seed| {
            RowMajorMatrix::new(
                (0..height * width)
                    .map(|index| Goldilocks::from_u64((index as u64 * 0x9e37_79b9) ^ seed as u64))
                    .collect(),
                width,
            )
        })
        .collect();
    let generated = RowMajorMatrix::new((0..(1 << 10) * 2).map(Goldilocks::from_u64).collect(), 2);
    let external = 3usize << 30;
    let slack = 256usize << 20;
    let reservation = std::sync::Mutex::new(None);
    let source = Arc::new(ConcurrentAllocation {
        rows: HostRows::new(generated.clone(), None),
        bytes: external,
        held: std::sync::Mutex::new(Vec::new()),
        reservation,
    });
    let domain = |height: usize| {
        TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, log2_strict_usize(height)).unwrap()
    };
    let evaluations = |first: TraceSource<Goldilocks>| {
        core::iter::once((domain(generated.height()), first))
            .chain(
                matrices
                    .iter()
                    .map(|matrix| (domain(matrix.height()), TraceSource::Host(matrix.clone()))),
            )
            .collect::<Vec<_>>()
    };
    // Also caches every transform constant before free memory is measured.
    let (expected, _) = commit_with::<crate::types::ExtVal, crate::types::Challenger>(
        pcs,
        evaluations(TraceSource::Host(generated.clone())),
        None,
    );

    // The resident footprint `commit_with` admits for this batch.
    let trace_bytes = height * width * size_of::<Goldilocks>();
    let plan = pcs
        .dft
        .lde_plan(height, width, blowup, Goldilocks::GENERATOR);
    let footprint = (trace_bytes << blowup)
        .saturating_add(trace_bytes)
        .saturating_mul(hosts)
        .saturating_add(plan.scratch_bytes() + plan.constant_bytes() + WRITER_WORKSPACE)
        .saturating_add((height << blowup) * 96)
        .saturating_add(minimum_free_bytes() + (128 << 20));
    let generated_bytes = generated.values.len() * size_of::<Goldilocks>() * ((1 << blowup) + 1);
    let target = footprint + generated_bytes + slack;
    assert!(
        external > target - (trace_bytes << blowup).saturating_add(trace_bytes) * hosts,
        "the external allocation must not fit in the admitted headroom"
    );
    let mut ballast = Vec::new();
    loop {
        let free = device_memory_info(device).0;
        let remaining = free.saturating_sub(target);
        if remaining < 4 << 20 {
            break;
        }
        let chunk = (remaining / 2 + 1).next_power_of_two().min(1 << 30);
        ballast.push(device_allocation(chunk));
    }
    if reserve {
        *source.reservation.lock().unwrap() = Some(DeviceMemoryReservation::new(device, external));
    }
    let (commitment, _data) = commit_with::<crate::types::ExtVal, crate::types::Challenger>(
        pcs,
        evaluations(TraceSource::Generated(source.clone())),
        None,
    );
    drop(ballast);
    assert_eq!(commitment, expected);
    assert_eq!(reserved_device_bytes(device), 0);
}

/// Memory another thread allocates after commitment measured free memory
/// fails the resident LDEs that admission sized into it.
#[test]
#[ignore = "requires exclusive access to a CUDA device: fills its memory"]
#[should_panic(expected = "resident coset LDE failed (2): out of memory")]
fn unreserved_concurrent_allocation_exhausts_admitted_memory() {
    commit_beside_concurrent_allocation(false);
}

/// Reserved before the commitment measures free memory, the same allocation
/// makes admission choose a construction that fits beside it.
#[test]
#[ignore = "requires exclusive access to a CUDA device: fills its memory"]
fn reserved_concurrent_allocation_keeps_commitment_admissible() {
    commit_beside_concurrent_allocation(true);
}

struct FailingGenerator {
    height: usize,
    width: usize,
}

impl TraceGenerator<Goldilocks> for FailingGenerator {
    fn height(&self) -> usize {
        self.height
    }

    fn width(&self) -> usize {
        self.width
    }

    fn write_rows(&self, _first: usize, _output: &mut [Goldilocks]) {
        unreachable!("device path only");
    }

    fn write_device_rows(&self, _view: DeviceTraceView<'_>) -> Result<(), String> {
        Err("synthetic trace writer failure".to_owned())
    }
}

#[test]
#[ignore = "requires a CUDA GPU; verifies batched generated coset LDE parity and error cleanup"]
fn batched_generated_coset_lde_matches_single_and_cleans_up_on_error() {
    let gpu = CudaDft::without_auxiliary_devices(configured_device());
    // Height > 65536 exercises the single-shot full-height writer path.
    let height = 1usize << 17;
    let added_bits = 1usize;
    let shift = Goldilocks::GENERATOR;
    let widths = [1usize, 3, 7, 11, 5];
    let matrices: Vec<_> = widths
        .iter()
        .enumerate()
        .map(|(seed, &width)| {
            RowMajorMatrix::new(
                (0..height * width)
                    .map(|idx| Goldilocks::from_u64((idx as u64 * 0x9e37_79b9) ^ seed as u64))
                    .collect(),
                width,
            )
        })
        .collect();
    let generators: Vec<Arc<dyn TraceGenerator<Goldilocks>>> = matrices
        .iter()
        .map(|mat| {
            Arc::new(HostRows::new(mat.clone(), None)) as Arc<dyn TraceGenerator<Goldilocks>>
        })
        .collect();
    let expected: Vec<_> = generators
        .iter()
        .map(|generator| {
            gpu.generate_coset_lde(Arc::clone(generator), added_bits, shift)
                .to_row_major_matrix()
        })
        .collect();
    // Test both one-shot full batch and small sub-batch cap (forcing multiple sub-batches).
    for cap in [512usize << 20, 18usize << 20, 1] {
        let batched = gpu.generate_coset_lde_many(&generators, added_bits, shift, cap);
        assert_eq!(batched.len(), expected.len());
        for (idx, (actual, want)) in batched.iter().zip(&expected).enumerate() {
            assert!(
                actual.has_device_trace(),
                "matrix {idx} missing device trace"
            );
            assert!(actual.has_generator(), "matrix {idx} missing generator");
            assert_eq!(
                actual.to_row_major_matrix(),
                *want,
                "batched generated LDE mismatch for matrix {idx} at cap={cap}"
            );
        }
    }
    // Verify error cleanup transfers no ownership on failure (zero leaks, zero double-frees).
    let ok0: Arc<dyn TraceGenerator<Goldilocks>> = Arc::new(HostRows::new(
        RowMajorMatrix::new(vec![Goldilocks::from_u64(3); (1 << 8) * 2], 2),
        None,
    ));
    let fail1: Arc<dyn TraceGenerator<Goldilocks>> = Arc::new(FailingGenerator {
        height: 1 << 8,
        width: 3,
    });
    let ok2: Arc<dyn TraceGenerator<Goldilocks>> = Arc::new(HostRows::new(
        RowMajorMatrix::new(vec![Goldilocks::from_u64(7); (1 << 8) * 4], 4),
        None,
    ));
    let failing_batch = vec![Arc::clone(&ok0), Arc::clone(&fail1), Arc::clone(&ok2)];
    let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = gpu.generate_coset_lde_many(&failing_batch, 1, shift, 64usize << 20);
    }));
    assert!(caught.is_err(), "failing writer must abort batch");
    drop(failing_batch);
    assert_eq!(Arc::strong_count(&ok0), 1);
    assert_eq!(Arc::strong_count(&fail1), 1);
    assert_eq!(Arc::strong_count(&ok2), 1);
}

#[test]
#[ignore = "requires a CUDA GPU; verifies GPU generated barycentric pinning matches CPU bit-for-bit"]
fn gpu_generated_pins_match_cpu_ext2_and_ext3() {
    use crate::pinning::evaluate_columns;
    use crate::types::{ExtVal, ExtVal3, Val};
    use p3_field::PrimeCharacteristicRing;

    let mats: Vec<RowMajorMatrix<Val>> = [
        (1usize << 10, 17usize),
        (1usize << 12, 131usize),
        (1usize << 12, 23usize),
    ]
    .into_iter()
    .enumerate()
    .map(|(k, (h, w))| {
        let values: Vec<Val> = (0..h * w)
            .map(|i| {
                Val::from_u64(
                    ((i as u64)
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(k as u64 + 17))
                        % 0xffff_ffff_0000_0001,
                )
            })
            .collect();
        RowMajorMatrix::new(values, w)
    })
    .collect();
    let traces: Vec<TraceSource<Val>> = mats
        .iter()
        .map(|m| TraceSource::Generated(Arc::new(HostRows::new(m.clone(), None))))
        .collect();
    let shifts = vec![Val::ONE; traces.len()];

    let z2 = ExtVal::new([Val::from_u64(13), Val::from_u64(97)]);
    let fixed2: Vec<Option<Vec<ExtVal>>> = vec![None, Some(vec![ExtVal::from_u64(5)]), None];
    let gpu2 = evaluate_generated_pins_cuda(0, &traces, &shifts, &fixed2, z2)
        .expect("GPU Ext2 generated pins");
    for (idx, ((m, &shift), f)) in mats.iter().zip(&shifts).zip(&fixed2).enumerate() {
        let mut cpu = f.clone().unwrap_or_default();
        cpu.extend(evaluate_columns(m, shift, z2));
        assert_eq!(gpu2[idx], cpu, "Ext2 GPU pin mismatch at circuit {idx}");
    }

    let z3 = ExtVal3::new([Val::from_u64(11), Val::from_u64(24), Val::from_u64(37)]);
    let fixed3: Vec<Option<Vec<ExtVal3>>> = vec![Some(vec![ExtVal3::from_u64(9)]), None, None];
    let gpu3 = evaluate_generated_pins_cuda(0, &traces, &shifts, &fixed3, z3)
        .expect("GPU Ext3 generated pins");
    for (idx, ((m, &shift), f)) in mats.iter().zip(&shifts).zip(&fixed3).enumerate() {
        let mut cpu = f.clone().unwrap_or_default();
        cpu.extend(evaluate_columns(m, shift, z3));
        assert_eq!(gpu3[idx], cpu, "Ext3 GPU pin mismatch at circuit {idx}");
    }
}

#[test]
#[ignore = "requires a CUDA GPU; verifies GPU host and shared_host_matrix barycentric pinning matches CPU bit-for-bit"]
fn gpu_host_and_shared_pins_match_cpu_ext2_and_ext3() {
    use crate::pinning::evaluate_columns;
    use crate::types::{ExtVal, ExtVal3, Val};
    use crate::witness::TraceGenerator;
    use p3_field::{Field, PrimeCharacteristicRing};

    struct SharedHostGen(Arc<RowMajorMatrix<Val>>);
    impl TraceGenerator<Val> for SharedHostGen {
        fn height(&self) -> usize {
            self.0.height()
        }
        fn width(&self) -> usize {
            self.0.width()
        }
        fn write_rows(&self, _: usize, _: &mut [Val]) {
            panic!("GPU shared_host_matrix path should not fall back to CPU write_rows");
        }
        fn write_device_rows(&self, _: DeviceTraceView<'_>) -> Result<(), String> {
            Err("shared_host_matrix fast path should bypass write_device_rows".into())
        }
        fn shared_host_matrix(&self) -> Option<Arc<RowMajorMatrix<Val>>> {
            Some(Arc::clone(&self.0))
        }
    }

    let mats: Vec<RowMajorMatrix<Val>> = [
        (1usize << 8, 9usize),   // below MIN_GPU_PIN_ROWS (CPU fallback)
        (1usize << 10, 17usize), // Host GPU path
        (1usize << 12, 67usize), // Host GPU path (non-trivial shift)
        (1usize << 12, 23usize), // Generated + shared_host_matrix fast path
    ]
    .into_iter()
    .enumerate()
    .map(|(k, (h, w))| {
        let values: Vec<Val> = (0..h * w)
            .map(|i| {
                Val::from_u64(
                    ((i as u64)
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(k as u64 * 31 + 17))
                        % 0xffff_ffff_0000_0001,
                )
            })
            .collect();
        RowMajorMatrix::new(values, w)
    })
    .collect();
    let traces: Vec<TraceSource<Val>> = vec![
        TraceSource::Host(mats[0].clone()),
        TraceSource::Host(mats[1].clone()),
        TraceSource::Host(mats[2].clone()),
        TraceSource::Generated(Arc::new(SharedHostGen(Arc::new(mats[3].clone())))),
    ];
    let shifts = vec![Val::ONE, Val::ONE, Val::GENERATOR, Val::GENERATOR];

    let _pin_scope = enter_batch_pins_cache_scope();

    let z2 = ExtVal::new([Val::from_u64(13), Val::from_u64(97)]);
    let fixed2: Vec<Option<Vec<ExtVal>>> =
        vec![None, Some(vec![ExtVal::from_u64(5)]), None, Some(vec![ExtVal::from_u64(7)])];
    let gpu2 = evaluate_generated_pins_cuda(0, &traces, &shifts, &fixed2, z2)
        .expect("GPU Ext2 host+shared pins");
    for (idx, ((m, &shift), f)) in mats.iter().zip(&shifts).zip(&fixed2).enumerate() {
        let mut cpu = f.clone().unwrap_or_default();
        cpu.extend(evaluate_columns(m, shift, z2));
        assert_eq!(gpu2[idx], cpu, "Ext2 host/shared GPU pin mismatch at circuit {idx}");
    }

    let z3 = ExtVal3::new([Val::from_u64(11), Val::from_u64(24), Val::from_u64(37)]);
    let fixed3: Vec<Option<Vec<ExtVal3>>> =
        vec![Some(vec![ExtVal3::from_u64(9)]), None, None, Some(vec![ExtVal3::from_u64(3)])];
    let gpu3 = evaluate_generated_pins_cuda(0, &traces, &shifts, &fixed3, z3)
        .expect("GPU Ext3 host+shared pins");
    for (idx, ((m, &shift), f)) in mats.iter().zip(&shifts).zip(&fixed3).enumerate() {
        let mut cpu = f.clone().unwrap_or_default();
        cpu.extend(evaluate_columns(m, shift, z3));
        assert_eq!(gpu3[idx], cpu, "Ext3 host/shared GPU pin mismatch at circuit {idx}");
    }
}

#[test]
#[ignore = "requires a CUDA GPU; verifies shared Arc CudaLde deduplication matches CPU bit-for-bit"]
fn gpu_dedup_identical_matrices_match_cpu() {
    use crate::p3_adapter::fri_batching::FriBatching;
    use crate::traits::Pcs as _;
    use crate::types::{GoldilocksBlake3V6Config, Val};
    use p3_commit::Mmcs as _;

    let h = 1usize << 10;
    let w = 24usize;
    let shared_mat = RowMajorMatrix::new(
        (0..h * w)
            .map(|i| {
                Val::from_u64(
                    ((i as u64)
                        .wrapping_mul(2862933555777941757)
                        .wrapping_add(13))
                        % 0xffff_ffff_0000_0001,
                )
            })
            .collect(),
        w,
    );
    let distinct_mat = RowMajorMatrix::new(
        (0..h * 12)
            .map(|i| Val::from_u64((i as u64 * 17 + 5) % 0xffff_ffff_0000_0001))
            .collect(),
        12,
    );

    let cp = CommitmentParameters {
        log_blowup: 2,
        cap_height: 0,
    };
    let fp = FriParameters {
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: 16,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 0,
    };
    let cfg_gpu = GoldilocksBlake3V6Config::with_device(cp, fp, FriBatching::Tensor, Some(0));
    let pcs_gpu = cfg_gpu.pcs();
    let d_h = pcs_gpu.natural_domain_for_degree(h);
    let evals = vec![
        (d_h, shared_mat.clone()),
        (d_h, shared_mat.clone()),
        (d_h, distinct_mat.clone()),
        (d_h, shared_mat.clone()),
    ];
    let (gpu_commit, gpu_data) = pcs_gpu.commit(evals.clone());
    // Slots 0, 1, 3 must share one Arc-backed CudaLde handle; slot 2 is distinct.
    let lde0 = gpu_data.resident(0).expect("slot 0 resident");
    let lde1 = gpu_data.resident(1).expect("slot 1 resident");
    let lde2 = gpu_data.resident(2).expect("slot 2 resident");
    let lde3 = gpu_data.resident(3).expect("slot 3 resident");
    assert!(lde0.ptr_eq(lde1), "slots 0 and 1 must share CudaLde");
    assert!(lde0.ptr_eq(lde3), "slots 0 and 3 must share CudaLde");
    assert!(!lde0.ptr_eq(lde2), "slot 2 must have its own CudaLde");

    // Verify exact parity against an independent CPU commitment.
    let cfg_cpu = GoldilocksBlake3V6Config::with_device(cp, fp, FriBatching::Tensor, None);
    let pcs_cpu = cfg_cpu.pcs();
    let (cpu_commit, cpu_data) = pcs_cpu.commit(evals);
    assert_eq!(
        gpu_commit, cpu_commit,
        "deduplicated GPU root must match CPU bit-for-bit"
    );
    for row in [0usize, 1, 7, 137, (h << 2) - 1] {
        let gpu_open = pcs_gpu.inner().mmcs.open_batch(row, &gpu_data);
        let cpu_open = pcs_cpu.inner().mmcs.open_batch(row, &cpu_data);
        assert_eq!(
            gpu_open.opened_values, cpu_open.opened_values,
            "row {row} values mismatch"
        );
        assert_eq!(
            gpu_open.opening_proof, cpu_open.opening_proof,
            "row {row} proof mismatch"
        );
    }
}

struct SliceCopyRows {
    matrix: RowMajorMatrix<Goldilocks>,
}

impl TraceGenerator<Goldilocks> for SliceCopyRows {
    fn height(&self) -> usize {
        self.matrix.height()
    }

    fn width(&self) -> usize {
        self.matrix.width()
    }

    fn write_rows(&self, first: usize, output: &mut [Goldilocks]) {
        let width = self.matrix.width();
        let rows = output.len() / width;
        let start = first * width;
        output.copy_from_slice(&self.matrix.values[start..start + rows * width]);
    }

    fn write_device_rows(&self, view: DeviceTraceView<'_>) -> Result<(), String> {
        let width = self.matrix.width();
        // Exercise the empty-slice no-op path as well as a real host-to-device copy.
        view.copy_from_host_slice(0, &[])?;
        let start = view.first_row() * width;
        let end = start + view.rows() * width;
        view.copy_from_host_slice(0, &self.matrix.values[start..end])
    }
}

#[test]
#[ignore = "requires a CUDA GPU; verifies DeviceTraceView::copy_from_host_slice and construct_bounded CPU LDE fallback"]
fn copy_from_host_slice_and_bounded_cpu_fallback_match_host() {
    use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
    use p3_field::PrimeCharacteristicRing;
    use p3_matrix::bitrev::BitReversibleMatrix;

    let config = GoldilocksBlake3Config::with_device(
        CommitmentParameters {
            log_blowup: 2,
            cap_height: 0,
        },
        FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 8,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        },
        Some(configured_device()),
    );
    let pcs: &crate::types::InnerPcs = config.pcs();

    let make_matrix = |height: usize, width: usize, seed: u64| {
        RowMajorMatrix::new(
            (0..height * width)
                .map(|i| Goldilocks::from_u64((i as u64 * 0x9e37_79b9) ^ seed))
                .collect(),
            width,
        )
    };

    let small = make_matrix(1 << 8, 5, 11);
    let medium = make_matrix(1 << 12, 13, 29);
    let d_small =
        TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, log2_strict_usize(small.height()))
            .unwrap();
    let d_medium =
        TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, log2_strict_usize(medium.height()))
            .unwrap();

    // 1. DeviceTraceView::copy_from_host_slice matches TraceSource::Host bit-for-bit.
    let (expected_commit, _) = commit_with::<crate::types::ExtVal, crate::types::Challenger>(
        pcs,
        vec![
            (d_small, TraceSource::Host(small.clone())),
            (d_medium, TraceSource::Host(medium.clone())),
        ],
        None,
    );
    let (copy_commit, _) = commit_with::<crate::types::ExtVal, crate::types::Challenger>(
        pcs,
        vec![
            (
                d_small,
                TraceSource::Generated(Arc::new(SliceCopyRows {
                    matrix: small.clone(),
                })),
            ),
            (
                d_medium,
                TraceSource::Generated(Arc::new(SliceCopyRows {
                    matrix: medium.clone(),
                })),
            ),
        ],
        None,
    );
    assert_eq!(
        copy_commit, expected_commit,
        "copy_from_host_slice commitment must match Host bit-for-bit"
    );

    // 2. construct_bounded host LDE fallback matches CPU LDE without evicting
    //    earlier resident matrices when a later matrix cannot fit even after eviction.
    let big = make_matrix(1 << 16, 16, 47);
    let d_big =
        TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, log2_strict_usize(big.height())).unwrap();
    let (free_now, _) = device_memory_info(configured_device());
    // Leave just enough headroom for `small`, while `big` needs >40 MiB and cannot fit.
    let reserve = free_now.saturating_sub(8 << 20);
    let constructed = crate::cuda::witness::construct_bounded::<crate::types::ExtVal>(
        pcs,
        vec![
            (d_small, TraceSource::Host(small.clone())),
            (d_big, TraceSource::Host(big.clone())),
            (
                d_big,
                TraceSource::Generated(Arc::new(SliceCopyRows {
                    matrix: big.clone(),
                })),
            ),
        ],
        reserve,
    );
    assert!(
        constructed.resident[0].is_some() && constructed.host[0].is_none(),
        "earlier small matrix should remain resident when later oversized matrices fall back to host"
    );
    assert!(constructed.resident[1].is_none() && constructed.host[1].is_some());
    assert!(constructed.resident[2].is_none() && constructed.host[2].is_some());
    assert!(constructed.retained[1].is_some());
    assert!(constructed.retained[2].is_none());

    let shift = Goldilocks::GENERATOR / d_big.shift();
    let mut cpu_lde = Radix2DitParallel::<Goldilocks>::default()
        .coset_lde_batch(big, 2, shift)
        .bit_reverse_rows();
    for v in &mut cpu_lde.values {
        *v = Goldilocks::from_u64(v.as_canonical_u64());
    }
    assert_eq!(constructed.host[1].as_ref().unwrap(), &cpu_lde);
    assert_eq!(constructed.host[2].as_ref().unwrap(), &cpu_lde);
}

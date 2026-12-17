//! Device main-trace generation and commitment with bounded construction workspace.

use std::sync::{Arc, OnceLock, atomic::AtomicBool};

use p3_challenger::{CanObserve, FieldChallenger, GrindingChallenger};
use p3_commit::{ExtensionMmcs, Pcs};
use p3_field::{ExtensionField, Field, PrimeField64, coset::TwoAdicMultiplicativeCoset};
use p3_matrix::{Dimensions, dense::RowMajorMatrix};
use p3_symmetric::MerkleCap;

use super::mmcs::{CudaMmcs, CudaMmcsData};
use super::pcs::CudaTwoAdicFriPcs;
use super::{
    CudaDft, CudaLde, CudaMixedMerkleTree, Device1xTrace, RetainedDevice1xBatch,
    TruncatedMerkleTree, device_memory_info,
};
use crate::types::Val;
use crate::witness::TraceSource;

pub(crate) fn record_lde_spill(device: i32, bytes: usize) {
    tracing::debug!(device, bytes, "spilled active LDE");
}

fn spill_lde(lde: &CudaLde) -> RowMajorMatrix<Val> {
    let matrix = lde.to_row_major_matrix();
    // Materialization synchronizes every use of the released values.
    unsafe { lde.release_values() };
    record_lde_spill(lde.device_id, lde.height() * lde.width() * 8);
    matrix
}

pub(crate) fn commit<EF, Ch>(
    pcs: &CudaTwoAdicFriPcs<Val, CudaDft, CudaMmcs, ExtensionMmcs<Val, EF, CudaMmcs>>,
    evaluations: Vec<(TwoAdicMultiplicativeCoset<Val>, TraceSource<Val>)>,
) -> (MerkleCap<Val, [u8; 32]>, CudaMmcsData<RowMajorMatrix<Val>>)
where
    EF: ExtensionField<Val>,
    Ch: FieldChallenger<Val>
        + CanObserve<MerkleCap<Val, [u8; 32]>>
        + GrindingChallenger<Witness = Val>,
{
    commit_with::<EF, Ch>(pcs, evaluations, None)
}

/// Stage-one LDEs with the per-matrix storage the Merkle tree is built over.
pub(super) struct Constructed {
    pub(super) resident: Vec<Option<CudaLde>>,
    pub(super) host: Vec<Option<RowMajorMatrix<Val>>>,
    pub(super) retained: Vec<Option<RowMajorMatrix<Val>>>,
}

/// `keep_traces` overrides the memory-derived choice between the resident
/// and the bounded construction, so tests can exercise both.
pub(crate) fn commit_with<EF, Ch>(
    pcs: &CudaTwoAdicFriPcs<Val, CudaDft, CudaMmcs, ExtensionMmcs<Val, EF, CudaMmcs>>,
    evaluations: Vec<(TwoAdicMultiplicativeCoset<Val>, TraceSource<Val>)>,
    keep_traces: Option<bool>,
) -> (MerkleCap<Val, [u8; 32]>, CudaMmcsData<RowMajorMatrix<Val>>)
where
    EF: ExtensionField<Val>,
    Ch: FieldChallenger<Val>
        + CanObserve<MerkleCap<Val, [u8; 32]>>
        + GrindingChallenger<Witness = Val>,
{
    commit_inner::<EF, Ch>(pcs, evaluations, keep_traces, None, None, None, false)
}

/// Commits stage-1 traces while honoring per-matrix `retain_1x` hints so
/// circuits without lookups (or Round-1 header-only commits) drop their 1×
/// device traces immediately after LDE construction.
pub(crate) fn commit_streaming<EF, Ch>(
    pcs: &CudaTwoAdicFriPcs<Val, CudaDft, CudaMmcs, ExtensionMmcs<Val, EF, CudaMmcs>>,
    evaluations: Vec<(TwoAdicMultiplicativeCoset<Val>, TraceSource<Val>)>,
    retain_1x: &[bool],
) -> (MerkleCap<Val, [u8; 32]>, CudaMmcsData<RowMajorMatrix<Val>>)
where
    EF: ExtensionField<Val>,
    Ch: FieldChallenger<Val>
        + CanObserve<MerkleCap<Val, [u8; 32]>>
        + GrindingChallenger<Witness = Val>,
{
    assert_eq!(evaluations.len(), retain_1x.len());
    commit_inner::<EF, Ch>(pcs, evaluations, None, Some(retain_1x), None, None, false)
}

/// Commits round-one header-only stage-1 traces that will be dropped after
/// header and optional truncated Merkle tree extraction.
pub(crate) fn commit_header_only<EF, Ch>(
    pcs: &CudaTwoAdicFriPcs<Val, CudaDft, CudaMmcs, ExtensionMmcs<Val, EF, CudaMmcs>>,
    evaluations: Vec<(TwoAdicMultiplicativeCoset<Val>, TraceSource<Val>)>,
    retain_1x: &[bool],
) -> (MerkleCap<Val, [u8; 32]>, CudaMmcsData<RowMajorMatrix<Val>>)
where
    EF: ExtensionField<Val>,
    Ch: FieldChallenger<Val>
        + CanObserve<MerkleCap<Val, [u8; 32]>>
        + GrindingChallenger<Witness = Val>,
{
    assert_eq!(evaluations.len(), retain_1x.len());
    commit_inner::<EF, Ch>(pcs, evaluations, None, Some(retain_1x), None, None, true)
}

type WitnessEval = (TwoAdicMultiplicativeCoset<Val>, TraceSource<Val>);
type WitnessCommit = (MerkleCap<Val, [u8; 32]>, CudaMmcsData<RowMajorMatrix<Val>>);

/// Commits stage-1 traces in Round 2 while reusing a compact host
/// [`TruncatedMerkleTree`] and/or retained 1× device traces from Round 1.
///
/// Returns `Err(evaluations)` before doing GPU work if shapes or CUDA LDE
/// eligibility do not match the retained tree (or if neither retained tree nor
/// retained 1× traces are usable), allowing the caller to fall back cleanly to
/// [`commit_streaming`]. If the spot-check detects modified trace values for
/// matching shapes, builds the real Merkle tree over the already-computed LDEs
/// so the caller observes the exact commitment mismatch.
pub(crate) fn commit_with_retained<EF, Ch>(
    pcs: &CudaTwoAdicFriPcs<Val, CudaDft, CudaMmcs, ExtensionMmcs<Val, EF, CudaMmcs>>,
    evaluations: Vec<WitnessEval>,
    retain_1x: &[bool],
    retained_tree: Option<TruncatedMerkleTree>,
    retained_1x: Option<RetainedDevice1xBatch>,
) -> Result<WitnessCommit, Vec<WitnessEval>>
where
    EF: ExtensionField<Val>,
    Ch: FieldChallenger<Val>
        + CanObserve<MerkleCap<Val, [u8; 32]>>
        + GrindingChallenger<Witness = Val>,
{
    assert_eq!(evaluations.len(), retain_1x.len());
    let blowup = pcs.fri.log_blowup;
    let blowup_u32 = u32::try_from(blowup).expect("LDE blowup exceeds u32");
    if let Some(tree) = retained_tree.as_ref() {
        if tree.domain_v6() != pcs.mmcs.is_domain_v6()
            || tree.drop_levels() > tree.levels().saturating_sub(pcs.mmcs.cap_height())
            || evaluations.len() != tree.dimensions().len()
        {
            return Err(evaluations);
        }
        let shape_and_cuda_ok =
            evaluations
                .iter()
                .zip(tree.dimensions())
                .all(|((_, source), expected)| {
                    let Some(height) = source.height().checked_shl(blowup_u32) else {
                        return false;
                    };
                    source.width() == expected.width
                        && height == expected.height
                        && CudaDft::supports_cuda_coset_lde(source.height(), source.width(), blowup)
                });
        if !shape_and_cuda_ok {
            return Err(evaluations);
        }
    }
    let device = pcs.dft.device_id();
    let validated_1x = retained_1x.filter(|batch| {
        batch.device_id == device
            && batch.traces.len() == evaluations.len()
            && batch.traces.iter().any(Option::is_some)
            && batch
                .traces
                .iter()
                .zip(&evaluations)
                .all(|(slot, (_, source))| match slot {
                    None => true,
                    Some(trace) => {
                        trace.device_id() == device
                            && trace.height() == source.height()
                            && trace.width() == source.width()
                            && CudaDft::supports_cuda_coset_lde(
                                trace.height(),
                                trace.width(),
                                blowup,
                            )
                    }
                })
    });
    if retained_tree.is_none() && validated_1x.is_none() {
        return Err(evaluations);
    }
    Ok(commit_inner::<EF, Ch>(
        pcs,
        evaluations,
        None,
        Some(retain_1x),
        retained_tree,
        validated_1x,
        false,
    ))
}

fn commit_inner<EF, Ch>(
    pcs: &CudaTwoAdicFriPcs<Val, CudaDft, CudaMmcs, ExtensionMmcs<Val, EF, CudaMmcs>>,
    mut evaluations: Vec<(TwoAdicMultiplicativeCoset<Val>, TraceSource<Val>)>,
    keep_traces: Option<bool>,
    retain_1x: Option<&[bool]>,
    mut retained_tree: Option<TruncatedMerkleTree>,
    mut retained_1x: Option<RetainedDevice1xBatch>,
    header_only: bool,
) -> (MerkleCap<Val, [u8; 32]>, CudaMmcsData<RowMajorMatrix<Val>>)
where
    EF: ExtensionField<Val>,
    Ch: FieldChallenger<Val>
        + CanObserve<MerkleCap<Val, [u8; 32]>>
        + GrindingChallenger<Witness = Val>,
{
    let prof = super::s1_profile_enabled();
    let total_started = prof.then(|| {
        let _ = super::take_s1_profile();
        std::time::Instant::now()
    });
    let (host_mats, host_bytes, gen_mats, gen_bytes) = if prof {
        let mut hm = 0usize;
        let mut hb = 0usize;
        let mut gm = 0usize;
        let mut gb = 0usize;
        for (_, m) in &evaluations {
            let bytes = m
                .height()
                .saturating_mul(m.width())
                .saturating_mul(size_of::<Val>());
            match m {
                TraceSource::Host(_) => {
                    hm += 1;
                    hb = hb.saturating_add(bytes);
                }
                TraceSource::Generated(_) => {
                    gm += 1;
                    gb = gb.saturating_add(bytes);
                }
            }
        }
        (hm, hb, gm, gb)
    } else {
        (0, 0, 0, 0)
    };
    let all_cuda_lde_ok = evaluations
        .iter()
        .all(|(_, m)| CudaDft::supports_cuda_coset_lde(m.height(), m.width(), pcs.fri.log_blowup));
    let shifts: Vec<Val> = evaluations
        .iter()
        .map(|(domain, _)| Val::GENERATOR / domain.shift())
        .collect();
    // An LDE too tall for one transform can only be committed from
    // regenerated row blocks.
    if pcs.mmcs.spill_dir().is_none()
        && pcs.lde_storage() != super::recompute::LdeStorage::Stored
        && evaluations
            .iter()
            .any(|(_, m)| super::recompute::lde_exceeds_ntt_domain(m.height(), pcs.fri.log_blowup))
    {
        let mut generated_handles = Vec::new();
        let items = evaluations
            .into_iter()
            .map(|(domain, source)| {
                if let TraceSource::Generated(ref g) = source
                    && g.device_state_bytes() > 0
                {
                    generated_handles.push(Arc::clone(g));
                }
                (domain, source.materialize_arc())
            })
            .collect();
        // Release generator device caches (such as a GPU `DeviceRecord`) once
        // all generated traces for this shard are materialized in host RAM so
        // they do not pin VRAM across stage-2, quotient, and FRI. Two passes
        // handle generators that shed a prefetched next-shard image before the
        // active resident image.
        let release_device_id = pcs.dft.device_id();
        for g in &generated_handles {
            for _ in 0..2 {
                if !g.device_state_resident() {
                    break;
                }
                g.release_device(release_device_id);
            }
        }
        drop(generated_handles);
        match pcs.try_commit_recomputable_shared_with_retained(items, retained_tree.take()) {
            Ok(committed) => return committed,
            Err((items, tree)) => {
                retained_tree = tree;
                evaluations = items
                    .into_iter()
                    .map(|(domain, matrix)| {
                        (domain, TraceSource::Host(Arc::unwrap_or_clone(matrix)))
                    })
                    .collect();
            }
        }
    }
    if retained_tree.is_none()
        && retained_1x.is_none()
        && (retain_1x.is_none() || !all_cuda_lde_ok)
        && evaluations
            .iter()
            .all(|(_, m)| matches!(m, TraceSource::Host(_)))
    {
        tracing::debug!(
            device = pcs.dft.device_id(),
            path = "host_pcs",
            "main commitment path"
        );
        let result =
            <CudaTwoAdicFriPcs<Val, CudaDft, CudaMmcs, ExtensionMmcs<Val, EF, CudaMmcs>> as Pcs<
                EF,
                Ch,
            >>::commit(
                pcs,
                evaluations.into_iter().map(|(d, m)| (d, m.materialize())),
            );
        if let Some(started) = total_started {
            let [alloc, upload, write, ntt, sync, calls] = super::take_s1_profile();
            let ms = |ns: u64| std::time::Duration::from_nanos(ns).as_secs_f64() * 1e3;
            let free_mb = device_memory_info(pcs.dft.device_id()).0 >> 20;
            eprintln!(
                "[multi-stark/s1-prof] path=host_pcs reused=0 keep=1 mats={} (host={}/{}MB gen=0/0MB dev1x=0/0MB) \
                 wall={:.1}ms [alloc={:.1}ms upload={:.1}ms write={:.1}ms ntt={:.1}ms sync={:.1}ms calls={calls}] \
                 free={}MB",
                host_mats,
                host_mats,
                host_bytes >> 20,
                started.elapsed().as_secs_f64() * 1e3,
                ms(alloc),
                ms(upload),
                ms(write),
                ms(ntt),
                ms(sync),
                free_mb,
            );
        }
        return result;
    }
    let device = pcs.dft.device_id();
    tracing::debug!(device, path = "prepared", "main commitment path");
    let blowup = pcs.fri.log_blowup;
    let retain_flags: Vec<bool> =
        retain_1x.map_or_else(|| vec![true; evaluations.len()], <[bool]>::to_vec);
    let dimensions: Vec<_> = evaluations
        .iter()
        .map(|(_, m)| Dimensions {
            width: m.width(),
            height: m
                .height()
                .checked_shl(blowup.try_into().expect("LDE blowup exceeds u32"))
                .expect("LDE height overflow"),
        })
        .collect();
    for (domain, source) in &evaluations {
        assert_eq!(
            domain.size(),
            source.height(),
            "main-trace domain height mismatch"
        );
    }
    let max_height = dimensions.iter().map(|d| d.height).max().unwrap();
    let merkle_bytes = if retained_tree.is_some() {
        0
    } else {
        max_height.saturating_mul(96)
    };
    let minimum_free = super::minimum_free_bytes();
    let reserve = minimum_free.saturating_add(128 << 20);
    let source_bytes = evaluations
        .iter()
        .map(|(_, m)| m.height().saturating_mul(m.width()))
        .sum::<usize>()
        .saturating_mul(size_of::<Val>());
    let lde_bytes = source_bytes
        .checked_shl(blowup.try_into().expect("LDE blowup exceeds u32"))
        .unwrap_or(usize::MAX);
    let compute_budget_terms = |batch: Option<&RetainedDevice1xBatch>| {
        let has_1x = |idx: usize| batch.is_some_and(|b| b.traces[idx].is_some());
        let new_source_bytes = evaluations
            .iter()
            .enumerate()
            .filter(|(idx, _)| !has_1x(*idx))
            .map(|(_, (_, m))| m.height().saturating_mul(m.width()))
            .sum::<usize>()
            .saturating_mul(size_of::<Val>());
        let new_retained_source_bytes = evaluations
            .iter()
            .enumerate()
            .zip(&retain_flags)
            .filter(|((idx, _), keep)| !has_1x(*idx) && **keep)
            .map(|((_, (_, m)), _)| m.height().saturating_mul(m.width()))
            .sum::<usize>()
            .saturating_mul(size_of::<Val>());
        let max_new_unretained_source_bytes = evaluations
            .iter()
            .enumerate()
            .zip(&retain_flags)
            .filter(|((idx, _), keep)| !has_1x(*idx) && !**keep)
            .map(|((_, (_, m)), _)| m.height().saturating_mul(m.width()))
            .max()
            .unwrap_or(0)
            .saturating_mul(size_of::<Val>());
        let peak_new_source_bytes = new_retained_source_bytes
            .saturating_add(max_new_unretained_source_bytes)
            .min(new_source_bytes);
        let max_workspace = evaluations
            .iter()
            .enumerate()
            .map(|(idx, (domain, source))| {
                let plan = pcs.dft.lde_plan(
                    source.height(),
                    source.width(),
                    blowup,
                    Val::GENERATOR / domain.shift(),
                );
                plan.scratch_bytes()
                    .saturating_add(plan.constant_bytes())
                    .saturating_add(if has_1x(idx) {
                        0
                    } else {
                        writer_workspace(source)
                    })
            })
            .max()
            .unwrap_or(0);
        let restore = evaluations
            .iter()
            .enumerate()
            .map(|(idx, (_, source))| {
                if has_1x(idx) {
                    0
                } else {
                    state_restore_bytes(source)
                }
            })
            .max()
            .unwrap_or(0);
        let lde_padding_slack = lde_bytes / 16;
        // Every retained trace and LDE stays resident through the tree build,
        // as on the all-host path when its batch fits beside the minimum free
        // headroom. Already-resident `Device1x` traces are accounted for in
        // `initial_free` and require zero new 1× allocations.
        let resident_footprint = peak_new_source_bytes
            .saturating_add(lde_bytes)
            .saturating_add(lde_padding_slack)
            .saturating_add(max_workspace)
            .saturating_add(restore)
            .saturating_add(merkle_bytes)
            .saturating_add(reserve);
        (
            peak_new_source_bytes,
            max_new_unretained_source_bytes,
            max_workspace,
            restore,
            resident_footprint,
        )
    };
    let (mut initial_free, _) = device_memory_info(device);
    let (
        mut peak_source_bytes,
        mut max_unretained_source_bytes,
        mut max_workspace,
        mut restore,
        mut resident_footprint,
    ) = compute_budget_terms(retained_1x.as_ref());
    // Never let retained 1× traces push a shard out of the fast resident path
    // into `construct_bounded`: if dropping them restores resident admission,
    // free them immediately and re-evaluate headroom.
    if keep_traces.is_none() && resident_footprint > initial_free && retained_1x.is_some() {
        retained_1x = None;
        initial_free = device_memory_info(device).0;
        (
            peak_source_bytes,
            max_unretained_source_bytes,
            max_workspace,
            restore,
            resident_footprint,
        ) = compute_budget_terms(None);
    }
    let keep_traces = keep_traces.unwrap_or(resident_footprint <= initial_free);
    if !keep_traces {
        retained_1x = None;
    }
    let storage = pcs.lde_storage();
    if pcs.mmcs.spill_dir().is_none()
        && all_cuda_lde_ok
        && match storage {
            super::recompute::LdeStorage::Stored => false,
            super::recompute::LdeStorage::Recompute => true,
            super::recompute::LdeStorage::Auto => {
                !keep_traces && super::recompute::auto_prefers_recompute(lde_bytes)
            }
        }
    {
        if header_only && retained_tree.is_none() {
            return pcs.mmcs.commit_recompute_header_only(
                &pcs.dft,
                evaluations,
                pcs.fri.log_blowup,
            );
        }
        let mut generated_handles = Vec::new();
        let items = evaluations
            .into_iter()
            .map(|(domain, source)| {
                if let TraceSource::Generated(ref g) = source
                    && g.device_state_bytes() > 0
                {
                    generated_handles.push(Arc::clone(g));
                }
                (domain, source.materialize_arc())
            })
            .collect();
        // Release generator device caches (such as a GPU `DeviceRecord`) once
        // all generated traces for this shard are materialized in host RAM so
        // they do not pin VRAM across stage-2, quotient, and FRI. Two passes
        // handle generators that shed a prefetched next-shard image before the
        // active resident image.
        let release_device_id = pcs.dft.device_id();
        for g in &generated_handles {
            for _ in 0..2 {
                if !g.device_state_resident() {
                    break;
                }
                g.release_device(release_device_id);
            }
        }
        drop(generated_handles);
        match pcs.try_commit_recomputable_shared_with_retained(items, retained_tree.take()) {
            Ok(committed) => return committed,
            Err((items, tree)) => {
                retained_tree = tree;
                evaluations = items
                    .into_iter()
                    .map(|(domain, matrix)| {
                        (domain, TraceSource::Host(Arc::unwrap_or_clone(matrix)))
                    })
                    .collect();
            }
        }
    }
    let (dev1x_mats, dev1x_bytes) = if prof {
        retained_1x.as_ref().map_or((0usize, 0usize), |batch| {
            batch
                .traces
                .iter()
                .flatten()
                .fold((0usize, 0usize), |(c, b), t| {
                    (c + 1, b.saturating_add(t.byte_len()))
                })
        })
    } else {
        (0, 0)
    };
    let construct_started = prof.then(std::time::Instant::now);
    let Constructed {
        resident,
        mut host,
        retained,
    } = if keep_traces {
        let lde_padding_slack = lde_bytes / 16;
        let wave_headroom = initial_free
            .saturating_sub(peak_source_bytes)
            .saturating_sub(lde_bytes)
            .saturating_sub(lde_padding_slack)
            .saturating_sub(restore)
            .saturating_sub(merkle_bytes)
            .saturating_sub(reserve);
        let batch_temp_budget = wave_headroom;
        let per_wave_bytes = max_workspace
            .saturating_add(max_unretained_source_bytes)
            .max(1);
        let wave_size = wave_headroom
            .checked_div(per_wave_bytes)
            .unwrap_or(1)
            .clamp(1, super::MAX_CONCURRENT_LDES);
        construct_resident(
            pcs,
            evaluations,
            &retain_flags,
            retained_1x,
            source_bytes,
            merkle_bytes,
            wave_size,
            batch_temp_budget,
        )
    } else {
        construct_bounded(pcs, evaluations, reserve)
    };
    let construct_ms = construct_started.map_or(0.0, |t| t.elapsed().as_secs_f64() * 1e3);
    let mut spot_ms = 0.0;

    if let Some(truncated) = retained_tree {
        let spot_started = prof.then(std::time::Instant::now);
        let count = dimensions.len();
        let active: Vec<AtomicBool> = host.iter().map(|h| AtomicBool::new(h.is_none())).collect();
        let committed: Vec<OnceLock<Arc<RowMajorMatrix<Val>>>> = host
            .into_iter()
            .map(|h| {
                let cell = OnceLock::new();
                if let Some(h) = h {
                    cell.set(Arc::new(h)).unwrap();
                }
                cell
            })
            .collect();
        let spilled_matrices: Vec<OnceLock<crate::p3_adapter::spill::SpilledMatrix>> =
            (0..count).map(|_| OnceLock::new()).collect();
        let deferred_matrices = (0..count).map(|_| None).collect::<Vec<_>>();
        let spot_ok = truncated.verify_spot_check(|height, rows| {
            super::mmcs::hybrid_hash_height_rows(
                &resident,
                &active,
                &committed,
                &spilled_matrices,
                &deferred_matrices,
                &super::recompute::RecomputeTier::default(),
                &dimensions,
                pcs.mmcs.leaf_domain(),
                height,
                rows,
            )
        });
        spot_ms = spot_started.map_or(0.0, |t| t.elapsed().as_secs_f64() * 1e3);
        if spot_ok {
            if super::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] stage1 reused retained truncated Merkle tree: rows={} drop_levels={}",
                    truncated.row_count(),
                    truncated.drop_levels(),
                );
            }
            if let Some(started) = total_started {
                let [alloc, upload, write, ntt, sync, calls] = super::take_s1_profile();
                let ms = |ns: u64| std::time::Duration::from_nanos(ns).as_secs_f64() * 1e3;
                let free_mb = device_memory_info(device).0 >> 20;
                eprintln!(
                    "[multi-stark/s1-prof] path=reused reused=1 keep={} mats={} \
                     (host={}/{}MB gen={}/{}MB dev1x={}/{}MB) wall={:.1}ms \
                     (construct={:.1}ms [alloc={:.1}ms upload={:.1}ms write={:.1}ms ntt={:.1}ms sync={:.1}ms calls={calls}] \
                     spot={:.1}ms merkle=0.0ms) free={}MB",
                    usize::from(keep_traces),
                    host_mats + gen_mats,
                    host_mats,
                    host_bytes >> 20,
                    gen_mats,
                    gen_bytes >> 20,
                    dev1x_mats,
                    dev1x_bytes >> 20,
                    started.elapsed().as_secs_f64() * 1e3,
                    construct_ms,
                    ms(alloc),
                    ms(upload),
                    ms(write),
                    ms(ntt),
                    ms(sync),
                    spot_ms,
                    free_mb,
                );
            }
            let commitment = truncated.cap(pcs.mmcs.cap_height());
            return (
                commitment,
                CudaMmcsData::Hybrid {
                    resident,
                    resident_active: active,
                    materialize: Box::new(CudaLde::to_row_major_matrix),
                    materialize_spilled: Box::new(
                        crate::p3_adapter::spill::SpilledMatrix::read_all,
                    ),
                    committed_matrices: committed,
                    spilled_matrices,
                    recompute: super::recompute::evict_to_trace_tier(
                        &pcs.dft,
                        shifts,
                        pcs.fri.log_blowup,
                        pcs.lde_storage(),
                    ),
                    deferred_matrices,
                    dimensions,
                    retained_traces: retained,
                    spilled_traces: std::sync::Mutex::new(Vec::new()),
                    tree: super::mmcs::HybridMerkleTree::Truncated(truncated),
                },
            );
        }
        // Spot-check failed (Round-2 witness disagreed with Round 1): recover
        // host matrices and fall through to build the real Merkle tree over
        // the already-computed LDEs so `batch_round_two` reports HeaderMismatch.
        host = committed
            .into_iter()
            .map(|cell| {
                cell.into_inner()
                    .map(|arc| Arc::try_unwrap(arc).unwrap_or_else(|a| (*a).clone()))
            })
            .collect();
    }

    let merkle_started = prof.then(std::time::Instant::now);

    let _merkle_span = tracing::info_span!("stark/commit_merkle").entered();
    let needed = max_height.saturating_mul(96).saturating_add(reserve);
    // Tier-1 before spilling any LDE: free any remaining 1× device traces that
    // still have a recovery source (generator or retained host matrix).
    if device_memory_info(device).0 < needed {
        for (index, slot) in resident.iter().enumerate() {
            if device_memory_info(device).0 >= needed {
                break;
            }
            if let Some(lde) = slot.as_ref()
                && lde.has_device_trace()
                && (lde.has_generator() || retained[index].is_some())
            {
                // SAFETY: all LDE construction is synchronous and complete;
                // each matrix keeps its host copy or generator fallback.
                unsafe { lde.release_trace() };
            }
        }
    }
    for index in 0..resident.len() {
        if device_memory_info(device).0 >= needed {
            break;
        }
        if host[index].is_none()
            && let Some(lde) = resident[index].as_ref()
        {
            host[index] = Some(spill_lde(lde));
        }
    }
    assert!(
        device_memory_info(device).0 >= needed,
        "main Merkle tree exceeds device admission; reduce the shard cell budget"
    );
    let mut spilled_heights: std::collections::BTreeSet<_> = host
        .iter()
        .enumerate()
        .filter_map(|(index, h)| h.is_some().then_some(dimensions[index].height))
        .collect();
    // A height group wider than the device leaf kernel hashes is spilled
    // whole and hashed on the host, like a group spilled for memory.
    spilled_heights.extend(super::mmcs::host_hashed_heights(dimensions.iter().copied()));
    for index in 0..host.len() {
        if host[index].is_none()
            && spilled_heights.contains(&dimensions[index].height)
            && let Some(lde) = resident[index].as_ref()
        {
            host[index] = Some(spill_lde(lde));
        }
    }
    let resident_refs: Vec<_> = resident
        .iter()
        .zip(&host)
        .map(|(r, h)| if h.is_none() { r.as_ref() } else { None })
        .collect();
    let host_refs: Vec<_> = host.iter().map(Option::as_ref).collect();
    let deferred = vec![None; dimensions.len()];
    let digests = super::mmcs::hash_host_only_height_groups(
        &host,
        &resident_refs,
        &deferred,
        &std::collections::BTreeSet::new(),
        pcs.mmcs.leaf_domain(),
    );
    let tree = CudaMixedMerkleTree::from_hybrid_with_domain(
        device,
        &resident_refs,
        &host_refs,
        &deferred,
        &digests,
        pcs.mmcs.is_domain_v6(),
    );
    let commitment = MerkleCap::new(vec![tree.root()]);
    if let Some(started) = total_started {
        let [alloc, upload, write, ntt, sync, calls] = super::take_s1_profile();
        let ms = |ns: u64| std::time::Duration::from_nanos(ns).as_secs_f64() * 1e3;
        let merkle_ms = merkle_started.map_or(0.0, |t| t.elapsed().as_secs_f64() * 1e3);
        let free_mb = device_memory_info(device).0 >> 20;
        eprintln!(
            "[multi-stark/s1-prof] path=full reused=0 keep={} mats={} \
             (host={}/{}MB gen={}/{}MB dev1x={}/{}MB) wall={:.1}ms \
             (construct={:.1}ms [alloc={:.1}ms upload={:.1}ms write={:.1}ms ntt={:.1}ms sync={:.1}ms calls={calls}] \
             spot={:.1}ms merkle={:.1}ms) free={}MB",
            usize::from(keep_traces),
            host_mats + gen_mats,
            host_mats,
            host_bytes >> 20,
            gen_mats,
            gen_bytes >> 20,
            dev1x_mats,
            dev1x_bytes >> 20,
            started.elapsed().as_secs_f64() * 1e3,
            construct_ms,
            ms(alloc),
            ms(upload),
            ms(write),
            ms(ntt),
            ms(sync),
            spot_ms,
            merkle_ms,
            free_mb,
        );
    }
    let active = host.iter().map(|h| AtomicBool::new(h.is_none())).collect();
    let committed = host
        .into_iter()
        .map(|h| {
            let cell = OnceLock::new();
            if let Some(h) = h {
                cell.set(Arc::new(h)).unwrap();
            }
            cell
        })
        .collect();
    let count = dimensions.len();
    (
        commitment,
        CudaMmcsData::Hybrid {
            resident,
            resident_active: active,
            materialize: Box::new(CudaLde::to_row_major_matrix),
            materialize_spilled: Box::new(crate::p3_adapter::spill::SpilledMatrix::read_all),
            committed_matrices: committed,
            spilled_matrices: (0..count).map(|_| OnceLock::new()).collect(),
            recompute: super::recompute::evict_to_trace_tier(
                &pcs.dft,
                shifts,
                pcs.fri.log_blowup,
                pcs.lde_storage(),
            ),
            deferred_matrices: (0..count).map(|_| None).collect(),
            dimensions,
            retained_traces: retained,
            spilled_traces: std::sync::Mutex::new(Vec::new()),
            tree: super::mmcs::HybridMerkleTree::Device(tree),
        },
    )
}

fn writer_workspace(source: &TraceSource<Val>) -> usize {
    match source {
        TraceSource::Host(_) => 0,
        TraceSource::Generated(generator) => generator.device_workspace_bytes(),
    }
}

/// Device bytes a generated source allocates to restore released state
/// before its first tile.
fn state_restore_bytes(source: &TraceSource<Val>) -> usize {
    match source {
        TraceSource::Generated(generator) if !generator.device_state_resident() => {
            generator.device_state_bytes()
        }
        _ => 0,
    }
}

fn lde_of<EF: ExtensionField<Val>>(
    pcs: &CudaTwoAdicFriPcs<Val, CudaDft, CudaMmcs, ExtensionMmcs<Val, EF, CudaMmcs>>,
    domain: &TwoAdicMultiplicativeCoset<Val>,
    source: &TraceSource<Val>,
) -> CudaLde {
    let blowup = pcs.fri.log_blowup;
    let shift = Val::GENERATOR / domain.shift();
    let _source_span = tracing::info_span!(
        "stark/commit_source",
        kind = match source {
            TraceSource::Host(_) => "host",
            TraceSource::Generated(_) => "generated",
        },
        height = source.height(),
        width = source.width()
    )
    .entered();
    match source {
        TraceSource::Host(matrix) => pcs.dft.coset_lde_batch_resident(matrix, blowup, shift),
        TraceSource::Generated(generator) => {
            pcs.dft
                .generate_coset_lde(Arc::clone(generator), blowup, shift)
        }
    }
}

/// Builds every LDE in concurrent shape-grouped waves and keeps each device
/// trace requested by `retain_1x` for the lookup pass, releasing 1× traces
/// immediately when `!retain_1x[i]` and otherwise only when free memory falls
/// below `minimum_free + merkle_bytes` (rather than blindly spilling large
/// traces when VRAM headroom is abundant).
#[allow(clippy::too_many_arguments)]
fn construct_resident<EF: ExtensionField<Val>>(
    pcs: &CudaTwoAdicFriPcs<Val, CudaDft, CudaMmcs, ExtensionMmcs<Val, EF, CudaMmcs>>,
    evaluations: Vec<(TwoAdicMultiplicativeCoset<Val>, TraceSource<Val>)>,
    retain_1x: &[bool],
    mut retained_1x: Option<RetainedDevice1xBatch>,
    source_bytes: usize,
    merkle_bytes: usize,
    wave_size: usize,
    batch_temp_budget: usize,
) -> Constructed {
    enum ShapeGroup {
        Device1x {
            shift: Val,
            indices: Vec<usize>,
            traces: std::sync::Mutex<Vec<Device1xTrace>>,
        },
        Host {
            shift: Val,
            indices: Vec<usize>,
        },
        Generated {
            shift: Val,
            indices: Vec<usize>,
        },
    }

    impl ShapeGroup {
        fn first_index(&self) -> usize {
            match self {
                Self::Device1x { indices, .. }
                | Self::Host { indices, .. }
                | Self::Generated { indices, .. } => indices[0],
            }
        }
    }

    let device = pcs.dft.device_id();
    let blowup = pcs.fri.log_blowup;
    for (domain, source) in &evaluations {
        pcs.dft.prepare_coset_lde_constants(
            source.height(),
            blowup,
            Val::GENERATOR / domain.shift(),
        );
    }
    let parallel = source_bytes >= 10_000_000 * size_of::<Val>();

    type Device1xGroup = (Val, Vec<usize>, Vec<Device1xTrace>);
    let mut dev1x_groups: std::collections::BTreeMap<(usize, u64), Device1xGroup> =
        std::collections::BTreeMap::new();
    let mut host_groups: std::collections::BTreeMap<(usize, u64), (Val, Vec<usize>)> =
        std::collections::BTreeMap::new();
    let mut generated_groups: std::collections::BTreeMap<(usize, u64), (Val, Vec<usize>)> =
        std::collections::BTreeMap::new();
    for (index, (domain, source)) in evaluations.iter().enumerate() {
        let shift = Val::GENERATOR / domain.shift();
        let key = (source.height(), shift.as_canonical_u64());
        if let Some(trace) = retained_1x
            .as_mut()
            .and_then(|batch| batch.traces[index].take())
        {
            let entry = dev1x_groups
                .entry(key)
                .or_insert_with(|| (shift, Vec::new(), Vec::new()));
            entry.1.push(index);
            entry.2.push(trace);
            continue;
        }
        match source {
            TraceSource::Host(_) => {
                host_groups
                    .entry(key)
                    .or_insert_with(|| (shift, Vec::new()))
                    .1
                    .push(index);
            }
            TraceSource::Generated(_) => {
                generated_groups
                    .entry(key)
                    .or_insert_with(|| (shift, Vec::new()))
                    .1
                    .push(index);
            }
        }
    }

    let mut groups: Vec<ShapeGroup> = dev1x_groups
        .into_values()
        .map(|(shift, indices, traces)| ShapeGroup::Device1x {
            shift,
            indices,
            traces: std::sync::Mutex::new(traces),
        })
        .chain(
            host_groups
                .into_values()
                .map(|(shift, indices)| ShapeGroup::Host { shift, indices }),
        )
        .chain(
            generated_groups
                .into_values()
                .map(|(shift, indices)| ShapeGroup::Generated { shift, indices }),
        )
        .collect();
    // Preserve minimum-index order so leading sources start first without
    // clustering the four largest shape groups into the same concurrent wave
    // (which inflates per-stream CUDA scratch pool high-water marks).
    groups.sort_unstable_by_key(ShapeGroup::first_index);

    let effective_waves =
        (parallel && wave_size > 1 && groups.len() > 1).then(|| wave_size.min(4).min(groups.len()));
    let per_group_cap = effective_waves.map_or(batch_temp_budget.min(1usize << 30), |w| {
        (batch_temp_budget / w).min(1usize << 30)
    });
    let run_group = |group: &ShapeGroup| match group {
        ShapeGroup::Device1x {
            shift,
            indices,
            traces,
        } => {
            let traces =
                std::mem::take(&mut *traces.lock().expect("device 1x shape group lock poisoned"));
            let sub_keep: Vec<bool> = indices.iter().map(|&idx| retain_1x[idx]).collect();
            let ldes = pcs.dft.coset_lde_from_device_1x_many(
                traces,
                &sub_keep,
                blowup,
                *shift,
                per_group_cap,
            );
            indices.iter().copied().zip(ldes).collect::<Vec<_>>()
        }
        ShapeGroup::Host { shift, indices } => {
            let mats: Vec<&RowMajorMatrix<Val>> = indices
                .iter()
                .map(|&idx| match &evaluations[idx].1 {
                    TraceSource::Host(m) => m,
                    TraceSource::Generated(_) => unreachable!("filtered to host matrices"),
                })
                .collect();
            let release_all = indices.iter().all(|&idx| !retain_1x[idx]);
            let ldes = pcs.dft.coset_lde_batch_resident_many(
                &mats,
                blowup,
                *shift,
                release_all,
                per_group_cap,
            );
            if !release_all {
                for (&idx, lde) in indices.iter().zip(&ldes) {
                    if !retain_1x[idx] {
                        // SAFETY: construction of this shape group is complete
                        // and `retain_1x[idx]` is false.
                        unsafe { lde.release_trace() };
                    }
                }
            }
            indices.iter().copied().zip(ldes).collect::<Vec<_>>()
        }
        ShapeGroup::Generated { shift, indices } => {
            let generators: Vec<Arc<dyn crate::witness::TraceGenerator<Val>>> = indices
                .iter()
                .map(|&idx| match &evaluations[idx].1 {
                    TraceSource::Generated(generator) => Arc::clone(generator),
                    TraceSource::Host(_) => unreachable!("filtered to generated traces"),
                })
                .collect();
            let ldes = pcs
                .dft
                .generate_coset_lde_many(&generators, blowup, *shift, per_group_cap);
            for (&idx, lde) in indices.iter().zip(&ldes) {
                if !retain_1x[idx] {
                    // SAFETY: construction of this shape group is complete and
                    // `retain_1x[idx]` is false (e.g. header-only Round-1 commit
                    // or zero-lookup circuit).
                    unsafe { lde.release_trace() };
                }
            }
            indices.iter().copied().zip(ldes).collect::<Vec<_>>()
        }
    };
    let placed: Vec<Vec<(usize, CudaLde)>> = if let Some(w) = effective_waves {
        super::bounded_parallel_map(&groups, w, run_group)
    } else {
        groups.iter().map(run_group).collect()
    };
    let mut lde_slots: Vec<Option<CudaLde>> = (0..evaluations.len()).map(|_| None).collect();
    for group in placed {
        for (index, lde) in group {
            lde_slots[index] = Some(lde);
        }
    }
    let ldes: Vec<CudaLde> = lde_slots
        .into_iter()
        .map(|slot| slot.expect("every witness evaluation produced an LDE"))
        .collect();
    let (free_bytes, _) = device_memory_info(device);
    let needed_headroom = super::minimum_free_bytes().saturating_add(merkle_bytes);
    let mut projected_free = free_bytes;
    if projected_free < needed_headroom {
        let mut by_size: Vec<_> = evaluations
            .iter()
            .enumerate()
            .filter_map(|(index, (_, source))| {
                let recoverable =
                    matches!(source, TraceSource::Host(_)) || ldes[index].has_generator();
                (retain_1x[index] && ldes[index].has_device_trace() && recoverable).then_some((
                    index,
                    source
                        .height()
                        .saturating_mul(source.width())
                        .saturating_mul(size_of::<Val>()),
                ))
            })
            .collect();
        by_size.sort_unstable_by_key(|&(_, bytes)| core::cmp::Reverse(bytes));
        for (index, bytes) in by_size {
            if projected_free >= needed_headroom {
                break;
            }
            // SAFETY: construction is synchronous and complete; a host source
            // stays retained below and a generated one regenerates its rows.
            unsafe { ldes[index].release_trace() };
            projected_free = projected_free.saturating_add(bytes);
        }
    }
    let count = ldes.len();
    Constructed {
        resident: ldes.into_iter().map(Some).collect(),
        host: (0..count).map(|_| None).collect(),
        retained: evaluations
            .into_iter()
            .map(|(_, source)| match source {
                TraceSource::Host(matrix) => Some(matrix),
                TraceSource::Generated(_) => None,
            })
            .collect(),
    }
}

/// Builds one LDE at a time when the batch does not fit resident. Each
/// device trace is released after its LDE, and earlier LDEs spill to the
/// host whenever the next one would leave less than `reserve` free.
pub(super) fn construct_bounded<EF: ExtensionField<Val>>(
    pcs: &CudaTwoAdicFriPcs<Val, CudaDft, CudaMmcs, ExtensionMmcs<Val, EF, CudaMmcs>>,
    evaluations: Vec<(TwoAdicMultiplicativeCoset<Val>, TraceSource<Val>)>,
    reserve: usize,
) -> Constructed {
    let device = pcs.dft.device_id();
    let blowup = pcs.fri.log_blowup;
    let mut resident: Vec<Option<CudaLde>> = Vec::with_capacity(evaluations.len());
    let mut host: Vec<Option<RowMajorMatrix<Val>>> = Vec::with_capacity(evaluations.len());
    let mut retained = Vec::with_capacity(evaluations.len());
    for (domain, source) in evaluations {
        let shift = Val::GENERATOR / domain.shift();
        let plan = pcs
            .dft
            .lde_plan(source.height(), source.width(), blowup, shift);
        let needed = source
            .height()
            .saturating_mul(source.width())
            .saturating_mul(8)
            .saturating_mul((1 << blowup) + 1)
            .saturating_add(plan.scratch_bytes())
            .saturating_add(plan.constant_bytes())
            .saturating_add(writer_workspace(&source))
            .saturating_add(state_restore_bytes(&source))
            .saturating_add(reserve);
        // Generator caches go before any LDE spills: they are rebuilt from
        // host seeds on demand, a spilled LDE is uploaded again. A generated
        // source would rebuild a released cache at once, so it releases none.
        if matches!(source, TraceSource::Host(_)) {
            for slot in resident.iter() {
                if device_memory_info(device).0 >= needed {
                    break;
                }
                if let Some(lde) = slot.as_ref() {
                    lde.release_generator_device();
                }
            }
        }
        // Check whether evicting every still-resident stage-1 LDE could satisfy
        // `needed` before spilling earlier LDEs to host memory. When a single
        // matrix exceeds total available + evictable VRAM (for example beside a
        // large resident preprocessed commitment), compute it directly on host
        // without unnecessarily evicting prior matrices.
        let evictable_lde_bytes =
            |resident: &[Option<CudaLde>], host: &[Option<RowMajorMatrix<Val>>]| -> usize {
                resident
                    .iter()
                    .zip(host)
                    .filter_map(|(slot, h)| {
                        h.is_none()
                            .then(|| {
                                slot.as_ref().map(|lde| {
                                    lde.height()
                                        .saturating_mul(lde.width())
                                        .saturating_mul(size_of::<Val>())
                                })
                            })
                            .flatten()
                    })
                    .sum()
            };
        let can_fit_on_device = device_memory_info(device)
            .0
            .saturating_add(evictable_lde_bytes(&resident, &host))
            >= needed;
        if can_fit_on_device {
            for index in 0..resident.len() {
                if device_memory_info(device).0 >= needed {
                    break;
                }
                if host[index].is_none()
                    && let Some(lde) = resident[index].as_ref()
                {
                    host[index] = Some(spill_lde(lde));
                }
            }
        }
        if !can_fit_on_device || device_memory_info(device).0 < needed {
            use super::pcs::CudaPcsDft;

            let is_host = matches!(source, TraceSource::Host(_));
            let height = source.height();
            let matrix = source.materialize();
            let host_lde =
                if let Some(lde) = pcs.dft.try_coset_lde_batch_host(&matrix, blowup, shift) {
                    lde
                } else {
                    // Evict only enough resident LDEs to fit at least one
                    // column panel on GPU before falling back to host CPU NTT.
                    if let Some(min_panel) = pcs.dft.min_panel_host_lde_bytes(height, blowup, shift)
                        && device_memory_info(device).0 < min_panel
                        && device_memory_info(device)
                            .0
                            .saturating_add(evictable_lde_bytes(&resident, &host))
                            >= min_panel
                    {
                        for index in 0..resident.len() {
                            if device_memory_info(device).0 >= min_panel {
                                break;
                            }
                            if host[index].is_none()
                                && let Some(lde) = resident[index].as_ref()
                            {
                                host[index] = Some(spill_lde(lde));
                            }
                        }
                    }
                    pcs.dft.coset_lde_to_host(&matrix, blowup, shift, None).0
                };
            resident.push(None);
            host.push(Some(host_lde));
            retained.push(is_host.then_some(matrix));
            continue;
        }
        pcs.dft
            .prepare_coset_lde_constants(source.height(), blowup, shift);
        let lde = lde_of(pcs, &domain, &source);
        // Both kinds retain a bounded recovery source. Raw device rows need
        // not coexist with later lookup/quotient workspace.
        unsafe { lde.release_trace() };
        resident.push(Some(lde));
        host.push(None);
        retained.push(match source {
            TraceSource::Host(matrix) => Some(matrix),
            TraceSource::Generated(_) => None,
        });
    }
    Constructed {
        resident,
        host,
        retained,
    }
}

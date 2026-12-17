//! The recompute tier of committed LDEs: instead of storing the bit-reversed
//! coset LDE of a trace, a commitment keeps the trace and regenerates any
//! part of the LDE on the GPU when a later phase reads it.
//!
//! With `N = n · 2^b` rows (`b` the log blowup), row `i = k · m + j` of the
//! committed LDE, where `m = n · 2^a` for some `a <= b`, is row `j` of the
//! bit-reversed coset LDE of the trace with `a` added bits and shift
//! `shift · ω_N^{rev_{b-a}(k)}`: `rev_L(k·m + j) = rev_{log m}(j) · 2^{b-a} +
//! rev_{b-a}(k)` and `ω_N^{2^{b-a}} = ω_m`. Block 0 uses the commitment's own
//! shift, so the first `m` rows (the quotient domain, or the trace coset
//! used to interpolate openings) and column panels of the full LDE need no
//! other coset powers. The field is exact, so every regenerated value equals
//! the stored one bit for bit and commitments and proofs do not change.

use std::ops::Range;
use std::sync::{Arc, Mutex, PoisonError};

use p3_field::{
    Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField, batch_multiplicative_inverse,
};
use p3_goldilocks::Goldilocks;
use p3_matrix::{Dimensions, Matrix, dense::RowMajorMatrix};
use p3_util::{log2_strict_usize, reverse_bits_len};

use super::mmcs::{MAX_DEVICE_LEAF_ROW_BYTES, pack_host_matrix_rows};
use super::{
    CudaDft, CudaDigests, CudaLde, CudaMixedMerkleTree, barycentric_sums, device_memory_info,
    extract_column_panel, host_memory_info, memory_diagnostics_enabled, minimum_free_bytes,
    scatter_lde_panel, scatter_lde_panel_rows,
};
use crate::p3_adapter::blake3_simd;
use crate::p3_adapter::domain_blake3::Blake3Domain;
use crate::p3_adapter::spill::STREAM_BLOCK_BYTES;

/// Selects how a committed LDE too large for the device is kept between
/// phases: `stored` keeps it in host memory, `recompute` keeps only the
/// trace and regenerates the LDE on the GPU, and `auto` (the default) picks
/// `recompute` when the stored LDEs would take more than a quarter of the
/// available host memory.
pub(crate) const LDE_STORAGE_ENV: &str = "MULTI_STARK_LDE_STORAGE";

/// LDE heights below this stay stored under the `auto` policy: their host
/// copies are small, and regenerating them costs a launch per access.
/// Environment variable bounding the host bytes of a recomputed
/// commitment's Merkle tree. Taller trees keep only their upper layers and
/// rehash the subtrees an opening needs from regenerated rows. Unset, the
/// bound is a quarter of the available host memory when the commitment is
/// made (cgroup limits included), or [`DEFAULT_RECOMPUTE_TREE_BYTES`] when
/// that is unknown.
pub(crate) const RECOMPUTE_TREE_BYTES_ENV: &str = "MULTI_STARK_RECOMPUTE_TREE_BYTES";

pub(crate) const DEFAULT_RECOMPUTE_TREE_BYTES: usize = 1 << 30;

/// The host byte bound on a recomputed commitment's Merkle tree.
pub(crate) fn recompute_tree_bytes() -> usize {
    #[cfg(test)]
    if let Some(bytes) = RECOMPUTE_TREE_BYTES_OVERRIDE.with(std::cell::Cell::get) {
        return bytes;
    }
    match std::env::var(RECOMPUTE_TREE_BYTES_ENV) {
        Ok(value) => value.trim().parse().unwrap_or_else(|_| {
            panic!("{RECOMPUTE_TREE_BYTES_ENV} must be a non-negative integer, got {value:?}")
        }),
        Err(_) => {
            host_memory_info().map_or(DEFAULT_RECOMPUTE_TREE_BYTES, |(available, _)| available / 4)
        }
    }
}

pub(crate) const AUTO_MIN_RECOMPUTE_LDE_HEIGHT: usize = 1 << 20;

/// LDE height from which materializing a recomputed LDE on the host is
/// reported unconditionally: at this size it can exhaust host memory.
const LOUD_MATERIALIZE_HEIGHT: usize = 1 << 26;

/// Host bytes of one LDE row block hashed on the host at commit time.
const HOST_HASH_BLOCK_BYTES: usize = 8 << 30;

/// Where a commitment keeps an LDE that does not fit on the device when no
/// disk spill is configured. Every choice yields the same commitments and
/// proofs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LdeStorage {
    /// The LDE is kept in host memory.
    Stored,
    /// Only the trace is kept; the GPU regenerates the parts of the LDE each
    /// phase reads.
    Recompute,
    /// `Recompute` for large LDEs when the stored LDEs would take more than
    /// a quarter of the available host memory, `Stored` otherwise.
    Auto,
}

static LDE_STORAGE_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

pub(crate) fn lde_storage_override() -> Option<LdeStorage> {
    match LDE_STORAGE_OVERRIDE.load(std::sync::atomic::Ordering::Acquire) {
        1 => Some(LdeStorage::Stored),
        2 => Some(LdeStorage::Recompute),
        3 => Some(LdeStorage::Auto),
        _ => None,
    }
}

/// Temporarily overrides [`LdeStorage`] across CUDA PCS commitments for the
/// duration of `f`.
pub fn with_lde_storage_override<R>(storage: LdeStorage, f: impl FnOnce() -> R) -> R {
    let encoded = match storage {
        LdeStorage::Stored => 1,
        LdeStorage::Recompute => 2,
        LdeStorage::Auto => 3,
    };
    struct Reset(u8);
    impl Drop for Reset {
        fn drop(&mut self) {
            LDE_STORAGE_OVERRIDE.store(self.0, std::sync::atomic::Ordering::Release);
        }
    }
    let prev = LDE_STORAGE_OVERRIDE.swap(encoded, std::sync::atomic::Ordering::AcqRel);
    let _reset = Reset(prev);
    f()
}

/// Returns the process-effective [`LdeStorage`] policy (scoped override first,
/// then `MULTI_STARK_LDE_STORAGE`, defaulting to [`LdeStorage::Auto`]).
pub fn effective_lde_storage() -> LdeStorage {
    lde_storage_override().unwrap_or_else(lde_storage_from_env)
}

pub(crate) fn lde_storage_from_env() -> LdeStorage {
    match std::env::var(LDE_STORAGE_ENV)
        .ok()
        .as_deref()
        .map(str::trim)
    {
        None | Some("" | "auto") => LdeStorage::Auto,
        Some("stored") => LdeStorage::Stored,
        Some("recompute") => LdeStorage::Recompute,
        Some(other) => {
            panic!("{LDE_STORAGE_ENV} must be `stored`, `recompute` or `auto`, got {other:?}")
        }
    }
}

/// Whether the `auto` policy prefers recomputing over storing
/// `host_lde_bytes` of LDEs in host memory (cgroup aware).
pub(crate) fn auto_prefers_recompute(host_lde_bytes: usize) -> bool {
    host_memory_info().is_some_and(|(available, _)| host_lde_bytes > available / 4)
}

/// Recomputed LDEs materialized in host memory, by any thread.
#[cfg(test)]
pub(crate) static MATERIALIZED: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

/// Makes every LDE row read, by any thread, come from a regenerated row block
/// rather than from the trace by interpolation.
#[cfg(test)]
pub(crate) static FORCE_REGENERATED_ROWS: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// Test-only: refuse to hold traces on the device, so that row blocks
/// upload their traces as when they do not fit.
#[cfg(test)]
pub(crate) static FORCE_NO_TRACE_HOLD: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// Makes the FRI reduction of regenerated LDEs, on any thread, transform
/// every column instead of alpha-combined traces.
#[cfg(test)]
pub(crate) static FORCE_COLUMN_REDUCTION: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// Makes the FRI open treat its device admission as failed.
#[cfg(test)]
pub(crate) static FAIL_FRI_ADMISSION: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

#[cfg(test)]
static MAX_NTT_LOG_OVERRIDE: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

/// Caps [`max_ntt_log`] at `log` until the guard drops, so that small
/// recomputed LDEs take the row-block paths of large ones. Overrides do not
/// nest.
#[cfg(test)]
pub(crate) fn cap_max_ntt_log(log: usize) -> impl Drop {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            MAX_NTT_LOG_OVERRIDE.store(0, std::sync::atomic::Ordering::SeqCst);
        }
    }
    assert!(log > 0);
    MAX_NTT_LOG_OVERRIDE.store(log, std::sync::atomic::Ordering::SeqCst);
    Reset
}

/// The log of the largest transform the recompute tier runs: sppark's
/// compiled domain bounds every NTT.
pub(crate) fn max_ntt_log() -> usize {
    let max = super::sppark::max_log_domain();
    #[cfg(test)]
    {
        let cap = MAX_NTT_LOG_OVERRIDE.load(std::sync::atomic::Ordering::SeqCst);
        if cap != 0 {
            return max.min(cap);
        }
    }
    max
}

/// The most added bits of a transform of a `height`-row trace that stays
/// within [`max_ntt_log`], at most `log_blowup`.
pub(crate) fn max_added_bits(height: usize, log_blowup: usize) -> usize {
    log_blowup.min(max_ntt_log().saturating_sub(log2_strict_usize(height)))
}

/// Whether a committed LDE of a `height`-row trace is too tall for one
/// transform, so that only row blocks of it can be computed.
pub(crate) fn lde_exceeds_ntt_domain(height: usize, log_blowup: usize) -> bool {
    max_added_bits(height, log_blowup) < log_blowup
}

/// The coset shift of row block `block` of `2^log_blowup / 2^added_bits`
/// blocks of a committed LDE over `2^log_lde_height` rows with shift `shift`.
pub(crate) fn block_shift(
    shift: Goldilocks,
    log_lde_height: usize,
    log_blowup: usize,
    added_bits: usize,
    block: usize,
) -> Goldilocks {
    assert!(added_bits <= log_blowup);
    let log_blocks = log_blowup - added_bits;
    assert!(block < (1 << log_blocks), "LDE row block out of range");
    if block == 0 {
        return shift;
    }
    let exponent = reverse_bits_len(block, log_blocks) as u64;
    shift * Goldilocks::two_adic_generator(log_lde_height).exp_u64(exponent)
}

#[cfg(test)]
thread_local! {
    /// Overrides [`recompute_tree_bytes`] for commitments made on this thread.
    pub(crate) static RECOMPUTE_TREE_BYTES_OVERRIDE: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };

    /// Makes every LDE prefix regenerated on this thread go to host memory,
    /// as when it does not fit on the device.
    pub(crate) static FORCE_HOST_PREFIXES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };

    /// Makes the quotient read every regenerated source one coset block at a
    /// time, as when no quotient-domain prefix fits on the device.
    pub(crate) static QUOTIENT_BLOCKS_ONLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };

    /// Makes Auto storage drop every LDE evicted on this thread, whatever
    /// its height.
    pub(crate) static FORCE_DROP_ON_EVICT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };

    /// Forces stage-2 lookup commitment on this thread to keep 1× traces
    /// device-resident as recomputable LDEs even on small matrices.
    pub(crate) static FORCE_DEVICE_TRACES_RECOMPUTE: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };

    /// Forces header-only device hashing on this thread to take the 1×
    /// per-block in-place path even when 2× traces would fit in VRAM.
    pub(crate) static FORCE_HEADER_ONLY_IN_PLACE: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
}

/// A recompute tier for `shifts.len()` committed traces whose LDEs start
/// resident: under recompute storage, or Auto storage for LDEs tall enough
/// to be worth regenerating, an evicted LDE is dropped and later
/// regenerated from its retained host trace or its trace generator instead
/// of being copied to host memory.
pub(crate) fn evict_to_trace_tier(
    dft: &CudaDft,
    shifts: Vec<Goldilocks>,
    log_blowup: usize,
    storage: LdeStorage,
) -> RecomputeTier<RowMajorMatrix<Goldilocks>> {
    if storage == LdeStorage::Stored {
        return RecomputeTier::default();
    }
    let count = shifts.len();
    let dft = dft.clone();
    RecomputeTier::evictable(
        count,
        Box::new(move |index, retained, lde| {
            #[cfg(test)]
            let forced = FORCE_DROP_ON_EVICT.with(std::cell::Cell::get);
            #[cfg(not(test))]
            let forced = false;
            if storage == LdeStorage::Auto
                && !forced
                && lde.height() < AUTO_MIN_RECOMPUTE_LDE_HEIGHT
            {
                return None;
            }
            let trace = match retained {
                Some(trace) => Arc::new(trace.clone()),
                None => {
                    crate::witness::TraceSource::Generated(lde.trace_generator()?).materialize_arc()
                }
            };
            if trace.height() << log_blowup != lde.height() || trace.width() != lde.width() {
                return None;
            }
            Some(RecomputeLde::new(
                dft.clone(),
                trace,
                shifts[index],
                log_blowup,
            ))
        }),
        Box::new(RecomputeLde::materialize),
    )
}

/// Serializes transforms over coset shifts other than a commitment's own,
/// whose cached powers are freed as soon as the transform completes.
static FOREIGN_SHIFT: Mutex<()> = Mutex::new(());

/// Backing storage for a [`RecomputeLde`]'s 1× trace.
#[derive(Clone)]
enum TraceBacking {
    Host(Arc<RowMajorMatrix<Goldilocks>>),
    /// A 1× evaluation-basis trace kept resident on the device (with
    /// `trace_values` populated). Host materialization is deferred to
    /// `host_cache` and only runs if a host fallback or device-headroom
    /// demotion requests it, after which the device handle may be released.
    Device {
        lde: Arc<Mutex<Option<Arc<CudaLde>>>>,
        height: usize,
        width: usize,
        host_cache: Arc<std::sync::OnceLock<Arc<RowMajorMatrix<Goldilocks>>>>,
    },
}

/// A committed LDE regenerated on demand from its trace.
#[derive(Clone)]
pub struct RecomputeLde {
    // Declared before `backing`, whose host memory it registers, so that it
    // is dropped first.
    trace_view: Arc<std::sync::OnceLock<CudaLde>>,
    // The trace on the device while any `DeviceTraceHold` lives, so that
    // regenerated row blocks transform it without uploading it again.
    device_trace: Arc<Mutex<DeviceTraceSlot>>,
    backing: TraceBacking,
    shift: Goldilocks,
    log_blowup: usize,
    /// When `true`, `trace` stores polynomial coefficients already scaled by
    /// `Goldilocks::GENERATOR^r` rather than evaluations on the trace subgroup,
    /// so regeneration runs only a scaled forward NTT without an IDFT.
    shifted_coeffs: bool,
    dft: CudaDft,
    // The rows the last call to `rows` regenerated, shared by clones: an
    // opening asks for the rows Merkle subtrees are rehashed from, then for
    // the opened rows among them.
    recent_rows: Arc<Mutex<std::collections::HashMap<usize, Vec<Goldilocks>>>>,
}

#[derive(Default)]
struct DeviceTraceSlot {
    holders: usize,
    trace: Option<Arc<CudaLde>>,
    shifted: bool,
}

/// Keeps a [`RecomputeLde`]'s trace on the device until dropped.
pub(crate) struct DeviceTraceHold {
    slot: Arc<Mutex<DeviceTraceSlot>>,
}

impl Drop for DeviceTraceHold {
    fn drop(&mut self) {
        let mut slot = self.slot.lock().unwrap_or_else(PoisonError::into_inner);
        slot.holders -= 1;
        if slot.holders == 0 {
            slot.trace = None;
            slot.shifted = false;
        }
    }
}

impl std::fmt::Debug for RecomputeLde {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RecomputeLde")
            .field("trace_height", &self.trace_height())
            .field("width", &self.width())
            .field("shift", &self.shift)
            .field("log_blowup", &self.log_blowup)
            .field("shifted_coeffs", &self.shifted_coeffs)
            .finish_non_exhaustive()
    }
}

impl RecomputeLde {
    pub(crate) fn new(
        dft: CudaDft,
        trace: Arc<RowMajorMatrix<Goldilocks>>,
        shift: Goldilocks,
        log_blowup: usize,
    ) -> Self {
        assert!(trace.height().is_power_of_two());
        assert!(trace.width() > 0);
        Self {
            trace_view: Arc::default(),
            device_trace: Arc::default(),
            backing: TraceBacking::Host(trace),
            shift,
            log_blowup,
            shifted_coeffs: false,
            dft,
            recent_rows: Arc::default(),
        }
    }

    /// Creates a recomputable LDE backed directly by a 1× evaluation-basis
    /// trace already resident on the device (`lde.promote_values_to_trace()`
    /// having been called), avoiding host RAM copies and PCIe uploads.
    pub(crate) fn from_device_trace(
        dft: CudaDft,
        lde: CudaLde,
        shift: Goldilocks,
        log_blowup: usize,
    ) -> Self {
        let height = lde.height();
        let width = lde.width();
        assert!(height.is_power_of_two());
        assert!(width > 0);
        assert!(lde.has_device_trace());
        Self {
            trace_view: Arc::default(),
            device_trace: Arc::default(),
            backing: TraceBacking::Device {
                lde: Arc::new(Mutex::new(Some(Arc::new(lde)))),
                height,
                width,
                host_cache: Arc::default(),
            },
            shift,
            log_blowup,
            shifted_coeffs: false,
            dft,
            recent_rows: Arc::default(),
        }
    }

    pub(crate) fn is_device_backed(&self) -> bool {
        match &self.backing {
            TraceBacking::Host(_) => false,
            TraceBacking::Device { lde, .. } => {
                lde.lock().unwrap_or_else(PoisonError::into_inner).is_some()
            }
        }
    }

    /// Downloads the 1× device-backed trace to host RAM (if not already
    /// cached) and releases the device allocation to reclaim VRAM under
    /// pressure. Returns `true` when a device allocation was freed.
    pub(crate) fn demote_device_to_host(&self) -> bool {
        let TraceBacking::Device {
            lde, host_cache, ..
        } = &self.backing
        else {
            return false;
        };
        let mut guard = lde.lock().unwrap_or_else(PoisonError::into_inner);
        let Some(dev_lde) = guard.as_ref() else {
            return false;
        };
        let _ = host_cache.get_or_init(|| Arc::new(dev_lde.to_row_major_matrix()));
        *guard = None;
        true
    }

    /// Creates a recomputable LDE from polynomial coefficients already shifted
    /// by `Goldilocks::GENERATOR^r` (`row r` holds `g^r · a_r`). Each coset row
    /// block runs a forward bit-reversed NTT after multiplying row `r` by the
    /// block's relative coset shift `δ_k^r`, skipping the inverse NTT entirely.
    pub(crate) fn from_shifted_coeffs(
        dft: CudaDft,
        shifted_coeffs: Arc<RowMajorMatrix<Goldilocks>>,
        log_blowup: usize,
    ) -> Self {
        assert!(shifted_coeffs.height().is_power_of_two());
        assert!(shifted_coeffs.width() > 0);
        Self {
            trace_view: Arc::default(),
            device_trace: Arc::default(),
            backing: TraceBacking::Host(shifted_coeffs),
            shift: Goldilocks::GENERATOR,
            log_blowup,
            shifted_coeffs: true,
            dft,
            recent_rows: Arc::default(),
        }
    }

    pub(crate) fn is_shifted_coeffs(&self) -> bool {
        self.shifted_coeffs
    }

    /// The LDE of another trace (or shifted coefficient matrix) of this one's
    /// height, under the same shift, representation, and blowup.
    pub(crate) fn with_trace(&self, trace: RowMajorMatrix<Goldilocks>) -> Self {
        assert_eq!(trace.height(), self.trace_height());
        if self.shifted_coeffs {
            Self::from_shifted_coeffs(self.dft.clone(), Arc::new(trace), self.log_blowup)
        } else {
            Self::new(
                self.dft.clone(),
                Arc::new(trace),
                self.shift,
                self.log_blowup,
            )
        }
    }

    pub(crate) fn trace(&self) -> &Arc<RowMajorMatrix<Goldilocks>> {
        match &self.backing {
            TraceBacking::Host(trace) => trace,
            TraceBacking::Device {
                lde, host_cache, ..
            } => host_cache.get_or_init(|| {
                let guard = lde.lock().unwrap_or_else(PoisonError::into_inner);
                let dev_lde = guard
                    .as_ref()
                    .expect("device trace present before host demotion");
                Arc::new(dev_lde.to_row_major_matrix())
            }),
        }
    }

    pub(crate) fn into_trace(self) -> Arc<RowMajorMatrix<Goldilocks>> {
        match self.backing {
            TraceBacking::Host(trace) => trace,
            TraceBacking::Device {
                lde, host_cache, ..
            } => Arc::clone(host_cache.get_or_init(|| {
                let guard = lde.lock().unwrap_or_else(PoisonError::into_inner);
                let dev_lde = guard
                    .as_ref()
                    .expect("device trace present before host demotion");
                Arc::new(dev_lde.to_row_major_matrix())
            })),
        }
    }

    /// A handle serving the trace, without LDE values, to kernels that read
    /// only the trace, such as the lookup graph.
    pub(crate) fn trace_view(&self) -> &CudaLde {
        assert!(
            !self.shifted_coeffs,
            "trace_view is only valid for evaluation-basis traces"
        );
        self.trace_view.get_or_init(|| {
            // SAFETY: the view is dropped no later than `self.backing`.
            unsafe { CudaLde::trace_view(self.device_id(), self.trace(), self.log_blowup) }
        })
    }

    pub(crate) fn trace_height(&self) -> usize {
        match &self.backing {
            TraceBacking::Host(trace) => trace.height(),
            TraceBacking::Device { height, .. } => *height,
        }
    }

    /// Device bytes the trace occupies while held.
    pub(crate) fn trace_bytes(&self) -> usize {
        self.trace_height()
            .saturating_mul(self.width())
            .saturating_mul(size_of::<Goldilocks>())
    }

    /// Keeps the trace on the device until the returned hold drops, when it
    /// is already there or fits in `budget` bytes; row blocks regenerated
    /// meanwhile transform it in place of uploading it.
    pub(crate) fn hold_device_trace(&self, budget: usize) -> Option<DeviceTraceHold> {
        if self.is_device_backed() {
            return None;
        }
        #[cfg(test)]
        if FORCE_NO_TRACE_HOLD.load(std::sync::atomic::Ordering::SeqCst) {
            return None;
        }
        let mut slot = self
            .device_trace
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot.trace.is_none() {
            if self.trace_bytes() > budget {
                return None;
            }
            let uploaded = self.dft.upload_trace(self.trace());
            let shifted = if self.shifted_coeffs {
                true
            } else if self.trace_height() >= 2
                && CudaDft::supports_cuda_coset_lde(self.trace_height(), self.width(), 0)
            {
                let plan = self
                    .dft
                    .lde_plan(self.trace_height(), self.width(), 0, self.shift);
                let scratch_needed = plan
                    .scratch_bytes()
                    .saturating_add(plan.constant_bytes())
                    .saturating_add(minimum_free_bytes());
                if device_memory_info(self.device_id()).0 >= scratch_needed {
                    self.dft
                        .trace_to_shifted_coeffs_in_place(&uploaded, self.shift);
                    true
                } else {
                    false
                }
            } else {
                false
            };
            slot.trace = Some(Arc::new(uploaded));
            slot.shifted = shifted;
        }
        slot.holders += 1;
        Some(DeviceTraceHold {
            slot: Arc::clone(&self.device_trace),
        })
    }

    /// Uploads and holds the raw 1× evaluation-basis trace on the device until
    /// dropped (without converting it to shifted coefficients), allowing FRI
    /// interpolation, trace combination, and query openings to reuse one PCIe
    /// transfer across all three passes.
    pub(crate) fn hold_raw_device_trace(&self, budget: usize) -> Option<DeviceTraceHold> {
        if self.shifted_coeffs || self.is_device_backed() {
            return None;
        }
        #[cfg(test)]
        if FORCE_NO_TRACE_HOLD.load(std::sync::atomic::Ordering::SeqCst) {
            return None;
        }
        let mut slot = self
            .device_trace
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some(ref _existing) = slot.trace {
            if slot.shifted {
                return None;
            }
        } else {
            if self.trace_bytes() > budget {
                return None;
            }
            let uploaded = self.dft.upload_trace(self.trace());
            slot.trace = Some(Arc::new(uploaded));
            slot.shifted = false;
        }
        slot.holders += 1;
        Some(DeviceTraceHold {
            slot: Arc::clone(&self.device_trace),
        })
    }

    /// Returns a cloned handle to the raw 1× evaluation-basis device trace if
    /// one is currently held on the device.
    pub(crate) fn raw_device_trace(&self) -> Option<Arc<CudaLde>> {
        if let TraceBacking::Device { lde, .. } = &self.backing
            && let Some(dev_lde) = lde.lock().unwrap_or_else(PoisonError::into_inner).as_ref()
        {
            return Some(Arc::clone(dev_lde));
        }
        let slot = self
            .device_trace
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot.shifted {
            None
        } else {
            slot.trace.as_ref().map(Arc::clone)
        }
    }

    pub(crate) fn height(&self) -> usize {
        self.trace_height() << self.log_blowup
    }

    pub(crate) fn width(&self) -> usize {
        match &self.backing {
            TraceBacking::Host(trace) => trace.width(),
            TraceBacking::Device { width, .. } => *width,
        }
    }

    /// The coset shift of the LDE relative to the trace's domain.
    pub(crate) fn shift(&self) -> Goldilocks {
        self.shift
    }

    pub(crate) fn log_blowup(&self) -> usize {
        self.log_blowup
    }

    /// The most added bits of a regenerated row block: row blocks of the
    /// committed LDE are coset LDEs no taller than [`max_ntt_log`] allows.
    pub(crate) fn max_added_bits(&self) -> usize {
        max_added_bits(self.trace_height(), self.log_blowup)
    }

    /// Largest `added_bits <= self.max_added_bits()` for which at least one
    /// column panel fits in `budget` free device bytes (falling back to `0`).
    pub(crate) fn fit_added_bits(&self, budget: usize) -> usize {
        let mut bits = self.max_added_bits();
        while bits > 0 && self.panel_device_bytes(1, bits) > budget {
            bits -= 1;
        }
        bits
    }

    pub(crate) fn dimensions(&self) -> Dimensions {
        Dimensions {
            width: self.width(),
            height: self.height(),
        }
    }

    pub(crate) fn device_id(&self) -> i32 {
        self.dft.device_id()
    }

    /// Whether both regenerate the same LDE from one shared trace.
    pub(crate) fn same_lde(&self, other: &Self) -> bool {
        let same_backing = match (&self.backing, &other.backing) {
            (TraceBacking::Host(a), TraceBacking::Host(b)) => Arc::ptr_eq(a, b),
            (TraceBacking::Device { lde: a, .. }, TraceBacking::Device { lde: b, .. }) => {
                Arc::ptr_eq(a, b)
            }
            _ => false,
        };
        same_backing
            && self.shift == other.shift
            && self.log_blowup == other.log_blowup
            && self.shifted_coeffs == other.shifted_coeffs
    }

    /// Bytes of the full LDE.
    pub(crate) fn lde_bytes(&self) -> usize {
        self.height()
            .saturating_mul(self.width())
            .saturating_mul(size_of::<Goldilocks>())
    }

    /// Whether a transform of `columns` columns with `added_bits` added bits
    /// can execute in place on a single `1×` device buffer without allocating
    /// a separate trace copy.
    fn uses_in_place_zero_blowup(&self, columns: usize, added_bits: usize) -> bool {
        added_bits == 0
            && !self.shifted_coeffs
            && self.trace_height() >= 2
            && CudaDft::supports_cuda_coset_lde(self.trace_height(), columns, 0)
    }

    /// Device bytes, beyond the `columns`-wide output, that a transform of
    /// `columns` columns with `added_bits` added bits needs.
    fn transform_bytes(&self, columns: usize, added_bits: usize) -> usize {
        let (has_device_hold, held_shifted) = if self.shifted_coeffs {
            (true, true)
        } else {
            let slot = self
                .device_trace
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            (slot.trace.is_some(), slot.shifted)
        };
        if held_shifted {
            let plan = self
                .dft
                .forward_plan(self.trace_height() << added_bits, columns);
            return plan
                .scratch_bytes()
                .saturating_add(minimum_free_bytes())
                .saturating_add(128 << 20);
        }
        let plan = self
            .dft
            .lde_plan(self.trace_height(), columns, added_bits, self.shift);
        let device_resident = self.is_device_backed() || has_device_hold;
        // Unheld `added_bits == 0` transforms run in place on the output buffer
        // at any panel width; full-width resident transforms read directly from
        // the device trace without a gather buffer.
        let extra_trace_bytes = if (!device_resident
            && self.uses_in_place_zero_blowup(columns, added_bits))
            || (columns == self.width() && device_resident)
        {
            0
        } else {
            columns
                .saturating_mul(self.trace_height())
                .saturating_mul(size_of::<Goldilocks>())
        };
        extra_trace_bytes
            .saturating_add(plan.scratch_bytes())
            .saturating_add(plan.constant_bytes())
            .saturating_add(minimum_free_bytes())
            .saturating_add(128 << 20)
    }

    /// Whether a one-column panel of the largest row block of the LDE of a
    /// `height`-row trace with `log_blowup` added bits can be regenerated
    /// within `budget` device bytes.
    pub(crate) fn panel_fits_device(
        dft: &CudaDft,
        height: usize,
        log_blowup: usize,
        shift: Goldilocks,
        budget: usize,
    ) -> bool {
        let added_bits = max_added_bits(height, log_blowup);
        let plan = dft.lde_plan(height, 1, added_bits, shift);
        (height << added_bits)
            .saturating_add(height)
            .saturating_mul(size_of::<Goldilocks>())
            .saturating_add(plan.scratch_bytes())
            .saturating_add(plan.constant_bytes())
            .saturating_add(minimum_free_bytes())
            .saturating_add(128 << 20)
            <= budget
    }

    /// Whether a one-column panel of the largest row block of a shifted-coeff
    /// LDE (`height` rows, `log_blowup` added bits) fits in `budget` device bytes.
    pub(crate) fn panel_fits_device_shifted(
        dft: &CudaDft,
        height: usize,
        log_blowup: usize,
        budget: usize,
    ) -> bool {
        let added_bits = max_added_bits(height, log_blowup);
        let plan = dft.forward_plan(height << added_bits, 1);
        (height << added_bits)
            .saturating_mul(size_of::<Goldilocks>())
            .saturating_add(plan.scratch_bytes())
            .saturating_add(minimum_free_bytes())
            .saturating_add(128 << 20)
            <= budget
    }

    /// The most columns, at least one and at most `max_columns`, whose
    /// transform with `added_bits` added bits needs at most `budget` device
    /// bytes beyond its output.
    fn transform_columns(&self, added_bits: usize, budget: usize, max_columns: usize) -> usize {
        let mut columns = max_columns.max(1);
        while columns > 1 && self.transform_bytes(columns, added_bits) > budget {
            columns = columns * 3 / 4;
        }
        columns
    }

    /// Device bytes needed to regenerate a `columns`-wide panel of
    /// `trace_height << added_bits` rows.
    pub(crate) fn panel_device_bytes(&self, columns: usize, added_bits: usize) -> usize {
        (self.trace_height() << added_bits)
            .saturating_mul(columns)
            .saturating_mul(size_of::<Goldilocks>())
            .saturating_add(self.transform_bytes(columns, added_bits))
    }

    /// The widest column panel of `trace_height << added_bits` rows whose
    /// regeneration fits in `budget` device bytes.
    pub(crate) fn panel_columns(&self, added_bits: usize, budget: usize) -> Option<usize> {
        let per_col_rows = if self.shifted_coeffs {
            self.trace_height() << added_bits
        } else {
            (self.trace_height() << added_bits).saturating_add(self.trace_height())
        };
        let column_bytes = per_col_rows.saturating_mul(size_of::<Goldilocks>());
        let mut columns = (budget / column_bytes.max(1)).clamp(1, self.width());
        while columns > 1 && self.panel_device_bytes(columns, added_bits) > budget {
            columns = columns * 3 / 4;
        }
        (self.panel_device_bytes(columns, added_bits) <= budget).then_some(columns)
    }

    /// Rows `block · m .. (block + 1) · m` of columns `columns` of the
    /// committed LDE, `m = trace_height << added_bits`, resident on the
    /// device without a 1× trace.
    pub(crate) fn block_panel(
        &self,
        added_bits: usize,
        block: usize,
        columns: Range<usize>,
    ) -> CudaLde {
        assert!(columns.start < columns.end && columns.end <= self.width());
        assert!(
            added_bits <= self.max_added_bits(),
            "LDE row block exceeds the transform domain"
        );
        let device_held = if let TraceBacking::Device { lde, .. } = &self.backing {
            lde.lock().unwrap_or_else(PoisonError::into_inner).clone()
        } else {
            None
        };
        let (held, held_shifted) = if let Some(lde) = device_held {
            (Some(lde), false)
        } else {
            let slot = self
                .device_trace
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            (slot.trace.clone(), slot.shifted)
        };
        if self.shifted_coeffs || held_shifted {
            let relative_shift = block_shift(
                Goldilocks::ONE,
                log2_strict_usize(self.height()),
                self.log_blowup,
                added_bits,
                block,
            );
            if let Some(trace) = &held {
                return self.dft.shifted_coeffs_from_device_trace(
                    trace,
                    columns,
                    added_bits,
                    relative_shift,
                );
            }
            let host_trace = self.trace();
            let panel;
            let matrix = if columns.start == 0 && columns.end == self.width() {
                &**host_trace
            } else {
                panel = extract_column_panel(host_trace, columns.start, columns.len());
                &panel
            };
            return self.dft.shifted_coeffs_to_lde_resident_shifted(
                matrix,
                added_bits,
                relative_shift,
            );
        }
        let shift = block_shift(
            self.shift,
            log2_strict_usize(self.height()),
            self.log_blowup,
            added_bits,
            block,
        );
        let compute = || {
            if let Some(trace) = &held {
                return self.dft.coset_lde_from_device_trace(
                    trace,
                    columns.clone(),
                    added_bits,
                    shift,
                );
            }
            let host_trace = self.trace();
            let panel;
            let matrix = if columns.start == 0 && columns.end == self.width() {
                &**host_trace
            } else {
                panel = extract_column_panel(host_trace, columns.start, columns.len());
                &panel
            };
            if self.uses_in_place_zero_blowup(matrix.width(), added_bits) {
                let mut lde = self.dft.upload_trace(matrix);
                lde.demote_trace_to_values();
                self.dft.coset_lde_in_place_batch(
                    &[&lde],
                    self.trace_height(),
                    0,
                    shift,
                    usize::MAX,
                );
                return lde;
            }
            let lde = self.dft.coset_lde_batch_resident(matrix, added_bits, shift);
            // SAFETY: `coset_lde_batch_resident` completed synchronously.
            unsafe { lde.release_trace() };
            lde
        };
        if shift == self.shift {
            return compute();
        }
        let _guard = FOREIGN_SHIFT.lock().unwrap_or_else(PoisonError::into_inner);
        let lde = compute();
        self.dft.forget_coset_shift(self.trace_height(), shift);
        lde
    }

    /// Calls `f(first_column, panel)` for column panels covering every
    /// column of row block `block`, each panel sized to the free device
    /// memory and dropped once the work `f` queued on the calling thread's
    /// stream has completed.
    pub(crate) fn for_each_panel(
        &self,
        added_bits: usize,
        block: usize,
        mut f: impl FnMut(usize, &CudaLde),
    ) {
        let (free, _) = device_memory_info(self.device_id());
        let columns = self.panel_columns(added_bits, free).unwrap_or_else(|| {
            panic!(
                "recomputing an LDE panel of {} rows needs {} free device bytes, {free} available",
                self.trace_height() << added_bits,
                self.panel_device_bytes(1, added_bits),
            )
        });
        if memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] recompute LDE panels: rows={} width={} panel_cols={columns} block={block} free={free}",
                self.trace_height() << added_bits,
                self.width(),
            );
        }
        for start in (0..self.width()).step_by(columns) {
            let end = (start + columns).min(self.width());
            let lde = self.block_panel(added_bits, block, start..end);
            f(start, &lde);
            super::synchronize_calling_stream(self.device_id());
        }
    }

    /// The point of row `index` of the committed LDE: `shift · ω_N^{rev(index)}`.
    fn lde_point(&self, index: usize) -> Goldilocks {
        let log_height = log2_strict_usize(self.height());
        self.shift
            * Goldilocks::two_adic_generator(log_height)
                .exp_u64(reverse_bits_len(index, log_height) as u64)
    }

    /// Discrete logarithm in the `2^log_n`-element two-adic subgroup `H`:
    /// returns `j` with `ω_n^j = point`, requiring `point^{2^log_n} = 1`.
    fn subgroup_log(point: Goldilocks, log_n: usize) -> usize {
        let mut y = point;
        let mut step_inv = Goldilocks::two_adic_generator(log_n).inverse();
        let mut j = 0usize;
        for bit in 0..log_n {
            if y.exp_power_of_2(log_n - 1 - bit) != Goldilocks::ONE {
                j |= 1usize << bit;
                y *= step_inv;
            }
            step_inv = step_inv.square();
        }
        debug_assert_eq!(y, Goldilocks::ONE);
        j
    }

    /// Rows `indices` of the committed LDE interpolated from the trace on the
    /// device, `p(x) = (x^n − 1)/n · Σ_j T_j ω^j / (x − ω^j)`, when that is
    /// cheaper than regenerating the row blocks holding them. Points landing on
    /// the trace subgroup `H` (`x^n = 1`, common for shifted quotient chunks)
    /// are read directly from the corresponding trace row in `O(log² n)` field
    /// operations without falling back to a full NTT.
    pub(crate) fn rows_from_trace(&self, indices: &[usize]) -> Option<Vec<Vec<Goldilocks>>> {
        if self.shifted_coeffs {
            return None;
        }
        #[cfg(test)]
        if FORCE_REGENERATED_ROWS.load(std::sync::atomic::Ordering::SeqCst) {
            return None;
        }
        let mut unique = indices.to_vec();
        unique.sort_unstable();
        unique.dedup();
        let max_interpolated = (16usize << self.log_blowup).max(512);
        if unique.len() > max_interpolated {
            return None;
        }
        let log_trace_height = log2_strict_usize(self.trace_height());
        let inverse_height = Goldilocks::ONE.div_2exp_u64(log_trace_height as u64);
        let mut rows: Vec<Vec<Goldilocks>> = vec![Vec::new(); unique.len()];
        let mut bary_positions = Vec::new();
        let mut bary_points = Vec::new();
        let mut bary_scales = Vec::new();
        for (pos, &index) in unique.iter().enumerate() {
            let point = self.lde_point(index);
            let vanishing = point.exp_power_of_2(log_trace_height) - Goldilocks::ONE;
            if vanishing == Goldilocks::ZERO {
                let row_idx = Self::subgroup_log(point, log_trace_height);
                let row_start = row_idx * self.width();
                let host_trace = self.trace();
                rows[pos] = host_trace.values[row_start..row_start + self.width()]
                    .iter()
                    .map(|v| Goldilocks::from_u64(v.as_canonical_u64()))
                    .collect();
            } else {
                bary_positions.push(pos);
                bary_points.push(point);
                bary_scales.push(vanishing * inverse_height);
            }
        }
        if !bary_points.is_empty() {
            let held_raw = self.raw_device_trace();
            let sums = if let Some(dev_trace) = held_raw.as_deref() {
                barycentric_sums(self.device_id(), Some(dev_trace), None, &bary_points)
            } else if bary_points.len() <= 16
                && self.trace_height().saturating_mul(self.width()) >= (1 << 16)
            {
                barycentric_sums_host(self.trace(), &bary_points)
            } else {
                barycentric_sums(self.device_id(), None, Some(self.trace()), &bary_points)
            };
            for ((pos, sums), scale) in bary_positions.into_iter().zip(sums).zip(bary_scales) {
                rows[pos] = sums
                    .into_iter()
                    .map(|sum| Goldilocks::from_u64((sum * scale).as_canonical_u64()))
                    .collect();
            }
        }
        Some(
            indices
                .iter()
                .map(|index| rows[unique.binary_search(index).expect("deduplicated row")].clone())
                .collect(),
        )
    }

    /// Rows `indices` of the full committed LDE.
    pub(crate) fn rows(&self, indices: &[usize]) -> Vec<Vec<Goldilocks>> {
        if indices.is_empty() {
            return Vec::new();
        }
        assert!(indices.iter().all(|&index| index < self.height()));
        {
            let recent = self
                .recent_rows
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            if indices.iter().all(|index| recent.contains_key(index)) {
                return indices.iter().map(|index| recent[index].clone()).collect();
            }
        }
        if let Some(out) = self.rows_from_trace(indices) {
            *self
                .recent_rows
                .lock()
                .unwrap_or_else(PoisonError::into_inner) =
                indices.iter().copied().zip(out.iter().cloned()).collect();
            return out;
        }
        let added_bits = self.fit_added_bits(device_memory_info(self.device_id()).0);
        let block_rows = self.trace_height() << added_bits;
        let mut out: Vec<Vec<Goldilocks>> = indices
            .iter()
            .map(|_| Vec::with_capacity(self.width()))
            .collect();
        let mut blocks = indices
            .iter()
            .map(|&index| index / block_rows)
            .collect::<Vec<_>>();
        blocks.sort_unstable();
        blocks.dedup();
        for block in blocks {
            let (positions, local): (Vec<usize>, Vec<usize>) = indices
                .iter()
                .enumerate()
                .filter(|&(_, &index)| index / block_rows == block)
                .map(|(position, &index)| (position, index % block_rows))
                .unzip();
            self.for_each_panel(added_bits, block, |_, lde| {
                for (&position, values) in positions.iter().zip(lde.rows(&local)) {
                    out[position].extend(values);
                }
            });
        }
        *self
            .recent_rows
            .lock()
            .unwrap_or_else(PoisonError::into_inner) =
            indices.iter().copied().zip(out.iter().cloned()).collect();
        out
    }

    /// Whether the first `rows` rows of the committed LDE can be regenerated
    /// on the device in one transform within `budget` device bytes.
    pub(crate) fn prefix_fits(&self, rows: usize, budget: usize) -> bool {
        #[cfg(test)]
        if FORCE_HOST_PREFIXES.with(std::cell::Cell::get) {
            return false;
        }
        let added_bits = self.prefix_bits(rows);
        added_bits <= self.max_added_bits()
            && self.panel_device_bytes(self.width(), added_bits) <= budget
    }

    /// The first `rows` rows of the committed LDE on the device, when they
    /// fit in one transform within `budget` device bytes.
    pub(crate) fn prefix_resident(&self, rows: usize, budget: usize) -> Option<CudaLde> {
        self.prefix_fits(rows, budget)
            .then(|| self.block_panel(self.prefix_bits(rows), 0, 0..self.width()))
    }

    /// The first `rows` rows of the committed LDE in host memory.
    pub(crate) fn prefix_host(&self, rows: usize) -> RowMajorMatrix<Goldilocks> {
        let added_bits = self.prefix_bits(rows);
        let max_bits = self.fit_added_bits(device_memory_info(self.device_id()).0);
        if added_bits <= max_bits {
            if self.shifted_coeffs {
                return self
                    .dft
                    .shifted_coeffs_to_lde_to_host(self.trace(), added_bits, None)
                    .0;
            }
            if let TraceBacking::Device { lde, .. } = &self.backing
                && let Some(dev_lde) = lde.lock().unwrap_or_else(PoisonError::into_inner).clone()
            {
                return self
                    .dft
                    .coset_lde_from_device_trace(&dev_lde, 0..self.width(), added_bits, self.shift)
                    .to_row_major_matrix();
            }
            return self
                .dft
                .coset_lde_to_host(self.trace(), added_bits, self.shift, None)
                .0;
        }
        let width = self.width();
        let block_len = (self.trace_height() << max_bits) * width;
        let mut out = RowMajorMatrix::new(Goldilocks::zero_vec(rows * width), width);
        for (block, values) in out.values.chunks_exact_mut(block_len).enumerate() {
            self.for_each_panel(max_bits, block, |start, lde| {
                scatter_lde_panel_rows(values, width, lde, start);
            });
        }
        out
    }

    fn prefix_bits(&self, rows: usize) -> usize {
        assert!(rows.is_power_of_two());
        assert!(rows >= self.trace_height() && rows <= self.height());
        log2_strict_usize(rows / self.trace_height())
    }

    /// The full committed LDE in host memory.
    pub(crate) fn materialize(&self) -> RowMajorMatrix<Goldilocks> {
        #[cfg(test)]
        MATERIALIZED.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        if self.height() >= LOUD_MATERIALIZE_HEIGHT {
            eprintln!(
                "[multi-stark/cuda] WARNING: materializing a recomputed LDE of {} rows x {} columns ({} bytes) in host memory\n{}",
                self.height(),
                self.width(),
                self.lde_bytes(),
                std::backtrace::Backtrace::force_capture()
            );
        } else if memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] materializing recomputed LDE: height={} width={} bytes={}",
                self.height(),
                self.width(),
                self.lde_bytes()
            );
        }
        self.prefix_host(self.height())
    }
}

/// How a committed LDE outside the device is kept.
#[derive(Clone)]
pub(crate) enum CommittedLde {
    Stored(Arc<RowMajorMatrix<Goldilocks>>),
    Recompute(RecomputeLde),
}

impl CommittedLde {
    pub(crate) fn dimensions(&self) -> Dimensions {
        match self {
            Self::Stored(matrix) => matrix.dimensions(),
            Self::Recompute(source) => source.dimensions(),
        }
    }
}

/// Recomputable LDEs of a hybrid commitment, indexed like its matrices, and
/// the conversion to the commitment's matrix type for readers that need a
/// host copy.
pub struct RecomputeTier<M> {
    sources: Vec<Option<RecomputeLde>>,
    materialize: Option<Materialize<M>>,
    // Sources of resident LDEs evicted from the device, which are then
    // regenerated rather than kept in host memory.
    evicted: Vec<std::sync::OnceLock<RecomputeLde>>,
    on_evict: Option<OnEvict<M>>,
}

type Materialize<M> = Box<dyn Fn(&RecomputeLde) -> M + Send + Sync>;

/// Given a matrix index, its retained host trace if any, and its resident
/// LDE, the source to regenerate that LDE from once evicted, or `None` to
/// keep a host copy instead.
pub(crate) type OnEvict<M> =
    Box<dyn Fn(usize, Option<&M>, &CudaLde) -> Option<RecomputeLde> + Send + Sync>;

impl<M> Default for RecomputeTier<M> {
    fn default() -> Self {
        Self {
            sources: Vec::new(),
            materialize: None,
            evicted: Vec::new(),
            on_evict: None,
        }
    }
}

impl<M> RecomputeTier<M> {
    pub(crate) fn new(sources: Vec<Option<RecomputeLde>>, materialize: Materialize<M>) -> Self {
        Self {
            sources,
            materialize: Some(materialize),
            evicted: Vec::new(),
            on_evict: None,
        }
    }

    /// A tier with no sources yet, which gains one for each of its `count`
    /// matrices whose resident LDE `on_evict` lets [`Self::drop_evicted`]
    /// drop.
    pub(crate) fn evictable(
        count: usize,
        on_evict: OnEvict<M>,
        materialize: Materialize<M>,
    ) -> Self {
        Self {
            sources: Vec::new(),
            materialize: Some(materialize),
            evicted: (0..count).map(|_| std::sync::OnceLock::new()).collect(),
            on_evict: Some(on_evict),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.sources.len().max(self.evicted.len())
    }

    pub(crate) fn get(&self, index: usize) -> Option<&RecomputeLde> {
        self.sources
            .get(index)
            .and_then(Option::as_ref)
            .or_else(|| self.evicted.get(index)?.get())
    }

    /// Registers one source, shared by the matrices `slots` that alias
    /// `lde`, to regenerate `lde` from once it is evicted. Returns whether
    /// the LDE may be dropped without a host copy.
    pub(crate) fn drop_evicted(&self, slots: &[usize], trace: Option<&M>, lde: &CudaLde) -> bool {
        let Some(on_evict) = &self.on_evict else {
            return false;
        };
        let Some(&first) = slots.first() else {
            return false;
        };
        if slots.iter().any(|&slot| slot >= self.evicted.len()) {
            return false;
        }
        let Some(source) = on_evict(first, trace, lde) else {
            return false;
        };
        for &slot in slots {
            let _ = self.evicted[slot].set(source.clone());
        }
        true
    }

    pub(crate) fn materialize(&self, index: usize) -> Option<M> {
        let source = self.get(index)?;
        let materialize = self
            .materialize
            .as_ref()
            .expect("recompute tier has no materializer");
        Some(materialize(source))
    }

    pub(crate) fn take_source_trace(&mut self, index: usize) -> Option<RowMajorMatrix<Goldilocks>> {
        let slot = self.sources.get_mut(index)?;
        if slot.as_ref().is_none_or(RecomputeLde::is_shifted_coeffs) {
            return None;
        }
        let trace = slot.take()?.into_trace();
        Some(Arc::try_unwrap(trace).unwrap_or_else(|shared| (*shared).clone()))
    }
}

/// Leaf digests of a Merkle height group whose matrices (in commitment
/// order, possibly repeating one LDE) are all regenerated from traces. The
/// LDE is produced in row blocks as large as the device allows; each block
/// is hashed on the device, or on the host when its rows exceed what the
/// device leaf hasher accepts.
/// Hashes one height group of recomputable LDEs directly into a device-resident
/// [`CudaDigests`] buffer when GPU hashing is available, avoiding host digest
/// allocations and PCIe round trips. Returns `None` when the height group must
/// fall back to host hashing.
pub(crate) fn hash_height_group_device(
    sources: &[&RecomputeLde],
    leaf_domain: Blake3Domain,
) -> Option<CudaDigests> {
    assert!(!sources.is_empty(), "recompute height group is empty");
    let first = sources[0];
    let height = first.height();
    let trace_height = first.trace_height();
    let log_blowup = first.log_blowup();
    let device_id = first.device_id();
    let domain_v6 = match leaf_domain {
        Blake3Domain::Plain => false,
        Blake3Domain::MerkleLeaf => true,
        _ => return None,
    };
    let row_bytes: usize = sources
        .iter()
        .map(|source| source.width() * size_of::<Goldilocks>())
        .sum();
    if row_bytes > MAX_DEVICE_LEAF_ROW_BYTES {
        return None;
    }
    let mut unique: Vec<&RecomputeLde> = Vec::new();
    let slots: Vec<usize> = sources
        .iter()
        .map(|source| {
            unique
                .iter()
                .position(|candidate| candidate.same_lde(source))
                .unwrap_or_else(|| {
                    unique.push(source);
                    unique.len() - 1
                })
        })
        .collect();
    let unique_width: usize = unique.iter().map(|source| source.width()).sum();
    let (free, _) = device_memory_info(device_id);
    let out_digest_bytes = height.saturating_mul(32);
    if free < out_digest_bytes.saturating_add(minimum_free_bytes()) {
        return None;
    }
    let free_after_out = free - out_digest_bytes;
    let block_output_bytes = |bits: usize| {
        (trace_height << bits)
            .saturating_mul(unique_width)
            .saturating_mul(size_of::<Goldilocks>())
    };
    let max_bits = first.max_added_bits();
    let single_col_bytes = |bits: usize| {
        unique
            .iter()
            .map(|source| source.transform_bytes(1, bits))
            .max()
            .unwrap_or(0)
    };
    // Reserve full-width transform scratch when sizing partial holds so
    // `transform_columns` does not fragment unheld traces into narrow
    // host-extracted panels.
    let full_width_scratch = |bits: usize| {
        unique
            .iter()
            .map(|source| source.transform_bytes(source.width(), bits))
            .max()
            .unwrap_or(0)
    };
    let fits = |bits: usize, held: usize| {
        block_output_bytes(bits)
            .saturating_add(single_col_bytes(bits))
            .saturating_add(held)
            <= free_after_out
    };
    let host_trace_bytes: usize = unique
        .iter()
        .filter(|source| !source.is_device_backed())
        .map(|source| source.trace_bytes())
        .sum();
    let held_bits = (log_blowup > 0 && host_trace_bytes > 0)
        .then(|| {
            (0..=max_bits)
                .rev()
                .find(|&bits| fits(bits, host_trace_bytes))
        })
        .flatten()
        .filter(|&bits| bits < log_blowup);
    let added_bits = if let Some(bits) = held_bits {
        bits
    } else {
        let unheld_bits = (0..=max_bits).rev().find(|&bits| fits(bits, 0))?;
        if log_blowup > 0 && host_trace_bytes > 0 && unheld_bits < log_blowup {
            // When not all host traces fit alongside one output block, pick the block
            // width whose partial device holds minimize total PCIe transfer across blocks.
            (0..=unheld_bits)
                .filter(|&bits| fits(bits, 0))
                .min_by_key(|&bits| {
                    let reserve = block_output_bytes(bits)
                        .saturating_add(full_width_scratch(bits))
                        .saturating_add(minimum_free_bytes())
                        .saturating_add(256 << 20);
                    let mut rem = free_after_out.saturating_sub(reserve);
                    let mut held = 0usize;
                    for source in &unique {
                        if !source.is_device_backed() {
                            let bytes = source.trace_bytes();
                            if bytes <= rem {
                                rem -= bytes;
                                held = held.saturating_add(bytes);
                            }
                        }
                    }
                    let blocks_c = 1usize << (log_blowup - bits);
                    let pcie = held.saturating_add(
                        host_trace_bytes
                            .saturating_sub(held)
                            .saturating_mul(blocks_c),
                    );
                    (pcie, blocks_c)
                })
                .unwrap_or(unheld_bits)
        } else {
            unheld_bits
        }
    };
    let holds: Vec<DeviceTraceHold> = if log_blowup > 0 && host_trace_bytes > 0 && added_bits < log_blowup {
        let reserve = out_digest_bytes
            .saturating_add(block_output_bytes(added_bits))
            .saturating_add(if held_bits.is_some() {
                single_col_bytes(added_bits)
            } else {
                full_width_scratch(added_bits)
            })
            .saturating_add(minimum_free_bytes())
            .saturating_add(if held_bits.is_some() { 0 } else { 256 << 20 });
        unique
            .iter()
            .filter_map(|source| {
                let (free_now, _) = device_memory_info(device_id);
                let budget = if held_bits.is_some() {
                    free_now
                        .saturating_sub(out_digest_bytes)
                        .saturating_sub(minimum_free_bytes())
                } else {
                    free_now.saturating_sub(reserve)
                };
                source.hold_device_trace(budget)
            })
            .collect()
    } else {
        Vec::new()
    };
    let block_rows = trace_height << added_bits;
    let blocks = 1usize << (log_blowup - added_bits);
    let dev_digests = CudaDigests::new(device_id, height);
    if memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] recompute commit hash (device): height={height} unique_width={unique_width} row_bytes={row_bytes} block_rows={block_rows} blocks={blocks} held_traces={} free={free}",
            holds.len()
        );
    }
    let mut regenerate_time = std::time::Duration::ZERO;
    let mut hash_time = std::time::Duration::ZERO;
    for block in 0..blocks {
        let regenerate_started = std::time::Instant::now();
        let column_bytes = block_rows * size_of::<Goldilocks>();
        let mut pending_columns = unique_width;
        let mut panels: Vec<Vec<CudaLde>> = Vec::with_capacity(unique.len());
        for source in &unique {
            let mut source_panels = Vec::new();
            let mut start = 0;
            while start < source.width() {
                let (free_now, _) = device_memory_info(device_id);
                let transient_budget =
                    free_now.saturating_sub(pending_columns.saturating_mul(column_bytes));
                let columns =
                    source.transform_columns(added_bits, transient_budget, source.width() - start);
                source_panels.push(source.block_panel(added_bits, block, start..start + columns));
                start += columns;
                pending_columns -= columns;
            }
            panels.push(source_panels);
        }
        regenerate_time += regenerate_started.elapsed();
        let hash_started = std::time::Instant::now();
        let resident: Vec<Option<&CudaLde>> = slots
            .iter()
            .flat_map(|&slot| panels[slot].iter().map(Some))
            .collect();
        let host: Vec<Option<&RowMajorMatrix<Goldilocks>>> = vec![None; resident.len()];
        CudaMixedMerkleTree::hash_hybrid_height_group_into_device(
            device_id,
            &dev_digests,
            block * block_rows,
            &resident,
            &host,
            domain_v6,
        );
        hash_time += hash_started.elapsed();
    }
    drop(holds);
    if memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] recompute commit hash height={height}: regenerate {:.3}s, hash {:.3}s",
            regenerate_time.as_secs_f64(),
            hash_time.as_secs_f64()
        );
    }
    Some(dev_digests)
}

pub(crate) fn hash_height_group(
    sources: &[&RecomputeLde],
    leaf_domain: Blake3Domain,
) -> Vec<[u8; 32]> {
    hash_height_group_with_salt(sources, leaf_domain, None)
}

/// Like [`hash_height_group`], appending the deterministic v6-zk leaf salt
/// derived from `(salt_seed, total_height, global_row)` to each leaf across
/// every coset row block.
pub(crate) fn hash_height_group_salted(
    sources: &[&RecomputeLde],
    leaf_domain: Blake3Domain,
    salt_seed: &[u8; 32],
) -> Vec<[u8; 32]> {
    hash_height_group_with_salt(sources, leaf_domain, Some(salt_seed))
}

enum DeviceHashMode<'a> {
    Standard(bool),
    ZkSalted(&'a [u8; 32]),
}

fn hash_height_group_with_salt(
    sources: &[&RecomputeLde],
    leaf_domain: Blake3Domain,
    salt_seed: Option<&[u8; 32]>,
) -> Vec<[u8; 32]> {
    assert!(!sources.is_empty(), "recompute height group is empty");
    let first = sources[0];
    let height = first.height();
    let trace_height = first.trace_height();
    let log_blowup = first.log_blowup();
    let device_id = first.device_id();
    assert!(sources.iter().all(|source| source.height() == height
        && source.trace_height() == trace_height
        && source.device_id() == device_id));

    let mut unique: Vec<&RecomputeLde> = Vec::new();
    let slots: Vec<usize> = sources
        .iter()
        .map(|source| {
            unique
                .iter()
                .position(|candidate| candidate.same_lde(source))
                .unwrap_or_else(|| {
                    unique.push(source);
                    unique.len() - 1
                })
        })
        .collect();
    let row_bytes: usize = sources
        .iter()
        .map(|source| source.width() * size_of::<Goldilocks>())
        .sum();
    let unique_width: usize = unique.iter().map(|source| source.width()).sum();
    let device_hash = match (leaf_domain, salt_seed) {
        (Blake3Domain::Plain, None) if row_bytes <= MAX_DEVICE_LEAF_ROW_BYTES => {
            Some(DeviceHashMode::Standard(false))
        }
        (Blake3Domain::MerkleLeaf, None) if row_bytes <= MAX_DEVICE_LEAF_ROW_BYTES => {
            Some(DeviceHashMode::Standard(true))
        }
        (Blake3Domain::ZkMerkleLeaf, Some(seed))
            if row_bytes <= super::hiding_mmcs::MAX_DEVICE_LEAF_ROW_BYTES_ZK =>
        {
            Some(DeviceHashMode::ZkSalted(seed))
        }
        _ => None,
    };
    let gpu_hash = device_hash.is_some();

    // Device hashing keeps a whole block of every distinct LDE resident: take
    // the largest block (fewest foreign coset shifts) that fits next to the
    // transform of one column. Host hashing holds a block in host memory
    // instead, so bound it there.
    let (free, _) = device_memory_info(device_id);
    let block_output_bytes = |bits: usize| {
        (trace_height << bits)
            .saturating_mul(unique_width)
            .saturating_mul(size_of::<Goldilocks>())
    };
    let max_bits = first.max_added_bits();
    let fits = |bits: usize, held: usize| {
        let single_column = unique
            .iter()
            .map(|source| source.transform_bytes(1, bits))
            .max()
            .unwrap_or(0);
        block_output_bytes(bits)
            .saturating_add((trace_height << bits).saturating_mul(32))
            .saturating_add(single_column)
            .saturating_add(held)
            <= free
    };
    // Every row block transforms the whole trace of each source: keep the
    // traces on the device across blocks when they fit beside a block, rather
    // than uploading each once per block.
    let trace_bytes: usize = unique
        .iter()
        .filter(|source| !source.is_device_backed())
        .map(|source| source.trace_bytes())
        .sum();
    let held_bits = (gpu_hash && log_blowup > 0 && trace_bytes > 0)
        .then(|| (0..=max_bits).rev().find(|&bits| fits(bits, trace_bytes)))
        .flatten()
        .filter(|&bits| bits < log_blowup);
    let holds: Vec<DeviceTraceHold> = held_bits.map_or_else(Vec::new, |_| {
        unique
            .iter()
            .filter_map(|source| {
                let (free, _) = device_memory_info(device_id);
                source.hold_device_trace(free.saturating_sub(minimum_free_bytes()))
            })
            .collect()
    });
    let added_bits = if gpu_hash {
        held_bits.or_else(|| (0..=max_bits).rev().find(|&bits| fits(bits, 0)))
    } else {
        None
    };
    let gpu_hash = added_bits.is_some();
    let added_bits = added_bits.unwrap_or_else(|| {
        (0..=max_bits)
            .rev()
            .find(|&bits| bits == 0 || block_output_bytes(bits) <= HOST_HASH_BLOCK_BYTES)
            .unwrap_or(0)
    });
    let block_rows = trace_height << added_bits;
    let blocks = 1usize << (log_blowup - added_bits);
    if memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] recompute commit hash: height={height} unique_width={unique_width} row_bytes={row_bytes} block_rows={block_rows} blocks={blocks} gpu_hash={gpu_hash} salted={} held_traces={} free={free}",
            salt_seed.is_some(),
            holds.len()
        );
    }

    let mut digests = vec![[0u8; 32]; height];
    let mut regenerate_time = std::time::Duration::ZERO;
    let mut hash_time = std::time::Duration::ZERO;
    for block in 0..blocks {
        let out = &mut digests[block * block_rows..(block + 1) * block_rows];
        if gpu_hash {
            let regenerate_started = std::time::Instant::now();
            let column_bytes = block_rows * size_of::<Goldilocks>();
            let mut pending_columns = unique_width;
            let mut panels: Vec<Vec<CudaLde>> = Vec::with_capacity(unique.len());
            for source in &unique {
                let mut source_panels = Vec::new();
                let mut start = 0;
                while start < source.width() {
                    let (free, _) = device_memory_info(device_id);
                    let transient_budget = free
                        .saturating_sub(pending_columns.saturating_mul(column_bytes))
                        .saturating_sub(block_rows.saturating_mul(32));
                    let columns = source.transform_columns(
                        added_bits,
                        transient_budget,
                        source.width() - start,
                    );
                    source_panels.push(source.block_panel(
                        added_bits,
                        block,
                        start..start + columns,
                    ));
                    start += columns;
                    pending_columns -= columns;
                }
                panels.push(source_panels);
            }
            regenerate_time += regenerate_started.elapsed();
            let hash_started = std::time::Instant::now();
            let resident: Vec<Option<&CudaLde>> = slots
                .iter()
                .flat_map(|&slot| panels[slot].iter().map(Some))
                .collect();
            let host: Vec<Option<&RowMajorMatrix<Goldilocks>>> = vec![None; resident.len()];
            match device_hash.as_ref().expect("device leaf domain") {
                DeviceHashMode::Standard(domain_v6) => {
                    CudaMixedMerkleTree::hash_hybrid_height_group_into(
                        device_id, &resident, &host, *domain_v6, out,
                    );
                }
                DeviceHashMode::ZkSalted(seed) => {
                    CudaMixedMerkleTree::hash_hybrid_height_group_v6zk_range_into(
                        device_id,
                        &resident,
                        &host,
                        seed,
                        height,
                        block * block_rows,
                        out,
                    );
                }
            }
            hash_time += hash_started.elapsed();
        } else {
            let host_blocks: Vec<RowMajorMatrix<Goldilocks>> = unique
                .iter()
                .map(|source| {
                    let mut block_matrix = RowMajorMatrix::new(
                        Goldilocks::zero_vec(block_rows * source.width()),
                        source.width(),
                    );
                    source.for_each_panel(added_bits, block, |start, lde| {
                        scatter_lde_panel(&mut block_matrix, lde, start);
                    });
                    block_matrix
                })
                .collect();
            let chunk_rows = (STREAM_BLOCK_BYTES / row_bytes.max(size_of::<u64>()))
                .clamp(1, 1 << 14)
                .min(block_rows);
            for start in (0..block_rows).step_by(chunk_rows) {
                let rows = (block_rows - start).min(chunk_rows);
                let packed: Vec<Vec<u8>> = host_blocks
                    .iter()
                    .map(|matrix| pack_host_matrix_rows(matrix, start, rows))
                    .collect();
                let chunk: Vec<(Vec<u8>, usize)> = slots
                    .iter()
                    .map(|&slot| {
                        (
                            packed[slot].clone(),
                            host_blocks[slot].width() * size_of::<Goldilocks>(),
                        )
                    })
                    .collect();
                if let Some(seed) = salt_seed {
                    blake3_simd::hash_raw_multi_rows_salted(
                        &chunk,
                        height,
                        block * block_rows + start,
                        seed,
                        &mut out[start..start + rows],
                        leaf_domain,
                    );
                } else {
                    blake3_simd::hash_raw_multi_rows(
                        &chunk,
                        &mut out[start..start + rows],
                        leaf_domain,
                    );
                }
            }
        }
    }
    drop(holds);
    if gpu_hash && memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] recompute commit hash height={height}: regenerate {:.3}s, hash {:.3}s",
            regenerate_time.as_secs_f64(),
            hash_time.as_secs_f64()
        );
    }
    digests
}

/// Host parallel barycentric sums `Σ_j trace[j, c] · ω^j / (x_q − ω^j)` for
/// small query counts (such as retained-tree spot checks), avoiding pageable
/// PCIe streaming of multi-GB host traces.
fn barycentric_sums_host(
    trace: &RowMajorMatrix<Goldilocks>,
    points: &[Goldilocks],
) -> Vec<Vec<Goldilocks>> {
    let height = trace.height();
    let width = trace.width();
    let q_count = points.len();
    if q_count == 0 {
        return Vec::new();
    }
    let omega = Goldilocks::two_adic_generator(log2_strict_usize(height));
    let chunk_rows = (1usize << 14).min(height);
    let num_chunks = height / chunk_rows;
    let trace_vals = &trace.values;

    let partials: Vec<Vec<Goldilocks>> = {
        use rayon::prelude::{IntoParallelIterator, ParallelIterator};
        (0..num_chunks)
            .into_par_iter()
            .map(|chunk_idx| {
            let start = chunk_idx * chunk_rows;
            let mut omegas = Vec::with_capacity(chunk_rows);
            let mut w = omega.exp_u64(start as u64);
            for _ in 0..chunk_rows {
                omegas.push(w);
                w *= omega;
            }
            let mut weights: Vec<Vec<Goldilocks>> = Vec::with_capacity(q_count);
            for &point in points {
                let denoms: Vec<Goldilocks> = omegas.iter().map(|&oj| point - oj).collect();
                let inv = batch_multiplicative_inverse(&denoms);
                weights.push(
                    omegas
                        .iter()
                        .zip(inv)
                        .map(|(&oj, inv_d)| oj * inv_d)
                        .collect(),
                );
            }
            let mut acc = vec![Goldilocks::ZERO; q_count * width];
            for local_row in 0..chunk_rows {
                let row_slice =
                    &trace_vals[(start + local_row) * width..(start + local_row + 1) * width];
                for q in 0..q_count {
                    let wt = weights[q][local_row];
                    let dst = &mut acc[q * width..(q + 1) * width];
                    for (slot, &val) in dst.iter_mut().zip(row_slice) {
                        *slot += val * wt;
                    }
                }
            }
            acc
        })
        .collect()
    };
    let mut partial = vec![Goldilocks::ZERO; q_count * width];
    for chunk_acc in partials {
        for (dst, src) in partial.iter_mut().zip(chunk_acc) {
            *dst += src;
        }
    }
    partial
        .chunks_exact(width)
        .map(|row| row.to_vec())
        .collect()
}

/// Hashes one height group directly from device-generated 1× traces into a
/// device-resident [`CudaDigests`] buffer without materializing traces or leaf
/// digests in host RAM. Returns `None` when the height group cannot be hashed
/// on the device (e.g. wide rows or insufficient VRAM).
pub(crate) fn hash_header_only_height_group_device(
    dft: &CudaDft,
    items: &[(Goldilocks, &crate::witness::TraceSource<Goldilocks>)],
    log_blowup: usize,
    leaf_domain: Blake3Domain,
) -> Option<CudaDigests> {
    if items.is_empty() {
        return None;
    }
    let trace_height = items[0].1.height();
    let height = trace_height.checked_shl(u32::try_from(log_blowup).ok()?)?;
    let device_id = dft.device_id();
    let domain_v6 = match leaf_domain {
        Blake3Domain::Plain => false,
        Blake3Domain::MerkleLeaf => true,
        _ => return None,
    };
    let total_width: usize = items.iter().map(|(_, s)| s.width()).sum();
    let row_bytes = total_width.checked_mul(size_of::<Goldilocks>())?;
    if row_bytes > MAX_DEVICE_LEAF_ROW_BYTES || trace_height < 2 {
        return None;
    }
    let max_bits = max_added_bits(trace_height, log_blowup);
    if !items.iter().all(|(_, s)| {
        s.height() == trace_height && CudaDft::supports_cuda_coset_lde(trace_height, s.width(), 0)
    }) {
        return None;
    }
    let trace_bytes = trace_height
        .checked_mul(total_width)?
        .checked_mul(size_of::<Goldilocks>())?;
    let out_digest_bytes = height.checked_mul(32)?;
    let max_in_place_scratch = items
        .iter()
        .map(|(shift, s)| {
            let plan = dft.lde_plan(trace_height, s.width(), 0, *shift);
            plan.scratch_bytes().saturating_add(plan.constant_bytes())
        })
        .max()
        .unwrap_or(0);
    let max_gen_workspace = items
        .iter()
        .filter_map(|(_, s)| match s {
            crate::witness::TraceSource::Generated(generator) => {
                let state_bytes = if generator.device_state_resident() {
                    0
                } else {
                    generator.device_state_bytes()
                };
                Some(
                    generator
                        .device_workspace_bytes()
                        .saturating_add(state_bytes),
                )
            }
            crate::witness::TraceSource::Host(_) => None,
        })
        .max()
        .unwrap_or(0);
    let min_block_bytes = trace_bytes
        .saturating_add(out_digest_bytes)
        .saturating_add(max_in_place_scratch.max(max_gen_workspace))
        .saturating_add(minimum_free_bytes())
        .saturating_add(128 << 20);
    let (free_before, _) = device_memory_info(device_id);
    if min_block_bytes > free_before {
        return None;
    }
    #[cfg(test)]
    let force_in_place = FORCE_HEADER_ONLY_IN_PLACE.with(std::cell::Cell::get);
    #[cfg(not(test))]
    let force_in_place = false;
    if force_in_place || trace_bytes.saturating_add(min_block_bytes) > free_before {
        let mut held_traces: Vec<Option<CudaLde>> = Vec::with_capacity(items.len());
        let mut held_count = 0usize;
        let prehold_started = std::time::Instant::now();
        if !force_in_place && log_blowup > 0 {
            let reserve = min_block_bytes.saturating_add(256 << 20);
            for (shift, source) in items {
                let item_bytes = trace_height
                    .saturating_mul(source.width())
                    .saturating_mul(size_of::<Goldilocks>());
                let (free_now, _) = device_memory_info(device_id);
                if item_bytes > free_now.saturating_sub(reserve) {
                    held_traces.push(None);
                    continue;
                }
                let dev_trace = match source {
                    crate::witness::TraceSource::Generated(generator) => {
                        match dft.try_generate_device_trace(generator) {
                            Some(t) => t,
                            None => {
                                held_traces.push(None);
                                continue;
                            }
                        }
                    }
                    crate::witness::TraceSource::Host(matrix) => dft.upload_trace(matrix),
                };
                dft.trace_to_shifted_coeffs_in_place(&dev_trace, *shift);
                held_count += 1;
                held_traces.push(Some(dev_trace));
            }
        } else {
            held_traces.resize_with(items.len(), || None);
        }
        let dev_digests = CudaDigests::new(device_id, height);
        let blocks = 1usize << log_blowup;
        let log_height = log2_strict_usize(height);
        let mut gen_time = prehold_started.elapsed();
        let mut ntt_time = std::time::Duration::ZERO;
        let mut hash_time = std::time::Duration::ZERO;
        for block in 0..blocks {
            let rel_shift = block_shift(Goldilocks::ONE, log_height, log_blowup, 0, block);
            let mut panels: Vec<CudaLde> = Vec::with_capacity(items.len());
            for (idx, (shift, source)) in items.iter().enumerate() {
                if let Some(held) = &held_traces[idx] {
                    let ntt_started = std::time::Instant::now();
                    let panel =
                        dft.shifted_coeffs_from_device_trace(held, 0..held.width(), 0, rel_shift);
                    ntt_time += ntt_started.elapsed();
                    panels.push(panel);
                    continue;
                }
                let gen_started = std::time::Instant::now();
                let mut panel = match source {
                    crate::witness::TraceSource::Generated(generator) => {
                        dft.try_generate_device_trace(generator)?
                    }
                    crate::witness::TraceSource::Host(matrix) => dft.upload_trace(matrix),
                };
                panel.demote_trace_to_values();
                gen_time += gen_started.elapsed();
                let b_shift = block_shift(*shift, log_height, log_blowup, 0, block);
                let ntt_started = std::time::Instant::now();
                if b_shift == *shift {
                    dft.coset_lde_in_place_batch(&[&panel], trace_height, 0, b_shift, usize::MAX);
                } else {
                    let _guard = FOREIGN_SHIFT.lock().unwrap_or_else(PoisonError::into_inner);
                    dft.coset_lde_in_place_batch(&[&panel], trace_height, 0, b_shift, usize::MAX);
                    dft.forget_coset_shift(trace_height, b_shift);
                }
                ntt_time += ntt_started.elapsed();
                panels.push(panel);
            }
            let hash_started = std::time::Instant::now();
            let resident: Vec<Option<&CudaLde>> = panels.iter().map(Some).collect();
            let host: Vec<Option<&RowMajorMatrix<Goldilocks>>> = vec![None; resident.len()];
            CudaMixedMerkleTree::hash_hybrid_height_group_into_device(
                device_id,
                &dev_digests,
                block * trace_height,
                &resident,
                &host,
                domain_v6,
            );
            hash_time += hash_started.elapsed();
        }
        drop(held_traces);
        if memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] header-only recompute hash (1x in-place, held={held_count}/{}) height={height} width={total_width} blocks={blocks}: gen {:.3}s, ntt {:.3}s, hash {:.3}s",
                items.len(),
                gen_time.as_secs_f64(),
                ntt_time.as_secs_f64(),
                hash_time.as_secs_f64(),
            );
        }
        return Some(dev_digests);
    }

    let gen_started = std::time::Instant::now();
    let mut dev_traces: Vec<CudaLde> = Vec::with_capacity(items.len());
    for (shift, source) in items {
        let dev_trace = match source {
            crate::witness::TraceSource::Generated(generator) => {
                dft.try_generate_device_trace(generator)?
            }
            crate::witness::TraceSource::Host(matrix) => dft.upload_trace(matrix),
        };
        dft.trace_to_shifted_coeffs_in_place(&dev_trace, *shift);
        dev_traces.push(dev_trace);
    }
    let dev_digests = CudaDigests::new(device_id, height);
    let (free_after, _) = device_memory_info(device_id);
    let block_fits = |bits: usize| {
        let block_rows = trace_height << bits;
        let out_bytes = block_rows
            .saturating_mul(total_width)
            .saturating_mul(size_of::<Goldilocks>());
        let max_fwd_scratch = items
            .iter()
            .map(|(_, s)| dft.forward_plan(block_rows, s.width()).scratch_bytes())
            .max()
            .unwrap_or(0);
        out_bytes
            .saturating_add(max_fwd_scratch)
            .saturating_add(minimum_free_bytes())
            .saturating_add(128 << 20)
            <= free_after
    };
    let added_bits = (0..=max_bits).rev().find(|&bits| block_fits(bits))?;
    let block_rows = trace_height << added_bits;
    let blocks = 1usize << (log_blowup - added_bits);
    let log_height = log2_strict_usize(height);
    let mut ntt_time = std::time::Duration::ZERO;
    let mut hash_time = std::time::Duration::ZERO;
    let gen_time = gen_started.elapsed();
    for block in 0..blocks {
        let rel_shift = block_shift(Goldilocks::ONE, log_height, log_blowup, added_bits, block);
        let ntt_started = std::time::Instant::now();
        let panels: Vec<CudaLde> = dev_traces
            .iter()
            .map(|trace| {
                dft.shifted_coeffs_from_device_trace(trace, 0..trace.width(), added_bits, rel_shift)
            })
            .collect();
        ntt_time += ntt_started.elapsed();
        let hash_started = std::time::Instant::now();
        let resident: Vec<Option<&CudaLde>> = panels.iter().map(Some).collect();
        let host: Vec<Option<&RowMajorMatrix<Goldilocks>>> = vec![None; resident.len()];
        CudaMixedMerkleTree::hash_hybrid_height_group_into_device(
            device_id,
            &dev_digests,
            block * block_rows,
            &resident,
            &host,
            domain_v6,
        );
        hash_time += hash_started.elapsed();
    }
    drop(dev_traces);
    if memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] header-only recompute hash height={height} width={total_width} blocks={blocks}: gen+idft {:.3}s, fwd {:.3}s, hash {:.3}s",
            gen_time.as_secs_f64(),
            ntt_time.as_secs_f64(),
            hash_time.as_secs_f64(),
        );
    }
    Some(dev_digests)
}

/// Hashes one height group directly from device-generated 1× traces without
/// materializing generated traces into host RAM. Returns `None` when the height
/// group cannot be hashed on the device (e.g. wide rows or insufficient VRAM),
/// letting the caller fall back to host materialization.
pub(crate) fn hash_header_only_height_group(
    dft: &CudaDft,
    items: &[(Goldilocks, &crate::witness::TraceSource<Goldilocks>)],
    log_blowup: usize,
    leaf_domain: Blake3Domain,
) -> Option<Vec<[u8; 32]>> {
    if items.is_empty() {
        return None;
    }
    let trace_height = items[0].1.height();
    let height = trace_height.checked_shl(u32::try_from(log_blowup).ok()?)?;
    let device_id = dft.device_id();
    let domain_v6 = match leaf_domain {
        Blake3Domain::Plain => false,
        Blake3Domain::MerkleLeaf => true,
        _ => return None,
    };
    let total_width: usize = items.iter().map(|(_, s)| s.width()).sum();
    let row_bytes = total_width.checked_mul(size_of::<Goldilocks>())?;
    if row_bytes > MAX_DEVICE_LEAF_ROW_BYTES || trace_height < 2 {
        return None;
    }
    let max_bits = max_added_bits(trace_height, log_blowup);
    if !items.iter().all(|(_, s)| {
        s.height() == trace_height && CudaDft::supports_cuda_coset_lde(trace_height, s.width(), 0)
    }) {
        return None;
    }
    let trace_bytes = trace_height
        .checked_mul(total_width)?
        .checked_mul(size_of::<Goldilocks>())?;
    let max_in_place_scratch = items
        .iter()
        .map(|(shift, s)| {
            let plan = dft.lde_plan(trace_height, s.width(), 0, *shift);
            plan.scratch_bytes().saturating_add(plan.constant_bytes())
        })
        .max()
        .unwrap_or(0);
    let max_gen_workspace = items
        .iter()
        .filter_map(|(_, s)| match s {
            crate::witness::TraceSource::Generated(generator) => {
                let state_bytes = if generator.device_state_resident() {
                    0
                } else {
                    generator.device_state_bytes()
                };
                Some(
                    generator
                        .device_workspace_bytes()
                        .saturating_add(state_bytes),
                )
            }
            crate::witness::TraceSource::Host(_) => None,
        })
        .max()
        .unwrap_or(0);
    let min_block_bytes = trace_bytes
        .saturating_add(trace_height.saturating_mul(32))
        .saturating_add(max_in_place_scratch.max(max_gen_workspace))
        .saturating_add(minimum_free_bytes())
        .saturating_add(128 << 20);
    let (free_before, _) = device_memory_info(device_id);
    if trace_bytes.saturating_add(min_block_bytes) > free_before {
        return None;
    }

    let gen_started = std::time::Instant::now();
    let mut dev_traces: Vec<CudaLde> = Vec::with_capacity(items.len());
    for (shift, source) in items {
        let dev_trace = match source {
            crate::witness::TraceSource::Generated(generator) => {
                dft.try_generate_device_trace(generator)?
            }
            crate::witness::TraceSource::Host(matrix) => dft.upload_trace(matrix),
        };
        dft.trace_to_shifted_coeffs_in_place(&dev_trace, *shift);
        dev_traces.push(dev_trace);
    }
    let (free_after, _) = device_memory_info(device_id);
    let block_fits = |bits: usize| {
        let block_rows = trace_height << bits;
        let out_bytes = block_rows
            .saturating_mul(total_width)
            .saturating_mul(size_of::<Goldilocks>());
        let max_fwd_scratch = items
            .iter()
            .map(|(_, s)| dft.forward_plan(block_rows, s.width()).scratch_bytes())
            .max()
            .unwrap_or(0);
        out_bytes
            .saturating_add(block_rows.saturating_mul(32))
            .saturating_add(max_fwd_scratch)
            .saturating_add(minimum_free_bytes())
            .saturating_add(128 << 20)
            <= free_after
    };
    let added_bits = (0..=max_bits).rev().find(|&bits| block_fits(bits))?;
    let block_rows = trace_height << added_bits;
    let blocks = 1usize << (log_blowup - added_bits);
    let log_height = log2_strict_usize(height);
    let mut digests = vec![[0u8; 32]; height];
    let mut ntt_time = std::time::Duration::ZERO;
    let mut hash_time = std::time::Duration::ZERO;
    let gen_time = gen_started.elapsed();
    for block in 0..blocks {
        let rel_shift = block_shift(Goldilocks::ONE, log_height, log_blowup, added_bits, block);
        let ntt_started = std::time::Instant::now();
        let panels: Vec<CudaLde> = dev_traces
            .iter()
            .map(|trace| {
                dft.shifted_coeffs_from_device_trace(trace, 0..trace.width(), added_bits, rel_shift)
            })
            .collect();
        ntt_time += ntt_started.elapsed();
        let hash_started = std::time::Instant::now();
        let resident: Vec<Option<&CudaLde>> = panels.iter().map(Some).collect();
        let host: Vec<Option<&RowMajorMatrix<Goldilocks>>> = vec![None; resident.len()];
        let out = &mut digests[block * block_rows..(block + 1) * block_rows];
        CudaMixedMerkleTree::hash_hybrid_height_group_into(
            device_id, &resident, &host, domain_v6, out,
        );
        hash_time += hash_started.elapsed();
    }
    drop(dev_traces);
    if memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] header-only recompute hash height={height} width={total_width} blocks={blocks}: gen+idft {:.3}s, fwd {:.3}s, hash {:.3}s",
            gen_time.as_secs_f64(),
            ntt_time.as_secs_f64(),
            hash_time.as_secs_f64(),
        );
    }
    Some(digests)
}

#[cfg(test)]
mod tests {
    use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
    use p3_field::{Field, PrimeField64};
    use p3_matrix::bitrev::BitReversibleMatrix;
    use rand::rngs::SmallRng;
    use rand::{RngExt, SeedableRng};

    use super::*;

    fn random_matrix(seed: u64, height: usize, width: usize) -> RowMajorMatrix<Goldilocks> {
        let mut rng = SmallRng::seed_from_u64(seed);
        RowMajorMatrix::new(
            (0..height * width)
                .map(|_| Goldilocks::from_u64(rng.random::<u64>() % Goldilocks::ORDER_U64))
                .collect(),
            width,
        )
    }

    /// Every row block of a bit-reversed coset LDE is the bit-reversed coset
    /// LDE of the trace with fewer added bits over the block's shift.
    #[test]
    fn lde_row_blocks_are_shifted_coset_ldes() {
        let dft = Radix2DitParallel::<Goldilocks>::default();
        let trace = random_matrix(0x5eed, 64, 3);
        let log_blowup = 3;
        for shift in [Goldilocks::GENERATOR, Goldilocks::GENERATOR.square()] {
            let full = dft
                .coset_lde_batch(trace.clone(), log_blowup, shift)
                .bit_reverse_rows()
                .to_row_major_matrix();
            let log_height = log2_strict_usize(full.height());
            for added_bits in 0..=log_blowup {
                let block_rows = trace.height() << added_bits;
                for block in 0..1 << (log_blowup - added_bits) {
                    let block_shift = block_shift(shift, log_height, log_blowup, added_bits, block);
                    let expected = dft
                        .coset_lde_batch(trace.clone(), added_bits, block_shift)
                        .bit_reverse_rows()
                        .to_row_major_matrix();
                    let width = trace.width();
                    assert_eq!(
                        &full.values[block * block_rows * width..(block + 1) * block_rows * width]
                            .iter()
                            .map(|v| v.as_canonical_u64())
                            .collect::<Vec<_>>(),
                        &expected
                            .values
                            .iter()
                            .map(|v| v.as_canonical_u64())
                            .collect::<Vec<_>>(),
                        "added_bits={added_bits} block={block}"
                    );
                }
            }
        }
    }
}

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

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use p3_goldilocks::Goldilocks;
use p3_matrix::{Dimensions, Matrix, dense::RowMajorMatrix};
use p3_util::{log2_strict_usize, reverse_bits_len};

use super::mmcs::{MAX_DEVICE_LEAF_ROW_BYTES, pack_host_matrix_rows};
use super::v7_mmcs::{CudaV7AsyncHashJob, CudaV7DeviceDigestBuffer, CudaV7MixedMerkleTree};
use super::{
    CudaDft, CudaLde, CudaMixedMerkleTree, barycentric_device_sums, barycentric_sums,
    device_memory_info, extract_column_panel, host_memory_info, memory_diagnostics_enabled,
    minimum_free_bytes, scatter_lde_panel, scatter_lde_panel_rows, vandermonde_device_sums,
    vandermonde_sums,
};
use crate::p3_adapter::blake3_simd;
use crate::p3_adapter::domain_blake2b::{Blake2bDomain, Digest64};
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
                Some(trace) => trace.clone(),
                None => {
                    crate::witness::TraceSource::Generated(lde.trace_generator()?).materialize()
                }
            };
            if trace.height() << log_blowup != lde.height() || trace.width() != lde.width() {
                return None;
            }
            Some(RecomputeLde::new(
                dft.clone(),
                Arc::new(trace),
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

/// Backing 1× trace for a [`RecomputeLde`]: either host RAM (uploaded on
/// demand or held transiently on device) or a trace-only GPU allocation
/// (`CudaLde` with `trace_values != null`, zero PCIe transfers).
#[derive(Clone)]
enum RecomputeTrace {
    Host(Arc<RowMajorMatrix<Goldilocks>>),
    Device(Arc<CudaLde>),
}

/// A committed LDE regenerated on demand from its trace.
#[derive(Clone)]
pub struct RecomputeLde {
    // Declared before `trace`, whose host memory it registers, so that it
    // is dropped first.
    trace_view: Arc<std::sync::OnceLock<CudaLde>>,
    // The trace on the device while any `DeviceTraceHold` lives, so that
    // regenerated row blocks transform it without uploading it again.
    device_trace: Arc<Mutex<DeviceTraceSlot>>,
    // Cached 1x shifted polynomial coefficients (`IDFT(trace)[r] * shift^r`)
    // held while any `ShiftedCoeffsHold` lives (or retained until Stage 2
    // adopts them via `convert_device_trace_to_shifted_coeffs_in_place`), so
    // regenerating `4-8` coset blocks and crossing Stage-1 -> Stage-2/Quotient
    // runs ONLY ONE IDFT per shard!
    shifted_coeffs_cache: Arc<Mutex<ShiftedCoeffsSlot>>,
    /// Adopted `1×` shifted-coefficients `CudaLde` promoted from
    /// `shifted_coeffs_cache` during `convert_device_trace_to_shifted_coeffs_in_place`
    /// (freeing the original evaluation-basis GPU trace immediately).
    device_shifted: Arc<std::sync::OnceLock<Arc<CudaLde>>>,
    trace: RecomputeTrace,
    shift: Goldilocks,
    log_blowup: usize,
    /// When `true`, `trace` stores polynomial coefficients already scaled by
    /// `self.shift^r` rather than evaluations on the trace subgroup, so
    /// regeneration runs only a scaled forward NTT without an IDFT.
    /// Shared across clones so an in-place conversion of a device trace is
    /// observed atomically by every handle aliasing the same buffer.
    shifted_coeffs: Arc<std::sync::atomic::AtomicBool>,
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
        }
    }
}

#[derive(Default)]
struct ShiftedCoeffsSlot {
    holders: usize,
    retained: bool,
    coeffs: Option<Arc<CudaLde>>,
}

/// Keeps a [`RecomputeLde`]'s `1x` shifted polynomial coefficients on the
/// device until dropped so all coset blocks reuse the single IDFT.
pub(crate) struct ShiftedCoeffsHold {
    slot: Arc<Mutex<ShiftedCoeffsSlot>>,
}

impl Drop for ShiftedCoeffsHold {
    fn drop(&mut self) {
        let mut slot = self.slot.lock().unwrap_or_else(PoisonError::into_inner);
        slot.holders -= 1;
        if slot.holders == 0 && !slot.retained {
            slot.coeffs = None;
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
            .field("shifted_coeffs", &self.is_shifted_coeffs())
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
            shifted_coeffs_cache: Arc::default(),
            device_shifted: Arc::default(),
            trace: RecomputeTrace::Host(trace),
            shift,
            log_blowup,
            shifted_coeffs: Arc::new(std::sync::atomic::AtomicBool::new(false)),
            dft,
            recent_rows: Arc::default(),
        }
    }

    /// Creates a recomputable LDE backed directly by a GPU-resident 1× trace
    /// handle (`CudaLde` with `trace_values != null`), eliminating host RAM
    /// copies and PCIe transfers across commit, lookup scan, quotient, and FRI.
    pub(crate) fn from_device_trace(
        dft: CudaDft,
        trace: Arc<CudaLde>,
        shift: Goldilocks,
        log_blowup: usize,
    ) -> Self {
        assert!(trace.height().is_power_of_two());
        assert!(trace.width() > 0);
        assert!(trace.has_device_trace());
        Self {
            trace_view: Arc::default(),
            device_trace: Arc::default(),
            shifted_coeffs_cache: Arc::default(),
            device_shifted: Arc::default(),
            trace: RecomputeTrace::Device(trace),
            shift,
            log_blowup,
            shifted_coeffs: Arc::new(std::sync::atomic::AtomicBool::new(false)),
            dft,
            recent_rows: Arc::default(),
        }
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
            shifted_coeffs_cache: Arc::default(),
            device_shifted: Arc::default(),
            trace: RecomputeTrace::Host(shifted_coeffs),
            shift: Goldilocks::GENERATOR,
            log_blowup,
            shifted_coeffs: Arc::new(std::sync::atomic::AtomicBool::new(true)),
            dft,
            recent_rows: Arc::default(),
        }
    }

    /// Creates a recomputable LDE backed directly by a GPU-resident 1× shifted-
    /// coefficient [`CudaLde`] (`trace_values != null`, `c[r] = a_r * g^r`),
    /// skipping both inverse NTTs and host RAM copies while shrinking VRAM by
    /// `1 << log_blowup`.
    pub(crate) fn from_device_shifted_coeffs(
        dft: CudaDft,
        shifted_coeffs: Arc<CudaLde>,
        log_blowup: usize,
    ) -> Self {
        assert!(shifted_coeffs.height().is_power_of_two());
        assert!(shifted_coeffs.width() > 0);
        assert!(shifted_coeffs.has_device_trace());
        Self {
            trace_view: Arc::default(),
            device_trace: Arc::default(),
            shifted_coeffs_cache: Arc::default(),
            device_shifted: Arc::default(),
            trace: RecomputeTrace::Device(shifted_coeffs),
            shift: Goldilocks::GENERATOR,
            log_blowup,
            shifted_coeffs: Arc::new(std::sync::atomic::AtomicBool::new(true)),
            dft,
            recent_rows: Arc::default(),
        }
    }

    pub(crate) fn is_shifted_coeffs(&self) -> bool {
        self.shifted_coeffs
            .load(std::sync::atomic::Ordering::Acquire)
    }

    /// Returns the backing `1×` host matrix when this [`RecomputeLde`] is
    /// host-backed (`None` when device-backed).
    pub(crate) fn host_trace(&self) -> Option<&RowMajorMatrix<Goldilocks>> {
        match &self.trace {
            RecomputeTrace::Host(m) => Some(m),
            RecomputeTrace::Device(_) => None,
        }
    }

    /// Scratch bytes needed to convert this matrix in place into `1×` shifted
    /// polynomial coefficients.
    pub(crate) fn idft_in_place_scratch_bytes(&self) -> usize {
        let plan = self
            .dft
            .lde_plan(self.trace_height(), self.width(), 0, self.shift);
        plan.scratch_bytes().saturating_add(plan.constant_bytes())
    }

    /// Converts a device-backed `1×` evaluation-basis trace IN PLACE into
    /// shifted polynomial coefficients (`c[r] = IDFT(trace)[r] * g^r`) with
    /// ZERO extra matrix VRAM once evaluation-basis consumers (lookup scans)
    /// have finished. Safe across clones aliasing the same GPU trace.
    pub(crate) fn convert_device_trace_to_shifted_coeffs_in_place(&self) -> bool {
        if self.shift != Goldilocks::GENERATOR {
            return false;
        }
        let RecomputeTrace::Device(dev) = &self.trace else {
            return false;
        };
        if self.is_shifted_coeffs() {
            return true;
        }
        let mut slot = self
            .shifted_coeffs_cache
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if self.is_shifted_coeffs() {
            return true;
        }
        debug_assert_eq!(
            slot.holders, 0,
            "cannot convert RecomputeLde in place while ShiftedCoeffsHold is active"
        );
        slot.retained = false;
        if let Some(cached) = slot.coeffs.take() {
            let _ = self.device_shifted.set(cached);
            self.shifted_coeffs
                .store(true, std::sync::atomic::Ordering::Release);
            // SAFETY: all evaluation-basis consumers (Stage-2 lookup scans)
            // have completed and `self.device_shifted` now serves all shifted-
            // coefficient reads; free the old 1× evaluation trace immediately.
            unsafe { dev.release_trace() };
            return true;
        }
        self.dft.trace_to_shifted_coeffs_in_place(dev, self.shift);
        self.shifted_coeffs
            .store(true, std::sync::atomic::Ordering::Release);
        true
    }

    /// The LDE of another trace (or shifted coefficient matrix) of this one's
    /// height, under the same shift, representation, and blowup.
    pub(crate) fn with_trace(&self, trace: RowMajorMatrix<Goldilocks>) -> Self {
        assert_eq!(trace.height(), self.trace_height());
        if self.is_shifted_coeffs() {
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

    /// Device-backed analogue of [`Self::with_trace`] (zero host roundtrip).
    pub(crate) fn with_device_trace(&self, trace: Arc<CudaLde>) -> Self {
        assert_eq!(trace.height(), self.trace_height());
        if self.is_shifted_coeffs() {
            Self::from_device_shifted_coeffs(self.dft.clone(), trace, self.log_blowup)
        } else {
            Self::from_device_trace(self.dft.clone(), trace, self.shift, self.log_blowup)
        }
    }

    pub(crate) fn trace(&self) -> &Arc<RowMajorMatrix<Goldilocks>> {
        match &self.trace {
            RecomputeTrace::Host(trace) => trace,
            RecomputeTrace::Device(_) => {
                panic!("RecomputeLde::trace() called on device-backed trace")
            }
        }
    }

    pub(crate) fn as_host_trace(&self) -> Option<&Arc<RowMajorMatrix<Goldilocks>>> {
        match &self.trace {
            RecomputeTrace::Host(trace) => Some(trace),
            RecomputeTrace::Device(_) => None,
        }
    }

    pub(crate) fn device_trace_handle(&self) -> Option<&CudaLde> {
        if let Some(shifted) = self.device_shifted.get() {
            return Some(shifted.as_ref());
        }
        match &self.trace {
            RecomputeTrace::Device(dev) => Some(dev),
            RecomputeTrace::Host(_) => None,
        }
    }

    fn active_device_trace_arc(&self) -> Option<Arc<CudaLde>> {
        if let Some(shifted) = self.device_shifted.get() {
            return Some(Arc::clone(shifted));
        }
        match &self.trace {
            RecomputeTrace::Device(dev) => Some(Arc::clone(dev)),
            RecomputeTrace::Host(_) => None,
        }
    }

    pub(crate) fn is_device_backed(&self) -> bool {
        matches!(self.trace, RecomputeTrace::Device(_))
    }

    /// A handle serving the trace, without LDE values, to kernels that read
    /// only the trace, such as the lookup graph.
    pub(crate) fn trace_view(&self) -> &CudaLde {
        assert!(
            !self.is_shifted_coeffs(),
            "trace_view is only valid for evaluation-basis traces"
        );
        match &self.trace {
            RecomputeTrace::Device(dev) => dev,
            RecomputeTrace::Host(host) => self.trace_view.get_or_init(|| {
                // SAFETY: the view is dropped no later than `self.trace`.
                unsafe { CudaLde::trace_view(self.device_id(), host, self.log_blowup) }
            }),
        }
    }

    pub(crate) fn trace_height(&self) -> usize {
        match &self.trace {
            RecomputeTrace::Host(m) => m.height(),
            RecomputeTrace::Device(d) => d.height(),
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
        let host = match &self.trace {
            RecomputeTrace::Device(_) => return None,
            RecomputeTrace::Host(m) => m,
        };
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
            slot.trace = Some(Arc::new(self.dft.upload_trace(host)));
        }
        slot.holders += 1;
        Some(DeviceTraceHold {
            slot: Arc::clone(&self.device_trace),
        })
    }

    /// Computes and caches `1x` shifted polynomial coefficients
    /// (`IDFT(trace)[r] * self.shift^r`) on the GPU until the returned hold
    /// drops, so regenerating `4-8` coset blocks runs ONLY ONE IDFT instead of
    /// `4-8` identical IDFTs!
    pub(crate) fn hold_shifted_coeffs(&self, budget: usize) -> Option<ShiftedCoeffsHold> {
        self.hold_shifted_coeffs_with_retain(budget, None)
    }

    /// Variant of [`Self::hold_shifted_coeffs`] that also retains the cached
    /// `1×` shifted coefficients across `ShiftedCoeffsHold::drop` when this is
    /// a `Generator`-shifted device trace and at least `retain_min_free` bytes
    /// of VRAM remain after caching, allowing a subsequent
    /// [`Self::convert_device_trace_to_shifted_coeffs_in_place`] to adopt them
    /// in 0 ms without a second IDFT.
    pub(crate) fn hold_shifted_coeffs_with_retain(
        &self,
        budget: usize,
        retain_min_free: Option<usize>,
    ) -> Option<ShiftedCoeffsHold> {
        if self.is_shifted_coeffs() {
            return None;
        }
        #[cfg(test)]
        if FORCE_NO_TRACE_HOLD.load(std::sync::atomic::Ordering::SeqCst) {
            return None;
        }
        let mut slot = self
            .shifted_coeffs_cache
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot.coeffs.is_none() {
            let plan = self
                .dft
                .lde_plan(self.trace_height(), self.width(), 0, self.shift);
            let needed = self
                .trace_bytes()
                .saturating_add(plan.scratch_bytes())
                .saturating_add(plan.constant_bytes());
            if needed > budget {
                return None;
            }
            let coeffs = match &self.trace {
                RecomputeTrace::Device(dev) => self.dft.trace_to_shifted_coeffs(dev, self.shift),
                RecomputeTrace::Host(host) => {
                    let uploaded = self.dft.upload_trace(host);
                    self.dft
                        .trace_to_shifted_coeffs_in_place(&uploaded, self.shift);
                    uploaded
                }
            };
            slot.coeffs = Some(Arc::new(coeffs));
        }
        if let Some(min_free) = retain_min_free
            && self.is_device_backed()
            && self.shift == Goldilocks::GENERATOR
        {
            let (free_after, _) = device_memory_info(self.device_id());
            if free_after >= min_free {
                slot.retained = true;
            }
        }
        slot.holders += 1;
        Some(ShiftedCoeffsHold {
            slot: Arc::clone(&self.shifted_coeffs_cache),
        })
    }

    pub(crate) fn height(&self) -> usize {
        self.trace_height() << self.log_blowup
    }

    pub(crate) fn width(&self) -> usize {
        match &self.trace {
            RecomputeTrace::Host(m) => m.width(),
            RecomputeTrace::Device(d) => d.width(),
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
        let same_trace = match (&self.trace, &other.trace) {
            (RecomputeTrace::Host(a), RecomputeTrace::Host(b)) => Arc::ptr_eq(a, b),
            (RecomputeTrace::Device(a), RecomputeTrace::Device(b)) => Arc::ptr_eq(a, b),
            _ => false,
        };
        same_trace
            && self.shift == other.shift
            && self.log_blowup == other.log_blowup
            && self.is_shifted_coeffs() == other.is_shifted_coeffs()
    }

    /// Bytes of the full LDE.
    pub(crate) fn lde_bytes(&self) -> usize {
        self.height()
            .saturating_mul(self.width())
            .saturating_mul(size_of::<Goldilocks>())
    }

    /// Device bytes, beyond the `columns`-wide output, that a transform of
    /// `columns` columns with `added_bits` added bits needs.
    fn transform_bytes(&self, columns: usize, added_bits: usize) -> usize {
        if self.is_shifted_coeffs() {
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
        columns
            .saturating_mul(self.trace_height())
            .saturating_mul(size_of::<Goldilocks>())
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

    /// Raw column-major output + per-stream overhead (excluding the global
    /// `minimum_free_bytes()` reserve, which callers such as `rows_batch`
    /// already subtract once before dividing across parallel streams).
    fn colmajor_panel_raw_bytes(&self, columns: usize, added_bits: usize) -> usize {
        let has_device_shifted = (self.is_shifted_coeffs()
            && (self.is_device_backed()
                || self
                    .device_trace
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .trace
                    .is_some()))
            || self
                .shifted_coeffs_cache
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .coeffs
                .is_some();
        if has_device_shifted {
            return (self.trace_height() << added_bits)
                .saturating_add(64)
                .saturating_mul(columns)
                .saturating_mul(size_of::<Goldilocks>())
                .saturating_add(128 << 20);
        }
        self.panel_device_bytes(columns, added_bits)
            .saturating_sub(minimum_free_bytes())
    }

    /// Widest column panel of [`Self::block_panel_colmajor`] fitting in `budget`
    /// (excluding the global `minimum_free_bytes()` reserve).
    fn colmajor_panel_columns_raw(&self, added_bits: usize, budget: usize) -> Option<usize> {
        let column_bytes = ((self.trace_height() << added_bits) + 64)
            .saturating_mul(size_of::<Goldilocks>());
        let mut columns = (budget / column_bytes.max(1)).clamp(1, self.width());
        while columns > 1 && self.colmajor_panel_raw_bytes(columns, added_bits) > budget {
            columns = columns * 3 / 4;
        }
        (self.colmajor_panel_raw_bytes(columns, added_bits) <= budget).then_some(columns)
    }

    /// The widest column panel of `trace_height << added_bits` rows whose
    /// regeneration fits in `budget` device bytes.
    pub(crate) fn panel_columns(&self, added_bits: usize, budget: usize) -> Option<usize> {
        let per_col_rows = if self.is_shifted_coeffs() {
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
        let is_shifted = self.is_shifted_coeffs();
        let held_coeffs = (!is_shifted)
            .then(|| {
                self.shifted_coeffs_cache
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .coeffs
                    .clone()
            })
            .flatten();
        if let Some(coeffs) = &held_coeffs {
            let relative_shift = block_shift(
                Goldilocks::ONE,
                log2_strict_usize(self.height()),
                self.log_blowup,
                added_bits,
                block,
            );
            return self.dft.shifted_coeffs_from_device_trace(
                coeffs,
                columns,
                added_bits,
                relative_shift,
            );
        }
        let held = self.active_device_trace_arc().or_else(|| {
            self.device_trace
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .trace
                .clone()
        });
        if is_shifted {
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
            let host = self.trace();
            let panel;
            let matrix = if columns.start == 0 && columns.end == self.width() {
                &**host
            } else {
                panel = extract_column_panel(host, columns.start, columns.len());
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
            let host = self.trace();
            let panel;
            let matrix = if columns.start == 0 && columns.end == self.width() {
                &**host
            } else {
                panel = extract_column_panel(host, columns.start, columns.len());
                &panel
            };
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

    /// Fallible variant of [`Self::block_panel_colmajor`] returning `Err(status)`
    /// on CUDA allocation failure (`status == 2`) so `hash_height_group_v7_device`
    /// can cleanly drop back to bounded Lever-3C column-panel streaming instead
    /// of panicking when VRAM is fragmented or co-resident with a large `DeviceRecord`.
    pub(crate) fn try_block_panel_colmajor(
        &self,
        added_bits: usize,
        block: usize,
        columns: Range<usize>,
    ) -> Result<CudaLde, i32> {
        assert!(columns.start < columns.end && columns.end <= self.width());
        assert!(
            added_bits <= self.max_added_bits(),
            "LDE row block exceeds the transform domain"
        );
        let is_shifted = self.is_shifted_coeffs();
        let held_coeffs = (!is_shifted)
            .then(|| {
                self.shifted_coeffs_cache
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .coeffs
                    .clone()
            })
            .flatten();
        if let Some(coeffs) = &held_coeffs {
            let relative_shift = block_shift(
                Goldilocks::ONE,
                log2_strict_usize(self.height()),
                self.log_blowup,
                added_bits,
                block,
            );
            return self.dft.try_shifted_coeffs_from_device_trace_colmajor(
                coeffs,
                columns,
                added_bits,
                relative_shift,
            );
        }
        if is_shifted {
            let held = self.active_device_trace_arc().or_else(|| {
                self.device_trace
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .trace
                    .clone()
            });
            if let Some(trace) = &held {
                let relative_shift = block_shift(
                    Goldilocks::ONE,
                    log2_strict_usize(self.height()),
                    self.log_blowup,
                    added_bits,
                    block,
                );
                return self.dft.try_shifted_coeffs_from_device_trace_colmajor(
                    trace,
                    columns,
                    added_bits,
                    relative_shift,
                );
            }
        }
        Ok(self.block_panel(added_bits, block, columns))
    }

    /// Column-major variant of [`Self::block_panel`]: when backed by device
    /// shifted coefficients (either `self.is_shifted_coeffs()` or a live
    /// `ShiftedCoeffsHold`), outputs a padded column-major [`CudaLde`] directly
    /// with ZERO `panel` scratch allocation and ZERO `scatter_tiles`!
    /// Only for consumers that explicitly support `col_stride > 0` handles
    /// (`v7_hash_leaf_group`, `quotient_eval_regenerated`, `CudaLde::rows`).
    pub(crate) fn block_panel_colmajor(
        &self,
        added_bits: usize,
        block: usize,
        columns: Range<usize>,
    ) -> CudaLde {
        match self.try_block_panel_colmajor(added_bits, block, columns) {
            Ok(lde) => lde,
            Err(status) => {
                super::check_cuda(
                    status,
                    "column-major shifted-coefficients LDE from device trace",
                );
                unreachable!()
            }
        }
    }

    /// Non-panicking variant of [`Self::for_each_panel`]: returns `false` if
    /// even a single column panel cannot fit in currently free device memory.
    pub(crate) fn try_for_each_panel(
        &self,
        added_bits: usize,
        block: usize,
        mut f: impl FnMut(usize, &CudaLde),
    ) -> bool {
        let (free, _) = device_memory_info(self.device_id());
        let safe_budget = free.saturating_mul(3) / 4;
        let Some(columns) = self
            .panel_columns(added_bits, safe_budget)
            .or_else(|| self.panel_columns(added_bits, free))
        else {
            return false;
        };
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
        true
    }

    /// Column-major variant of [`Self::for_each_panel`]: uses
    /// [`Self::block_panel_colmajor`] (in-place NTT, zero `scatter_tiles`) for
    /// consumers that support `col_stride > 0` (e.g. `CudaLde::rows`), strictly
    /// respecting `panel_budget` (so parallel streams never oversubscribe VRAM).
    fn for_each_panel_colmajor_with_budget(
        &self,
        added_bits: usize,
        block: usize,
        panel_budget: usize,
        mut f: impl FnMut(usize, &CudaLde),
    ) {
        let (free, _) = device_memory_info(self.device_id());
        let safe_budget = panel_budget.min(free.saturating_mul(3) / 4);
        let mut columns = self
            .colmajor_panel_columns_raw(added_bits, safe_budget)
            .or_else(|| self.colmajor_panel_columns_raw(added_bits, free))
            .unwrap_or(1);
        // When host-backed (`RecomputeTrace::Host`), `block_panel` calls
        // `extract_column_panel` whenever `columns < self.width()`. Cap host
        // scratch panels to `<= 2 GiB` so high-RAM instances never spike RSS.
        if !self.is_device_backed() && columns < self.width() {
            let col_host_bytes = self
                .trace_height()
                .saturating_mul(size_of::<Goldilocks>())
                .max(1);
            let max_host_cols = (2usize << 30) / col_host_bytes;
            columns = columns.min(max_host_cols.max(1));
        }
        for start in (0..self.width()).step_by(columns) {
            let end = (start + columns).min(self.width());
            let lde = self.block_panel_colmajor(added_bits, block, start..end);
            f(start, &lde);
            super::synchronize_calling_stream(self.device_id());
        }
    }

    /// Calls `f(first_column, panel)` for column panels covering every
    /// column of row block `block`, each panel sized to the free device
    /// memory and dropped once the work `f` queued on the calling thread's
    /// stream has completed.
    pub(crate) fn for_each_panel(
        &self,
        added_bits: usize,
        block: usize,
        f: impl FnMut(usize, &CudaLde),
    ) {
        if !self.try_for_each_panel(added_bits, block, f) {
            let (free, _) = device_memory_info(self.device_id());
            panic!(
                "recomputing an LDE panel of {} rows needs {} free device bytes, {free} available",
                self.trace_height() << added_bits,
                self.panel_device_bytes(1, added_bits),
            );
        }
    }

    /// The point of row `index` of the committed LDE: `shift · ω_N^{rev(index)}`.
    fn lde_point(&self, index: usize) -> Goldilocks {
        let log_height = log2_strict_usize(self.height());
        self.shift
            * Goldilocks::two_adic_generator(log_height)
                .exp_u64(reverse_bits_len(index, log_height) as u64)
    }

    /// Rows `indices` of the committed LDE evaluated directly from the 1×
    /// trace (or 1× shifted coefficients) on the device when cheaper than
    /// regenerating coset blocks via NTT. Crossover on Blackwell is ~256
    /// unique rows: `drop = 0` openings (`<= 187` queries) hit Vandermonde
    /// directly (`~30 ms`), whereas `drop = 2..3` truncated-tree openings
    /// (`748..1496` subtree rows) regenerate blocks via GPU NTT + gather
    /// (`~10×` faster than `O(Q * N * W)` Vandermonde on `H = 2^25`).
    fn rows_from_trace(&self, indices: &[usize]) -> Option<Vec<Vec<Goldilocks>>> {
        #[cfg(test)]
        if FORCE_REGENERATED_ROWS.load(std::sync::atomic::Ordering::SeqCst) {
            return None;
        }
        let mut unique = indices.to_vec();
        unique.sort_unstable();
        unique.dedup();
        // With 2D SMEM-tiled barycentric (`barycentric_accumulate_tiled_kernel`)
        // and coalesced `TILE_C=64` col-major Vandermonde, direct evaluation
        // beats full 8-block NTT regeneration up to `128 << lb` (1,024 rows at
        // `lb=3`), keeping `drop_levels = 1..2` (374–748 unique query rows on
        // `H = 2^22..2^25` shards) out of the 8-block NTT fallback with ZERO
        // temporary LDE VRAM.
        let max_direct_rows = 128usize << self.log_blowup;
        let coset_subtrees = self
            .is_shifted_coeffs()
            .then(|| {
                self.device_trace_handle()
                    .and_then(|_| detect_coset_subtrees(&unique, self.trace_height()))
            })
            .flatten();
        if unique.len() > max_direct_rows && coset_subtrees.is_none() {
            return None;
        }
        if self.is_shifted_coeffs() {
            let log_height = log2_strict_usize(self.height());
            let omega_n = Goldilocks::two_adic_generator(log_height);
            if let (Some((coset_size, bases)), Some(dev)) =
                (coset_subtrees, self.device_trace_handle())
                && let Some(mut batch) = eval_coset_vandermonde_batch(
                    self.device_id(),
                    &[dev],
                    log_height,
                    omega_n,
                    &bases,
                    coset_size,
                )
            {
                let rows = batch.pop().unwrap();
                return Some(
                    indices
                        .iter()
                        .map(|index| {
                            rows[unique.binary_search(index).expect("deduplicated row")].clone()
                        })
                        .collect(),
                );
            }
            if unique.len() > max_direct_rows {
                return None;
            }
            let u_points: Vec<Goldilocks> = unique
                .iter()
                .map(|&index| omega_n.exp_u64(reverse_bits_len(index, log_height) as u64))
                .collect();
            let rows = if let Some(dev) = self.device_trace_handle() {
                vandermonde_device_sums(self.device_id(), dev, &u_points)
            } else {
                vandermonde_sums(self.device_id(), self.trace(), &u_points)
            };
            return Some(
                indices
                    .iter()
                    .map(|index| {
                        rows[unique.binary_search(index).expect("deduplicated row")].clone()
                    })
                    .collect(),
            );
        }
        let log_trace_height = log2_strict_usize(self.trace_height());
        let points: Vec<Goldilocks> = unique.iter().map(|&index| self.lde_point(index)).collect();
        let inverse_height = Goldilocks::ONE.div_2exp_u64(log_trace_height as u64);
        let scales = points
            .iter()
            .map(|point| {
                let vanishing = point.exp_power_of_2(log_trace_height) - Goldilocks::ONE;
                (vanishing != Goldilocks::ZERO).then(|| vanishing * inverse_height)
            })
            .collect::<Option<Vec<_>>>()?;
        let sums = if let Some(dev) = self.device_trace_handle() {
            barycentric_device_sums(self.device_id(), dev, &points)
        } else {
            barycentric_sums(self.device_id(), self.trace(), &points)
        };
        let rows: Vec<Vec<Goldilocks>> = sums
            .into_iter()
            .zip(scales)
            .map(|(sums, scale)| {
                sums.into_iter()
                    .map(|sum| Goldilocks::from_u64((sum * scale).as_canonical_u64()))
                    .collect()
            })
            .collect();
        Some(
            indices
                .iter()
                .map(|index| rows[unique.binary_search(index).expect("deduplicated row")].clone())
                .collect(),
        )
    }

    /// Evaluates `indices` across multiple same-height [`RecomputeLde`] sources
    /// in one batched pass: device-backed sources sharing `(device_id, height,
    /// trace_height, shifted_coeffs, shift)` compute barycentric/Vandermonde
    /// weights ONCE per row chunk instead of once per matrix (eliminating
    /// ~40× redundant weight kernels during FRI `in_open`).
    pub(crate) fn rows_batch(
        sources: &[&RecomputeLde],
        indices: &[usize],
    ) -> Vec<Vec<Vec<Goldilocks>>> {
        if sources.is_empty() {
            return Vec::new();
        }
        if indices.is_empty() {
            return vec![Vec::new(); sources.len()];
        }
        let mut results: Vec<Option<Vec<Vec<Goldilocks>>>> = vec![None; sources.len()];
        let mut unique = indices.to_vec();
        unique.sort_unstable();
        unique.dedup();

        // Group cache-missed device-backed direct-eval sources by identical
        // weight table `(device_id, height, trace_height, shifted_coeffs, shift)`.
        #[allow(clippy::type_complexity)]
        let mut device_groups: std::collections::BTreeMap<
            (i32, usize, usize, bool, u64),
            Vec<usize>,
        > = std::collections::BTreeMap::new();
        for (pos, source) in sources.iter().enumerate() {
            assert!(indices.iter().all(|&index| index < source.height()));
            {
                let recent = source
                    .recent_rows
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner);
                if indices.iter().all(|index| recent.contains_key(index)) {
                    results[pos] = Some(indices.iter().map(|index| recent[index].clone()).collect());
                    continue;
                }
            }
            #[cfg(test)]
            let force_regen = FORCE_REGENERATED_ROWS.load(std::sync::atomic::Ordering::SeqCst);
            #[cfg(not(test))]
            let force_regen = false;
            let max_direct_rows = 128usize << source.log_blowup;
            let eligible_coset = source.is_shifted_coeffs()
                && detect_coset_subtrees(&unique, source.trace_height()).is_some();
            if !force_regen
                && (unique.len() <= max_direct_rows || eligible_coset)
                && source.device_trace_handle().is_some()
            {
                let key = (
                    source.device_id(),
                    source.height(),
                    source.trace_height(),
                    source.is_shifted_coeffs(),
                    source.shift.as_canonical_u64(),
                );
                device_groups.entry(key).or_default().push(pos);
            }
        }

        for ((device_id, height, trace_height, shifted_coeffs, _), group_positions) in device_groups {
            if group_positions.is_empty() {
                continue;
            }
            let first = sources[group_positions[0]];
            let traces: Vec<&CudaLde> = group_positions
                .iter()
                .map(|&pos| {
                    sources[pos]
                        .device_trace_handle()
                        .expect("device trace handle")
                })
                .collect();
            let max_direct_rows = 128usize << first.log_blowup;
            let batch_unique: Option<Vec<Vec<Vec<Goldilocks>>>> = if shifted_coeffs {
                let log_height = log2_strict_usize(height);
                let omega_n = Goldilocks::two_adic_generator(log_height);
                if let Some((coset_size, bases)) = detect_coset_subtrees(&unique, trace_height)
                    && let Some(expanded) = eval_coset_vandermonde_batch(
                        device_id, &traces, log_height, omega_n, &bases, coset_size,
                    )
                {
                    Some(expanded)
                } else if unique.len() <= max_direct_rows {
                    let u_points: Vec<Goldilocks> = unique
                        .iter()
                        .map(|&index| omega_n.exp_u64(reverse_bits_len(index, log_height) as u64))
                        .collect();
                    Some(super::vandermonde_device_sums_batch(
                        device_id, &traces, &u_points,
                    ))
                } else {
                    None
                }
            } else {
                let log_trace_height = log2_strict_usize(trace_height);
                let points: Vec<Goldilocks> =
                    unique.iter().map(|&index| first.lde_point(index)).collect();
                let inverse_height = Goldilocks::ONE.div_2exp_u64(log_trace_height as u64);
                let scales = points
                    .iter()
                    .map(|point| {
                        let vanishing = point.exp_power_of_2(log_trace_height) - Goldilocks::ONE;
                        (vanishing != Goldilocks::ZERO).then(|| vanishing * inverse_height)
                    })
                    .collect::<Option<Vec<_>>>();
                scales.map(|scales| {
                    super::barycentric_device_sums_batch(device_id, &traces, &points)
                        .into_iter()
                        .map(|mat_sums| {
                            mat_sums
                                .into_iter()
                                .zip(&scales)
                                .map(|(sums, &scale)| {
                                    sums.into_iter()
                                        .map(|sum| {
                                            Goldilocks::from_u64((sum * scale).as_canonical_u64())
                                        })
                                        .collect()
                                })
                                .collect()
                        })
                        .collect()
                })
            };
            if let Some(batch_unique) = batch_unique {
                for (&pos, rows_unique) in group_positions.iter().zip(batch_unique) {
                    let out: Vec<Vec<Goldilocks>> = indices
                        .iter()
                        .map(|index| {
                            rows_unique[unique.binary_search(index).expect("deduplicated row")]
                                .clone()
                        })
                        .collect();
                    *sources[pos]
                        .recent_rows
                        .lock()
                        .unwrap_or_else(PoisonError::into_inner) =
                        indices.iter().copied().zip(out.iter().cloned()).collect();
                    results[pos] = Some(out);
                }
            }
        }

        let missing: Vec<usize> = (0..sources.len())
            .filter(|&pos| results[pos].is_none())
            .collect();
        // Only parallelize column-panel NTT openings across multiple streams
        // when every source is device-backed: host-backed sources run
        // sequentially with the full VRAM budget so `full_panel_fits` stays
        // true (zero `extract_column_panel` temporary host copies!).
        let all_device_backed = missing
            .iter()
            .all(|&pos| sources[pos].is_device_backed());
        if missing.len() >= 2 && all_device_backed {
            let device_id = sources[missing[0]].device_id();
            let same_dev = missing.iter().all(|&pos| sources[pos].device_id() == device_id);
            let max_min_need = missing
                .iter()
                .map(|&pos| {
                    let s = sources[pos];
                    s.colmajor_panel_raw_bytes(s.width(), 0)
                        .saturating_add(256usize << 20)
                })
                .max()
                .unwrap_or(0);
            let (free_now, _) = device_memory_info(device_id);
            let usable = free_now.saturating_sub(minimum_free_bytes());
            let par_streams = if same_dev && max_min_need > 0 {
                (usable / max_min_need).min(4).min(missing.len())
            } else {
                1
            };
            if par_streams >= 2 {
                let per_stream_budget = (usable / par_streams).saturating_mul(3) / 4;
                let mut order = missing;
                order.sort_unstable_by_key(|&pos| core::cmp::Reverse(sources[pos].width()));
                let built: Vec<(usize, Vec<Vec<Goldilocks>>)> =
                    super::bounded_parallel_map(&order, par_streams, |&pos| {
                        (pos, sources[pos].rows_with_budget(indices, per_stream_budget))
                    });
                for (pos, mat_rows) in built {
                    results[pos] = Some(mat_rows);
                }
            } else {
                for pos in missing {
                    results[pos] = Some(sources[pos].rows(indices));
                }
            }
        } else {
            for pos in missing {
                results[pos] = Some(sources[pos].rows(indices));
            }
        }
        results.into_iter().map(Option::unwrap).collect()
    }

    /// Clears cached subtree rows once a commitment's `open_multi_batch` is
    /// complete so multi-commitment openings do not accumulate host RAM.
    pub(crate) fn clear_recent_rows(&self) {
        let mut recent = self
            .recent_rows
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        recent.clear();
        recent.shrink_to_fit();
    }

    /// Rows `indices` of the full committed LDE.
    pub(crate) fn rows(&self, indices: &[usize]) -> Vec<Vec<Goldilocks>> {
        let budget = device_memory_info(self.device_id())
            .0
            .saturating_sub(minimum_free_bytes())
            .saturating_mul(2)
            / 3;
        self.rows_with_budget(indices, budget)
    }

    fn rows_with_budget(&self, indices: &[usize], block_budget: usize) -> Vec<Vec<Goldilocks>> {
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
        // Prefer the largest `added_bits` where the FULL matrix fits in
        // `block_budget` (zero column-panel splitting and zero parallel OOM),
        // falling back to column-panel splitting at `added_bits = 0` only when
        // even a 1x block exceeds `block_budget`.
        let max_bits = self.max_added_bits();
        let (added_bits, full_panel_fits) = (0..=max_bits)
            .rev()
            .find(|&bits| self.colmajor_panel_raw_bytes(self.width(), bits) <= block_budget)
            .map_or((0, false), |bits| (bits, true));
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
        let coeff_hold = if blocks.len() > 1 && !self.is_shifted_coeffs() {
            self.hold_shifted_coeffs(block_budget / 2)
        } else {
            None
        };
        for block in blocks {
            let (positions, local): (Vec<usize>, Vec<usize>) = indices
                .iter()
                .enumerate()
                .filter(|&(_, &index)| index / block_rows == block)
                .map(|(position, &index)| (position, index % block_rows))
                .unzip();
            if full_panel_fits {
                let lde = self.block_panel_colmajor(added_bits, block, 0..self.width());
                for (&position, values) in positions.iter().zip(lde.rows(&local)) {
                    out[position].extend(values);
                }
            } else {
                self.for_each_panel_colmajor_with_budget(added_bits, block, block_budget, |_, lde| {
                    for (&position, values) in positions.iter().zip(lde.rows(&local)) {
                        out[position].extend(values);
                    }
                });
            }
        }
        drop(coeff_hold);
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
        if added_bits <= max_bits
            && let RecomputeTrace::Host(host) = &self.trace
        {
            if self.is_shifted_coeffs() {
                return self
                    .dft
                    .shifted_coeffs_to_lde_to_host(host, added_bits, None)
                    .0;
            }
            return self
                .dft
                .coset_lde_to_host(host, added_bits, self.shift, None)
                .0;
        }
        let block_bits = added_bits.min(max_bits);
        let width = self.width();
        let block_len = (self.trace_height() << block_bits) * width;
        let mut out = RowMajorMatrix::new(
            crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(rows * width),
            width,
        );
        for (block, values) in out.values.chunks_exact_mut(block_len).enumerate() {
            self.for_each_panel(block_bits, block, |start, lde| {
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
}

/// Leaf digests of a Merkle height group whose matrices (in commitment
/// order, possibly repeating one LDE) are all regenerated from traces. The
/// LDE is produced in row blocks as large as the device allows; each block
/// is hashed on the device, or on the host when its rows exceed what the
/// device leaf hasher accepts.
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
            .saturating_add(64)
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
    let trace_bytes: usize = unique.iter().map(|source| source.trace_bytes()).sum();
    let held_bits = (gpu_hash && log_blowup > 0)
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

    let mut digests = crate::hugepage::alloc_hugepage_zeroed_digests(height);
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
                        crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(
                            block_rows * source.width(),
                        ),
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

/// Protocol `v7` / `v7-zk` (`BLAKE2b-512`, `64 B` digests) direct-to-GPU leaf
/// hashing of a Merkle height group whose matrices are regenerated from 1×
/// traces:
///   1. Allocates ONE GPU [`CudaV7DeviceDigestBuffer`] (`2 * height` capacity
///      when `full_tree_capacity == true` so [`CudaV7MixedMerkleTree::from_hybrid_device`]
///      takes ownership zero-copy, eliminating 1–4 GiB host digest roundtrips!).
///   2. Caches 1× IDFT (`ShiftedCoeffsHold`) across coset blocks when `blocks > 1`
///      and VRAM permits (cutting NTT work nearly in half!).
///   3. Overlaps `sppark` NTT (block `b+1`) with `BLAKE2b-512` hashing (block `b`)
///      across 2 CUDA streams when 2 blocks fit in VRAM.
///   4. Streams column panels (`panel_words % 16 == 0`) through the same GPU
///      digest buffer whenever even a single `1×` coset block of all matrices
///      exceeds free VRAM (Lever 3C: `ld = 22..24` in `< 45 GiB` VRAM, zero
///      panics and zero CPU fallback!).
pub(crate) fn hash_height_group_v7_device(
    sources: &[&RecomputeLde],
    leaf_domain: Blake2bDomain,
    salt_seed: Option<&[u8; 32]>,
    full_tree_capacity: bool,
) -> Result<CudaV7DeviceDigestBuffer, String> {
    if sources.is_empty() {
        return Err("v7 recompute height group is empty".into());
    }
    let first = sources[0];
    let height = first.height();
    let trace_height = first.trace_height();
    let log_blowup = first.log_blowup();
    let device_id = first.device_id();
    assert!(sources.iter().all(|source| source.height() == height
        && source.trace_height() == trace_height
        && source.device_id() == device_id));

    let capacity_rows = if full_tree_capacity {
        height
            .checked_mul(2)
            .ok_or_else(|| "v7 device digest buffer capacity overflow".to_string())?
    } else {
        height
    };
    let mut digest_buf = CudaV7DeviceDigestBuffer::try_new(device_id, height, capacity_rows)?;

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
    let total_words: usize = sources.iter().map(|source| source.width()).sum();

    let (free_after_buf, _) = device_memory_info(device_id);
    let safe_free = free_after_buf.saturating_mul(4) / 5;
    let block_output_bytes = |bits: usize| {
        (trace_height << bits)
            .saturating_add(64)
            .saturating_mul(unique_width)
            .saturating_mul(size_of::<Goldilocks>())
    };
    let max_bits = first.max_added_bits();
    let single_col_scratch = |bits: usize| {
        unique
            .iter()
            .map(|source| source.transform_bytes(1, bits))
            .max()
            .unwrap_or(0)
    };
    let fits_budget = |bits: usize, held: usize, budget: usize| {
        block_output_bytes(bits)
            .saturating_add(single_col_scratch(bits))
            .saturating_add(held)
            <= budget
    };

    // Cache 1× shifted polynomial coefficients when multiple coset blocks are
    // needed, OR when a device-backed evaluation-basis trace has comfortable
    // VRAM headroom (`>= 32 GiB` after caching) so the Stage-1 Merkle IDFT is
    // reused directly in Stage-2/Quotient/FRI with ZERO second IDFT!
    let mut coeff_holds: Vec<ShiftedCoeffsHold> = Vec::new();
    let mut trace_holds: Vec<DeviceTraceHold> = Vec::new();
    let full_block_fits_0 = fits_budget(0, 0, free_after_buf);
    let single_block_fits = max_bits == log_blowup
        && fits_budget(log_blowup, 0, safe_free)
        && block_output_bytes(log_blowup) <= safe_free / 2;
    let retain_min_free = Some(32usize << 30);
    if log_blowup > 0 && full_block_fits_0 {
        let min_block_need = block_output_bytes(0).saturating_add(single_col_scratch(0));
        for source in &unique {
            if !source.is_shifted_coeffs() {
                let (cur_free, _) = device_memory_info(device_id);
                let hold_budget = cur_free
                    .saturating_sub(min_block_need)
                    .saturating_sub(minimum_free_bytes());
                let want_for_reuse = single_block_fits
                    && source.is_device_backed()
                    && source.shift() == Goldilocks::GENERATOR
                    && cur_free
                        >= source
                            .trace_bytes()
                            .saturating_add(block_output_bytes(log_blowup))
                            .saturating_add(32usize << 30);
                if (!single_block_fits || want_for_reuse)
                    && let Some(hold) =
                        source.hold_shifted_coeffs_with_retain(hold_budget, retain_min_free)
                {
                    coeff_holds.push(hold);
                } else if !single_block_fits
                    && !source.is_device_backed()
                    && let Some(hold) = source.hold_device_trace(hold_budget)
                {
                    trace_holds.push(hold);
                }
            } else if !single_block_fits && !source.is_device_backed() {
                let (cur_free, _) = device_memory_info(device_id);
                let hold_budget = cur_free
                    .saturating_sub(min_block_need)
                    .saturating_sub(minimum_free_bytes());
                if let Some(hold) = source.hold_device_trace(hold_budget) {
                    trace_holds.push(hold);
                }
            }
        }
    }

    let (free_now, _) = device_memory_info(device_id);
    let safe_now = free_now.saturating_mul(4) / 5;
    let fallback_headroom = minimum_free_bytes().max(6usize << 30);
    let fallback_budget = free_now.saturating_sub(fallback_headroom);
    let chosen_bits = (0..=max_bits)
        .rev()
        .find(|&bits| {
            fits_budget(bits, 0, safe_now)
                && (bits == 0 || block_output_bytes(bits) <= safe_now / 2)
        })
        .or_else(|| (0..=max_bits).rev().find(|&bits| fits_budget(bits, 0, fallback_budget)));

    let mut regenerate_time = std::time::Duration::ZERO;
    let mut hash_time = std::time::Duration::ZERO;

    let mut completed_full_blocks = false;
    if let Some(added_bits) = chosen_bits {
        let block_rows = trace_height << added_bits;
        let blocks = 1usize << (log_blowup - added_bits);
        let enable_overlap = blocks >= 2
            && block_output_bytes(added_bits)
                .saturating_mul(2)
                .saturating_add(single_col_scratch(added_bits))
                .saturating_add(4usize << 30)
                <= safe_now.saturating_sub(minimum_free_bytes());
        let all_shifted = unique.iter().all(|s| s.is_shifted_coeffs())
            || coeff_holds.len() == unique.len();
        // When `all_shifted`, `block_panel_colmajor` computes the forward NTT
        // strictly in-place inside `lde->values` (already accounted for by
        // `block_output_bytes(added_bits)`), needing per-stream pool + allocator
        // headroom (~2 GiB per parallel stream).
        let max_full_scratch = if all_shifted {
            2usize << 30
        } else {
            unique
                .iter()
                .map(|s| {
                    s.dft
                        .forward_plan(s.trace_height() << added_bits, s.width())
                        .scratch_bytes()
                        .saturating_add(128 << 20)
                })
                .max()
                .unwrap_or(0)
        };
        let par_headroom = minimum_free_bytes().max(4usize << 30);
        let init_avail = free_now
            .saturating_sub(block_output_bytes(added_bits))
            .saturating_sub(par_headroom);
        let init_par = if unique.len() >= 2 && all_shifted && max_full_scratch > 0 {
            (init_avail / max_full_scratch).min(4).min(unique.len())
        } else {
            1
        };
        if memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] v7 direct-device recompute hash: height={height} unique_width={unique_width} block_rows={block_rows} blocks={blocks} cached_idfts={} shifted={} par={init_par} overlap={enable_overlap} free={free_now}",
                coeff_holds.len(),
                u8::from(all_shifted),
            );
        }

        let mut prev_job: Option<(CudaV7AsyncHashJob, Vec<Vec<CudaLde>>)> = None;
        let mut oom_fallback = false;
        for block in 0..blocks {
            let regenerate_started = std::time::Instant::now();
            let (cur_free, _) = device_memory_info(device_id);
            let avail_scratch = cur_free
                .saturating_sub(block_output_bytes(added_bits))
                .saturating_sub(par_headroom);
            let par_streams = if unique.len() >= 2 && all_shifted && max_full_scratch > 0 {
                (avail_scratch / max_full_scratch).min(4).min(unique.len())
            } else {
                1
            };
            let panels_res: Result<Vec<Vec<CudaLde>>, i32> = if par_streams >= 2 {
                // Launch widest matrices first (e.g. `B2M16::compress_ref`) on
                // stream 0 while streams 1..3 blast narrow circuits in parallel.
                let mut order: Vec<usize> = (0..unique.len()).collect();
                order.sort_unstable_by_key(|&i| core::cmp::Reverse(unique[i].width()));
                let mut ordered: Vec<(usize, Result<CudaLde, i32>)> =
                    super::bounded_parallel_map(&order, par_streams, |&u_idx| {
                        let source = unique[u_idx];
                        (
                            u_idx,
                            source.try_block_panel_colmajor(added_bits, block, 0..source.width()),
                        )
                    });
                ordered.sort_unstable_by_key(|(u_idx, _)| *u_idx);
                ordered
                    .into_iter()
                    .map(|(_, r)| r.map(|lde| vec![lde]))
                    .collect()
            } else {
                let column_bytes = block_rows * size_of::<Goldilocks>();
                let mut pending_columns = unique_width;
                let mut serial_panels: Vec<Vec<CudaLde>> = Vec::with_capacity(unique.len());
                let mut err_status = None;
                'serial: for source in &unique {
                    let mut source_panels = Vec::new();
                    let mut start = 0;
                    while start < source.width() {
                        let (cur_free, _) = device_memory_info(device_id);
                        let transient_budget = cur_free
                            .saturating_sub(pending_columns.saturating_mul(column_bytes))
                            .saturating_mul(3)
                            / 4;
                        let columns = source.transform_columns(
                            added_bits,
                            transient_budget,
                            source.width() - start,
                        );
                        match source.try_block_panel_colmajor(
                            added_bits,
                            block,
                            start..start + columns,
                        ) {
                            Ok(lde) => source_panels.push(lde),
                            Err(st) => {
                                err_status = Some(st);
                                break 'serial;
                            }
                        }
                        start += columns;
                        pending_columns -= columns;
                    }
                    serial_panels.push(source_panels);
                }
                match err_status {
                    Some(st) => Err(st),
                    None => Ok(serial_panels),
                }
            };
            let panels = match panels_res {
                Ok(p) => p,
                Err(2) => {
                    // Tight/fragmented VRAM (e.g. co-resident `DeviceRecord`):
                    // drain prior async job, trim idle mempool, and drop cleanly
                    // into bounded Lever-3C column-panel streaming (`0` panic!).
                    if let Some((job, prev_panels)) = prev_job.take() {
                        job.wait_on_default_stream();
                        drop(prev_panels);
                    }
                    super::release_device_memory();
                    oom_fallback = true;
                    break;
                }
                Err(st) => {
                    super::check_cuda(
                        st,
                        "column-major shifted-coefficients LDE from device trace",
                    );
                    unreachable!()
                }
            };
            regenerate_time += regenerate_started.elapsed();

            let hash_started = std::time::Instant::now();
            if let Some((job, prev_panels)) = prev_job.take() {
                job.wait_on_default_stream();
                drop(prev_panels);
            }
            let lde_refs: Vec<&CudaLde> = slots
                .iter()
                .flat_map(|&slot| panels[slot].iter())
                .collect();
            if enable_overlap {
                let job = digest_buf.hash_device_panel_async(
                    block * block_rows,
                    block_rows,
                    &lde_refs,
                    None,
                    leaf_domain,
                    salt_seed,
                    height,
                    block * block_rows,
                    true,
                    true,
                    0,
                );
                prev_job = Some((job, panels));
            } else {
                digest_buf.hash_device_panel(
                    block * block_rows,
                    block_rows,
                    &lde_refs,
                    None,
                    leaf_domain,
                    salt_seed,
                    height,
                    block * block_rows,
                    true,
                    true,
                    0,
                );
                drop(panels);
            }
            hash_time += hash_started.elapsed();
        }
        if let Some((job, prev_panels)) = prev_job.take() {
            job.wait_on_default_stream();
            drop(prev_panels);
        }
        completed_full_blocks = !oom_fallback;
    }
    if !completed_full_blocks {
        // Lever 3C streaming column-panel path (`ld = 22..24`): even a single
        // 1x coset block of ALL matrices exceeds free VRAM! Stream column panels
        // with `panel_words % 16 == 0` (exact 128-byte BLAKE2b blocks), keeping
        // intermediate chaining state `h[8]` directly inside `digest_buf`!
        let (free_for_l3c, _) = device_memory_info(device_id);
        let safe_l3c = free_for_l3c.saturating_mul(4) / 5;
        let block_rows = trace_height;
        let blocks = 1usize << log_blowup;
        let col_bytes = block_rows
            .saturating_mul(size_of::<Goldilocks>())
            .max(size_of::<Goldilocks>());
        let scratch16 = unique
            .iter()
            .map(|s| s.transform_bytes(s.width().min(16), 0))
            .max()
            .unwrap_or(0);
        let panel_cap_bytes = if free_for_l3c < (32usize << 30) {
            8usize << 30
        } else {
            12usize << 30
        };
        let usable = safe_l3c
            .saturating_sub(scratch16)
            .saturating_sub(minimum_free_bytes().max(4usize << 30))
            .min(panel_cap_bytes);
        let mut panel_cap_words = ((usable / col_bytes) / 16) * 16;
        if panel_cap_words == 0 {
            let tight_usable = free_for_l3c
                .saturating_sub(scratch16)
                .min(4usize << 30);
            panel_cap_words = ((tight_usable / col_bytes) / 16) * 16;
        }
        if panel_cap_words < 16 && total_words > 16 {
            return Err(format!(
                "v7 column-panel streaming cannot fit 16 columns of {block_rows} rows in {free_after_buf} B VRAM"
            ));
        }
        let panel_cap_words = panel_cap_words.max(16);

        // Cache 1x shifted coeffs for individual sources if headroom permits.
        let panel_reserve = panel_cap_words
            .saturating_mul(col_bytes)
            .saturating_add(scratch16)
            .saturating_add(minimum_free_bytes());
        if blocks > 1 {
            for source in &unique {
                if !source.is_shifted_coeffs() {
                    let (cur_free, _) = device_memory_info(device_id);
                    if let Some(hold) =
                        source.hold_shifted_coeffs(cur_free.saturating_sub(panel_reserve))
                    {
                        coeff_holds.push(hold);
                    }
                }
            }
        }

        if memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] v7 Lever-3C column-panel streaming hash: height={height} total_words={total_words} block_rows={block_rows} blocks={blocks} panel_cap_words={panel_cap_words} cached_idfts={} free={free_after_buf}",
                coeff_holds.len(),
            );
        }

        // Precompute `(source_idx, col_start..col_end)` slices for each panel.
        let mut mat_starts = Vec::with_capacity(sources.len());
        let mut acc_w = 0usize;
        for s in sources {
            mat_starts.push((acc_w, acc_w + s.width()));
            acc_w += s.width();
        }
        let mut panel_ranges: Vec<(usize, usize)> = Vec::new();
        let mut cursor = 0usize;
        while cursor < total_words {
            let rem = total_words - cursor;
            let take = if rem <= panel_cap_words {
                rem
            } else {
                // `rem > panel_cap_words >= 16` => at least 1 word remains for
                // subsequent panels, preserving RFC 7693 non-final block rules!
                panel_cap_words
            };
            panel_ranges.push((cursor, cursor + take));
            cursor += take;
        }

        for block in 0..blocks {
            for (p_idx, &(w_start, w_end)) in panel_ranges.iter().enumerate() {
                let is_first = p_idx == 0;
                let is_last = p_idx + 1 == panel_ranges.len();
                let prev_bytes = (w_start as u64) * 8;
                let regenerate_started = std::time::Instant::now();
                let mut slice_ldes: Vec<CudaLde> = Vec::new();
                for (m_idx, &(m_start, m_end)) in mat_starts.iter().enumerate() {
                    let ov_start = w_start.max(m_start);
                    let ov_end = w_end.min(m_end);
                    if ov_start < ov_end {
                        let c0 = ov_start - m_start;
                        let c1 = ov_end - m_start;
                        slice_ldes.push(sources[m_idx].block_panel_colmajor(0, block, c0..c1));
                    }
                }
                regenerate_time += regenerate_started.elapsed();
                let hash_started = std::time::Instant::now();
                let lde_refs: Vec<&CudaLde> = slice_ldes.iter().collect();
                digest_buf.hash_device_panel(
                    block * block_rows,
                    block_rows,
                    &lde_refs,
                    None,
                    leaf_domain,
                    salt_seed,
                    height,
                    block * block_rows,
                    is_first,
                    is_last,
                    prev_bytes,
                );
                drop(slice_ldes);
                hash_time += hash_started.elapsed();
            }
        }
    }

    drop(trace_holds);
    drop(coeff_holds);
    if memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] v7 direct-device recompute hash height={height}: regenerate {:.3}s, hash {:.3}s",
            regenerate_time.as_secs_f64(),
            hash_time.as_secs_f64(),
        );
    }
    Ok(digest_buf)
}

/// Protocol `v7` (`BLAKE2b-512`, `64 B` digests) host-digest fallback leaf
/// hashing of a Merkle height group whose matrices are regenerated from 1×
/// traces (used only when the GPU cannot allocate a full-height device digest
/// buffer; never panics on low VRAM).
pub(crate) fn hash_height_group_v7(
    sources: &[&RecomputeLde],
    leaf_domain: Blake2bDomain,
    salt_seed: Option<&[u8; 32]>,
) -> Vec<Digest64> {
    assert!(!sources.is_empty(), "v7 recompute height group is empty");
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
    let unique_width: usize = unique.iter().map(|source| source.width()).sum();

    let (free, _) = device_memory_info(device_id);
    let safe_free = free.saturating_mul(3) / 4;
    let block_output_bytes = |bits: usize| {
        (trace_height << bits)
            .saturating_add(64)
            .saturating_mul(unique_width)
            .saturating_mul(size_of::<Goldilocks>())
    };
    let max_bits = first.max_added_bits();
    let fits_budget = |bits: usize, held: usize, budget: usize| {
        let single_column = unique
            .iter()
            .map(|source| source.transform_bytes(1, bits))
            .max()
            .unwrap_or(0);
        block_output_bytes(bits)
            .saturating_add((trace_height << bits).saturating_mul(64))
            .saturating_add(single_column)
            .saturating_add(held)
            <= budget
    };
    let fits = |bits: usize, held: usize| fits_budget(bits, held, safe_free);
    let host_trace_bytes: usize = unique
        .iter()
        .filter(|source| !source.is_device_backed())
        .map(|source| source.trace_bytes())
        .sum();
    let held_bits = (host_trace_bytes > 0 && log_blowup > 0)
        .then(|| (0..=max_bits).rev().find(|&bits| fits(bits, host_trace_bytes)))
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
    let gpu_bits = held_bits
        .or_else(|| (0..=max_bits).rev().find(|&bits| fits(bits, 0)))
        .or_else(|| (0..=max_bits).rev().find(|&bits| fits_budget(bits, 0, free)));

    let mut digests = vec![[0u64; 8]; height];
    if let Some(added_bits) = gpu_bits {
        let block_rows = trace_height << added_bits;
        let blocks = 1usize << (log_blowup - added_bits);
        for block in 0..blocks {
            let out = &mut digests[block * block_rows..(block + 1) * block_rows];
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
                        .saturating_sub(block_rows.saturating_mul(64));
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
            let resident: Vec<Option<&CudaLde>> = slots
                .iter()
                .flat_map(|&slot| panels[slot].iter().map(Some))
                .collect();
            let host: Vec<Option<&RowMajorMatrix<Goldilocks>>> = vec![None; resident.len()];
            CudaV7MixedMerkleTree::hash_hybrid_height_group_into(
                device_id,
                &resident,
                &host,
                leaf_domain,
                salt_seed,
                height,
                block * block_rows,
                out,
            );
        }
    } else {
        // Non-panicking CPU fallback when VRAM shrinks below a 1x coset block.
        use p3_maybe_rayon::prelude::*;
        let block_rows = trace_height;
        let blocks = 1usize << log_blowup;
        for block in 0..blocks {
            let host_blocks: Vec<RowMajorMatrix<Goldilocks>> = unique
                .iter()
                .map(|source| {
                    let mut mat = RowMajorMatrix::new(
                        crate::hugepage::alloc_hugepage_p3_zero_vec::<Goldilocks>(
                            block_rows * source.width(),
                        ),
                        source.width(),
                    );
                    if !source.try_for_each_panel(0, block, |start, lde| {
                        scatter_lde_panel(&mut mat, lde, start);
                    }) {
                        use p3_dft::TwoAdicSubgroupDft;
                        use p3_matrix::bitrev::BitReversibleMatrix;
                        let dft = p3_dft::Radix2DitParallel::<Goldilocks>::default();
                        let host_mat = if let Some(h) = source.as_host_trace() {
                            (**h).clone()
                        } else {
                            source
                                .device_trace_handle()
                                .expect("recompute source missing backing trace")
                                .to_row_major_matrix()
                        };
                        if source.is_shifted_coeffs() {
                            let rel_shift = block_shift(
                                Goldilocks::ONE,
                                log2_strict_usize(height),
                                log_blowup,
                                0,
                                block,
                            );
                            let mut scaled = host_mat;
                            let w = scaled.width();
                            let mut p = Goldilocks::ONE;
                            for r in 0..scaled.height() {
                                if p != Goldilocks::ONE {
                                    for v in &mut scaled.values[r * w..(r + 1) * w] {
                                        *v *= p;
                                    }
                                }
                                p *= rel_shift;
                            }
                            mat = dft
                                .dft_batch(scaled)
                                .bit_reverse_rows()
                                .to_row_major_matrix();
                        } else {
                            let bshift = block_shift(
                                source.shift(),
                                log2_strict_usize(height),
                                log_blowup,
                                0,
                                block,
                            );
                            mat = dft
                                .coset_lde_batch(host_mat, 0, bshift)
                                .bit_reverse_rows()
                                .to_row_major_matrix();
                        }
                    }
                    mat
                })
                .collect();
            let out = &mut digests[block * block_rows..(block + 1) * block_rows];
            let base_row = block * block_rows;
            out.par_iter_mut().enumerate().for_each(|(r, slot_out)| {
                let mut st = leaf_domain.state();
                for &s_idx in &slots {
                    let row = host_blocks[s_idx].row(r).unwrap();
                    for elem in row {
                        st.update(&elem.as_canonical_u64().to_le_bytes());
                    }
                }
                if let Some(seed) = salt_seed {
                    let salt =
                        crate::p3_adapter::v7_zk::derive_v7_leaf_salt(seed, height, base_row + r);
                    st.update(&salt);
                }
                let hash = st.finalize();
                let mut bytes = [0u8; 64];
                bytes.copy_from_slice(hash.as_bytes());
                *slot_out = crate::p3_adapter::domain_blake2b::bytes_to_digest64(&bytes);
            });
        }
    }
    drop(holds);
    digests
}

/// Detects whether sorted, deduplicated `unique` indices partition cleanly into
/// aligned `M`-element contiguous blocks `[b*M, b*M+1, ..., b*M+(M-1)]` with
/// `M` in `{8, 4, 2}` (picking the largest valid `M` dividing `trace_height`)
/// and at most `512` subtrees.
fn detect_coset_subtrees(unique: &[usize], trace_height: usize) -> Option<(usize, Vec<usize>)> {
    const MAX_COSET_SUBTREES: usize = 512;
    for coset_size in [8usize, 4, 2] {
        if trace_height < coset_size
            || !trace_height.is_multiple_of(coset_size)
            || unique.len() < coset_size
            || !unique.len().is_multiple_of(coset_size)
        {
            continue;
        }
        let q_count = unique.len() / coset_size;
        if q_count > MAX_COSET_SUBTREES {
            continue;
        }
        let aligned = unique.chunks_exact(coset_size).all(|chunk| {
            let base = chunk[0];
            base.is_multiple_of(coset_size)
                && chunk.iter().enumerate().all(|(j, &idx)| idx == base + j)
        });
        if aligned {
            let bases = unique
                .chunks_exact(coset_size)
                .map(|chunk| chunk[0])
                .collect();
            return Some((coset_size, bases));
        }
    }
    None
}

/// Evaluates a batch of same-height device-resident shifted-coefficient traces
/// at aligned `coset_size`-element bit-reversed subtrees `bases[q] + 0..coset_size`
/// using the exact coset-factored Vandermonde identity:
///   `u(base + j) = u0 * zeta_M^{rev_d(j)}`,
///   `P(u0 * zeta_M^r) = sum_{s=0}^{M-1} (u0^s * S_{q, s}) * zeta_M^{r * s}`,
/// where `S_{q, s} = sum_m c[M*m + s] * (u0^M)^m` is evaluated on GPU in a
/// single coalesced pass, followed by an exact radix-2 DIF `M`-point butterfly.
fn eval_coset_vandermonde_batch(
    device_id: i32,
    traces: &[&CudaLde],
    log_height: usize,
    omega_n: Goldilocks,
    bases: &[usize],
    coset_size: usize,
) -> Option<Vec<Vec<Vec<Goldilocks>>>> {
    let log_m = coset_size.trailing_zeros() as usize;
    let u0: Vec<Goldilocks> = bases
        .iter()
        .map(|&base| omega_n.exp_u64(reverse_bits_len(base, log_height) as u64))
        .collect();
    let u0_pow_m: Vec<Goldilocks> = u0.iter().map(|&u| u.exp_power_of_2(log_m)).collect();
    let raw_sums =
        super::vandermonde_coset_device_sums_batch(device_id, traces, &u0_pow_m, coset_size)?;
    let widths: Vec<usize> = traces.iter().map(|t| t.width()).collect();
    Some(coset_butterfly_expand(raw_sums, &widths, &u0, coset_size))
}

fn coset_butterfly_expand(
    raw_sums: Vec<Vec<u64>>,
    widths: &[usize],
    u0: &[Goldilocks],
    coset_size: usize,
) -> Vec<Vec<Vec<Goldilocks>>> {
    use rayon::prelude::*;
    let q_count = u0.len();
    let zeta4 = Goldilocks::two_adic_generator(2);
    let zeta8 = Goldilocks::two_adic_generator(3);
    let zeta8_3 = zeta8 * zeta4;

    raw_sums
        .into_iter()
        .zip(widths.iter().copied())
        .map(|(buf, width)| {
            let mut mat_rows: Vec<Vec<Goldilocks>> =
                vec![vec![Goldilocks::ZERO; width]; q_count * coset_size];
            mat_rows
                .par_chunks_exact_mut(coset_size)
                .enumerate()
                .for_each(|(q, rows_chunk)| {
                    let u1 = u0[q];
                    let row_base = q * width * coset_size;
                    match coset_size {
                        2 => {
                            let (r0, rest) = rows_chunk.split_at_mut(1);
                            let (r0, r1) = (&mut r0[0], &mut rest[0]);
                            for c in 0..width {
                                let off = row_base + c * 2;
                                let a0 = Goldilocks::new(buf[off]);
                                let a1 = Goldilocks::new(buf[off + 1]) * u1;
                                r0[c] = a0 + a1;
                                r1[c] = a0 - a1;
                            }
                        }
                        4 => {
                            let u2 = u1.square();
                            let u3 = u2 * u1;
                            for c in 0..width {
                                let off = row_base + c * 4;
                                let a0 = Goldilocks::new(buf[off]);
                                let a1 = Goldilocks::new(buf[off + 1]) * u1;
                                let a2 = Goldilocks::new(buf[off + 2]) * u2;
                                let a3 = Goldilocks::new(buf[off + 3]) * u3;
                                let t0 = a0 + a2;
                                let t1 = a0 - a2;
                                let t2 = a1 + a3;
                                let t3 = (a1 - a3) * zeta4;
                                // Bit-reversed output order j=0..4 => rev_2(j) = 0,2,1,3:
                                rows_chunk[0][c] = t0 + t2;
                                rows_chunk[1][c] = t0 - t2;
                                rows_chunk[2][c] = t1 + t3;
                                rows_chunk[3][c] = t1 - t3;
                            }
                        }
                        8 => {
                            let u2 = u1.square();
                            let u3 = u2 * u1;
                            let u4 = u2.square();
                            let u5 = u4 * u1;
                            let u6 = u4 * u2;
                            let u7 = u4 * u3;
                            for c in 0..width {
                                let off = row_base + c * 8;
                                let a0 = Goldilocks::new(buf[off]);
                                let a1 = Goldilocks::new(buf[off + 1]) * u1;
                                let a2 = Goldilocks::new(buf[off + 2]) * u2;
                                let a3 = Goldilocks::new(buf[off + 3]) * u3;
                                let a4 = Goldilocks::new(buf[off + 4]) * u4;
                                let a5 = Goldilocks::new(buf[off + 5]) * u5;
                                let a6 = Goldilocks::new(buf[off + 6]) * u6;
                                let a7 = Goldilocks::new(buf[off + 7]) * u7;
                                // Radix-2 DIF 8-point DFT outputs in bit-reversed order rev_3(j):
                                let b0 = a0 + a4;
                                let b1 = a1 + a5;
                                let b2 = a2 + a6;
                                let b3 = a3 + a7;
                                let b4 = a0 - a4;
                                let b5 = (a1 - a5) * zeta8;
                                let b6 = (a2 - a6) * zeta4;
                                let b7 = (a3 - a7) * zeta8_3;
                                let c0 = b0 + b2;
                                let c1 = b1 + b3;
                                let c2 = b0 - b2;
                                let c3 = (b1 - b3) * zeta4;
                                let c4 = b4 + b6;
                                let c5 = b5 + b7;
                                let c6 = b4 - b6;
                                let c7 = (b5 - b7) * zeta4;
                                rows_chunk[0][c] = c0 + c1;
                                rows_chunk[1][c] = c0 - c1;
                                rows_chunk[2][c] = c2 + c3;
                                rows_chunk[3][c] = c2 - c3;
                                rows_chunk[4][c] = c4 + c5;
                                rows_chunk[5][c] = c4 - c5;
                                rows_chunk[6][c] = c6 + c7;
                                rows_chunk[7][c] = c6 - c7;
                            }
                        }
                        _ => unreachable!("unsupported coset size {coset_size}"),
                    }
                });
            mat_rows
        })
        .collect()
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

    #[test]
    fn cuda_coset_vandermonde_matches_full_lde_for_m2_m4_m8() {
        let device_id = super::super::configured_device();
        let dft = CudaDft::new(device_id);
        let cpu_dft = Radix2DitParallel::<Goldilocks>::default();
        let shift = Goldilocks::GENERATOR;
        let log_blowup = 3usize;

        for (trace_height, widths) in [
            (8usize, vec![1usize, 7]),
            (16usize, vec![3usize, 11, 19]),
            (4096usize, vec![1usize, 7, 13, 64, 73]),
        ] {
            let lde_height = trace_height << log_blowup;
            let host_traces: Vec<RowMajorMatrix<Goldilocks>> = widths
                .iter()
                .enumerate()
                .map(|(i, &w)| random_matrix(0xC05E_0000 + (trace_height as u64) * 31 + i as u64, trace_height, w))
                .collect();
            let expected_ldes: Vec<RowMajorMatrix<Goldilocks>> = host_traces
                .iter()
                .map(|tr| {
                    cpu_dft
                        .coset_lde_batch(tr.clone(), log_blowup, shift)
                        .bit_reverse_rows()
                        .to_row_major_matrix()
                })
                .collect();
            let sources: Vec<RecomputeLde> = host_traces
                .iter()
                .map(|tr| {
                    let dev_trace = dft.upload_trace(tr);
                    let coeffs = dft.trace_to_shifted_coeffs(&dev_trace, shift);
                    RecomputeLde::from_device_shifted_coeffs(
                        dft.clone(),
                        Arc::new(coeffs),
                        log_blowup,
                    )
                })
                .collect();
            let source_refs: Vec<&RecomputeLde> = sources.iter().collect();

            for coset_size in [2usize, 4, 8] {
                let mut rng = SmallRng::seed_from_u64(0xB17E_0000 + (trace_height as u64) * 17 + coset_size as u64);
                let num_subtrees = (lde_height / coset_size).min(23);
                let mut indices = Vec::with_capacity(num_subtrees * coset_size + coset_size);
                for _ in 0..num_subtrees {
                    let sub = (rng.random::<u64>() as usize) % (lde_height / coset_size);
                    let base = sub * coset_size;
                    for j in 0..coset_size {
                        indices.push(base + j);
                    }
                }
                // Include a duplicate subtree to exercise dedup + remapping.
                let dup_base = indices[0];
                for j in 0..coset_size {
                    indices.push(dup_base + j);
                }
                // Clear per-source recent_rows cache between coset sizes.
                for s in &sources {
                    s.recent_rows
                        .lock()
                        .unwrap_or_else(PoisonError::into_inner)
                        .clear();
                }
                let got_batch = RecomputeLde::rows_batch(&source_refs, &indices);
                assert_eq!(got_batch.len(), expected_ldes.len());
                for (m, (got_mat, exp_lde)) in got_batch.iter().zip(&expected_ldes).enumerate() {
                    assert_eq!(got_mat.len(), indices.len());
                    for (pos, &row_idx) in indices.iter().enumerate() {
                        let exp_row: Vec<u64> = exp_lde
                            .row(row_idx)
                            .unwrap()
                            .into_iter()
                            .map(|v| v.as_canonical_u64())
                            .collect();
                        let got_row: Vec<u64> =
                            got_mat[pos].iter().map(|v| v.as_canonical_u64()).collect();
                        assert_eq!(
                            got_row, exp_row,
                            "rows_batch mismatch trace_height={trace_height} coset_size={coset_size} matrix={m} row={row_idx}"
                        );
                    }
                }
                // Also verify single-matrix `rows_from_trace` path directly.
                sources[0]
                    .recent_rows
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .clear();
                let got_single = sources[0]
                    .rows_from_trace(&indices)
                    .expect("coset vandermonde must handle single-matrix aligned subtrees");
                for (pos, &row_idx) in indices.iter().enumerate() {
                    let exp_row: Vec<u64> = expected_ldes[0]
                        .row(row_idx)
                        .unwrap()
                        .into_iter()
                        .map(|v| v.as_canonical_u64())
                        .collect();
                    let got_row: Vec<u64> =
                        got_single[pos].iter().map(|v| v.as_canonical_u64()).collect();
                    assert_eq!(
                        got_row, exp_row,
                        "rows_from_trace mismatch trace_height={trace_height} coset_size={coset_size} row={row_idx}"
                    );
                }
            }
        }
    }
}

//! sppark's Goldilocks NTT through the device-pointer adapter in
//! `cuda/sppark_ntt.cu`, with shared immutable transform plans.
//!
//! The contracts the prover relies on, checked by the tests below against
//! the CPU reference: a forward transform in natural order equals the DFT,
//! the `R` orders are the bit-reversed permutation of the `N` orders,
//! inverse transforms are normalized upstream, the coset variant is the
//! DFT on the coset shifted by the field generator, and outputs are stored
//! as canonical words. Inputs must be canonical: upstream does not reduce
//! representatives at or above the modulus.

use core::ffi::c_int;

use p3_goldilocks::Goldilocks;

use super::check_cuda;

/// Pad large power-of-two column strides by 80 `u64` elements (640 bytes =
/// 5 × 128B cache lines): 128-byte aligned and coprime (in cache lines) to
/// powers of two so adjacent columns avoid L2/DRAM partition camping.
/// Must match `padded_column_stride` in `cuda/sppark_ntt.cu`.
const COLUMN_STRIDE_PAD_MIN_ROWS: usize = 2048;
const COLUMN_STRIDE_PAD_ELEMS: usize = 80;

pub(crate) const fn padded_column_stride(rows: usize) -> usize {
    if rows >= COLUMN_STRIDE_PAD_MIN_ROWS && rows <= (u32::MAX as usize) - COLUMN_STRIDE_PAD_ELEMS {
        rows + COLUMN_STRIDE_PAD_ELEMS
    } else {
        rows
    }
}

/// The allocation and launch shape shared by admission and CUDA execution.
#[derive(Debug)]
#[repr(C)]
pub(crate) struct RawPlan {
    height: usize,
    width: usize,
    extended_height: usize,
    columns: usize,
    inverse_group: usize,
    forward_group: usize,
    scratch_bytes: usize,
    shift_powers: *const u64,
}

#[derive(Debug)]
pub(crate) struct TransformPlan {
    raw: RawPlan,
    powers: Option<std::sync::Arc<[Goldilocks]>>,
}

// SAFETY: the pointer references immutable host powers owned by this plan.
// CUDA entry points borrow it only for their synchronous host-side upload.
unsafe impl Send for TransformPlan {}
unsafe impl Sync for TransformPlan {}

impl TransformPlan {
    pub(crate) fn raw(&self) -> &RawPlan {
        &self.raw
    }

    pub(crate) fn scratch_bytes(&self) -> usize {
        self.raw.scratch_bytes
    }

    pub(crate) fn constant_bytes(&self) -> usize {
        self.powers.as_ref().map_or(0, |powers| powers.len() * 8)
    }
}

type PlanKey = (usize, usize, usize, Option<u64>);
type PowerCache = std::collections::BTreeMap<(usize, u64), std::sync::Arc<[Goldilocks]>>;

#[derive(Default, Debug)]
struct Plans {
    shapes: std::collections::BTreeMap<PlanKey, std::sync::Arc<TransformPlan>>,
    powers: PowerCache,
}

/// Immutable per-device settings and shared plans; environment changes cannot
/// change the workspace between admission and execution of a transform.
#[derive(Clone, Debug)]
pub(crate) struct Planner {
    panel_bytes: usize,
    batch_bytes: usize,
    plans: std::sync::Arc<std::sync::RwLock<Plans>>,
}

impl Planner {
    pub(crate) fn new(device: i32) -> Self {
        let panel_bytes = std::env::var("MULTI_STARK_SPPARK_PANEL_BYTES")
            .ok()
            .map(|value| {
                value.parse().unwrap_or_else(|_| {
                    panic!("MULTI_STARK_SPPARK_PANEL_BYTES must be a non-negative byte count")
                })
            })
            .filter(|&n| n != 0)
            .unwrap_or(4usize << 30);
        // Launch groups sized to the L2 cache keep a group's columns resident
        // across the stages of a batched transform.
        let mut l2_bytes = 0;
        check_cuda(
            unsafe { multi_stark_sppark_l2_bytes(device, &mut l2_bytes) },
            "NTT device properties",
        );
        Self::with_budgets(panel_bytes, l2_bytes)
    }

    pub(crate) fn with_budgets(panel_bytes: usize, batch_bytes: usize) -> Self {
        Self {
            panel_bytes,
            batch_bytes,
            plans: Default::default(),
        }
    }

    pub(crate) fn plan(
        &self,
        height: usize,
        width: usize,
        added_bits: usize,
        shift: Option<Goldilocks>,
    ) -> std::sync::Arc<TransformPlan> {
        use p3_field::{PrimeCharacteristicRing, PrimeField64};
        use std::sync::Arc;
        assert!(
            height.is_power_of_two(),
            "NTT height must be a power of two"
        );
        assert!(width > 0, "NTT width must be positive");
        let log = height.trailing_zeros() as usize;
        assert!(
            added_bits <= max_log_domain() && log + added_bits <= max_log_domain(),
            "NTT exceeds sppark's compiled domain"
        );
        assert!(shift.is_some() || added_bits == 0);
        let extended_height = height << added_bits;
        extended_height
            .checked_mul(width)
            .and_then(|n| n.checked_mul(8))
            .expect("NTT matrix byte count overflows usize");
        let column_bytes = padded_column_stride(extended_height)
            .checked_add(if shift.is_some() {
                padded_column_stride(height)
            } else {
                0
            })
            .and_then(|n| n.checked_mul(8))
            .expect("NTT column byte count overflows usize");
        assert!(
            column_bytes <= self.panel_bytes,
            "MULTI_STARK_SPPARK_PANEL_BYTES cannot hold one NTT column: need {column_bytes} bytes, budget {}",
            self.panel_bytes
        );
        let key = (
            height,
            width,
            added_bits,
            shift.map(|s| s.as_canonical_u64()),
        );
        if let Some(plan) = self
            .plans
            .read()
            .expect("NTT plan cache poisoned")
            .shapes
            .get(&key)
        {
            return Arc::clone(plan);
        }
        let mut cache = self.plans.write().expect("NTT plan cache poisoned");
        if let Some(plan) = cache.shapes.get(&key) {
            return Arc::clone(plan);
        }
        let powers = shift.map(|shift| {
            Arc::clone(
                cache
                    .powers
                    .entry((height, shift.as_canonical_u64()))
                    .or_insert_with(|| shift.powers().take(height).collect().into()),
            )
        });
        let columns = (self.panel_bytes / column_bytes).min(width).min(65535);
        // Keep launch groups sized to the full L2 cache so a group's columns
        // stay resident across NTT stages; when a single column already exceeds
        // L2, launch the whole panel at once to avoid per-column fragmentation.
        let group = |rows: usize| {
            let row_bytes = rows * 8;
            if self.batch_bytes == 0 || row_bytes > self.batch_bytes {
                columns
            } else {
                (self.batch_bytes / row_bytes).max(1).min(columns)
            }
        };
        let raw = RawPlan {
            height,
            width,
            extended_height,
            columns,
            inverse_group: group(height),
            forward_group: group(extended_height),
            scratch_bytes: columns * column_bytes,
            shift_powers: powers
                .as_ref()
                .map_or(core::ptr::null(), |p| p.as_ptr().cast()),
        };
        let plan = Arc::new(TransformPlan { raw, powers });
        cache.shapes.insert(key, Arc::clone(&plan));
        plan
    }

    /// Drops every cached plan over `height` input rows with coset `shift`,
    /// together with its host powers, and returns the stored word of the
    /// power `shift^1` that device caches of those powers are keyed by.
    /// Plans already handed out stay valid.
    pub(crate) fn forget_shift(&self, height: usize, shift: Goldilocks) -> Option<u64> {
        use p3_field::PrimeField64;
        let shift = shift.as_canonical_u64();
        let mut cache = self.plans.write().expect("NTT plan cache poisoned");
        cache
            .shapes
            .retain(|&(h, _, _, s), _| !(h == height && s == Some(shift)));
        let powers = cache.powers.remove(&(height, shift))?;
        // SAFETY: `Goldilocks` is a transparent `u64` and the powers hold
        // `height >= 2` elements whenever device constants were keyed by them.
        (powers.len() > 1).then(|| unsafe { *powers.as_ptr().cast::<u64>().add(1) })
    }
}

/// `NTT::InputOutputOrder`: whether the input and the output are in natural
/// (`N`) or bit-reversed (`R`) order.
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i32)]
enum Order {
    NN = 0,
    NR = 1,
    RN = 2,
    RR = 3,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i32)]
enum Direction {
    Forward = 0,
    Inverse = 1,
}

unsafe extern "C" {
    fn multi_stark_sppark_max_lg_domain() -> c_int;
    fn multi_stark_sppark_l2_bytes(device: c_int, bytes: *mut usize) -> c_int;
    #[cfg(test)]
    fn multi_stark_sppark_borrowed_round_trip(device: c_int, values: *mut u64, lg: u32) -> c_int;
    #[cfg(test)]
    fn multi_stark_sppark_parallel_memcpy(
        device: c_int,
        destination: *mut core::ffi::c_void,
        source: *const core::ffi::c_void,
        bytes: usize,
    ) -> c_int;
    #[cfg(test)]
    fn multi_stark_sppark_ntt_host(
        device: c_int,
        inout: *mut u64,
        lg: u32,
        order: c_int,
        direction: c_int,
        coset: c_int,
    ) -> c_int;
    #[cfg(test)]
    fn multi_stark_sppark_ntt_batch_host(
        device: c_int,
        inout: *mut u64,
        lg: u32,
        order: c_int,
        direction: c_int,
        coset: c_int,
        batch: u32,
        stride: usize,
    ) -> c_int;
}

/// The largest log domain size the compiled upstream parameters support.
pub(crate) fn max_log_domain() -> usize {
    usize::try_from(unsafe { multi_stark_sppark_max_lg_domain() }).expect("domain limit")
}

#[cfg(test)]
fn log_len(values: usize) -> u32 {
    assert!(
        values.is_power_of_two() && values > 1,
        "sppark transforms take 2^lg elements, lg > 0"
    );
    values.trailing_zeros()
}

/// Transforms `values` in place on `device`: uploaded, transformed and
/// downloaded within the call. `coset` selects the coset by the field
/// generator. An error is the CUDA status the adapter returned; `device`
/// must be the CUDA ordinal of a device upstream supports.
#[cfg(test)]
fn try_ntt_host(
    device: i32,
    values: &mut [Goldilocks],
    order: Order,
    direction: Direction,
    coset: bool,
) -> Result<(), i32> {
    let lg = log_len(values.len());
    let status = unsafe {
        multi_stark_sppark_ntt_host(
            device,
            values.as_mut_ptr().cast(),
            lg,
            order as c_int,
            direction as c_int,
            c_int::from(coset),
        )
    };
    if status == 0 { Ok(()) } else { Err(status) }
}

/// `count` vectors of `2^lg` elements laid out `stride` elements apart.
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Batch {
    lg: u32,
    count: u32,
    stride: usize,
}

/// Transforms the vectors of `batch` in `values` (`count * stride` long) in
/// one batched launch sequence, uploaded, transformed and downloaded within
/// the call.
#[cfg(test)]
fn try_ntt_batch_host(
    device: i32,
    values: &mut [Goldilocks],
    batch: Batch,
    order: Order,
    direction: Direction,
    coset: bool,
) -> Result<(), i32> {
    let words = (batch.count as usize)
        .checked_mul(batch.stride)
        .expect("batch words overflow usize");
    assert_eq!(values.len(), words);
    assert!(
        u32::try_from(batch.stride).is_ok(),
        "the adapter indexes vectors with 32 bits"
    );
    let status = unsafe {
        multi_stark_sppark_ntt_batch_host(
            device,
            values.as_mut_ptr().cast(),
            batch.lg,
            order as c_int,
            direction as c_int,
            c_int::from(coset),
            batch.count,
            batch.stride,
        )
    };
    if status == 0 { Ok(()) } else { Err(status) }
}

/// [`try_ntt_host`], panicking on a CUDA status like the other backends.
#[cfg(test)]
fn ntt_host(
    device: i32,
    values: &mut [Goldilocks],
    order: Order,
    direction: Direction,
    coset: bool,
) {
    if let Err(status) = try_ntt_host(device, values, order, direction, coset) {
        check_cuda(status, "sppark host transform");
    }
}

/// The raw stored words of `values`; Goldilocks is `repr(transparent)`.
#[cfg(test)]
fn raw_words(values: &[Goldilocks]) -> &[u64] {
    // SAFETY: Goldilocks is a transparent wrapper over u64.
    unsafe { core::slice::from_raw_parts(values.as_ptr().cast(), values.len()) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
    use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
    use p3_matrix::Matrix;
    use p3_matrix::bitrev::BitReversibleMatrix;
    use p3_matrix::dense::RowMajorMatrix;
    use p3_util::reverse_slice_index_bits;
    use rand::{RngExt, SeedableRng, rngs::SmallRng};

    const LOGS: [usize; 6] = [1, 5, 10, 11, 16, 20];

    fn random(lg: usize, seed: u64) -> Vec<Goldilocks> {
        let mut rng = SmallRng::seed_from_u64(seed);
        (0..1usize << lg).map(|_| rng.random()).collect()
    }

    fn cpu_dft(values: &[Goldilocks]) -> Vec<Goldilocks> {
        Radix2DitParallel::<Goldilocks>::default()
            .dft_batch(RowMajorMatrix::new(values.to_vec(), 1))
            .to_row_major_matrix()
            .values
    }

    fn cpu_idft(values: &[Goldilocks]) -> Vec<Goldilocks> {
        Radix2DitParallel::<Goldilocks>::default()
            .idft_batch(RowMajorMatrix::new(values.to_vec(), 1))
            .values
    }

    fn cpu_coset_dft(values: &[Goldilocks]) -> Vec<Goldilocks> {
        Radix2DitParallel::<Goldilocks>::default()
            .coset_dft_batch(
                RowMajorMatrix::new(values.to_vec(), 1),
                Goldilocks::GENERATOR,
            )
            .to_row_major_matrix()
            .values
    }

    fn assert_canonical(values: &[Goldilocks], what: &str) {
        for (i, &word) in raw_words(values).iter().enumerate() {
            assert!(
                word < Goldilocks::ORDER_U64,
                "{what}: word {i} is not canonical: {word:#x}"
            );
        }
    }

    #[test]
    fn an_unknown_device_ordinal_is_rejected_before_any_launch() {
        // cudaErrorInvalidDevice is 101; the adapter answers it for an
        // ordinal upstream did not enumerate, without touching the buffer.
        let input = random(8, 0xde);
        let mut values = input.clone();
        let status = try_ntt_host(1 << 20, &mut values, Order::NN, Direction::Forward, false);
        assert_eq!(status, Err(101));
        assert_eq!(values, input);
    }

    #[test]
    fn host_copy_workers_complete_concurrent_copies_and_preserve_guards() {
        std::thread::scope(|scope| {
            for worker in 0u8..4 {
                scope.spawn(move || {
                    const GRAIN: usize = 4 << 20;
                    for bytes in [0, 1, GRAIN - 1, GRAIN, GRAIN + 19, (16 << 20) + 137] {
                        let input: Vec<_> = (0..bytes)
                            .map(|index| index.to_le_bytes()[0].wrapping_add(worker))
                            .collect();
                        let mut output = vec![0xa5; bytes + 40];
                        check_cuda(
                            unsafe {
                                multi_stark_sppark_parallel_memcpy(
                                    0,
                                    output[17..].as_mut_ptr().cast(),
                                    input.as_ptr().cast(),
                                    bytes,
                                )
                            },
                            "parallel host copy",
                        );
                        assert_eq!(&output[17..17 + bytes], input);
                        assert!(output[..17].iter().all(|&value| value == 0xa5));
                        assert!(output[17 + bytes..].iter().all(|&value| value == 0xa5));
                    }
                });
            }
        });
    }

    #[test]
    fn host_ffi_rejects_invalid_buffers_and_shapes() {
        let mut values = [7u64; 8];
        let original = values;
        unsafe {
            for lg in [0, u32::MAX] {
                assert_eq!(
                    multi_stark_sppark_ntt_host(0, values.as_mut_ptr(), lg, 0, 0, 0),
                    1,
                );
                assert_eq!(
                    multi_stark_sppark_borrowed_round_trip(0, values.as_mut_ptr(), lg),
                    1,
                );
            }
            for (batch, stride) in [(0, 8), (65536, 8), (1, 7), (1, usize::MAX)] {
                assert_eq!(
                    multi_stark_sppark_ntt_batch_host(
                        0,
                        values.as_mut_ptr(),
                        3,
                        0,
                        0,
                        0,
                        batch,
                        stride,
                    ),
                    1,
                );
            }
            assert_eq!(
                multi_stark_sppark_parallel_memcpy(
                    0,
                    values.as_mut_ptr().cast(),
                    core::ptr::null(),
                    8,
                ),
                1,
            );
            assert_eq!(
                multi_stark_sppark_parallel_memcpy(
                    1 << 20,
                    values.as_mut_ptr().cast(),
                    original.as_ptr().cast(),
                    8,
                ),
                101,
            );
            assert_eq!(multi_stark_sppark_l2_bytes(0, core::ptr::null_mut()), 1);
        }
        assert_eq!(values, original);
    }

    fn resident_matches_cpu(
        dft: &super::super::CudaDft,
        matrix: &RowMajorMatrix<Goldilocks>,
        added_bits: usize,
        shift: Goldilocks,
    ) {
        let expected = Radix2DitParallel::<Goldilocks>::default()
            .coset_lde_batch(matrix.clone(), added_bits, shift)
            .bit_reverse_rows()
            .to_row_major_matrix();
        let actual = dft
            .coset_lde_batch_resident(matrix, added_bits, shift)
            .to_row_major_matrix();
        assert_eq!(actual, expected);
        assert_canonical(&actual.values, "resident LDE");
    }

    #[test]
    fn resident_lde_reduces_raw_representatives() {
        let p = Goldilocks::ORDER_U64;
        let words = [0u64, 1, p - 1, p, p + 1, u64::MAX, 7, p + 7];
        let height = 1usize << 10;
        let width = 9;
        // SAFETY: the test reinterprets raw words as field elements on purpose.
        let values: Vec<Goldilocks> = (0..height * width)
            .map(|i| unsafe { core::mem::transmute::<u64, Goldilocks>(words[i % words.len()]) })
            .collect();
        for shift in [
            Goldilocks::GENERATOR,
            Goldilocks::ONE,
            Goldilocks::from_u64(11),
        ] {
            resident_matches_cpu(
                &super::super::CudaDft::new(0),
                &RowMajorMatrix::new(values.clone(), width),
                2,
                shift,
            );
        }
    }

    #[test]
    fn panel_and_batch_boundaries_match_cpu_without_global_settings() {
        let mut rng = SmallRng::seed_from_u64(0x9a7e);
        let matrix = RowMajorMatrix::new((0..(1 << 12) * 33).map(|_| rng.random()).collect(), 33);
        for batch_bytes in [0, 64 << 10, 64 << 20] {
            let mut dft = super::super::CudaDft::new(0);
            dft.planner = Planner::with_budgets(256 << 10, batch_bytes);
            let plan = dft.lde_plan(matrix.height(), matrix.width(), 2, Goldilocks::GENERATOR);
            assert!(plan.raw.columns < matrix.width());
            resident_matches_cpu(&dft, &matrix, 2, Goldilocks::GENERATOR);
        }
    }

    #[test]
    fn tall_panel_and_full_l2_group_match_cpu() {
        let mut rng = SmallRng::seed_from_u64(0x12_57e9);
        let height = 1usize << 10;
        let added_bits = 2usize;
        let ext_height = height << added_bits;
        let m1 = RowMajorMatrix::new((0..height * 29).map(|_| rng.random()).collect(), 29);

        // batch_bytes = 128 KiB -> forward_group = 4 for 2^12 (32 KiB/col).
        let mut dft = super::super::CudaDft::new(0);
        dft.planner = Planner::with_budgets(4 << 20, 128 << 10);
        let lde_plan = dft.lde_plan(height, m1.width(), added_bits, Goldilocks::GENERATOR);
        assert_eq!(lde_plan.raw.columns, 29);
        assert_eq!(lde_plan.raw.forward_group, 4);
        assert_eq!(
            lde_plan.scratch_bytes(),
            29 * (padded_column_stride(height) + padded_column_stride(ext_height)) * 8
        );
        resident_matches_cpu(&dft, &m1, added_bits, Goldilocks::GENERATOR);

        // Tall column exceeding batch_bytes (32 KiB > 16 KiB) launches the full panel at once.
        let mut tall_dft = super::super::CudaDft::new(0);
        tall_dft.planner = Planner::with_budgets(4 << 20, 16 << 10);
        let tall = RowMajorMatrix::new((0..height * 13).map(|_| rng.random()).collect(), 13);
        let tall_plan = tall_dft.lde_plan(height, tall.width(), added_bits, Goldilocks::GENERATOR);
        assert_eq!(tall_plan.raw.columns, 13);
        assert_eq!(tall_plan.raw.forward_group, 13);
        resident_matches_cpu(&tall_dft, &tall, added_bits, Goldilocks::GENERATOR);
    }

    #[test]
    fn padded_stride_tiled_shift_and_swizzled_scatter_match_cpu() {
        let mut rng = SmallRng::seed_from_u64(0x4b_90de);
        let dft = super::super::CudaDft::new(0);
        let cpu = Radix2DitParallel::<Goldilocks>::default();

        // log_height == 10 (`mid_bits == 0`) with added_bits = 0 (no zero-fill,
        // unpadded b_stride) and added_bits = 2 (vectorized zero-fill, padded b_stride).
        let h10 = 1usize << 10;
        let m10 = RowMajorMatrix::new((0..h10 * 37).map(|_| rng.random()).collect(), 37);
        for added_bits in [0usize, 2] {
            resident_matches_cpu(&dft, &m10, added_bits, Goldilocks::GENERATOR);
        }

        // log_height == 11: both a_stride and b_stride padded (+80 u64), wide
        // widths spanning multiple row-major swizzled col_tiles + partial tails.
        let h11 = 1usize << 11;
        let m11_a = RowMajorMatrix::new((0..h11 * 37).map(|_| rng.random()).collect(), 37);
        let m11_b = RowMajorMatrix::new((0..h11 * 65).map(|_| rng.random()).collect(), 65);
        resident_matches_cpu(&dft, &m11_a, 2, Goldilocks::GENERATOR);
        resident_matches_cpu(&dft, &m11_b, 2, Goldilocks::GENERATOR);

        let refs = [&m11_a, &m11_b];
        let ldes =
            dft.coset_lde_batch_resident_many(&refs, 2, Goldilocks::GENERATOR, true, 64 << 20);
        assert_eq!(ldes.len(), 2);
        let mut before_fwd = Vec::with_capacity(2);
        for (lde, src) in ldes.iter().zip(refs) {
            let expected = cpu
                .coset_lde_batch(src.clone(), 2, Goldilocks::GENERATOR)
                .bit_reverse_rows()
                .to_row_major_matrix();
            let actual = lde.to_row_major_matrix();
            assert_eq!(actual, expected);
            assert_canonical(&actual.values, "batched padded-stride LDE");
            before_fwd.push(actual);
        }

        // Exercise padded-stride forward_in_place_batch (run_forward_group +
        // swizzled gather_group_tiles / scatter_group_tiles).
        let ext_height = h11 << 2;
        let lde_refs: Vec<&super::super::CudaLde> = ldes.iter().collect();
        dft.forward_in_place_batch(&lde_refs, ext_height, 64 << 20);
        for (lde, prev) in ldes.iter().zip(before_fwd) {
            let expected = cpu.dft_batch(prev).bit_reverse_rows().to_row_major_matrix();
            let actual = lde.to_row_major_matrix();
            assert_eq!(actual, expected);
            assert_canonical(&actual.values, "batched padded-stride forward");
        }
    }

    /// The fork's batched launch sequence transforms every vector of a
    /// batch exactly as the single-vector entry does, for each order,
    /// direction and coset setting, with padding between the vectors.
    #[test]
    fn a_batch_of_vectors_matches_the_vectors_one_by_one() {
        let mut rng = SmallRng::seed_from_u64(0xba7c);
        for (lg, count, padding) in [(4u32, 3u32, 0usize), (10, 7, 8), (12, 5, 0), (16, 3, 16)] {
            let length = 1usize << lg;
            let stride = length + padding;
            let batch = Batch { lg, count, stride };
            let values: Vec<Goldilocks> =
                (0..count as usize * stride).map(|_| rng.random()).collect();
            for order in [Order::NN, Order::NR, Order::RN, Order::RR] {
                for direction in [Direction::Forward, Direction::Inverse] {
                    for coset in [false, true] {
                        let mut batched = values.clone();
                        try_ntt_batch_host(0, &mut batched, batch, order, direction, coset)
                            .unwrap();
                        let mut expected = values.clone();
                        for vector in expected.chunks_exact_mut(stride) {
                            ntt_host(0, &mut vector[..length], order, direction, coset);
                        }
                        assert_eq!(
                            raw_words(&batched),
                            raw_words(&expected),
                            "2^{lg} x {count} stride {stride} {order:?} {direction:?} coset {coset}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn plan_reuses_constants_and_rejects_unrepresentable_shapes() {
        use std::sync::Arc;
        let planner = Planner::with_budgets(256 << 10, 64 << 10);
        let plan = planner.plan(1 << 12, 33, 2, Some(Goldilocks::GENERATOR));
        assert!(Arc::ptr_eq(
            &plan,
            &planner.plan(1 << 12, 33, 2, Some(Goldilocks::GENERATOR))
        ));
        assert!(plan.scratch_bytes() <= 256 << 10);
        let narrow = planner.plan(1 << 12, 1, 2, Some(Goldilocks::GENERATOR));
        assert_eq!(plan.raw.shift_powers, narrow.raw.shift_powers);
        for (height, width, bits) in [
            (1 << 29, 1, 0),
            (1 << 24, 1, 5),
            (1 << 20, 1, 2),
            (2, usize::MAX, 0),
        ] {
            assert!(
                std::panic::catch_unwind(|| planner.plan(
                    height,
                    width,
                    bits,
                    Some(Goldilocks::ONE)
                ))
                .is_err()
            );
        }
    }

    #[test]
    fn ffi_rejects_mismatched_transform_plans() {
        let dft = super::super::CudaDft::new(0);
        let input = vec![Goldilocks::ONE; 8 * 3];
        for plan in [
            dft.forward_plan(4, 3),
            dft.forward_plan(8, 4),
            dft.lde_plan(8, 3, 1, Goldilocks::GENERATOR),
            dft.lde_plan(8, 3, 0, Goldilocks::GENERATOR),
        ] {
            let mut values = input.clone();
            let status = unsafe {
                super::super::multi_stark_cuda_dft_batch(
                    0,
                    values.as_mut_ptr().cast(),
                    8,
                    3,
                    plan.raw(),
                )
            };
            assert_eq!(status, 1, "cudaErrorInvalidValue");
            assert_eq!(values, input);
        }
        for plan in [
            dft.lde_plan(4, 3, 2, Goldilocks::GENERATOR),
            dft.lde_plan(8, 4, 1, Goldilocks::GENERATOR),
            dft.lde_plan(8, 3, 2, Goldilocks::GENERATOR),
        ] {
            let mut output = vec![Goldilocks::TWO; 16 * 3];
            let status = unsafe {
                super::super::multi_stark_cuda_coset_lde_batch(
                    0,
                    output.as_mut_ptr().cast(),
                    input.as_ptr().cast(),
                    8,
                    3,
                    1,
                    plan.raw(),
                )
            };
            assert_eq!(status, 1, "cudaErrorInvalidValue");
            assert!(output.iter().all(|v| *v == Goldilocks::TWO));
            let mut handle = core::ptr::null_mut();
            let status = unsafe {
                super::super::multi_stark_cuda_coset_lde_create(
                    0,
                    &mut handle,
                    input.as_ptr().cast(),
                    8,
                    3,
                    1,
                    plan.raw(),
                )
            };
            assert_eq!(status, 1, "cudaErrorInvalidValue");
            assert!(handle.is_null());
        }
    }

    #[test]
    fn borrowed_stream_preserves_order_and_caller_ownership() {
        let mut values = random(12, 0xb0770);
        let expected = values.clone();
        check_cuda(
            unsafe { multi_stark_sppark_borrowed_round_trip(0, values.as_mut_ptr().cast(), 12) },
            "borrowed stream round trip",
        );
        assert_eq!(values, expected);
    }

    #[test]
    fn domain_limit_covers_the_trace_cap_and_its_lde() {
        assert!(
            max_log_domain() >= 26,
            "the prover extends 2^24 traces by 4"
        );
    }

    #[test]
    fn forward_natural_matches_the_cpu_dft() {
        for lg in LOGS {
            let input = random(lg, 0xf0 + lg as u64);
            let expected = cpu_dft(&input);
            let mut actual = input.clone();
            ntt_host(0, &mut actual, Order::NN, Direction::Forward, false);
            assert_eq!(actual, expected, "lg {lg}");
            assert_canonical(&actual, "forward NN");
        }
    }

    #[test]
    fn reversed_orders_are_the_bit_reversal_of_natural_ones() {
        for lg in LOGS {
            let input = random(lg, 0xb1 + lg as u64);
            let mut natural = cpu_dft(&input);
            let mut nr = input.clone();
            ntt_host(0, &mut nr, Order::NR, Direction::Forward, false);
            reverse_slice_index_bits(&mut natural);
            assert_eq!(nr, natural, "NR at lg {lg}");
            // RN: bit-reversed input yields the natural-order output.
            let mut reversed_input = input.clone();
            reverse_slice_index_bits(&mut reversed_input);
            ntt_host(0, &mut reversed_input, Order::RN, Direction::Forward, false);
            assert_eq!(reversed_input, cpu_dft(&input), "RN at lg {lg}");
        }
    }

    #[test]
    fn inverse_is_normalized_upstream() {
        for lg in LOGS {
            let input = random(lg, 0x1d + lg as u64);
            let mut actual = input.clone();
            ntt_host(0, &mut actual, Order::NN, Direction::Inverse, false);
            assert_eq!(actual, cpu_idft(&input), "inverse NN at lg {lg}");
            // A forward NR followed by an inverse RN is the identity, so the
            // prover's inverse-then-forward pair needs no scaling of its own.
            let mut round_trip = input.clone();
            ntt_host(0, &mut round_trip, Order::NR, Direction::Forward, false);
            ntt_host(0, &mut round_trip, Order::RN, Direction::Inverse, false);
            assert_eq!(round_trip, input, "round trip at lg {lg}");
        }
    }

    #[test]
    fn coset_transform_uses_the_field_generator() {
        for lg in LOGS {
            let input = random(lg, 0xc0 + lg as u64);
            let mut actual = input.clone();
            ntt_host(0, &mut actual, Order::NN, Direction::Forward, true);
            assert_eq!(actual, cpu_coset_dft(&input), "coset forward NN at lg {lg}");
        }
    }

    #[test]
    fn extreme_canonical_values_transform_and_stay_canonical() {
        // Upstream takes canonical words only: raw representatives at or
        // above the modulus, which the first-party kernels reduce lazily,
        // transform to different values, so the adapter's callers reduce
        // first. Canonical extremes must survive unchanged.
        let p = Goldilocks::ORDER_U64;
        let words: Vec<u64> = [0, 1, p - 1, 7, p - 7, 1 << 32, (1 << 32) - 1, p - (1 << 32)]
            .into_iter()
            .cycle()
            .take(1 << 10)
            .collect();
        let input: Vec<Goldilocks> = words.iter().map(|&w| Goldilocks::from_u64(w)).collect();
        assert_eq!(
            raw_words(&input),
            &words[..],
            "the inputs are stored canonically"
        );
        let mut actual = input.clone();
        ntt_host(0, &mut actual, Order::NN, Direction::Forward, false);
        assert_eq!(actual, cpu_dft(&input));
        assert_canonical(&actual, "forward of canonical extremes");
        ntt_host(0, &mut actual, Order::NN, Direction::Inverse, false);
        assert_eq!(actual, input);
        assert_canonical(&actual, "inverse of canonical extremes");
    }
}

//! Stage-1 pinning of a batch: the values at a shared out-of-domain point
//! `z₀` of every active circuit's fixed and main columns, claimed before the
//! lookup challenges and opened by every shard's opening proof.
//!
//! See [`crate::batch`] ("Stage-1 pinning") for the protocol. This module
//! holds what the prover and the verifier need besides the transcript: the
//! layout of the claimed values, their evaluation from committed or raw
//! traces, and the checks on `z₀` and on the shape of the claimed values.

use crate::config::{Domain, ProofConfig, Val};
use crate::prover::Stage1;
use crate::system::{ProverKey, System};
use crate::traits::{Algebra, EvaluationDomain, Field, Pcs, TwoAdicField, batch_inverse};
use crate::witness::{PreparedWitness, TraceGenerator, TraceSource};

use p3_matrix::Matrix;
use p3_maybe_rayon::prelude::*;

/// The claimed values at `z₀` of one shard: for each active circuit, in
/// active order, the values of its fixed columns (none if the circuit has no
/// fixed trace) followed by the values of its main columns, each list in
/// column order.
pub type ShardPins<EF> = Vec<Vec<EF>>;

/// The pinning point and one shard's claimed values at it, as the shard's
/// opening proof uses them.
#[derive(Clone, Copy)]
pub struct StagePin<'a, EF> {
    /// The shared out-of-domain point `z₀`.
    pub point: EF,
    /// The shard's claimed values at `point` ([`ShardPins`]).
    pub values: &'a [Vec<EF>],
    /// Whether `values` were evaluated from the committed stage 1 the shard
    /// is proved from and from the prover key. The opening proof then takes
    /// them as its values at `z₀`; otherwise it evaluates the committed
    /// columns at `z₀` and checks that they agree.
    pub from_commitment: bool,
}

/// The claimed values at `z₀` of every shard of a batch, as a prover holds
/// them: one [`ShardPins`] per shard, in shard order, each marked with
/// whether it was evaluated from the shard's retained, committed stage 1
/// ([`crate::system::System::batch_pins`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchPins<EF> {
    values: Vec<ShardPins<EF>>,
    from_commitment: Vec<bool>,
}

impl<EF> Default for BatchPins<EF> {
    fn default() -> Self {
        Self {
            values: Vec::new(),
            from_commitment: Vec::new(),
        }
    }
}

impl<EF> BatchPins<EF> {
    /// Claimed values obtained some other way than from the committed stage
    /// 1 of each shard: every shard's opening proof evaluates its committed
    /// columns at `z₀` again and checks them against `values`.
    pub fn new(values: Vec<ShardPins<EF>>) -> Self {
        let from_commitment = vec![false; values.len()];
        Self {
            values,
            from_commitment,
        }
    }

    /// Claimed values of which those of shard `k` were evaluated from the
    /// committed stage 1 shard `k` is proved from, and from the prover key,
    /// exactly when `from_commitment[k]`.
    pub(crate) fn with_provenance(values: Vec<ShardPins<EF>>, from_commitment: Vec<bool>) -> Self {
        debug_assert_eq!(values.len(), from_commitment.len());
        Self {
            values,
            from_commitment,
        }
    }

    /// The claimed values, one [`ShardPins`] per shard.
    pub fn values(&self) -> &[ShardPins<EF>] {
        &self.values
    }

    /// The claimed values, one [`ShardPins`] per shard, as a batch proof
    /// carries them ([`crate::batch::BatchProof::pinned`]).
    pub fn into_values(self) -> Vec<ShardPins<EF>> {
        self.values
    }

    /// Shard `shard`'s values, with whether they come from its commitment.
    pub(crate) fn shard(&self, shard: usize) -> Option<(&[Vec<EF>], bool)> {
        Some((
            self.values.get(shard)?.as_slice(),
            self.from_commitment[shard],
        ))
    }
}

/// The number of cells of a generated trace held at once while it is
/// evaluated at an out-of-domain point ([`evaluate_generated`]), per worker.
pub(crate) const PIN_TILE_CELLS: usize = 1 << 16;

/// The least number of rows whose barycentric weights are inverted in one
/// batch.
const WEIGHT_BLOCK_ROWS: usize = 1 << 10;

/// The barycentric weights `xᵢ / (z − xᵢ)`, `xᵢ = shift · gⁱ`, of the `len`
/// rows from row `first` on.
fn row_weights<F, EF>(generator: F, shift: F, z: EF, first: usize, len: usize) -> Vec<EF>
where
    F: TwoAdicField,
    EF: Field + Algebra<F>,
{
    let start = shift * generator.exp_u64(first as u64);
    let points: Vec<F> = generator
        .powers()
        .take(len)
        .map(|power| start * power)
        .collect();
    let differences: Vec<EF> = points.iter().map(|&x| z - EF::from(x)).collect();
    batch_inverse(&differences)
        .into_iter()
        .zip(points)
        .map(|(inverse, x)| inverse * x)
        .collect()
}

/// The values at `z` of `width` polynomials of degree below `height`, given
/// by their values on the coset `shift · ⟨g⟩` in natural order, `g`
/// generating the subgroup of order `height`. Barycentric form: with
/// `xᵢ = shift · gⁱ`,
///
/// ```text
/// p(z) = (zⁿ − shiftⁿ) / (n · shiftⁿ) · Σᵢ xᵢ / (z − xᵢ) · p(xᵢ).
/// ```
///
/// The rows are visited in blocks of at least `block_rows` rows, in parallel;
/// `accumulate(first, weights, sums)` adds to `sums` the values of the rows
/// from `first` on, one row per weight, times their weights. Only one block's
/// weights are held per worker, so the memory besides `accumulate`'s is
/// `O(block_rows + width)` per worker. The sum is exact, so the result does
/// not depend on the blocks.
///
/// # Panics
/// Panics if `z` lies on the coset.
fn evaluate_rows<F, EF, A>(
    height: usize,
    width: usize,
    shift: F,
    z: EF,
    block_rows: usize,
    accumulate: A,
) -> Vec<EF>
where
    F: TwoAdicField,
    EF: Field + Algebra<F>,
    A: Fn(usize, &[EF], &mut [EF]) + Sync,
{
    let zero = <EF as Algebra<EF>>::ZERO;
    if height == 0 {
        return vec![zero; width];
    }
    let log_n = p3_util::log2_strict_usize(height);
    let generator = F::two_adic_generator(log_n);
    let block_rows = block_rows.clamp(1, height);
    let sums = (0..height.div_ceil(block_rows))
        .into_par_iter()
        .par_fold_reduce(
            || vec![zero; width],
            |mut acc, block| {
                let first = block * block_rows;
                let len = block_rows.min(height - first);
                let weights = row_weights(generator, shift, z, first, len);
                accumulate(first, &weights, &mut acc);
                acc
            },
            |mut left, right| {
                for (l, r) in left.iter_mut().zip(right) {
                    *l += r;
                }
                left
            },
        );
    let shift_pow_n = shift.exp_power_of_2(log_n);
    let factor = (z.exp_power_of_2(log_n) - EF::from(shift_pow_n))
        * EF::from((F::from_usize(height) * shift_pow_n).inverse());
    sums.into_iter().map(|sum| sum * factor).collect()
}

/// Adds to `sums` the rows of the row-major `values` of width `sums.len()`,
/// row `i` times `weights[i]`.
fn add_weighted_rows<F, EF>(values: &[F], weights: &[EF], sums: &mut [EF])
where
    F: Field,
    EF: Field + Algebra<F>,
{
    for (row, &weight) in values.chunks_exact(sums.len()).zip(weights) {
        for (sum, &value) in sums.iter_mut().zip(row) {
            *sum += weight * value;
        }
    }
}

/// The values at `z` of the columns of `evals`, the evaluations of
/// polynomials of degree below `n = evals.height()` on the coset
/// `shift · ⟨g⟩` in natural order, where `g` generates the subgroup of order
/// `n` (barycentric form, [`evaluate_rows`]).
///
/// # Panics
/// Panics if `z` lies on the coset.
pub(crate) fn evaluate_columns<F, EF, M>(evals: &M, shift: F, z: EF) -> Vec<EF>
where
    F: TwoAdicField,
    EF: Field + Algebra<F>,
    M: Matrix<F>,
{
    evaluate_rows(
        evals.height(),
        evals.width(),
        shift,
        z,
        WEIGHT_BLOCK_ROWS,
        |first, weights, sums| {
            for (row, &weight) in weights.iter().enumerate() {
                let values = evals.row_slice(first + row).expect("row within the matrix");
                for (sum, &value) in sums.iter_mut().zip(values.iter()) {
                    *sum += weight * value;
                }
            }
        },
    )
}

/// The values at `z` of the columns of the trace `generator` writes, read as
/// in [`evaluate_columns`], without holding the trace: its rows are written
/// into a buffer of at most `tile_cells` cells (one row if a row is wider) and
/// accumulated tile by tile, so that each worker holds `O(tile_cells + width)`
/// cells. Equal to [`evaluate_columns`] of the materialized trace.
///
/// # Panics
/// Panics if `z` lies on the coset.
pub(crate) fn evaluate_generated<F, EF>(
    generator: &dyn TraceGenerator<F>,
    shift: F,
    z: EF,
    tile_cells: usize,
) -> Vec<EF>
where
    F: TwoAdicField,
    EF: Field + Algebra<F>,
{
    if let Some(mat) = generator.as_host_matrix() {
        return evaluate_columns(mat, shift, z);
    }
    let width = generator.width();
    let tile_rows = (tile_cells / width.max(1)).max(1);
    evaluate_rows(
        generator.height(),
        width,
        shift,
        z,
        tile_rows.max(WEIGHT_BLOCK_ROWS),
        |first, weights, sums| {
            if width == 0 {
                return;
            }
            let mut tile = F::zero_vec(tile_rows.min(weights.len()) * width);
            for (k, tile_weights) in weights.chunks(tile_rows).enumerate() {
                let cells = &mut tile[..tile_weights.len() * width];
                generator.write_rows(first + k * tile_rows, cells);
                add_weighted_rows(cells, tile_weights, sums);
            }
        },
    )
}

impl<SC> System<SC>
where
    SC: ProofConfig,
    Val<SC>: TwoAdicField,
{
    /// The number of values claimed at `z₀` for circuit `circuit` when it is
    /// active: its fixed width, if it has a fixed trace, plus its main width.
    pub fn pinned_width(&self, circuit: usize) -> usize {
        let c = &self.circuits[circuit];
        let fixed = if self.preprocessed_indices[circuit].is_some() {
            c.preprocessed_width
        } else {
            0
        };
        fixed + c.main_width
    }

    /// The claimed values of one shard have the layout [`ShardPins`] fixes
    /// for the activation bitmap `active`.
    pub(crate) fn shard_pins_shape_ok(&self, active: &[bool], pins: &[Vec<SC::Challenge>]) -> bool {
        let mut active_circuits = active
            .iter()
            .enumerate()
            .filter_map(|(ci, &is_active)| is_active.then_some(ci));
        let mut rows = pins.iter();
        loop {
            match (active_circuits.next(), rows.next()) {
                (Some(ci), Some(row)) if row.len() == self.pinned_width(ci) => {}
                (None, None) => return true,
                _ => return false,
            }
        }
    }

    /// `z₀` is usable for a shard with log trace heights `log_degrees`: it is
    /// not zero, and for every height it is outside the trace domain and
    /// outside the coset the PCS commits the trace's columns on (the trace
    /// domain's disjoint coset of the blown-up size).
    pub(crate) fn pinning_point_ok(
        &self,
        point: SC::Challenge,
        log_degrees: impl IntoIterator<Item = usize>,
    ) -> bool {
        let pcs = self.config.pcs();
        let log_blowup = self.config.log_blowup();
        let one = <SC::Challenge as Algebra<SC::Challenge>>::ONE;
        let off = |domain: Domain<SC>, log_size: usize| {
            (point * SC::Challenge::from(domain.first_point().inverse())).exp_power_of_2(log_size)
                != one
        };
        let zk_extra = usize::from(self.config.is_zk());
        !point.is_zero()
            && log_degrees.into_iter().all(|log_degree| {
                let trace_domain = pcs.natural_domain_for_degree(1 << log_degree);
                let lde_log = log_degree + zk_extra + log_blowup;
                off(trace_domain, log_degree)
                    && off(trace_domain.create_disjoint_domain(1 << lde_log), lde_log)
            })
    }

    /// The values at `point` of the fixed columns of circuit `circuit`, read
    /// from the preprocessed commitment.
    ///
    /// # Panics
    /// Panics if the circuit has no fixed trace.
    pub fn fixed_values_at(
        &self,
        key: &ProverKey<SC>,
        circuit: usize,
        point: SC::Challenge,
    ) -> Vec<SC::Challenge> {
        let pcs = self.config.pcs();
        let slot = self.preprocessed_indices[circuit].expect("circuit has a fixed trace");
        let data = key
            .preprocessed_data
            .as_ref()
            .expect("system has a preprocessed commitment");
        let degree = self.circuits[circuit].preprocessed_height;
        let coset = pcs
            .natural_domain_for_degree(degree)
            .create_disjoint_domain(degree);
        let evals = pcs.get_evaluations_on_domain(data, slot, coset);
        evaluate_columns(&evals, coset.first_point(), point)
    }

    /// The fixed values of every circuit with a fixed trace that is active
    /// in `active` for some shard, indexed by circuit.
    pub(crate) fn fixed_values_for<'a>(
        &self,
        key: &ProverKey<SC>,
        actives: impl IntoIterator<Item = &'a [bool]>,
        point: SC::Challenge,
    ) -> Vec<Option<Vec<SC::Challenge>>> {
        let mut used = vec![false; self.circuits.len()];
        for active in actives {
            for (flag, &is_active) in used.iter_mut().zip(active) {
                *flag |= is_active;
            }
        }
        used.iter()
            .enumerate()
            .map(|(ci, &is_used)| {
                (is_used && self.preprocessed_indices[ci].is_some())
                    .then(|| self.fixed_values_at(key, ci, point))
            })
            .collect()
    }

    /// One shard's claimed values at `point`, its main columns read from its
    /// committed stage 1 and its fixed columns from `fixed`
    /// ([`Self::fixed_values_for`]).
    pub fn stage_1_pins(
        &self,
        stage_1: &Stage1<SC>,
        fixed: &[Option<Vec<SC::Challenge>>],
        point: SC::Challenge,
    ) -> ShardPins<SC::Challenge> {
        let active_fixed: Vec<Option<Vec<SC::Challenge>>> = stage_1
            .active_indices
            .iter()
            .map(|&ci| fixed[ci].clone())
            .collect();
        if let Some(pins) = self.config.accelerated_stage_1_pins(
            &stage_1.stage_1_trace_data,
            &stage_1.log_degrees,
            &active_fixed,
            point,
        ) {
            return pins;
        }
        let pcs = self.config.pcs();
        stage_1
            .active_indices
            .iter()
            .zip(&stage_1.log_degrees)
            .zip(active_fixed)
            .enumerate()
            .map(|(pos, ((&_ci, &log_degree), fixed_row))| {
                let degree = 1 << log_degree;
                let poly_degree = if self.config.is_zk() {
                    degree << 1
                } else {
                    degree
                };
                let coset = pcs
                    .natural_domain_for_degree(degree)
                    .create_disjoint_domain(poly_degree);
                let evals = pcs.get_evaluations_on_domain(&stage_1.stage_1_trace_data, pos, coset);
                let mut row = fixed_row.unwrap_or_default();
                row.extend(evaluate_columns(&evals, coset.first_point(), point));
                row
            })
            .collect()
    }

    /// One shard's claimed values at `point`, its main columns evaluated from
    /// the raw traces of `witness` and its fixed columns from `fixed`
    /// ([`Self::fixed_values_for`]). Equal to [`Self::stage_1_pins`] of the
    /// stage 1 the witness commits to. A generated trace is not materialized:
    /// its rows are regenerated and evaluated tile by tile
    /// ([`evaluate_generated`]).
    pub fn witness_pins(
        &self,
        witness: PreparedWitness<Val<SC>>,
        fixed: &[Option<Vec<SC::Challenge>>],
        point: SC::Challenge,
    ) -> ShardPins<SC::Challenge> {
        let _timer = crate::prover::PhaseTimer::start("witness_pins");
        let pcs = self.config.pcs();
        let (active_indices, active_traces): (Vec<usize>, Vec<TraceSource<Val<SC>>>) = witness
            .traces
            .into_iter()
            .enumerate()
            .filter(|(_, trace)| trace.height() > 0)
            .unzip();
        let shifts: Vec<Val<SC>> = active_traces
            .iter()
            .map(|trace| pcs.natural_domain_for_degree(trace.height()).first_point())
            .collect();
        let active_fixed: Vec<Option<Vec<SC::Challenge>>> =
            active_indices.iter().map(|&ci| fixed[ci].clone()).collect();
        if let Some(pins) =
            self.config
                .accelerated_witness_pins(&active_traces, &shifts, &active_fixed, point)
        {
            return pins;
        }
        active_traces
            .into_iter()
            .zip(shifts)
            .zip(active_fixed)
            .map(|((trace, shift), fixed_row)| {
                let mut row = fixed_row.unwrap_or_default();
                row.extend(match &trace {
                    TraceSource::Host(matrix) => evaluate_columns(matrix, shift, point),
                    TraceSource::Generated(generator) => {
                        evaluate_generated(generator.as_ref(), shift, point, PIN_TILE_CELLS)
                    }
                });
                row
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::evaluate_columns;
    use crate::types::{ExtVal3, Val};
    use p3_field::{PrimeCharacteristicRing, TwoAdicField};
    use p3_matrix::dense::RowMajorMatrix;

    fn horner<R: PrimeCharacteristicRing + Copy>(coefficients: &[u64], x: R) -> R {
        coefficients
            .iter()
            .rev()
            .fold(R::ZERO, |acc, &c| acc * x + R::from_u64(c))
    }

    #[test]
    fn barycentric_evaluation_matches_the_coefficients() {
        // Columns 1 + 2x + 3x² + 4x³ and 5 + 9x³, on a coset and on the
        // subgroup of order 4.
        let columns = [[1u64, 2, 3, 4], [5, 0, 0, 9]];
        let z = ExtVal3::new([Val::from_u64(11), Val::from_u64(24), Val::from_u64(37)]);
        let expected: Vec<ExtVal3> = columns.iter().map(|c| horner(c, z)).collect();
        let g = Val::two_adic_generator(2);
        for shift in [Val::from_u64(7), Val::ONE] {
            let mut values = Vec::new();
            let mut x = shift;
            for _ in 0..4 {
                values.extend(columns.iter().map(|c| horner(c, x)));
                x *= g;
            }
            let matrix = RowMajorMatrix::new(values, 2);
            assert_eq!(evaluate_columns(&matrix, shift, z), expected);
        }
    }

    /// A generated trace of pseudo-random cells, a function of the cell's
    /// position only.
    struct HashRows {
        height: usize,
        width: usize,
        seed: u64,
    }

    impl HashRows {
        fn cell(&self, row: usize, col: usize) -> Val {
            let mut x = (row as u64)
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                .wrapping_add((col as u64).wrapping_mul(0xc2b2_ae3d_27d4_eb4f))
                .wrapping_add(self.seed);
            x ^= x >> 31;
            x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
            x ^= x >> 29;
            Val::from_u64(x)
        }
    }

    impl crate::witness::TraceGenerator<Val> for HashRows {
        fn height(&self) -> usize {
            self.height
        }

        fn width(&self) -> usize {
            self.width
        }

        fn write_rows(&self, first: usize, output: &mut [Val]) {
            for (local, row) in output.chunks_exact_mut(self.width).enumerate() {
                let r = (first + local) % self.height;
                for (c, cell) in row.iter_mut().enumerate() {
                    *cell = self.cell(r, c);
                }
            }
        }

        #[cfg(feature = "cuda")]
        fn write_device_rows(
            &self,
            _output: crate::cuda::DeviceTraceView<'_>,
        ) -> Result<(), String> {
            Err("host-only test source".to_string())
        }
    }

    fn rss_point() -> ExtVal3 {
        ExtVal3::new([Val::from_u64(11), Val::from_u64(24), Val::from_u64(37)])
    }

    /// The values at `z` of the columns of a trace, materialized, with the
    /// weights of all rows inverted in one batch: the reference for the tiled
    /// evaluations.
    fn materialized_pins(
        trace: crate::witness::TraceSource<Val>,
        shift: Val,
        z: ExtVal3,
    ) -> Vec<ExtVal3> {
        use crate::traits::{Field as CrateField, TwoAdicField as CrateTwoAdic, batch_inverse};
        use p3_matrix::Matrix;
        let evals = trace.materialize();
        let n = evals.height();
        let width = evals.width();
        if n == 0 {
            return vec![<ExtVal3 as crate::traits::Algebra<ExtVal3>>::ZERO; width];
        }
        let log_n = p3_util::log2_strict_usize(n);
        let generator = <Val as CrateTwoAdic>::two_adic_generator(log_n);
        let points: Vec<Val> = CrateField::powers(&generator)
            .take(n)
            .map(|power| shift * power)
            .collect();
        let differences: Vec<ExtVal3> = points.iter().map(|&x| z - ExtVal3::from(x)).collect();
        let weights: Vec<ExtVal3> = batch_inverse(&differences)
            .iter()
            .zip(&points)
            .map(|(&inverse, &x)| inverse * x)
            .collect();
        let mut sums = vec![<ExtVal3 as crate::traits::Algebra<ExtVal3>>::ZERO; width];
        for (row, &weight) in weights.iter().enumerate() {
            let values = evals.row_slice(row).expect("row within the matrix");
            for (sum, &value) in sums.iter_mut().zip(values.iter()) {
                *sum += weight * value;
            }
        }
        let shift_pow_n = CrateField::exp_power_of_2(&shift, log_n);
        let factor = (CrateField::exp_power_of_2(&z, log_n) - ExtVal3::from(shift_pow_n))
            * ExtVal3::from(CrateField::inverse(
                &(<Val as CrateField>::from_usize(n) * shift_pow_n),
            ));
        sums.into_iter().map(|sum| sum * factor).collect()
    }

    fn generated(height: usize, width: usize, seed: u64) -> crate::witness::TraceSource<Val> {
        crate::witness::TraceSource::Generated(std::sync::Arc::new(HashRows {
            height,
            width,
            seed,
        }))
    }

    fn pseudo_random_point(seed: u64) -> ExtVal3 {
        let source = HashRows {
            height: 1,
            width: 3,
            seed: seed ^ 0x5eed,
        };
        ExtVal3::new([source.cell(7, 0), source.cell(7, 1), source.cell(7, 2)])
    }

    #[test]
    fn tiled_pins_equal_materialized_pins() {
        // Tiles of `tile_cells` cells: rows per tile dividing the height,
        // not dividing it (`3` or `5` rows, or `48 / 7 = 6`), one row wider
        // than a tile, blocks of weights not dividing the height (`1500`
        // rows), and the whole trace in one tile.
        let cases: [(usize, usize, usize); 10] = [
            (1, 1, 1),
            (2, 3, 4),
            (16, 4, 16),
            (64, 5, 15),
            (64, 7, 48),
            (256, 3, 15),
            (128, 40, 16),
            (1 << 12, 9, 45),
            (1 << 12, 3, 4500),
            (1 << 12, 2, 1 << 20),
        ];
        for (seed, &(height, width, tile_cells)) in cases.iter().enumerate() {
            let seed = seed as u64;
            let z = pseudo_random_point(seed);
            for shift in [Val::ONE, Val::from_u64(7)] {
                let expected = materialized_pins(generated(height, width, seed), shift, z);
                let source = HashRows {
                    height,
                    width,
                    seed,
                };
                assert_eq!(
                    super::evaluate_generated(&source, shift, z, tile_cells),
                    expected,
                    "height {height}, width {width}, tile {tile_cells} cells"
                );
                let host = generated(height, width, seed).materialize();
                assert_eq!(evaluate_columns(&host, shift, z), expected);
            }
        }
    }

    #[test]
    fn tiled_pins_of_an_empty_trace() {
        let source = HashRows {
            height: 0,
            width: 3,
            seed: 0,
        };
        assert_eq!(
            super::evaluate_generated(&source, Val::ONE, rss_point(), 4),
            vec![ExtVal3::ZERO; 3]
        );
    }

    fn peak_rss_kib() -> u64 {
        let status = std::fs::read_to_string("/proc/self/status").expect("/proc/self/status");
        status
            .lines()
            .find_map(|line| line.strip_prefix("VmHWM:"))
            .and_then(|rest| rest.trim().trim_end_matches("kB").trim().parse().ok())
            .expect("VmHWM in /proc/self/status")
    }

    /// Peak resident memory of evaluating a generated `2^20 × 128` trace at
    /// an out-of-domain point after materializing it.
    #[test]
    #[ignore = "measures peak memory; run alone in release"]
    fn peak_rss_materialized_pins() {
        let start = peak_rss_kib();
        let values = materialized_pins(generated(1 << 20, 128, 1), Val::ONE, rss_point());
        eprintln!(
            "materialized: peak RSS {} KiB (start {start} KiB), first value {:?}",
            peak_rss_kib(),
            values[0]
        );
    }

    /// Peak resident memory of evaluating the same trace tile by tile.
    #[test]
    #[ignore = "measures peak memory; run alone in release"]
    fn peak_rss_tiled_pins() {
        let start = peak_rss_kib();
        let source = HashRows {
            height: 1 << 20,
            width: 128,
            seed: 1,
        };
        let values =
            super::evaluate_generated(&source, Val::ONE, rss_point(), super::PIN_TILE_CELLS);
        eprintln!(
            "tiled: peak RSS {} KiB (start {start} KiB), first value {:?}",
            peak_rss_kib(),
            values[0]
        );
    }
}

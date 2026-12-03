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
use crate::witness::PreparedWitness;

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

/// The values at `z` of the columns of `evals`, the evaluations of
/// polynomials of degree below `n = evals.height()` on the coset
/// `shift · ⟨g⟩` in natural order, where `g` generates the subgroup of order
/// `n`. Barycentric form: with `xᵢ = shift · gⁱ`,
///
/// ```text
/// p(z) = (zⁿ − shiftⁿ) / (n · shiftⁿ) · Σᵢ xᵢ / (z − xᵢ) · p(xᵢ).
/// ```
///
/// # Panics
/// Panics if `z` lies on the coset.
pub(crate) fn evaluate_columns<F, EF, M>(evals: &M, shift: F, z: EF) -> Vec<EF>
where
    F: TwoAdicField,
    EF: Field + Algebra<F>,
    M: Matrix<F>,
{
    let n = evals.height();
    let width = evals.width();
    if n == 0 {
        return vec![<EF as Algebra<EF>>::ZERO; width];
    }
    let log_n = p3_util::log2_strict_usize(n);
    let generator = F::two_adic_generator(log_n);
    let points: Vec<F> = generator
        .powers()
        .take(n)
        .map(|power| shift * power)
        .collect();
    let differences: Vec<EF> = points.iter().map(|&x| z - EF::from(x)).collect();
    let inverses = batch_inverse(&differences);
    let weights: Vec<EF> = inverses
        .iter()
        .zip(&points)
        .map(|(&inverse, &x)| inverse * x)
        .collect();
    let sums = (0..n).into_par_iter().par_fold_reduce(
        || vec![<EF as Algebra<EF>>::ZERO; width],
        |mut acc, row| {
            let values = evals.row_slice(row).expect("row within the matrix");
            let weight = weights[row];
            for (sum, &value) in acc.iter_mut().zip(values.iter()) {
                *sum += weight * value;
            }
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
        * EF::from((F::from_usize(n) * shift_pow_n).inverse());
    sums.into_iter().map(|sum| sum * factor).collect()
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
        let pcs = self.config.pcs();
        stage_1
            .active_indices
            .iter()
            .zip(&stage_1.log_degrees)
            .enumerate()
            .map(|(pos, (&ci, &log_degree))| {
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
                let mut row = fixed[ci].clone().unwrap_or_default();
                row.extend(evaluate_columns(&evals, coset.first_point(), point));
                row
            })
            .collect()
    }

    /// One shard's claimed values at `point`, its main columns evaluated from
    /// the raw traces of `witness` and its fixed columns from `fixed`
    /// ([`Self::fixed_values_for`]). Equal to [`Self::stage_1_pins`] of the
    /// stage 1 the witness commits to.
    pub fn witness_pins(
        &self,
        witness: PreparedWitness<Val<SC>>,
        fixed: &[Option<Vec<SC::Challenge>>],
        point: SC::Challenge,
    ) -> ShardPins<SC::Challenge> {
        let pcs = self.config.pcs();
        witness
            .traces
            .into_iter()
            .enumerate()
            .filter(|(_, trace)| trace.height() > 0)
            .map(|(ci, trace)| {
                let trace = trace.materialize();
                let domain = pcs.natural_domain_for_degree(trace.height());
                let mut row = fixed[ci].clone().unwrap_or_default();
                row.extend(evaluate_columns(&trace, domain.first_point(), point));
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
}

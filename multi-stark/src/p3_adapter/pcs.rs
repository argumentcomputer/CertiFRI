//! [`crate::traits::Pcs`] for the Plonky3 two-adic FRI PCS.
//!
//! [`FriPcs`] wraps [`TwoAdicFriPcs`] together with the blowup (which p3
//! keeps private) and a DFT engine for the quotient path. Everything
//! FRI-representation-specific about the quotient commit lives here: the
//! prover hands over quotient EVALUATIONS on the disjoint domain, and
//! this adapter slices coefficients with the committed LDE's coset shift
//! folded in (`shifted_quotient_slices`) and builds the committed LDE
//! with one zero-padded DFT (`lde_from_shifted_coefficients`) —
//! bit-identical to `Pcs::commit` on the slices' trace-domain
//! evaluations, while skipping two size-n transforms per column.

use std::marker::PhantomData;

use p3_commit::{Pcs as P3Pcs, PolynomialSpace};
use p3_dft::TwoAdicSubgroupDft;
use p3_field::{ExtensionField, TwoAdicField};
use p3_fri::TwoAdicFriPcs;
use p3_matrix::Matrix;
use p3_matrix::bitrev::BitReversibleMatrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_maybe_rayon::prelude::*;
use p3_util::{log2_strict_usize, reverse_bits_len};

use crate::traits::{EvaluationDomain, OpenedValues, Pcs, VerifyRounds};
use crate::types::{CommitmentParameters, FriParameters};

/// The p3 FRI PCS plus the two pieces of configuration the adapter needs
/// that p3 keeps internal: the blowup (the quotient-degree budget) and a
/// DFT engine for the quotient commit.
pub struct FriPcs<
    F,
    EF,
    Challenger,
    Dft,
    ValMmcs,
    ChallengeMmcs,
    Inner = TwoAdicFriPcs<F, Dft, ValMmcs, ChallengeMmcs>,
> {
    inner: Inner,
    quotient_dft: Dft,
    /// Protocol parameters retained for verifier-key serialization.
    commitment_parameters: CommitmentParameters,
    fri_parameters: FriParameters,
    _marker: PhantomData<(F, EF, Challenger, ValMmcs, ChallengeMmcs)>,
}

impl<F, EF, Challenger, Dft: Default, ValMmcs, ChallengeMmcs, Inner>
    FriPcs<F, EF, Challenger, Dft, ValMmcs, ChallengeMmcs, Inner>
{
    pub fn new(
        inner: Inner,
        commitment_parameters: CommitmentParameters,
        fri_parameters: FriParameters,
    ) -> Self {
        Self {
            inner,
            quotient_dft: Dft::default(),
            commitment_parameters,
            fri_parameters,
            _marker: PhantomData,
        }
    }

    pub fn commitment_parameters(&self) -> CommitmentParameters {
        self.commitment_parameters
    }

    pub fn fri_parameters(&self) -> FriParameters {
        self.fri_parameters
    }

    pub(crate) fn inner(&self) -> &Inner {
        &self.inner
    }

    pub(crate) fn inner_mut(&mut self) -> &mut Inner {
        &mut self.inner
    }

    pub(crate) fn quotient_dft(&self) -> &Dft {
        &self.quotient_dft
    }
}

impl<F, EF, Challenger, Dft, ValMmcs, ChallengeMmcs, Inner> Pcs
    for FriPcs<F, EF, Challenger, Dft, ValMmcs, ChallengeMmcs, Inner>
where
    F: TwoAdicField + Ord,
    EF: TwoAdicField + ExtensionField<F>,
    Dft: TwoAdicSubgroupDft<F>,
    Inner: P3Pcs<EF, Challenger>,
    <Inner as P3Pcs<EF, Challenger>>::Domain:
        PolynomialSpace<Val = F> + EvaluationDomain<F = F, Challenge = EF>,
{
    type F = F;
    type Challenge = EF;
    type Domain = <Inner as P3Pcs<EF, Challenger>>::Domain;
    type Challenger = Challenger;
    type Commitment = <Inner as P3Pcs<EF, Challenger>>::Commitment;
    type ProverData = <Inner as P3Pcs<EF, Challenger>>::ProverData;
    type Proof = <Inner as P3Pcs<EF, Challenger>>::Proof;
    type Error = <Inner as P3Pcs<EF, Challenger>>::Error;
    type Evaluations<'a> = <Inner as P3Pcs<EF, Challenger>>::EvaluationsOnDomain<'a>;

    #[inline]
    fn natural_domain_for_degree(&self, degree: usize) -> Self::Domain {
        self.inner.natural_domain_for_degree(degree)
    }

    #[inline]
    fn max_quotient_degree(&self) -> usize {
        // The LDE-subsetting economy: trace evaluations on the quotient
        // domain come for free only up to the blowup.
        1 << self.commitment_parameters.log_blowup
    }

    #[inline]
    fn commit(
        &self,
        evaluations: Vec<(Self::Domain, RowMajorMatrix<F>)>,
    ) -> (Self::Commitment, Self::ProverData) {
        self.inner.commit(evaluations)
    }

    fn commit_quotient(
        &self,
        quotients: Vec<(Self::Domain, RowMajorMatrix<F>, usize)>,
    ) -> (Self::Commitment, Self::ProverData) {
        // `commit_ldes` skips the randomization a hiding PCS applies
        // inside `commit`; this path targets non-hiding configurations.
        assert!(
            !<Inner as P3Pcs<EF, Challenger>>::ZK,
            "committing the quotient from coefficients bypasses hiding-PCS randomization"
        );
        let ldes = quotients
            .into_iter()
            .map(|(quotient_domain, evaluations, quotient_degree)| {
                let sliced = shifted_quotient_slices(
                    &self.quotient_dft,
                    evaluations,
                    EvaluationDomain::first_point(&quotient_domain),
                    quotient_degree,
                );
                lde_from_shifted_coefficients(
                    &self.quotient_dft,
                    sliced,
                    self.commitment_parameters.log_blowup,
                )
            })
            .collect();
        self.inner.commit_ldes(ldes)
    }

    #[inline]
    fn get_evaluations_on_domain<'a>(
        &self,
        data: &'a Self::ProverData,
        idx: usize,
        domain: Self::Domain,
    ) -> Self::Evaluations<'a> {
        self.inner.get_evaluations_on_domain(data, idx, domain)
    }

    #[inline]
    fn open(
        &self,
        rounds: Vec<(&Self::ProverData, Vec<Vec<EF>>)>,
        challenger: &mut Challenger,
    ) -> (OpenedValues<EF>, Self::Proof) {
        self.inner.open(rounds, challenger)
    }

    #[inline]
    fn verify(
        &self,
        rounds: VerifyRounds<Self::Commitment, Self::Domain, EF>,
        proof: &Self::Proof,
        challenger: &mut Challenger,
    ) -> Result<(), Self::Error> {
        self.inner.verify(rounds, proof, challenger)
    }
}

/// From the quotient's evaluations on its disjoint domain — `q·n` rows of
/// `D` base columns on the coset `shift·H` with `|H| = q·n` — produce the
/// `n`-row, `q·D`-column matrix of slice coefficients with the committed
/// LDE's `GENERATOR` shift already folded in: the input
/// `lde_from_shifted_coefficients` expects.
///
/// Semantically this is three steps: coset iDFT to coefficients, slicing
/// `Q(X) = Σₖ X^{k·n}·cₖ(X)` into rows `[c₀ | … | c_{q−1}]`, and
/// pre-scaling row `r` by `GENERATOR^r`. Executed literally (the library
/// entry points) those steps cost a bit-reversal materialization, a serial
/// row-swap pass, two serial full-matrix scaling passes, and a serial
/// gather. But the composition collapses: with `N = q·n` and `S` the raw
/// bit-reversed storage of the forward DFT,
///
/// ```text
///   idft(f)ⱼ = N⁻¹ · dft(f)_{(N−j) mod N} = N⁻¹ · S[rev((N−j) mod N)]
/// ```
///
/// and the coset-unscale factor `shift^{−j}` at `j = k·n + r` splits into
/// `shift^{−k·n} · shift^{−r}`, whose row-dependent part cancels the LDE
/// pre-scale `GENERATOR^r` exactly, because the disjoint quotient domain's
/// shift IS the generator (asserted below; `create_disjoint_domain` on a
/// natural trace domain guarantees it). What survives is a single parallel
/// gather off the DFT storage with ONE constant weight per slice:
/// `wₖ = N⁻¹ · GENERATOR^{−k·n}`.
pub(crate) fn shifted_quotient_slices<F: TwoAdicField + Ord>(
    dft: &impl TwoAdicSubgroupDft<F>,
    quotient_evals: RowMajorMatrix<F>,
    domain_shift: F,
    quotient_degree: usize,
) -> RowMajorMatrix<F> {
    assert_eq!(
        domain_shift,
        F::GENERATOR,
        "quotient domain shift must equal the LDE shift for the scalings to cancel"
    );
    let ext_degree = quotient_evals.width();
    let big_height = quotient_evals.height();
    let log_big_height = log2_strict_usize(big_height);
    debug_assert_eq!(big_height % quotient_degree, 0);
    let n = big_height / quotient_degree;
    let width = quotient_degree * ext_degree;
    // Raw storage of the forward DFT: natural index `k` lives at row
    // `rev(k)`, and the unwrap out of the bit-reversed view is copy-free.
    let storage = dft
        .dft_batch(quotient_evals)
        .bit_reverse_rows()
        .to_row_major_matrix();
    let n_inv = F::ONE.div_2exp_u64(log_big_height as u64);
    let weight_step = F::GENERATOR.exp_u64(n as u64).inverse();
    let weights: Vec<F> = weight_step
        .powers()
        .take(quotient_degree)
        .map(|w| w * n_inv)
        .collect();
    let mut values = crate::hugepage::alloc_hugepage_p3_zero_vec(n * width);
    values
        .par_chunks_mut(width)
        .enumerate()
        .for_each(|(row, out)| {
            for (chunk, weight) in weights.iter().enumerate() {
                let j = chunk * n + row;
                let src = reverse_bits_len(
                    big_height.wrapping_sub(j) & (big_height - 1),
                    log_big_height,
                );
                let src = &storage.values[src * ext_degree..(src + 1) * ext_degree];
                for (out, src) in out[chunk * ext_degree..(chunk + 1) * ext_degree]
                    .iter_mut()
                    .zip(src)
                {
                    *out = *src * *weight;
                }
            }
        });
    RowMajorMatrix::new(values, width)
}

/// Low-degree extension of column polynomials given by their COEFFICIENTS
/// with the `GENERATOR` coset shift already folded in (row `j`
/// pre-multiplied by `GENERATOR^j`, which `shifted_quotient_slices`
/// produces for free), in the exact layout `Pcs::commit` stores for
/// evaluations on the natural domain: `2^log_blowup` row blocks, where
/// block `b` holds the evaluations on the coset `GENERATOR · w^rev(b) · H`
/// in bit-reversed row order (`H` is the size-`n` subgroup, `w` generates
/// the size-`2^log_blowup · n` subgroup, and `rev` reverses `log_blowup`
/// bits). Globally that is the bit-reversal of the natural order of the
/// whole blown-up coset — i.e.
/// `coset_lde_batch(evals, log_blowup, GENERATOR).bit_reverse_rows()`,
/// which is what `TwoAdicFriPcs::commit` computes.
///
/// Committing the result via `Pcs::commit_ldes` is therefore bit-identical
/// to `Pcs::commit` on the columns' trace-domain evaluations — field
/// arithmetic is exact, so equal polynomials give equal evaluations no
/// matter which transform produced them — while skipping both that
/// evaluation DFT and the inverse DFT `commit` would open with.
///
/// The whole extension is ONE size-`2^log_blowup · n` transform: zero-pad
/// the shifted coefficients to the LDE height (which leaves the column
/// polynomials unchanged) and DFT. That spends `log_blowup` more butterfly
/// layers than `2^log_blowup` separate size-`n` coset DFTs would, but one
/// batched transform is what the memory traffic wants: no per-coset matrix
/// clones, no per-coset serial shift-scaling passes inside
/// `coset_dft_batch`, no reassembly copies, and `Radix2DitParallel`'s
/// native output order is already the bit-reversed storage order, so the
/// final unwrap is copy-free.
pub(crate) fn lde_from_shifted_coefficients<F: TwoAdicField + Ord>(
    dft: &impl TwoAdicSubgroupDft<F>,
    mut coefficients: RowMajorMatrix<F>,
    log_blowup: usize,
) -> RowMajorMatrix<F> {
    let height = coefficients.height();
    crate::hugepage::pad_matrix_to_height(&mut coefficients, height << log_blowup, F::ZERO);
    dft.dft_batch(coefficients)
        .bit_reverse_rows()
        .to_row_major_matrix()
}

/// The wrapped Plonky3 PCS, for the operations this type does not override.
impl<F, EF, Challenger, Dft, ValMmcs, ChallengeMmcs, Inner> core::ops::Deref
    for FriPcs<F, EF, Challenger, Dft, ValMmcs, ChallengeMmcs, Inner>
{
    type Target = Inner;
    fn deref(&self) -> &Inner {
        &self.inner
    }
}

/// Reference form of `lde_from_shifted_coefficients` taking PLAIN
/// coefficients: folds the `GENERATOR` shift in explicitly. Only the
/// pinning tests need it; the prover gets the shift for free inside
/// `shifted_quotient_slices`.
#[cfg(test)]
fn lde_from_coefficients<F: TwoAdicField + Ord>(
    dft: &impl TwoAdicSubgroupDft<F>,
    mut coefficients: RowMajorMatrix<F>,
    log_blowup: usize,
) -> RowMajorMatrix<F> {
    scale_rows_by_powers(&mut coefficients, F::GENERATOR);
    lde_from_shifted_coefficients(dft, coefficients, log_blowup)
}

/// Multiplies row `j` of `mat` by `base^j`, in parallel: each chunk of rows
/// pays one exponentiation and steps serially from there.
#[cfg(test)]
fn scale_rows_by_powers<F: p3_field::Field>(mat: &mut RowMajorMatrix<F>, base: F) {
    const ROWS_PER_CHUNK: usize = 512;
    let width = mat.width();
    mat.values
        .par_chunks_mut(ROWS_PER_CHUNK * width)
        .enumerate()
        .for_each(|(chunk, rows)| {
            let mut weight = base.exp_u64((chunk * ROWS_PER_CHUNK) as u64);
            for row in rows.chunks_mut(width) {
                for value in row {
                    *value *= weight;
                }
                weight *= base;
            }
        });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::Val;
    use p3_dft::Radix2DitParallel;
    use p3_field::{Field, PrimeCharacteristicRing};
    use rand::{RngExt, SeedableRng, rngs::SmallRng};

    /// `lde_from_coefficients` must reproduce, value for value, the matrix
    /// `TwoAdicFriPcs::commit` stores for the same polynomials given as
    /// trace-domain evaluations: `coset_lde_batch` with the generator shift
    /// (the natural domain's shift is one), then a bit-reversal. This pins
    /// the exact substitution the quotient commit relies on.
    #[test]
    fn lde_from_coefficients_matches_commit_transform() {
        let mut rng = SmallRng::seed_from_u64(0);
        let dft = Radix2DitParallel::<Val>::default();
        for log_height in [0usize, 1, 2, 5, 8] {
            for log_blowup in [1usize, 2, 3] {
                for width in [1usize, 2, 7] {
                    let height = 1 << log_height;
                    let coefficients = RowMajorMatrix::new(
                        (0..height * width).map(|_| rng.random()).collect(),
                        width,
                    );
                    let evaluations = dft
                        .coset_dft_batch(coefficients.clone(), Val::ONE)
                        .to_row_major_matrix();
                    let expected = dft
                        .coset_lde_batch(evaluations, log_blowup, Val::GENERATOR)
                        .bit_reverse_rows()
                        .to_row_major_matrix();
                    let got = lde_from_coefficients(&dft, coefficients, log_blowup);
                    assert_eq!(got, expected, "h=2^{log_height} B=2^{log_blowup} w={width}");
                }
            }
        }
    }

    /// `shifted_quotient_slices` must reproduce, value for value, the naive
    /// composition it replaces: coset iDFT off the quotient domain, slicing
    /// the coefficients into `q` chunks per row, and folding the committed
    /// LDE's `GENERATOR` shift into the rows. This pins the scaling
    /// cancellation the fused gather relies on.
    #[test]
    fn shifted_quotient_slices_matches_naive_composition() {
        let mut rng = SmallRng::seed_from_u64(1);
        let dft = Radix2DitParallel::<Val>::default();
        for log_n in [0usize, 1, 2, 5, 7] {
            for quotient_degree in [1usize, 2, 4] {
                for ext_degree in [1usize, 2] {
                    let n = 1 << log_n;
                    let big_height = n * quotient_degree;
                    let evals = RowMajorMatrix::new(
                        (0..big_height * ext_degree).map(|_| rng.random()).collect(),
                        ext_degree,
                    );
                    // Naive path: coset iDFT, slice, fold the LDE shift in.
                    let coefficients = dft.coset_idft_batch(evals.clone(), Val::GENERATOR);
                    let width = quotient_degree * ext_degree;
                    let mut sliced = Vec::with_capacity(n * width);
                    for row in 0..n {
                        for chunk in 0..quotient_degree {
                            sliced.extend_from_slice(
                                &coefficients.values[(chunk * n + row) * ext_degree
                                    ..(chunk * n + row + 1) * ext_degree],
                            );
                        }
                    }
                    let mut expected = RowMajorMatrix::new(sliced, width);
                    scale_rows_by_powers(&mut expected, Val::GENERATOR);
                    let got = shifted_quotient_slices(&dft, evals, Val::GENERATOR, quotient_degree);
                    assert_eq!(
                        got, expected,
                        "n=2^{log_n} q={quotient_degree} D={ext_degree}"
                    );
                }
            }
        }
    }

    /// Every coset row block of a bit-reversed LDE built from shifted
    /// polynomial coefficients (`row r = g^r · a_r`) equals the forward DFT of
    /// length `h · 2^added_bits` applied to `row r` scaled by
    /// `δ_k^r = ω_L^{r · rev_{b-a}(k)}` — matching `lde_from_shifted_coefficients`
    /// bit-for-bit across all blocks at `log_blowup = 4` and `5`. Also checks the
    /// row-0 constant subtraction identity used by shifted-coeff FRI reduction.
    #[test]
    fn shifted_coeffs_block_decomposition_matches_full_lde_lb5() {
        use crate::types::ExtVal3;
        use p3_field::{BasedVectorSpace, PrimeField64};
        use p3_util::reverse_bits_len;

        let mut rng = SmallRng::seed_from_u64(0x51f7_b10c);
        let dft = Radix2DitParallel::<Val>::default();

        for log_blowup in [4usize, 5] {
            for log_height in [1usize, 5, 6] {
                let height = 1usize << log_height;
                let log_lde = log_height + log_blowup;
                let omega = Val::two_adic_generator(log_lde);
                for width in [1usize, 3, 7] {
                    let shifted = RowMajorMatrix::new(
                        (0..height * width).map(|_| rng.random()).collect(),
                        width,
                    );
                    let full = lde_from_shifted_coefficients(&dft, shifted.clone(), log_blowup);
                    for added_bits in 0..=log_blowup {
                        let log_blocks = log_blowup - added_bits;
                        let block_rows = height << added_bits;
                        for block in 0..(1usize << log_blocks) {
                            let relative_shift = if block == 0 {
                                Val::ONE
                            } else {
                                omega.exp_u64(reverse_bits_len(block, log_blocks) as u64)
                            };
                            let mut scaled = shifted.clone();
                            if relative_shift != Val::ONE {
                                scale_rows_by_powers(&mut scaled, relative_shift);
                            }
                            let block_lde = lde_from_shifted_coefficients(&dft, scaled, added_bits);
                            let expected = &full.values
                                [block * block_rows * width..(block + 1) * block_rows * width];
                            assert_eq!(
                                block_lde.values.as_slice(),
                                expected,
                                "lb={log_blowup} h=2^{log_height} w={width} added_bits={added_bits} block={block}"
                            );
                        }
                    }
                }
            }
        }

        // Verify the shifted-coeff FRI `reduce_combined` row-0 constant identity
        // at `log_blowup = 5` over `ExtVal3`.
        let log_blowup = 5usize;
        let height = 32usize;
        let width = 5usize;
        let c0 = RowMajorMatrix::new((0..height * width).map(|_| rng.random()).collect(), width);
        let c1 = RowMajorMatrix::new((0..height * width).map(|_| rng.random()).collect(), width);
        let lde0 = lde_from_shifted_coefficients(&dft, c0.clone(), log_blowup);
        let lde1 = lde_from_shifted_coefficients(&dft, c1.clone(), log_blowup);
        let ext_rand = |rng: &mut SmallRng| {
            ExtVal3::from_basis_coefficients_slice(&[
                rng.random::<Val>(),
                rng.random::<Val>(),
                rng.random::<Val>(),
            ])
            .unwrap()
        };
        let col_weights: Vec<ExtVal3> = (0..width).map(|_| ext_rand(&mut rng)).collect();
        let off0 = ext_rand(&mut rng);
        let off1 = ext_rand(&mut rng);
        let y0 = ext_rand(&mut rng);
        let y1 = ext_rand(&mut rng);

        // Combine shifted coeffs with `y = 0` on all rows, then subtract
        // `off0 * y0 + off1 * y1` from row 0 ONLY.
        let mut combined_values = vec![Val::ZERO; height * 3];
        for r in 0..height {
            let mut g0 = ExtVal3::ZERO;
            let mut g1 = ExtVal3::ZERO;
            for (c, &w) in col_weights.iter().enumerate() {
                g0 += w * c0.values[r * width + c];
                g1 += w * c1.values[r * width + c];
            }
            let mut acc = off0 * g0 + off1 * g1;
            if r == 0 {
                acc -= off0 * y0 + off1 * y1;
            }
            let coeffs = <ExtVal3 as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&acc);
            combined_values[r * 3..r * 3 + 3].copy_from_slice(coeffs);
        }
        let combined_lde = lde_from_shifted_coefficients(
            &dft,
            RowMajorMatrix::new(combined_values, 3),
            log_blowup,
        );
        let lde_height = height << log_blowup;
        for row in 0..lde_height {
            let mut e0 = ExtVal3::ZERO;
            let mut e1 = ExtVal3::ZERO;
            for (c, &w) in col_weights.iter().enumerate() {
                e0 += w * lde0.values[row * width + c];
                e1 += w * lde1.values[row * width + c];
            }
            let expected = off0 * (e0 - y0) + off1 * (e1 - y1);
            let got =
                ExtVal3::from_basis_coefficients_slice(&combined_lde.values[row * 3..row * 3 + 3])
                    .unwrap();
            assert_eq!(
                <ExtVal3 as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&got)
                    .iter()
                    .map(PrimeField64::as_canonical_u64)
                    .collect::<Vec<_>>(),
                <ExtVal3 as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&expected)
                    .iter()
                    .map(PrimeField64::as_canonical_u64)
                    .collect::<Vec<_>>(),
                "shifted-coeff combined FRI reduction mismatch at LDE row {row}"
            );
        }
    }
}

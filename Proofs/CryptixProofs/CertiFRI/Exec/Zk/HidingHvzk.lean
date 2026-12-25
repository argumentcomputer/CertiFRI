import CryptixProofs.CertiFRI.Theory.Zk.QuotientValues
import CryptixProofs.CertiFRI.Theory.Zk.DeepResidue
import CryptixProofs.CertiFRI.Theory.Zk.SliceBlinding
import CryptixProofs.CertiFRI.Theory.Zk.MassLemmas

/-!
# Honest-verifier zero knowledge of the hiding prover, over the base field

This file models what the verifier of the hiding (`v6-zk`) STARK sees of one active circuit,
as the Rust prover produces it, and proves that a simulator which does not know the witness
produces exactly the same distribution, for every challenge outside a small bad set.

## The prover (`realView`)

A circuit has `w` committed base-field columns (main trace and the base coordinates of the
lookup columns), trace height `N`, `S` quotient slices (`S = 2 q_zk`), a constraint
`Q * Den = Num(f, f(g X))` (`numPoly`) with `Den ∈ F[X]` monic, and a basis `basis` of `K` over
`F` (`d = [K : F]`). The prover's randomness is

* `b i ∈ F^N`: the blinding of column `i`, committed as `f_i = t_i + (X ^ N - 1) b_i`
  (`blindBase`; Rust's `interleave_random_rows`);
* `ρ j ∈ (F^N)^(S-1)`: the telescoping masks of the slices of coordinate `j` of the quotient
  (`baseSlice`; Rust's `shifted_quotient_slices_zk`);
* `R ∈ (F^(2N))^W_R`: the randomizer columns.

The view (`View`) is: every column at `ζ`, `g ζ` and the query points `xs`; every blinded
quotient slice coordinate at `ζ` and `xs`; every randomizer column at `ζ` and `xs`; and the
batched FRI polynomial `top = ∑ (DEEP quotients of the columns and slices) + rDeep R`. The
FRI input of the prover is `top` plus the DEEP quotients of the public (preprocessed) columns,
a public polynomial. Every FRI value the verifier reads (sibling values, final polynomial,
query answers) is a deterministic function of that input and the challenges; the layer
commitments and authentication paths depend in addition on fresh salts, independent of the
witness. So the distribution of `View` determines that of the whole algebraic transcript
(`hiding_hvzk_comp`). Columns opened at `ζ` only are covered by weights `wZg = 0` and by
dropping their `g ζ` value (a function of the view). The circuit data `Num` may depend on the
challenges drawn before `ζ` (lookup challenges, `α`) and on the published lookup sums; the
theorem holds for every value of them, so it applies to each transcript prefix, and whatever
`Num` makes public (e.g. a shard residual in batch mode) is not hidden.

## The simulator (`assemble`)

It samples uniformly a `Core`: values for every column at `ζ`, `g ζ` and at the points
`xs ∪ g xs` (`ptSet`), tail slice values, randomizer openings and a vector `u`, and computes:
slice `0` from the quotient relation (at `ζ` through `numPoly` of base polynomials with the
sampled values and an inverse of `Den` modulo the minimal polynomial of `ζ`; at `x` through
`numAt`), and `top` as the residue modulo `M'` of the batched DEEP polynomial of base polynomials
with the sampled values, plus `M' * u`.

## The theorem

`hiding_hvzk`: for an honest witness (`Honest`: degrees, and `Den` divides the constraint
numerator for every blinding), good challenges (`Good`) and every view `y`,
`unifMass (realView C ch t) y = unifMass (assemble ch) y`.
-/

namespace Cryptix.CertiFRI.Zk.Hiding

open Cryptix.CertiFRI.Zk Polynomial Module
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- Public data of one active circuit of the hiding STARK. -/
structure Circuit (F K : Type) [Field F] [Field K] [Algebra F K] (d : ℕ) where
  /-- Trace height. -/
  N : ℕ
  /-- Number of committed, blinded base-field columns. -/
  w : ℕ
  /-- Number of quotient slices. -/
  S : ℕ
  /-- Generator of the trace domain. -/
  g : F
  /-- Denominator of the quotient; in the Rust prover `X ^ N - 1`, the selectors being
  polynomials in the coefficients of `Num`. -/
  Den : F[X]
  /-- The constraint numerator in the current and next values of the columns. -/
  Num : MvPolynomial (Fin w ⊕ Fin w) K[X]
  /-- A basis of `K` over `F`, along which the quotient is committed. -/
  basis : Basis (Fin d) F K

variable {d : ℕ}

/-- The challenges the view depends on: `ζ`, the distinct query points, the batching weights of
the column openings at `ζ` and `g ζ`, of the slice openings, and of the randomizer columns. -/
structure Chal (C : Circuit F K d) (WR m : ℕ) where
  ζ : K
  xs : Fin m → F
  wZ : Fin C.w → K
  wZg : Fin C.w → K
  wS : Fin C.S × Fin d → K
  cR : Fin WR → K

variable {WR m : ℕ}

/-- The prover's randomness: column blindings, slice masks and randomizer columns. -/
abbrev Rand (C : Circuit F K d) (WR : ℕ) : Type :=
  ((Fin C.w → Fin C.N → F) × (Fin d → Fin (C.S - 1) → Fin C.N → F)) ×
    (Fin WR → Fin (2 * C.N) → F)

/-- What the verifier sees of the circuit. -/
abbrev View (C : Circuit F K d) (WR m : ℕ) : Type :=
  (Fin C.w → K × K × (Fin m → F)) × (Fin C.S × Fin d → K × (Fin m → F)) ×
    ((Fin WR → K) × (Fin WR → Fin m → F)) × K[X]

/-- The committed columns. -/
noncomputable def cols (C : Circuit F K d) (t : Fin C.w → F[X]) (b : Fin C.w → Fin C.N → F) :
    Fin C.w → F[X] :=
  fun i => blindBase C.N (t i) (b i)

/-- The quotient of the constraint numerator by `Den`. -/
noncomputable def quot (C : Circuit F K d) (f : Fin C.w → F[X]) : K[X] :=
  numPoly C.g C.Num f /ₘ C.Den.map (algebraMap F K)

/-- The blinded quotient slices, one per slice and coordinate. -/
noncomputable def slices (C : Circuit F K d) (f : Fin C.w → F[X])
    (ρ : Fin d → Fin (C.S - 1) → Fin C.N → F) : Fin C.S × Fin d → F[X] :=
  fun sj => baseSlice C.N C.S (sliceOf C.N C.S (coordPoly C.basis sj.2 (quot C f))) (ρ sj.2) sj.1

/-- The successor `g ζ` of `ζ`. -/
def zg {C : Circuit F K d} (ch : Chal C WR m) : K := algebraMap F K C.g * ch.ζ

/-- The column openings. -/
noncomputable def colView {C : Circuit F K d} (ch : Chal C WR m) (f : Fin C.w → F[X]) :
    Fin C.w → K × K × (Fin m → F) :=
  fun i => (aeval ch.ζ (f i), aeval (zg ch) (f i), fun ℓ => (f i).eval (ch.xs ℓ))

/-- The slice openings. -/
noncomputable def sliceView {C : Circuit F K d} (ch : Chal C WR m)
    (c : Fin C.S × Fin d → F[X]) : Fin C.S × Fin d → K × (Fin m → F) :=
  fun sj => (aeval ch.ζ (c sj), fun ℓ => (c sj).eval (ch.xs ℓ))

/-- The witness part of the batched FRI polynomial. -/
noncomputable def witTop {C : Circuit F K d} (ch : Chal C WR m) (f : Fin C.w → F[X])
    (c : Fin C.S × Fin d → F[X]) : K[X] :=
  deepBatch ch.ζ (zg ch) ch.wZ ch.wZg ch.wS f c

/-- **The view of the honest prover.** -/
noncomputable def realView (C : Circuit F K d) (ch : Chal C WR m) (t : Fin C.w → F[X])
    (r : Rand C WR) : View C WR m :=
  (colView ch (cols C t r.1.1), sliceView ch (slices C (cols C t r.1.1) r.1.2),
    rOpen ch.ζ ch.xs r.2,
    witTop ch (cols C t r.1.1) (slices C (cols C t r.1.1) r.1.2) + rDeep ch.ζ ch.cR r.2)

/-! ## The simulator -/

/-- The base points at which the simulator samples column values: the query points and their
successors. -/
noncomputable def ptSet [DecidableEq F] {C : Circuit F K d} (ch : Chal C WR m) : Finset F :=
  Finset.univ.image ch.xs ∪ Finset.univ.image (fun ℓ => C.g * ch.xs ℓ)

theorem mem_ptSet_x [DecidableEq F] {C : Circuit F K d} (ch : Chal C WR m) (ℓ : Fin m) :
    ch.xs ℓ ∈ ptSet ch :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))

theorem mem_ptSet_gx [DecidableEq F] {C : Circuit F K d} (ch : Chal C WR m) (ℓ : Fin m) :
    C.g * ch.xs ℓ ∈ ptSet ch :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem (fun ℓ => C.g * ch.xs ℓ) (Finset.mem_univ ℓ))

/-- The simulator's uniform sample. -/
abbrev Core [DecidableEq F] (C : Circuit F K d) (ch : Chal C WR m) : Type :=
  (Fin C.w → K × K × ({x // x ∈ ptSet ch} → F)) × (Fin d → Fin (C.S - 1) → K × (Fin m → F)) ×
    ((Fin WR → K) × (Fin WR → Fin m → F)) × (Fin (2 * C.N - (finrank F K + m)) → K)

/-- The core sample space is finite. -/
noncomputable instance instFintypeCore [DecidableEq F] [Fintype F] [Fintype K]
    (C : Circuit F K d) (ch : Chal C WR m) : Fintype (Core C ch) := by
  unfold Core
  infer_instance

/-- A base polynomial of degree `< N` with given values at `ζ`, `g ζ` and the query points. -/
noncomputable def lift2 [Fintype F] {C : Circuit F K d} (ch : Chal C WR m)
    (v : K × K × (Fin m → F)) : F[X] :=
  polyOfFin (Function.invFun (evalLin F ![ch.ζ, zg ch] ch.xs C.N) (![v.1, v.2.1], v.2.2))

/-- A base polynomial of degree `< N` with given values at `ζ` and the query points. -/
noncomputable def lift1 [Fintype F] {C : Circuit F K d} (ch : Chal C WR m)
    (v : K × (Fin m → F)) : F[X] :=
  polyOfFin (Function.invFun (evalLin F ![ch.ζ] ch.xs C.N) (![v.1], v.2))

/-- The column openings of a core sample. -/
def coreCols [DecidableEq F] {C : Circuit F K d} (ch : Chal C WR m) (core : Core C ch) :
    Fin C.w → K × K × (Fin m → F) :=
  fun i => ((core.1 i).1, (core.1 i).2.1, fun ℓ => (core.1 i).2.2 ⟨ch.xs ℓ, mem_ptSet_x ch ℓ⟩)

/-- The slice openings of a core sample: slice `0` from the quotient relation. -/
noncomputable def coreSlices [DecidableEq F] [Fintype F] {C : Circuit F K d} (ch : Chal C WR m)
    (core : Core C ch) : Fin C.S × Fin d → K × (Fin m → F) :=
  fun sj =>
    if h : sj.1.val = 0 then
      (aeval ch.ζ (coordPoly C.basis sj.2
          (numPoly C.g C.Num (fun i => lift2 ch (coreCols ch core i)) *
            (denInv ch.ζ C.Den).map (algebraMap F K))) -
        ∑ s : Fin (C.S - 1), ch.ζ ^ ((s.val + 1) * C.N) * (core.2.1 sj.2 s).1,
       fun ℓ => C.basis.repr (numAt C.Num (ch.xs ℓ) (fun i => (coreCols ch core i).2.2 ℓ)
            (fun i => (core.1 i).2.2 ⟨C.g * ch.xs ℓ, mem_ptSet_gx ch ℓ⟩) *
            (algebraMap F K (C.Den.eval (ch.xs ℓ)))⁻¹) sj.2 -
          ∑ s : Fin (C.S - 1), ch.xs ℓ ^ ((s.val + 1) * C.N) * (core.2.1 sj.2 s).2 ℓ)
    else core.2.1 sj.2 ⟨sj.1.val - 1, by omega⟩

/-- **The simulator.** It reads only the public circuit, the challenges and its uniform core
sample. -/
noncomputable def assemble [DecidableEq F] [Fintype F] {C : Circuit F K d} (ch : Chal C WR m)
    (core : Core C ch) : View C WR m :=
  (coreCols ch core, coreSlices ch core, core.2.2.1,
    (witTop ch (fun i => lift2 ch (coreCols ch core i))
        (fun sj => lift1 ch (coreSlices ch core sj)) +
        maskShift ch.ζ ch.xs ch.cR core.2.2.1) %ₘ maskQuot ch.ζ ch.xs +
      maskQuot ch.ζ ch.xs * polyOfFin core.2.2.2)

/-! ## Hypotheses -/

/-- The honest witness: trace columns of degree `< N` whose constraint numerator is divisible by
`Den` for every blinding, with a quotient of degree `< S * N`. -/
structure Honest (C : Circuit F K d) (t : Fin C.w → F[X]) : Prop where
  tdeg : ∀ i, (t i).natDegree < C.N
  dvd : ∀ b, C.Den.map (algebraMap F K) ∣ numPoly C.g C.Num (cols C t b)
  qdeg : ∀ b, (quot C (cols C t b)).degree < ((C.S * C.N : ℕ) : WithBot ℕ)

/-- Conditions on the public circuit. -/
structure ShapeOk (C : Circuit F K d) : Prop where
  prime : (finrank F K).Prime
  denMonic : C.Den.Monic
  S_pos : 1 ≤ C.S
  N_pos : 0 < C.N
  g_ne : C.g ≠ 0
  g_pow : ∀ k, 1 ≤ k → k ≤ finrank F K → C.g ^ k ≠ 1
  g_N : C.g ^ C.N = 1

/-- Good challenges: `ζ` outside `F` and off the trace domain, distinct query points off the
trace domain and off the roots of `Den`, `Den(ζ) ≠ 0`, randomizer weights spanning `K`, and
the counts. -/
structure Good [DecidableEq F] (C : Circuit F K d) (ch : Chal C WR m) : Prop where
  ζ_out : ch.ζ ∉ (algebraMap F K).range
  ζ_N : ch.ζ ^ C.N ≠ 1
  xs_inj : Function.Injective ch.xs
  xs_N : ∀ ℓ, ch.xs ℓ ^ C.N ≠ 1
  den_ζ : aeval ch.ζ C.Den ≠ 0
  den_x : ∀ ℓ, C.Den.eval (ch.xs ℓ) ≠ 0
  span : Submodule.span F (Set.range ch.cR) = ⊤
  count : 2 * finrank F K + (ptSet ch).card ≤ C.N

/-! ## Auxiliary facts -/

section Proofs

variable {C : Circuit F K d} {ch : Chal C WR m}

theorem ShapeOk.two_le (hC : ShapeOk C) : 2 ≤ finrank F K := hC.prime.two_le

theorem Good.ζ_ne_zero [DecidableEq F] (hG : Good C ch) : ch.ζ ≠ 0 :=
  fun h => hG.ζ_out ⟨0, by simp [h]⟩

theorem Good.natDegree_minpoly [DecidableEq F] [Fintype K] (hC : ShapeOk C) (hG : Good C ch) :
    (minpoly F ch.ζ).natDegree = finrank F K :=
  natDegree_minpoly_of_prime hC.prime hG.ζ_out

theorem Good.pair_natDegree [DecidableEq F] [Fintype K] (hC : ShapeOk C) (hG : Good C ch) :
    ∀ i, (minpoly F (![ch.ζ, zg ch] i)).natDegree = finrank F K := by
  intro i
  fin_cases i
  · exact natDegree_minpoly_of_prime hC.prime hG.ζ_out
  · exact natDegree_minpoly_of_prime hC.prime (mul_not_mem_range hC.g_ne hG.ζ_out)

theorem Good.pair_ne [DecidableEq F] [Fintype K] (hC : ShapeOk C) (hG : Good C ch) :
    ∀ i i', i ≠ i' → minpoly F (![ch.ζ, zg ch] i) ≠ minpoly F (![ch.ζ, zg ch] i') := by
  intro i i' hii'
  fin_cases i <;> fin_cases i'
  · exact absurd rfl hii'
  · exact minpoly_mul_ne hG.ζ_ne_zero hC.g_ne hC.g_pow
  · exact (minpoly_mul_ne hG.ζ_ne_zero hC.g_ne hC.g_pow).symm
  · exact absurd rfl hii'

theorem Good.m_le_card [DecidableEq F] (hG : Good C ch) : m ≤ (ptSet ch).card := by
  calc m = (Finset.univ.image ch.xs).card := by
        rw [Finset.card_image_of_injective _ hG.xs_inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ (ptSet ch).card := Finset.card_le_card Finset.subset_union_left

theorem Good.surj2 [DecidableEq F] [Fintype F] [Fintype K] (hC : ShapeOk C) (hG : Good C ch) :
    Function.Surjective (evalLin F ![ch.ζ, zg ch] ch.xs C.N) :=
  evalLin_surjective hC.two_le (hG.pair_natDegree hC) (hG.pair_ne hC) hG.xs_inj
    (by have := hG.count; have := hG.m_le_card; omega)

theorem Good.surj1 [DecidableEq F] [Fintype F] [Fintype K] (hC : ShapeOk C) (hG : Good C ch) :
    Function.Surjective (evalLin F ![ch.ζ] ch.xs C.N) :=
  evalLin_surjective hC.two_le (fun i => by fin_cases i; exact hG.natDegree_minpoly hC)
    (fun i i' h => absurd (Subsingleton.elim i i') h) hG.xs_inj
    (by have := hG.count; have := hG.m_le_card; omega)

theorem lift2_spec [Fintype F] (hsurj : Function.Surjective (evalLin F ![ch.ζ, zg ch] ch.xs C.N))
    (v : K × K × (Fin m → F)) :
    aeval ch.ζ (lift2 ch v) = v.1 ∧ aeval (zg ch) (lift2 ch v) = v.2.1 ∧
      ∀ ℓ, (lift2 ch v).eval (ch.xs ℓ) = v.2.2 ℓ := by
  have h := Function.invFun_eq (hsurj (![v.1, v.2.1], v.2.2))
  rw [evalLin_apply] at h
  have h1 := congrFun (congrArg Prod.fst h) 0
  have h2 := congrFun (congrArg Prod.fst h) 1
  have h3 := congrArg Prod.snd h
  refine ⟨?_, ?_, fun ℓ => ?_⟩
  · simpa [lift2] using h1
  · simpa [lift2] using h2
  · simpa [lift2] using congrFun h3 ℓ

theorem lift1_spec [Fintype F] (hsurj : Function.Surjective (evalLin F ![ch.ζ] ch.xs C.N))
    (v : K × (Fin m → F)) :
    aeval ch.ζ (lift1 ch v) = v.1 ∧ ∀ ℓ, (lift1 ch v).eval (ch.xs ℓ) = v.2 ℓ := by
  have h := Function.invFun_eq (hsurj (![v.1], v.2))
  rw [evalLin_apply] at h
  have h1 := congrFun (congrArg Prod.fst h) 0
  have h3 := congrArg Prod.snd h
  refine ⟨?_, fun ℓ => ?_⟩
  · simpa [lift1] using h1
  · simpa [lift1] using congrFun h3 ℓ

/-! ### Degrees -/

theorem natDegree_lt_of_degree_lt' {p : F[X]} {n : ℕ} (hn : 0 < n) (h : p.degree < n) :
    p.natDegree < n := by
  by_cases hp : p = 0
  · simp [hp, hn]
  · exact (natDegree_lt_iff_degree_lt hp).mpr h

theorem natDegree_blindBase_lt {N : ℕ} (hN : 0 < N) {t : F[X]} (ht : t.natDegree < N)
    (r : Fin N → F) : (blindBase N t r).natDegree < 2 * N := by
  have hr : (polyOfFin r).natDegree < N := natDegree_polyOfFin_lt hN r
  have hZ : ((X : F[X]) ^ N - 1).natDegree ≤ N :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le N) (by simp))
  have hmul : ((X ^ N - 1) * polyOfFin r).natDegree < 2 * N :=
    lt_of_le_of_lt natDegree_mul_le (by omega)
  exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by omega) hmul)

theorem natDegree_baseMask_lt {N S : ℕ} (hN : 0 < N) (ρ : Fin (S - 1) → Fin N → F) (i : ℕ) :
    (baseMask N S ρ i).natDegree < N := by
  unfold baseMask
  split_ifs
  · exact natDegree_polyOfFin_lt hN _
  · simpa using hN

theorem natDegree_baseSlice_lt {N S : ℕ} (hN : 0 < N) (c : Fin S → F[X])
    (hc : ∀ s, (c s).degree < N) (ρ : Fin (S - 1) → Fin N → F) (s : Fin S) :
    (baseSlice N S c ρ s).natDegree < 2 * N := by
  unfold baseSlice
  have h1 : (c s).natDegree < N := natDegree_lt_of_degree_lt' hN (hc s)
  have h2 : (if s.val = 0 then (0 : F[X]) else baseMask N S ρ (s.val - 1)).natDegree < N := by
    split_ifs
    · simpa using hN
    · exact natDegree_baseMask_lt hN ρ _
  have h3 : (X ^ N * baseMask N S ρ s.val).natDegree < 2 * N :=
    lt_of_le_of_lt natDegree_mul_le
      (by have := natDegree_baseMask_lt hN ρ s.val (S := S); simp only [natDegree_X_pow]; omega)
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ h3)
  exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (by omega) (by omega))

theorem natDegree_deepQuot_le (f : F[X]) (z : K) :
    (deepQuot f z).natDegree ≤ f.natDegree - 1 := by
  rw [deepQuot, natDegree_divByMonic _ (monic_X_sub_C z), natDegree_X_sub_C]
  have : (f.map (algebraMap F K) - C (aeval z f)).natDegree ≤ f.natDegree :=
    (natDegree_sub_le _ _).trans (max_le natDegree_map_le (by simp))
  omega

theorem natDegree_deepBatch_le {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ} (ζ z₂ : K)
    (w₁ w₂ : ι → K) (μ : κ → K) (f : ι → F[X]) (c : κ → F[X])
    (hf : ∀ i, (f i).natDegree < n) (hc : ∀ k, (c k).natDegree < n) :
    (deepBatch ζ z₂ w₁ w₂ μ f c).natDegree ≤ n - 2 := by
  have hq : ∀ (p : F[X]) (z : K) (a : K), p.natDegree < n →
      (C a * deepQuot p z).natDegree ≤ n - 2 := by
    intro p z a hp
    exact (natDegree_C_mul_le _ _).trans ((natDegree_deepQuot_le p z).trans (by omega))
  unfold deepBatch
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_add_le _ _).trans (max_le (hq _ _ _ (hf i)) (hq _ _ _ (hf i)))
  · exact natDegree_sum_le_of_forall_le _ _ fun k _ => hq _ _ _ (hc k)

theorem degree_coordPoly_lt {ι : Type*} [Fintype ι] (e : Basis ι F K) (j : ι) {P : K[X]} {n : ℕ}
    (hP : P.degree < n) : (coordPoly e j P).degree < n := by
  rw [degree_lt_iff_coeff_zero] at hP ⊢
  intro k hk
  rw [coeff_coordPoly, hP k hk, map_zero, Finsupp.zero_apply]

end Proofs

/-! ## The hybrid and the proof -/

section Main

variable [DecidableEq F] [Fintype F] [Fintype K] {C : Circuit F K d} {ch : Chal C WR m}
  {t : Fin C.w → F[X]}

/-- The randomness of the hybrid: the randomizer columns are replaced by their openings and a
uniform vector. -/
abbrev HRand (C : Circuit F K d) (WR m : ℕ) : Type :=
  ((Fin C.w → Fin C.N → F) × (Fin d → Fin (C.S - 1) → Fin C.N → F)) ×
    (((Fin WR → K) × (Fin WR → Fin m → F)) × (Fin (2 * C.N - (finrank F K + m)) → K))

/-- The hybrid view: the honest prover with the batched FRI polynomial resampled from its
residue modulo `M'`. -/
noncomputable def hybView (C : Circuit F K d) (ch : Chal C WR m) (t : Fin C.w → F[X])
    (p : HRand C WR m) : View C WR m :=
  (colView ch (cols C t p.1.1), sliceView ch (slices C (cols C t p.1.1) p.1.2), p.2.1,
    (witTop ch (cols C t p.1.1) (slices C (cols C t p.1.1) p.1.2) +
        maskShift ch.ζ ch.xs ch.cR p.2.1) %ₘ maskQuot ch.ζ ch.xs +
      maskQuot ch.ζ ch.xs * polyOfFin p.2.2)

omit [DecidableEq F] [Fintype F] [Fintype K] in
theorem natDegree_witTop_lt (hC : ShapeOk C) (hon : Honest C t) (b : Fin C.w → Fin C.N → F)
    (ρ : Fin d → Fin (C.S - 1) → Fin C.N → F) :
    (witTop ch (cols C t b) (slices C (cols C t b) ρ)).natDegree < 2 * C.N - 1 := by
  have h := natDegree_deepBatch_le (n := 2 * C.N) ch.ζ (zg ch) ch.wZ ch.wZg ch.wS
    (cols C t b) (slices C (cols C t b) ρ)
    (fun i => natDegree_blindBase_lt hC.N_pos (hon.tdeg i) (b i))
    (fun sj => natDegree_baseSlice_lt hC.N_pos _ (fun s => degree_sliceOf_lt _ _ _ _) _ _)
  have := hC.N_pos
  unfold witTop
  omega

theorem real_eq_hyb (hC : ShapeOk C) (hG : Good C ch) (hon : Honest C t) (y : View C WR m) :
    unifMass (realView C ch t) y = unifMass (hybView C ch t) y := by
  let Φ : ((Fin C.w → Fin C.N → F) × (Fin d → Fin (C.S - 1) → Fin C.N → F)) →
      ((Fin WR → K) × (Fin WR → Fin m → F)) × K[X] → View C WR m := fun bρ oP =>
    (colView ch (cols C t bρ.1), sliceView ch (slices C (cols C t bρ.1) bρ.2), oP.1, oP.2)
  let H : ((Fin C.w → Fin C.N → F) × (Fin d → Fin (C.S - 1) → Fin C.N → F)) →
      (Fin WR → Fin (2 * C.N) → F) → View C WR m := fun bρ R =>
    Φ bρ (rOpen ch.ζ ch.xs R,
      witTop ch (cols C t bρ.1) (slices C (cols C t bρ.1) bρ.2) + rDeep ch.ζ ch.cR R)
  let H' : ((Fin C.w → Fin C.N → F) × (Fin d → Fin (C.S - 1) → Fin C.N → F)) →
      (((Fin WR → K) × (Fin WR → Fin m → F)) × (Fin (2 * C.N - (finrank F K + m)) → K)) →
      View C WR m := fun bρ ou =>
    Φ bρ (ou.1, (witTop ch (cols C t bρ.1) (slices C (cols C t bρ.1) bρ.2) +
        maskShift ch.ζ ch.xs ch.cR ou.1) %ₘ maskQuot ch.ζ ch.xs +
      maskQuot ch.ζ ch.xs * polyOfFin ou.2)
  have e1 : realView C ch t = fun p => H p.1 p.2 := rfl
  have e2 : hybView C ch t = fun p => H' p.1 p.2 := rfl
  rw [e1, e2]
  have hD : finrank F K + m + 1 ≤ 2 * C.N := by
    have := hG.count; have := hG.m_le_card; have := hC.N_pos; omega
  refine unifMass_prod_congr H H' (fun bρ z => ?_) y
  have key := fun z' => randomizer_mask_simulation (D := 2 * C.N) (c := ch.cR) hC.two_le
    (hG.natDegree_minpoly hC) hG.xs_inj hG.span hD
    (witTop ch (cols C t bρ.1) (slices C (cols C t bρ.1) bρ.2))
    (natDegree_witTop_lt hC hon bρ.1 bρ.2) z'
  exact unifMass_comp_eq_of_eq' key (Φ bρ) z

/-- The core sample the hybrid determines. -/
noncomputable def coreHyb (C : Circuit F K d) (ch : Chal C WR m) (t : Fin C.w → F[X])
    (p : HRand C WR m) : Core C ch :=
  (fun i => (aeval ch.ζ (cols C t p.1.1 i), aeval (zg ch) (cols C t p.1.1 i),
      fun x => (cols C t p.1.1 i).eval x.1),
    fun j s => sliceView ch (slices C (cols C t p.1.1) p.1.2)
      (⟨s.val + 1, by have := s.isLt; omega⟩, j),
    p.2.1, p.2.2)

omit [DecidableEq F] [Fintype F] [Fintype K] in
theorem quot_mul_den (hC : ShapeOk C) (hon : Honest C t) (b : Fin C.w → Fin C.N → F) :
    quot C (cols C t b) * C.Den.map (algebraMap F K) = numPoly C.g C.Num (cols C t b) := by
  obtain ⟨c, hc⟩ := hon.dvd b
  have hmon := hC.denMonic.map (algebraMap F K)
  unfold quot
  rw [hc, mul_divByMonic_cancel_left _ hmon, mul_comm]

theorem coreSlices_coreHyb (hC : ShapeOk C) (hG : Good C ch) (hon : Honest C t)
    (p : HRand C WR m) :
    coreSlices ch (coreHyb C ch t p) = sliceView ch (slices C (cols C t p.1.1) p.1.2) := by
  funext sj
  obtain ⟨s, j⟩ := sj
  have hQ := quot_mul_den hC hon p.1.1
  have hsum := sum_sliceOf_eq C.N C.S
    (degree_coordPoly_lt C.basis j (hon.qdeg p.1.1))
  have hl := lift2_spec (hG.surj2 hC)
  by_cases h : s.val = 0
  · have hs : s = ⟨0, hC.S_pos⟩ := Fin.ext h
    subst hs
    have hc : coreSlices ch (coreHyb C ch t p) (⟨0, hC.S_pos⟩, j) =
        (aeval ch.ζ (coordPoly C.basis j
            (numPoly C.g C.Num (fun i => lift2 ch (colView ch (cols C t p.1.1) i)) *
              (denInv ch.ζ C.Den).map (algebraMap F K))) -
          ∑ s : Fin (C.S - 1), ch.ζ ^ ((s.val + 1) * C.N) *
            aeval ch.ζ (slices C (cols C t p.1.1) p.1.2 (⟨s.val + 1, by omega⟩, j)),
         fun ℓ => C.basis.repr (numAt C.Num (ch.xs ℓ)
              (fun i => (cols C t p.1.1 i).eval (ch.xs ℓ))
              (fun i => (cols C t p.1.1 i).eval (C.g * ch.xs ℓ)) *
              (algebraMap F K (C.Den.eval (ch.xs ℓ)))⁻¹) j -
            ∑ s : Fin (C.S - 1), ch.xs ℓ ^ ((s.val + 1) * C.N) *
              (slices C (cols C t p.1.1) p.1.2 (⟨s.val + 1, by omega⟩, j)).eval (ch.xs ℓ)) := by
      unfold coreSlices
      rw [dite_eq_left (show (⟨0, hC.S_pos⟩ : Fin C.S).val = 0 from rfl)]
      rfl
    rw [hc]
    refine Prod.ext ?_ (funext fun ℓ => ?_)
    · change _ = aeval ch.ζ (baseSlice C.N C.S
        (sliceOf C.N C.S (coordPoly C.basis j (quot C (cols C t p.1.1)))) (p.1.2 j) ⟨0, _⟩)
      rw [aeval_baseSlice_zero C.N C.S hC.S_pos]
      have hA : aeval ch.ζ (coordPoly C.basis j
            (numPoly C.g C.Num (fun i => lift2 ch (colView ch (cols C t p.1.1) i)) *
              (denInv ch.ζ C.Den).map (algebraMap F K))) =
          ∑ s : Fin C.S, ch.ζ ^ (s.val * C.N) *
            aeval ch.ζ (sliceOf C.N C.S (coordPoly C.basis j (quot C (cols C t p.1.1))) s) := by
        refine (aeval_coordPoly_quot_eq C.basis hQ hG.den_ζ
          (fun i => (hl (colView ch (cols C t p.1.1) i)).1.symm)
          (fun i => (hl (colView ch (cols C t p.1.1) i)).2.1.symm) j).symm.trans ?_
        conv_lhs => rw [← hsum]
        simp only [map_sum, map_mul, map_pow, aeval_X]
      rw [hA]
      rfl
    · dsimp only
      change _ = (baseSlice C.N C.S
        (sliceOf C.N C.S (coordPoly C.basis j (quot C (cols C t p.1.1)))) (p.1.2 j)
          ⟨0, _⟩).eval (ch.xs ℓ)
      rw [eval_baseSlice_zero C.N C.S hC.S_pos]
      have hA : C.basis.repr (numAt C.Num (ch.xs ℓ)
              (fun i => (cols C t p.1.1 i).eval (ch.xs ℓ))
              (fun i => (cols C t p.1.1 i).eval (C.g * ch.xs ℓ)) *
              (algebraMap F K (C.Den.eval (ch.xs ℓ)))⁻¹) j =
          ∑ s : Fin C.S, ch.xs ℓ ^ (s.val * C.N) *
            (sliceOf C.N C.S (coordPoly C.basis j (quot C (cols C t p.1.1))) s).eval
              (ch.xs ℓ) := by
        refine (eval_coordPoly_quot C.basis C.g C.Num (cols C t p.1.1) hQ (hG.den_x ℓ)
          j).symm.trans ?_
        conv_lhs => rw [← hsum]
        simp only [eval_finsetSum, eval_mul, eval_pow, eval_X]
      rw [hA]
      rfl
  · have hlt : s.val - 1 < C.S - 1 := by have := s.isLt; omega
    have hc : coreSlices ch (coreHyb C ch t p) (s, j) =
        sliceView ch (slices C (cols C t p.1.1) p.1.2) (⟨s.val - 1 + 1, by omega⟩, j) := by
      unfold coreSlices
      rw [dite_eq_right (show ¬ (s, j).1.val = 0 from h)]
      rfl
    rw [hc]
    have hs : (⟨s.val - 1 + 1, by omega⟩ : Fin C.S) = s := Fin.ext (by
      show s.val - 1 + 1 = s.val
      omega)
    rw [hs]

omit [Fintype F] [Fintype K] in
theorem coreCols_coreHyb (p : HRand C WR m) :
    coreCols ch (coreHyb C ch t p) = colView ch (cols C t p.1.1) := rfl

/-- **Step 2.** The hybrid view is the simulator applied to the core sample it determines. -/
theorem hyb_eq_assemble (hC : ShapeOk C) (hG : Good C ch) (hon : Honest C t) :
    hybView C ch t = assemble ch ∘ coreHyb C ch t := by
  funext p
  have hS := coreSlices_coreHyb hC hG hon p
  have hl2 := lift2_spec (hG.surj2 hC)
  have hl1 := lift1_spec (hG.surj1 hC)
  have key : (witTop ch (cols C t p.1.1) (slices C (cols C t p.1.1) p.1.2) +
        maskShift ch.ζ ch.xs ch.cR p.2.1) %ₘ maskQuot ch.ζ ch.xs =
      (witTop ch (fun i => lift2 ch (colView ch (cols C t p.1.1) i))
          (fun sj => lift1 ch (sliceView ch (slices C (cols C t p.1.1) p.1.2) sj)) +
        maskShift ch.ζ ch.xs ch.cR p.2.1) %ₘ maskQuot ch.ζ ch.xs := by
    apply modByMonic_eq_of_dvd_sub (maskQuot_monic _ _)
    rw [add_sub_add_right_eq_sub]
    exact maskQuot_dvd_deepBatch_sub hC.two_le (hG.natDegree_minpoly hC) hG.xs_inj
      (eval_maskQuot_ne_zero (aeval_mul_minpoly_ne_zero hG.ζ_ne_zero hC.g_ne hC.g_pow)
        (mul_not_mem_range hC.g_ne hG.ζ_out)) _ _ _
      (fun i => (hl2 (colView ch (cols C t p.1.1) i)).1.symm)
      (fun i => (hl2 (colView ch (cols C t p.1.1) i)).2.1.symm)
      (fun i ℓ => ((hl2 (colView ch (cols C t p.1.1) i)).2.2 ℓ).symm)
      (fun sj => (hl1 (sliceView ch (slices C (cols C t p.1.1) p.1.2) sj)).1.symm)
      (fun sj ℓ => ((hl1 (sliceView ch (slices C (cols C t p.1.1) p.1.2) sj)).2 ℓ).symm)
  have hA : assemble ch (coreHyb C ch t p) =
      (coreCols ch (coreHyb C ch t p), coreSlices ch (coreHyb C ch t p), p.2.1,
        (witTop ch (fun i => lift2 ch (coreCols ch (coreHyb C ch t p) i))
            (fun sj => lift1 ch (coreSlices ch (coreHyb C ch t p) sj)) +
          maskShift ch.ζ ch.xs ch.cR p.2.1) %ₘ maskQuot ch.ζ ch.xs +
        maskQuot ch.ζ ch.xs * polyOfFin p.2.2) := rfl
  rw [Function.comp_apply, hA, hS, coreCols_coreHyb, ← key]
  rfl

omit [Fintype F] [Fintype K] in
theorem pow_ne_one_of_mem_ptSet (hC : ShapeOk C) (hG : Good C ch) :
    ∀ x ∈ ptSet ch, x ^ C.N ≠ 1 := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp h
    exact hG.xs_N ℓ
  · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp h
    rw [mul_pow, hC.g_N, one_mul]
    exact hG.xs_N ℓ

/-- The values of a blinded column at `ζ`, `g ζ` and the points of `ptSet` are uniform. -/
theorem tvCol_uniform (hC : ShapeOk C) (hG : Good C ch) (t₀ : F[X]) :
    IsUniformPushforward (fun r : Fin C.N → F =>
      ((aeval ch.ζ (blindBase C.N t₀ r), aeval (zg ch) (blindBase C.N t₀ r),
        fun x : {x // x ∈ ptSet ch} => (blindBase C.N t₀ r).eval x.1) :
        K × K × ({x // x ∈ ptSet ch} → F))) := by
  let enum : Fin (ptSet ch).card → F := fun k => ((ptSet ch).equivFin.symm k).1
  have henum : Function.Injective enum :=
    Subtype.val_injective.comp (ptSet ch).equivFin.symm.injective
  have h := blind_eval_zeta_succ_uniform t₀ (xs := enum) hC.prime hG.ζ_out hC.g_ne
    hC.g_pow henum hG.count hG.ζ_N hC.g_N
    (fun k => pow_ne_one_of_mem_ptSet hC hG _ ((ptSet ch).equivFin.symm k).2)
  let E : (Fin 2 → K) × (Fin (ptSet ch).card → F) ≃ K × K × ({x // x ∈ ptSet ch} → F) :=
    ((finTwoArrowEquiv K).prodCongr
      (Equiv.arrowCongr (ptSet ch).equivFin.symm (Equiv.refl F))).trans
      (Equiv.prodAssoc K K _)
  have h' := isUniformPushforward_comp_equiv h E
  convert h' using 1
  funext r
  refine Prod.ext rfl (Prod.ext rfl (funext fun x => ?_))
  change _ = (blindBase C.N t₀ r).eval ((ptSet ch).equivFin.symm ((ptSet ch).equivFin x)).1
  rw [Equiv.symm_apply_apply]

/-- The tail slice values are uniform for every column blinding. -/
theorem tails_uniform (hC : ShapeOk C) (hG : Good C ch) (b : Fin C.w → Fin C.N → F) :
    IsUniformPushforward (fun ρ : Fin d → Fin (C.S - 1) → Fin C.N → F =>
      fun j : Fin d => fun s : Fin (C.S - 1) =>
        sliceView ch (slices C (cols C t b) ρ) (⟨s.val + 1, by have := s.isLt; omega⟩, j)) := by
  classical
  have hev : Function.Surjective (fun r : Fin C.N → F =>
      (aeval ch.ζ (polyOfFin r), fun ℓ => (polyOfFin r).eval (ch.xs ℓ))) := by
    intro y
    obtain ⟨r, hr⟩ := hG.surj1 hC (![y.1], y.2)
    refine ⟨r, ?_⟩
    rw [evalLin_apply] at hr
    refine Prod.ext ?_ (funext fun ℓ => ?_)
    · simpa using congrFun (congrArg Prod.fst hr) 0
    · simpa using congrFun (congrArg Prod.snd hr) ℓ
  exact baseSlice_tail_uniform_pi hev
    (fun j => sliceOf C.N C.S (coordPoly C.basis j (quot C (cols C t b))))

/-- **Step 3.** The core sample the hybrid determines is uniform. -/
theorem coreHyb_uniform (hC : ShapeOk C) (hG : Good C ch) :
    IsUniformPushforward (coreHyb C ch t) := by
  have htv : IsUniformPushforward (fun b : Fin C.w → Fin C.N → F => fun i =>
      ((aeval ch.ζ (blindBase C.N (t i) (b i)), aeval (zg ch) (blindBase C.N (t i) (b i)),
        fun x : {x // x ∈ ptSet ch} => (blindBase C.N (t i) (b i)).eval x.1) :
        K × K × ({x // x ∈ ptSet ch} → F))) :=
    isUniformPushforward_pi _ fun i => tvCol_uniform hC hG (t i)
  have h1 := isUniformPushforward_fiberwise _ _ htv (tails_uniform (t := t) hC hG)
  have h2 := isUniformPushforward_prod _ _ h1 (isUniformPushforward_id (α :=
    ((Fin WR → K) × (Fin WR → Fin m → F)) × (Fin (2 * C.N - (finrank F K + m)) → K)))
  exact isUniformPushforward_comp_equiv h2 (Equiv.prodAssoc _ _ _)

/-- **Honest-verifier zero knowledge of one hiding circuit.** For an honest witness, a
well-formed circuit and good challenges, the honest view and the simulator's view have the same
distribution. -/
theorem hiding_hvzk (hC : ShapeOk C) (hG : Good C ch) (hon : Honest C t) (y : View C WR m) :
    unifMass (realView C ch t) y = unifMass (assemble ch) y := by
  have : Nonempty (Core C ch) :=
    ⟨(fun _ => (0, 0, fun _ => 0), fun _ _ => (0, fun _ => 0), (fun _ => 0, fun _ _ => 0),
      fun _ => 0)⟩
  rw [real_eq_hyb hC hG hon y, hyb_eq_assemble hC hG hon]
  exact unifMass_comp_eq_of_eq' (F₂ := (id : Core C ch → Core C ch))
    (fun z => unifMass_eq_of_isUniformPushforward (coreHyb_uniform hC hG)
      isUniformPushforward_id z) (assemble ch) y

/-- Every function of the view (in particular the whole FRI transcript, which is a function of
the batched polynomial and the challenges) has the same distribution under the prover and the
simulator. -/
theorem hiding_hvzk_comp {β : Type*} (hC : ShapeOk C) (hG : Good C ch) (hon : Honest C t)
    (Φ : View C WR m → β) (z : β) :
    unifMass (Φ ∘ realView C ch t) z = unifMass (Φ ∘ assemble ch) z :=
  unifMass_comp_eq_of_eq' (hiding_hvzk hC hG hon) Φ z

end Main

end Cryptix.CertiFRI.Zk.Hiding

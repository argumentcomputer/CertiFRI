import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzk

/-!
# Honest-verifier zero knowledge of the hiding prover, several circuits and the boundary mask

This file extends `HidingHvzk.lean` from one active circuit to `n` active circuits of the same
trace height `N` proved in one batch, together with the boundary mask of the lookup argument.

## The prover (`realView`)

Circuit `c : Fin n` has `w` committed base-field columns, `S` quotient slices, a monic
denominator `Den c ∈ F[X]` and a constraint numerator `Num c A`. Besides the current and next
values of its own columns, the numerator reads the *current* values of the `P * d` boundary mask
columns `U (p, j)` (`numPolyM`), and its coefficients may depend on the published accumulators
`A : Fin P → K`. (With `n` circuits Rust publishes `P = n - 1` intermediate accumulators.)

The prover's randomness is

* `b c i ∈ F^N`: the blinding of column `i` of circuit `c` (`blindBase`);
* `u p j ∈ F^(2N)`: the coefficients of the mask column `U (p, j) = polyOfFin (u p j)`, a
  polynomial of degree `< 2N` whose values on the doubled trace domain are uniform;
* `ρ c j ∈ (F^N)^(S-1)`: the telescoping slice masks of coordinate `j` of the quotient of `c`;
* `R ∈ (F^(2N))^W_R`: the randomizer columns.

The witness is the trace `t` and the unmasked accumulators `A₀ : Fin P → K`; the published
accumulators are `A p = A₀ p + μ p` with `μ p = ∑ j, U (p, j)(1) • e j` (`accs`), `e` the
basis of `K` over `F`, i.e. the mask coordinates sit in row `0` of the trace domain.

The view (`MView`) is: every column at `ζ`, `g ζ` and the query points `xs`; every slice
coordinate at `ζ` and `xs`; every mask column at `ζ` and `xs`; the published accumulators; the
randomizer openings; and the batched FRI polynomial
`top = ∑_c DEEP(columns and slices of c) + DEEP(mask columns at ζ) + rDeep R`. All circuits'
columns form one `deepBatch` over `Fin n × Fin w`, and slices and masks (opened at `ζ` only)
one batch over `(Fin n × (Fin S × Fin d)) ⊕ (Fin P × Fin d)` (`witTop`).

## The simulator (`assemble`)

It samples uniformly a core (`MCore`): per circuit, column values at `ζ`, `g ζ` and `ptSet`;
per accumulator, the mask openings at `ζ` and `xs` together with the published accumulator
(the mask value at `1` is never opened, and `(U(ζ), U(xs), U(1))` is uniform, so `A = A₀ + μ`
is uniform and independent of the openings); the tail slice values; the randomizer openings
and a vector `u`. Slice `0` comes from the quotient relation of each circuit, with the
simulated mask openings in the numerator, and `top` from the residue modulo `M'` of the
batched DEEP polynomial of base polynomials with the sampled values, plus `M' * u`.

## The theorem

`hiding_hvzk_multi`: for an honest witness (`MHonest`), a well-formed batch (`MShapeOk`) and
good challenges (`MGood`), `unifMass (realView C ch t A₀) y = unifMass (assemble ch) y` for every
view `y`; `hiding_hvzk_multi_comp` transports it to every function of the view.
-/

namespace Cryptix.CertiFRI.Zk.HidingMulti

open Cryptix.CertiFRI.Zk Polynomial Module
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-! ## Numerators reading the boundary mask -/

section Numerator

/-- The constraint numerator evaluated at the columns `f` (variables `inl (inl i)`), their
shifts `f(g X)` (variables `inl (inr i)`) and the mask columns `U` (variables `inr l`). -/
noncomputable def numPolyM {w : ℕ} {ι : Type*} (g : F)
    (Num : MvPolynomial ((Fin w ⊕ Fin w) ⊕ ι) K[X]) (f : Fin w → F[X]) (U : ι → F[X]) :
    K[X] :=
  MvPolynomial.eval (Sum.elim (Sum.elim (fun i => (f i).map (algebraMap F K))
    (fun i => ((f i).map (algebraMap F K)).comp (C (algebraMap F K g) * X)))
    (fun l => (U l).map (algebraMap F K))) Num

/-- The value of the numerator at a base point `x`, from the values of the columns at `x` and
`g x` and of the mask columns at `x`. -/
noncomputable def numAtM {w : ℕ} {ι : Type*} (Num : MvPolynomial ((Fin w ⊕ Fin w) ⊕ ι) K[X])
    (x : F) (cur nxt : Fin w → F) (mcur : ι → F) : K :=
  MvPolynomial.eval₂ (evalRingHom (algebraMap F K x))
    (Sum.elim (Sum.elim (fun i => algebraMap F K (cur i)) (fun i => algebraMap F K (nxt i)))
      (fun l => algebraMap F K (mcur l))) Num

theorem eval_numPolyM {w : ℕ} {ι : Type*} (g : F)
    (Num : MvPolynomial ((Fin w ⊕ Fin w) ⊕ ι) K[X]) (f : Fin w → F[X]) (U : ι → F[X])
    (x : F) :
    (numPolyM g Num f U).eval (algebraMap F K x) =
      numAtM Num x (fun i => (f i).eval x) (fun i => (f i).eval (g * x))
        (fun l => (U l).eval x) := by
  rw [numPolyM, numAtM, ← coe_evalRingHom, MvPolynomial.eval₂_comp]
  congr 1
  funext s
  rcases s with (i | i) | l
  · simp only [Function.comp_apply, Sum.elim_inl, coe_evalRingHom, eval_map_algebraMap,
      aeval_algebraMap_apply, coe_aeval_eq_eval]
  · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, coe_evalRingHom, eval_comp,
      eval_mul, eval_C, eval_X, eval_map_algebraMap, ← map_mul, aeval_algebraMap_apply,
      coe_aeval_eq_eval]
  · simp only [Function.comp_apply, Sum.elim_inr, coe_evalRingHom, eval_map_algebraMap,
      aeval_algebraMap_apply, coe_aeval_eq_eval]

/-- At a base point the coordinate polynomials of the quotient take the coordinates of
`Num(x, f(x), f(g x), U(x)) / Den(x)`. -/
theorem eval_coordPoly_quotM {ι κ : Type*} [Fintype ι] (e : Basis ι F K) {w : ℕ} (g : F)
    (Num : MvPolynomial ((Fin w ⊕ Fin w) ⊕ κ) K[X]) (f : Fin w → F[X]) (U : κ → F[X])
    {Den : F[X]} {Q : K[X]} (hQ : Q * Den.map (algebraMap F K) = numPolyM g Num f U) {x : F}
    (hx : Den.eval x ≠ 0) (j : ι) :
    (coordPoly e j Q).eval x =
      e.repr (numAtM Num x (fun i => (f i).eval x) (fun i => (f i).eval (g * x))
        (fun l => (U l).eval x) * (algebraMap F K (Den.eval x))⁻¹) j := by
  rw [eval_coordPoly, ← eval_numPolyM, ← hQ, eval_mul, eval_map_algebraMap,
    aeval_algebraMap_apply, coe_aeval_eq_eval, mul_inv_cancel_right₀]
  exact (_root_.map_ne_zero _).mpr hx

/-- The quotient's coordinates at `ζ` are determined by the values of the columns at `ζ` and
`g ζ` and of the mask columns at `ζ`. -/
theorem aeval_coordPoly_quot_eqM [FiniteDimensional F K] {ι κ : Type*} [Fintype ι]
    (e : Basis ι F K) {w : ℕ} {g : F} {Num : MvPolynomial ((Fin w ⊕ Fin w) ⊕ κ) K[X]}
    {f f' : Fin w → F[X]} {U U' : κ → F[X]} {Den : F[X]} {Q : K[X]} {ζ : K}
    (hQ : Q * Den.map (algebraMap F K) = numPolyM g Num f U) (hDen : aeval ζ Den ≠ 0)
    (hζ : ∀ i, aeval ζ (f i) = aeval ζ (f' i))
    (hgζ : ∀ i, aeval (algebraMap F K g * ζ) (f i) = aeval (algebraMap F K g * ζ) (f' i))
    (hU : ∀ l, aeval ζ (U l) = aeval ζ (U' l)) (j : ι) :
    aeval ζ (coordPoly e j Q) =
      aeval ζ (coordPoly e j (numPolyM g Num f' U' * (denInv ζ Den).map (algebraMap F K))) := by
  have hint : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  have hcop : IsCoprime Den (minpoly F ζ) := by
    refine ((minpoly.irreducible hint).coprime_iff_not_dvd.mpr fun hd => hDen ?_).symm
    obtain ⟨c, rfl⟩ := hd
    simp [minpoly.aeval]
  obtain ⟨b, hb⟩ := denInv_spec hcop
  refine aeval_coordPoly_eq_of_dvd e hDen ?_ j
  set mK := (minpoly F ζ).map (algebraMap F K)
  have hnum : mK ∣ numPolyM g Num f U - numPolyM g Num f' U' := by
    refine dvd_eval_sub_eval Num fun s => ?_
    rcases s with (i | i) | l
    · exact minpoly_map_dvd_of_aeval_eq (hζ i)
    · exact minpoly_map_dvd_comp_of_aeval_eq (hgζ i)
    · exact minpoly_map_dvd_of_aeval_eq (hU l)
  have hbK := congrArg (Polynomial.map (algebraMap F K)) hb
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at hbK
  have : (Q - numPolyM g Num f' U' * (denInv ζ Den).map (algebraMap F K)) *
      Den.map (algebraMap F K) =
      (numPolyM g Num f U - numPolyM g Num f' U') +
        numPolyM g Num f' U' * b.map (algebraMap F K) * mK := by
    have ha : (denInv ζ Den).map (algebraMap F K) * Den.map (algebraMap F K) =
        1 - b.map (algebraMap F K) * mK := by
      rw [← hbK]
      ring
    rw [sub_mul, hQ, mul_assoc, ha]
    ring
  rw [this]
  exact dvd_add hnum (dvd_mul_left _ _)

end Numerator

/-! ## The model -/

/-- Public data of a batch of `n` active circuits of common trace height, each with `w`
blinded base columns and `S` quotient slices, and `P` published accumulators masked by
`P * d` boundary mask columns. -/
structure MCircuit (F K : Type) [Field F] [Field K] [Algebra F K] (d n w S P : ℕ) where
  /-- Common trace height. -/
  N : ℕ
  /-- Generator of the trace domain. -/
  g : F
  /-- Denominator of the quotient of each circuit. -/
  Den : Fin n → F[X]
  /-- The constraint numerator of each circuit, in the current and next values of its columns
  and the current values of the mask columns; its coefficients may read the published
  accumulators. -/
  Num : Fin n → (Fin P → K) → MvPolynomial ((Fin w ⊕ Fin w) ⊕ (Fin P × Fin d)) K[X]
  /-- A basis of `K` over `F`, along which quotients and accumulator masks are written. -/
  basis : Basis (Fin d) F K

variable {d n w S P : ℕ}

/-- The challenges: `ζ`, the query points, and the batching weights of the column openings at
`ζ` and `g ζ`, of the slice openings, of the mask openings and of the randomizer columns. -/
structure MChal (C : MCircuit F K d n w S P) (WR m : ℕ) where
  ζ : K
  xs : Fin m → F
  wZ : Fin n × Fin w → K
  wZg : Fin n × Fin w → K
  wS : Fin n × (Fin S × Fin d) → K
  wM : Fin P × Fin d → K
  cR : Fin WR → K

variable {WR m : ℕ}

/-- The prover's randomness apart from the randomizer columns: column blindings, mask
coefficients and slice masks. -/
abbrev XRand (C : MCircuit F K d n w S P) : Type :=
  ((Fin n → Fin w → Fin C.N → F) × (Fin P → Fin d → Fin (2 * C.N) → F)) ×
    (Fin n → Fin d → Fin (S - 1) → Fin C.N → F)

/-- The prover's randomness. -/
abbrev MRand (C : MCircuit F K d n w S P) (WR : ℕ) : Type :=
  XRand C × (Fin WR → Fin (2 * C.N) → F)

/-- The opened values the view contains besides the randomizer part: columns, slices, masks
and the published accumulators. -/
abbrev Pre (_C : MCircuit F K d n w S P) (m : ℕ) : Type :=
  (Fin n → Fin w → K × K × (Fin m → F)) × (Fin n → Fin S × Fin d → K × (Fin m → F)) ×
    (Fin P → Fin d → K × (Fin m → F)) × (Fin P → K)

/-- What the verifier sees of the batch. -/
abbrev MView (_C : MCircuit F K d n w S P) (WR m : ℕ) : Type :=
  (Fin n → Fin w → K × K × (Fin m → F)) × (Fin n → Fin S × Fin d → K × (Fin m → F)) ×
    (Fin P → Fin d → K × (Fin m → F)) × (Fin P → K) ×
    ((Fin WR → K) × (Fin WR → Fin m → F)) × K[X]

/-- The view from its opened values, randomizer openings and batched FRI polynomial. -/
def mkView {C : MCircuit F K d n w S P} (q : Pre C m) (o : (Fin WR → K) × (Fin WR → Fin m → F))
    (top : K[X]) : MView C WR m :=
  (q.1, q.2.1, q.2.2.1, q.2.2.2, o, top)

/-- The committed columns. -/
noncomputable def cols (C : MCircuit F K d n w S P) (t : Fin n → Fin w → F[X])
    (b : Fin n → Fin w → Fin C.N → F) : Fin n → Fin w → F[X] :=
  fun c i => blindBase C.N (t c i) (b c i)

/-- The mask columns. -/
noncomputable def masks {D : ℕ} (u : Fin P → Fin d → Fin D → F) : Fin P → Fin d → F[X] :=
  fun p j => polyOfFin (u p j)

/-- The published accumulators: the witness accumulators plus the mask values at `1`,
recombined along the basis. -/
noncomputable def accs (C : MCircuit F K d n w S P) (A₀ : Fin P → K)
    (U : Fin P → Fin d → F[X]) : Fin P → K :=
  fun p => A₀ p + ∑ j, (U p j).eval 1 • C.basis j

/-- The quotient of circuit `c`. -/
noncomputable def quot (C : MCircuit F K d n w S P) (c : Fin n) (A : Fin P → K)
    (f : Fin w → F[X]) (U : Fin P → Fin d → F[X]) : K[X] :=
  numPolyM C.g (C.Num c A) f (fun pj => U pj.1 pj.2) /ₘ (C.Den c).map (algebraMap F K)

/-- The blinded quotient slices of circuit `c`. -/
noncomputable def slices (C : MCircuit F K d n w S P) (c : Fin n) (A : Fin P → K)
    (f : Fin w → F[X]) (U : Fin P → Fin d → F[X]) (ρ : Fin d → Fin (S - 1) → Fin C.N → F) :
    Fin S × Fin d → F[X] :=
  fun sj => baseSlice C.N S (sliceOf C.N S (coordPoly C.basis sj.2 (quot C c A f U))) (ρ sj.2) sj.1

/-- The columns of a sample. -/
noncomputable def xCols (C : MCircuit F K d n w S P) (t : Fin n → Fin w → F[X]) (x : XRand C) :
    Fin n → Fin w → F[X] :=
  cols C t x.1.1

/-- The mask columns of a sample. -/
noncomputable def xMasks {C : MCircuit F K d n w S P} (x : XRand C) : Fin P → Fin d → F[X] :=
  masks x.1.2

/-- The published accumulators of a sample. -/
noncomputable def xAcc (C : MCircuit F K d n w S P) (A₀ : Fin P → K) (x : XRand C) : Fin P → K :=
  accs C A₀ (xMasks x)

/-- The slices of all circuits of a sample. -/
noncomputable def xSlices (C : MCircuit F K d n w S P) (t : Fin n → Fin w → F[X])
    (A₀ : Fin P → K) (x : XRand C) : Fin n → Fin S × Fin d → F[X] :=
  fun c => slices C c (xAcc C A₀ x) (xCols C t x c) (xMasks x) (x.2 c)

/-- The successor `g ζ` of `ζ`. -/
def zg {C : MCircuit F K d n w S P} (ch : MChal C WR m) : K := algebraMap F K C.g * ch.ζ

/-- The values at `ζ` and the query points. -/
noncomputable def ptView {C : MCircuit F K d n w S P} (ch : MChal C WR m) (p : F[X]) :
    K × (Fin m → F) :=
  (aeval ch.ζ p, fun ℓ => p.eval (ch.xs ℓ))

/-- The column openings. -/
noncomputable def colView {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (f : Fin n → Fin w → F[X]) : Fin n → Fin w → K × K × (Fin m → F) :=
  fun c i => (aeval ch.ζ (f c i), aeval (zg ch) (f c i), fun ℓ => (f c i).eval (ch.xs ℓ))

/-- The slice openings. -/
noncomputable def sliceView {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (cs : Fin n → Fin S × Fin d → F[X]) : Fin n → Fin S × Fin d → K × (Fin m → F) :=
  fun c sj => ptView ch (cs c sj)

/-- The mask openings. -/
noncomputable def maskView {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (U : Fin P → Fin d → F[X]) : Fin P → Fin d → K × (Fin m → F) :=
  fun p j => ptView ch (U p j)

/-- The witness part of the batched FRI polynomial: the DEEP quotients of all columns (at `ζ`
and `g ζ`), of all slices and of all mask columns (at `ζ`). -/
noncomputable def witTop {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (f : Fin n → Fin w → F[X]) (cs : Fin n → Fin S × Fin d → F[X])
    (U : Fin P → Fin d → F[X]) : K[X] :=
  deepBatch ch.ζ (zg ch) ch.wZ ch.wZg (Sum.elim ch.wS ch.wM)
    (fun ci : Fin n × Fin w => f ci.1 ci.2)
    (Sum.elim (fun ck : Fin n × (Fin S × Fin d) => cs ck.1 ck.2)
      (fun pj : Fin P × Fin d => U pj.1 pj.2))

/-- The opened values of a sample. -/
noncomputable def realPre (C : MCircuit F K d n w S P) (ch : MChal C WR m)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) (x : XRand C) : Pre C m :=
  (colView ch (xCols C t x), sliceView ch (xSlices C t A₀ x), maskView ch (xMasks x),
    xAcc C A₀ x)

/-- The witness part of the batched FRI polynomial of a sample. -/
noncomputable def realWit (C : MCircuit F K d n w S P) (ch : MChal C WR m)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) (x : XRand C) : K[X] :=
  witTop ch (xCols C t x) (xSlices C t A₀ x) (xMasks x)

/-- **The view of the honest prover.** -/
noncomputable def realView (C : MCircuit F K d n w S P) (ch : MChal C WR m)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) (r : MRand C WR) : MView C WR m :=
  mkView (realPre C ch t A₀ r.1) (rOpen ch.ζ ch.xs r.2)
    (realWit C ch t A₀ r.1 + rDeep ch.ζ ch.cR r.2)

/-! ## The simulator -/

/-- The query points and their successors. -/
noncomputable def ptSet [DecidableEq F] {C : MCircuit F K d n w S P} (ch : MChal C WR m) :
    Finset F :=
  Finset.univ.image ch.xs ∪ Finset.univ.image (fun ℓ => C.g * ch.xs ℓ)

theorem mem_ptSet_x [DecidableEq F] {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (ℓ : Fin m) : ch.xs ℓ ∈ ptSet ch :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))

theorem mem_ptSet_gx [DecidableEq F] {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (ℓ : Fin m) : C.g * ch.xs ℓ ∈ ptSet ch :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem (fun ℓ => C.g * ch.xs ℓ) (Finset.mem_univ ℓ))

/-- The simulator's uniform sample: column values, mask openings with the published
accumulators, tail slice values, randomizer openings and a vector. -/
abbrev MCore [DecidableEq F] (C : MCircuit F K d n w S P) (ch : MChal C WR m) : Type :=
  (((Fin n → Fin w → K × K × ({x // x ∈ ptSet ch} → F)) ×
      (Fin P → (Fin d → K × (Fin m → F)) × K)) ×
    (Fin n → Fin d → Fin (S - 1) → K × (Fin m → F))) ×
    (((Fin WR → K) × (Fin WR → Fin m → F)) × (Fin (2 * C.N - (finrank F K + m)) → K))

/-- The core sample space is finite. -/
noncomputable instance instFintypeMCore [DecidableEq F] [Fintype F] [Fintype K]
    (C : MCircuit F K d n w S P) (ch : MChal C WR m) : Fintype (MCore C ch) := by
  haveI : Fintype (Fin n → Fin w → K × K × ({x // x ∈ ptSet ch} → F)) := inferInstance
  haveI : Fintype (Fin P → (Fin d → K × (Fin m → F)) × K) := inferInstance
  haveI : Fintype (Fin n → Fin d → Fin (S - 1) → K × (Fin m → F)) := inferInstance
  haveI : Fintype ((Fin WR → K) × (Fin WR → Fin m → F)) := inferInstance
  unfold MCore
  infer_instance

/-- A base polynomial of degree `< N` with given values at `ζ`, `g ζ` and the query points. -/
noncomputable def lift2 [Fintype F] {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (v : K × K × (Fin m → F)) : F[X] :=
  polyOfFin (Function.invFun (evalLin F ![ch.ζ, zg ch] ch.xs C.N) (![v.1, v.2.1], v.2.2))

/-- A base polynomial of degree `< N` with given values at `ζ` and the query points. -/
noncomputable def lift1 [Fintype F] {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (v : K × (Fin m → F)) : F[X] :=
  polyOfFin (Function.invFun (evalLin F ![ch.ζ] ch.xs C.N) (![v.1], v.2))

/-- The column openings of a core sample. -/
def coreCols [DecidableEq F] {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (core : MCore C ch) : Fin n → Fin w → K × K × (Fin m → F) :=
  fun c i => ((core.1.1.1 c i).1, (core.1.1.1 c i).2.1,
    fun ℓ => (core.1.1.1 c i).2.2 ⟨ch.xs ℓ, mem_ptSet_x ch ℓ⟩)

/-- The mask openings of a core sample. -/
def coreMask [DecidableEq F] {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (core : MCore C ch) : Fin P → Fin d → K × (Fin m → F) :=
  fun p => (core.1.1.2 p).1

/-- The published accumulators of a core sample. -/
def coreAcc [DecidableEq F] {C : MCircuit F K d n w S P} (ch : MChal C WR m)
    (core : MCore C ch) : Fin P → K :=
  fun p => (core.1.1.2 p).2

/-- The slice openings of a core sample: slice `0` of each circuit from its quotient
relation. -/
noncomputable def coreSlices [DecidableEq F] [Fintype F] {C : MCircuit F K d n w S P}
    (ch : MChal C WR m) (core : MCore C ch) : Fin n → Fin S × Fin d → K × (Fin m → F) :=
  fun c sj =>
    if h : sj.1.val = 0 then
      (aeval ch.ζ (coordPoly C.basis sj.2
          (numPolyM C.g (C.Num c (coreAcc ch core)) (fun i => lift2 ch (coreCols ch core c i))
              (fun pj => lift1 ch (coreMask ch core pj.1 pj.2)) *
            (denInv ch.ζ (C.Den c)).map (algebraMap F K))) -
        ∑ s : Fin (S - 1), ch.ζ ^ ((s.val + 1) * C.N) * (core.1.2 c sj.2 s).1,
       fun ℓ => C.basis.repr (numAtM (C.Num c (coreAcc ch core)) (ch.xs ℓ)
            (fun i => (coreCols ch core c i).2.2 ℓ)
            (fun i => (core.1.1.1 c i).2.2 ⟨C.g * ch.xs ℓ, mem_ptSet_gx ch ℓ⟩)
            (fun pj => (coreMask ch core pj.1 pj.2).2 ℓ) *
            (algebraMap F K ((C.Den c).eval (ch.xs ℓ)))⁻¹) sj.2 -
          ∑ s : Fin (S - 1), ch.xs ℓ ^ ((s.val + 1) * C.N) * (core.1.2 c sj.2 s).2 ℓ)
    else core.1.2 c sj.2 ⟨sj.1.val - 1, by omega⟩

/-- **The simulator.** It reads only the public batch, the challenges and its uniform core
sample. -/
noncomputable def assemble [DecidableEq F] [Fintype F] {C : MCircuit F K d n w S P}
    (ch : MChal C WR m) (core : MCore C ch) : MView C WR m :=
  mkView (coreCols ch core, coreSlices ch core, coreMask ch core, coreAcc ch core) core.2.1
    ((witTop ch (fun c i => lift2 ch (coreCols ch core c i))
        (fun c sj => lift1 ch (coreSlices ch core c sj))
        (fun p j => lift1 ch (coreMask ch core p j)) +
        maskShift ch.ζ ch.xs ch.cR core.2.1) %ₘ maskQuot ch.ζ ch.xs +
      maskQuot ch.ζ ch.xs * polyOfFin core.2.2)

/-! ## Hypotheses -/

/-- The honest witness: trace columns of degree `< N` such that, for every column blinding and
every mask sample, each `Den c` divides the constraint numerator of circuit `c` (evaluated with
the published accumulators of that mask sample), with a quotient of degree `< S * N`. -/
structure MHonest (C : MCircuit F K d n w S P) (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) :
    Prop where
  tdeg : ∀ c i, (t c i).natDegree < C.N
  dvd : ∀ (b : Fin n → Fin w → Fin C.N → F) (u : Fin P → Fin d → Fin (2 * C.N) → F) c,
    (C.Den c).map (algebraMap F K) ∣
      numPolyM C.g (C.Num c (accs C A₀ (masks u))) (cols C t b c) (fun pj => masks u pj.1 pj.2)
  qdeg : ∀ (b : Fin n → Fin w → Fin C.N → F) (u : Fin P → Fin d → Fin (2 * C.N) → F) c,
    (quot C c (accs C A₀ (masks u)) (cols C t b c) (masks u)).degree <
      ((S * C.N : ℕ) : WithBot ℕ)

/-- Conditions on the public batch. -/
structure MShapeOk (C : MCircuit F K d n w S P) : Prop where
  prime : (finrank F K).Prime
  denMonic : ∀ c, (C.Den c).Monic
  S_pos : 1 ≤ S
  N_pos : 0 < C.N
  g_ne : C.g ≠ 0
  g_pow : ∀ k, 1 ≤ k → k ≤ finrank F K → C.g ^ k ≠ 1
  g_N : C.g ^ C.N = 1

/-- Good challenges: `ζ` outside `F` and off the trace domain, distinct query points off the
trace domain and off the roots of every `Den c`, `Den c (ζ) ≠ 0`, randomizer weights spanning
`K`, and the count. The query points being off the trace domain keeps them away from the
point `1` at which the masks carry the accumulator masks. -/
structure MGood [DecidableEq F] (C : MCircuit F K d n w S P) (ch : MChal C WR m) : Prop where
  ζ_out : ch.ζ ∉ (algebraMap F K).range
  ζ_N : ch.ζ ^ C.N ≠ 1
  xs_inj : Function.Injective ch.xs
  xs_N : ∀ ℓ, ch.xs ℓ ^ C.N ≠ 1
  den_ζ : ∀ c, aeval ch.ζ (C.Den c) ≠ 0
  den_x : ∀ c ℓ, (C.Den c).eval (ch.xs ℓ) ≠ 0
  span : Submodule.span F (Set.range ch.cR) = ⊤
  count : 2 * finrank F K + (ptSet ch).card ≤ C.N

/-! ## Auxiliary facts -/

section Proofs

variable {C : MCircuit F K d n w S P} {ch : MChal C WR m}

theorem MShapeOk.two_le (hC : MShapeOk C) : 2 ≤ finrank F K := hC.prime.two_le

theorem MGood.ζ_ne_zero [DecidableEq F] (hG : MGood C ch) : ch.ζ ≠ 0 :=
  fun h => hG.ζ_out ⟨0, by simp [h]⟩

theorem MGood.natDegree_minpoly [DecidableEq F] [Fintype K] (hC : MShapeOk C)
    (hG : MGood C ch) : (minpoly F ch.ζ).natDegree = finrank F K :=
  natDegree_minpoly_of_prime hC.prime hG.ζ_out

theorem MGood.pair_natDegree [DecidableEq F] [Fintype K] (hC : MShapeOk C) (hG : MGood C ch) :
    ∀ i, (minpoly F (![ch.ζ, zg ch] i)).natDegree = finrank F K := by
  intro i
  fin_cases i
  · exact natDegree_minpoly_of_prime hC.prime hG.ζ_out
  · exact natDegree_minpoly_of_prime hC.prime (mul_not_mem_range hC.g_ne hG.ζ_out)

theorem MGood.pair_ne [DecidableEq F] [Fintype K] (hC : MShapeOk C) (hG : MGood C ch) :
    ∀ i i', i ≠ i' → minpoly F (![ch.ζ, zg ch] i) ≠ minpoly F (![ch.ζ, zg ch] i') := by
  intro i i' hii'
  fin_cases i <;> fin_cases i'
  · exact absurd rfl hii'
  · exact minpoly_mul_ne hG.ζ_ne_zero hC.g_ne hC.g_pow
  · exact (minpoly_mul_ne hG.ζ_ne_zero hC.g_ne hC.g_pow).symm
  · exact absurd rfl hii'

theorem MGood.m_le_card [DecidableEq F] (hG : MGood C ch) : m ≤ (ptSet ch).card := by
  calc m = (Finset.univ.image ch.xs).card := by
        rw [Finset.card_image_of_injective _ hG.xs_inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ (ptSet ch).card := Finset.card_le_card Finset.subset_union_left

theorem MGood.surj2 [DecidableEq F] [Fintype F] [Fintype K] (hC : MShapeOk C)
    (hG : MGood C ch) : Function.Surjective (evalLin F ![ch.ζ, zg ch] ch.xs C.N) :=
  evalLin_surjective hC.two_le (hG.pair_natDegree hC) (hG.pair_ne hC) hG.xs_inj
    (by have := hG.count; have := hG.m_le_card; omega)

theorem MGood.surj1 [DecidableEq F] [Fintype F] [Fintype K] (hC : MShapeOk C)
    (hG : MGood C ch) : Function.Surjective (evalLin F ![ch.ζ] ch.xs C.N) :=
  evalLin_surjective hC.two_le (fun i => by fin_cases i; exact hG.natDegree_minpoly hC)
    (fun i i' h => absurd (Subsingleton.elim i i') h) hG.xs_inj
    (by have := hG.count; have := hG.m_le_card; omega)

theorem lift2_spec [Fintype F]
    (hsurj : Function.Surjective (evalLin F ![ch.ζ, zg ch] ch.xs C.N))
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

end Proofs

/-! ## The hybrid and the proof -/

section Main

variable [DecidableEq F] [Fintype F] [Fintype K] {C : MCircuit F K d n w S P}
  {ch : MChal C WR m} {t : Fin n → Fin w → F[X]} {A₀ : Fin P → K}

/-- The randomness of the hybrid: the randomizer columns are replaced by their openings and a
uniform vector. -/
abbrev HRand (C : MCircuit F K d n w S P) (WR m : ℕ) : Type :=
  XRand C × (((Fin WR → K) × (Fin WR → Fin m → F)) × (Fin (2 * C.N - (finrank F K + m)) → K))

/-- The hybrid view: the honest prover with the batched FRI polynomial resampled from its
residue modulo `M'`. -/
noncomputable def hybView (C : MCircuit F K d n w S P) (ch : MChal C WR m)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) (p : HRand C WR m) : MView C WR m :=
  mkView (realPre C ch t A₀ p.1) p.2.1
    ((realWit C ch t A₀ p.1 + maskShift ch.ζ ch.xs ch.cR p.2.1) %ₘ maskQuot ch.ζ ch.xs +
      maskQuot ch.ζ ch.xs * polyOfFin p.2.2)

omit [DecidableEq F] [Fintype F] [Fintype K] in
theorem natDegree_realWit_lt (hC : MShapeOk C) (hon : MHonest C t A₀) (x : XRand C) :
    (realWit C ch t A₀ x).natDegree < 2 * C.N - 1 := by
  have h := Hiding.natDegree_deepBatch_le (n := 2 * C.N) ch.ζ (zg ch) ch.wZ ch.wZg
    (Sum.elim ch.wS ch.wM) (fun ci : Fin n × Fin w => xCols C t x ci.1 ci.2)
    (Sum.elim (fun ck : Fin n × (Fin S × Fin d) => xSlices C t A₀ x ck.1 ck.2)
      (fun pj : Fin P × Fin d => xMasks x pj.1 pj.2))
    (fun ci => Hiding.natDegree_blindBase_lt hC.N_pos (hon.tdeg ci.1 ci.2) _)
    (by
      rintro (ck | pj)
      · exact Hiding.natDegree_baseSlice_lt hC.N_pos _ (fun s => degree_sliceOf_lt _ _ _ _) _ _
      · exact natDegree_polyOfFin_lt (by have := hC.N_pos; omega) _)
  have := hC.N_pos
  exact lt_of_le_of_lt h (by omega)

theorem real_eq_hyb (hC : MShapeOk C) (hG : MGood C ch) (hon : MHonest C t A₀)
    (y : MView C WR m) :
    unifMass (realView C ch t A₀) y = unifMass (hybView C ch t A₀) y := by
  let Φ : XRand C → ((Fin WR → K) × (Fin WR → Fin m → F)) × K[X] → MView C WR m :=
    fun x oP => mkView (realPre C ch t A₀ x) oP.1 oP.2
  let H : XRand C → (Fin WR → Fin (2 * C.N) → F) → MView C WR m := fun x R =>
    Φ x (rOpen ch.ζ ch.xs R, realWit C ch t A₀ x + rDeep ch.ζ ch.cR R)
  let H' : XRand C →
      (((Fin WR → K) × (Fin WR → Fin m → F)) × (Fin (2 * C.N - (finrank F K + m)) → K)) →
      MView C WR m := fun x ou =>
    Φ x (ou.1, (realWit C ch t A₀ x + maskShift ch.ζ ch.xs ch.cR ou.1) %ₘ maskQuot ch.ζ ch.xs +
      maskQuot ch.ζ ch.xs * polyOfFin ou.2)
  have e1 : realView C ch t A₀ = fun p => H p.1 p.2 := rfl
  have e2 : hybView C ch t A₀ = fun p => H' p.1 p.2 := rfl
  rw [e1, e2]
  have hD : finrank F K + m + 1 ≤ 2 * C.N := by
    have := hG.count; have := hG.m_le_card; have := hC.N_pos; omega
  refine unifMass_prod_congr H H' (fun x z => ?_) y
  have key := fun z' => randomizer_mask_simulation (D := 2 * C.N) (c := ch.cR) hC.two_le
    (hG.natDegree_minpoly hC) hG.xs_inj hG.span hD (realWit C ch t A₀ x)
    (natDegree_realWit_lt hC hon x) z'
  exact unifMass_comp_eq_of_eq' key (Φ x) z

/-- The column values of the core sample determined by the blindings. -/
noncomputable def colCore (C : MCircuit F K d n w S P) (ch : MChal C WR m)
    (t : Fin n → Fin w → F[X]) (b : Fin n → Fin w → Fin C.N → F) :
    Fin n → Fin w → K × K × ({x // x ∈ ptSet ch} → F) :=
  fun c i => (aeval ch.ζ (cols C t b c i), aeval (zg ch) (cols C t b c i),
    fun x => (cols C t b c i).eval x.1)

/-- The mask openings and published accumulators determined by the mask coefficients. -/
noncomputable def maskCore (C : MCircuit F K d n w S P) (ch : MChal C WR m) (A₀ : Fin P → K)
    (u : Fin P → Fin d → Fin (2 * C.N) → F) : Fin P → (Fin d → K × (Fin m → F)) × K :=
  fun p => (maskView ch (masks u) p, accs C A₀ (masks u) p)

/-- The tail slice values determined by a sample. -/
noncomputable def tailCore (C : MCircuit F K d n w S P) (ch : MChal C WR m)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K)
    (bu : (Fin n → Fin w → Fin C.N → F) × (Fin P → Fin d → Fin (2 * C.N) → F))
    (ρ : Fin n → Fin d → Fin (S - 1) → Fin C.N → F) :
    Fin n → Fin d → Fin (S - 1) → K × (Fin m → F) :=
  fun c j s => ptView ch (xSlices C t A₀ (bu, ρ) c (⟨s.val + 1, by have := s.isLt; omega⟩, j))

/-- The core sample the hybrid determines. -/
noncomputable def coreHyb (C : MCircuit F K d n w S P) (ch : MChal C WR m)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) (p : HRand C WR m) : MCore C ch :=
  (((colCore C ch t p.1.1.1, maskCore C ch A₀ p.1.1.2), tailCore C ch t A₀ p.1.1 p.1.2), p.2)

omit [DecidableEq F] [Fintype F] [Fintype K] in
theorem quot_mul_den (hC : MShapeOk C) (hon : MHonest C t A₀) (x : XRand C) (c : Fin n) :
    quot C c (xAcc C A₀ x) (xCols C t x c) (xMasks x) * (C.Den c).map (algebraMap F K) =
      numPolyM C.g (C.Num c (xAcc C A₀ x)) (xCols C t x c) (fun pj => xMasks x pj.1 pj.2) := by
  obtain ⟨q, hq⟩ := hon.dvd x.1.1 x.1.2 c
  have hmon := (hC.denMonic c).map (algebraMap F K)
  unfold quot
  change numPolyM C.g (C.Num c (xAcc C A₀ x)) (xCols C t x c) (fun pj => xMasks x pj.1 pj.2)
    = _ at hq
  rw [hq, mul_divByMonic_cancel_left _ hmon, mul_comm]

theorem coreSlices_coreHyb (hC : MShapeOk C) (hG : MGood C ch) (hon : MHonest C t A₀)
    (p : HRand C WR m) :
    coreSlices ch (coreHyb C ch t A₀ p) = sliceView ch (xSlices C t A₀ p.1) := by
  funext c sj
  obtain ⟨s, j⟩ := sj
  have hQ := quot_mul_den hC hon p.1 c
  have hq : (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1)).degree <
      ((S * C.N : ℕ) : WithBot ℕ) := hon.qdeg p.1.1.1 p.1.1.2 c
  have hsum := sum_sliceOf_eq C.N S (Hiding.degree_coordPoly_lt C.basis j hq)
  have hl := lift2_spec (hG.surj2 hC)
  have hl1 := lift1_spec (hG.surj1 hC)
  by_cases h : s.val = 0
  · have hs : s = ⟨0, hC.S_pos⟩ := Fin.ext h
    subst hs
    have hc : coreSlices ch (coreHyb C ch t A₀ p) c (⟨0, hC.S_pos⟩, j) =
        (aeval ch.ζ (coordPoly C.basis j
            (numPolyM C.g (C.Num c (xAcc C A₀ p.1))
                (fun i => lift2 ch (colView ch (xCols C t p.1) c i))
                (fun pj => lift1 ch (maskView ch (xMasks p.1) pj.1 pj.2)) *
              (denInv ch.ζ (C.Den c)).map (algebraMap F K))) -
          ∑ s : Fin (S - 1), ch.ζ ^ ((s.val + 1) * C.N) *
            aeval ch.ζ (xSlices C t A₀ p.1 c (⟨s.val + 1, by omega⟩, j)),
         fun ℓ => C.basis.repr (numAtM (C.Num c (xAcc C A₀ p.1)) (ch.xs ℓ)
              (fun i => (xCols C t p.1 c i).eval (ch.xs ℓ))
              (fun i => (xCols C t p.1 c i).eval (C.g * ch.xs ℓ))
              (fun pj => (xMasks p.1 pj.1 pj.2).eval (ch.xs ℓ)) *
              (algebraMap F K ((C.Den c).eval (ch.xs ℓ)))⁻¹) j -
            ∑ s : Fin (S - 1), ch.xs ℓ ^ ((s.val + 1) * C.N) *
              (xSlices C t A₀ p.1 c (⟨s.val + 1, by omega⟩, j)).eval (ch.xs ℓ)) := by
      unfold coreSlices
      rw [dite_eq_left (show (⟨0, hC.S_pos⟩ : Fin S).val = 0 from rfl)]
      rfl
    rw [hc]
    refine Prod.ext ?_ (funext fun ℓ => ?_)
    · change _ = aeval ch.ζ (baseSlice C.N S (sliceOf C.N S (coordPoly C.basis j
        (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1)))) (p.1.2 c j) ⟨0, _⟩)
      rw [aeval_baseSlice_zero C.N S hC.S_pos]
      have hA : aeval ch.ζ (coordPoly C.basis j
            (numPolyM C.g (C.Num c (xAcc C A₀ p.1))
                (fun i => lift2 ch (colView ch (xCols C t p.1) c i))
                (fun pj => lift1 ch (maskView ch (xMasks p.1) pj.1 pj.2)) *
              (denInv ch.ζ (C.Den c)).map (algebraMap F K))) =
          ∑ s : Fin S, ch.ζ ^ (s.val * C.N) *
            aeval ch.ζ (sliceOf C.N S (coordPoly C.basis j
              (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1))) s) := by
        refine (aeval_coordPoly_quot_eqM C.basis hQ (hG.den_ζ c)
          (fun i => (hl (colView ch (xCols C t p.1) c i)).1.symm)
          (fun i => (hl (colView ch (xCols C t p.1) c i)).2.1.symm)
          (fun pj => (hl1 (maskView ch (xMasks p.1) pj.1 pj.2)).1.symm) j).symm.trans ?_
        conv_lhs => rw [← hsum]
        simp only [map_sum, map_mul, map_pow, aeval_X]
      rw [hA]
      rfl
    · dsimp only
      change _ = (baseSlice C.N S (sliceOf C.N S (coordPoly C.basis j
        (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1)))) (p.1.2 c j)
          ⟨0, _⟩).eval (ch.xs ℓ)
      rw [eval_baseSlice_zero C.N S hC.S_pos]
      have hA : C.basis.repr (numAtM (C.Num c (xAcc C A₀ p.1)) (ch.xs ℓ)
              (fun i => (xCols C t p.1 c i).eval (ch.xs ℓ))
              (fun i => (xCols C t p.1 c i).eval (C.g * ch.xs ℓ))
              (fun pj => (xMasks p.1 pj.1 pj.2).eval (ch.xs ℓ)) *
              (algebraMap F K ((C.Den c).eval (ch.xs ℓ)))⁻¹) j =
          ∑ s : Fin S, ch.xs ℓ ^ (s.val * C.N) *
            (sliceOf C.N S (coordPoly C.basis j
              (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1))) s).eval (ch.xs ℓ) := by
        refine (eval_coordPoly_quotM C.basis C.g (C.Num c (xAcc C A₀ p.1)) (xCols C t p.1 c)
          (fun pj => xMasks p.1 pj.1 pj.2) hQ (hG.den_x c ℓ) j).symm.trans ?_
        conv_lhs => rw [← hsum]
        simp only [eval_finsetSum, eval_mul, eval_pow, eval_X]
      rw [hA]
      rfl
  · have hlt : s.val - 1 < S - 1 := by have := s.isLt; omega
    have hc : coreSlices ch (coreHyb C ch t A₀ p) c (s, j) =
        sliceView ch (xSlices C t A₀ p.1) c (⟨s.val - 1 + 1, by omega⟩, j) := by
      unfold coreSlices
      rw [dite_eq_right (show ¬ (s, j).1.val = 0 from h)]
      rfl
    rw [hc]
    have hs : (⟨s.val - 1 + 1, by omega⟩ : Fin S) = s := Fin.ext (by
      show s.val - 1 + 1 = s.val
      omega)
    rw [hs]

/-- **Step 2.** The hybrid view is the simulator applied to the core sample it determines. -/
theorem hyb_eq_assemble (hC : MShapeOk C) (hG : MGood C ch) (hon : MHonest C t A₀) :
    hybView C ch t A₀ = assemble ch ∘ coreHyb C ch t A₀ := by
  funext p
  have hS := coreSlices_coreHyb hC hG hon p
  have hl2 := lift2_spec (hG.surj2 hC)
  have hl1 := lift1_spec (hG.surj1 hC)
  have key : (realWit C ch t A₀ p.1 + maskShift ch.ζ ch.xs ch.cR p.2.1) %ₘ maskQuot ch.ζ ch.xs =
      (witTop ch (fun c i => lift2 ch (colView ch (xCols C t p.1) c i))
          (fun c sj => lift1 ch (sliceView ch (xSlices C t A₀ p.1) c sj))
          (fun q j => lift1 ch (maskView ch (xMasks p.1) q j)) +
        maskShift ch.ζ ch.xs ch.cR p.2.1) %ₘ maskQuot ch.ζ ch.xs := by
    apply modByMonic_eq_of_dvd_sub (maskQuot_monic _ _)
    rw [add_sub_add_right_eq_sub]
    refine maskQuot_dvd_deepBatch_sub hC.two_le (hG.natDegree_minpoly hC) hG.xs_inj
      (eval_maskQuot_ne_zero (aeval_mul_minpoly_ne_zero hG.ζ_ne_zero hC.g_ne hC.g_pow)
        (mul_not_mem_range hC.g_ne hG.ζ_out)) _ _ _
      (fun ci => (hl2 (colView ch (xCols C t p.1) ci.1 ci.2)).1.symm)
      (fun ci => (hl2 (colView ch (xCols C t p.1) ci.1 ci.2)).2.1.symm)
      (fun ci ℓ => ((hl2 (colView ch (xCols C t p.1) ci.1 ci.2)).2.2 ℓ).symm) ?_ ?_
    · rintro (ck | pj)
      · exact (hl1 (sliceView ch (xSlices C t A₀ p.1) ck.1 ck.2)).1.symm
      · exact (hl1 (maskView ch (xMasks p.1) pj.1 pj.2)).1.symm
    · rintro (ck | pj) ℓ
      · exact ((hl1 (sliceView ch (xSlices C t A₀ p.1) ck.1 ck.2)).2 ℓ).symm
      · exact ((hl1 (maskView ch (xMasks p.1) pj.1 pj.2)).2 ℓ).symm
  have hA : assemble ch (coreHyb C ch t A₀ p) =
      mkView (colView ch (xCols C t p.1), coreSlices ch (coreHyb C ch t A₀ p),
          maskView ch (xMasks p.1), xAcc C A₀ p.1) p.2.1
        ((witTop ch (fun c i => lift2 ch (colView ch (xCols C t p.1) c i))
            (fun c sj => lift1 ch (coreSlices ch (coreHyb C ch t A₀ p) c sj))
            (fun q j => lift1 ch (maskView ch (xMasks p.1) q j)) +
          maskShift ch.ζ ch.xs ch.cR p.2.1) %ₘ maskQuot ch.ζ ch.xs +
        maskQuot ch.ζ ch.xs * polyOfFin p.2.2) := rfl
  rw [Function.comp_apply, hA, hS, ← key]
  rfl

omit [Fintype F] [Fintype K] in
theorem pow_ne_one_of_mem_ptSet (hC : MShapeOk C) (hG : MGood C ch) :
    ∀ x ∈ ptSet ch, x ^ C.N ≠ 1 := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp h
    exact hG.xs_N ℓ
  · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp h
    rw [mul_pow, hC.g_N, one_mul]
    exact hG.xs_N ℓ

/-- The values of a blinded column at `ζ`, `g ζ` and the points of `ptSet` are uniform. -/
theorem tvCol_uniform (hC : MShapeOk C) (hG : MGood C ch) (t₀ : F[X]) :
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

/-- The values of a mask column at `ζ`, at the query points and at `1` are uniform. -/
theorem mask_eval_uniform (hC : MShapeOk C) (hG : MGood C ch) :
    IsUniformPushforward (fun r : Fin (2 * C.N) → F =>
      ((aeval ch.ζ (polyOfFin r), fun ℓ => (polyOfFin r).eval (ch.xs ℓ), (polyOfFin r).eval 1) :
        K × (Fin m → F) × F)) := by
  have hinj : Function.Injective (Fin.cons 1 ch.xs : Fin (m + 1) → F) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, hG.xs_inj⟩
    rintro ⟨ℓ, hℓ⟩
    exact hG.xs_N ℓ (by rw [hℓ, one_pow])
  have hsurj : Function.Surjective
      (evalLin F ![ch.ζ] (Fin.cons 1 ch.xs : Fin (m + 1) → F) (2 * C.N)) :=
    evalLin_surjective hC.two_le (fun i => by fin_cases i; exact hG.natDegree_minpoly hC)
      (fun i i' h => absurd (Subsingleton.elim i i') h) hinj
      (by have := hG.count; have := hG.m_le_card; have := hC.N_pos; omega)
  have h := isUniformPushforward_of_linear_surj _ hsurj 0
  let E : (Fin 1 → K) × (Fin (m + 1) → F) ≃ K × (Fin m → F) × F :=
    { toFun := fun q => (q.1 0, Fin.tail q.2, q.2 0)
      invFun := fun v => (fun _ => v.1, Fin.cons v.2.2 v.2.1)
      left_inv := fun q => by
        refine Prod.ext (funext fun i => ?_) (Fin.cons_self_tail q.2)
        rw [Subsingleton.elim i 0]
      right_inv := fun v => by simp }
  have h' := isUniformPushforward_comp_equiv h E
  convert h' using 1
  funext r
  simp only [Function.comp_apply, zero_add, evalLin_apply, E, Equiv.coe_fn_mk]
  refine Prod.ext rfl (Prod.ext (funext fun ℓ => ?_) ?_)
  · simp [Fin.tail]
  · simp

/-- The recombination of the mask coordinates, shifted by the witness accumulator. -/
noncomputable def accEquiv (e : Basis (Fin d) F K) (a : K) :
    (Fin d → K × (Fin m → F) × F) ≃ (Fin d → K × (Fin m → F)) × K where
  toFun v := (fun j => ((v j).1, (v j).2.1), a + ∑ j, (v j).2.2 • e j)
  invFun q := fun j => ((q.1 j).1, (q.1 j).2, e.repr (q.2 - a) j)
  left_inv v := by
    funext j
    show ((v j).1, (v j).2.1, e.repr (a + ∑ j, (v j).2.2 • e j - a) j) = v j
    rw [add_sub_cancel_left, e.repr_sum_self]
  right_inv q := by
    show (fun j => ((q.1 j).1, (q.1 j).2), a + ∑ j, e.repr (q.2 - a) j • e j) = q
    rw [e.sum_repr, add_sub_cancel]

/-- The mask openings of one accumulator together with the published accumulator are
uniform. -/
theorem maskAcc_uniform (hC : MShapeOk C) (hG : MGood C ch) (a : K) :
    IsUniformPushforward (fun uq : Fin d → Fin (2 * C.N) → F =>
      (((fun j => ptView ch (polyOfFin (uq j))),
        a + ∑ j, (polyOfFin (uq j)).eval 1 • C.basis j) :
        (Fin d → K × (Fin m → F)) × K)) := by
  have h := isUniformPushforward_pi (Ω := fun _ : Fin d => Fin (2 * C.N) → F)
    (α := fun _ => K × (Fin m → F) × F)
    (fun _ r => ((aeval ch.ζ (polyOfFin r), fun ℓ => (polyOfFin r).eval (ch.xs ℓ),
      (polyOfFin r).eval 1) : K × (Fin m → F) × F))
    (fun _ => mask_eval_uniform hC hG)
  exact isUniformPushforward_comp_equiv h (accEquiv C.basis a)

/-- **Step 3.** The core sample the hybrid determines is uniform. -/
theorem coreHyb_uniform (hC : MShapeOk C) (hG : MGood C ch) :
    IsUniformPushforward (coreHyb C ch t A₀) := by
  let _ : Fintype (Fin n → Fin w → K × K × ({x // x ∈ ptSet ch} → F)) := inferInstance
  let _ : Fintype (Fin P → (Fin d → K × (Fin m → F)) × K) := inferInstance
  let _ : Fintype (Fin n → Fin d → Fin (S - 1) → K × (Fin m → F)) := inferInstance
  let _ : Fintype ((Fin WR → K) × (Fin WR → Fin m → F)) := inferInstance
  have : Nonempty (((Fin n → Fin w → K × K × ({x // x ∈ ptSet ch} → F)) ×
      (Fin P → (Fin d → K × (Fin m → F)) × K)) ×
      (Fin n → Fin d → Fin (S - 1) → K × (Fin m → F))) :=
    ⟨((fun _ _ => (0, 0, fun _ => 0), fun _ => (fun _ => (0, fun _ => 0), 0)),
      fun _ _ _ => (0, fun _ => 0))⟩
  have hcol : IsUniformPushforward (colCore C ch t) :=
    isUniformPushforward_pi (Ω := fun _ : Fin n => Fin w → Fin C.N → F)
      (α := fun _ => Fin w → K × K × ({x // x ∈ ptSet ch} → F)) _
      (fun c => isUniformPushforward_pi (Ω := fun _ : Fin w => Fin C.N → F)
        (α := fun _ => K × K × ({x // x ∈ ptSet ch} → F)) _
        (fun i => tvCol_uniform hC hG (t c i)))
  have hmask : IsUniformPushforward (maskCore C ch A₀) :=
    isUniformPushforward_pi (Ω := fun _ : Fin P => Fin d → Fin (2 * C.N) → F)
      (α := fun _ => (Fin d → K × (Fin m → F)) × K) _
      (fun q => maskAcc_uniform hC hG (A₀ q))
  have hev : Function.Surjective (fun r : Fin C.N → F =>
      (aeval ch.ζ (polyOfFin r), fun ℓ => (polyOfFin r).eval (ch.xs ℓ))) := by
    intro y
    obtain ⟨r, hr⟩ := hG.surj1 hC (![y.1], y.2)
    refine ⟨r, ?_⟩
    rw [evalLin_apply] at hr
    refine Prod.ext ?_ (funext fun ℓ => ?_)
    · simpa using congrFun (congrArg Prod.fst hr) 0
    · simpa using congrFun (congrArg Prod.snd hr) ℓ
  have htail : ∀ bu, IsUniformPushforward (tailCore C ch t A₀ bu) := fun bu =>
    isUniformPushforward_pi (Ω := fun _ : Fin n => Fin d → Fin (S - 1) → Fin C.N → F)
      (α := fun _ => Fin d → Fin (S - 1) → K × (Fin m → F)) _
      (fun c => baseSlice_tail_uniform_pi hev
        (fun j => sliceOf C.N S (coordPoly C.basis j
          (quot C c (accs C A₀ (masks bu.2)) (cols C t bu.1 c) (masks bu.2)))))
  have : Nonempty (((Fin n → Fin w → Fin C.N → F) × (Fin P → Fin d → Fin (2 * C.N) → F)) ×
      (Fin n → Fin d → Fin (S - 1) → Fin C.N → F)) :=
    ⟨((fun _ _ _ => 0, fun _ _ _ => 0), fun _ _ _ _ => 0)⟩
  have h1 := isUniformPushforward_prod _ _ hcol hmask
  have h2 := isUniformPushforward_fiberwise _ _ h1 htail
  exact isUniformPushforward_prod _ _ h2 (isUniformPushforward_id (α :=
    ((Fin WR → K) × (Fin WR → Fin m → F)) × (Fin (2 * C.N - (finrank F K + m)) → K)))

/-- **Honest-verifier zero knowledge of a batch of hiding circuits with the boundary mask.**
For an honest witness, a well-formed batch and good challenges, the honest view and the
simulator's view have the same distribution. -/
theorem hiding_hvzk_multi (hC : MShapeOk C) (hG : MGood C ch) (hon : MHonest C t A₀)
    (y : MView C WR m) :
    unifMass (realView C ch t A₀) y = unifMass (assemble ch) y := by
  have : Nonempty (MCore C ch) :=
    ⟨(((fun _ _ => (0, 0, fun _ => 0), fun _ => (fun _ => (0, fun _ => 0), 0)),
      fun _ _ _ => (0, fun _ => 0)), (fun _ => 0, fun _ _ => 0), fun _ => 0)⟩
  rw [real_eq_hyb hC hG hon y, hyb_eq_assemble hC hG hon]
  exact unifMass_comp_eq_of_eq' (F₂ := (id : MCore C ch → MCore C ch))
    (fun z => unifMass_eq_of_isUniformPushforward (coreHyb_uniform hC hG)
      isUniformPushforward_id z) (assemble ch) y

/-- Every function of the view (in particular the whole FRI transcript) has the same
distribution under the prover and the simulator. -/
theorem hiding_hvzk_multi_comp {β : Type*} (hC : MShapeOk C) (hG : MGood C ch)
    (hon : MHonest C t A₀) (Φ : MView C WR m → β) (z : β) :
    unifMass (Φ ∘ realView C ch t A₀) z = unifMass (Φ ∘ assemble ch) z :=
  unifMass_comp_eq_of_eq' (hiding_hvzk_multi hC hG hon) Φ z

end Main

end Cryptix.CertiFRI.Zk.HidingMulti

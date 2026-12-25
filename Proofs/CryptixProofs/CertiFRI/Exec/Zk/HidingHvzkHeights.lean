import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkMulti

/-!
# Honest-verifier zero knowledge of the hiding prover with circuits of several heights

This file extends `HidingHvzkMulti.lean` to a batch whose active circuits have different trace
heights, the shape of every Aiur zk proof.

## Layers

The distinct LDE heights form the layers `h : Fin (R + 1)`; layer `0` is the top (largest)
height, which carries the randomizer, and the layers `k.succ` are rolled into FRI. Layer `h`
has trace height `N h`, generator `g h`, and the verifier reads the matrices of that height at
the distinct base points `xs h : Fin (mq h) → F`. In Plonky3 a top query position `x` is read
on a matrix of log LDE height `h` at `G ^ (1 - A) * x ^ A` (`G` the coset shift, `A` the total
arity from the top to height `h`); several top queries may collapse onto one point, so each
layer's points are taken as the distinct points (the image finset, enumerated injectively),
and any per-query presentation of the openings is a function of the view used here.

Circuit `c` lives on layer `lay c`: its columns and slices are blinded at `N (lay c)`, its
quotient relation uses `g (lay c)`, and it is opened at `ζ`, `g (lay c) * ζ` and
`xs (lay c)`. The boundary mask columns (degree `< 2 N lm`) live on layer `lm`, are opened at
`ζ` and `xs lm`, and are read by the numerator of every circuit at its current row; since
their values at the other layers' points enter the quotient values the verifier sees, the
simulator samples the mask on the union `MPts` of all layers' points read by some circuit.

## The FRI view

The reduced opening of layer `h` is `witW ch h …`, the batched DEEP polynomial of the columns
and slices of the circuits of layer `h` (and of the mask columns when `h = lm`). The top FRI
polynomial is `witW ch 0 … + rDeep R`; the layers `k.succ` are rolled in. The FRI part of the
view is `V G (fun k => W (k.succ))` for an arbitrary view map `V`, and the only property of
`V` used is `RollSim`: for `G` uniform on `ρ + maskQuot ζ (xs 0) · K[X]_{<e}` the law of the
view depends on the roll-in polynomials only through their values at the opened points of
their layers. This is the interface of `multiRoll_simulation` (with the roll-in polynomial of
height `h` rescaled as `W_h.comp (C s * X)`, `s = G ^ (1 - A)`, inside `V`, the agreement at
the layer's query positions being agreement of `W_h` at the points `xs h`).

## The theorem

`hiding_hvzk_heights`: for an honest witness, a well-formed batch, good challenges and a view
map satisfying `RollSim`, the honest view and the simulator's view have the same law.
The proof: resample the randomizer at the top (`randomizer_mask_simulation`); replace the top
residue and every rolled-in polynomial by the simulator's lifts (residue lemma at the top,
agreement at the opened points and `RollSim` for the roll-ins); identify the result with the
simulator applied to a uniform core.
-/

namespace Cryptix.CertiFRI.Zk.HidingHeights

open Cryptix.CertiFRI.Zk Polynomial Module
open Cryptix.CertiFRI.Zk.HidingMulti (numPolyM numAtM eval_coordPoly_quotM aeval_coordPoly_quot_eqM)
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-! ## Values of DEEP quotients at base points -/

section DeepEval

theorem eval_deepQuot_congr {f f' : F[X]} {z : K} {x : F} (hx : algebraMap F K x ≠ z)
    (hz : aeval z f = aeval z f') (hfx : f.eval x = f'.eval x) :
    (deepQuot f z).eval (algebraMap F K x) = (deepQuot f' z).eval (algebraMap F K x) := by
  have h1 := congrArg (eval (algebraMap F K x)) (X_sub_C_mul_deepQuot f z)
  have h2 := congrArg (eval (algebraMap F K x)) (X_sub_C_mul_deepQuot f' z)
  rw [eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_C, eval_map_algebraMap,
    aeval_algebraMap_apply, coe_aeval_eq_eval] at h1 h2
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  rw [h1, h2, hz, hfx]

/-- The batched DEEP polynomial at a base point `x` is determined by the values of the
columns at `ζ`, `z₂` and `x`, provided `x` is neither `ζ` nor `z₂`. -/
theorem eval_deepBatch_congr {ι κ : Type*} [Fintype ι] [Fintype κ] {ζ z₂ : K}
    (w₁ w₂ : ι → K) (μ : κ → K) {f f' : ι → F[X]} {c c' : κ → F[X]} {x : F}
    (hxζ : algebraMap F K x ≠ ζ) (hxz : algebraMap F K x ≠ z₂)
    (hfζ : ∀ i, aeval ζ (f i) = aeval ζ (f' i)) (hfz : ∀ i, aeval z₂ (f i) = aeval z₂ (f' i))
    (hfx : ∀ i, (f i).eval x = (f' i).eval x)
    (hcζ : ∀ k, aeval ζ (c k) = aeval ζ (c' k)) (hcx : ∀ k, (c k).eval x = (c' k).eval x) :
    (deepBatch ζ z₂ w₁ w₂ μ f c).eval (algebraMap F K x) =
      (deepBatch ζ z₂ w₁ w₂ μ f' c').eval (algebraMap F K x) := by
  unfold deepBatch
  rw [eval_add, eval_add, eval_finsetSum, eval_finsetSum, eval_finsetSum, eval_finsetSum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_add, eval_add, eval_mul, eval_mul, eval_mul, eval_mul,
      eval_deepQuot_congr hxζ (hfζ i) (hfx i), eval_deepQuot_congr hxz (hfz i) (hfx i)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_mul, eval_deepQuot_congr hxζ (hcζ k) (hcx k)]

end DeepEval

/-! ## The model -/

/-- Public data of a batch of `n` circuits on `R + 1` height layers. -/
structure HCircuit (F K : Type) [Field F] [Field K] [Algebra F K] (d n w S P R : ℕ) where
  /-- Trace height of each layer; layer `0` is the top. -/
  N : Fin (R + 1) → ℕ
  /-- Generator of the trace domain of each layer. -/
  g : Fin (R + 1) → F
  /-- The layer of each circuit. -/
  lay : Fin n → Fin (R + 1)
  /-- The layer of the boundary mask. -/
  lm : Fin (R + 1)
  /-- Denominator of the quotient of each circuit. -/
  Den : Fin n → F[X]
  /-- The constraint numerator of each circuit (current and next values of its columns,
  current values of the mask columns), with coefficients that may read the published
  accumulators. -/
  Num : Fin n → (Fin P → K) → MvPolynomial ((Fin w ⊕ Fin w) ⊕ (Fin P × Fin d)) K[X]
  /-- A basis of `K` over `F`. -/
  basis : Basis (Fin d) F K

variable {d n w S P R : ℕ}

/-- The challenges: `ζ`, the distinct query points of each layer, and the batching weights. -/
structure HChal (C : HCircuit F K d n w S P R) (WR : ℕ) where
  ζ : K
  mq : Fin (R + 1) → ℕ
  xs : (h : Fin (R + 1)) → Fin (mq h) → F
  wZ : Fin n × Fin w → K
  wZg : Fin n × Fin w → K
  wS : Fin n × (Fin S × Fin d) → K
  wM : Fin P × Fin d → K
  cR : Fin WR → K

variable {WR : ℕ}

/-- The prover's randomness apart from the randomizer: column blindings (at each circuit's
height), mask coefficients (at the mask height, doubled) and slice masks. -/
abbrev XRand (C : HCircuit F K d n w S P R) : Type :=
  (((c : Fin n) → Fin w → Fin (C.N (C.lay c)) → F) × (Fin P → Fin d → Fin (2 * C.N C.lm) → F)) ×
    ((c : Fin n) → Fin d → Fin (S - 1) → Fin (C.N (C.lay c)) → F)

/-- The prover's randomness. -/
abbrev Rand (C : HCircuit F K d n w S P R) (WR : ℕ) : Type :=
  XRand C × (Fin WR → Fin (2 * C.N 0) → F)

instance instFintypeXRand [Fintype F] (C : HCircuit F K d n w S P R) : Fintype (XRand C) := by
  haveI : Fintype ((c : Fin n) → Fin w → Fin (C.N (C.lay c)) → F) := inferInstance
  haveI : Fintype (Fin P → Fin d → Fin (2 * C.N C.lm) → F) := inferInstance
  haveI : Fintype ((c : Fin n) → Fin d → Fin (S - 1) → Fin (C.N (C.lay c)) → F) :=
    inferInstance
  unfold XRand
  infer_instance

instance instFintypeRand [Fintype F] (C : HCircuit F K d n w S P R) (WR : ℕ) :
    Fintype (Rand C WR) :=
  inferInstanceAs (Fintype (XRand C × (Fin WR → Fin (2 * C.N 0) → F)))

instance instNonemptyXRand (C : HCircuit F K d n w S P R) : Nonempty (XRand C) :=
  ⟨((fun _ _ _ => 0, fun _ _ _ => 0), fun _ _ _ _ => 0)⟩

instance instNonemptyRand (C : HCircuit F K d n w S P R) (WR : ℕ) : Nonempty (Rand C WR) :=
  ⟨(Classical.arbitrary (XRand C), fun _ _ => 0)⟩

/-- The randomizer openings. -/
abbrev Opn {C : HCircuit F K d n w S P R} (ch : HChal C WR) : Type :=
  (Fin WR → K) × (Fin WR → Fin (ch.mq 0) → F)

/-- The uniform vector of the masked direction of the top polynomial. -/
abbrev UVec {C : HCircuit F K d n w S P R} (ch : HChal C WR) : Type :=
  Fin (2 * C.N 0 - (finrank F K + ch.mq 0)) → K

/-- The opened values: columns, slices, masks, published accumulators. -/
abbrev Pre {C : HCircuit F K d n w S P R} (ch : HChal C WR) : Type :=
  ((c : Fin n) → Fin w → K × K × (Fin (ch.mq (C.lay c)) → F)) ×
    ((c : Fin n) → Fin S × Fin d → K × (Fin (ch.mq (C.lay c)) → F)) ×
    (Fin P → Fin d → K × (Fin (ch.mq C.lm) → F)) × (Fin P → K)

/-- What the verifier sees: the opened values, the randomizer openings, and the FRI part. -/
abbrev HView {C : HCircuit F K d n w S P R} (ch : HChal C WR) (β : Type) : Type :=
  Pre ch × Opn ch × β

/-- The committed columns. -/
noncomputable def cols (C : HCircuit F K d n w S P R) (t : Fin n → Fin w → F[X])
    (b : (c : Fin n) → Fin w → Fin (C.N (C.lay c)) → F) : Fin n → Fin w → F[X] :=
  fun c i => blindBase (C.N (C.lay c)) (t c i) (b c i)

/-- The mask columns. -/
noncomputable def masks {D : ℕ} (u : Fin P → Fin d → Fin D → F) : Fin P → Fin d → F[X] :=
  fun p j => polyOfFin (u p j)

/-- The published accumulators. -/
noncomputable def accs (C : HCircuit F K d n w S P R) (A₀ : Fin P → K)
    (U : Fin P → Fin d → F[X]) : Fin P → K :=
  fun p => A₀ p + ∑ j, (U p j).eval 1 • C.basis j

/-- The quotient of circuit `c`. -/
noncomputable def quot (C : HCircuit F K d n w S P R) (c : Fin n) (A : Fin P → K)
    (f : Fin w → F[X]) (U : Fin P → Fin d → F[X]) : K[X] :=
  numPolyM (C.g (C.lay c)) (C.Num c A) f (fun pj => U pj.1 pj.2) /ₘ
    (C.Den c).map (algebraMap F K)

/-- The blinded quotient slices of circuit `c`, at its own height. -/
noncomputable def slices (C : HCircuit F K d n w S P R) (c : Fin n) (A : Fin P → K)
    (f : Fin w → F[X]) (U : Fin P → Fin d → F[X])
    (ρ : Fin d → Fin (S - 1) → Fin (C.N (C.lay c)) → F) : Fin S × Fin d → F[X] :=
  fun sj => baseSlice (C.N (C.lay c)) S
    (sliceOf (C.N (C.lay c)) S (coordPoly C.basis sj.2 (quot C c A f U))) (ρ sj.2) sj.1

/-- The columns of a sample. -/
noncomputable def xCols (C : HCircuit F K d n w S P R) (t : Fin n → Fin w → F[X])
    (x : XRand C) : Fin n → Fin w → F[X] :=
  cols C t x.1.1

/-- The mask columns of a sample. -/
noncomputable def xMasks {C : HCircuit F K d n w S P R} (x : XRand C) : Fin P → Fin d → F[X] :=
  masks x.1.2

/-- The published accumulators of a sample. -/
noncomputable def xAcc (C : HCircuit F K d n w S P R) (A₀ : Fin P → K) (x : XRand C) :
    Fin P → K :=
  accs C A₀ (xMasks x)

/-- The slices of all circuits of a sample. -/
noncomputable def xSlices (C : HCircuit F K d n w S P R) (t : Fin n → Fin w → F[X])
    (A₀ : Fin P → K) (x : XRand C) : Fin n → Fin S × Fin d → F[X] :=
  fun c => slices C c (xAcc C A₀ x) (xCols C t x c) (xMasks x) (x.2 c)

/-- The successor `g h * ζ` of `ζ` on layer `h`. -/
def zg {C : HCircuit F K d n w S P R} (ch : HChal C WR) (h : Fin (R + 1)) : K :=
  algebraMap F K (C.g h) * ch.ζ

/-- The values at `ζ` and at the points of layer `h`. -/
noncomputable def ptView {C : HCircuit F K d n w S P R} (ch : HChal C WR) (h : Fin (R + 1))
    (p : F[X]) : K × (Fin (ch.mq h) → F) :=
  (aeval ch.ζ p, fun ℓ => p.eval (ch.xs h ℓ))

/-- The column openings. -/
noncomputable def colView {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (f : Fin n → Fin w → F[X]) : (c : Fin n) → Fin w → K × K × (Fin (ch.mq (C.lay c)) → F) :=
  fun c i => (aeval ch.ζ (f c i), aeval (zg ch (C.lay c)) (f c i),
    fun ℓ => (f c i).eval (ch.xs (C.lay c) ℓ))

/-- The slice openings. -/
noncomputable def sliceView {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (cs : Fin n → Fin S × Fin d → F[X]) :
    (c : Fin n) → Fin S × Fin d → K × (Fin (ch.mq (C.lay c)) → F) :=
  fun c sj => ptView ch (C.lay c) (cs c sj)

/-- The mask openings. -/
noncomputable def maskView {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (U : Fin P → Fin d → F[X]) : Fin P → Fin d → K × (Fin (ch.mq C.lm) → F) :=
  fun p j => ptView ch C.lm (U p j)

/-- The reduced opening of layer `h`: the batched DEEP polynomial of the columns and slices
of the circuits of layer `h`, and of the mask columns when `h` is the mask layer. -/
noncomputable def witW {C : HCircuit F K d n w S P R} (ch : HChal C WR) (h : Fin (R + 1))
    (f : Fin n → Fin w → F[X]) (cs : Fin n → Fin S × Fin d → F[X])
    (U : Fin P → Fin d → F[X]) : K[X] :=
  deepBatch ch.ζ (zg ch h) (fun ci : {ci : Fin n × Fin w // C.lay ci.1 = h} => ch.wZ ci.1)
    (fun ci => ch.wZg ci.1)
    (Sum.elim (fun ck : {ck : Fin n × (Fin S × Fin d) // C.lay ck.1 = h} => ch.wS ck.1)
      (fun pj : {_pj : Fin P × Fin d // C.lm = h} => ch.wM pj.1))
    (fun ci => f ci.1.1 ci.1.2)
    (Sum.elim (fun ck => cs ck.1.1 ck.1.2) (fun pj => U pj.1.1 pj.1.2))

/-- The opened values of a sample. -/
noncomputable def realPre (C : HCircuit F K d n w S P R) (ch : HChal C WR)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) (x : XRand C) : Pre ch :=
  (colView ch (xCols C t x), sliceView ch (xSlices C t A₀ x), maskView ch (xMasks x),
    xAcc C A₀ x)

/-- The reduced opening of layer `h` of a sample. -/
noncomputable def realW (C : HCircuit F K d n w S P R) (ch : HChal C WR)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) (x : XRand C) (h : Fin (R + 1)) : K[X] :=
  witW ch h (xCols C t x) (xSlices C t A₀ x) (xMasks x)

/-- **The view of the honest prover.** The FRI part is `V` applied to the top polynomial and
the rolled-in reduced openings. -/
noncomputable def realView {β : Type} (C : HCircuit F K d n w S P R) (ch : HChal C WR)
    (V : K[X] → (Fin R → K[X]) → β) (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K)
    (r : Rand C WR) : HView ch β :=
  (realPre C ch t A₀ r.1, rOpen ch.ζ (ch.xs 0) r.2,
    V (realW C ch t A₀ r.1 0 + rDeep ch.ζ ch.cR r.2) (fun k => realW C ch t A₀ r.1 k.succ))

/-! ## The roll-in interface -/

/-- The points of roll-in layer `k` at which the reduced openings must agree. -/
def rollPts {C : HCircuit F K d n w S P R} (ch : HChal C WR) (k : Fin R) : Set K :=
  Set.range fun ℓ => algebraMap F K (ch.xs k.succ ℓ)

/-- The degree bound of the reduced opening of roll-in layer `k`. -/
def rollDeg (C : HCircuit F K d n w S P R) (k : Fin R) : ℕ :=
  2 * C.N k.succ - 1

/-- **The roll-in simulation property** of an FRI view map `V`: for the top polynomial uniform
on `ρ + M' · K[X]_{<e}` (with `deg ρ < deg M'`), the law of the view does not change when the
rolled-in polynomials (of degrees `< nW k`) are replaced by polynomials agreeing with them on
the points `Pt k`. -/
def RollSim [Fintype K] {β : Type} (V : K[X] → (Fin R → K[X]) → β) (Pt : Fin R → Set K)
    (nW : Fin R → ℕ) (M' : K[X]) (e : ℕ) : Prop :=
  ∀ (ρ : K[X]) (W W' : Fin R → K[X]), ρ.degree < M'.degree →
    (∀ k, (W k).natDegree < nW k) → (∀ k, (W' k).natDegree < nW k) →
    (∀ k, ∀ s ∈ Pt k, (W k).eval s = (W' k).eval s) →
    ∀ v, unifMass (fun u : Fin e → K => V (ρ + M' * polyOfFin u) W) v =
      unifMass (fun u : Fin e → K => V (ρ + M' * polyOfFin u) W') v

/-! ## The simulator -/

/-- The base points of layer `h` and their successors. -/
noncomputable def ptSetL [DecidableEq F] {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (h : Fin (R + 1)) : Finset F :=
  Finset.univ.image (ch.xs h) ∪ Finset.univ.image (fun ℓ => C.g h * ch.xs h ℓ)

theorem mem_ptSetL_x [DecidableEq F] {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (h : Fin (R + 1)) (ℓ : Fin (ch.mq h)) : ch.xs h ℓ ∈ ptSetL ch h :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))

theorem mem_ptSetL_gx [DecidableEq F] {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (h : Fin (R + 1)) (ℓ : Fin (ch.mq h)) : C.g h * ch.xs h ℓ ∈ ptSetL ch h :=
  Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun ℓ => C.g h * ch.xs h ℓ) (Finset.mem_univ ℓ))

/-- The base points at which the mask is needed: its own layer's points and the points of the
layer of every circuit. -/
noncomputable def MPts [DecidableEq F] {C : HCircuit F K d n w S P R} (ch : HChal C WR) :
    Finset F :=
  Finset.univ.image (ch.xs C.lm) ∪
    Finset.univ.biUnion (fun c : Fin n => Finset.univ.image (ch.xs (C.lay c)))

theorem mem_MPts_lm [DecidableEq F] {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (ℓ : Fin (ch.mq C.lm)) : ch.xs C.lm ℓ ∈ MPts ch :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))

theorem mem_MPts_c [DecidableEq F] {C : HCircuit F K d n w S P R} (ch : HChal C WR) (c : Fin n)
    (ℓ : Fin (ch.mq (C.lay c))) : ch.xs (C.lay c) ℓ ∈ MPts ch :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨c, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)⟩)

/-- The simulator's uniform sample: column values (per circuit on its layer's `ptSetL`), mask
values at `ζ` and on `MPts` with the published accumulators, tail slice values, randomizer
openings and a vector. -/
abbrev HCore [DecidableEq F] {C : HCircuit F K d n w S P R} (ch : HChal C WR) : Type :=
  ((((c : Fin n) → Fin w → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) ×
      (Fin P → (Fin d → K × ({x // x ∈ MPts ch} → F)) × K)) ×
    ((c : Fin n) → Fin d → Fin (S - 1) → K × (Fin (ch.mq (C.lay c)) → F))) ×
    (Opn ch × UVec ch)

/-- The core sample space is finite. -/
noncomputable instance instFintypeHCore [DecidableEq F] [Fintype F] [Fintype K]
    {C : HCircuit F K d n w S P R} (ch : HChal C WR) : Fintype (HCore ch) := by
  haveI : Fintype ((c : Fin n) → Fin w → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) :=
    inferInstance
  haveI : Fintype (Fin P → (Fin d → K × ({x // x ∈ MPts ch} → F)) × K) := inferInstance
  haveI : Fintype ((c : Fin n) → Fin d → Fin (S - 1) → K × (Fin (ch.mq (C.lay c)) → F)) :=
    inferInstance
  haveI : Fintype (Opn ch) :=
    inferInstanceAs (Fintype ((Fin WR → K) × (Fin WR → Fin (ch.mq 0) → F)))
  haveI : Fintype (UVec ch) :=
    inferInstanceAs (Fintype (Fin (2 * C.N 0 - (finrank F K + ch.mq 0)) → K))
  unfold HCore
  infer_instance

/-- A base polynomial of degree `< N h` with given values at `ζ`, `g h * ζ` and the points of
layer `h`. -/
noncomputable def lift2 [Fintype F] {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (h : Fin (R + 1)) (v : K × K × (Fin (ch.mq h) → F)) : F[X] :=
  polyOfFin (Function.invFun (evalLin F ![ch.ζ, zg ch h] (ch.xs h) (C.N h))
    (![v.1, v.2.1], v.2.2))

/-- A base polynomial of degree `< N h` with given values at `ζ` and the points of layer
`h`. -/
noncomputable def lift1 [Fintype F] {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (h : Fin (R + 1)) (v : K × (Fin (ch.mq h) → F)) : F[X] :=
  polyOfFin (Function.invFun (evalLin F ![ch.ζ] (ch.xs h) (C.N h)) (![v.1], v.2))

/-- The simulator's reduced opening of layer `h`, from opened values only. -/
noncomputable def simW [Fintype F] {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (h : Fin (R + 1)) (q : Pre ch) : K[X] :=
  witW ch h (fun c i => lift2 ch (C.lay c) (q.1 c i)) (fun c sj => lift1 ch (C.lay c) (q.2.1 c sj))
    (fun p j => lift1 ch C.lm (q.2.2.1 p j))

/-- The simulator's FRI part: the top residue from lifted values, the masked direction, and the
lifted roll-ins. -/
noncomputable def simFri [Fintype F] {β : Type} {C : HCircuit F K d n w S P R}
    (ch : HChal C WR) (V : K[X] → (Fin R → K[X]) → β) (q : Pre ch) (o : Opn ch)
    (u : UVec ch) : β :=
  V ((simW ch 0 q + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ maskQuot ch.ζ (ch.xs 0) +
      maskQuot ch.ζ (ch.xs 0) * polyOfFin u) (fun k => simW ch k.succ q)

/-- The column openings of a core sample. -/
def coreCols [DecidableEq F] {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (core : HCore ch) : (c : Fin n) → Fin w → K × K × (Fin (ch.mq (C.lay c)) → F) :=
  fun c i => ((core.1.1.1 c i).1, (core.1.1.1 c i).2.1,
    fun ℓ => (core.1.1.1 c i).2.2 ⟨ch.xs (C.lay c) ℓ, mem_ptSetL_x ch _ ℓ⟩)

/-- The mask openings of a core sample. -/
def coreMask [DecidableEq F] {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (core : HCore ch) : Fin P → Fin d → K × (Fin (ch.mq C.lm) → F) :=
  fun p j => (((core.1.1.2 p).1 j).1, fun ℓ => ((core.1.1.2 p).1 j).2 ⟨ch.xs C.lm ℓ,
    mem_MPts_lm ch ℓ⟩)

/-- The published accumulators of a core sample. -/
def coreAcc [DecidableEq F] {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (core : HCore ch) : Fin P → K :=
  fun p => (core.1.1.2 p).2

/-- The slice openings of a core sample: slice `0` of each circuit from its quotient
relation. -/
noncomputable def coreSlices [DecidableEq F] [Fintype F] {C : HCircuit F K d n w S P R}
    (ch : HChal C WR) (core : HCore ch) :
    (c : Fin n) → Fin S × Fin d → K × (Fin (ch.mq (C.lay c)) → F) :=
  fun c sj =>
    if h : sj.1.val = 0 then
      (aeval ch.ζ (coordPoly C.basis sj.2
          (numPolyM (C.g (C.lay c)) (C.Num c (coreAcc ch core))
              (fun i => lift2 ch (C.lay c) (coreCols ch core c i))
              (fun pj => lift1 ch C.lm (coreMask ch core pj.1 pj.2)) *
            (denInv ch.ζ (C.Den c)).map (algebraMap F K))) -
        ∑ s : Fin (S - 1), ch.ζ ^ ((s.val + 1) * C.N (C.lay c)) * (core.1.2 c sj.2 s).1,
       fun ℓ => C.basis.repr (numAtM (C.Num c (coreAcc ch core)) (ch.xs (C.lay c) ℓ)
            (fun i => (coreCols ch core c i).2.2 ℓ)
            (fun i => (core.1.1.1 c i).2.2
              ⟨C.g (C.lay c) * ch.xs (C.lay c) ℓ, mem_ptSetL_gx ch _ ℓ⟩)
            (fun pj => ((core.1.1.2 pj.1).1 pj.2).2 ⟨ch.xs (C.lay c) ℓ, mem_MPts_c ch c ℓ⟩) *
            (algebraMap F K ((C.Den c).eval (ch.xs (C.lay c) ℓ)))⁻¹) sj.2 -
          ∑ s : Fin (S - 1), ch.xs (C.lay c) ℓ ^ ((s.val + 1) * C.N (C.lay c)) *
            (core.1.2 c sj.2 s).2 ℓ)
    else core.1.2 c sj.2 ⟨sj.1.val - 1, by omega⟩

/-- The opened values of a core sample. -/
noncomputable def corePre [DecidableEq F] [Fintype F] {C : HCircuit F K d n w S P R}
    (ch : HChal C WR) (core : HCore ch) : Pre ch :=
  (coreCols ch core, coreSlices ch core, coreMask ch core, coreAcc ch core)

/-- **The simulator.** -/
noncomputable def assemble [DecidableEq F] [Fintype F] {β : Type} {C : HCircuit F K d n w S P R}
    (ch : HChal C WR) (V : K[X] → (Fin R → K[X]) → β) (core : HCore ch) : HView ch β :=
  (corePre ch core, core.2.1, simFri ch V (corePre ch core) core.2.1 core.2.2)

/-! ## Hypotheses -/

/-- The honest witness. -/
structure HHonest (C : HCircuit F K d n w S P R) (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) :
    Prop where
  tdeg : ∀ c i, (t c i).natDegree < C.N (C.lay c)
  dvd : ∀ (b : (c : Fin n) → Fin w → Fin (C.N (C.lay c)) → F)
    (u : Fin P → Fin d → Fin (2 * C.N C.lm) → F) c,
    (C.Den c).map (algebraMap F K) ∣
      numPolyM (C.g (C.lay c)) (C.Num c (accs C A₀ (masks u))) (cols C t b c)
        (fun pj => masks u pj.1 pj.2)
  qdeg : ∀ (b : (c : Fin n) → Fin w → Fin (C.N (C.lay c)) → F)
    (u : Fin P → Fin d → Fin (2 * C.N C.lm) → F) c,
    (quot C c (accs C A₀ (masks u)) (cols C t b c) (masks u)).degree <
      ((S * C.N (C.lay c) : ℕ) : WithBot ℕ)

/-- Conditions on the public batch. -/
structure HShapeOk (C : HCircuit F K d n w S P R) : Prop where
  prime : (finrank F K).Prime
  denMonic : ∀ c, (C.Den c).Monic
  S_pos : 1 ≤ S
  N_pos : ∀ h, 0 < C.N h
  g_ne : ∀ h, C.g h ≠ 0
  g_pow : ∀ h k, 1 ≤ k → k ≤ finrank F K → C.g h ^ k ≠ 1
  g_N : ∀ h, C.g h ^ C.N h = 1

/-- Good challenges, layer by layer, and the mask count. -/
structure HGood [DecidableEq F] (C : HCircuit F K d n w S P R) (ch : HChal C WR) : Prop where
  ζ_out : ch.ζ ∉ (algebraMap F K).range
  ζ_N : ∀ h, ch.ζ ^ C.N h ≠ 1
  xs_inj : ∀ h, Function.Injective (ch.xs h)
  xs_N : ∀ h ℓ, ch.xs h ℓ ^ C.N h ≠ 1
  den_ζ : ∀ c, aeval ch.ζ (C.Den c) ≠ 0
  den_x : ∀ c ℓ, (C.Den c).eval (ch.xs (C.lay c) ℓ) ≠ 0
  span : Submodule.span F (Set.range ch.cR) = ⊤
  count : ∀ h, 2 * finrank F K + (ptSetL ch h).card ≤ C.N h
  one_nmem : (1 : F) ∉ MPts ch
  mask_count : finrank F K + (MPts ch).card + 1 ≤ 2 * C.N C.lm

/-! ## Auxiliary facts -/

section Proofs

variable {C : HCircuit F K d n w S P R} {ch : HChal C WR}

theorem HShapeOk.two_le (hC : HShapeOk C) : 2 ≤ finrank F K := hC.prime.two_le

theorem HGood.ζ_ne_zero [DecidableEq F] (hG : HGood C ch) : ch.ζ ≠ 0 :=
  fun h => hG.ζ_out ⟨0, by simp [h]⟩

theorem HGood.natDegree_minpoly [DecidableEq F] [Fintype K] (hC : HShapeOk C)
    (hG : HGood C ch) : (minpoly F ch.ζ).natDegree = finrank F K :=
  natDegree_minpoly_of_prime hC.prime hG.ζ_out

theorem HGood.zg_out [DecidableEq F] (hC : HShapeOk C) (hG : HGood C ch) (h : Fin (R + 1)) :
    zg ch h ∉ (algebraMap F K).range :=
  mul_not_mem_range (hC.g_ne h) hG.ζ_out

theorem HGood.pair_natDegree [DecidableEq F] [Fintype K] (hC : HShapeOk C) (hG : HGood C ch)
    (h : Fin (R + 1)) : ∀ i, (minpoly F (![ch.ζ, zg ch h] i)).natDegree = finrank F K := by
  intro i
  fin_cases i
  · exact natDegree_minpoly_of_prime hC.prime hG.ζ_out
  · exact natDegree_minpoly_of_prime hC.prime (hG.zg_out hC h)

theorem HGood.pair_ne [DecidableEq F] [Fintype K] (hC : HShapeOk C) (hG : HGood C ch)
    (h : Fin (R + 1)) :
    ∀ i i', i ≠ i' → minpoly F (![ch.ζ, zg ch h] i) ≠ minpoly F (![ch.ζ, zg ch h] i') := by
  intro i i' hii'
  fin_cases i <;> fin_cases i'
  · exact absurd rfl hii'
  · exact minpoly_mul_ne hG.ζ_ne_zero (hC.g_ne h) (hC.g_pow h)
  · exact (minpoly_mul_ne hG.ζ_ne_zero (hC.g_ne h) (hC.g_pow h)).symm
  · exact absurd rfl hii'

theorem HGood.m_le_card [DecidableEq F] (hG : HGood C ch) (h : Fin (R + 1)) :
    ch.mq h ≤ (ptSetL ch h).card := by
  calc ch.mq h = (Finset.univ.image (ch.xs h)).card := by
        rw [Finset.card_image_of_injective _ (hG.xs_inj h), Finset.card_univ, Fintype.card_fin]
    _ ≤ (ptSetL ch h).card := Finset.card_le_card Finset.subset_union_left

theorem HGood.surj2 [DecidableEq F] [Fintype F] [Fintype K] (hC : HShapeOk C)
    (hG : HGood C ch) (h : Fin (R + 1)) :
    Function.Surjective (evalLin F ![ch.ζ, zg ch h] (ch.xs h) (C.N h)) :=
  evalLin_surjective hC.two_le (hG.pair_natDegree hC h) (hG.pair_ne hC h) (hG.xs_inj h)
    (by have := hG.count h; have := hG.m_le_card h; omega)

theorem HGood.surj1 [DecidableEq F] [Fintype F] [Fintype K] (hC : HShapeOk C)
    (hG : HGood C ch) (h : Fin (R + 1)) :
    Function.Surjective (evalLin F ![ch.ζ] (ch.xs h) (C.N h)) :=
  evalLin_surjective hC.two_le (fun i => by fin_cases i; exact hG.natDegree_minpoly hC)
    (fun i i' h => absurd (Subsingleton.elim i i') h) (hG.xs_inj h)
    (by have := hG.count h; have := hG.m_le_card h; omega)

theorem lift2_spec [Fintype F] {h : Fin (R + 1)}
    (hsurj : Function.Surjective (evalLin F ![ch.ζ, zg ch h] (ch.xs h) (C.N h)))
    (v : K × K × (Fin (ch.mq h) → F)) :
    aeval ch.ζ (lift2 ch h v) = v.1 ∧ aeval (zg ch h) (lift2 ch h v) = v.2.1 ∧
      ∀ ℓ, (lift2 ch h v).eval (ch.xs h ℓ) = v.2.2 ℓ := by
  have hh := Function.invFun_eq (hsurj (![v.1, v.2.1], v.2.2))
  rw [evalLin_apply] at hh
  have h1 := congrFun (congrArg Prod.fst hh) 0
  have h2 := congrFun (congrArg Prod.fst hh) 1
  have h3 := congrArg Prod.snd hh
  refine ⟨?_, ?_, fun ℓ => ?_⟩
  · simpa [lift2] using h1
  · simpa [lift2] using h2
  · simpa [lift2] using congrFun h3 ℓ

theorem lift1_spec [Fintype F] {h : Fin (R + 1)}
    (hsurj : Function.Surjective (evalLin F ![ch.ζ] (ch.xs h) (C.N h)))
    (v : K × (Fin (ch.mq h) → F)) :
    aeval ch.ζ (lift1 ch h v) = v.1 ∧ ∀ ℓ, (lift1 ch h v).eval (ch.xs h ℓ) = v.2 ℓ := by
  have hh := Function.invFun_eq (hsurj (![v.1], v.2))
  rw [evalLin_apply] at hh
  have h1 := congrFun (congrArg Prod.fst hh) 0
  have h3 := congrArg Prod.snd hh
  refine ⟨?_, fun ℓ => ?_⟩
  · simpa [lift1] using h1
  · simpa [lift1] using congrFun h3 ℓ

/-- The lift of a column agrees with it at `ζ`, at `g h * ζ` and at the points of layer `h`
when its layer is `h`. -/
theorem lift2_agree [DecidableEq F] [Fintype F] [Fintype K] (hC : HShapeOk C) (hG : HGood C ch)
    {h' h : Fin (R + 1)} (hh : h' = h) (f : F[X]) :
    aeval ch.ζ (lift2 ch h' (aeval ch.ζ f, aeval (zg ch h') f, fun ℓ => f.eval (ch.xs h' ℓ))) =
        aeval ch.ζ f ∧
      aeval (zg ch h)
          (lift2 ch h' (aeval ch.ζ f, aeval (zg ch h') f, fun ℓ => f.eval (ch.xs h' ℓ))) =
        aeval (zg ch h) f ∧
      ∀ ℓ, (lift2 ch h' (aeval ch.ζ f, aeval (zg ch h') f, fun ℓ => f.eval (ch.xs h' ℓ))).eval
        (ch.xs h ℓ) = f.eval (ch.xs h ℓ) := by
  subst hh
  exact lift2_spec (hG.surj2 hC h') _

/-- The lift of a slice or mask column agrees with it at `ζ` and at the points of layer `h`
when its layer is `h`. -/
theorem lift1_agree [DecidableEq F] [Fintype F] [Fintype K] (hC : HShapeOk C) (hG : HGood C ch)
    {h' h : Fin (R + 1)} (hh : h' = h) (p : F[X]) :
    aeval ch.ζ (lift1 ch h' (ptView ch h' p)) = aeval ch.ζ p ∧
      ∀ ℓ, (lift1 ch h' (ptView ch h' p)).eval (ch.xs h ℓ) = p.eval (ch.xs h ℓ) := by
  subst hh
  exact lift1_spec (hG.surj1 hC h') _

/-- Degree bound for a reduced opening of layer `h`. -/
theorem natDegree_witW_lt (hC : HShapeOk C) (h : Fin (R + 1)) {f : Fin n → Fin w → F[X]}
    {cs : Fin n → Fin S × Fin d → F[X]} {U : Fin P → Fin d → F[X]}
    (hf : ∀ c i, (f c i).natDegree < 2 * C.N (C.lay c))
    (hcs : ∀ c sj, (cs c sj).natDegree < 2 * C.N (C.lay c))
    (hU : ∀ p j, (U p j).natDegree < 2 * C.N C.lm) :
    (witW ch h f cs U).natDegree < 2 * C.N h - 1 := by
  have hb := Hiding.natDegree_deepBatch_le (n := 2 * C.N h) ch.ζ (zg ch h)
    (fun ci : {ci : Fin n × Fin w // C.lay ci.1 = h} => ch.wZ ci.1) (fun ci => ch.wZg ci.1)
    (Sum.elim (fun ck : {ck : Fin n × (Fin S × Fin d) // C.lay ck.1 = h} => ch.wS ck.1)
      (fun pj : {_pj : Fin P × Fin d // C.lm = h} => ch.wM pj.1))
    (fun ci => f ci.1.1 ci.1.2)
    (Sum.elim (fun ck => cs ck.1.1 ck.1.2) (fun pj => U pj.1.1 pj.1.2))
    (fun ci => by have := hf ci.1.1 ci.1.2; rwa [ci.2] at this)
    (by
      rintro (ck | pj)
      · have := hcs ck.1.1 ck.1.2
        rwa [ck.2] at this
      · exact lt_of_lt_of_le (hU pj.1.1 pj.1.2) (by rw [pj.2]))
  have := hC.N_pos h
  exact lt_of_le_of_lt hb (by omega)

end Proofs

/-! ## The hybrids and the proof -/

section Main

variable [DecidableEq F] [Fintype F] [Fintype K] {β : Type} {C : HCircuit F K d n w S P R}
  {ch : HChal C WR} {V : K[X] → (Fin R → K[X]) → β} {t : Fin n → Fin w → F[X]}
  {A₀ : Fin P → K}

/-- The randomness of the hybrids: the randomizer columns are replaced by their openings and a
uniform vector. -/
abbrev HRand {C : HCircuit F K d n w S P R} (ch : HChal C WR) : Type :=
  XRand C × (Opn ch × UVec ch)

/-- First hybrid: the top polynomial resampled from its residue modulo `M'`. -/
noncomputable def hyb1 (C : HCircuit F K d n w S P R) (ch : HChal C WR)
    (V : K[X] → (Fin R → K[X]) → β) (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K)
    (p : HRand ch) : HView ch β :=
  (realPre C ch t A₀ p.1, p.2.1,
    V ((realW C ch t A₀ p.1 0 + maskShift ch.ζ (ch.xs 0) ch.cR p.2.1) %ₘ maskQuot ch.ζ (ch.xs 0) +
        maskQuot ch.ζ (ch.xs 0) * polyOfFin p.2.2) (fun k => realW C ch t A₀ p.1 k.succ))

/-- Second hybrid: the FRI part computed by the simulator from the opened values. -/
noncomputable def hyb2 (C : HCircuit F K d n w S P R) (ch : HChal C WR)
    (V : K[X] → (Fin R → K[X]) → β) (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K)
    (p : HRand ch) : HView ch β :=
  (realPre C ch t A₀ p.1, p.2.1, simFri ch V (realPre C ch t A₀ p.1) p.2.1 p.2.2)

omit [DecidableEq F] [Fintype F] [Fintype K] in
theorem natDegree_realW_lt (hC : HShapeOk C) (hon : HHonest C t A₀) (x : XRand C)
    (h : Fin (R + 1)) : (realW C ch t A₀ x h).natDegree < 2 * C.N h - 1 :=
  natDegree_witW_lt hC h
    (fun c i => Hiding.natDegree_blindBase_lt (hC.N_pos _) (hon.tdeg c i) _)
    (fun c sj => Hiding.natDegree_baseSlice_lt (hC.N_pos _) _
      (fun s => degree_sliceOf_lt _ _ _ _) _ _)
    (fun p j => natDegree_polyOfFin_lt (by have := hC.N_pos C.lm; omega) _)

omit [DecidableEq F] [Fintype K] in
theorem natDegree_simW_lt (hC : HShapeOk C) (q : Pre ch) (h : Fin (R + 1)) :
    (simW ch h q).natDegree < 2 * C.N h - 1 :=
  natDegree_witW_lt hC h
    (fun c i => by
      have := natDegree_polyOfFin_lt (hC.N_pos (C.lay c)) (Function.invFun
        (evalLin F ![ch.ζ, zg ch (C.lay c)] (ch.xs (C.lay c)) (C.N (C.lay c)))
        (![(q.1 c i).1, (q.1 c i).2.1], (q.1 c i).2.2))
      exact lt_of_lt_of_le this (by omega))
    (fun c sj => by
      have := natDegree_polyOfFin_lt (hC.N_pos (C.lay c)) (Function.invFun
        (evalLin F ![ch.ζ] (ch.xs (C.lay c)) (C.N (C.lay c)))
        (![(q.2.1 c sj).1], (q.2.1 c sj).2))
      exact lt_of_lt_of_le this (by omega))
    (fun p j => by
      have := natDegree_polyOfFin_lt (hC.N_pos C.lm) (Function.invFun
        (evalLin F ![ch.ζ] (ch.xs C.lm) (C.N C.lm)) (![(q.2.2.1 p j).1], (q.2.2.1 p j).2))
      exact lt_of_lt_of_le this (by omega))

/-- **Step 1.** Randomizer resampling at the top. -/
theorem real_eq_hyb1 (hC : HShapeOk C) (hG : HGood C ch) (hon : HHonest C t A₀)
    (y : HView ch β) :
    unifMass (realView C ch V t A₀) y = unifMass (hyb1 C ch V t A₀) y := by
  let Φ : XRand C → Opn ch × K[X] → HView ch β := fun x oG =>
    (realPre C ch t A₀ x, oG.1, V oG.2 (fun k => realW C ch t A₀ x k.succ))
  let H : XRand C → (Fin WR → Fin (2 * C.N 0) → F) → HView ch β := fun x Rr =>
    Φ x (rOpen ch.ζ (ch.xs 0) Rr, realW C ch t A₀ x 0 + rDeep ch.ζ ch.cR Rr)
  let H' : XRand C → Opn ch × UVec ch → HView ch β := fun x ou =>
    Φ x (ou.1, (realW C ch t A₀ x 0 + maskShift ch.ζ (ch.xs 0) ch.cR ou.1) %ₘ
      maskQuot ch.ζ (ch.xs 0) + maskQuot ch.ζ (ch.xs 0) * polyOfFin ou.2)
  have e1 : realView C ch V t A₀ = fun p => H p.1 p.2 := rfl
  have e2 : hyb1 C ch V t A₀ = fun p => H' p.1 p.2 := rfl
  rw [e1, e2]
  have hD : finrank F K + ch.mq 0 + 1 ≤ 2 * C.N 0 := by
    have := hG.count 0; have := hG.m_le_card 0; have := hC.N_pos 0; omega
  refine unifMass_prod_congr H H' (fun x z => ?_) y
  have key := fun z' => randomizer_mask_simulation (D := 2 * C.N 0) (c := ch.cR) hC.two_le
    (hG.natDegree_minpoly hC) (hG.xs_inj 0) hG.span hD (realW C ch t A₀ x 0)
    (natDegree_realW_lt hC hon x 0) z'
  exact unifMass_comp_eq_of_eq' key (Φ x) z

/-- The top residue of the honest reduced opening equals that of the simulator's lift. -/
theorem top_residue (hC : HShapeOk C) (hG : HGood C ch) (x : XRand C) (o : Opn ch) :
    (realW C ch t A₀ x 0 + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ maskQuot ch.ζ (ch.xs 0) =
      (simW ch 0 (realPre C ch t A₀ x) + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
        maskQuot ch.ζ (ch.xs 0) := by
  apply modByMonic_eq_of_dvd_sub (maskQuot_monic _ _)
  rw [add_sub_add_right_eq_sub]
  refine maskQuot_dvd_deepBatch_sub hC.two_le (hG.natDegree_minpoly hC) (hG.xs_inj 0)
    (eval_maskQuot_ne_zero (aeval_mul_minpoly_ne_zero hG.ζ_ne_zero (hC.g_ne 0) (hC.g_pow 0))
      (hG.zg_out hC 0)) _ _ _
    (fun ci => (lift2_agree hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).1.symm)
    (fun ci => (lift2_agree hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).2.1.symm)
    (fun ci ℓ => ((lift2_agree hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).2.2 ℓ).symm) ?_ ?_
  · rintro (ck | pj)
    · exact (lift1_agree hC hG ck.2 (xSlices C t A₀ x ck.1.1 ck.1.2)).1.symm
    · exact (lift1_agree hC hG pj.2 (xMasks x pj.1.1 pj.1.2)).1.symm
  · rintro (ck | pj) ℓ
    · exact ((lift1_agree hC hG ck.2 (xSlices C t A₀ x ck.1.1 ck.1.2)).2 ℓ).symm
    · exact ((lift1_agree hC hG pj.2 (xMasks x pj.1.1 pj.1.2)).2 ℓ).symm

/-- The honest reduced opening of a roll-in layer agrees with the simulator's lift at the
points of that layer. -/
theorem roll_agree (hC : HShapeOk C) (hG : HGood C ch) (x : XRand C) (h : Fin (R + 1))
    (ℓ : Fin (ch.mq h)) :
    (realW C ch t A₀ x h).eval (algebraMap F K (ch.xs h ℓ)) =
      (simW ch h (realPre C ch t A₀ x)).eval (algebraMap F K (ch.xs h ℓ)) := by
  have hxζ : algebraMap F K (ch.xs h ℓ) ≠ ch.ζ := fun he => hG.ζ_out ⟨_, he⟩
  have hxz : algebraMap F K (ch.xs h ℓ) ≠ zg ch h := fun he => hG.zg_out hC h ⟨_, he⟩
  refine eval_deepBatch_congr _ _ _ hxζ hxz
    (fun ci => (lift2_agree hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).1.symm)
    (fun ci => (lift2_agree hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).2.1.symm)
    (fun ci => ((lift2_agree hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).2.2 ℓ).symm) ?_ ?_
  · rintro (ck | pj)
    · exact (lift1_agree hC hG ck.2 (xSlices C t A₀ x ck.1.1 ck.1.2)).1.symm
    · exact (lift1_agree hC hG pj.2 (xMasks x pj.1.1 pj.1.2)).1.symm
  · rintro (ck | pj)
    · exact ((lift1_agree hC hG ck.2 (xSlices C t A₀ x ck.1.1 ck.1.2)).2 ℓ).symm
    · exact ((lift1_agree hC hG pj.2 (xMasks x pj.1.1 pj.1.2)).2 ℓ).symm

/-- **Step 2.** The FRI part may be computed from the opened values. -/
theorem hyb1_eq_hyb2 (hC : HShapeOk C) (hG : HGood C ch) (hon : HHonest C t A₀)
    (hRoll : RollSim V (rollPts ch) (rollDeg C) (maskQuot ch.ζ (ch.xs 0))
      (2 * C.N 0 - (finrank F K + ch.mq 0)))
    (y : HView ch β) :
    unifMass (hyb1 C ch V t A₀) y = unifMass (hyb2 C ch V t A₀) y := by
  let H1 : XRand C → Opn ch → UVec ch → HView ch β := fun x o u =>
    (realPre C ch t A₀ x, o,
      V ((realW C ch t A₀ x 0 + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ maskQuot ch.ζ (ch.xs 0) +
        maskQuot ch.ζ (ch.xs 0) * polyOfFin u) (fun k => realW C ch t A₀ x k.succ))
  let H2 : XRand C → Opn ch → UVec ch → HView ch β := fun x o u =>
    (realPre C ch t A₀ x, o, simFri ch V (realPre C ch t A₀ x) o u)
  let G1 : XRand C → Opn ch × UVec ch → HView ch β := fun x ou => H1 x ou.1 ou.2
  let G2 : XRand C → Opn ch × UVec ch → HView ch β := fun x ou => H2 x ou.1 ou.2
  have e1 : hyb1 C ch V t A₀ = fun p => G1 p.1 p.2 := rfl
  have e2 : hyb2 C ch V t A₀ = fun p => G2 p.1 p.2 := rfl
  rw [e1, e2]
  refine unifMass_prod_congr G1 G2 (fun x z => ?_) y
  have g1 : G1 x = fun ou => H1 x ou.1 ou.2 := rfl
  have g2 : G2 x = fun ou => H2 x ou.1 ou.2 := rfl
  rw [g1, g2]
  refine unifMass_prod_congr (H1 x) (H2 x) (fun o z' => ?_) z
  let Ψ : β → HView ch β := fun v => (realPre C ch t A₀ x, o, v)
  have hρ := top_residue (t := t) (A₀ := A₀) hC hG x o
  have f1 : H1 x o = Ψ ∘ fun u : UVec ch =>
      V ((simW ch 0 (realPre C ch t A₀ x) + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
          maskQuot ch.ζ (ch.xs 0) + maskQuot ch.ζ (ch.xs 0) * polyOfFin u)
        (fun k => realW C ch t A₀ x k.succ) := by
    funext u
    show (realPre C ch t A₀ x, o, V ((realW C ch t A₀ x 0 + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
        maskQuot ch.ζ (ch.xs 0) + maskQuot ch.ζ (ch.xs 0) * polyOfFin u)
        (fun k => realW C ch t A₀ x k.succ)) = (realPre C ch t A₀ x, o, V
        ((simW ch 0 (realPre C ch t A₀ x) + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
          maskQuot ch.ζ (ch.xs 0) + maskQuot ch.ζ (ch.xs 0) * polyOfFin u)
        (fun k => realW C ch t A₀ x k.succ))
    rw [hρ]
  have f2 : H2 x o = Ψ ∘ fun u : UVec ch =>
      V ((simW ch 0 (realPre C ch t A₀ x) + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
          maskQuot ch.ζ (ch.xs 0) + maskQuot ch.ζ (ch.xs 0) * polyOfFin u)
        (fun k => simW ch k.succ (realPre C ch t A₀ x)) := rfl
  rw [f1, f2]
  have hdeg : ((simW ch 0 (realPre C ch t A₀ x) + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
      maskQuot ch.ζ (ch.xs 0)).degree < (maskQuot ch.ζ (ch.xs 0)).degree :=
    degree_modByMonic_lt _ (maskQuot_monic _ _)
  have key := hRoll _ (fun k => realW C ch t A₀ x k.succ)
    (fun k => simW ch k.succ (realPre C ch t A₀ x)) hdeg
    (fun k => natDegree_realW_lt hC hon x k.succ) (fun k => natDegree_simW_lt hC _ k.succ)
    (fun k s hs => by
      obtain ⟨ℓ, rfl⟩ := hs
      exact roll_agree hC hG x k.succ ℓ)
  exact unifMass_comp_eq_of_eq' key Ψ z'

/-- The column values of the core sample determined by the blindings. -/
noncomputable def colCore (C : HCircuit F K d n w S P R) (ch : HChal C WR)
    (t : Fin n → Fin w → F[X]) (b : (c : Fin n) → Fin w → Fin (C.N (C.lay c)) → F) :
    (c : Fin n) → Fin w → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F) :=
  fun c i => (aeval ch.ζ (cols C t b c i), aeval (zg ch (C.lay c)) (cols C t b c i),
    fun x => (cols C t b c i).eval x.1)

/-- The mask values and published accumulators determined by the mask coefficients. -/
noncomputable def maskCore (C : HCircuit F K d n w S P R) (ch : HChal C WR) (A₀ : Fin P → K)
    (u : Fin P → Fin d → Fin (2 * C.N C.lm) → F) :
    Fin P → (Fin d → K × ({x // x ∈ MPts ch} → F)) × K :=
  fun p => (fun j => (aeval ch.ζ (masks u p j), fun x => (masks u p j).eval x.1),
    accs C A₀ (masks u) p)

/-- The tail slice values determined by a sample. -/
noncomputable def tailCore (C : HCircuit F K d n w S P R) (ch : HChal C WR)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K)
    (bu : ((c : Fin n) → Fin w → Fin (C.N (C.lay c)) → F) ×
      (Fin P → Fin d → Fin (2 * C.N C.lm) → F))
    (ρ : (c : Fin n) → Fin d → Fin (S - 1) → Fin (C.N (C.lay c)) → F) :
    (c : Fin n) → Fin d → Fin (S - 1) → K × (Fin (ch.mq (C.lay c)) → F) :=
  fun c j s => ptView ch (C.lay c)
    (xSlices C t A₀ (bu, ρ) c (⟨s.val + 1, by have := s.isLt; omega⟩, j))

/-- The core sample a hybrid sample determines. -/
noncomputable def coreHyb (C : HCircuit F K d n w S P R) (ch : HChal C WR)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) (p : HRand ch) : HCore ch :=
  (((colCore C ch t p.1.1.1, maskCore C ch A₀ p.1.1.2), tailCore C ch t A₀ p.1.1 p.1.2), p.2)

omit [DecidableEq F] [Fintype F] [Fintype K] in
theorem quot_mul_den (hC : HShapeOk C) (hon : HHonest C t A₀) (x : XRand C) (c : Fin n) :
    quot C c (xAcc C A₀ x) (xCols C t x c) (xMasks x) * (C.Den c).map (algebraMap F K) =
      numPolyM (C.g (C.lay c)) (C.Num c (xAcc C A₀ x)) (xCols C t x c)
        (fun pj => xMasks x pj.1 pj.2) := by
  obtain ⟨q, hq⟩ := hon.dvd x.1.1 x.1.2 c
  have hmon := (hC.denMonic c).map (algebraMap F K)
  unfold quot
  change numPolyM (C.g (C.lay c)) (C.Num c (xAcc C A₀ x)) (xCols C t x c)
    (fun pj => xMasks x pj.1 pj.2) = _ at hq
  rw [hq, mul_divByMonic_cancel_left _ hmon, mul_comm]

theorem coreSlices_coreHyb (hC : HShapeOk C) (hG : HGood C ch) (hon : HHonest C t A₀)
    (p : HRand ch) :
    coreSlices ch (coreHyb C ch t A₀ p) = sliceView ch (xSlices C t A₀ p.1) := by
  funext c sj
  obtain ⟨s, j⟩ := sj
  have hQ := quot_mul_den hC hon p.1 c
  have hq : (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1)).degree <
      ((S * C.N (C.lay c) : ℕ) : WithBot ℕ) := hon.qdeg p.1.1.1 p.1.1.2 c
  have hsum := sum_sliceOf_eq (C.N (C.lay c)) S (Hiding.degree_coordPoly_lt C.basis j hq)
  have hl := lift2_spec (hG.surj2 hC (C.lay c))
  have hl1 := lift1_spec (hG.surj1 hC C.lm)
  by_cases h : s.val = 0
  · have hs : s = ⟨0, hC.S_pos⟩ := Fin.ext h
    subst hs
    have hc : coreSlices ch (coreHyb C ch t A₀ p) c (⟨0, hC.S_pos⟩, j) =
        (aeval ch.ζ (coordPoly C.basis j
            (numPolyM (C.g (C.lay c)) (C.Num c (xAcc C A₀ p.1))
                (fun i => lift2 ch (C.lay c) (colView ch (xCols C t p.1) c i))
                (fun pj => lift1 ch C.lm (maskView ch (xMasks p.1) pj.1 pj.2)) *
              (denInv ch.ζ (C.Den c)).map (algebraMap F K))) -
          ∑ s : Fin (S - 1), ch.ζ ^ ((s.val + 1) * C.N (C.lay c)) *
            aeval ch.ζ (xSlices C t A₀ p.1 c (⟨s.val + 1, by omega⟩, j)),
         fun ℓ => C.basis.repr (numAtM (C.Num c (xAcc C A₀ p.1)) (ch.xs (C.lay c) ℓ)
              (fun i => (xCols C t p.1 c i).eval (ch.xs (C.lay c) ℓ))
              (fun i => (xCols C t p.1 c i).eval (C.g (C.lay c) * ch.xs (C.lay c) ℓ))
              (fun pj => (xMasks p.1 pj.1 pj.2).eval (ch.xs (C.lay c) ℓ)) *
              (algebraMap F K ((C.Den c).eval (ch.xs (C.lay c) ℓ)))⁻¹) j -
            ∑ s : Fin (S - 1), ch.xs (C.lay c) ℓ ^ ((s.val + 1) * C.N (C.lay c)) *
              (xSlices C t A₀ p.1 c (⟨s.val + 1, by omega⟩, j)).eval (ch.xs (C.lay c) ℓ)) := by
      unfold coreSlices
      rw [dite_eq_left (show (⟨0, hC.S_pos⟩ : Fin S).val = 0 from rfl)]
      rfl
    rw [hc]
    refine Prod.ext ?_ (funext fun ℓ => ?_)
    · change _ = aeval ch.ζ (baseSlice (C.N (C.lay c)) S (sliceOf (C.N (C.lay c)) S
        (coordPoly C.basis j (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1))))
          (p.1.2 c j) ⟨0, _⟩)
      rw [aeval_baseSlice_zero (C.N (C.lay c)) S hC.S_pos]
      have hA : aeval ch.ζ (coordPoly C.basis j
            (numPolyM (C.g (C.lay c)) (C.Num c (xAcc C A₀ p.1))
                (fun i => lift2 ch (C.lay c) (colView ch (xCols C t p.1) c i))
                (fun pj => lift1 ch C.lm (maskView ch (xMasks p.1) pj.1 pj.2)) *
              (denInv ch.ζ (C.Den c)).map (algebraMap F K))) =
          ∑ s : Fin S, ch.ζ ^ (s.val * C.N (C.lay c)) *
            aeval ch.ζ (sliceOf (C.N (C.lay c)) S (coordPoly C.basis j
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
      change _ = (baseSlice (C.N (C.lay c)) S (sliceOf (C.N (C.lay c)) S (coordPoly C.basis j
        (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1)))) (p.1.2 c j)
          ⟨0, _⟩).eval (ch.xs (C.lay c) ℓ)
      rw [eval_baseSlice_zero (C.N (C.lay c)) S hC.S_pos]
      have hA : C.basis.repr (numAtM (C.Num c (xAcc C A₀ p.1)) (ch.xs (C.lay c) ℓ)
              (fun i => (xCols C t p.1 c i).eval (ch.xs (C.lay c) ℓ))
              (fun i => (xCols C t p.1 c i).eval (C.g (C.lay c) * ch.xs (C.lay c) ℓ))
              (fun pj => (xMasks p.1 pj.1 pj.2).eval (ch.xs (C.lay c) ℓ)) *
              (algebraMap F K ((C.Den c).eval (ch.xs (C.lay c) ℓ)))⁻¹) j =
          ∑ s : Fin S, ch.xs (C.lay c) ℓ ^ (s.val * C.N (C.lay c)) *
            (sliceOf (C.N (C.lay c)) S (coordPoly C.basis j
              (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1))) s).eval
                (ch.xs (C.lay c) ℓ) := by
        refine (eval_coordPoly_quotM C.basis (C.g (C.lay c)) (C.Num c (xAcc C A₀ p.1))
          (xCols C t p.1 c) (fun pj => xMasks p.1 pj.1 pj.2) hQ (hG.den_x c ℓ) j).symm.trans ?_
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

theorem corePre_coreHyb (hC : HShapeOk C) (hG : HGood C ch) (hon : HHonest C t A₀)
    (p : HRand ch) : corePre ch (coreHyb C ch t A₀ p) = realPre C ch t A₀ p.1 := by
  have h := coreSlices_coreHyb hC hG hon p
  have e : corePre ch (coreHyb C ch t A₀ p) =
      (colView ch (xCols C t p.1), coreSlices ch (coreHyb C ch t A₀ p),
        maskView ch (xMasks p.1), xAcc C A₀ p.1) := rfl
  rw [e, h]
  rfl

/-- **Step 3.** The second hybrid is the simulator applied to the core sample it
determines. -/
theorem hyb2_eq_assemble (hC : HShapeOk C) (hG : HGood C ch) (hon : HHonest C t A₀) :
    hyb2 C ch V t A₀ = assemble ch V ∘ coreHyb C ch t A₀ := by
  funext p
  have hA : assemble ch V (coreHyb C ch t A₀ p) =
      (corePre ch (coreHyb C ch t A₀ p), p.2.1,
        simFri ch V (corePre ch (coreHyb C ch t A₀ p)) p.2.1 p.2.2) := rfl
  rw [Function.comp_apply, hA, corePre_coreHyb hC hG hon p]
  rfl

omit [Fintype F] [Fintype K] in
theorem pow_ne_one_of_mem_ptSetL (hC : HShapeOk C) (hG : HGood C ch) (h : Fin (R + 1)) :
    ∀ x ∈ ptSetL ch h, x ^ C.N h ≠ 1 := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hx
    exact hG.xs_N h ℓ
  · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hx
    rw [mul_pow, hC.g_N h, one_mul]
    exact hG.xs_N h ℓ

/-- The values of a blinded column of layer `h` at `ζ`, `g h * ζ` and `ptSetL h` are
uniform. -/
theorem tvCol_uniform (hC : HShapeOk C) (hG : HGood C ch) (h : Fin (R + 1)) (t₀ : F[X]) :
    IsUniformPushforward (fun r : Fin (C.N h) → F =>
      ((aeval ch.ζ (blindBase (C.N h) t₀ r), aeval (zg ch h) (blindBase (C.N h) t₀ r),
        fun x : {x // x ∈ ptSetL ch h} => (blindBase (C.N h) t₀ r).eval x.1) :
        K × K × ({x // x ∈ ptSetL ch h} → F))) := by
  let enum : Fin (ptSetL ch h).card → F := fun k => ((ptSetL ch h).equivFin.symm k).1
  have henum : Function.Injective enum :=
    Subtype.val_injective.comp (ptSetL ch h).equivFin.symm.injective
  have hu := blind_eval_zeta_succ_uniform t₀ (xs := enum) hC.prime hG.ζ_out (hC.g_ne h)
    (hC.g_pow h) henum (hG.count h) (hG.ζ_N h) (hC.g_N h)
    (fun k => pow_ne_one_of_mem_ptSetL hC hG h _ ((ptSetL ch h).equivFin.symm k).2)
  let E : (Fin 2 → K) × (Fin (ptSetL ch h).card → F) ≃
      K × K × ({x // x ∈ ptSetL ch h} → F) :=
    ((finTwoArrowEquiv K).prodCongr
      (Equiv.arrowCongr (ptSetL ch h).equivFin.symm (Equiv.refl F))).trans
      (Equiv.prodAssoc K K _)
  have h' := isUniformPushforward_comp_equiv hu E
  convert h' using 1
  funext r
  refine Prod.ext rfl (Prod.ext rfl (funext fun x => ?_))
  change _ = (blindBase (C.N h) t₀ r).eval
    ((ptSetL ch h).equivFin.symm ((ptSetL ch h).equivFin x)).1
  rw [Equiv.symm_apply_apply]

/-- The values of a mask column at `ζ`, on `MPts` and at `1` are uniform. -/
theorem mask_eval_uniform (hC : HShapeOk C) (hG : HGood C ch) :
    IsUniformPushforward (fun r : Fin (2 * C.N C.lm) → F =>
      ((aeval ch.ζ (polyOfFin r), fun x : {x // x ∈ MPts ch} => (polyOfFin r).eval x.1,
        (polyOfFin r).eval 1) : K × ({x // x ∈ MPts ch} → F) × F)) := by
  let e := (MPts ch).equivFin
  let enum : Fin (MPts ch).card → F := fun k => (e.symm k).1
  have henum : Function.Injective enum := Subtype.val_injective.comp e.symm.injective
  have hinj : Function.Injective (Fin.cons 1 enum : Fin ((MPts ch).card + 1) → F) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, henum⟩
    rintro ⟨k, hk⟩
    exact hG.one_nmem (by rw [← hk]; exact (e.symm k).2)
  have hsurj : Function.Surjective
      (evalLin F ![ch.ζ] (Fin.cons 1 enum : Fin ((MPts ch).card + 1) → F) (2 * C.N C.lm)) :=
    evalLin_surjective hC.two_le (fun i => by fin_cases i; exact hG.natDegree_minpoly hC)
      (fun i i' h => absurd (Subsingleton.elim i i') h) hinj
      (by have := hG.mask_count; omega)
  have hu := isUniformPushforward_of_linear_surj _ hsurj 0
  let E : (Fin 1 → K) × (Fin ((MPts ch).card + 1) → F) ≃
      K × ({x // x ∈ MPts ch} → F) × F :=
    { toFun := fun q => (q.1 0, fun x => q.2 (e x).succ, q.2 0)
      invFun := fun v => (fun _ => v.1, Fin.cons v.2.2 fun k => v.2.1 (e.symm k))
      left_inv := fun q => by
        refine Prod.ext (funext fun i => ?_) ?_
        · rw [Subsingleton.elim i 0]
        · show Fin.cons (α := fun _ => F) (q.2 0) (fun k => q.2 (e (e.symm k)).succ) = q.2
          simp only [Equiv.apply_symm_apply]
          exact Fin.cons_self_tail q.2
      right_inv := fun v => by
        refine Prod.ext rfl (Prod.ext (funext fun x => ?_) ?_)
        swap
        · show Fin.cons (α := fun _ => F) v.2.2 (fun k => v.2.1 (e.symm k)) 0 = v.2.2
          exact Fin.cons_zero _ _
        show Fin.cons (α := fun _ => F) v.2.2 (fun k => v.2.1 (e.symm k)) (e x).succ = v.2.1 x
        rw [Fin.cons_succ, Equiv.symm_apply_apply] }
  have h' := isUniformPushforward_comp_equiv hu E
  convert h' using 1
  funext r
  show _ = E (0 + evalLin F ![ch.ζ] (Fin.cons 1 enum : Fin ((MPts ch).card + 1) → F)
    (2 * C.N C.lm) r)
  rw [zero_add, evalLin_apply]
  refine Prod.ext rfl (Prod.ext (funext fun x => ?_) ?_)
  · show _ = (polyOfFin r).eval (Fin.cons (α := fun _ => F) 1 enum (e x).succ)
    rw [Fin.cons_succ]
    show _ = (polyOfFin r).eval (e.symm (e x)).1
    rw [Equiv.symm_apply_apply]
  · show _ = (polyOfFin r).eval (Fin.cons (α := fun _ => F) 1 enum 0)
    rw [Fin.cons_zero]

/-- The recombination of the mask coordinates, shifted by the witness accumulator. -/
noncomputable def accEquiv {T : Type*} (e : Basis (Fin d) F K) (a : K) :
    (Fin d → K × T × F) ≃ (Fin d → K × T) × K where
  toFun v := (fun j => ((v j).1, (v j).2.1), a + ∑ j, (v j).2.2 • e j)
  invFun q := fun j => ((q.1 j).1, (q.1 j).2, e.repr (q.2 - a) j)
  left_inv v := by
    funext j
    show ((v j).1, (v j).2.1, e.repr (a + ∑ j, (v j).2.2 • e j - a) j) = v j
    rw [add_sub_cancel_left, e.repr_sum_self]
  right_inv q := by
    show (fun j => ((q.1 j).1, (q.1 j).2), a + ∑ j, e.repr (q.2 - a) j • e j) = q
    rw [e.sum_repr, add_sub_cancel]

/-- The mask values of one accumulator with the published accumulator are uniform. -/
theorem maskAcc_uniform (hC : HShapeOk C) (hG : HGood C ch) (a : K) :
    IsUniformPushforward (fun uq : Fin d → Fin (2 * C.N C.lm) → F =>
      (((fun j => (aeval ch.ζ (polyOfFin (uq j)),
          fun x : {x // x ∈ MPts ch} => (polyOfFin (uq j)).eval x.1)),
        a + ∑ j, (polyOfFin (uq j)).eval 1 • C.basis j) :
        (Fin d → K × ({x // x ∈ MPts ch} → F)) × K)) := by
  have hu := isUniformPushforward_pi (Ω := fun _ : Fin d => Fin (2 * C.N C.lm) → F)
    (α := fun _ => K × ({x // x ∈ MPts ch} → F) × F)
    (fun _ r => ((aeval ch.ζ (polyOfFin r), fun x : {x // x ∈ MPts ch} => (polyOfFin r).eval x.1,
      (polyOfFin r).eval 1) : K × ({x // x ∈ MPts ch} → F) × F))
    (fun _ => mask_eval_uniform hC hG)
  exact isUniformPushforward_comp_equiv hu (accEquiv C.basis a)

/-- **Step 4.** The core sample a hybrid sample determines is uniform. -/
theorem coreHyb_uniform (hC : HShapeOk C) (hG : HGood C ch) :
    IsUniformPushforward (coreHyb C ch t A₀) := by
  let _ : Fintype ((c : Fin n) → Fin w → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) :=
    inferInstance
  let _ : Fintype (Fin P → (Fin d → K × ({x // x ∈ MPts ch} → F)) × K) := inferInstance
  let _ : Fintype ((c : Fin n) → Fin d → Fin (S - 1) → K × (Fin (ch.mq (C.lay c)) → F)) :=
    inferInstance
  have : Nonempty ((((c : Fin n) → Fin w → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) ×
      (Fin P → (Fin d → K × ({x // x ∈ MPts ch} → F)) × K)) ×
      ((c : Fin n) → Fin d → Fin (S - 1) → K × (Fin (ch.mq (C.lay c)) → F))) :=
    ⟨((fun _ _ => (0, 0, fun _ => 0), fun _ => (fun _ => (0, fun _ => 0), 0)),
      fun _ _ _ => (0, fun _ => 0))⟩
  have hcol : IsUniformPushforward (colCore C ch t) :=
    isUniformPushforward_pi (Ω := fun c : Fin n => Fin w → Fin (C.N (C.lay c)) → F)
      (α := fun c => Fin w → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) _
      (fun c => isUniformPushforward_pi (Ω := fun _ : Fin w => Fin (C.N (C.lay c)) → F)
        (α := fun _ => K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) _
        (fun i => tvCol_uniform hC hG (C.lay c) (t c i)))
  have hmask : IsUniformPushforward (maskCore C ch A₀) :=
    isUniformPushforward_pi (Ω := fun _ : Fin P => Fin d → Fin (2 * C.N C.lm) → F)
      (α := fun _ => (Fin d → K × ({x // x ∈ MPts ch} → F)) × K) _
      (fun q => maskAcc_uniform hC hG (A₀ q))
  have hev : ∀ h : Fin (R + 1), Function.Surjective (fun r : Fin (C.N h) → F =>
      (aeval ch.ζ (polyOfFin r), fun ℓ => (polyOfFin r).eval (ch.xs h ℓ))) := by
    intro h y
    obtain ⟨r, hr⟩ := hG.surj1 hC h (![y.1], y.2)
    refine ⟨r, ?_⟩
    rw [evalLin_apply] at hr
    refine Prod.ext ?_ (funext fun ℓ => ?_)
    · simpa using congrFun (congrArg Prod.fst hr) 0
    · simpa using congrFun (congrArg Prod.snd hr) ℓ
  have htail : ∀ bu, IsUniformPushforward (tailCore C ch t A₀ bu) := fun bu =>
    isUniformPushforward_pi
      (Ω := fun c : Fin n => Fin d → Fin (S - 1) → Fin (C.N (C.lay c)) → F)
      (α := fun c => Fin d → Fin (S - 1) → K × (Fin (ch.mq (C.lay c)) → F)) _
      (fun c => baseSlice_tail_uniform_pi (hev (C.lay c))
        (fun j => sliceOf (C.N (C.lay c)) S (coordPoly C.basis j
          (quot C c (accs C A₀ (masks bu.2)) (cols C t bu.1 c) (masks bu.2)))))
  have : Nonempty (((c : Fin n) → Fin w → K × K × (↥(ptSetL ch (C.lay c)) → F)) ×
      (Fin P → (Fin d → K × (↥(MPts ch) → F)) × K)) :=
    ⟨(fun _ _ => (0, 0, fun _ => 0), fun _ => (fun _ => (0, fun _ => 0), 0))⟩
  have h1 := isUniformPushforward_prod _ _ hcol hmask
  have h2 := isUniformPushforward_fiberwise _ _ h1 htail
  exact isUniformPushforward_prod _ _ h2 (isUniformPushforward_id (α := Opn ch × UVec ch))

/-- **Honest-verifier zero knowledge of a batch of hiding circuits of several heights.** For an
honest witness, a well-formed batch, good challenges and an FRI view map with the roll-in
simulation property, the honest view and the simulator's view have the same distribution. -/
theorem hiding_hvzk_heights (hC : HShapeOk C) (hG : HGood C ch) (hon : HHonest C t A₀)
    (hRoll : RollSim V (rollPts ch) (rollDeg C) (maskQuot ch.ζ (ch.xs 0))
      (2 * C.N 0 - (finrank F K + ch.mq 0)))
    (y : HView ch β) :
    unifMass (realView C ch V t A₀) y = unifMass (assemble ch V) y := by
  have : Nonempty (HCore ch) :=
    ⟨(((fun _ _ => (0, 0, fun _ => 0), fun _ => (fun _ => (0, fun _ => 0), 0)),
      fun _ _ _ => (0, fun _ => 0)), (fun _ => 0, fun _ _ => 0), fun _ => 0)⟩
  rw [real_eq_hyb1 hC hG hon y, hyb1_eq_hyb2 hC hG hon hRoll y, hyb2_eq_assemble hC hG hon]
  exact unifMass_comp_eq_of_eq' (F₂ := (id : HCore ch → HCore ch))
    (fun z => unifMass_eq_of_isUniformPushforward (coreHyb_uniform hC hG)
      isUniformPushforward_id z) (assemble ch V) y

/-- Every function of the view has the same distribution under the prover and the
simulator. -/
theorem hiding_hvzk_heights_comp {γ : Type*} (hC : HShapeOk C) (hG : HGood C ch)
    (hon : HHonest C t A₀)
    (hRoll : RollSim V (rollPts ch) (rollDeg C) (maskQuot ch.ζ (ch.xs 0))
      (2 * C.N 0 - (finrank F K + ch.mq 0)))
    (Φ : HView ch β → γ) (z : γ) :
    unifMass (Φ ∘ realView C ch V t A₀) z = unifMass (Φ ∘ assemble ch V) z :=
  unifMass_comp_eq_of_eq' (hiding_hvzk_heights hC hG hon hRoll) Φ z

end Main

end Cryptix.CertiFRI.Zk.HidingHeights

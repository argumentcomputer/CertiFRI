import CryptixProofs.CertiAkita.WeightedPeel

/-!
# The first shifted M22 claim and agreement on folded leaves

The leaf set is fixed by the next list, its first OOD answer and the
three-fold word before sampling any leaf indices. The shift challenge
combines the weighted scalar, both OOD claims and 123 folded queries.
Its equality with a candidate's next inner product implies all these
individual equalities outside the marked event.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Peel

open Polynomial Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Multilinear
open scoped Classical

abbrev Queries := Fin 123 → Leaf

def pts (q : Queries) := fun j => cosetDom3Pt 27 24 (q j)

def nextList (D : Table) (root : Digest64) :=
  dbRound1JohnsonList D (context #[] #[]).pAct rcNext root

theorem next_parameters :
    rcNext.cert.n = 67108864 ∧ rcNext.cert.d = 1048576 ∧
    rcNext.cert.thrLo = 8857228 ∧
    johnsonListBound rcNext.cert.n rcNext.cert.d rcNext.cert.thrLo = 64 := by decide +kernel
attribute [local irreducible] cosetDom0 dbExtractRoundWord singleJohnsonList

private theorem db_size (ctx : WhirQromGenCtx) (h : ctx.OK) (D : Table) (root : Digest64) :
    (dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) root).card ≤
    johnsonListBound (ctx.rcAt 1).cert.n (ctx.rcAt 1).cert.d (ctx.rcAt 1).cert.thrLo := by
  have hl : 1 < ctx.numRounds := h.numRoundsGe2
  have hd := h.domAt_card hl
  have j := (h.rcQromOk 1 hl).2.1
  rw [← hd] at j
  unfold dbRound1JohnsonList dbRoundJohnsonList
  rw [← hd]
  exact singleJohnsonList_card_le j (dbExtractRoundWord D ctx.pAct 1 root)

private theorem db_degree (p : WhirParams) (r : WhirMCA.WhirRoundCert)
    {D : Table} {root : Digest64} {P : Fp5Model[X]}
    (h : P ∈ dbRound1JohnsonList D p r root) : P.degree < r.cert.d := by
  unfold dbRound1JohnsonList dbRoundJohnsonList at h
  exact (mem_singleJohnsonList.mp h).1

theorem next_size (D : Table) (root : Digest64) : (nextList D root).card ≤
    johnsonListBound rcNext.cert.n rcNext.cert.d rcNext.cert.thrLo :=
  db_size _ (context_ok #[] #[]) D root

theorem next_degree {D : Table} {root : Digest64} {P : Fp5Model[X]}
    (h : P ∈ nextList D root) : P.degree < (rc.cert.d/8 : ℕ) := by
  have degree := db_degree (context #[] #[]).pAct rcNext (D := D) (root := root) h
  rw [costs.2.1]
  rw [next_parameters.2.1] at degree
  exact degree

attribute [local irreducible] nextList

variable (L : Finset Fp5Model[X]) (f : Fp5Model → Fp5Model)

def oodBad (x : Fp5Model) :=
  ∃ P ∈ L, ∃ Q ∈ L, P ≠ Q ∧ P.eval x = Q.eval x

def oodAnswer (y : WhirQromY) :=
  xofHit2 (wordsOf y) (oodBad L) (fun _ _ => False)

set_option exponentiation.threshold 384 in
theorem ood_rate (D : Table) (root : Digest64) :
    FractionLE (oodAnswer (nextList D root)) (1/(2:ℝ)^289) := by
  have degree : ∀ P ∈ nextList D root, P.natDegree < 1048576 := by
    intro P h
    by_cases zero : P = 0
    · simp [zero]
    have hd := next_degree (D := D) (root := root) h
    rw [Polynomial.degree_eq_natDegree zero,costs.2.1] at hd
    exact_mod_cast hd
  have parts := whir_ood_list_unique _ degree
  have zero : ∀ _ : Fp5Model, FractionLE (fun _ : Fp5Model => False) 0 :=
    fun _ => FractionLE.false
  refine ((fractionLE_whirQromY_abs_twoExt5 parts zero).mono_left ?_).mono_right ?_
  · rintro y (no|⟨n,a,b,scan,exception⟩)
    · change xofScanTwoExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = none at no
      rw [no];trivial
    · change xofScanTwoExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (n,a,b) at scan
      rw [scan];exact exception
  · have bound := (next_size D root).trans next_parameters.2.2.2.le
    have pairs := Nat.choose_le_choose 2 bound
    rw [Fp5Model.card_fp5Model]
    calc
      _ ≤ ((((64:ℕ).choose 2 * (1048576-1) : ℕ) : ℝ) / ↑(Goldilocks.order^5) + 0 + 10/2^384) := by
        gcongr
      _ ≤ _ := by norm_num [Goldilocks.order,show (64 : ℕ).choose 2 = 2016 by decide +kernel]

theorem ood_clean {x z : EF} {n : ℕ} {y : WhirQromY}
    (scan : xofScanTwoExt5 (wordsOf y) 0 = some (n,x,z))
    (clean : ¬oodAnswer L y) : ¬oodBad L x.toModel :=
  fun bad => clean (.inr ⟨n,x,z,scan,.inl bad⟩)

def agreement (P : Fp5Model[X]) : Finset Leaf :=
  Finset.univ.filter fun j => f (cosetDom3Pt 27 24 j) = P.eval (cosetDom3Pt 27 24 j)

/-- A set of small agreement for the uniquely determined candidate.
The predicate is also defined when uniqueness has not yet been proved. -/
def badLeaves (x y : Fp5Model) : Finset Leaf :=
  if h : ∃ P ∈ L, P.eval x = y then
    let G := agreement f h.choose
    if 8 * G.card < rc.cert.thrLo then G else ∅
  else ∅

theorem leaves_lt (x y : Fp5Model) : 8 * (badLeaves L f x y).card < rc.cert.thrLo := by
  unfold badLeaves
  dsimp only
  split_ifs with h hi
  · exact hi
  · rw [Finset.card_empty,costs.2.2.1];decide
  · rw [Finset.card_empty,costs.2.2.1];decide

variable (w : (Fin 20 → Bool) → Fp5Model)

def ShiftBad (v x y z t : Fp5Model) (q : Queries) :=
  shiftBatchBad L w v x y z t (pts q) (f ∘ pts q)

def shiftedClaim (v y t : Fp5Model) (q : Queries) (r : Fp5Model) :=
  v + r*y + r^2*t + ∑ j, r^(3+j.val)*f (pts q j)

def shiftedWeight (x z : Fp5Model) (q : Queries) (r : Fp5Model) :=
  whirWeightShift w r x z (pts q)

set_option exponentiation.threshold 259 in
theorem shift_rate (L : Finset Fp5Model[X])
    (hl : L.card ≤ johnsonListBound rcNext.cert.n rcNext.cert.d rcNext.cert.thrLo)
    (f : Fp5Model → Fp5Model) (w : (Fin 20 → Bool) → Fp5Model)
    (v x y z t : Fp5Model) (q : Queries) :
    FractionLE (ShiftBad L f w v x y z t q) ((1/32:ℝ)/2^259) :=
  fractionLE_shiftBatchBad_259 (by decide : 123+3 ≤ 200) rcNext
    ((context_ok #[] #[]).oodShiftOk259 1 (by decide)) L hl w v x y z t (pts q) (f ∘ pts q)

end Cryptix.CertiAkita.BlindedHop.Weighted.Peel

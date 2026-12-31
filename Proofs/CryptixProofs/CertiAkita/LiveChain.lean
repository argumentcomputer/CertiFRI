import CryptixProofs.CertiAkita.LiveChainProjection

/-!
# A hash chain whose test reads a live auxiliary database

A chain update keeps the auxiliary interpretation fixed. An auxiliary
update can both create and remove a marked path. Count a change only
where the chain, including its terminal counter row, is present and
the updated auxiliary database remains clean. A persistent auxiliary
failure or a digest clash cannot be repaired by such a change.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.LiveChain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open Chain (Row)
open scoped Classical

set_option exponentiation.threshold 512

variable {A M : Type} {k : ℕ} (AuxBad : Aux A k → Prop)
    (prev : M → Digest64) (n : ℕ) (test : Aux A k → List M → Row k → Prop)

/-- Both parts are read from the same compressed database. -/
def bad (D : Table A M k) :=
  AuxBad (D ∘ Sum.inl) ∨ Chain.bad prev n (test (D ∘ Sum.inl)) (D ∘ Sum.inr)

variable [DecidableEq A]

def change (D : Aux A k) (R : Chain.DB M k) (a : A) (y : Row k) :=
  let E := Function.update D a (some y)
  ¬AuxBad E ∧ ∃ ms d v, ms.length = n ∧ Chain.path prev R ms d ∧
    R (Chain.last d) = some v ∧ ¬(test E ms v ↔ test D ms v)

variable [Fintype A] [Fintype M]

/-- Uniform over the proposed new answer to a missing auxiliary key.
There is no restriction on the existing marks of the chain database. -/
def Stable (N : ℕ) (δ' : ℝ) :=
  ∀ (D : Aux A k) (R : Chain.DB M k) (a : A), dbSize D < N → dbSize R < N →
    D a = none → ¬AuxBad D → ¬Linked.clash Chain.level R →
    FractionLE (change AuxBad prev n test D R a) δ'

variable {N : ℕ} {δ δ' ε : ℝ}

section Auxiliary

theorem enter_aux (aux : Progress AuxBad N δ) (stable : Stable AuxBad prev n test N δ')
    {D : Aux A k} {R : Chain.DB M k} {a : A} (small : dbSize D < N)
    (short : dbSize R < N) (absent : D a = none)
    (clean : ¬(AuxBad D ∨ Chain.bad prev n (test D) R)) :
    FractionLE (fun y : Row k =>
      let E := Function.update D a (some y)
      AuxBad E ∨ Chain.bad prev n (test E) R) (δ + δ') := by
  obtain ⟨left,right⟩ := not_or.mp clean
  have noClash : ¬Linked.clash Chain.level R := fun h => right (.inl h)
  have moves := stable D R a small short absent left noClash
  refine ((aux.step D a small absent left).or moves).mono_left ?_
  intro y hit
  by_cases h : AuxBad (Function.update D a (some y))
  · exact .inl h
  rcases hit with auxHit | clash | ⟨ms,d,v,len,line,row,yes⟩
  · exact .inl auxHit
  · exact (noClash clash).elim
  · refine .inr ⟨h,ms,d,v,len,line,row,?_⟩
    intro same
    exact right (.inr ⟨ms,d,v,len,line,row,same.mp yes⟩)

theorem leave_aux (aux : Progress AuxBad N δ) (stable : Stable AuxBad prev n test N δ')
    {D : Aux A k} {R : Chain.DB M k} {a : A} (small : dbSize D < N)
    (short : dbSize R < N) (absent : D a = none) (nonneg : 0 ≤ δ')
    (old : AuxBad D ∨ Chain.bad prev n (test D) R) :
    FractionLE (fun y : Row k =>
      let E := Function.update D a (some y)
      ¬(AuxBad E ∨ Chain.bad prev n (test E) R)) δ' := by
  by_cases left : AuxBad D
  · exact (FractionLE.false.mono_right nonneg).mono_left
      fun y h => h (.inl (preserves aux absent left y))
  by_cases clash : Linked.clash Chain.level R
  · exact (FractionLE.false.mono_right nonneg).mono_left fun _ h => h (.inr (.inl clash))
  obtain ⟨ms,d,v,len,line,row,yes⟩ := (old.resolve_left left).resolve_left clash
  refine (stable D R a small short absent left clash).mono_left ?_
  intro y clean
  refine ⟨fun h => clean (.inl h),ms,d,v,len,line,row,?_⟩
  intro same
  exact clean (.inr (.inr ⟨ms,d,v,len,line,row,same.mpr yes⟩))

end Auxiliary

variable [DecidableEq M]

/-- Auxiliary entry and mark changes are summed on the left side.
A right-side query uses the original chain estimate at the current
auxiliary database. Only an auxiliary update can restore a good state. -/
theorem progress (aux : Progress AuxBad N δ) (pos : 0 ≤ ε) (nonneg : 0 ≤ δ')
    (rate : ∀ D, dbSize D < N → ¬AuxBad D → ∀ ms, ms.length = n →
      FractionLE (test D ms) ε)
    (stable : Stable AuxBad prev n test N δ') :
    MutableProgress (bad AuxBad prev n test) N
      (max (δ + δ') (max ε (2*(N:ℝ)/2^512))) δ' where
  enter_nonneg := (add_nonneg aux.nonneg nonneg).trans (le_max_left ..)
  leave_nonneg := nonneg
  empty := by
    intro h
    rcases h with ha | chain
    · exact aux.empty ha
    · simp [Chain.bad,Chain.marked,Linked.clash,Function.comp_apply,emptyDB] at chain
  enter := by
    rintro D (a|z) small absent clean
    · simp only [bad,left_left,left_right]
      exact (enter_aux AuxBad prev n test aux stable ((aux_size D).trans_lt small)
        ((chain_size D).trans_lt small) absent clean).mono_right (le_max_left ..)
    · simp only [bad,right_left,right_right]
      unfold bad at clean
      obtain ⟨good,clear⟩ := not_or.mp clean
      have h := Chain.progress prev n (test (D ∘ Sum.inl)) pos
        (rate _ ((aux_size D).trans_lt small) good) N
      refine ((h.step _ z ((chain_size D).trans_lt small) absent clear).mono_left ?_).mono_right
        (le_max_right ..)
      exact fun _ hit => hit.resolve_left good
  leave := by
    rintro D (a|z) small absent old
    · simp only [bad,left_left,left_right]
      exact leave_aux AuxBad prev n test aux stable ((aux_size D).trans_lt small)
        ((chain_size D).trans_lt small) absent nonneg old
    · simp only [bad,right_left,right_right]
      refine (FractionLE.false.mono_right nonneg).mono_left ?_
      intro y clean
      have good : ¬AuxBad (D ∘ Sum.inl) := fun h => clean (.inl h)
      have h := Chain.progress prev n (test (D ∘ Sum.inl)) pos
        (rate _ ((aux_size D).trans_lt small) good) N
      unfold bad at old
      exact clean (.inr (preserves h (D := D ∘ Sum.inr) (x := z) absent (old.resolve_left good) y))

end Cryptix.CertiAkita.Qrom.LiveChain

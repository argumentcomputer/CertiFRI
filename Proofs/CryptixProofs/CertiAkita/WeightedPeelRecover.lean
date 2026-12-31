import CryptixProofs.CertiAkita.WeightedPeelShift

/-!
# Recover the weighted first-round polynomial from the next shifted claim

For an actual next-round list candidate, a correct shifted inner product
gives the individual OOD, leaf and pre-shift claims unless the shift is
exceptional. The first OOD value identifies a unique candidate before
the leaf draws. The proof counts distinct leaves, without assuming the
123 sampled indices are distinct.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Peel

open Polynomial Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Multilinear
open scoped Classical

abbrev Weight := (Fin 20 → Bool) → Fp5Model

def Next (L : Finset Fp5Model[X]) (f : Fp5Model → Fp5Model) (w : Weight)
    (v x y z t : Fp5Model) (q : Queries) (r : Fp5Model) : Prop :=
  ∃ P ∈ L, whirClaimSum (shiftedWeight w x z q r) (polyTable 20 P) =
    shiftedClaim f v y t q r

variable {L : Finset Fp5Model[X]} {f : Fp5Model → Fp5Model}
  {v x y z t r : Fp5Model} {q : Queries} {P : Fp5Model[X]}

/-- One exceptional shift accounts for all coordinates of the equality. -/
theorem individual {w : Weight} (mem : P ∈ L) (deg : P.degree < (rc.cert.d/8 : ℕ))
    (shift : ¬ShiftBad L f w v x y z t q r)
    (claim : whirClaimSum (shiftedWeight w x z q r) (polyTable 20 P) =
        shiftedClaim f v y t q r) :
    whirClaimSum w (polyTable 20 P) = v ∧
    P.eval x = y ∧ P.eval z = t ∧ ∀ j, f (pts q j) = P.eval (pts q j) := by
  have hd : P.degree < (2^20 : ℕ) := by rw [costs.2.1] at deg;exact deg
  rw [shiftedWeight, whirClaimSum_whirWeightShift _ _ _ _ _ hd, shiftedClaim] at claim
  have zero :
      (v - whirClaimSum w (polyTable 20 P)) + r*(y-P.eval x) + r^2*(t-P.eval z) +
        ∑ j, r^(3+j.val)*((f ∘ pts q) j - P.eval (pts q j)) = 0 := by
    simp only [Function.comp_apply,mul_sub,Finset.sum_sub_distrib]
    linear_combination -claim
  have ok : ¬(v ≠ whirClaimSum w (polyTable 20 P) ∨ y ≠ P.eval x ∨ t ≠ P.eval z ∨
      ∃ j, f (pts q j) ≠ P.eval (pts q j)) := fun wrong => shift ⟨P,mem,wrong,zero⟩
  push Not at ok
  exact ⟨ok.1.symm,ok.2.1.symm,ok.2.2.1.symm,ok.2.2.2⟩

private theorem on_agreement (i : Leaf) :
    i ∈ agreement f P ↔ f (cosetDom3Pt 27 24 i) = P.eval (cosetDom3Pt 27 24 i) := by
  simp only [agreement, Finset.mem_filter, Finset.mem_univ, true_and]

attribute [local irreducible] rc nextList agreement folded

theorem leaves_large (mem : P ∈ L) (value : P.eval x = y) (unique : ¬oodBad L x)
    (query : ¬∀ j, q j ∈ badLeaves L f x y)
    (matchQ : ∀ j, f (pts q j) = P.eval (pts q j)) :
    rc.cert.thrLo ≤ 8 * (agreement f P).card := by
  apply le_of_not_gt
  intro small
  have h : ∃ Q ∈ L, Q.eval x = y := ⟨P,mem,value⟩
  have e : h.choose = P := by
    by_contra ne
    exact unique ⟨h.choose,h.choose_spec.1,P,mem,ne,h.choose_spec.2.trans value.symm⟩
  apply query
  intro j
  simp only [badLeaves,dite_eq_left h,e,ite_eq_left small]
  exact (on_agreement _).mpr (matchQ j)

variable {s : Instance} {ρ γ : EF} {u : Updates} {w : (Fin 23 → Bool) → Fp5Model}
  {D : Table} {root : Digest64}

theorem folded_of_shift (ood : ¬oodBad (nextList D root) x)
    (query : ¬∀ j, q j ∈ badLeaves (nextList D root) (folded s ρ.toModel γ.toModel u) x y)
    (shift : ¬ShiftBad (nextList D root) (folded s ρ.toModel γ.toModel u)
      (u.afterThree w).weight (u.value 3).toModel x y z t q r)
    (out : Next (nextList D root) (folded s ρ.toModel γ.toModel u)
      (u.afterThree w).weight (u.value 3).toModel x y z t q r) :
    Folded s ρ.toModel γ.toModel u w := by
  obtain ⟨P,mem,claim⟩ := out
  have deg := next_degree mem
  obtain ⟨inner,val,_,matchQ⟩ := individual mem deg shift claim
  refine ⟨P,_,leaves_large mem val ood query matchQ,deg,?_,inner⟩
  intro i hi
  exact (on_agreement i).mp hi

theorem continued_of_shift (good : Clean s ρ.toModel γ.toModel u)
    (ood : ¬oodBad (nextList D root) x)
    (query : ¬∀ j, q j ∈ badLeaves (nextList D root) (folded s ρ.toModel γ.toModel u) x y)
    (shift : ¬ShiftBad (nextList D root) (folded s ρ.toModel γ.toModel u)
      (u.afterThree w).weight (u.value 3).toModel x y z t q r)
    (out : Next (nextList D root) (folded s ρ.toModel γ.toModel u)
      (u.afterThree w).weight (u.value 3).toModel x y z t q r) :
    Continued s ρ γ u w :=
  continued good (folded_of_shift ood query shift out)

end Cryptix.CertiAkita.BlindedHop.Weighted.Peel

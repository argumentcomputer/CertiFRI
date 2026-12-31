import CryptixProofs.CertiAkita.WeightedInterQuery

/-!
# One M22 shifted round, starting from an arbitrary incoming weight

The next claim is determined by the current claim after three folds,
the two OOD values and the sampled evaluations. The exceptional set
is the existing verifier's `interBadQuerySetGen`. The output is a
candidate for the input root in the very same database.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Inter

open Polynomial Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Multilinear
open scoped Classical

variable {k m : ℕ}

def out (D : Table) (s : InterOodValState m) (q : Queries k) (r : Fp5Model) :
    RoundEntryState m :=
  let u := s.s4.s3
  let pts := point k ∘ q
  ⟨s.s4.nextRoot,whirWeightShift u.wt3 r s.s4.oodPt0.toModel s.s4.oodPt1.toModel pts,
    u.claim3 + r*s.oodVal0.toModel + r^2*s.oodVal1.toModel +
      ∑ j, r^(3+j.val)*thirdWord k D u (pts j)⟩

/-- Requiring even a single polynomial with every OOD equality would
be an extra premise. The shifted claim suffices to derive them. -/
def CleanShift (D : Table) (s : InterOodValState m) (q : Queries k) (r : Fp5Model) :=
  ¬Peel.oodBad (candidates (k+1) D s.s4.nextRoot) s.s4.oodPt0.toModel ∧
  (¬∀ j, q j ∈ badLeaves k D s) ∧ ¬shift k D s q r

attribute [local irreducible] ctx cosetDom0 dbExtractRoundWord singleJohnsonList

theorem widths_at (hi : k+1 < 5) :
    (stage (k+1)).cert.d = (stage k).cert.d/8 ∧
    (stage (k+1)).cert.d = 2 ^ ctx.mAt (k+1) := by
  have hl := hi.trans_eq rounds.symm
  exact ⟨by
    rw [stage,stage,checked.dDiv8 hl]
    omega,checked.dEq _ hl⟩

attribute [local irreducible] stage count candidates logSize thirdWord

private theorem peel_claim {q : Queries k} {s : InterOodValState m}
    {D : Table} {r : Fp5Model} {P : Fp5Model[X]}
    (mem : P ∈ candidates (k+1) D s.s4.nextRoot) (deg : P.degree < (2^m:ℕ))
    (ok : ¬shift k D s q r)
    (claim : (out D s q r).claim = whirClaimSum (out D s q r).wt (polyTable m P)) :
    s.s4.s3.claim3 = whirClaimSum s.s4.s3.wt3 (polyTable m P) ∧
    P.eval s.s4.oodPt0.toModel = s.oodVal0.toModel ∧
    P.eval s.s4.oodPt1.toModel = s.oodVal1.toModel ∧
    ∀ j, thirdWord k D s.s4.s3 (point k (q j)) = P.eval (point k (q j)) := by
  simp only [out,whirClaimSum_whirWeightShift _ _ _ _ _ deg,Function.comp_apply] at claim
  let pts := point k ∘ q
  have eq :
      (s.s4.s3.claim3 - whirClaimSum s.s4.s3.wt3 (polyTable m P)) +
      r*(s.oodVal0.toModel-P.eval s.s4.oodPt0.toModel) +
      r^2*(s.oodVal1.toModel-P.eval s.s4.oodPt1.toModel) +
      ∑ j, r^(3+j.val)*((thirdWord k D s.s4.s3 ∘ pts) j - P.eval (pts j)) = 0 := by
    simp only [pts,Function.comp_apply,mul_sub,Finset.sum_sub_distrib]
    linear_combination claim
  have clean :
      ¬(s.s4.s3.claim3 ≠ whirClaimSum s.s4.s3.wt3 (polyTable m P) ∨
        s.oodVal0.toModel ≠ P.eval s.s4.oodPt0.toModel ∨
        s.oodVal1.toModel ≠ P.eval s.s4.oodPt1.toModel ∨
        ∃ j, thirdWord k D s.s4.s3 (point k (q j)) ≠ P.eval (point k (q j))) :=
    fun wrong => ok ⟨P,mem,wrong,eq⟩
  push Not at clean
  exact ⟨clean.1,clean.2.1.symm,clean.2.2.1.symm,clean.2.2.2⟩

def agreeOn (k : ℕ) (D : Table) (u : InterSc3State m) (P : Fp5Model[X]) : Finset (Leaf k) :=
  Finset.univ.filter fun j => thirdWord k D u (point k j) = P.eval (point k j)

theorem agree_iff {D : Table} {u : InterSc3State m} {P : Fp5Model[X]} (j : Leaf k) :
    j ∈ agreeOn k D u P ↔ thirdWord k D u (point k j) = P.eval (point k j) := by
  simp only [agreeOn,Finset.mem_filter,Finset.mem_univ,true_and]

theorem bad_small_eq {D : Table} {s : InterOodValState m} {P : Fp5Model[X]}
    (mem : P ∈ candidates (k+1) D s.s4.nextRoot)
    (match₀ : P.eval s.s4.oodPt0.toModel = s.oodVal0.toModel)
    (clean : ¬Peel.oodBad (candidates (k+1) D s.s4.nextRoot) s.s4.oodPt0.toModel)
    (small : 8*(agreeOn k D s.s4.s3 P).card < (stage k).cert.thrLo) :
    badLeaves k D s = agreeOn k D s.s4.s3 P := by
  have unique : ∀ R ∈ candidates (k+1) D s.s4.nextRoot,
      R.eval s.s4.oodPt0.toModel = s.oodVal0.toModel → R = P := by
    intro R hr eq
    by_contra ne
    exact clean ⟨R,hr,P,mem,ne,eq.trans match₀.symm⟩
  unfold candidates stage at mem unique
  unfold agreeOn thirdWord fold₃ fold₂ fold₁ word point leaves logSize stage at small
  unfold badLeaves agreeOn thirdWord fold₃ fold₂ fold₁ word point leaves logSize
  exact interBadQuerySetGen_eq_of_unique (ctx := ctx) (k := k) (kNext := k+1)
    (s5 := s) mem match₀ unique small

theorem shifted {D : Table} {s : InterOodValState m} {q : Queries k} {r : Fp5Model}
    (hi : k+1 < 5) (dim : (stage (k+1)).cert.d = 2^m)
    (ok : CleanShift D s q r) (next : Open (k+1) D (out D s q r)) :
    Folded k D s.s4.s3 := by
  obtain ⟨P,mem,claim⟩ := next
  change P ∈ candidates (k+1) D s.s4.nextRoot at mem
  have deg := degree mem
  obtain ⟨exact₃,val,_,matchQ⟩ := peel_claim mem (by rwa [← dim]) ok.2.2 claim
  have agree : (stage k).cert.thrLo ≤ 8*(agreeOn k D s.s4.s3 P).card := by
    apply le_of_not_gt
    intro small
    apply ok.2.1
    intro j
    rw [bad_small_eq mem val ok.1 small]
    exact (agree_iff _).mpr (matchQ j)
  rw [(widths_at hi).1] at deg
  exact ⟨P,_,deg,agree,fun j hj => (agree_iff j).mp hj,exact₃⟩

theorem peel {D : Table} {s : InterOodValState (ctx.mAt (k+1))} {q : Queries k} {r : Fp5Model}
    (hi : k+1 < 5) (good : Clean k D s.s4.s3)
    (ok : CleanShift D s q r) (next : Open (k+1) D (out D s q r)) :
    Open k D s.s4.s3.s2.s1.entry :=
  recover (by omega) good (shifted hi (widths_at hi).2 ok next)

end Cryptix.CertiAkita.BlindedHop.Weighted.Inter

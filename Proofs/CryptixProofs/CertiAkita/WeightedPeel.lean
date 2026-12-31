import CryptixProofs.CertiAkita.WeightedContinuation

/-!
# Reconstruction across the first three M22 coset folds

The three line tests use the actual database word and only the preceding
fold coordinates. Their joint rates include both the weighted sum-check
test on the same answer and failure of the extension-field sampler.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Peel

open Polynomial Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Multilinear
open scoped Classical

abbrev Leaf := Fin (2^24)

def rcNext := (context #[] #[]).rcAt 1

variable (s : Instance) (ρ γ : Fp5Model)

def first (a : Fp5Model) :=
  foldWordStep a (s.word ρ γ) (cosetRep1 27 24)

def second (a b : Fp5Model) :=
  foldWordStep b (first s ρ γ a) (cosetRep2 27 24)

def folded (u : Updates) :=
  foldWordStep (u.alpha 2).toModel
    (second s ρ γ (u.alpha 0).toModel (u.alpha 1).toModel) (cosetRep3 27 24)

def bad₀ :=
  lineFoldMcaBad (cosetDom1 27 24) (rc.cert.d / 2) ((rc.cert.thrLo + 1)/2)
    (evenWord (s.word ρ γ) (cosetRep1 27 24)) (oddWord (s.word ρ γ) (cosetRep1 27 24))

def bad₁ (a : Fp5Model) :=
  let f := first s ρ γ a
  lineFoldMcaBad (cosetDom2 27 24) (rc.cert.d / 4) ((rc.cert.thrLo + 3)/4)
    (evenWord f (cosetRep2 27 24)) (oddWord f (cosetRep2 27 24))

def bad₂ (a b : Fp5Model) :=
  let f := second s ρ γ a b
  lineFoldMcaBad (cosetDom3 27 24) (rc.cert.d / 8) ((rc.cert.thrLo + 7)/8)
    (evenWord f (cosetRep3 27 24)) (oddWord f (cosetRep3 27 24))

def lineBad (u : Updates) : Fin 3 → Fp5Model → Prop
  | ⟨0,_⟩ => bad₀ s ρ γ
  | ⟨1,_⟩ => bad₁ s ρ γ (u.alpha 0).toModel
  | ⟨2,_⟩ => bad₂ s ρ γ (u.alpha 0).toModel (u.alpha 1).toModel

def Clean (u : Updates) : Prop := ∀ j, ¬lineBad s ρ γ u j (u.alpha j).toModel

def Folded (u : Updates) (w : (Fin 23 → Bool) → Fp5Model) : Prop :=
  ∃ (P : Fp5Model[X]) (B : Finset Leaf), rc.cert.thrLo ≤ 8 * B.card ∧
    P.degree < (rc.cert.d/8 : ℕ) ∧
    (∀ i ∈ B, folded s ρ γ u (cosetDom3Pt 27 24 i) = P.eval (cosetDom3Pt 27 24 i)) ∧
    whirClaimSum (u.afterThree w).weight (polyTable 20 P) = (u.value 3).toModel

theorem subfold : rc.subFoldOK259 1 ∧ rc.subFoldOK259 2 ∧ rc.subFoldOK259 3 := by
  have h := context_ok #[] #[]
  exact ⟨h.sub1Ok259 0 (by decide), h.sub2Ok259 0 (by decide), h.sub3Ok259 0 (by decide)⟩

theorem continued {s : Instance} {ρ γ : EF} {u : Updates} {w : (Fin 23 → Bool) → Fp5Model}
    (good : Clean s ρ.toModel γ.toModel u) (out : Folded s ρ.toModel γ.toModel u w) :
    Continued s ρ γ u w := by
  obtain ⟨P,B,sz,deg,agree,claim⟩ := out
  obtain ⟨h₁,h₂,h₃⟩ := subfold
  rcases whir_three_fold_reconstruct_259 (logDom := 27) (logLeaves := 24) rfl
    (by decide) (by decide +kernel) h₁ h₂ h₃ (s.word ρ.toModel γ.toModel)
    (u.alpha 0).toModel (u.alpha 1).toModel (u.alpha 2).toModel deg sz agree with
    m₀|m₁|m₂|⟨f,E,d,sub,large,matchE,eq⟩
  · exact (good 0 m₀).elim
  · exact (good 1 m₁).elim
  · exact (good 2 m₂).elim
  · refine ⟨f,E,sub,large,d,matchE,?_⟩
    rw [← eq, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly] at claim
    exact claim

theorem line_counts :
    rc.subLineMcaNum 1 = 40591160548782497 ∧
    rc.subLineMcaNum 2 = 20295580321882251 ∧
    rc.subLineMcaNum 3 = 10147790208432147 := by decide +kernel

private theorem line_rate (i : ℕ) (h : rc.subFoldOK259 i)
    (E : Finset Fp5Model) (size : E.card = rc.cert.n / 2^i) (f g : Fp5Model → Fp5Model) :
    FractionLE (lineFoldMcaBad E (rc.cert.d/2^i) ((rc.cert.thrLo + 2^i-1)/2^i) f g)
      ((rc.subLineMcaNum i : ℝ) / Fintype.card Fp5Model) := by
  have hj : E.card * (rc.cert.d/2^i - 1) < ((rc.cert.thrLo + 2^i-1)/2^i)^2 := by
    rw [size];exact h.1
  obtain ⟨bad,bound,back⟩ := whir_line_fold_mca_fp5 E _ _ hj f g
  refine ⟨bad,?_,?_⟩
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    apply Nat.cast_le.mpr
    rw [size] at bound
    exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rintro α ⟨P,d,B,sub,large,agree,no⟩
    by_contra clean
    exact no (back α clean P d B sub large agree)

def lineAnswer (bad : Fp5Model → Prop) (y : WhirQromY) :=
  match xofScanExt5 (wordsOf y) 0 with
  | none => True
  | some (_,α) => bad α.toModel

set_option exponentiation.threshold 384 in
private theorem joint (bad : Fp5Model → Prop) (t : StepTarget) {i : ℕ}
    (h : FractionLE bad ((rc.subLineMcaNum i : ℝ) / Fintype.card Fp5Model))
    (cost : rc.subLineMcaNum i ≤ 40591160548782497) :
    FractionLE (fun y => lineAnswer bad y ∨ t.bad (s.candidates ρ γ) y)
      ((1/32:ℝ)/2^259) := by
  refine ((fractionLE_whirQromY_abs_ext5 h).or (t.rate s ρ γ)).mono_right ?_
  have hc : (rc.subLineMcaNum i : ℝ) ≤ 40591160548782497 := by exact_mod_cast cost
  rw [Fp5Model.card_fp5Model]
  calc
    _ ≤ (40591160548782497:ℝ) / ↑(Goldilocks.order^5) + 5/2^384 + 1/2^313 := by gcongr
    _ ≤ _ := by norm_num [Goldilocks.order]

set_option exponentiation.threshold 259 in
theorem joint_rate₀ (t : StepTarget) :
    FractionLE (fun y => lineAnswer (bad₀ s ρ γ) y ∨ t.bad (s.candidates ρ γ) y)
      ((1/32:ℝ)/2^259) := by
  refine joint s ρ γ _ t (i := 1) ?_ line_counts.1.le
  have size : (cosetDom1 27 24).card = rc.cert.n / 2^1 := by
    rw [cosetDom1_card rfl (by decide),costs.1]
    decide
  have h := line_rate 1 subfold.1 _ size
    (evenWord (s.word ρ γ) (cosetRep1 27 24)) (oddWord (s.word ρ γ) (cosetRep1 27 24))
  rw [show rc.cert.thrLo + 2^1 - 1 = rc.cert.thrLo + 1 by omega] at h
  exact h

set_option exponentiation.threshold 259 in
theorem joint_rate₁ (a : Fp5Model) (t : StepTarget) :
    FractionLE (fun y => lineAnswer (bad₁ s ρ γ a) y ∨ t.bad (s.candidates ρ γ) y)
      ((1/32:ℝ)/2^259) := by
  refine joint s ρ γ _ t (i := 2) ?_ (line_counts.2.1.le.trans (by decide))
  have size : (cosetDom2 27 24).card = rc.cert.n / 2^2 := by
    rw [cosetDom2_card rfl (by decide),costs.1]
    decide
  have h := line_rate 2 subfold.2.1 _ size
    (evenWord (first s ρ γ a) (cosetRep2 27 24)) (oddWord (first s ρ γ a) (cosetRep2 27 24))
  rw [show rc.cert.thrLo + 2^2 - 1 = rc.cert.thrLo + 3 by omega] at h
  exact h

set_option exponentiation.threshold 259 in
theorem joint_rate₂ (a b : Fp5Model) (t : StepTarget) :
    FractionLE (fun y => lineAnswer (bad₂ s ρ γ a b) y ∨ t.bad (s.candidates ρ γ) y)
      ((1/32:ℝ)/2^259) := by
  refine joint s ρ γ _ t (i := 3) ?_ (line_counts.2.2.le.trans (by decide))
  have size : (cosetDom3 27 24).card = rc.cert.n / 2^3 := by
    rw [cosetDom3_card rfl (by decide),costs.1]
    decide
  have h := line_rate 3 subfold.2.2 _ size
    (evenWord (second s ρ γ a b) (cosetRep3 27 24))
    (oddWord (second s ρ γ a b) (cosetRep3 27 24))
  rw [show rc.cert.thrLo + 2^3 - 1 = rc.cert.thrLo + 7 by omega] at h
  exact h

end Cryptix.CertiAkita.BlindedHop.Weighted.Peel

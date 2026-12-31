import CryptixProofs.CertiAkita.WeightedComplete

/-!
# QROM opening soundness of the weighted M22 WHIR component

The adversary supplies the proof and mask data. The point, ordinary
targets and sparse weights must match the assigned scope, or pay the
scope error. For a fixed triple the scope event is impossible. All
claims concern the recorded WHIR experiment and its database opening
relation, including the common agreement set for the mask and columns.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Complete

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open scoped Classical

variable {W : Type*} (scope : Scope) (input : Adv W → Input)

/-- The forgery and alignment events are measured together. No
conditioning or division by the probability of alignment occurs. -/
def ScopedForgery (Nv : ℕ) (st : Outcome W Nv) :=
  let b := input (verSavedAdv st.1)
  Forgery input Nv st ∧ Aligned scope st.2 b.point b.targets b.em

theorem detected (Nv : ℕ) (st : Outcome W Nv) (bad : ScopedForgery scope input Nv st) :
    Trouble (mark scope) st.2 ∨ Missing (programOf input) Nv st := by
  obtain ⟨⟨root,mask,pass,fake⟩,aligned⟩ := bad
  apply or_iff_not_imp_left.mpr
  intro clean
  rintro ⟨H,keys⟩
  exact fake (of_accept (i := input (verSavedAdv st.1)) clean aligned pass keys)

theorem split_scope (Nv : ℕ) (st : Outcome W Nv) (bad : Forgery input Nv st) :
    ScopeError scope input Nv st ∨ ScopedForgery scope input Nv st := by
  let b := input (verSavedAdv st.1)
  by_cases h : Aligned scope st.2 b.point b.targets b.em
  · exact .inr ⟨bad,h⟩
  · obtain ⟨root,mask,pass,_⟩ := bad
    exact .inl ⟨root,mask,pass,h⟩

variable [Fintype W] {advU : ℕ → QState (Adv W) → QState (Adv W)}
  (hAdvU : ∀ k, IsUnitary (advU k)) {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀)
  (Q Nv : ℕ)

theorem mark_bound {f : Source.Reader} (steady : Source.Steady f) (hN : Q+Nv ≤ 2^128) :
    measProb (fun st => Trouble (sourceMark f) st.2) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (49/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  unfold experiment
  rw [Cryptix.CertiWHIR.Qrom.measProb_db_liftAdv (isUnitary_verFinalOfComp whirX0 Nv)
    (Trouble (sourceMark f))]
  exact (progress (stable steady) (by positivity : (0:ℝ) ≤ (3/4)/2^259)
    (rate f) (isUnitary_permOracleV whirOpY)
    (verCOAlg (programOf input) whirOpY whirX0 whirY0 hAdvU hψ Q Nv)
    (fun _ => rfl) (Q+Nv)).trans (Steps.budget (Q+Nv) hN)

theorem source_bound {f : Source.Reader} (steady : Source.Steady f)
    {E : Outcome W Nv → Prop} [DecidablePred E]
    (hit : ∀ st, E st → Trouble (sourceMark f) st.2 ∨ Missing (programOf input) Nv st)
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    measProb E (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  have record := (recording_error (programOf input) hAdvU hψ Q Nv (fun a =>
    (recorder_bound (input a).point (input a).targets (input a).em (input a).proof).mono hNv)).trans
    (whir_recording_error_le (Q := Q) (le_trans (by decide : 1 ≤ whirVerifierQueryBound) hNv))
  have joint := mark_bound input hAdvU hψ Q Nv steady hN
  refine (measProb_le_add_of_imp hit _).trans
    ((add_le_add joint record).trans ?_)
  rw [← add_mul]
  norm_num

theorem scoped_bound (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    measProb (ScopedForgery scope input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 :=
  source_bound input hAdvU hψ Q Nv (f := fun _ => scope)
    (fun _ _ _ _ _ _ _ _ => rfl) (detected scope input Nv) hNv hN

theorem adaptive_bound (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    measProb (Forgery input Nv) run ≤ measProb (ScopeError scope input Nv) run +
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  intro run
  exact (measProb_le_add_of_imp (split_scope scope input Nv) run).trans
    (add_le_add le_rfl (scoped_bound scope input hAdvU hψ Q Nv hNv hN))

theorem fixed_bound (p : Parameters)
    (fixed : ∀ a, p = ⟨(input a).point,(input a).targets,(input a).em.msbWeights⟩)
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    measProb (Forgery input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 :=
  le_trans (measProb_mono (fun st bad => ⟨bad,fixed (verSavedAdv st.1)⟩) _)
    (scoped_bound (fun _ => p) input hAdvU hψ Q Nv hNv hN)

theorem fixed_at_64 (p : Parameters)
    (fixed : ∀ a, p = ⟨(input a).point,(input a).targets,(input a).em.msbWeights⟩)
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^64) :
    measProb (Forgery input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) / 2^128 := by
  have cap : ((Q+Nv:ℕ):ℝ) ≤ 2^64 := by exact_mod_cast hN
  refine (fixed_bound input hAdvU hψ Q Nv p fixed hNv (hN.trans (by decide))).trans ?_
  calc
    _ ≤ (50/64:ℝ) * (2^64 / 2^128)^2 := by gcongr
    _ = _ := by norm_num

end Cryptix.CertiAkita.BlindedHop.Weighted.Complete

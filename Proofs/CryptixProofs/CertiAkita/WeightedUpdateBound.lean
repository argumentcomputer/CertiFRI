import CryptixProofs.CertiAkita.WeightedUpdateResult
import CryptixProofs.CertiAkita.WeightedStepsBound

/-!
# Weighted M22 quantum bound through the first three sum-check steps

The same compressed database supplies the two setup flushes, three
sum-check answers and their histories. The combined marker pays the
maximum per-key rate because those round tags are disjoint. The error
below already includes recording, primary collisions and marker changes
under insertion. No rate for later rounds is included.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom
open scoped Classical

variable {W : Type*} (scope : Scope) (input : Adv W → Input) [Fintype W]
  {advU : ℕ → QState (Adv W) → QState (Adv W)} (hAdvU : ∀ k, IsUnitary (advU k))
  {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀) (Q Nv : ℕ)

/-- The public point, target array and high-half weights must agree
with the scope fixed before the experiment or incur the explicit
mismatch term. All other sampled inputs may be adaptive. -/
theorem three_bound (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    measProb (MissingThree input Nv) run ≤ measProb (ScopeError scope input Nv) run +
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  intro run
  have record := (recording_error (programOf input) hAdvU hψ Q Nv (fun a =>
    (recorder_bound (input a).point (input a).targets (input a).em (input a).proof).mono hNv)).trans
    (whir_recording_error_le (Q := Q) (le_trans (by decide : 1 ≤ whirVerifierQueryBound) hNv))
  have joint := Steps.joint_error scope input hAdvU hψ Q Nv hN
  refine (measProb_le_add_of_imp (three_cases scope input Nv) run).trans ?_
  refine add_le_add le_rfl ((measProb_or_le _ _ run).trans ((add_le_add joint record).trans ?_))
  rw [← add_mul]
  norm_num

theorem three_fixed (p : Parameters)
    (fixed : ∀ a, p = ⟨(input a).point,(input a).targets,(input a).em.msbWeights⟩)
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    measProb (MissingThree input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  let sc : Scope := fun _ => p
  let run := experiment (programOf input) hAdvU hψ Q Nv
  have no : measProb (ScopeError sc input Nv) run = 0 := by
    rw [measProb,sqNorm]
    refine Finset.sum_eq_zero fun st _ => ?_
    have impossible : ¬ScopeError sc input Nv st := by
      rintro ⟨_,_,_,mismatch⟩
      exact mismatch (fixed (verSavedAdv st.1))
    simp only [proj,impossible,ite_false,norm_zero,zero_pow two_ne_zero]
  exact (three_bound sc input hAdvU hψ Q Nv hNv hN).trans (by rw [no,zero_add])

theorem three_fixed_at_64 (p : Parameters)
    (fixed : ∀ a, p = ⟨(input a).point,(input a).targets,(input a).em.msbWeights⟩)
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^64) :
    measProb (MissingThree input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) / 2^128 := by
  have cap : ((Q+Nv:ℕ):ℝ) ≤ 2^64 := by exact_mod_cast hN
  refine (three_fixed input hAdvU hψ Q Nv p fixed hNv (hN.trans (by decide))).trans ?_
  calc
    _ ≤ (50/64:ℝ) * (2^64 / 2^128)^2 := by gcongr
    _ = _ := by norm_num

end Cryptix.CertiAkita.BlindedHop.Weighted

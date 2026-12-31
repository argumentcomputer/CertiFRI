import CryptixProofs.CertiAkita.WeightedRecorderLinkProgress
import CryptixProofs.CertiAkita.WeightedRecorderBound

/-!
# The two weighted setup checks in the reversible WHIR experiment

An adaptive output can choose all fields. We charge acceptance with
point, targets or sparse weights inconsistent with the assignment made
before the oracle. Fixed public parameters discharge that charge. These
bounds stop at the first sum-check. False openings with the required
record and clean setup draws need a separate argument.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open scoped Classical

attribute [local irreducible] AllQueriesInDb Ready
set_option exponentiation.threshold 512

private theorem arithmetic (N : ℕ) (small : N ≤ 2^128) :
    (65/64 : ℝ) * 8 * (N:ℝ)^2 * (((3:ℝ)/4)/2^259) +
      65 * 180 * (N:ℝ)^3 / Fintype.card Digest64 ≤
      (49/64 : ℝ) * ((N:ℝ) / 2^128)^2 := by
  have cap : (N:ℝ) ≤ 2^128 := by exact_mod_cast small
  have hi := mul_le_mul_of_nonneg_left cap (sq_nonneg (N:ℝ))
  rw [card_digest64, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (65/64 : ℝ) * 8 * (N:ℝ)^2 * (((3:ℝ)/4)/2^259) +
        65 * 180 * ((N:ℝ)^2 * 2^128) / 2^512 := by
      rw [pow_succ (N:ℝ) 2]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi (by norm_num)) (by positivity))
    _ ≤ _ := by
      rw [div_pow]
      have nn := sq_nonneg (N:ℝ)
      generalize (N:ℝ)^2 = a at nn ⊢
      norm_num
      linarith

variable {W : Type*} (scope : Scope) (input : Adv W → Input)

/-- The event stops at algebraic readiness. An honest witness is not
assumed in the experiment. -/
def Unready (Nv : ℕ) (st : Outcome W Nv) : Prop :=
  let b := input (verSavedAdv st.1)
  ∃ root mask, verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 st.2) cert.params
      b.point b.targets (some b.em) b.proof = some (root,mask) ∧
    ¬∃ H : Answers, Ready H st.2 b.point b.targets b.em b.proof root mask

def ScopeError (Nv : ℕ) (st : Outcome W Nv) : Prop :=
  let b := input (verSavedAdv st.1)
  ∃ root mask, verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 st.2) cert.params
      b.point b.targets (some b.em) b.proof = some (root,mask) ∧
    ¬Aligned scope st.2 b.point b.targets b.em

theorem unready_cases (Nv : ℕ) (st : Outcome W Nv) (bad : Unready input Nv st) :
    ScopeError scope input Nv st ∨
      Trouble (mark scope) st.2 ∨ Missing (programOf input) Nv st := by
  obtain ⟨root,mask,run,no⟩ := bad
  let b := input (verSavedAdv st.1)
  by_cases linked : Aligned scope st.2 b.point b.targets b.em
  · right
    by_cases hit : Trouble (mark scope) st.2
    · exact .inl hit
    right
    rintro ⟨H,all⟩
    have nc : ¬DbHasCollision whirObs st.2 := fun h => hit (.inl h)
    exact no ⟨H,ready_of_recorded nc linked (fun h => hit (.inr h))
      (recorder_sound nc run all)⟩
  · exact .inl ⟨root,mask,run,linked⟩

variable [Fintype W] {advU : ℕ → QState (Adv W) → QState (Adv W)}
  (hAdvU : ∀ k, IsUnitary (advU k)) {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀)
  (Q Nv : ℕ)

/-- No collision or stability premise. The database test includes
collisions and both setup predicates at the final database. -/
theorem setup_error (hN : Q+Nv ≤ 2^128) :
    measProb (fun st => Trouble (mark scope) st.2) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (49/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  unfold experiment
  rw [Cryptix.CertiWHIR.Qrom.measProb_db_liftAdv (isUnitary_verFinalOfComp whirX0 Nv)
    (Trouble (mark scope))]
  exact (progress (stable_setup scope) (by positivity : (0:ℝ) ≤ (3/4)/2^259)
    (mark_rate scope) (isUnitary_permOracleV whirOpY)
    (verCOAlg (programOf input) whirOpY whirX0 whirY0 hAdvU hψ Q Nv)
    (fun _ => rfl) (Q+Nv)).trans (arithmetic (Q+Nv) hN)

theorem readiness_bound (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    measProb (Unready input Nv) run ≤
      measProb (ScopeError scope input Nv) run + (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  intro run
  have recording := (recording_error (programOf input) hAdvU hψ Q Nv (fun a =>
    (recorder_bound (input a).point (input a).targets (input a).em (input a).proof).mono hNv)).trans
    (whir_recording_error_le (Q := Q) (le_trans (by decide : 1 ≤ whirVerifierQueryBound) hNv))
  have both := add_le_add (setup_error scope input hAdvU hψ Q Nv hN) recording
  refine (measProb_le_add_of_imp (unready_cases scope input Nv) run).trans ?_
  refine add_le_add le_rfl ((measProb_or_le _ _ run).trans (both.trans ?_))
  rw [← add_mul]
  norm_num

/-- When the point, ordinary targets and high-half weights are fixed
externally, the output may still choose the proof, MSB coordinate,
twenty dot products and mask evaluation adaptively. -/
theorem fixed_readiness (p : Parameters)
    (fixed : ∀ a, p = ⟨(input a).point,(input a).targets,(input a).em.msbWeights⟩)
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    measProb (Unready input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  let sc : Scope := fun _ => p
  let run := experiment (programOf input) hAdvU hψ Q Nv
  have no : measProb (ScopeError sc input Nv) run = 0 := by
    rw [measProb,sqNorm]
    refine Finset.sum_eq_zero fun st _ => ?_
    have impossible : ¬ ScopeError sc input Nv st := by
      rintro ⟨_,_,_,mismatch⟩
      exact mismatch (fixed (verSavedAdv st.1))
    simp only [proj,impossible,ite_false,norm_zero,zero_pow two_ne_zero]
  have h := readiness_bound sc input hAdvU hψ Q Nv hNv hN
  dsimp only at h
  rwa [show measProb (ScopeError sc input Nv)
    (experiment (programOf input) hAdvU hψ Q Nv) = 0 from no,zero_add] at h

theorem fixed_readiness_64 (p : Parameters)
    (fixed : ∀ a, p = ⟨(input a).point,(input a).targets,(input a).em.msbWeights⟩)
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^64) :
    measProb (Unready input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) / 2^128 := by
  have h := fixed_readiness input hAdvU hψ Q Nv p fixed hNv (hN.trans (by decide))
  have cap : ((Q+Nv : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast hN
  refine h.trans ?_
  calc
    _ ≤ (50/64 : ℝ) * (2^64 / 2^128)^2 := by gcongr
    _ = _ := by norm_num

end Cryptix.CertiAkita.BlindedHop.Weighted

import CryptixProofs.CertiAkita.WeightedRecorderGame

/-!
# Missing weighted transcript evidence after the quantum experiment

The adversary's saved output selects the complete input together. A
failure is acceptance without the stated recording witnesses. This
bound covers primary digest collisions and missed recorded queries.
A proof with a complete record could still be a false opening. Bounding
that separate event requires the weighted algebraic reduction.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open scoped Classical

attribute [local irreducible] AllQueriesInDb

structure Input where
  point : Array EF
  targets : Array EF
  em : ExtraMaskOpening
  proof : ByteArray

variable {W : Type*} (input : Adv W → Input)

def programOf (a : Adv W) : WhirComp Unit :=
  let b := input a
  recorder b.point b.targets b.em b.proof

def Missed (Nv : ℕ) (st : Outcome W Nv) : Prop :=
  let b := input (verSavedAdv st.1)
  ∃ root mask,
    verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 st.2) cert.params
      b.point b.targets (some b.em) b.proof = some (root,mask) ∧
    ¬ ∃ H : Answers, Recorded H st.2 b.point b.targets b.em b.proof root mask

theorem missed_cases (Nv : ℕ) (st : Outcome W Nv) (h : Missed input Nv st) :
    DbHasCollision whirObs st.2 ∨ Missing (programOf input) Nv st := by
  obtain ⟨root,mask,run,failed⟩ := h
  by_cases nc : DbHasCollision whirObs st.2
  · exact Or.inl nc
  refine Or.inr ?_
  rintro ⟨H,all⟩
  exact failed ⟨H,recorder_sound nc run all⟩

variable [Fintype W] {advU : ℕ → QState (Adv W) → QState (Adv W)}
  (hAdvU : ∀ k, IsUnitary (advU k)) {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀)
  (Q Nv : ℕ)

/-- No separate collision-free or faithful-transcript hypothesis. -/
theorem recording_bound (hNv : whirVerifierQueryBound ≤ Nv) :
    measProb (Missed input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      16 * ((Q+Nv : ℕ) : ℝ)^3 / 2^512 + 2 * (Nv : ℝ) / (Fintype.card WhirQromY : ℝ) :=
  (measProb_le_add_of_imp (missed_cases input Nv) _).trans
    (add_le_add (collision_error ..) (recording_error _ _ _ _ _ (fun a =>
      (recorder_bound (input a).point (input a).targets (input a).em (input a).proof).mono hNv)))

set_option exponentiation.threshold 512

private theorem cardinal : (2 : ℝ)^512 ≤ (Fintype.card WhirQromY : ℝ) := by
  have h : (2 : ℕ)^512 ≤ Fintype.card WhirQromY := by
    rw [card_whirQromY,show (2:ℕ)^512 = (2^128)^4 by rw [← pow_mul]]
    exact le_self_pow₀ (by decide) (by decide)
  exact_mod_cast h

theorem recording_budget_64 (hN : Q + Nv ≤ 2^64) :
    16 * ((Q+Nv : ℕ) : ℝ)^3 / 2^512 + 2 * (Nv : ℝ) / (Fintype.card WhirQromY : ℝ) ≤
    1 / (2 : ℝ)^315 := by
  have small : ((Q+Nv : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast hN
  have reserve : (Nv : ℝ) ≤ 2^64 := (Nat.cast_le.mpr (Nat.le_add_left Nv Q)).trans small
  calc
    _ ≤ 16 * ((2:ℝ)^64)^3 / 2^512 + 2 * (2^64) / 2^512 := by
      refine add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 3) (by norm_num))
        (by positivity)) ?_
      refine le_trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (by positivity) cardinal) ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left reserve (by norm_num))
        (by positivity)
    _ ≤ _ := by norm_num

theorem recording_bound_64 (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^64) :
    measProb (Missed input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      1 / (2 : ℝ)^315 :=
  (recording_bound input hAdvU hψ Q Nv hNv).trans (recording_budget_64 Q Nv hN)

end Cryptix.CertiAkita.BlindedHop.Weighted

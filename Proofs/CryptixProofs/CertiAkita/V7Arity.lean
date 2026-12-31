import CryptixProofs.CertiAkita.V7Arithmetic

/-!
# One threshold bound over the complete variable-arity FRI schedule

A batching test consumes one copy of the residual evaluation domain.
A fold test has 2^a coordinates for log arity a, but runs on the domain
after those a bits have been removed. Both estimates therefore cost
at most one initial domain. This includes a short last fold.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Schedule

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.CurveListCAProof

def Coeff (s : Schedule) :=
  ∀ n d : ℕ, 256 ≤ d → n = 2^s.lb * d →
    curveListCoeff n d ⌈s.theta * (n:ℝ)⌉₊ ≤ s.price * n

variable {s : Schedule} {p : FriParams} {arities : List ℕ} {H : ℕ}
  (ad : s.Admits p) (full : arities.sum + p.logFinalHeight = H)

include ad full in
theorem level {c : ℕ} (le : c ≤ arities.sum) :
    let d := 2^(arities.sum-c) * 2^p.logFinalPolyLen
    256 ≤ d ∧ (2:ℕ)^(H-c) = 2^s.lb * d := by
  intro d
  constructor
  · have growth := Nat.one_le_pow (arities.sum-c) 2 (by decide)
    unfold d
    rw [ad.2.1]
    rw [show 256 = (2:ℕ)^8 by decide]
    exact (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ growth)
  · unfold d
    rw [← pow_add,← pow_add]
    apply congrArg (fun e : ℕ => (2:ℕ)^e)
    rw [FriParams.logFinalHeight,ad.1] at full
    omega

variable (valid : s.Coeff)

include ad full valid in
theorem atStep {c a : ℕ} (le : c ≤ arities.sum) (paid : a ≤ c) :
    (curveListThreshold (2^(H-c)) (2^(arities.sum-c) * 2^p.logFinalPolyLen)
      ⌈s.theta * (2:ℝ)^(H-c)⌉₊ (2^a+1) : ℝ) ≤ s.ceiling H := by
  obtain ⟨minD,ratio⟩ := level ad full le
  have hc := valid _ _ minD ratio
  have h := curveListThreshold_le_mul_coeff (2^(H-c)) (2^(arities.sum-c)*2^p.logFinalPolyLen)
    ⌈s.theta * ((2^(H-c):ℕ):ℝ)⌉₊ (2^a+1)
    (Nat.succ_le_succ (Nat.one_le_pow _ _ (by decide)))
  have hl := h.trans (Nat.mul_le_mul_left _ hc)
  rw [Nat.add_sub_cancel,mul_left_comm (2^a) s.price,← Nat.pow_add 2 a (H-c)] at hl
  have ht : a + (H-c) ≤ H := by omega
  have scaled := hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht))
  have cast : (((2:ℕ)^(H-c):ℕ):ℝ) = (2:ℝ)^(H-c) := by push_cast; rfl
  rw [cast] at scaled
  unfold ceiling
  exact_mod_cast scaled

include ad full valid in
theorem batch :
    ∀ j ≤ arities.length,
      (curveListThreshold (2^(H-cumLogArity arities j))
        (2^(arities.sum-cumLogArity arities j) * 2^p.logFinalPolyLen)
        ⌈s.theta * (2:ℝ)^(H-cumLogArity arities j)⌉₊ 2 : ℝ) ≤ s.ceiling H := by
  intro j _
  have h := atStep ad full valid (cumLogArity_le_sum arities j) (Nat.zero_le _)
  simpa only [pow_zero,Nat.reduceAdd] using h

include ad full valid in
theorem fold :
    ∀ i < arities.length,
      (curveListThreshold (2^(H-cumLogArity arities (i+1)))
        (2^(arities.sum-cumLogArity arities (i+1)) * 2^p.logFinalPolyLen)
        ⌈s.theta * (2:ℝ)^(H-cumLogArity arities (i+1))⌉₊ (2^arities.getD i 1+1) : ℝ) ≤
        s.ceiling H := by
  intro i hi
  refine atStep ad full valid (cumLogArity_le_sum arities (i+1)) ?_
  rw [cumLogArity_succ arities hi,List.getD_eq_getElem _ _ hi]
  exact Nat.le_add_left _ _

end Cryptix.CertiAkita.V7.Schedule

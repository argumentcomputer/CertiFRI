import CryptixProofs.CertiAkita.V7Arity
import CryptixProofs.CertiAkita.V7RecoverPricePcs

/-!
# Curve-list budgets at the physical agreement thresholds

The three schedules share the same final degree. The arity sum
identifies the degree and rate at each remaining domain. A folding
curve at step i costs the new domain size times its arity, at most
one initial domain. The estimates use the physical coefficients and
field cardinality throughout.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PhysicalCurve

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.CurveListCAProof

set_option exponentiation.threshold 1024

variable (s : Schedule) (H k : ℕ)

def lj := (s.physicalTheta - (1/2:ℝ)^s.lb) /
  (s.physicalTheta^2 - (1/2:ℝ)^s.lb)

def ceiling : ℝ := s.physicalPrice * (2:ℝ)^H
def loss : ℝ := lj s * ((1-s.physicalTheta)*(2:ℝ)^H)
def reserve : ℝ := ((s.physicalPrice:ℝ) + 20) * 2^s.height

theorem lj_nonneg : 0 ≤ lj s := by
  cases s <;> norm_num [lj,Schedule.physicalTheta,Schedule.lb]

theorem ceiling_nonneg : 0 ≤ ceiling s H := by unfold ceiling;positivity

theorem loss_nonneg : 0 ≤ loss s H :=
  mul_nonneg (lj_nonneg s) (mul_nonneg (sub_nonneg.mpr s.physical_range.2) (by positivity))

theorem loss_le : loss s H ≤ 10 * (2:ℝ)^H := by
  have one := sub_le_self (1:ℝ) s.physical_range.1.le
  have bound : lj s ≤ 10 := by
    cases s <;> norm_num [lj,Schedule.physicalTheta,Schedule.lb]
  rw [loss,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (lj_nonneg s) one).trans
    bound) (by positivity)

theorem ceiling_le (height : H ≤ s.height) :
    ceiling s H + 20 * (2:ℝ)^H ≤ reserve s := by
  unfold ceiling reserve
  rw [←add_mul]
  gcongr
  norm_num

theorem cardinality : reserve s * 2^32 ≤ Fintype.card Fp5Model := by
  rw [Fp5Model.card_fp5Model]
  cases s <;> norm_num [reserve,Schedule.physicalPrice,Schedule.height,Goldilocks.order]

theorem capacity (height : H ≤ s.height) (width : k ≤ 32) :
    (ceiling s H + loss s H + 1) * 2^k ≤ Fintype.card Fp5Model := by
  have one : 1 ≤ (2:ℝ)^H := one_le_pow₀ (by norm_num)
  have info : ceiling s H + loss s H + 1 ≤ reserve s := by
    linarith only [one,loss_le s H,ceiling_le s H height]
  exact (mul_le_mul info (pow_le_pow_right₀ (by norm_num) width)
    (by positivity) (by unfold reserve;positivity)).trans (cardinality s)

theorem alpha (height : H ≤ s.height) (width : k ≤ 32) :
    (k:ℝ) * (ceiling s H + 2 * loss s H) / Fintype.card Fp5Model ≤
      RecoverPrice.tensorRate s := by
  have info : ceiling s H + 2 * loss s H ≤ reserve s := by
    linarith only [loss_le s H,ceiling_le s H height]
  have le : (k:ℝ) ≤ 32 := by exact_mod_cast width
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left info (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right le (by unfold reserve; positivity))) (Nat.cast_nonneg _)

theorem beta (height : H ≤ s.height) :
    (ceiling s H + loss s H) / Fintype.card Fp5Model ≤ RecoverPrice.foldRate s := by
  have info : ceiling s H + loss s H ≤ reserve s := by
    linarith only [loss_nonneg s H,loss_le s H,ceiling_le s H height]
  exact div_le_div_of_nonneg_right info (Nat.cast_nonneg _)

variable {s H} {arities : List ℕ} (full : H = arities.sum + (8 + s.lb))
include full

theorem level {c : ℕ} (le : c ≤ arities.sum) :
    let d := 2^(arities.sum-c) * 2^8
    256 ≤ d ∧ (2:ℕ)^(H-c) = 2^s.lb * d := by
  intro d
  constructor
  · have growth := Nat.one_le_pow (arities.sum-c) 2 (by decide)
    exact (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ growth)
  · unfold d
    rw [←pow_add,←pow_add]
    exact congrArg (fun e : ℕ => (2:ℕ)^e) (by omega)

theorem atStep {c a : ℕ} (le : c ≤ arities.sum) (paid : a ≤ c) :
    (curveListThreshold (2^(H-c)) (2^(arities.sum-c) * 2^8)
      ⌈s.physicalTheta * (2:ℝ)^(H-c)⌉₊ (2^a+1) : ℝ) ≤ ceiling s H := by
  obtain ⟨minD,ratio⟩ := level full le
  have coeff := s.physical_coeff minD ratio
  have line := curveListThreshold_le_mul_coeff (2^(H-c)) (2^(arities.sum-c)*2^8)
    ⌈s.physicalTheta * ((2^(H-c):ℕ):ℝ)⌉₊ (2^a+1)
    (Nat.succ_le_succ (Nat.one_le_pow _ _ (by decide)))
  have cut := line.trans (Nat.mul_le_mul_left _ coeff)
  rw [Nat.add_sub_cancel,mul_left_comm (2^a) s.physicalPrice,←Nat.pow_add 2 a (H-c)] at cut
  have small : a + (H-c) ≤ H := by omega
  have paid := cut.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) small))
  have cast : (((2:ℕ)^(H-c):ℕ):ℝ) = (2:ℝ)^(H-c) := by push_cast; rfl
  rw [cast] at paid
  unfold ceiling
  exact_mod_cast paid

theorem batch :
    ∀ j ≤ arities.length,
      (curveListThreshold (2^(H-cumLogArity arities j))
        (2^(arities.sum-cumLogArity arities j) * 2^8)
        ⌈s.physicalTheta * (2:ℝ)^(H-cumLogArity arities j)⌉₊ 2 : ℝ) ≤ ceiling s H := by
  intro j _
  have h := atStep full (cumLogArity_le_sum arities j) (Nat.zero_le _)
  simpa only [pow_zero,Nat.reduceAdd] using h

theorem fold :
    ∀ i < arities.length,
      (curveListThreshold (2^(H-cumLogArity arities (i+1)))
        (2^(arities.sum-cumLogArity arities (i+1)) * 2^8)
        ⌈s.physicalTheta * (2:ℝ)^(H-cumLogArity arities (i+1))⌉₊
          (2^arities.getD i 1+1) : ℝ) ≤ ceiling s H := by
  intro i hi
  refine atStep full (cumLogArity_le_sum arities (i+1)) ?_
  rw [cumLogArity_succ arities hi,List.getD_eq_getElem _ _ hi]
  exact Nat.le_add_left _ _

end Cryptix.CertiAkita.V7.PhysicalCurve

import CryptixProofs.CertiAkita.V7Price

/-!
# Pricing the batching and folding challenges

The cost per threshold is charged against the current input domain.
The argument below needs only its upper bound at the initial height
and at most 32 tensor challenges. The initial height includes the
blowup exponent in the decoded v7 key.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Schedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5

variable (s : Schedule) (h k : ℕ)

def ceiling : ℝ := s.price * (2:ℝ)^h

def loss : ℝ := s.lj * ((1 - s.theta) * (2:ℝ)^h)

theorem ceiling_nonneg : 0 ≤ s.ceiling h := by unfold ceiling; positivity

theorem loss_le : s.loss h ≤ 10 * (2:ℝ)^h := by
  rw [loss,← mul_assoc]
  exact mul_le_mul_of_nonneg_right s.list_cost (by positivity)

def reserve (s : Schedule) := ((s.price:ℝ) + 20) * 2^s.height

theorem reserve_nonneg : 0 ≤ s.reserve := by unfold reserve;positivity

theorem ceiling_le (height : h ≤ s.height) :
    s.ceiling h + 20 * (2:ℝ)^h ≤ s.reserve := by
  unfold ceiling reserve
  rw [← add_mul]
  gcongr
  norm_num

theorem capacity (height : h ≤ s.height) (width : k ≤ 32) :
    (s.ceiling h + s.loss h + 1) * 2^k ≤ Fintype.card Fp5Model := by
  have unit : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  have le : s.ceiling h + s.loss h + 1 ≤ s.reserve := by
    linarith only [unit,s.loss_le h,s.ceiling_le h height]
  refine le_trans ?_ s.cardinality
  change _ ≤ s.reserve * 2^32
  exact mul_le_mul le (pow_le_pow_right₀ (by norm_num) width) (by positivity) s.reserve_nonneg

theorem alpha (height : h ≤ s.height) (width : k ≤ 32) :
    (k:ℝ) * (s.ceiling h + 2*s.loss h) / Fintype.card Fp5Model ≤ allowance := by
  have le : s.ceiling h + 2*s.loss h ≤ s.reserve := by
    linarith only [s.loss_le h,s.ceiling_le h height]
  have kw : (k:ℝ) ≤ 32 := by exact_mod_cast width
  refine le_trans ?_ s.batch_cost
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right kw s.reserve_nonneg)) (Nat.cast_nonneg _)

theorem beta (height : h ≤ s.height) :
    (s.ceiling h + s.loss h) / Fintype.card Fp5Model ≤ allowance := by
  have pos : (0:ℝ) ≤ 2^h := by positivity
  have le : s.ceiling h + s.loss h ≤ 32 * s.reserve := by
    linarith only [s.loss_le h,s.ceiling_le h height,s.reserve_nonneg,pos]
  exact (div_le_div_of_nonneg_right le (Nat.cast_nonneg _)).trans s.batch_cost

end Cryptix.CertiAkita.V7.Schedule

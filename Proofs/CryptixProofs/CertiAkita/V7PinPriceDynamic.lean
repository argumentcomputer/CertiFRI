import CryptixProofs.CertiAkita.V7PinPrice
import CryptixProofs.CertiAkita.V7IndexWidth

/-!
# Dynamic one-shard specialization

The profile permits one claim, no batch messages, 2³⁰ trace rows
and 2²⁹ lookup rows. Its length bound is the maximum of eighteen
and all lookup arities. It must be checked on the actual system.
The bound below concerns three prefix turns only.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PinPrice

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Index (dynamicBounds)

set_option exponentiation.threshold 1024

theorem length_eq (sys : System5) (b : BatchBounds) :
    lenBound (Profile.capped sys) b.toBounds = Admissible.lenBound sys b := rfl

private theorem fold_max {α : Type} (f : α → ℕ) (xs : List α) (n : ℕ) :
    (xs.map f).foldr max 0 ≤ n ↔ ∀ x ∈ xs, f x ≤ n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [max_le_iff,ih]

theorem length_iff (sys : System5) (n : ℕ) :
    Admissible.lenBound sys dynamicBounds ≤ n ↔
      18 ≤ n ∧ ∀ c ∈ sys.circuits, ∀ l ∈ c.graph.lookups, l.args.size ≤ n := by
  simp only [Admissible.lenBound,dynamicBounds,max_le_iff,fold_max,Array.mem_toList_iff]

def lengthCheck (sys : System5) (n : ℕ) :=
  decide (18 ≤ n) &&
    sys.circuits.all fun c => c.graph.lookups.all fun l => decide (l.args.size ≤ n)

theorem length_check_iff (sys : System5) (n : ℕ) :
    lengthCheck sys n = true ↔ Admissible.lenBound sys dynamicBounds ≤ n := by
  simp only [lengthCheck,Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true_iff_forall_mem,
    length_iff]

theorem dynamic_rates (sys : System5) :
    zRate dynamicBounds + betaRate dynamicBounds + gammaRate sys dynamicBounds =
      (45*2^30 + (2^30+2)*((Admissible.lenBound sys dynamicBounds:ℝ)+1)) /
        (Goldilocks.order:ℝ)^5 := by
  have row : rowItemBound dynamicBounds.toBounds = 2^29+1 := rfl
  have count : (10:ℕ).choose 2 * dynamicBounds.rows = 45*2^30 := rfl
  rw [zRate,betaRate,gammaRate,length_eq,row,count,Fp5Model.card_fp5Model]
  push_cast
  ring

private theorem factor {n : ℕ} (h : n ≤ 65535) :
    8 * 2^256 *
      ((45*2^30 + (2^30+2)*((n:ℝ)+1)) / (Goldilocks.order:ℝ)^5) +
        1/2^186 ≤ ((n:ℝ)+47)/2^31 := by
  have hi : (n:ℝ) ≤ 65535 := by exact_mod_cast h
  unfold Goldilocks.order
  norm_num
  linarith only [hi]

variable {sys : System5} {Q N : ℕ}

theorem dynamic_linear (length : Admissible.lenBound sys dynamicBounds ≤ 65535)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    total sys dynamicBounds Q ≤
      ((Admissible.lenBound sys dynamicBounds:ℝ)+47)/2^31 * WireHash.share N := by
  have h := estimate (sys := sys) (b := dynamicBounds) cost cap
  rw [dynamic_rates] at h
  exact h.trans (mul_le_mul_of_nonneg_right (factor length) (sq_nonneg _))

theorem dynamic (length : Admissible.lenBound sys dynamicBounds ≤ 65535)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    total sys dynamicBounds Q ≤ 1/2^14 * WireHash.share N := by
  have hi : (Admissible.lenBound sys dynamicBounds:ℝ) ≤ 65535 := by exact_mod_cast length
  refine (dynamic_linear length cost cap).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [hi]

theorem dynamic18 (length : Admissible.lenBound sys dynamicBounds ≤ 18)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    total sys dynamicBounds Q ≤ 1/2^24 * WireHash.share N := by
  have hi : (Admissible.lenBound sys dynamicBounds:ℝ) ≤ 18 := by exact_mod_cast length
  refine (dynamic_linear (length.trans (by decide)) cost cap).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [hi]

/-- Specialize to an explicitly checked maximum lookup arity of 219.
This bound must be established for the proposed key independently
of the one-claim length of eighteen. -/
theorem dynamic219 (length : Admissible.lenBound sys dynamicBounds ≤ 219)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    total sys dynamicBounds Q ≤ 266/2^31 * WireHash.share N := by
  have hi : (Admissible.lenBound sys dynamicBounds:ℝ) ≤ 219 := by exact_mod_cast length
  refine (dynamic_linear (length.trans (by decide)) cost cap).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [hi]

theorem dynamic219_checked (checked : lengthCheck sys 219 = true)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    total sys dynamicBounds Q ≤ 266/2^31 * WireHash.share N :=
  dynamic219 ((length_check_iff ..).mp checked) cost cap

end Cryptix.CertiAkita.V7.PinPrice

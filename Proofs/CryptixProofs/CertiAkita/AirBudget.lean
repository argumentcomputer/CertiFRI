import Cryptix.CertiAkita.AirBudget
import CryptixProofs.CertiAkita.AirSecurity

/-!
# Soundness of the integer AIR and opening budget

The checker has no floating-point computations. We translate each of
its terms to the real-valued recording bound before using the check.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir.AirBudget

set_option exponentiation.threshold 512

variable {n baseRate : ℕ} (p : AirBudget n baseRate)

def amount (ticks : ℕ) : ℝ := (ticks : ℝ) / 2^512
def curve (q : ℕ) : ℝ := ((p.count q : ℝ) / 2^128)^2

theorem amount_add (a b : ℕ) :
    amount (a + b) = amount a + amount b := by
  rw [amount, amount, amount, Nat.cast_add, add_div]

theorem amount_le {a b : ℕ} (h : a ≤ b) : amount a ≤ amount b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem target_eq (q : ℕ) : amount (p.target q) = p.curve q := by
  unfold amount target curve
  push_cast
  ring

theorem information_eq (q : ℕ) :
    amount (p.information q) =
      16 * (p.count q : ℝ)^2 * (p.rate / 2^268) + 2 * p.verifier / 2^512 := by
  unfold amount information
  push_cast
  ring

theorem checked {q residual : ℕ} (ok : p.check q residual = true) :
    amount residual + amount (p.information q) ≤ p.curve q := by
  rw [add_comm, ← amount_add, ← target_eq]
  exact amount_le ((p.check_iff ..).mp ok).2.2

theorem useful {q residual : ℕ} (ok : p.check q residual = true) :
    p.curve q ≤ 1 / 2^128 := by
  have le : (p.count q : ℝ) ≤ 2^64 := by
    exact_mod_cast ((p.check_iff ..).mp ok).2.1
  unfold curve
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 := by gcongr
    _ = _ := by norm_num

theorem disclosed_share (q : ℕ) :
    amount (disclosed.information q) ≤ disclosed.curve q / 8 := by
  rw [information_eq]
  exact budget q (queries 9)

end Cryptix.CertiAkita.OuterAir.AirBudget

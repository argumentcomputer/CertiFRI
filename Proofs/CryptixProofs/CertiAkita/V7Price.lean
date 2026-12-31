import Cryptix.CertiAkita.V7Schedule
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinned
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedMulti

/-!
# Multi-arity v7 round budgets at the verifier floor

The three branches of the decoder have distinct Johnson thresholds.
The common query bound is proved at each minimum and then by
monotonicity for every larger permitted query count.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5

set_option exponentiation.threshold 512

def allowance : ℝ := (3/4) / 2^261

namespace Schedule

def theta : Schedule → ℝ
  | .inner => 215 / 512
  | .wide => 5 / 16
  | .ep1 => 19 / 64

def price : Schedule → ℕ
  | .inner | .wide => 3000000
  | .ep1 => 6000000

def lj (s : Schedule) :=
  (s.theta - (1/2:ℝ)^s.lb) / (s.theta^2 - (1/2:ℝ)^s.lb)

theorem theta_range (s : Schedule) : 0 < s.theta ∧ s.theta ≤ 1 := by
  cases s <;> norm_num [theta]

theorem gap (s : Schedule) : (1/2:ℝ)^s.lb < s.theta^2 := by
  cases s <;> norm_num [theta,lb]

theorem list_cost (s : Schedule) : s.lj * (1 - s.theta) ≤ 10 := by
  cases s <;> norm_num [lj,theta,lb]

theorem query_floor (s : Schedule) : s.theta^s.minimum / 2^28 ≤ allowance := by
  cases s <;> norm_num [theta,minimum,allowance]

variable {s : Schedule} {p : FriParams}

theorem Admits.query (h : s.Admits p) :
    s.theta^p.numQueries / 2^p.queryPowBits ≤ allowance := by
  rw [h.2.2.2.1]
  have le := pow_le_pow_of_le_one (theta_range s).1.le (theta_range s).2 h.queries
  exact (div_le_div_of_nonneg_right le (by positivity)).trans s.query_floor

theorem cardinality (s : Schedule) :
    ((s.price:ℝ) + 20) * 2^s.height * 2^32 ≤ Fintype.card Fp5Model := by
  rw [Fp5Model.card_fp5Model]
  cases s <;> norm_num [price,height,Goldilocks.order]

theorem batch_cost (s : Schedule) :
    32 * (((s.price:ℝ) + 20) * 2^s.height) / Fintype.card Fp5Model ≤ allowance := by
  rw [Fp5Model.card_fp5Model]
  cases s <;> norm_num [price,height,Goldilocks.order,allowance]

theorem obsolete (h : s.Admits p) : p ≠ v7Ep1FriParams := by
  intro e
  exact h.excludes130 (by rw [e]; rfl)

end Schedule
end Cryptix.CertiAkita.V7

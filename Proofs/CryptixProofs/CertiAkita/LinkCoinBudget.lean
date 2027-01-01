import CryptixProofs.CertiAkita.LinkPathBound

/-!
# Combined digest-query cost of the linked opening checks

The sumcheck cost is charged once. The other three terms are the
mixer, sign and post-report tests, including their respective verifier
query allowances. The resulting upper estimate is not small at the
top of the specified query range.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Qrom.Chain (price)

set_option exponentiation.threshold 512

def cost (Q : ℕ) : ℝ :=
  LinkPath.cost Q + (price Q 2 (19/2^300) +
    (price Q 2 (1/2^290) + price Q 3 (16*834/2^128)))

private theorem one_sq (Q : ℕ) : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ)^2 := by
  have one : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Q+36 by omega)
  exact one_le_pow₀ one

private theorem price_le {Q V : ℕ} {ε : ℝ} (small : Q+36 ≤ 2^64)
    (short : V ≤ 3) (rare : ε ≤ 16*834/2^128) :
    price Q V ε ≤ ((Q+36 : ℕ) : ℝ)^2 / 2^110 := by
  have count : Q+1+V ≤ Q+36 := by omega
  have room : ((Q+1+V : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast count.trans small
  have active : max ε (2 * ((Q+1+V : ℕ) : ℝ) / 2^512) ≤ 16*834/2^128 := by
    refine max_le rare ?_
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left room (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)).trans ?_
    norm_num
  have size : ((Q+1+V : ℕ) : ℝ)^2 ≤ ((Q+36 : ℕ) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr count) _
  have cap : (V : ℝ) ≤ 3 := by exact_mod_cast short
  have overhead : 2 * (V : ℝ) / 2^512 ≤ 6/2^512 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [cap]
  unfold price
  dsimp only
  refine (add_le_add (mul_le_mul_of_nonneg_left active
    (by positivity : 0 ≤ 8 * ((Q+1+V : ℕ) : ℝ)^2)) overhead).trans ?_
  linarith only [size,one_sq Q]

theorem cost_le (Q : ℕ) (small : Q+36 ≤ 2^64) :
    cost Q ≤ ((Q+36 : ℕ) : ℝ)^2 / 2^107 := by
  have gold := price_le (ε := 19/2^300) (V := 2) small (by decide) (by norm_num)
  have signs := price_le (ε := 1/2^290) (V := 2) small (by decide) (by norm_num)
  have post := price_le (ε := 16*834/2^128) (V := 3) small (by decide) le_rfl
  rw [cost,LinkPath.cost_eq Q small]
  refine (add_le_add le_rfl (add_le_add gold (add_le_add signs post))).trans ?_
  linarith only [one_sq Q]

attribute [local irreducible] LinkPath.cost

private theorem path_le (Q : ℕ) : LinkPath.cost Q ≤ cost Q := by
  unfold cost
  apply le_add_of_nonneg_right
  unfold price
  dsimp only
  positivity

attribute [local irreducible] cost

private theorem compare_cost (a b : ℝ) (ha : 1 < a) (le : a ≤ b) : 1 < b :=
  ha.trans_le le

theorem cost_limit (Q : ℕ) (full : Q+36 = 2^64) : 1 < cost Q := by
  have above : (1 : ℝ) < LinkPath.cost Q := by
    rw [LinkPath.cost_eq Q full.le,full]
    norm_num
  exact compare_cost (LinkPath.cost Q) (cost Q) above (path_le Q)

end Cryptix.CertiAkita.LinkCoin

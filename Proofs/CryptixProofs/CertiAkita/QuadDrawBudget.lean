import CryptixProofs.CertiAkita.LinkedPathBound

/-!
# Conditional arithmetic budget for the quadratic selector

This compares four explicit chain prices. It does not establish
that any particular transcript, prover or opening satisfies those
prices. The round price is charged for 32 possible rounds and the
masking factor of 128.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadDraw

open Qrom.Chain (price)

set_option exponentiation.threshold 512

def cost (Q : ℕ) : ℝ :=
  price Q 3 (834/2^280) + 32*128 * price Q 35 (2/2^280) +
    price Q 2 (19/2^300) + price Q 2 (1/2^290)

private def envelope (m ε : ℝ) := 8 * m^2 * ε + 70/2^512

private theorem price_le {Q V : ℕ} {ε : ℝ} (small : Q+36 ≤ 2^64)
    (short : V ≤ 35) (room : 2*(2:ℝ)^64/2^512 ≤ ε) :
    price Q V ε ≤ envelope ((Q+36 : ℕ) : ℝ) ε := by
  have count : Q+1+V ≤ Q+36 := by omega
  have cap : ((Q+1+V : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast count.trans small
  have tab : 2 * ((Q+1+V : ℕ) : ℝ) / 2^512 ≤ ε :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left cap (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)).trans room
  have positive : 0 ≤ ε := le_trans (by positivity) room
  have size : ((Q+1+V : ℕ) : ℝ)^2 ≤ ((Q+36 : ℕ) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr count) _
  have live : (V : ℝ) ≤ 35 := by exact_mod_cast short
  unfold price envelope
  dsimp only
  rw [max_eq_left tab]
  refine add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size (by norm_num)) positive) ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [live]

private theorem envelope_le (m : ℝ) (one : 1 ≤ m^2) :
    envelope m (834/2^280) + 32*128 * envelope m (2/2^280) +
      envelope m (19/2^300) + envelope m (1/2^290) ≤ (m/2^128)^2/32 := by
  unfold envelope
  rw [div_pow]
  linarith only [one]

theorem cost_le (Q : ℕ) (small : Q+36 ≤ 2^64) :
    cost Q ≤ (((Q+36 : ℕ) : ℝ)/2^128)^2/32 := by
  have post := price_le (V := 3) (ε := 834/2^280) small (by decide) (by norm_num)
  have rounds := price_le (V := 35) (ε := 2/2^280) small (by decide) (by norm_num)
  have gold := price_le (V := 2) (ε := 19/2^300) small (by decide) (by norm_num)
  have signs := price_le (V := 2) (ε := 1/2^290) small (by decide) (by norm_num)
  have one : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Q+36 by omega)
  unfold cost
  exact (add_le_add (add_le_add (add_le_add post
    (mul_le_mul_of_nonneg_left rounds (by norm_num : (0 : ℝ) ≤ 32*128))) gold) signs).trans
    (envelope_le _ (one_le_pow₀ one))

end Cryptix.CertiAkita.QuadDraw

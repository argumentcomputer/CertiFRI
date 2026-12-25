import Mathlib

/-!
# From the numeric check to a round error

The numeric check of a system (`Cryptix.CertiFRI.Stark.Admissible.numericOk`) states
each round's bound in natural numbers, `4 · 2 ^ 128 · (L · x) ≤ 3 · p ^ d`.
The round errors of the soundness theorems are real numbers
`L · (x / |K|)`. This file converts the first into the second when
`|K| = p ^ d`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

/-- A round of `x` bad points out of `|K| = p ^ d`, over a list of `L`
candidates, has error at most `(3 / 4) / 2 ^ 128` when
`4 · 2 ^ 128 · (L · x) ≤ 3 · p ^ d`. -/
theorem mul_div_card_le_128 {L x p d card : ℕ} (h : 4 * 2 ^ 128 * (L * x) ≤ 3 * p ^ d)
    (hcard : card = p ^ d) (hpos : 0 < card) :
    (L : ℝ) * ((x : ℝ) / card) ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have hP : (0 : ℝ) < (card : ℝ) := by exact_mod_cast hpos
  have hT : (0 : ℝ) < ((2 ^ 128 : ℕ) : ℝ) := by positivity
  have hTeq : ((2 ^ 128 : ℕ) : ℝ) = (2 : ℝ) ^ 128 := by norm_cast
  rw [← hTeq, mul_div_assoc', div_le_div_iff₀ hP hT]
  have h' : ((4 * 2 ^ 128 * (L * x) : ℕ) : ℝ) ≤ ((3 * card : ℕ) : ℝ) := by
    rw [hcard]; exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h'
  norm_num at h' ⊢
  linarith

/-- `mul_div_card_le_128` with no list: a round of `x` bad points. -/
theorem div_card_le_128 {x p d card : ℕ} (h : 4 * 2 ^ 128 * x ≤ 3 * p ^ d)
    (hcard : card = p ^ d) (hpos : 0 < card) :
    (x : ℝ) / card ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have h1 := mul_div_card_le_128 (L := 1) (by rwa [one_mul]) hcard hpos
  rwa [Nat.cast_one, one_mul] at h1

end Cryptix.CertiFRI.Exec.Stark

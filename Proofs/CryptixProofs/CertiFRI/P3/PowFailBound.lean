import CryptixProofs.CertiFRI.P3.PowProgramFri

/-!
# The failure probability of a proof-of-work search

`powFail W b = (1 - 2 ^ -b) ^ W` bounds the probability that a search over `W` candidates at
difficulty `b ≤ 64` finds no witness (`P3/PowProgramFri.lean`). With `1 - x ≤ e ^ -x`:

* `powFail_le_exp`: `powFail W b ≤ exp (-(W / 2 ^ b))`;
* `powFail_two_pow_le`: with `W = 2 ^ (b + k)` candidates, `powFail W b ≤ 2 ^ -(2 ^ k)`: every
  further doubling of the budget beyond `2 ^ b` squares the bound.
-/

namespace Cryptix.CertiFRI.P3.PowProgram

/-- **A search fails with probability at most `exp (-(W / 2 ^ b))`.** -/
theorem powFail_le_exp (W b : ℕ) (hb : b ≤ 64) :
    powFail W b ≤ Real.exp (-((W : ℝ) / 2 ^ b)) := by
  unfold powFail powRate
  split_ifs with h1
  · exact (Real.exp_pos _).le
  · have h0 : (0 : ℝ) ≤ 1 - 1 / 2 ^ b := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    calc (1 - 1 / 2 ^ b : ℝ) ^ W ≤ Real.exp (-(1 / 2 ^ b)) ^ W :=
          pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) W
      _ = Real.exp (-((W : ℝ) / 2 ^ b)) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring

/-- `exp (-n) ≤ 2 ^ -n` for a natural number `n`: `e ≥ 2`. -/
theorem exp_neg_nat_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ 1 / 2 ^ n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow : (2 : ℝ) ^ n ≤ Real.exp n := by
    calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
      _ = Real.exp n := by rw [← Real.exp_natCast_mul, mul_one]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hpow

/-- **A search over `2 ^ (b + k)` candidates at difficulty `b ≤ 64` fails with probability at most
`2 ^ -(2 ^ k)`.** -/
theorem powFail_two_pow_le (b k : ℕ) (hb : b ≤ 64) :
    powFail (2 ^ (b + k)) b ≤ 1 / 2 ^ (2 ^ k) := by
  refine (powFail_le_exp _ b hb).trans ?_
  have he : ((2 ^ (b + k) : ℕ) : ℝ) / 2 ^ b = ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [he]
  exact exp_neg_nat_le _

end Cryptix.CertiFRI.P3.PowProgram

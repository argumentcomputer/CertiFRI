import Mathlib

/-!
# Real arithmetic for the 128-bit budgets

Facts over `ℝ` that the concrete `GoldilocksExt3` soundness instances reduce to. This file
imports only Mathlib.

## Unique decoding at `δ = 3071 / 8192`

At `logBlowup = 2` the unique-decoding theorems need `2 δ + 1 / 4 < 1` strictly, so
`δ = 3 / 8` (equality) is excluded. The radius `δ = 3071 / 8192` gives `2 δ + 1 / 4 = 8190 / 8192`,
and with `160` queries and query proof of work `20` the query-phase error
`(5121 / 8192) ^ 160 / 2 ^ 20 ≈ 2 ^ -128.45` stays below `(3 / 4) / 2 ^ 128 ≈ 2 ^ -128.42`. The
margin is thin, so it is checked on exact rationals.

* `ud160_rate`: `2 δ + (1 / 2) ^ 2 < 1`.
* `ud160_query_le`: `(1 - δ) ^ q / 2 ^ 20 ≤ (3 / 4) / 2 ^ 128` for every `q ≥ 160`.
* `ud160_pcs_le`: the three terms of the tensor PCS error (batching, commit-phase folding, query
  phase) are each at most `(3 / 4) / 2 ^ 128`, given at most `64` tensor challenges, an
  evaluation domain of at most `2 ^ 34` points and a field of at least `2 ^ 191` elements.
* `natCast_div_le`: `X / P ≤ (3 / 4) / 2 ^ 128` from the natural-number inequality
  `4 · 2 ^ 128 · X ≤ 3 · P`; this is the form of the per-round STARK size hypotheses.

## The 32-byte digest

With `|D| = 2 ^ 256` the soundness bound is `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 · 2 ^ 256)`.
Writing `x = N / 2 ^ 128` this is `3 x / 4 + 3 x ^ 2 / 2`, which is at most `x` exactly when
`x ≤ 1 / 6`. `digest32_budget` states this; `digest32_budget_nat` is the form used for a query
count `N : ℕ`.
-/

namespace Cryptix.CertiFRI.P3.Budget128

/-- The unique-decoding rate condition at `logBlowup = 2` and `δ = 3071 / 8192`. -/
theorem ud160_rate : 2 * (3071 / 8192 : ℝ) + (1 / 2) ^ 2 < 1 := by norm_num

/-- The query-phase error at `160` queries, query proof of work `20` and agreement
`1 - 3071 / 8192 = 5121 / 8192`. -/
theorem ud160_query_160 :
    (1 - 3071 / 8192 : ℝ) ^ 160 / 2 ^ 20 ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-- The query-phase error is at most `(3 / 4) / 2 ^ 128` for any number `q ≥ 160` of queries. -/
theorem ud160_query_le {q : ℕ} (hq : 160 ≤ q) :
    (1 - 3071 / 8192 : ℝ) ^ q / 2 ^ 20 ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  refine le_trans ?_ ud160_query_160
  have hmono : (1 - 3071 / 8192 : ℝ) ^ q ≤ (1 - 3071 / 8192 : ℝ) ^ 160 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  exact div_le_div_of_nonneg_right hmono (by positivity)

/-- The three terms of the tensor-batched PCS error at `δ = 3071 / 8192`: batching over `T`
tensor challenges and an evaluation domain of `H` points in a field of `C` elements, the
commit-phase term with proof-of-work factor `E`, and the query phase at `q` queries. -/
theorem ud160_pcs_le (T H C E : ℝ) (q : ℕ) (hT : T ≤ 64) (hH0 : 0 ≤ H)
    (hH : H ≤ 2 ^ 34) (hC : 2 ^ 191 ≤ C) (hE : 1 ≤ E) (hq : 160 ≤ q) :
    max (T * ((1 + 3071 / 8192) * H) / C)
        (max ((1 + 3071 / 8192) * H / C / E) ((1 - 3071 / 8192) ^ q / 2 ^ 20)) ≤
      (3 / 4 : ℝ) / 2 ^ 128 := by
  have hCpos : (0 : ℝ) < C := lt_of_lt_of_le (by positivity) hC
  have hHC : (1 + 3071 / 8192 : ℝ) * H / C ≤ (1 + 3071 / 8192) * 2 ^ 34 / 2 ^ 191 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity) hC
  have hsmall : (64 : ℝ) * ((1 + 3071 / 8192) * 2 ^ 34 / 2 ^ 191) ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have hHC0 : (0 : ℝ) ≤ (1 + 3071 / 8192 : ℝ) * H / C := by positivity
  refine max_le ?_ (max_le ?_ (ud160_query_le hq))
  · rw [mul_div_assoc]
    calc T * ((1 + 3071 / 8192) * H / C)
        ≤ 64 * ((1 + 3071 / 8192) * 2 ^ 34 / 2 ^ 191) :=
          mul_le_mul hT hHC hHC0 (by norm_num)
      _ ≤ (3 / 4 : ℝ) / 2 ^ 128 := hsmall
  · calc (1 + 3071 / 8192 : ℝ) * H / C / E
        ≤ (1 + 3071 / 8192 : ℝ) * H / C := div_le_self hHC0 hE
      _ ≤ (1 + 3071 / 8192) * 2 ^ 34 / 2 ^ 191 := hHC
      _ ≤ 64 * ((1 + 3071 / 8192) * 2 ^ 34 / 2 ^ 191) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ (3 / 4 : ℝ) / 2 ^ 128 := hsmall

/-- A ratio `X / P` of natural numbers is at most `(3 / 4) / 2 ^ 128` when
`4 · 2 ^ 128 · X ≤ 3 · P`. -/
theorem natCast_div_le (X P : ℕ) (hP : 0 < P) (h : 4 * 2 ^ 128 * X ≤ 3 * P) :
    (X : ℝ) / (P : ℝ) ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  rw [div_le_div_iff₀ hPr (by positivity)]
  have hr : ((4 * 2 ^ 128 * X : ℕ) : ℝ) ≤ ((3 * P : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr
  linarith

/-- Replacing a per-query error `e` by a larger `e'` in `N · e + K`. -/
theorem mul_add_le_mul_add {N e e' K : ℝ} (hN : 0 ≤ N) (he : e ≤ e') :
    N * e + K ≤ N * e' + K :=
  add_le_add (mul_le_mul_of_nonneg_left he hN) le_rfl

/-- **The 32-byte digest budget.** For `0 ≤ N` with `6 N ≤ 2 ^ 128`,
`N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 · 2 ^ 256) ≤ N / 2 ^ 128`. -/
theorem digest32_budget {N : ℝ} (hN0 : 0 ≤ N) (hN : 6 * N ≤ 2 ^ 128) :
    N * ((3 / 4 : ℝ) / 2 ^ 128) + 3 * N ^ 2 / (2 * 2 ^ 256) ≤ N / 2 ^ 128 := by
  have h128 : ((2 ^ 128 : ℕ) : ℝ) = (2 : ℝ) ^ 128 := by norm_cast
  have h256 : ((2 ^ 256 : ℕ) : ℝ) = ((2 ^ 128 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← pow_add] : 2 ^ 256 = 2 ^ 128 * 2 ^ 128)
  have h256' : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by norm_cast
  rw [← h256', ← h128, h256]
  have hN' : 6 * N ≤ ((2 ^ 128 : ℕ) : ℝ) := by rwa [h128]
  set T : ℝ := ((2 ^ 128 : ℕ) : ℝ)
  have ht : 0 < T := by positivity
  have hcol : 3 * N ^ 2 / (2 * (T * T)) ≤ N / (4 * T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : 6 * N * (2 * N * T) ≤ T * (2 * N * T) :=
      mul_le_mul_of_nonneg_right hN' (by positivity)
    nlinarith [hprod]
  calc N * ((3 / 4 : ℝ) / T) + 3 * N ^ 2 / (2 * (T * T))
      ≤ N * ((3 / 4 : ℝ) / T) + N / (4 * T) := add_le_add le_rfl hcol
    _ = N / T := by field_simp; ring

/-- `digest32_budget` for a natural-number query count. -/
theorem digest32_budget_nat {N : ℕ} (hN : 6 * N ≤ 2 ^ 128) :
    (N : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) + 3 * (N : ℝ) ^ 2 / (2 * 2 ^ 256) ≤ (N : ℝ) / 2 ^ 128 :=
  digest32_budget (Nat.cast_nonneg N) (by exact_mod_cast hN)

end Cryptix.CertiFRI.P3.Budget128

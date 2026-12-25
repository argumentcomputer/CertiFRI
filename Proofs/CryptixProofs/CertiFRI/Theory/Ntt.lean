import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Field.GeomSum

/-!
# The radix-2 number-theoretic transform

For a field `K`, `ρ : K` and values `a : ℕ → K`, the transform of size `N` has entry
`Σ_{i < N} a i * ρ ^ (i * j)` at `j`: the value at `ρ ^ j` of the polynomial with coefficients `a`.
For `ρ` a primitive root of order `N`, these are the values of that polynomial on the subgroup
`⟨ρ⟩`, and the transform at `ρ⁻¹`, scaled by `N⁻¹`, inverts it.

## Main results

* `dft_split`, `dft_split_high`: **the even/odd recursion**. A transform of size `2 n` at `ρ` is
  made of the transforms of size `n` at `ρ ^ 2` of the even and of the odd entries:
  entry `j` is `E j + ρ ^ j * O j`, and when `ρ ^ n = -1` entry `j + n` is `E j - ρ ^ j * O j`.
* `neg_one_of_primitive`: a primitive root of order `2 ^ (m + 1)` has `ρ ^ (2 ^ m) = -1`.
* `sum_pow_mul_inv_pow`: the orthogonality of the characters of `⟨ζ⟩`.
* `interpolate_eq_sum_coeff` (**interpolation**): for `ζ` primitive of order `n`, the polynomial
  with the coefficients `n⁻¹ * Σ_r v r * ζ⁻¹ ^ (r * i)` (the inverse transform of `v`) is the
  Lagrange interpolant of the values `v r` at the points `ζ ^ r`.
* `eval_sum_coeff_shift`: the value of a polynomial of degree below `n` at `s * x` is the
  transform, at `x`, of its coefficients scaled by the powers of `s` and padded with zeros.
-/

namespace Cryptix.CertiFRI.Ntt

open Finset Polynomial

variable {K : Type*} [Field K]

/-- A sum over `2 n` indices is the sum over the even ones and the sum over the odd ones. -/
theorem sum_range_two_mul (f : ℕ → K) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, f (2 * i) + ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

/-- **The even/odd recursion of the transform**, low half. -/
theorem dft_split (a : ℕ → K) (ρ : K) (n j : ℕ) :
    ∑ i ∈ range (2 * n), a i * ρ ^ (i * j) =
      ∑ i ∈ range n, a (2 * i) * (ρ ^ 2) ^ (i * j) +
        ρ ^ j * ∑ i ∈ range n, a (2 * i + 1) * (ρ ^ 2) ^ (i * j) := by
  rw [sum_range_two_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_assoc]
  · refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, add_mul, one_mul, pow_add, mul_assoc 2 i j]
    ring

/-- **The even/odd recursion of the transform**, high half, when `ρ ^ n = -1`. -/
theorem dft_split_high (a : ℕ → K) {ρ : K} {n : ℕ} (hρ : ρ ^ n = -1) (j : ℕ) :
    ∑ i ∈ range (2 * n), a i * ρ ^ (i * (j + n)) =
      ∑ i ∈ range n, a (2 * i) * (ρ ^ 2) ^ (i * j) -
        ρ ^ j * ∑ i ∈ range n, a (2 * i + 1) * (ρ ^ 2) ^ (i * j) := by
  have h : ∀ i, a i * ρ ^ (i * (j + n)) = (a i * (-1) ^ i) * ρ ^ (i * j) := fun i => by
    rw [mul_add, pow_add, show ρ ^ (i * n) = (ρ ^ n) ^ i by rw [← pow_mul, mul_comm], hρ]
    ring
  simp_rw [h]
  rw [dft_split, sub_eq_add_neg, ← mul_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [pow_mul, neg_one_sq, one_pow, mul_one]
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ, pow_mul, neg_one_sq, one_pow]
    ring

/-- A primitive root of order `2 ^ (m + 1)` has `ρ ^ (2 ^ m) = -1`. -/
theorem neg_one_of_primitive {ρ : K} {m : ℕ} (h : IsPrimitiveRoot ρ (2 ^ (m + 1))) :
    ρ ^ (2 ^ m) = -1 := by
  have h2 := h.pow_of_dvd (p := 2 ^ m) (by positivity) (pow_dvd_pow 2 (Nat.le_succ m))
  rw [pow_succ, Nat.mul_div_cancel_left _ (by positivity)] at h2
  exact h2.eq_neg_one_of_two_right

/-- **Orthogonality**: for `ζ` primitive of order `n` and `r, r' < n`,
`Σ_{i < n} ζ ^ (r * i) * ζ⁻¹ ^ (r' * i)` is `n` when `r = r'` and `0` otherwise. -/
theorem sum_pow_mul_inv_pow {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) {r r' : ℕ} (hr : r < n)
    (hr' : r' < n) :
    ∑ i ∈ range n, ζ ^ (r * i) * ζ⁻¹ ^ (r' * i) = if r = r' then (n : K) else 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hterm : ∀ i, ζ ^ (r * i) * ζ⁻¹ ^ (r' * i) = (ζ ^ r * ζ⁻¹ ^ r') ^ i := fun i => by
    rw [mul_pow, pow_mul, pow_mul]
  simp_rw [hterm]
  split_ifs with hrr
  · subst hrr
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hz)]
    simp
  · have hx1 : ζ ^ r * ζ⁻¹ ^ r' ≠ 1 := by
      intro h1
      rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hz)] at h1
      exact hrr (hζ.pow_inj hr hr' h1)
    rw [geom_sum_eq hx1, mul_pow, ← pow_mul, ← pow_mul, mul_comm r n, mul_comm r' n, pow_mul,
      pow_mul, hζ.pow_eq_one, inv_pow, hζ.pow_eq_one]
    simp

/-- A polynomial with `n` given coefficients has degree below `n`. -/
theorem degree_sum_C_mul_X_pow_lt (c : ℕ → K) (n : ℕ) :
    (∑ i ∈ range n, C (c i) * X ^ i).degree < (n : WithBot ℕ) := by
  rw [← Polynomial.mem_degreeLT (R := K)]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Polynomial.mem_degreeLT]
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le i (c i))
    (by exact_mod_cast mem_range.mp hi)

/-- **Interpolation by the inverse transform**: for `ζ` primitive of order `n`, the polynomial
whose coefficient `i` is `n⁻¹ * Σ_{r < n} v r * ζ⁻¹ ^ (r * i)` is the Lagrange interpolant of
the values `v r` at the points `ζ ^ r`. -/
theorem interpolate_eq_sum_coeff {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (v : ℕ → K) :
    Lagrange.interpolate (range n) (fun r => ζ ^ r) v =
      ∑ i ∈ range n, C ((n : K)⁻¹ * ∑ r ∈ range n, v r * ζ⁻¹ ^ (r * i)) * X ^ i := by
  have : NeZero n := ⟨by omega⟩
  have hnz : (n : K) ≠ 0 := (hζ.neZero').out
  symm
  refine Lagrange.eq_interpolate_of_eval_eq (s := range n) (v := fun r => ζ ^ r) v ?_ ?_ ?_
  · intro r hr r' hr' h
    exact hζ.pow_inj (mem_range.mp hr) (mem_range.mp hr') h
  · rw [card_range]
    exact degree_sum_C_mul_X_pow_lt _ n
  · intro r hr
    have hr := mem_range.mp hr
    rw [eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have : ∀ i ∈ range n, (n : K)⁻¹ * (∑ r' ∈ range n, v r' * ζ⁻¹ ^ (r' * i)) * (ζ ^ r) ^ i =
        (n : K)⁻¹ * ∑ r' ∈ range n, v r' * (ζ ^ (r * i) * ζ⁻¹ ^ (r' * i)) := fun i _ => by
      rw [mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun r' _ => ?_
      rw [← pow_mul]
      ring
    rw [sum_congr rfl this, ← mul_sum, sum_comm,
      sum_congr rfl fun r' hr' => by
        rw [← mul_sum, sum_pow_mul_inv_pow hζ hr (mem_range.mp hr'), mul_ite, mul_zero],
      sum_ite_eq]
    simp only [mem_range.mpr hr, ↓reduceIte]
    field_simp

/-- **Coset evaluation by a transform**: for `n ≤ N`, the value at `s * x` of the polynomial with
coefficients `c 0, …, c (n - 1)` is `Σ_{i < N} c' i * x ^ i`, where `c' i = c i * s ^ i` for
`i < n` and `0` beyond. -/
theorem eval_sum_coeff_shift (c : ℕ → K) {n N : ℕ} (hnN : n ≤ N) (s x : K) :
    (∑ i ∈ range n, C (c i) * X ^ i).eval (s * x) =
      ∑ i ∈ range N, (if i < n then c i * s ^ i else 0) * x ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnN
  rw [sum_range_add, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [sum_eq_zero (s := range m) fun i _ => by simp, add_zero]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range.mp hi, ↓reduceIte]
  rw [mul_pow]
  ring

end Cryptix.CertiFRI.Ntt

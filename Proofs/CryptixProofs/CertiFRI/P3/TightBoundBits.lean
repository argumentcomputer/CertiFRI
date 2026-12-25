import CryptixProofs.CertiFRI.P3.UnpinnedTightBound

/-!
# Security levels of the byte-level bounds

The byte-level theorems bound the probability of a bad acceptance by a polynomial in the query
counts: `tightBound S N_T N SQ Q W` (or `tightBoundE ε …`) for the theorems with a transcript
load `W`, and `cBoundE (1 / 2 ^ 128) S N_T N SQ Q` for the earlier theorems that charge
`c · M₀` field-level queries, `c = S + 11`. This file states, for every adversary at once, how
many bits these polynomials give:

* *bits in the work*: `min 1 ε ≤ T / 2 ^ λ` for every `Q` and `W`, with `T = M₀ + W` the work of
  the experiment (byte-level queries plus the 32-byte words of its transcript hashes) for the
  tight bound, and `T = M₀` for the earlier bound;
* *the linear regime*: `ε ≤ (6 T + SQ) ε₁` while `T ≤ 2 ^ k`, `ε₁` the per-round error.

The polynomials are linear in the work with slope `5 ε₁`, plus collision terms quadratic in it.
With `x = T / 2 ^ 128` the quadratic part is at most `163 x²` for the tight bound (`9` field-level
queries per byte-level query) and `(2 c² + 1) x²` for the earlier bound, so the bits in the work
are set by the point where the polynomial reaches `1`, unless `SQ` is large against the
constant work `2 N_T + N` of key generation and verification, where the work is smallest. The
hypotheses therefore bound the shard count `S`, the constant work `2 N_T + N`, and `SQ` against
`2 N_T + N`.

## Main results

* `bitsCore_le`, `bitsCore_min`, `bitsCore_six`: the bounds for an abstract polynomial of this
  shape.
* `cBoundE`, `tightBound_le_cBound`: the earlier bound, and the tight bound below it at the
  largest transcript load.
* `tightBound_bits_124`, `tightBound_bits_123_4`, `tightBound_bits_122_5`,
  `tightBoundE_bits_124_1`: bits in the work of the tight bounds.
* `tightBound_le_six_of_le_120_6`, `tightBoundE_le_six_of_le_120_2`: the linear regime of the
  tight bounds.
* `cBound_bits_123_7`, `cBound_bits_117_4`, `cBound_bits_111_4`, `cBound_bits_103_4` and
  `cBound_le_six_of_le_119_8`, `_106_9`, `_94_9`, `_78_9`: the same for the earlier bound.
-/

namespace Cryptix.CertiFRI.P3.TightBound

open ByteLinkHybrid

set_option exponentiation.threshold 1300

/-! ## Powers of two with a rational exponent -/

/-- `d · X / 2 ^ 128 ≤ X / 2 ^ λ` when `d ≤ 2 ^ (128 - λ)`, stated as
`d ^ n 2 ^ (λ n) ≤ 2 ^ (128 n)` for an `n` with `λ n` a natural number. -/
theorem mul_div_le_div_two_rpow {X d lam : ℝ} (n p : ℕ) (hn : n ≠ 0) (hX : 0 ≤ X)
    (hd : 0 ≤ d) (hlam : lam * n = p) (h : d ^ n * 2 ^ p ≤ (2 : ℝ) ^ (128 * n)) :
    d * X / 2 ^ 128 ≤ X / (2 : ℝ) ^ lam := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ lam := Real.rpow_pos_of_pos (by norm_num) lam
  have key : d * (2 : ℝ) ^ lam ≤ 2 ^ 128 := by
    have e : (d * (2 : ℝ) ^ lam) ^ n = d ^ n * 2 ^ p := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hlam, Real.rpow_natCast]
    have : (d * (2 : ℝ) ^ lam) ^ n ≤ ((2 : ℝ) ^ 128) ^ n := by
      rw [e, ← pow_mul]
      exact h
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).1 this
  rw [div_le_div_iff₀ (by positivity) h2]
  nlinarith [mul_le_mul_of_nonneg_right key hX]

/-- `2 ^ k ≤ e · 2 ^ m`, stated as `2 ^ (k n) ≤ e ^ n 2 ^ (m n)` for an `n` with `k n` a natural
number. -/
theorem two_rpow_le_mul {k e : ℝ} (n p m : ℕ) (hn : n ≠ 0) (he : 0 ≤ e) (hk : k * n = p)
    (h : (2 : ℝ) ^ p ≤ e ^ n * 2 ^ (m * n)) : (2 : ℝ) ^ k ≤ e * 2 ^ m := by
  have e1 : ((2 : ℝ) ^ k) ^ n = 2 ^ p := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hk, Real.rpow_natCast]
  have : ((2 : ℝ) ^ k) ^ n ≤ (e * 2 ^ m) ^ n := by
    rw [e1, mul_pow, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).1 this

/-! ## The abstract polynomial -/

section Core

variable {ε a ρ B X X0 m0 m sq nt K : ℝ}

/-- **The polynomial against the work.** For `m0 ≤ X` byte-level and `m ≤ a X + K` field-level
queries, where the constants `K + sq + nt` are at most `ρ X0` and `X0 ≤ min X B`, the polynomial
is at most `ε (5 X + sq) + ((4 a² + 2) X² + Λ X) / 2 ^ 257`. -/
theorem bitsCore_le (hε : 0 ≤ ε) (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hX0 : 0 ≤ X0) (hX0X : X0 ≤ X)
    (hX0B : X0 ≤ B) (hm0 : 0 ≤ m0) (hm0X : m0 ≤ X) (hm : 0 ≤ m) (hmX : m ≤ a * X + K)
    (hsq : 0 ≤ sq) (hnt : 0 ≤ nt) (hK : 0 ≤ K) (hK' : K + sq + nt ≤ ρ * X0) :
    2 ^ 257 * ((5 * m0 + sq) * ε + 3 * (m + sq + nt) ^ 2 / 2 ^ 257 +
        (m0 * (m0 - 1) + m0) / 2 ^ 256 + m * (m + 1) / 2 ^ 257) ≤
      2 ^ 257 * ε * (5 * X + sq) + (4 * a ^ 2 + 2) * X ^ 2 +
        (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) * X := by
  have hX : 0 ≤ X := hX0.trans hX0X
  set K' := K + sq + nt with hK'def
  have hK'0 : 0 ≤ K' := by rw [hK'def]; linarith
  have h1 : m + sq + nt ≤ a * X + K' := by rw [hK'def]; linarith
  have h1' : (m + sq + nt) ^ 2 ≤ (a * X + K') ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h2 : m * (m + 1) ≤ (a * X + K') * (a * X + K' + 1) := by
    have : m ≤ a * X + K' := by rw [hK'def]; linarith
    exact mul_le_mul this (by linarith) (by linarith) (by positivity)
  have h3 : m0 ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hm0 hm0X 2
  have hK'B : K' ≤ ρ * B := hK'.trans (mul_le_mul_of_nonneg_left hX0B hρ)
  have hK'X : K' ≤ ρ * X := hK'.trans (mul_le_mul_of_nonneg_left hX0X hρ)
  have h4 : 8 * a * X * K' ≤ 8 * a * X * (ρ * B) :=
    mul_le_mul_of_nonneg_left hK'B (by positivity)
  have h5 : K' ^ 2 ≤ ρ ^ 2 * B * X := by
    have e1 : K' ^ 2 ≤ (ρ * X0) ^ 2 := pow_le_pow_left₀ hK'0 hK' 2
    have e2 : X0 * X0 ≤ B * X := mul_le_mul hX0B hX0X hX0 (hX0.trans hX0B)
    have e3 : (ρ * X0) ^ 2 ≤ ρ ^ 2 * B * X := by
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ρ)
      nlinarith
    linarith
  have h6 : m0 * ε ≤ X * ε := mul_le_mul_of_nonneg_right hm0X hε
  have e : 2 ^ 257 * ((5 * m0 + sq) * ε + 3 * (m + sq + nt) ^ 2 / 2 ^ 257 +
        (m0 * (m0 - 1) + m0) / 2 ^ 256 + m * (m + 1) / 2 ^ 257) =
      2 ^ 257 * ((5 * m0 + sq) * ε) + 3 * (m + sq + nt) ^ 2 + 2 * m0 ^ 2 + m * (m + 1) := by
    ring
  rw [e]
  nlinarith [h1', h2, h3, h4, h5, hK'X, h6]

set_option maxRecDepth 4000 in
/-- **Bits in the work, abstractly.** Under the hypotheses of `bitsCore_le` and `sq ≤ r X0`,
`min 1 (polynomial) ≤ d X / 2 ^ 128` when the two numeric conditions `hA` (for `X ≤ G`, where
`sq ≤ r X`) and `hB` (for `G < X < 2 ^ 128 / d`, where `sq ≤ r B X / G`) hold. -/
theorem bitsCore_min {d r G : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hX0 : 0 ≤ X0)
    (hX0X : X0 ≤ X) (hX0B : X0 ≤ B) (hm0 : 0 ≤ m0) (hm0X : m0 ≤ X) (hm : 0 ≤ m)
    (hmX : m ≤ a * X + K) (hsq : 0 ≤ sq) (hnt : 0 ≤ nt) (hK : 0 ≤ K)
    (hK' : K + sq + nt ≤ ρ * X0) (hd : 0 < d) (hG : 0 < G) (hr : 0 ≤ r)
    (hsqr : sq ≤ r * X0)
    (hA : 2 ^ 257 * ε * (5 + r) + (4 * a ^ 2 + 2) * G +
        (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 129 * d)
    (hB : 2 ^ 257 * ε * (5 + r * B / G) + (4 * a ^ 2 + 2) * (2 ^ 128 / d) +
        (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 129 * d) :
    min 1 ((5 * m0 + sq) * ε + 3 * (m + sq + nt) ^ 2 / 2 ^ 257 +
        (m0 * (m0 - 1) + m0) / 2 ^ 256 + m * (m + 1) / 2 ^ 257) ≤ d * X / 2 ^ 128 := by
  have hcore := bitsCore_le hε ha hρ hX0 hX0X hX0B hm0 hm0X hm hmX hsq hnt hK hK'
  set f := (5 * m0 + sq) * ε + 3 * (m + sq + nt) ^ 2 / 2 ^ 257 +
    (m0 * (m0 - 1) + m0) / 2 ^ 256 + m * (m + 1) / 2 ^ 257
  set Λ := 8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ
  have hX : 0 ≤ X := hX0.trans hX0X
  by_cases h1 : 1 ≤ d * X / 2 ^ 128
  · exact (min_le_left _ _).trans h1
  replace h1 := lt_of_not_ge h1
  refine (min_le_right _ _).trans ?_
  have hXd : d * X < 2 ^ 128 := by
    rwa [div_lt_one (by positivity)] at h1
  suffices hs : 2 ^ 257 * f ≤ 2 ^ 129 * d * X by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hε' : 0 ≤ 2 ^ 257 * ε := mul_nonneg (pow_nonneg (by norm_num) _) hε
  rcases le_or_gt X G with hXG | hGX
  · have hsqX : sq ≤ r * X := hsqr.trans (mul_le_mul_of_nonneg_left hX0X hr)
    have e1 : 2 ^ 257 * ε * sq ≤ 2 ^ 257 * ε * (r * X) := mul_le_mul_of_nonneg_left hsqX hε'
    have e2 : (4 * a ^ 2 + 2) * X ^ 2 ≤ (4 * a ^ 2 + 2) * (G * X) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have e3 := mul_le_mul_of_nonneg_left hA hX
    nlinarith
  · have hsqX : sq ≤ r * B / G * X := by
      have h1 : sq ≤ r * B := hsqr.trans (mul_le_mul_of_nonneg_left hX0B hr)
      have h2 : r * B ≤ r * B / G * X := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hG]
        exact mul_le_mul_of_nonneg_left hGX.le (mul_nonneg hr (hX0.trans hX0B))
      linarith
    have e1 : 2 ^ 257 * ε * sq ≤ 2 ^ 257 * ε * (r * B / G * X) :=
      mul_le_mul_of_nonneg_left hsqX hε'
    have hXd' : X ≤ 2 ^ 128 / d := by
      rw [le_div_iff₀ hd]
      linarith
    have e2 : (4 * a ^ 2 + 2) * X ^ 2 ≤ (4 * a ^ 2 + 2) * (2 ^ 128 / d * X) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have e3 := mul_le_mul_of_nonneg_left hB hX
    nlinarith

/-- **The linear regime, abstractly.** Under the hypotheses of `bitsCore_le`, the polynomial is at
most `ε (6 X + sq)` while `X ≤ Xk`, when `(4 a² + 2) Xk + Λ ≤ 2 ^ 257 ε`. -/
theorem bitsCore_six {Xk : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hX0 : 0 ≤ X0)
    (hX0X : X0 ≤ X) (hX0B : X0 ≤ B) (hm0 : 0 ≤ m0) (hm0X : m0 ≤ X) (hm : 0 ≤ m)
    (hmX : m ≤ a * X + K) (hsq : 0 ≤ sq) (hnt : 0 ≤ nt) (hK : 0 ≤ K)
    (hK' : K + sq + nt ≤ ρ * X0) (hXk : X ≤ Xk)
    (hk : (4 * a ^ 2 + 2) * Xk + (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 257 * ε) :
    (5 * m0 + sq) * ε + 3 * (m + sq + nt) ^ 2 / 2 ^ 257 +
        (m0 * (m0 - 1) + m0) / 2 ^ 256 + m * (m + 1) / 2 ^ 257 ≤ ε * (6 * X + sq) := by
  have hcore := bitsCore_le hε ha hρ hX0 hX0X hX0B hm0 hm0X hm hmX hsq hnt hK hK'
  have hX : 0 ≤ X := hX0.trans hX0X
  have e2 : (4 * a ^ 2 + 2) * X ^ 2 ≤ (4 * a ^ 2 + 2) * (Xk * X) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have e3 := mul_le_mul_of_nonneg_left hk hX
  nlinarith

end Core

/-! ## The tight bounds -/

theorem tightBound_eq_tightBoundE (S NT N SQ Q W : ℕ) :
    tightBound S NT N SQ Q W = tightBoundE (1 / 2 ^ 128) S NT N SQ Q W := by
  unfold tightBound tightBoundE
  ring

theorem tightBoundE_eq (ε : ℝ) (S NT N SQ Q W : ℕ) :
    tightBoundE ε S NT N SQ Q W =
      (5 * (((NT + Q) + (NT + N) : ℕ) : ℝ) + SQ) * ε +
        3 * ((tightQueries S NT N Q W : ℕ) + (SQ : ℝ) + NT) ^ 2 / 2 ^ 257 +
        ((((NT + Q) + (NT + N) : ℕ) : ℝ) * ((((NT + Q) + (NT + N) : ℕ) : ℝ) - 1) +
          (((NT + Q) + (NT + N) : ℕ) : ℝ)) / 2 ^ 256 +
        ((tightQueries S NT N Q W : ℕ) : ℝ) * (((tightQueries S NT N Q W : ℕ) : ℝ) + 1) /
          2 ^ 257 := by
  unfold tightBoundE hybridLossCost
  push_cast
  ring

/-- **Bits in the work of `tightBoundE`, generic form**: for `S + 2 + r ≤ ρ`,
`2 N_T + N ≤ B` and `SQ ≤ r (2 N_T + N)`, under the numeric conditions `hA` and `hB` at `a = 9`,
`min 1 (tightBoundE ε …) ≤ d T / 2 ^ 128` with `T = M₀ + W`. -/
theorem min_tightBoundE_le_of {ε d r ρ B G : ℝ} (S NT N SQ Q W : ℕ) (hε : 0 ≤ ε) (hd : 0 < d)
    (hr : 0 ≤ r) (hG : 0 < G) (hS : (S : ℝ) + 2 + r ≤ ρ)
    (hB0 : ((NT + (NT + N) : ℕ) : ℝ) ≤ B) (hSQ : (SQ : ℝ) ≤ r * ((NT + (NT + N) : ℕ) : ℝ))
    (hA : 2 ^ 257 * ε * (5 + r) + (4 * 9 ^ 2 + 2) * G +
        (8 * 9 * ρ * B + 9 + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 129 * d)
    (hB : 2 ^ 257 * ε * (5 + r * B / G) + (4 * 9 ^ 2 + 2) * (2 ^ 128 / d) +
        (8 * 9 * ρ * B + 9 + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 129 * d) :
    min 1 (tightBoundE ε S NT N SQ Q W) ≤
      d * (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 128 := by
  rw [tightBoundE_eq]
  have hX0 : (0 : ℝ) ≤ ((NT + (NT + N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hρ : 0 ≤ ρ := by have : (0 : ℝ) ≤ S := Nat.cast_nonneg _; linarith
  refine bitsCore_min (a := 9) (K := ((NT + (NT + N) : ℕ) : ℝ) * ((S : ℝ) + 1))
    (X0 := ((NT + (NT + N) : ℕ) : ℝ)) hε (by norm_num) hρ hX0 ?_ hB0 (Nat.cast_nonneg _) ?_
    (Nat.cast_nonneg _) ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) ?_ hd hG hr
    hSQ hA hB
  · exact_mod_cast (by omega)
  · exact_mod_cast (by omega)
  · unfold tightQueries
    push_cast
    nlinarith
  · have h1 : ((NT + (NT + N) : ℕ) : ℝ) * ((S : ℝ) + 2 + r) ≤
        ((NT + (NT + N) : ℕ) : ℝ) * ρ := mul_le_mul_of_nonneg_left hS hX0
    have h2 : (NT : ℝ) ≤ ((NT + (NT + N) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith

/-- **The linear regime of `tightBoundE`, generic form**: `tightBoundE ε … ≤ ε (6 T + SQ)` while
`T ≤ Xk`, under the numeric condition `hk` at `a = 9`. -/
theorem tightBoundE_le_six_of {ε r ρ B Xk : ℝ} (S NT N SQ Q W : ℕ) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hS : (S : ℝ) + 2 + r ≤ ρ)
    (hB0 : ((NT + (NT + N) : ℕ) : ℝ) ≤ B) (hSQ : (SQ : ℝ) ≤ r * ((NT + (NT + N) : ℕ) : ℝ))
    (hT : (((NT + Q) + (NT + N) + W : ℕ) : ℝ) ≤ Xk)
    (hk : (4 * 9 ^ 2 + 2) * Xk + (8 * 9 * ρ * B + 9 + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 257 * ε) :
    tightBoundE ε S NT N SQ Q W ≤ ε * (6 * (((NT + Q) + (NT + N) + W : ℕ) : ℝ) + SQ) := by
  rw [tightBoundE_eq]
  have hX0 : (0 : ℝ) ≤ ((NT + (NT + N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hρ : 0 ≤ ρ := by have : (0 : ℝ) ≤ S := Nat.cast_nonneg _; linarith
  refine bitsCore_six (a := 9) (K := ((NT + (NT + N) : ℕ) : ℝ) * ((S : ℝ) + 1))
    (X0 := ((NT + (NT + N) : ℕ) : ℝ)) hε (by norm_num) hρ hX0 ?_ hB0 (Nat.cast_nonneg _) ?_
    (Nat.cast_nonneg _) ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) ?_ hT hk
  · exact_mod_cast (by omega)
  · exact_mod_cast (by omega)
  · unfold tightQueries
    push_cast
    nlinarith
  · have h1 : ((NT + (NT + N) : ℕ) : ℝ) * ((S : ℝ) + 2 + r) ≤
        ((NT + (NT + N) : ℕ) : ℝ) * ρ := mul_le_mul_of_nonneg_left hS hX0
    have h2 : (NT : ℝ) ≤ ((NT + (NT + N) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith

/-- **124 bits in the work, up to `2 ^ 16` shards.** For `S ≤ 2 ^ 16`, `2 N_T + N ≤ 2 ^ 48` and
`SQ ≤ 2 (2 N_T + N)`, every adversary: `min 1 (tightBound …) ≤ T / 2 ^ 124`, `T = M₀ + W`. -/
theorem tightBound_bits_124 (S NT N SQ Q W : ℕ) (hS : S ≤ 2 ^ 16)
    (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 2 * (NT + (NT + N))) :
    min 1 (tightBound S NT N SQ Q W) ≤ (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  rw [tightBound_eq_tightBoundE]
  have hS' : (S : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hS
  have h := min_tightBoundE_le_of (ε := 1 / 2 ^ 128) (d := 16) (r := 2) (ρ := 2 ^ 16 + 4)
    (B := 2 ^ 48) (G := 2 ^ 100) S NT N SQ Q W (by positivity) (by norm_num) (by norm_num)
    (by positivity) (by linarith) (by exact_mod_cast hN) (by exact_mod_cast hSQ) (by norm_num)
    (by norm_num)
  refine h.trans (le_of_eq ?_)
  ring

/-- **123.4 bits in the work, up to `2 ^ 24` shards, for `4 SQ ≤ 75 (2 N_T + N)`**, every
adversary: `min 1 (tightBound …) ≤ T / 2 ^ 123.4`, `T = M₀ + W`. -/
theorem tightBound_bits_123_4 (S NT N SQ Q W : ℕ) (hS : S ≤ 2 ^ 24)
    (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : 4 * SQ ≤ 75 * (NT + (NT + N))) :
    min 1 (tightBound S NT N SQ Q W) ≤
      (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (123.4 : ℝ) := by
  rw [tightBound_eq_tightBoundE]
  have hS' : (S : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hS
  have hSQ' : (4 * SQ : ℕ) ≤ ((75 * (NT + (NT + N)) : ℕ) : ℝ) := by exact_mod_cast hSQ
  push_cast at hSQ'
  have h := min_tightBoundE_le_of (ε := 1 / 2 ^ 128) (d := 97 / 4) (r := 75 / 4)
    (ρ := 2 ^ 24 + 2 + 75 / 4) (B := 2 ^ 48) (G := 2 ^ 100) S NT N SQ Q W (by positivity)
    (by norm_num) (by norm_num) (by positivity) (by linarith) (by exact_mod_cast hN)
    (by push_cast; linarith) (by norm_num)
    (by norm_num)
  refine h.trans (mul_div_le_div_two_rpow (lam := 123.4) 5 617 (by norm_num) (Nat.cast_nonneg _)
    (by norm_num) (by norm_num) (by norm_num))

/-- **122.5 bits in the work, up to `2 ^ 24` shards, for `SQ ≤ 40 (2 N_T + N)`**, every
adversary: `min 1 (tightBound …) ≤ T / 2 ^ 122.5`, `T = M₀ + W`. -/
theorem tightBound_bits_122_5 (S NT N SQ Q W : ℕ) (hS : S ≤ 2 ^ 24)
    (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 40 * (NT + (NT + N))) :
    min 1 (tightBound S NT N SQ Q W) ≤
      (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (122.5 : ℝ) := by
  rw [tightBound_eq_tightBoundE]
  have hS' : (S : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hS
  have h := min_tightBoundE_le_of (ε := 1 / 2 ^ 128) (d := 181 / 4) (r := 40) (ρ := 2 ^ 24 + 42)
    (B := 2 ^ 48) (G := 2 ^ 100) S NT N SQ Q W (by positivity) (by norm_num) (by norm_num)
    (by positivity) (by linarith) (by exact_mod_cast hN) (by exact_mod_cast hSQ) (by norm_num)
    (by norm_num)
  refine h.trans (mul_div_le_div_two_rpow (lam := 122.5) 2 245 (by norm_num) (Nat.cast_nonneg _)
    (by norm_num) (by norm_num) (by norm_num))

/-- **124.1 bits in the work at the per-round error `(3/4)/2^128 + 1/2^150`**, up to `2 ^ 16`
shards, every adversary: `min 1 (tightBoundE ε₁ …) ≤ T / 2 ^ 124.1`, `T = M₀ + W`. -/
theorem tightBoundE_bits_124_1 (S NT N SQ Q W : ℕ) (hS : S ≤ 2 ^ 16)
    (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 2 * (NT + (NT + N))) :
    min 1 (tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) S NT N SQ Q W) ≤
      (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  have hS' : (S : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hS
  have h := min_tightBoundE_le_of (ε := (3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) (d := 149 / 10)
    (r := 2) (ρ := 2 ^ 16 + 4) (B := 2 ^ 48) (G := 2 ^ 100) S NT N SQ Q W (by positivity)
    (by norm_num) (by norm_num) (by positivity) (by linarith) (by exact_mod_cast hN)
    (by exact_mod_cast hSQ) (by norm_num) (by norm_num)
  refine h.trans (mul_div_le_div_two_rpow (lam := 124.1) 10 1241 (by norm_num) (Nat.cast_nonneg _)
    (by norm_num) (by norm_num) (by norm_num))

/-- **The linear regime of the tight bound below `2 ^ 120.6`**, up to `2 ^ 24` shards:
`tightBound … ≤ (6 T + SQ) / 2 ^ 128` for `T ≤ 2 ^ 120.6`. -/
theorem tightBound_le_six_of_le_120_6 (S NT N SQ Q W : ℕ) (hS : S ≤ 2 ^ 24)
    (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 40 * (NT + (NT + N)))
    (hT : (((NT + Q) + (NT + N) + W : ℕ) : ℝ) ≤ 2 ^ (120.6 : ℝ)) :
    tightBound S NT N SQ Q W ≤ (6 * (((NT + Q) + (NT + N) + W : ℕ) : ℝ) + SQ) / 2 ^ 128 := by
  rw [tightBound_eq_tightBoundE]
  have hS' : (S : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hS
  have hk : (2 : ℝ) ^ (120.6 : ℝ) ≤ 152 / 100 * 2 ^ 120 :=
    two_rpow_le_mul (k := 120.6) 5 603 120 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := tightBoundE_le_six_of (ε := 1 / 2 ^ 128) (r := 40) (ρ := 2 ^ 24 + 42)
    (B := 2 ^ 48) S NT N SQ Q W (by positivity) (by norm_num) (by linarith)
    (by exact_mod_cast hN) (by exact_mod_cast hSQ) (hT.trans hk) (by norm_num)
  refine h.trans (le_of_eq ?_)
  ring

/-- **The linear regime at the per-round error `(3/4)/2^128 + 1/2^150` below `2 ^ 120.2`**, up to
`2 ^ 24` shards: `tightBoundE ε₁ … ≤ (6 T + SQ) ε₁` for `T ≤ 2 ^ 120.2`. -/
theorem tightBoundE_le_six_of_le_120_2 (S NT N SQ Q W : ℕ) (hS : S ≤ 2 ^ 24)
    (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 40 * (NT + (NT + N)))
    (hT : (((NT + Q) + (NT + N) + W : ℕ) : ℝ) ≤ 2 ^ (120.2 : ℝ)) :
    tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) S NT N SQ Q W ≤
      (6 * (((NT + Q) + (NT + N) + W : ℕ) : ℝ) + SQ) *
        ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) := by
  have hS' : (S : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hS
  have hk : (2 : ℝ) ^ (120.2 : ℝ) ≤ 115 / 100 * 2 ^ 120 :=
    two_rpow_le_mul (k := 120.2) 5 601 120 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := tightBoundE_le_six_of (ε := (3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) (r := 40)
    (ρ := 2 ^ 24 + 42) (B := 2 ^ 48) S NT N SQ Q W (by positivity) (by norm_num) (by linarith)
    (by exact_mod_cast hN) (by exact_mod_cast hSQ) (hT.trans hk) (by norm_num)
  refine h.trans (le_of_eq ?_)
  ring

/-! ## The earlier bound, at `c · M₀` field-level queries -/

/-- **The bound of the earlier byte-level theorems** with per-round error `ε`: the field-level
queries are charged at `c · M₀`, `c = S + 11`. At `ε = 1 / 2 ^ 128` it is the right-hand side of
`tightBound_le_c` (`cBound_eq`). -/
noncomputable def cBoundE (ε : ℝ) (S NT N SQ Q : ℕ) : ℝ :=
  ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ε +
    3 * (((S + 11) * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
    hybridLossCost ((S + 11) * ((NT + Q) + (NT + N))) ((NT + Q) + (NT + N))

theorem cBound_eq (S NT N SQ Q : ℕ) :
    cBoundE (1 / 2 ^ 128) S NT N SQ Q =
      ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
        3 * (((S + 11) * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
            ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
          1 / 2 ^ 256 * (((S + 11) * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
            ((((S + 11) * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  unfold cBoundE hybridLossCost
  ring

/-- At the largest transcript load the tight bound is at most the earlier bound. -/
theorem tightBound_le_cBound (S NT N SQ Q : ℕ) :
    tightBound S NT N SQ Q (Q * (S + 1)) ≤ cBoundE (1 / 2 ^ 128) S NT N SQ Q := by
  rw [cBound_eq]
  exact tightBound_le_c S NT N SQ Q

theorem cBoundE_eq (ε : ℝ) (S NT N SQ Q : ℕ) :
    cBoundE ε S NT N SQ Q =
      (5 * (((NT + Q) + (NT + N) : ℕ) : ℝ) + SQ) * ε +
        3 * (((S + 11) * ((NT + Q) + (NT + N)) : ℕ) + (SQ : ℝ) + NT) ^ 2 / 2 ^ 257 +
        ((((NT + Q) + (NT + N) : ℕ) : ℝ) * ((((NT + Q) + (NT + N) : ℕ) : ℝ) - 1) +
          (((NT + Q) + (NT + N) : ℕ) : ℝ)) / 2 ^ 256 +
        (((S + 11) * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
          ((((S + 11) * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 ^ 257 := by
  unfold cBoundE hybridLossCost
  push_cast
  ring

/-- **Bits in `M₀` of the earlier bound, generic form**: for `S + 11 ≤ a`, `r + 1 ≤ ρ`,
`2 N_T + N ≤ B` and `SQ ≤ r (2 N_T + N)`, under `hA` and `hB`,
`min 1 (cBoundE ε …) ≤ d M₀ / 2 ^ 128`. -/
theorem min_cBoundE_le_of {ε d r a ρ B G : ℝ} (S NT N SQ Q : ℕ) (hε : 0 ≤ ε) (hd : 0 < d)
    (hr : 0 ≤ r) (hG : 0 < G) (hS : (S : ℝ) + 11 ≤ a) (hρ : r + 1 ≤ ρ)
    (hB0 : ((NT + (NT + N) : ℕ) : ℝ) ≤ B) (hSQ : (SQ : ℝ) ≤ r * ((NT + (NT + N) : ℕ) : ℝ))
    (hA : 2 ^ 257 * ε * (5 + r) + (4 * a ^ 2 + 2) * G +
        (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 129 * d)
    (hB : 2 ^ 257 * ε * (5 + r * B / G) + (4 * a ^ 2 + 2) * (2 ^ 128 / d) +
        (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 129 * d) :
    min 1 (cBoundE ε S NT N SQ Q) ≤ d * (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ 128 := by
  rw [cBoundE_eq]
  have hX0 : (0 : ℝ) ≤ ((NT + (NT + N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  refine bitsCore_min (a := a) (K := 0) (ρ := ρ) (X0 := ((NT + (NT + N) : ℕ) : ℝ)) hε
    (by linarith) (by linarith) hX0 ?_ hB0 (Nat.cast_nonneg _) le_rfl (Nat.cast_nonneg _) ?_
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl ?_ hd hG hr hSQ hA hB
  · exact_mod_cast (by omega)
  · push_cast
    have : (0 : ℝ) ≤ ((NT + Q) + (NT + N) : ℕ) := Nat.cast_nonneg _
    push_cast at this
    nlinarith
  · have h1 : ((NT + (NT + N) : ℕ) : ℝ) * (r + 1) ≤ ((NT + (NT + N) : ℕ) : ℝ) * ρ :=
      mul_le_mul_of_nonneg_left hρ hX0
    have h2 : (NT : ℝ) ≤ ((NT + (NT + N) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith

/-- **The linear regime of the earlier bound, generic form**: `cBoundE ε … ≤ ε (6 M₀ + SQ)` while
`M₀ ≤ Xk`, under `hk`. -/
theorem cBoundE_le_six_of {ε r a ρ B Xk : ℝ} (S NT N SQ Q : ℕ) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hS : (S : ℝ) + 11 ≤ a) (hρ : r + 1 ≤ ρ)
    (hB0 : ((NT + (NT + N) : ℕ) : ℝ) ≤ B) (hSQ : (SQ : ℝ) ≤ r * ((NT + (NT + N) : ℕ) : ℝ))
    (hT : (((NT + Q) + (NT + N) : ℕ) : ℝ) ≤ Xk)
    (hk : (4 * a ^ 2 + 2) * Xk + (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 257 * ε) :
    cBoundE ε S NT N SQ Q ≤ ε * (6 * (((NT + Q) + (NT + N) : ℕ) : ℝ) + SQ) := by
  rw [cBoundE_eq]
  have hX0 : (0 : ℝ) ≤ ((NT + (NT + N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  refine bitsCore_six (a := a) (K := 0) (ρ := ρ) (X0 := ((NT + (NT + N) : ℕ) : ℝ)) hε
    (by linarith) (by linarith) hX0 ?_ hB0 (Nat.cast_nonneg _) le_rfl (Nat.cast_nonneg _) ?_
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl ?_ hT hk
  · exact_mod_cast (by omega)
  · push_cast
    have : (0 : ℝ) ≤ ((NT + Q) + (NT + N) : ℕ) := Nat.cast_nonneg _
    push_cast at this
    nlinarith
  · have h1 : ((NT + (NT + N) : ℕ) : ℝ) * (r + 1) ≤ ((NT + (NT + N) : ℕ) : ℝ) * ρ :=
      mul_le_mul_of_nonneg_left hρ hX0
    have h2 : (NT : ℝ) ≤ ((NT + (NT + N) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith

set_option maxRecDepth 4000 in
/-- **123.7 bits in `M₀` of the earlier bound at one shard** (`c = 12`), for every per-round error
`ε ≤ 1 / 2 ^ 128`: `min 1 (cBoundE ε …) ≤ M₀ / 2 ^ 123.7`. -/
theorem cBound_bits_123_7 {ε : ℝ} (S NT N SQ Q : ℕ) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2 ^ 128)
    (hS : S ≤ 1) (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 2 * (NT + (NT + N))) :
    min 1 (cBoundE ε S NT N SQ Q) ≤ (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ (123.7 : ℝ) := by
  have hS' : (S : ℝ) ≤ 1 := by exact_mod_cast hS
  have he : 2 ^ 257 * ε ≤ 2 ^ 129 := by
    have := mul_le_mul_of_nonneg_left hε' (by positivity : (0 : ℝ) ≤ 2 ^ 257)
    norm_num at this ⊢
    linarith
  have h := min_cBoundE_le_of (d := 1969 / 100) (r := 2) (a := 12) (ρ := 3) (B := 2 ^ 48)
    (G := 2 ^ 100) S NT N SQ Q hε (by norm_num) (by norm_num) (by positivity) (by linarith)
    (by norm_num) (by exact_mod_cast hN) (by exact_mod_cast hSQ) (by nlinarith) (by nlinarith)
  refine h.trans (mul_div_le_div_two_rpow (lam := 123.7) 10 1237 (by norm_num) (Nat.cast_nonneg _)
    (by norm_num) (by norm_num) (by norm_num))

set_option maxRecDepth 4000 in
/-- **117.4 bits in `M₀` of the earlier bound up to `2 ^ 10` shards**, `ε ≤ 1 / 2 ^ 128`. -/
theorem cBound_bits_117_4 {ε : ℝ} (S NT N SQ Q : ℕ) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2 ^ 128)
    (hS : S ≤ 2 ^ 10) (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 2 * (NT + (NT + N))) :
    min 1 (cBoundE ε S NT N SQ Q) ≤ (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ (117.4 : ℝ) := by
  have hS' : (S : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hS
  have he : 2 ^ 257 * ε ≤ 2 ^ 129 := by
    have := mul_le_mul_of_nonneg_left hε' (by positivity : (0 : ℝ) ≤ 2 ^ 257)
    norm_num at this ⊢
    linarith
  have h := min_cBoundE_le_of (d := 1550) (r := 2) (a := 2 ^ 10 + 11) (ρ := 3) (B := 2 ^ 48)
    (G := 2 ^ 100) S NT N SQ Q hε (by norm_num) (by norm_num) (by positivity) (by linarith)
    (by norm_num) (by exact_mod_cast hN) (by exact_mod_cast hSQ) (by nlinarith) (by nlinarith)
  refine h.trans (mul_div_le_div_two_rpow (lam := 117.4) 5 587 (by norm_num) (Nat.cast_nonneg _)
    (by norm_num) (by norm_num) (by norm_num))

set_option maxRecDepth 4000 in
/-- **111.4 bits in `M₀` of the earlier bound up to `2 ^ 16` shards**, `ε ≤ 1 / 2 ^ 128`. -/
theorem cBound_bits_111_4 {ε : ℝ} (S NT N SQ Q : ℕ) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2 ^ 128)
    (hS : S ≤ 2 ^ 16) (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 2 * (NT + (NT + N))) :
    min 1 (cBoundE ε S NT N SQ Q) ≤ (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ (111.4 : ℝ) := by
  have hS' : (S : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hS
  have he : 2 ^ 257 * ε ≤ 2 ^ 129 := by
    have := mul_le_mul_of_nonneg_left hε' (by positivity : (0 : ℝ) ≤ 2 ^ 257)
    norm_num at this ⊢
    linarith
  have h := min_cBoundE_le_of (d := 99000) (r := 2) (a := 2 ^ 16 + 11) (ρ := 3) (B := 2 ^ 48)
    (G := 2 ^ 100) S NT N SQ Q hε (by norm_num) (by norm_num) (by positivity) (by linarith)
    (by norm_num) (by exact_mod_cast hN) (by exact_mod_cast hSQ) (by nlinarith) (by nlinarith)
  refine h.trans (mul_div_le_div_two_rpow (lam := 111.4) 5 557 (by norm_num) (Nat.cast_nonneg _)
    (by norm_num) (by norm_num) (by norm_num))

set_option maxRecDepth 4000 in
/-- **103.4 bits in `M₀` of the earlier bound up to `2 ^ 24` shards**, `ε ≤ 1 / 2 ^ 128`. -/
theorem cBound_bits_103_4 {ε : ℝ} (S NT N SQ Q : ℕ) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2 ^ 128)
    (hS : S ≤ 2 ^ 24) (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 40 * (NT + (NT + N))) :
    min 1 (cBoundE ε S NT N SQ Q) ≤ (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ (103.4 : ℝ) := by
  have hS' : (S : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hS
  have he : 2 ^ 257 * ε ≤ 2 ^ 129 := by
    have := mul_le_mul_of_nonneg_left hε' (by positivity : (0 : ℝ) ≤ 2 ^ 257)
    norm_num at this ⊢
    linarith
  have h := min_cBoundE_le_of (d := 25400000) (r := 40) (a := 2 ^ 24 + 11) (ρ := 41)
    (B := 2 ^ 48) (G := 2 ^ 100) S NT N SQ Q hε (by norm_num) (by norm_num) (by positivity)
    (by linarith) (by norm_num) (by exact_mod_cast hN) (by exact_mod_cast hSQ) (by nlinarith)
    (by nlinarith)
  refine h.trans (mul_div_le_div_two_rpow (lam := 103.4) 5 517 (by norm_num) (Nat.cast_nonneg _)
    (by norm_num) (by norm_num) (by norm_num))

/-- **The linear regime of the earlier bound at one shard below `2 ^ 119.8`.** -/
theorem cBound_le_six_of_le_119_8 (S NT N SQ Q : ℕ) (hS : S ≤ 1)
    (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 40 * (NT + (NT + N)))
    (hT : (((NT + Q) + (NT + N) : ℕ) : ℝ) ≤ 2 ^ (119.8 : ℝ)) :
    cBoundE (1 / 2 ^ 128) S NT N SQ Q ≤ (6 * (((NT + Q) + (NT + N) : ℕ) : ℝ) + SQ) / 2 ^ 128 := by
  have hS' : (S : ℝ) ≤ 1 := by exact_mod_cast hS
  have hk : (2 : ℝ) ^ (119.8 : ℝ) ≤ 7 / 4 * 2 ^ 119 :=
    two_rpow_le_mul (k := 119.8) 5 599 119 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := cBoundE_le_six_of (ε := 1 / 2 ^ 128) (r := 40) (a := 12) (ρ := 41) (B := 2 ^ 48)
    S NT N SQ Q
    (by positivity) (by norm_num) (by linarith) (by norm_num) (by exact_mod_cast hN)
    (by exact_mod_cast hSQ) (hT.trans hk) (by norm_num)
  refine h.trans (le_of_eq ?_)
  ring

/-- **The linear regime of the earlier bound up to `2 ^ 10` shards below `2 ^ 106.9`.** -/
theorem cBound_le_six_of_le_106_9 (S NT N SQ Q : ℕ) (hS : S ≤ 2 ^ 10)
    (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 40 * (NT + (NT + N)))
    (hT : (((NT + Q) + (NT + N) : ℕ) : ℝ) ≤ 2 ^ (106.9 : ℝ)) :
    cBoundE (1 / 2 ^ 128) S NT N SQ Q ≤ (6 * (((NT + Q) + (NT + N) : ℕ) : ℝ) + SQ) / 2 ^ 128 := by
  have hS' : (S : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hS
  have hk : (2 : ℝ) ^ (106.9 : ℝ) ≤ 187 / 100 * 2 ^ 106 :=
    two_rpow_le_mul (k := 106.9) 10 1069 106 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := cBoundE_le_six_of (ε := 1 / 2 ^ 128) (r := 40) (a := 2 ^ 10 + 11) (ρ := 41)
    (B := 2 ^ 48) S NT N SQ Q
    (by positivity) (by norm_num) (by linarith) (by norm_num) (by exact_mod_cast hN)
    (by exact_mod_cast hSQ) (hT.trans hk) (by norm_num)
  refine h.trans (le_of_eq ?_)
  ring

/-- **The linear regime of the earlier bound up to `2 ^ 16` shards below `2 ^ 94.9`.** -/
theorem cBound_le_six_of_le_94_9 (S NT N SQ Q : ℕ) (hS : S ≤ 2 ^ 16)
    (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 40 * (NT + (NT + N)))
    (hT : (((NT + Q) + (NT + N) : ℕ) : ℝ) ≤ 2 ^ (94.9 : ℝ)) :
    cBoundE (1 / 2 ^ 128) S NT N SQ Q ≤ (6 * (((NT + Q) + (NT + N) : ℕ) : ℝ) + SQ) / 2 ^ 128 := by
  have hS' : (S : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hS
  have hk : (2 : ℝ) ^ (94.9 : ℝ) ≤ 187 / 100 * 2 ^ 94 :=
    two_rpow_le_mul (k := 94.9) 10 949 94 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := cBoundE_le_six_of (ε := 1 / 2 ^ 128) (r := 40) (a := 2 ^ 16 + 11) (ρ := 41)
    (B := 2 ^ 48) S NT N SQ Q
    (by positivity) (by norm_num) (by linarith) (by norm_num) (by exact_mod_cast hN)
    (by exact_mod_cast hSQ) (hT.trans hk) (by norm_num)
  refine h.trans (le_of_eq ?_)
  ring

/-- **The linear regime of the earlier bound up to `2 ^ 24` shards below `2 ^ 78.9`.** -/
theorem cBound_le_six_of_le_78_9 (S NT N SQ Q : ℕ) (hS : S ≤ 2 ^ 24)
    (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 40 * (NT + (NT + N)))
    (hT : (((NT + Q) + (NT + N) : ℕ) : ℝ) ≤ 2 ^ (78.9 : ℝ)) :
    cBoundE (1 / 2 ^ 128) S NT N SQ Q ≤ (6 * (((NT + Q) + (NT + N) : ℕ) : ℝ) + SQ) / 2 ^ 128 := by
  have hS' : (S : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hS
  have hk : (2 : ℝ) ^ (78.9 : ℝ) ≤ 187 / 100 * 2 ^ 78 :=
    two_rpow_le_mul (k := 78.9) 10 789 78 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := cBoundE_le_six_of (ε := 1 / 2 ^ 128) (r := 40) (a := 2 ^ 24 + 11) (ρ := 41)
    (B := 2 ^ 48) S NT N SQ Q
    (by positivity) (by norm_num) (by linarith) (by norm_num) (by exact_mod_cast hN)
    (by exact_mod_cast hSQ) (hT.trans hk) (by norm_num)
  refine h.trans (le_of_eq ?_)
  ring

end Cryptix.CertiFRI.P3.TightBound

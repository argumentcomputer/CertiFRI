import CryptixProofs.CertiFRI.P3.ByteLinkPinnedCost

/-!
# The tight bound of the pinned byte-level verifier

The byte-level theorems of the pinned verifier charge their collision terms at
`c · M₀` field-level queries, `c = S + 11`, `S` the profile's bound on the number of shards and
`M₀ = (N_T + Q) + (N_T + N)` the byte-level queries of key generation, the adversary and the
verifier. The factor `c` is the largest number of field-level queries one byte-level query can
cost the transcript simulator: a transcript hash may carry up to `S + 1` digests (the first
message of a batch commits to every shard), and the field-level sponge absorbs a message one
digest per query.

With the weighted count of `P3/TranscriptSimCost.lean`, a byte-level query `x` costs at most
`transcriptLoad .v6Batch (S + 1) x + 9` field-level queries, `transcriptLoad` the number of
32-byte words of a transcript hash, capped at `S + 1`. For an adversary with at most `Q` queries
whose transcript hashes carry at most `W` words in all (`QueryCost (transcriptLoad ..) W`), the
field-level queries are at most

`tightQueries S N_T N Q W = (N_T + (N_T + N)) (S + 10) + (W + 9 Q)`:

`S + 10` per query of key generation and of the verifier, nine per query of the adversary, and
its transcript load `W`. The bound `tightBound` is the bound of the byte-level theorems with
`tightQueries` in place of `c · M₀`:

`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M = tightQueries S N_T N Q W`.

## Main results

* `tightQueries`, `tightBound`.
* `queryCost_transcriptLoad`: an adversary with at most `Q` queries has transcript load at most
  `Q (S + 1)`, so the theorems with `tightBound` hold under the hypotheses of the earlier ones.
* `tightBound_le_c`: at that load `tightQueries = (S + 10) M₀`, and `tightBound` is at most the
  bound of the earlier theorems.
* `tightBound_le_of_le_pow`: when `x = M + SQ + N_T ≤ 2 ^ k`,
  `tightBound ≤ (5 M₀ + SQ) / 2 ^ 128 + 7 · 2 ^ k · x / 2 ^ 257`;
  `tightBound_le_of_le_pow121`: for `x ≤ 2 ^ 121`, `tightBound ≤ (5 M₀ + SQ + x / 32) / 2 ^ 128`.
-/

namespace Cryptix.CertiFRI.P3.TightBound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle ByteLinkHybrid TranscriptSim

set_option exponentiation.threshold 300

/-- **The field-level queries of the tight bound**: `S + 10` for each of the `N_T` queries of key
generation and the `N_T + N` queries of the verifier, nine for each of the `Q` queries of the
adversary, and the transcript load `W` of the adversary. -/
def tightQueries (S NT N Q W : ℕ) : ℕ :=
  (NT + (NT + N)) * (S + 10) + (W + Q * 9)

/-- **The tight bound** for the shard bound `S`, `N_T` queries of key generation, `N` queries of
the verifier, `SQ` queries of the field-level verifier, an adversary with at most `Q` queries
and transcript load at most `W`. -/
noncomputable def tightBound (S NT N SQ Q W : ℕ) : ℝ :=
  ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
    3 * ((tightQueries S NT N Q W + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
    hybridLossCost (tightQueries S NT N Q W) ((NT + Q) + (NT + N))

theorem tightBound_nonneg (S NT N SQ Q W : ℕ) : 0 ≤ tightBound S NT N SQ Q W :=
  add_nonneg (add_nonneg (by positivity) (by positivity)) (hybridLossCost_nonneg _ _)

/-- **Every computation with at most `Q` queries has transcript load at most `Q · B`.** -/
theorem queryCost_transcriptLoad {α : Type} {c : OracleComp ByteAns α} {Q : ℕ}
    (h : c.QueryBound Q) (sep : DomainSep) (B : ℕ) : c.QueryCost (transcriptLoad sep B) (Q * B) :=
  h.queryCost (transcriptLoad_le sep B)

/-- At the largest transcript load `Q (S + 1)`, the field-level queries are `(S + 10) M₀`. -/
theorem tightQueries_max (S NT N Q : ℕ) :
    tightQueries S NT N Q (Q * (S + 1)) = (S + 10) * ((NT + Q) + (NT + N)) := by
  unfold tightQueries
  ring

/-- **At the largest transcript load, the tight bound is at most the bound with `c = S + 11`** of
the earlier byte-level theorems. -/
theorem tightBound_le_c (S NT N SQ Q : ℕ) :
    tightBound S NT N SQ Q (Q * (S + 1)) ≤
      ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
        3 * (((S + 11) * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
            ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
          1 / 2 ^ 256 * (((S + 11) * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
            ((((S + 11) * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hle : tightQueries S NT N Q (Q * (S + 1)) ≤ (S + 11) * ((NT + Q) + (NT + N)) := by
    rw [tightQueries_max]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsq : ((tightQueries S NT N Q (Q * (S + 1)) + SQ + NT : ℕ) : ℝ) ^ 2 ≤
      (((S + 11) * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 := by
    have : ((tightQueries S NT N Q (Q * (S + 1)) + SQ + NT : ℕ) : ℝ) ≤
        (((S + 11) * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
  have hh := hybridLossCost_mono hle ((NT + Q) + (NT + N))
  have hB : 3 * ((tightQueries S NT N Q (Q * (S + 1)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 ≤
      3 * (((S + 11) * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 := by
    gcongr
  unfold tightBound hybridLossCost
  unfold hybridLossCost at hh
  linarith

/-- **The tight bound below a power of two.** When `x = M + SQ + N_T ≤ 2 ^ k`, the collision
terms are at most `7 · 2 ^ k · x / 2 ^ 257`. -/
theorem tightBound_le_of_le_pow (S NT N SQ Q W k : ℕ)
    (hx : tightQueries S NT N Q W + SQ + NT ≤ 2 ^ k) :
    tightBound S NT N SQ Q W ≤
      ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
        7 * 2 ^ k * ((tightQueries S NT N Q W + SQ + NT : ℕ) : ℝ) / 2 ^ 257 := by
  set M := tightQueries S NT N Q W with hM
  set M₀ := (NT + Q) + (NT + N) with hM₀
  have hM₀M : M₀ ≤ M := by
    have h1 : NT + (NT + N) ≤ (NT + (NT + N)) * (S + 10) :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [hM, hM₀, tightQueries]
    omega
  have hxR : ((M + SQ + NT : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast hx
  set a : ℝ := ((M + SQ + NT : ℕ) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hMa : (M : ℝ) ≤ a := by rw [ha]; exact_mod_cast (by omega)
  have hM₀a : (M₀ : ℝ) ≤ a := by rw [ha]; exact_mod_cast (by omega)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hM₀0 : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
  have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h1 : a ^ 2 ≤ 2 ^ k * a := by nlinarith
  have h2 : (M₀ : ℝ) ^ 2 ≤ 2 ^ k * a := by nlinarith
  have h3 : (M : ℝ) * (M + 1) ≤ 2 * 2 ^ k * a := by nlinarith
  have hkey : 3 * a ^ 2 + 2 * (M₀ : ℝ) ^ 2 + (M : ℝ) * (M + 1) ≤ 7 * 2 ^ k * a := by linarith
  have e : 3 * a ^ 2 / 2 ^ 257 + (((M₀ : ℝ) * ((M₀ : ℝ) - 1) + M₀) / 2 ^ 256 +
      1 / 2 ^ 256 * (M : ℝ) * ((M : ℝ) + 1) / 2) =
      (3 * a ^ 2 + 2 * (M₀ : ℝ) ^ 2 + (M : ℝ) * (M + 1)) / 2 ^ 257 := by ring
  have hdiv : (3 * a ^ 2 + 2 * (M₀ : ℝ) ^ 2 + (M : ℝ) * (M + 1)) / 2 ^ 257 ≤
      7 * 2 ^ k * a / 2 ^ 257 :=
    div_le_div_of_nonneg_right hkey (by positivity)
  have goal : tightBound S NT N SQ Q W =
      ((5 * M₀ + SQ : ℕ) : ℝ) / 2 ^ 128 + (3 * a ^ 2 / 2 ^ 257 +
        (((M₀ : ℝ) * ((M₀ : ℝ) - 1) + M₀) / 2 ^ 256 +
          1 / 2 ^ 256 * (M : ℝ) * ((M : ℝ) + 1) / 2)) := by
    rw [tightBound, hybridLossCost, add_assoc]
  rw [goal, e]
  linarith

/-- **The tight bound below `2 ^ 121` field-level queries**: when `x = M + SQ + N_T ≤ 2 ^ 121`,
`tightBound ≤ (5 M₀ + SQ + x / 32) / 2 ^ 128`. -/
theorem tightBound_le_of_le_pow121 (S NT N SQ Q W : ℕ)
    (hx : tightQueries S NT N Q W + SQ + NT ≤ 2 ^ 121) :
    tightBound S NT N SQ Q W ≤
      (((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) +
        ((tightQueries S NT N Q W + SQ + NT : ℕ) : ℝ) / 32) / 2 ^ 128 := by
  refine (tightBound_le_of_le_pow S NT N SQ Q W 121 hx).trans ?_
  set x : ℝ := ((tightQueries S NT N Q W + SQ + NT : ℕ) : ℝ)
  have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  rw [add_div]
  refine add_le_add le_rfl ?_
  have e₁ : (7 : ℝ) * 2 ^ 121 * x / 2 ^ 257 = x * (7 / 2 ^ 136) := by ring
  have e₂ : x / 32 / 2 ^ 128 = x * (1 / 2 ^ 133) := by ring
  rw [e₁, e₂]
  exact mul_le_mul_of_nonneg_left (by norm_num) h0

end Cryptix.CertiFRI.P3.TightBound

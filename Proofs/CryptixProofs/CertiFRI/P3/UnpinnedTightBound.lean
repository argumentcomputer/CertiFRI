import CryptixProofs.CertiFRI.P3.TightBoundDefs
import CryptixProofs.CertiFRI.P3.ByteLinkUnpinnedCost

/-!
# The tight bound of the one-shard unpinned byte-level verifier

The one-shard byte-level theorems without stage-1 pinning charge their collision terms at
`c · M₀` field-level queries, `c = S + 11` with `S = 1`, and `M₀ = (N_T + Q) + (N_T + N)`. As for
the pinned verifier (`P3/TightBoundDefs.lean`), the transcript simulators of the unpinned grammars
answer a byte-level query `x` with at most `transcriptLoad .v6Batch 2 x + 9` coordinate queries
(`P3/ByteLinkUnpinnedCost.lean`), so for an adversary with at most `Q` queries and transcript load
at most `W` the field-level queries are at most `tightQueries 1 N_T N Q W = 11 (2 N_T + N) + W + 9 Q`,
and the soundness bound is `tightBound 1 N_T N SQ Q W`. For a key without fixed traces `N_T = 0`.

The knowledge theorems have the per-round error `(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` where soundness
has `1 / 2 ^ 128`; `tightBoundE ε` is the tight bound with the per-round error `ε`.

## Main results

* `tightBoundE`, `tightBoundE_nonneg`.
* `tightBound_one_le`, `tightBound_noFixed_le`, `tightBoundE_one_le`, `tightBoundE_noFixed_le`:
  at the largest transcript load `W = 2 Q`, the tight bounds are at most the bounds with `c = 12`
  of the earlier theorems, with fixed traces and without (`N_T = 0`).
* `le_tightBound_of_le`, `le_tightBound_zero_of_le`, `le_tightBoundE_zero_of_le`: the tight bounds
  from the bound of the field-level verifier and the loss of the transcript hybrid.
* `queryCost_keyedAdversaryU`: the weighted cost of key generation and the adversary.
-/

namespace Cryptix.CertiFRI.P3.TightBound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle ByteLinkHybrid TranscriptSim
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark ByteLinkPinnedFixed GoldilocksExt3

set_option exponentiation.threshold 300

/-- **The tight bound with per-round error `ε`**: `tightBound` with `(5 M₀ + SQ) ε` in place of
`(5 M₀ + SQ) / 2 ^ 128`. -/
noncomputable def tightBoundE (ε : ℝ) (S NT N SQ Q W : ℕ) : ℝ :=
  ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ε +
    3 * ((tightQueries S NT N Q W + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
    hybridLossCost (tightQueries S NT N Q W) ((NT + Q) + (NT + N))

theorem tightBoundE_nonneg {ε : ℝ} (hε : 0 ≤ ε) (S NT N SQ Q W : ℕ) :
    0 ≤ tightBoundE ε S NT N SQ Q W :=
  add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (by positivity))
    (hybridLossCost_nonneg _ _)

/-- **At the largest transcript load, the tight bound with per-round error `ε` is at most the
bound with `c = S + 11`.** -/
theorem tightBoundE_le_c (ε : ℝ) (S NT N SQ Q : ℕ) :
    tightBoundE ε S NT N SQ Q (Q * (S + 1)) ≤
      ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ε +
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
  unfold tightBoundE hybridLossCost
  unfold hybridLossCost at hh
  linarith

/-- **One shard, with fixed traces**: at the largest transcript load `2 Q`, the tight bound is at
most the bound with `c = 12` of the one-shard soundness theorems. -/
theorem tightBound_one_le (NT N SQ Q : ℕ) :
    tightBound 1 NT N SQ Q (Q * 2) ≤
      ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
        3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
            ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
          1 / 2 ^ 256 * ((12 * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
            (((12 * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  tightBound_le_c 1 NT N SQ Q

/-- **One shard, without fixed traces**: at the largest transcript load `2 Q`, the tight bound
with `N_T = 0` is at most the bound with `c = 12` of the one-shard soundness theorems for keys
without fixed traces. -/
theorem tightBound_noFixed_le (N SQ Q : ℕ) :
    tightBound 1 0 N SQ Q (Q * 2) ≤
      ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
        3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
          1 / 2 ^ 256 * ((12 * (Q + N) : ℕ) : ℝ) * (((12 * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  have h := tightBound_le_c 1 0 N SQ Q
  simp only [Nat.zero_add, Nat.add_zero] at h
  exact h

/-- **One shard, with fixed traces, per-round error `ε`**: at the largest transcript load `2 Q`,
`tightBoundE ε` is at most the bound with `c = 12` of the one-shard knowledge theorems. -/
theorem tightBoundE_one_le (ε : ℝ) (NT N SQ Q : ℕ) :
    tightBoundE ε 1 NT N SQ Q (Q * 2) ≤
      ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ε +
        3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
            ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
          1 / 2 ^ 256 * ((12 * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
            (((12 * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  tightBoundE_le_c ε 1 NT N SQ Q

/-- **One shard, without fixed traces, per-round error `ε`**: at the largest transcript load
`2 Q`, `tightBoundE ε` with `N_T = 0` is at most the bound with `c = 12` of the one-shard knowledge
theorems for keys without fixed traces. -/
theorem tightBoundE_noFixed_le (ε : ℝ) (N SQ Q : ℕ) :
    tightBoundE ε 1 0 N SQ Q (Q * 2) ≤
      ((5 * (Q + N) + SQ : ℕ) : ℝ) * ε +
        3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
          1 / 2 ^ 256 * ((12 * (Q + N) : ℕ) : ℝ) * (((12 * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  have h := tightBoundE_le_c ε 1 0 N SQ Q
  simp only [Nat.zero_add, Nat.add_zero] at h
  exact h

/-- **The tight bound from the field-level bound and the loss of the hybrid**: the round error
`(3 / 4) / 2 ^ 128` per round is at most `1 / 2 ^ 128`. -/
theorem le_tightBound_of_le {S NT N SQ Q W : ℕ} {p : ℝ}
    (h : p ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((tightQueries S NT N Q W + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
      hybridLossCost (tightQueries S NT N Q W) ((NT + Q) + (NT + N))) :
    p ≤ tightBound S NT N SQ Q W := by
  refine h.trans ?_
  unfold tightBound
  have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) ≤
      ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith
  linarith

/-- `le_tightBound_of_le` without fixed traces, with `M₀ = Q + N`. -/
theorem le_tightBound_zero_of_le {S N SQ Q W : ℕ} {p : ℝ}
    (h : p ≤ ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((tightQueries S 0 N Q W + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
      hybridLossCost (tightQueries S 0 N Q W) (Q + N)) :
    p ≤ tightBound S 0 N SQ Q W := by
  refine le_tightBound_of_le (h.trans (le_of_eq ?_))
  simp only [Nat.zero_add, Nat.add_zero]

/-- `tightBoundE` without fixed traces, with `M₀ = Q + N`. -/
theorem le_tightBoundE_zero_of_le {ε : ℝ} {S N SQ Q W : ℕ} {p : ℝ}
    (h : p ≤ ((5 * (Q + N) + SQ : ℕ) : ℝ) * ε +
      3 * ((tightQueries S 0 N Q W + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
      hybridLossCost (tightQueries S 0 N Q W) (Q + N)) :
    p ≤ tightBoundE ε S 0 N SQ Q W := by
  refine h.trans (le_of_eq ?_)
  unfold tightBoundE
  simp only [Nat.zero_add, Nat.add_zero]

/-- **The weighted cost of key generation and the adversary, for one shard**: eleven per query of
key generation, nine per query of the adversary, and its transcript load. -/
theorem queryCost_keyedAdversaryU (k₀ : Wire.Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) {A : Type} {adv : ByteArray → OracleComp ByteAns A}
    {Q W : ℕ} (hadv : ∀ vk, (adv vk).QueryBound Q)
    (hload : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) :
    (keyedAdversary k₀ sys T adv).QueryCost (fun x => transcriptLoad .v6Batch 2 x + 9)
      (fixedRootQueries starkModel sys T * (1 + 10) + (W + Q * 9)) :=
  ((queryBound_keygenRootComp .v6Batch sys T).queryCost
    (wt := fun x => transcriptLoad .v6Batch 2 x + 9) (k := 1 + 10)
    (fun x => by have := transcriptLoad_le .v6Batch 2 x; omega)).bind fun _ =>
    (((hload _).add_const (hadv _) 9).bind fun _ => queryCost_pure _ 0).mono (by omega)

end Cryptix.CertiFRI.P3.TightBound

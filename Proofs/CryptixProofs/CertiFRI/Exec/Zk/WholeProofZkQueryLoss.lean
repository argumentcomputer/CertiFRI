import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMainD
import CryptixProofs.CertiFRI.Exec.Zk.V6ZkHvzk

/-!
# Query-dependent loss of the concrete hiding prover

The two phases have the same salt-guessing term. Only the phase before the proof carries
the additional digest-query term. The query-free loss retains all costs of setup, the prover,
and bad algebraic challenges.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingProver

theorem zkLossD_split_queries (lg q nRd TS C1 kOpen fuel cb nF B hfix Q1 Q2 : ℕ) (εL : ℝ) :
    zkLossD lg q nRd TS C1 kOpen fuel cb nF B hfix Q1 Q2 εL =
      zkLossD lg q nRd TS C1 kOpen fuel cb nF B hfix 0 0 εL +
      ((Q1 : ℝ) + Q2) * (2 * (nF + 3) * (lg + 1) * 2 ^ lg : ℕ) / Fintype.card Wire.Salt +
      Q1 * (2 * (memoQD q fuel cb lg nRd TS + B) : ℕ) / (Fintype.card Digest : ℝ) := by
  unfold zkLossD epsHidD hiddenLoss
  push_cast
  ring

/-- Bounds on the stream used by the concrete prover with commit grinding disabled. -/
theorem query_budgets_compact {lg q nRd TS fuel : ℕ} (hlg : lg ≤ 31) (hq : q ≤ 62)
    (hr : nRd ≤ 19) (ht : TS ≤ 64) (hf : fuel ≤ 2 ^ 64) :
    max (memoQD q fuel 0 lg nRd TS) (proverQD q fuel 0 lg nRd TS) ≤ 2 ^ 68 := by
  have hp : 2 ^ lg ≤ (2 : ℕ) ^ 31 := Nat.pow_le_pow_right (by decide) hlg
  refine le_trans (b := max (memoQD 62 (2 ^ 64) 0 31 19 64)
      (proverQD 62 (2 ^ 64) 0 31 19 64)) ?_ (by decide)
  have zeroPow (n : ℕ) : powQ 0 n = 0 := rfl
  simp only [memoQD, proverQD, friOutQD, stepQD, zeroPow, openQD, treeQ]
  gcongr

private theorem query_terms_le (q₁ q₂ a b : ℕ) (h : a + b ≤ 2 ^ 71) :
    ((q₁ : ℝ) + q₂) * a / 2 ^ 256 + (q₁ : ℝ) * b / 2 ^ 256 ≤
      ((q₁ : ℝ) + q₂) / 2 ^ 185 := by
  have hq : (q₁ : ℝ) ≤ q₁ + q₂ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hc : (a : ℝ) + b ≤ 2 ^ 71 := by exact_mod_cast h
  calc _ ≤ ((q₁ : ℝ) + q₂) * ((a : ℝ) + b) / 2 ^ 256 := by
          rw [← add_div, mul_add]
          exact div_le_div_of_nonneg_right
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg b))) (by positivity)
       _ ≤ ((q₁ : ℝ) + q₂) * 2 ^ 71 / 2 ^ 256 := by gcongr
       _ = _ := by ring

/-- With 32-byte salts, the extra distinguishing advantage per query at these dimensions
is at most `2^-185`. All query-independent terms remain in the first summand. -/
theorem zkLossD_compact_query_bound {lg q nRd TS fuel nF : ℕ}
    (hlg : lg ≤ 31) (hq : q ≤ 62) (hr : nRd ≤ 19) (ht : TS ≤ 64) (hf : fuel ≤ 2 ^ 64)
    (hnF : nF ≤ 19) (C1 kOpen hfix Q1 Q2 : ℕ) (εL : ℝ) :
    let B := max (memoQD q fuel 0 lg nRd TS) (proverQD q fuel 0 lg nRd TS)
    zkLossD lg q nRd TS C1 kOpen fuel 0 nF B hfix Q1 Q2 εL ≤
      zkLossD lg q nRd TS C1 kOpen fuel 0 nF B hfix 0 0 εL + ((Q1 : ℝ) + Q2) / 2 ^ 185 := by
  intro B
  rw [zkLossD_split_queries lg q nRd TS C1 kOpen fuel 0 nF B hfix Q1 Q2]
  have hB : B ≤ 2 ^ 68 := query_budgets_compact hlg hq hr ht hf
  have hm : memoQD q fuel 0 lg nRd TS ≤ B := le_max_left _ _
  have hU : 2 * (nF + 3) * (lg + 1) * 2 ^ lg ≤ 2 * (19 + 3) * (31 + 1) * 2 ^ 31 := by
    gcongr
  have hsum : 2 * (nF + 3) * (lg + 1) * 2 ^ lg + 2 * (memoQD q fuel 0 lg nRd TS + B) ≤
      2 ^ 71 := by omega
  have hc : Fintype.card Wire.Salt = 2 ^ 256 := Exec.card_salt
  rw [hc, card_digest, Nat.cast_pow, Nat.cast_ofNat, add_assoc]
  exact add_le_add le_rfl (query_terms_le Q1 Q2 _ _ hsum)

end Cryptix.CertiFRI.Zk.WholeProof

import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkQueryLoss
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkNumbers

/-!
# Total hiding loss at compact verifier dimensions

The total includes the layout, memoization and algebraic errors of the prover, as well
as the adversary's pre-proof and post-proof queries. Grinding fuel affects both the
prover's query count and the probability budget for its transcript.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.ChallengerUniform
open Cryptix.CertiFRI.Zk.HidingProver Numbers

local macro "eval_lossD_const" : tactic => `(tactic| (
  obtain ⟨hr1, hr2⟩ := rejectProbs_le
  have hr1' := rejectProb_nonneg ChallengerState.rejectionFuel
  have hr2' := rejectProb_nonneg (ChallengerState.rejectionFuel - 3)
  unfold zkLossD epsHidD hiddenLoss epsMemo epsStark epsFri betaS epsLayD algBad lawLoss epsP
    deltaZ deltaS deltaP epsD epsX schedEx qBnd powEB
  rw [card_wireSalt, card_digest]
  generalize rejectProb ChallengerState.rejectionFuel = r1 at *
  generalize rejectProb (ChallengerState.rejectionFuel - 3) = r2 at *
  simp only [memoQD, friOutQD, stepQD, powQ, openQD, treeQ, friM, stepQ, extQ,
    ChallengerState.rejectionFuel, N3, Goldilocks.order, DomainSep.saltLen]
  norm_num
  linarith))

private theorem lossD_const_corner (εL : ℝ) :
    zkLossD 31 62 19 64 64 64 (2 ^ 64) 0 19 (2 ^ 68) 31 0 0 εL ≤
      (1 : ℝ) / 2 ^ 109 + εL := by
  eval_lossD_const

private theorem lossD_short_corner (εL : ℝ) :
    zkLossD 31 62 19 64 64 64 (2 ^ 37) 0 19 (2 ^ 48) 31 0 0 εL ≤
      (1 : ℝ) / 2 ^ 126 + εL := by
  eval_lossD_const

attribute [local gcongr] epsMemo_mono algBad_mono lawLoss_mono treeQ_mono deltaZ_mono epsD_mono

private theorem epsLayD_mono {n n' h h' l l' b b' : ℕ}
    (hn : n ≤ n') (hh : h ≤ h') (hl : l ≤ l') (hb : b ≤ b') :
    epsLayD n h l b ≤ epsLayD n' h' l' b' := by
  unfold epsLayD
  gcongr

private theorem epsHidD_mono {m m' n n' h h' l l' b b' : ℕ} {e e' : ℝ}
    (hm : m ≤ m') (hn : n ≤ n') (hh : h ≤ h') (hl : l ≤ l') (hb : b ≤ b')
    (he : e ≤ e') :
    epsHidD 0 m n h l b e ≤ epsHidD 0 m' n' h' l' b' e' := by
  have hd := epsLayD_mono hn hh hl hb
  unfold epsHidD hiddenLoss
  gcongr

attribute [local gcongr] epsLayD_mono epsHidD_mono

private theorem lossD_const_bound {lg q nRd TS C1 kOpen fuel nF B hfix fuelCap streamCap : ℕ}
    (hlg : lg ≤ 31) (hq : q ≤ 62) (hr : nRd ≤ 19) (ht : TS ≤ 64) (hC : C1 ≤ 64)
    (hk : kOpen ≤ 64) (hf : fuel ≤ fuelCap) (hn : nF ≤ 19) (hB : B ≤ streamCap)
    (hfixH : hfix ≤ 31) (εL : ℝ) :
    zkLossD lg q nRd TS C1 kOpen fuel 0 nF B hfix 0 0 εL ≤
      zkLossD 31 62 19 64 64 64 fuelCap 0 19 streamCap 31 0 0 εL := by
  have hp : 2 ^ lg ≤ (2 : ℕ) ^ 31 := Nat.pow_le_pow_right (by decide) hlg
  have hm : memoQD q fuel 0 lg nRd TS ≤ memoQD 62 fuelCap 0 31 19 64 := by
    have h0 (f : ℕ) : powQ 0 f = 0 := rfl
    simp only [memoQD, friOutQD, stepQD, openQD, h0]
    gcongr
  have htree := treeQ_mono hlg
  have hfixtree := treeQ_mono hfixH
  have hmem : epsMemo q fuel lg (2 * 2 ^ lg) (2 * 2 ^ lg) lg (2 * 2 ^ lg) (2 * 2 ^ lg) nRd TS ≤
      epsMemo 62 fuelCap 31 (2 * 2 ^ 31) (2 * 2 ^ 31) 31 (2 * 2 ^ 31) (2 * 2 ^ 31) 19 64 :=
    epsMemo_mono hq hf hlg (by gcongr) (by gcongr) hlg (by gcongr) (by gcongr) hr ht
  have hlevels : lg + 1 ≤ 31 + 1 := Nat.add_le_add_right hlg 1
  have hlayout := epsLayD_mono hn hlevels hp hB
  have hhidden := epsHidD_mono hm hn hlevels hp hB hmem
  have hbad := algBad_mono hk
  have hz : 3 * treeQ lg + 3 * extQ ≤ 3 * treeQ 31 + 3 * extQ := by gcongr
  have hs := Nat.add_le_add_right hz extQ
  have hpch : 3 * treeQ lg + 3 * extQ + extQ + (C1 + kOpen) * extQ + treeQ lg ≤
      3 * treeQ 31 + 3 * extQ + extQ + (64 + 64) * extQ + treeQ 31 := by gcongr
  have hLaw := lawLoss_mono hf hk hz hs hpch hC
  have hdelta := add_le_add (add_le_add (deltaZ_mono htree)
    (deltaZ_mono (Nat.add_le_add_right htree extQ))) (epsD_mono htree)
  unfold zkLossD
  apply add_le_add
  · exact add_le_add (add_le_add (add_le_add (add_le_add hmem hmem) hlayout) hhidden)
      (add_le_add (add_le_add (add_le_add hbad le_rfl) hLaw) (add_le_add le_rfl hdelta))
  · have hU : (nF + 3) * (lg + 1) * 2 ^ lg ≤ (19 + 3) * (31 + 1) * 2 ^ 31 := by
      gcongr
    have up : (((nF + 3) * (lg + 1) * 2 ^ lg : ℕ) : ℝ) * (1 / Fintype.card Wire.Salt) ≤
        (((19 + 3) * (31 + 1) * 2 ^ 31 : ℕ) : ℝ) * (1 / Fintype.card Wire.Salt) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU) (by positivity)
    apply mul_le_mul
    · exact Nat.cast_le.mpr (Nat.add_le_add_right hfixtree 0)
    · exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)) up)
        (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (by positivity)) up)
    · positivity
    · exact Nat.cast_nonneg _

/-- Includes the query-free error of the memoized prover and the extra advantage
from the adversary's queries. The lookup failure term is supplied by the key. -/
theorem zkLossD_compact_total {lg q nRd TS C1 kOpen fuel nF hfix : ℕ}
    (hlg : lg ≤ 31) (hq : q ≤ 62) (hr : nRd ≤ 19) (ht : TS ≤ 64) (hC : C1 ≤ 64)
    (hk : kOpen ≤ 64) (hf : fuel ≤ 2 ^ 64) (hn : nF ≤ 19) (hfixH : hfix ≤ 31)
    (Q1 Q2 : ℕ) (εL : ℝ) :
    let B := max (memoQD q fuel 0 lg nRd TS) (proverQD q fuel 0 lg nRd TS)
    zkLossD lg q nRd TS C1 kOpen fuel 0 nF B hfix Q1 Q2 εL ≤
      (1 : ℝ) / 2 ^ 109 + εL + ((Q1 : ℝ) + Q2) / 2 ^ 185 := by
  intro B
  have hb : B ≤ 2 ^ 68 := query_budgets_compact hlg hq hr ht hf
  exact (zkLossD_compact_query_bound hlg hq hr ht hf hn C1 kOpen hfix Q1 Q2 εL).trans
    (add_le_add (le_trans (lossD_const_bound hlg hq hr ht hC hk hf hn hb hfixH εL)
      (lossD_const_corner εL)) le_rfl)

/-- The smaller grinding budget reduces the query-independent error. -/
theorem zkLossD_compact_total_short_fuel {lg q nRd TS C1 kOpen fuel nF hfix : ℕ}
    (hlg : lg ≤ 31) (hq : q ≤ 62) (hr : nRd ≤ 19) (ht : TS ≤ 64) (hC : C1 ≤ 64)
    (hk : kOpen ≤ 64) (hf : fuel ≤ 2 ^ 37) (hn : nF ≤ 19) (hfixH : hfix ≤ 31)
    (Q1 Q2 : ℕ) (εL : ℝ) :
    let B := max (memoQD q fuel 0 lg nRd TS) (proverQD q fuel 0 lg nRd TS)
    zkLossD lg q nRd TS C1 kOpen fuel 0 nF B hfix Q1 Q2 εL ≤
      (1 : ℝ) / 2 ^ 126 + εL + ((Q1 : ℝ) + Q2) / 2 ^ 185 := by
  intro B
  have hb : B ≤ 2 ^ 48 := by
    refine le_trans (b := max (memoQD 62 (2 ^ 37) 0 31 19 64)
        (proverQD 62 (2 ^ 37) 0 31 19 64)) ?_ (by decide)
    have hp : 2 ^ lg ≤ (2 : ℕ) ^ 31 := Nat.pow_le_pow_right (by decide) hlg
    have h0 (f : ℕ) : powQ 0 f = 0 := rfl
    simp only [B, memoQD, proverQD, friOutQD, stepQD, openQD, treeQ, h0]
    gcongr
  exact (zkLossD_compact_query_bound hlg hq hr ht (le_trans hf (by decide)) hn C1 kOpen hfix Q1 Q2 εL).trans
    (add_le_add (le_trans (lossD_const_bound hlg hq hr ht hC hk hf hn hb hfixH εL)
      (lossD_short_corner εL)) le_rfl)

end Cryptix.CertiFRI.Zk.WholeProof

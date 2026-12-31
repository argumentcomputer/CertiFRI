import CryptixProofs.CertiAkita.WeightedTerminal

/-!
# Replay of terminal messages against the compressed database

At each of the eight steps we identify the exact coefficient key,
absorption state and next claim. A successful transition propagates
the two multilinear evaluations forward and correctness backward.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Terminal

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Multilinear

variable {start : Seed} {D : Table} {a b α : EF} {j : Fin 8} {v : TermScState (8-j.val)}
  {s : Digest64} {m y : WhirQromY}

theorem target_read (nc : ¬DbHasCollision whirObs D)
    (prior : read start D j.val s = some v) (msg : D (scHashKey a b) = some m) :
    target start D (absorb1Key (round j) s (m 0)) = some ⟨j,v,a,b⟩ := by
  rw [target,decode_key,Steps.some_do]
  dsimp only
  rw [prior,Steps.some_do,Steps.message_eq nc msg,Steps.some_do]
  rfl

theorem read_next (nc : ¬DbHasCollision whirObs D)
    (prior : read start D j.val s = some v) (msg : D (scHashKey a b) = some m)
    (absorb : D (absorb1Key (round j) s (m 0)) = some y)
    {n : ℕ} (scan : xofScanExt5 (wordsOf y) 0 = some (n,α)) :
    read start D (j.val+1) (y 0) = some (termScStepOpt (before j v) a b α) := by
  rw [rounds.1 j] at absorb
  unfold absorb1Key at absorb
  rw [read,dite_eq_left j.isLt,dbAbsorbInfo_of_noCol nc absorb,Steps.some_do]
  dsimp only
  rw [ite_eq_right (by simp : ¬ ((32+j.val).toUInt64 != (32+j.val).toUInt64) = true)]
  rw [prior,Steps.some_do,Steps.message_eq nc msg,Steps.some_do]
  dsimp only
  rw [scan,Steps.some_do]
  rfl

theorem aligned {t : V7Challenger} (nc : ¬DbHasCollision whirObs D)
    (hm : ChMeta t (31 + j.val.toUInt64) t.state .empty)
    (msg : D (scHashKey a b) = some m)
    (absorb : D (absorb1Key (round j) t.state (m 0)) = some y) :
    let O := whirOracleOfDbFor 5 D
    XofStreamAligned O (wordsOf y)
      (chFlushWith O (observeTaggedWith O t .whirSumcheck (encodeSumcheckRound a b))) 0 := by
  have pre : ChMeta (observeTaggedWith (whirOracleOfDbFor 5 D) t .whirSumcheck
      (encodeSumcheckRound a b)) (31 + j.val.toUInt64) t.state (digest64Bytes (m 0)) := by
    unfold observeTaggedWith
    rw [whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) msg]
    exact observeDigest64_meta_empty hm _
  have role := rounds.2.2 j
  rw [rounds.2.1 j] at role absorb
  unfold absorb1Key at absorb
  exact (chFlushWith_aligned_abs_for nc pre (by rw [digest64Bytes_size]; decide)
    role (absorbMsg_digest64_size_le _ _ _) absorb).2

def suffix (tail : Array EF) (j : Fin 9) : Fin (8-j.val) → Fp5Model :=
  fun i => tail[j.val+i.val]!.toModel

private theorem suffix_cons (tail : Array EF) (j : Fin 8) :
    Fin.cons tail[j.val]!.toModel (suffix tail j.succ) ∘
      finCongr (by omega : 8-j.val = 8-(j.val+1)+1) = suffix tail j.castSucc := by
  funext i
  dsimp only [Function.comp_apply]
  generalize h : finCongr (by omega : 8-j.val = 8-(j.val+1)+1) i = r
  revert h
  refine Fin.cases (fun h => ?_) (fun i' h => ?_) r
  · have zero : i.val = 0 := by simpa using congrArg Fin.val h
    simp [suffix,zero]
  · have next : i.val = i'.val+1 := by simpa using congrArg Fin.val h
    simp only [Fin.cons_succ,suffix,Fin.val_succ,Fin.val_castSucc,next]
    rw [show j.val+1+i'.val = j.val+(i'.val+1) by omega]

theorem eval_next (tail : Array EF) (j : Fin 8) (v : TermScState (8-j.val)) (a b : EF) :
    let step := termScStepOpt (before j v) a b tail[j.val]!
    Multilinear.mleEval step.wt (suffix tail j.succ) =
      Multilinear.mleEval v.wt (suffix tail j.castSucc) ∧
    Multilinear.mleEval step.poly (suffix tail j.succ) =
      Multilinear.mleEval v.poly (suffix tail j.castSucc) := by
  dsimp only [before]
  rw [termScStepOpt_mleEval_wt,termScStepOpt_mleEval_poly,mleEval_castTerm_wt,
    mleEval_castTerm_poly,suffix_cons]
  exact ⟨rfl,rfl⟩

theorem last_sum (s : TermScState 0) (z : Fin 0 → Fp5Model) :
    whirClaimSum s.wt s.poly = Multilinear.mleEval s.wt z * Multilinear.mleEval s.poly z := by
  simp [whirClaimSum,Multilinear.mleEval,eqPoly]

end Cryptix.CertiAkita.BlindedHop.Weighted.Terminal

import CryptixProofs.CertiAkita.WeightedRecorderSetup

/-!
# Recorded messages for the first three folds of M22

These are the actual coefficients, sampled challenges and successive
partial claims starting from the weighted initial scalar. Later rounds
remain in the full five-round oracle computation.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines

attribute [local irreducible] AllQueriesInDb

variable {H : Answers} {D : Table} {point targets : Array EF} {c : TwoCursor} {t : V7Challenger}

theorem core_first (all : AllQueriesInDb H D (qWhirCoreGen (context point targets) c t 25)) :
    AllQueriesInDb H D (qRunSumcheckRounds 3 c t) := by
  unfold qWhirCoreGen at all
  have rounds := (allQueriesInDb_bind.mp all).1
  change AllQueriesInDb H D (qInterRoundsFor cert.params.zkExtParams 0 4 c t 25) at rounds
  rw [qInterRoundsFor] at rounds
  have first := (allQueriesInDb_bind.mp rounds).1
  unfold qInterRound at first
  rw [show cert.params.zkExtParams.queries[0]? = some 123 from rfl] at first
  dsimp only at first
  exact (allQueriesInDb_bind.mp first).1

def FirstRound (H : Answers) (D : Table) (c : TwoCursor) (t : V7Challenger) (claim : EF) : Prop :=
  ∃ (cs : Fin 4 → TwoCursor) (ts : Fin 4 → V7Challenger)
    (v : Fin 4 → EF) (a b : Fin 3 → EF) (xs : Array EF) (len : xs.size = 3),
    cs 0 = c ∧ ts 0 = t ∧ v 0 = claim ∧
    runSumcheckRoundsWith (whirOracleOfDbFor 5 D) c t claim 3 = some (cs 3,ts 3,v 3,xs) ∧
    (qRunSumcheckRounds 3 c t).run H = some (cs 3,ts 3) ∧
    ChMeta (ts 3) 5 (ts 3).state .empty ∧ AllScStepsInDb D 2 3 a b ts ∧
    ∀ j : Fin 3, ∃ mid,
      (cs j.castSucc).readFrontExt5 = some (mid,a j) ∧
      mid.readFrontExt5 = some (cs j.succ,b j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor 5 D)
        (observeTaggedWith (whirOracleOfDbFor 5 D) (ts j.castSucc) .whirSumcheck
          (encodeSumcheckRound (a j) (b j))) = some (ts j.succ,xs[j.val]'(by omega)) ∧
      v j.succ = sumcheckEvalDeg2 (a j) (sumcheckRecoverC1 (v j.castSucc) (a j) (b j)) (b j)
        (xs[j.val]'(by omega))

theorem first_keys (nc : ¬ DbHasCollision whirObs D) {s : Digest64} {claim : EF}
    (hm : ChMeta t 2 s .empty)
    (sc : (runSumcheckRoundsWith (whirOracleOfDbFor 5 D) c t claim 3).isSome = true)
    (all : AllQueriesInDb H D (qWhirCoreGen (context point targets) c t 25)) :
    FirstRound H D c t claim := by
  obtain ⟨⟨c',t',v',xs⟩,run⟩ := Option.isSome_iff_exists.mp sc
  obtain ⟨len,cs,ts,v,a,b,c0,c3,t0,t3,v0,v3,steps⟩ :=
    runSumcheckRoundsWith_extract run
  have roles : ∀ j : Fin 3, isWhirAbsSqzRoundFor 5 (2 + (j.val+1).toUInt64) = true := by
    decide +kernel
  have next (j : Fin 3) : ∃ mid, (cs j.castSucc).readFrontExt5 = some (mid,a j) ∧
      mid.readFrontExt5 = some (cs j.succ,b j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor 5 D)
        (observeTaggedWith (whirOracleOfDbFor 5 D) (ts j.castSucc) .whirSumcheck
          (encodeSumcheckRound (a j) (b j))) = some (ts j.succ,xs[j.val]'(by omega)) := by
    obtain ⟨mid,x,y,z,_⟩ := steps j
    exact ⟨mid,x,y,z⟩
  obtain ⟨runQ,metaQ,db⟩ := qRunSumcheckRounds_allInDb_for nc 3 2 s c c' t t' ts cs a b
    (fun j => xs[j.val]'(by omega)) hm c0 c3 t0 t3 roles next (core_first all)
  subst c' t' v'
  exact ⟨cs,ts,v,a,b,xs,len,c0,t0,v0,run,runQ,metaQ,db,steps⟩

end Cryptix.CertiAkita.BlindedHop.Weighted

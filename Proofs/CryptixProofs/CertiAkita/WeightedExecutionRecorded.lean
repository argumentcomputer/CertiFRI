import CryptixProofs.CertiAkita.WeightedExecutionComplete

/-!
# Recording every round of the weighted M22 execution

The active profile has four intermediate rounds, one final round and
eight terminal sum-check steps. Only the local terminal identity differs
from the ordinary WHIR verifier. All query witnesses are indexed by the
specific execution they authenticate.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Execution

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines

attribute [local irreducible] AllQueriesInDb qInterRoundsFor qFinalRoundFor
  qRunSumcheckRounds runSumcheckRoundsWith readOodSamplesWith sampleChallengeExt5With

variable {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64}
  {ρ γ β ξ : EF} {oods : Array (EF × EF)}

structure TerminalKeys (f : M22 D point targets em c t claim root ρ γ β ξ oods) where
  cursSc : Fin 9 → TwoCursor
  chsSc : Fin 9 → V7Challenger
  sigmasSc : Fin 9 → EF
  c0s : Fin 8 → EF
  c2s : Fin 8 → EF
  hTailSz : f.td.tail.size = 8
  hSc0 : cursSc 0 = f.rdFin.c5 ∧ chsSc 0 = f.rdFin.t5 ∧ chsSc 8 = f.td.tFin ∧
    sigmasSc 0 = f.rdFin.claimOut ∧ sigmasSc 8 = f.td.claimFin
  hEnd : cursSc 8 = f.td.cFin
  hScStep : ∀ j : Fin 8, ∃ mid,
    (cursSc j.castSucc).readFrontExt5 = some (mid,c0s j) ∧
    mid.readFrontExt5 = some (cursSc j.succ,c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDbFor 5 D)
      (observeTaggedWith (whirOracleOfDbFor 5 D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ,f.td.tail[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) f.td.tail[j.val]!
  hScDb : AllScStepsInDb D 31 8 c0s c2s chsSc

structure Keys (f : M22 D point targets em c t claim root ρ γ β ξ oods) where
  kInter : InterChainKeysInDbGen 5 D (context point targets).pAct γ (some ρ)
    (fun k => ((context point targets).rcAt k).numQueries) f.inter
  kFin : FinalRoundKeysInDbGen 5 4 D (context point targets).pAct
    f.curMid f.chMid f.claimMid f.rootMid 40 f.rdFin
  kTerm : TerminalKeys f

private theorem terminal {H : Answers} (nc : ¬ DbHasCollision whirObs D)
    (f : M22 D point targets em c t claim root ρ γ β ξ oods)
    (k : FinalRoundKeysInDbGen 5 4 D (context point targets).pAct
      f.curMid f.chMid f.claimMid f.rootMid 40 f.rdFin)
    (all : AllQueriesInDb H D (qRunSumcheckRounds 8 f.rdFin.c5 f.rdFin.t5)) :
    Nonempty (TerminalKeys f) ∧
      (qRunSumcheckRounds 8 f.rdFin.c5 f.rdFin.t5).run H = some (f.td.cFin,f.td.tFin) := by
  have run : runSumcheckRoundsWith (whirOracleOfDbFor 5 D) f.rdFin.c5 f.rdFin.t5
      f.rdFin.claimOut 8 = some (f.td.cFin,f.td.tFin,f.td.claimFin,f.td.tail) := f.td.hsc
  obtain ⟨len,cs,ts,v,a,b,c₀,c₈,t₀,t₈,v₀,v₈,step⟩ := runSumcheckRoundsWith_extract run
  have records (j : Fin 8) : ∃ mid,
      (cs j.castSucc).readFrontExt5 = some (mid,a j) ∧
      mid.readFrontExt5 = some (cs j.succ,b j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor 5 D)
        (observeTaggedWith (whirOracleOfDbFor 5 D) (ts j.castSucc) .whirSumcheck
          (encodeSumcheckRound (a j) (b j))) = some (ts j.succ,f.td.tail[j.val]!) ∧
      v j.succ = sumcheckEvalDeg2 (a j) (sumcheckRecoverC1 (v j.castSucc) (a j) (b j))
        (b j) f.td.tail[j.val]! := by
    rw [getElem!_pos _ _ (by omega)]
    exact step j
  have roles : ∀ j : Fin 8, isWhirAbsSqzRoundFor 5 (31 + (j.val+1).toUInt64) = true :=
    by decide +kernel
  obtain ⟨runQ,_,db⟩ := qRunSumcheckRounds_allInDb_for (R := 5) nc 8 31 (k.yPowAbs 0)
    f.rdFin.c5 f.td.cFin f.rdFin.t5 f.td.tFin ts cs a b (fun j => f.td.tail[j.val]!)
    k.hMetaOut c₀ c₈ t₀ t₈ roles (fun j => by
      obtain ⟨mid,h₁,h₂,h₃,_⟩ := records j
      exact ⟨mid,h₁,h₂,h₃⟩) all
  exact ⟨⟨⟨cs,ts,v,a,b,len,⟨c₀,t₀,t₈,v₀,v₈⟩,c₈,records,db⟩⟩,runQ⟩

theorem recorded {H : Answers} (nc : ¬ DbHasCollision whirObs D)
    (hm : ChMeta t 2 t.state .empty)
    (f : M22 D point targets em c t claim root ρ γ β ξ oods)
    (all : AllQueriesInDb H D (qWhirCoreGen (context point targets) c t 25)) :
    Nonempty (Keys f) := by
  let ctx := context point targets
  have ok := context_ok point targets
  have salt : ctx.pAct.zkSaltBytes ≤ 64 := Nat.le_refl _
  unfold qWhirCoreGen at all
  obtain ⟨inter,cont⟩ := allQueriesInDb_bind.mp all
  obtain ⟨interRun,hmMid,⟨kInter⟩⟩ := qInterRoundsFor_allInDb_for (H := H)
    nc ok (zookRhoOpt := some ρ) rfl salt f.inter (by exact le_rfl) hm inter
  change (qInterRoundsFor (context point targets).pAct 0
    ((context point targets).numRounds - 1) c t 25).run H = some (f.curMid,f.chMid) at interRun
  rw [interRun] at cont
  dsimp only at cont
  obtain ⟨fin,cont⟩ := allQueriesInDb_bind.mp cont
  obtain ⟨finRun,⟨kFin⟩⟩ := qFinalRoundFor_allInDb_for (H := H)
    nc ok (rFin := 4) rfl hmMid salt f.rdFin fin
  change (qFinalRoundFor (context point targets).pAct ((context point targets).numRounds - 1)
    f.curMid f.chMid).run H = some (f.rdFin.c5,f.rdFin.t5) at finRun
  rw [finRun] at cont
  dsimp only at cont
  have last := (allQueriesInDb_bind.mp cont).1
  obtain ⟨⟨kTerm⟩,_⟩ := terminal nc f kFin last
  exact ⟨⟨kInter,kFin,kTerm⟩⟩

private theorem head_of_cons {p : WhirParams} {q : ℕ → ℕ}
    {next : TwoCursor} {out : V7Challenger} {v : EF} {r : Digest64}
    {folds : Array EF} {glued : Array GluedClaim}
    {chain : WhirInterChain (whirOracleOfDbFor 5 D) p γ (some ρ) q 0 4
      c t claim root #[] #[] next out v r folds glued}
    (keys : InterChainKeysInDbGen 5 D p γ (some ρ) q chain) :
    ∃ (rd : WhirInterRoundData (whirOracleOfDbFor 5 D) p 0 c t claim root γ (some ρ)
        (q 0) ((#[] : Array EF).size+p.foldingFactor))
      (rest : WhirInterChain (whirOracleOfDbFor 5 D) p γ (some ρ) q 1 3
        rd.c5 rd.t6 rd.claimOut rd.nextRoot (#[] ++ rd.roundAlphas) (#[] ++ rd.gluedAdded)
        next out v r folds glued),
      chain = .cons rd rest ∧
      Nonempty (InterRoundKeysInDbGen 5 D p 0 2 c t claim root γ (some ρ) (q 0)
        ((#[] : Array EF).size+p.foldingFactor) rd) ∧
      Nonempty (InterChainKeysInDbGen 5 D p γ (some ρ) q rest) := by
  cases keys with
  | cons k ks => exact ⟨_,_,rfl,⟨k⟩,⟨ks⟩⟩

theorem Keys.head {f : M22 D point targets em c t claim root ρ γ β ξ oods} (k : Keys f) :
    let p := (context point targets).pAct
    let q := fun j => ((context point targets).rcAt j).numQueries
    ∃ (rd : WhirInterRoundData (whirOracleOfDbFor 5 D) p 0 c t claim root γ (some ρ) 123 3)
      (rest : WhirInterChain (whirOracleOfDbFor 5 D) p γ (some ρ) q 1 3
        rd.c5 rd.t6 rd.claimOut rd.nextRoot (#[] ++ rd.roundAlphas) (#[] ++ rd.gluedAdded)
        f.curMid f.chMid f.claimMid f.rootMid f.foldsMid f.gluedMid),
      f.inter = .cons rd rest ∧
      Nonempty (InterRoundKeysInDbGen 5 D p 0 2 c t claim root γ (some ρ) 123 3 rd) ∧
      Nonempty (InterChainKeysInDbGen 5 D p γ (some ρ) q rest) :=
  head_of_cons k.kInter

end Cryptix.CertiAkita.BlindedHop.Weighted.Execution

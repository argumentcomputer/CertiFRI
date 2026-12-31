import CryptixProofs.CertiAkita.WeightedExecutionRecorded
import CryptixProofs.CertiAkita.WeightedExecutionWeight

/-!
# Locks for the weighted execution and key witnesses

The first round and its continuation are parts of one execution.
This audit also pins the sparse operand in the terminal identity,
the recorded coefficients and the terminal cursor check.
-/

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiAkita.BlindedHop Cryptix.CertiAkita.BlindedHop.Weighted
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Prefix : WhirHashOracle →
  WhirParams →
    Array GoldilocksExt5 →
      Array GoldilocksExt5 →
        ExtraMaskOpening →
          ByteArray →
            Digest64 →
              GoldilocksExt5 →
                TwoCursor →
                  V7Challenger →
                    GoldilocksExt5 →
                      GoldilocksExt5 →
                        GoldilocksExt5 → GoldilocksExt5 → Array (GoldilocksExt5 × GoldilocksExt5) → Prop :=
fun H p point targets em proof root mask cur ch ρ γ β ξ oods =>
  ∃ c₁ c₂ t₃ t₄ t₅ t₆,
    { bytes := proof, front := 4, back := proof.size }.readFrontDigest64 = some (c₁, root) ∧
      c₁.readFrontExt5 = some (c₂, mask) ∧
        sampleChallengeExt5With H (observe H p point targets em root mask) = some (t₃, ρ) ∧
          sampleChallengeExt5With H t₃ = some (t₄, γ) ∧
            sampleChallengeExt5With H t₄ = some (t₅, β) ∧
              readOodSamplesWith H c₂ t₅ p.zkExtParams.oodSamples = some (cur, t₆, oods) ∧
                sampleChallengeExt5With H t₆ = some (ch, ξ)
-/
#guard_msgs (whitespace := lax) in
#print Execution.Prefix

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Execution.initialClaim : Array GoldilocksExt5 →
  ExtraMaskOpening →
    GoldilocksExt5 →
      GoldilocksExt5 →
        GoldilocksExt5 → GoldilocksExt5 → GoldilocksExt5 → Array (GoldilocksExt5 × GoldilocksExt5) → GoldilocksExt5 :=
fun targets em mask ρ γ β ξ oods =>
  have g := powersExt5 γ targets.size;
  have high :=
    List.foldl (fun acc i => acc.add (g[i]!.mul em.rDots[i]!)) (ρ.mul em.maskEval) (List.range em.rDots.size);
  have comb := powersExt5 ξ (oods.size + 1);
  List.foldl (fun acc i => acc.add (comb[1 + i]!.mul oods[i]!.2)) ((combine γ ρ mask targets).add (β.mul high))
    (List.range oods.size)
-/
#guard_msgs (whitespace := lax) in
#print Execution.initialClaim

/--
info: structure Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term (H : WhirHashOracle) (p : WhirParams)
  (curIn : TwoCursor) (chIn : V7Challenger) (point : Array GoldilocksExt5) (claimIn : GoldilocksExt5)
  (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5) (allFolds : Array GoldilocksExt5)
  (glued : Array GluedClaim) (residual : Array GoldilocksExt5) (em : ExtraMaskOpening) (β : GoldilocksExt5) : Type
number of parameters: 13
fields:
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.cFin : TwoCursor
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.tFin : V7Challenger
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.claimFin : GoldilocksExt5
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.tail : Array GoldilocksExt5
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.baseW0 : GoldilocksExt5
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.sparseW : GoldilocksExt5
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.baseW : GoldilocksExt5
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.termW : GoldilocksExt5
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.resEval : GoldilocksExt5
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.hsc : runSumcheckRoundsWith H curIn chIn claimIn
        p.logFinalPolyLen =
      some (self.cFin, self.tFin, self.claimFin, self.tail)
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.hfin : self.cFin.finish = true
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.hfullSz : (allFolds ++ self.tail).size =
      (point.push em.msbCoord).size
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.heq : eqEval (point.push em.msbCoord) (allFolds ++ self.tail) =
      some self.baseW0
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.hsparse : evalMsbSparseWeight em.msbWeights
        (allFolds ++ self.tail) =
      some self.sparseW
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.hbaseW : self.baseW.toModel =
      self.baseW0.toModel + β.toModel * self.sparseW.toModel +
        ∑ i, combRand.toModel ^ (1 + ↑i) * (univariateWeightEval baseOods[↑i].1 (allFolds ++ self.tail)).toModel
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.htermW : evalGluedWeight (allFolds ++ self.tail) glued
        self.baseW =
      some self.termW
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.hresEval : mleEval residual self.tail = some self.resEval
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.hcheck : self.claimFin = self.termW.mul self.resEval
constructor:
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Term.mk {H : WhirHashOracle} {p : WhirParams} {curIn : TwoCursor}
    {chIn : V7Challenger} {point : Array GoldilocksExt5} {claimIn : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} {combRand : GoldilocksExt5} {allFolds : Array GoldilocksExt5}
    {glued : Array GluedClaim} {residual : Array GoldilocksExt5} {em : ExtraMaskOpening} {β : GoldilocksExt5}
    (cFin : TwoCursor) (tFin : V7Challenger) (claimFin : GoldilocksExt5) (tail : Array GoldilocksExt5)
    (baseW0 sparseW baseW termW resEval : GoldilocksExt5)
    (hsc : runSumcheckRoundsWith H curIn chIn claimIn p.logFinalPolyLen = some (cFin, tFin, claimFin, tail))
    (hfin : cFin.finish = true) (hfullSz : (allFolds ++ tail).size = (point.push em.msbCoord).size)
    (heq : eqEval (point.push em.msbCoord) (allFolds ++ tail) = some baseW0)
    (hsparse : evalMsbSparseWeight em.msbWeights (allFolds ++ tail) = some sparseW)
    (hbaseW :
      baseW.toModel =
        baseW0.toModel + β.toModel * sparseW.toModel +
          ∑ i, combRand.toModel ^ (1 + ↑i) * (univariateWeightEval baseOods[↑i].1 (allFolds ++ tail)).toModel)
    (htermW : evalGluedWeight (allFolds ++ tail) glued baseW = some termW)
    (hresEval : mleEval residual tail = some resEval) (hcheck : claimFin = termW.mul resEval) :
    Term H p curIn chIn point claimIn baseOods combRand allFolds glued residual em β
-/
#guard_msgs (whitespace := lax) in
#print Execution.Term

/--
info: structure Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full (H : WhirHashOracle) (p : WhirParams)
  (curInit : TwoCursor) (chInit : V7Challenger) (point : Array GoldilocksExt5) (claimInit : GoldilocksExt5)
  (root0 : Digest64) (batchGamma : GoldilocksExt5) (baseOods : Array (GoldilocksExt5 × GoldilocksExt5))
  (combRand zookRho : GoldilocksExt5) (em : ExtraMaskOpening) (β : GoldilocksExt5) (qAt : ℕ → ℕ) : Type
number of parameters: 14
fields:
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full.curMid : TwoCursor
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full.chMid : V7Challenger
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full.claimMid : GoldilocksExt5
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full.rootMid : Digest64
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full.foldsMid : Array GoldilocksExt5
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full.gluedMid : Array GluedClaim
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full.inter : WhirInterChain H p batchGamma (some zookRho) qAt 0
      (p.numRounds - 1) curInit chInit claimInit root0 #[] #[] self.curMid self.chMid self.claimMid self.rootMid
      self.foldsMid self.gluedMid
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full.rdFin : WhirFinalRoundData H p (p.numRounds - 1) self.curMid
      self.chMid self.claimMid self.rootMid (qAt (p.numRounds - 1))
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full.td : Term H p self.rdFin.c5 self.rdFin.t5 point
      self.rdFin.claimOut baseOods combRand (self.foldsMid ++ self.rdFin.roundAlphas) self.gluedMid self.rdFin.residual
      em β
constructor:
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Full.mk {H : WhirHashOracle} {p : WhirParams} {curInit : TwoCursor}
    {chInit : V7Challenger} {point : Array GoldilocksExt5} {claimInit : GoldilocksExt5} {root0 : Digest64}
    {batchGamma : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {combRand zookRho : GoldilocksExt5} {em : ExtraMaskOpening} {β : GoldilocksExt5} {qAt : ℕ → ℕ} (curMid : TwoCursor)
    (chMid : V7Challenger) (claimMid : GoldilocksExt5) (rootMid : Digest64) (foldsMid : Array GoldilocksExt5)
    (gluedMid : Array GluedClaim)
    (inter :
      WhirInterChain H p batchGamma (some zookRho) qAt 0 (p.numRounds - 1) curInit chInit claimInit root0 #[] #[] curMid
        chMid claimMid rootMid foldsMid gluedMid)
    (rdFin : WhirFinalRoundData H p (p.numRounds - 1) curMid chMid claimMid rootMid (qAt (p.numRounds - 1)))
    (td :
      Term H p rdFin.c5 rdFin.t5 point rdFin.claimOut baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid
        rdFin.residual em β) :
    Full H p curInit chInit point claimInit root0 batchGamma baseOods combRand zookRho em β qAt
-/
#guard_msgs (whitespace := lax) in
#print Execution.Full

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Weighted.Execution.M22 : Table →
  Array EF →
    Array EF →
      ExtraMaskOpening → TwoCursor → V7Challenger → EF → Digest64 → EF → EF → EF → EF → Array (EF × EF) → Type :=
fun D point targets em c t claim root ρ γ β ξ oods =>
  Full (whirOracleOfDbFor 5 D) (context point targets).pAct c t point claim root γ oods ξ ρ em β fun k =>
    ((context point targets).rcAt k).numQueries
-/
#guard_msgs (whitespace := lax) in
#print Execution.M22

/--
info: structure Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys {D : Table} {point targets : Array EF}
  {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64} {ρ γ β ξ : EF}
  {oods : Array (EF × EF)} (f : M22 D point targets em c t claim root ρ γ β ξ oods) : Type
number of parameters: 14
fields:
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.cursSc : Fin 9 → TwoCursor
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.chsSc : Fin 9 → V7Challenger
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.sigmasSc : Fin 9 → EF
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.c0s : Fin 8 → EF
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.c2s : Fin 8 → EF
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.hTailSz : f.td.tail.size = 8
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.hSc0 : self.cursSc 0 = f.rdFin.c5 ∧
      self.chsSc 0 = f.rdFin.t5 ∧
        self.chsSc 8 = f.td.tFin ∧ self.sigmasSc 0 = f.rdFin.claimOut ∧ self.sigmasSc 8 = f.td.claimFin
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.hEnd : self.cursSc 8 = f.td.cFin
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.hScStep : ∀ (j : Fin 8),
      ∃ mid,
        (self.cursSc j.castSucc).readFrontExt5 = some (mid, self.c0s j) ∧
          mid.readFrontExt5 = some (self.cursSc j.succ, self.c2s j) ∧
            sampleChallengeExt5With (whirOracleOfDbFor 5 D)
                  (observeTaggedWith (whirOracleOfDbFor 5 D) (self.chsSc j.castSucc) Blake2bDomain.whirSumcheck
                    (encodeSumcheckRound (self.c0s j) (self.c2s j))) =
                some (self.chsSc j.succ, f.td.tail[↑j]!) ∧
              self.sigmasSc j.succ =
                sumcheckEvalDeg2 (self.c0s j) (sumcheckRecoverC1 (self.sigmasSc j.castSucc) (self.c0s j) (self.c2s j))
                  (self.c2s j) f.td.tail[↑j]!
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.hScDb : AllScStepsInDb D 31 8 self.c0s self.c2s
      self.chsSc
constructor:
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.TerminalKeys.mk {D : Table} {point targets : Array EF}
    {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64} {ρ γ β ξ : EF}
    {oods : Array (EF × EF)} {f : M22 D point targets em c t claim root ρ γ β ξ oods} (cursSc : Fin 9 → TwoCursor)
    (chsSc : Fin 9 → V7Challenger) (sigmasSc : Fin 9 → EF) (c0s c2s : Fin 8 → EF) (hTailSz : f.td.tail.size = 8)
    (hSc0 :
      cursSc 0 = f.rdFin.c5 ∧
        chsSc 0 = f.rdFin.t5 ∧ chsSc 8 = f.td.tFin ∧ sigmasSc 0 = f.rdFin.claimOut ∧ sigmasSc 8 = f.td.claimFin)
    (hEnd : cursSc 8 = f.td.cFin)
    (hScStep :
      ∀ (j : Fin 8),
        ∃ mid,
          (cursSc j.castSucc).readFrontExt5 = some (mid, c0s j) ∧
            mid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
              sampleChallengeExt5With (whirOracleOfDbFor 5 D)
                    (observeTaggedWith (whirOracleOfDbFor 5 D) (chsSc j.castSucc) Blake2bDomain.whirSumcheck
                      (encodeSumcheckRound (c0s j) (c2s j))) =
                  some (chsSc j.succ, f.td.tail[↑j]!) ∧
                sigmasSc j.succ =
                  sumcheckEvalDeg2 (c0s j) (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j)
                    f.td.tail[↑j]!)
    (hScDb : AllScStepsInDb D 31 8 c0s c2s chsSc) : TerminalKeys f
-/
#guard_msgs (whitespace := lax) in
#print Execution.TerminalKeys

/--
info: structure Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Keys {D : Table} {point targets : Array EF}
  {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64} {ρ γ β ξ : EF}
  {oods : Array (EF × EF)} (f : M22 D point targets em c t claim root ρ γ β ξ oods) : Type
number of parameters: 14
fields:
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Keys.kInter : InterChainKeysInDbGen 5 D (context point targets).pAct
      γ (some ρ) (fun k => ((context point targets).rcAt k).numQueries) f.inter
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Keys.kFin : FinalRoundKeysInDbGen 5 4 D (context point targets).pAct
      f.curMid f.chMid f.claimMid f.rootMid 40 f.rdFin
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Keys.kTerm : TerminalKeys f
constructor:
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Keys.mk {D : Table} {point targets : Array EF}
    {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64} {ρ γ β ξ : EF}
    {oods : Array (EF × EF)} {f : M22 D point targets em c t claim root ρ γ β ξ oods}
    (kInter :
      InterChainKeysInDbGen 5 D (context point targets).pAct γ (some ρ)
        (fun k => ((context point targets).rcAt k).numQueries) f.inter)
    (kFin : FinalRoundKeysInDbGen 5 4 D (context point targets).pAct f.curMid f.chMid f.claimMid f.rootMid 40 f.rdFin)
    (kTerm : TerminalKeys f) : Keys f
-/
#guard_msgs (whitespace := lax) in
#print Execution.Keys

/--
info: @Execution.translate : ∀ {f : ℕ → WeightedState → Option (ForInStep WeightedState)} {xs : List ℕ}
  {start stop : WeightedState},
  forIn xs start f = some stop → forIn xs (toOrdinary start) (translated f) = some (toOrdinary stop)
-/
#guard_msgs (whitespace := lax) in
#check @Execution.translate

/--
info: initial_eq : ∀ (targets : Array GoldilocksExt5) (em : ExtraMaskOpening) (mask ρ γ β ξ : GoldilocksExt5)
  (oods : Array (GoldilocksExt5 × GoldilocksExt5)),
  em.rDots.size = targets.size →
    (initialClaim targets em mask ρ γ β ξ oods).toModel =
      combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
        ∑ i, ξ.toModel ^ (1 + ↑i) * oods[↑i].2.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Execution.initial_eq

/--
info: @extract : ∀ {H : WhirHashOracle} {p : WhirParams} {point targets : Array GoldilocksExt5} {em : ExtraMaskOpening}
  {proof : ByteArray} {root : Digest64} {mask : GoldilocksExt5} {c : TwoCursor} {t : V7Challenger}
  {ρ γ β ξ : GoldilocksExt5} {oods : Array (GoldilocksExt5 × GoldilocksExt5)} {qAt : ℕ → ℕ},
  2 ≤ p.zkExtParams.numRounds →
    (∀ r < p.zkExtParams.numRounds, p.zkExtParams.queries[r]? = some (qAt r)) →
      verifyWhirZkWithWeightWith H p point targets (some em) proof = some (root, mask) →
        Prefix H p point targets em proof root mask c t ρ γ β ξ oods →
          Nonempty (Full H p.zkExtParams c t point (initialClaim targets em mask ρ γ β ξ oods) root γ oods ξ ρ em β qAt)
-/
#guard_msgs (whitespace := lax) in
#check @Execution.extract

/--
info: @complete : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {proof : ByteArray} {c : TwoCursor}
  {t : V7Challenger} {claim : EF} {root : Digest64} {mask ρ γ β ξ : EF} {oods : Array (EF × EF)},
  verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params point targets (some em) proof = some (root, mask) →
    InitialTranscript D point targets em proof root mask c t ρ γ β ξ oods →
      oods.size = 2 →
        (have a := fromDb D root point targets em mask;
          GoldilocksExt5.toModel claim =
            a.ordinaryTarget (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) +
                  GoldilocksExt5.toModel β * a.highTarget (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) +
                GoldilocksExt5.toModel ξ * GoldilocksExt5.toModel oods[0]!.2 +
              GoldilocksExt5.toModel ξ ^ 2 * GoldilocksExt5.toModel oods[1]!.2) →
          Nonempty (M22 D point targets em c t claim root ρ γ β ξ oods)
-/
#guard_msgs (whitespace := lax) in
#check @Execution.complete

/--
info: @sparse_value : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger}
  {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  (f : M22 D point targets em c t claim root ρ γ β ξ oods),
  point.size = 22 →
    have full := f.foldsMid ++ f.rdFin.roundAlphas ++ f.td.tail;
    full.size = 23 ∧
      f.td.sparseW.toModel = ∑ i, em.msbWeights[i].toModel * Exec.Hop4AirSound.eqPointBitWeight full (2 ^ 22 + ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Execution.sparse_value

/--
info: @recorded : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger}
  {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)} {H : Answers},
  ¬DbHasCollision whirObs D →
    ChMeta t 2 t.state ByteArray.empty →
      ∀ (f : M22 D point targets em c t claim root ρ γ β ξ oods),
        AllQueriesInDb H D (qWhirCoreGen (context point targets) c t 25) → Nonempty (Keys f)
-/
#guard_msgs (whitespace := lax) in
#check @Execution.recorded

/--
info: @Keys.head : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger}
  {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  {f : M22 D point targets em c t claim root ρ γ β ξ oods} (k : Keys f),
  let p := (context point targets).pAct;
  let q := fun j => ((context point targets).rcAt j).numQueries;
  ∃ rd rest,
    f.inter = WhirInterChain.cons rd rest ∧
      Nonempty (InterRoundKeysInDbGen 5 D p 0 2 c t claim root γ (some ρ) 123 3 rd) ∧
        Nonempty (InterChainKeysInDbGen 5 D p γ (some ρ) q rest)
-/
#guard_msgs (whitespace := lax) in
#check @Execution.Keys.head

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.translate' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.translate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.initial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.initial_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.extract

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.complete

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.sparse_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.sparse_value

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.recorded

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Keys.head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.Keys.head

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Execution.weight : Array EF →
  ExtraMaskOpening → EF → EF → Array (EF × EF) → (Fin (22 + 1) → Bool) → Fp5Model :=
fun point em β ξ oods =>
  initialWeight (Qrom.arrayToFinExt5 23 (point.push em.msbCoord)) em.msbWeights (GoldilocksExt5.toModel β)
    (GoldilocksExt5.toModel ξ) (GoldilocksExt5.toModel oods[0]!.1) (GoldilocksExt5.toModel oods[1]!.1)
-/
#guard_msgs (whitespace := lax) in
#print Execution.weight

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Execution.gluedValue : Array EF → GluedClaim → Fp5Model :=
fun z g => g.scalar.toModel * (univariateWeightEval g.point (z.extract g.foldStart)).toModel
-/
#guard_msgs (whitespace := lax) in
#print Execution.gluedValue

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Execution.fullPoint : {D : Table} →
  {point targets : Array EF} →
    {em : ExtraMaskOpening} →
      {c : TwoCursor} →
        {t : V7Challenger} →
          {claim : EF} →
            {root : Digest64} →
              {ρ γ β ξ : EF} →
                {oods : Array (EF × EF)} → M22 D point targets em c t claim root ρ γ β ξ oods → Array EF :=
fun {D} {point targets} {em} {c} {t} {claim} {root} {ρ γ β ξ} {oods} f => f.foldsMid ++ f.rdFin.roundAlphas ++ f.td.tail
-/
#guard_msgs (whitespace := lax) in
#print Execution.fullPoint

/--
info: @sizes : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger}
  {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  (f : M22 D point targets em c t claim root ρ γ β ξ oods),
  point.size = 22 →
    (fullPoint f).size = 23 ∧
      f.td.tail.size = 8 ∧ (f.foldsMid ++ f.rdFin.roundAlphas).size = 15 ∧ f.rdFin.residual.size = 256
-/
#guard_msgs (whitespace := lax) in
#check @Execution.sizes

/--
info: @base_value : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger}
  {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  (f : M22 D point targets em c t claim root ρ γ β ξ oods),
  point.size = 22 →
    oods.size = 2 →
      f.td.baseW.toModel = Multilinear.mleEval (weight point em β ξ oods) (Qrom.arrayToFinExt5 23 (fullPoint f))
-/
#guard_msgs (whitespace := lax) in
#check @Execution.base_value

/--
info: @terminal_weight : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger}
  {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  (f : M22 D point targets em c t claim root ρ γ β ξ oods),
  point.size = 22 →
    oods.size = 2 →
      (∀ (i : Fin f.gluedMid.size), f.gluedMid[↑i].foldStart ≤ 23) ∧
        f.td.termW.toModel =
          Multilinear.mleEval (weight point em β ξ oods) (Qrom.arrayToFinExt5 23 (fullPoint f)) +
            ∑ i, gluedValue (fullPoint f) f.gluedMid[↑i]
-/
#guard_msgs (whitespace := lax) in
#check @Execution.terminal_weight

/--
info: @terminal_identity : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger}
  {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  (f : M22 D point targets em c t claim root ρ γ β ξ oods),
  point.size = 22 →
    oods.size = 2 →
      f.td.claimFin.toModel =
        (Multilinear.mleEval (weight point em β ξ oods) (Qrom.arrayToFinExt5 23 (fullPoint f)) +
            ∑ i, gluedValue (fullPoint f) f.gluedMid[↑i]) *
          Multilinear.mleEval (polyTable 8 (polyOfArrayExt5 f.rdFin.residual)) (Qrom.arrayToFinExt5 8 f.td.tail)
-/
#guard_msgs (whitespace := lax) in
#check @Execution.terminal_identity

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.sizes

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.base_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.base_value

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.terminal_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.terminal_weight

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Execution.terminal_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Execution.terminal_identity

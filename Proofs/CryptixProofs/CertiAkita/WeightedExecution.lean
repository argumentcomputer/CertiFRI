import CryptixProofs.CertiWHIR.Exec.WhirRefines

/-!
# Execution witnesses for the weighted WHIR branch

The intermediate rounds and the final round use the same witnesses
as ordinary ZK WHIR. The terminal identity must account for the
extra MSB coordinate and the sparse high-half linear functional.
-/

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Execution

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines

/-- The terminal cursor, fold coordinates, weights and residual belong
to a single executed terminal check. -/
structure Term (H : WhirHashOracle) (p : WhirParams)
    (curIn : TwoCursor) (chIn : V7Challenger) (point : Array GoldilocksExt5)
    (claimIn : GoldilocksExt5) (baseOods : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5) (allFolds : Array GoldilocksExt5)
    (glued : Array GluedClaim) (residual : Array GoldilocksExt5)
    (em : ExtraMaskOpening) (β : GoldilocksExt5) where
  cFin : TwoCursor
  tFin : V7Challenger
  claimFin : GoldilocksExt5
  tail : Array GoldilocksExt5
  baseW0 : GoldilocksExt5
  sparseW : GoldilocksExt5
  baseW : GoldilocksExt5
  termW : GoldilocksExt5
  resEval : GoldilocksExt5
  hsc : runSumcheckRoundsWith H curIn chIn claimIn p.logFinalPolyLen = some (cFin,tFin,claimFin,tail)
  hfin : cFin.finish = true
  hfullSz : (allFolds ++ tail).size = (point.push em.msbCoord).size
  heq : eqEval (point.push em.msbCoord) (allFolds ++ tail) = some baseW0
  hsparse : evalMsbSparseWeight em.msbWeights (allFolds ++ tail) = some sparseW
  hbaseW : baseW.toModel = baseW0.toModel + β.toModel * sparseW.toModel +
    ∑ i : Fin baseOods.size, combRand.toModel ^ (1+i.val) *
      (univariateWeightEval baseOods[i.val].1 (allFolds ++ tail)).toModel
  htermW : evalGluedWeight (allFolds ++ tail) glued baseW = some termW
  hresEval : mleEval residual tail = some resEval
  hcheck : claimFin = termW.mul resEval

/-- `p` is the active (extended) parameter record. The supplied public
`point` does not yet include the additional MSB coordinate. -/
structure Full (H : WhirHashOracle) (p : WhirParams)
    (curInit : TwoCursor) (chInit : V7Challenger) (point : Array GoldilocksExt5)
    (claimInit : GoldilocksExt5) (root0 : Digest64) (batchGamma : GoldilocksExt5)
    (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand zookRho : GoldilocksExt5)
    (em : ExtraMaskOpening) (β : GoldilocksExt5) (qAt : ℕ → ℕ) where
  curMid : TwoCursor
  chMid : V7Challenger
  claimMid : GoldilocksExt5
  rootMid : Digest64
  foldsMid : Array GoldilocksExt5
  gluedMid : Array GluedClaim
  inter : WhirInterChain H p batchGamma (some zookRho) qAt 0 (p.numRounds - 1)
    curInit chInit claimInit root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid
  rdFin : WhirFinalRoundData H p (p.numRounds-1)
    curMid chMid claimMid rootMid (qAt (p.numRounds-1))
  td : Term H p rdFin.c5 rdFin.t5 point rdFin.claimOut baseOods combRand
    (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual em β

end Cryptix.CertiAkita.BlindedHop.Weighted.Execution

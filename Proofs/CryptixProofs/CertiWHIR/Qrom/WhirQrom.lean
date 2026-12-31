import CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom

/-!
# Full 4-Round + Terminal Sumcheck 128-bit PQ QROM-Q1 Soundness for Executable `Cryptix.CertiWHIR` (`P0-1`)

Closes Carbon Pass-3 audit **`P0-1`** completely:
* **ZERO** `round1EntryClaim`, **ZERO** `round0TranscriptKeysInDb`, **ZERO** `round0MerkleKeysInDb`,
  and **ZERO** `WhirCommittedRun{Transparent,Zk}` wrapper assumptions!
* **Direct Forgery Predicates (`WhirForgeTransparent`, `WhirForgeZk`):** defined directly on
  `(∃ root0, proofRoot0 (proofOf s.1) = some root0 ∧ verify{Transparent,Zk}MultiWith (whirOracleOfDb s.2) ... = true ∧ ¬ ExistsValidWhirOpening{Transparent,Zk} s.2 ... root0)`.
* **Genuine `Nv`-Query Verifier Execution Inside the QROM (`runVerifierInQrom`):**
  discharges ALL Setup, Round `0..3` (sumcheck, next-root/residual, OOD, PoW, pruned Merkle
  leaf+node openings), and Terminal Sumcheck (`fln` steps) DB key recordings unconditionally via
  `runVerifierInQrom_measProb_le` and `whirVerComp_records_all_keys_{transparent,zk}`.
* **Full 4-Round + Terminal Sumcheck Causal Reduction (`whirForge{Transparent,Zk}_implies_bad_of_allQueries`):**
  composes Round `0`, Round `1`, Round `2`, Round `3`, and Terminal Sumcheck (`j = 0..fln`)
  end-to-end so ALL Rounds `0..3` and terminal sumcheck forgeries imply `WhirDbBad ctx s.2`!
* **All 4 Locked Presets Covered (`v7-J` & `CDHZ25` × `transparent` & `zk`)** with strict axiom
  fences `⊆ [propext, Classical.choice, Quot.sound]`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Locked Contexts & Kernel-Checked 4-Round `OK` Certificates (All 4 Presets) -/

def v7JTransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromCtx :=
  ⟨Cryptix.CertiWHIR.v7JParams .transparent,
   v7JRound0, v7JRound1, v7JRound2, v7JRound3, evalPointArr, targetsArr⟩

def v7JZkCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromCtx :=
  ⟨Cryptix.CertiWHIR.v7JParams .zk,
   v7JZkRound0, v7JZkRound1, v7JZkRound2, v7JZkRound3, evalPointArr, targetsArr⟩

def cdhz25TransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromCtx :=
  ⟨Cryptix.CertiWHIR.cdhz25Params .transparent,
   cdhz25Round0, cdhz25Round1, cdhz25Round2, cdhz25Round3, evalPointArr, targetsArr⟩

def cdhz25ZkCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromCtx :=
  ⟨Cryptix.CertiWHIR.cdhz25Params .zk,
   cdhz25ZkRound0, cdhz25ZkRound1, cdhz25ZkRound2, cdhz25ZkRound3, evalPointArr, targetsArr⟩

private theorem whirQromCtx_ok_of_eq {p : WhirParams}
    {rc0 rc1 rc2 rc3 : WhirMCA.WhirRoundCert} {e1 t1 e2 t2 : Array GoldilocksExt5}
    (h : (WhirQromCtx.mk p rc0 rc1 rc2 rc3 e1 t1).OK) :
    (WhirQromCtx.mk p rc0 rc1 rc2 rc3 e2 t2).OK :=
  { numCols20 := h.numCols20, foldK3 := h.foldK3, ood2 := h.ood2, numRounds4 := h.numRounds4,
    shapeOk := h.shapeOk, flnPos := h.flnPos, flnLe9 := h.flnLe9, m0EqAct := h.m0EqAct,
    qEq := h.qEq, qPos := h.qPos, qBound := h.qBound, qpowPos := h.qpowPos, qpowLt := h.qpowLt,
    qpowEq := h.qpowEq, domEq := h.domEq, domLe32 := h.domLe32, nEq := h.nEq,
    d0Eq := h.d0Eq, d1Eq := h.d1Eq, d2Eq := h.d2Eq, d3Eq := h.d3Eq, κGe3 := h.κGe3,
    step0Ok := h.step0Ok, rcOk := h.rcOk, sub1Ok := h.sub1Ok, sub2Ok := h.sub2Ok,
    sub3Ok := h.sub3Ok, oodShiftOk := h.oodShiftOk }

private theorem v7JTransCtx_ok_0 : (v7JTransCtx #[] #[]).OK := by
  have hfull := v7JWhirLadder_fullQrom_ok
  have h0 := hfull.2.2 v7JRound0 (by simp [v7JWhirLadder])
  have h1 := hfull.2.2 v7JRound1 (by simp [v7JWhirLadder])
  have h2 := hfull.2.2 v7JRound2 (by simp [v7JWhirLadder])
  have h3 := hfull.2.2 v7JRound3 (by simp [v7JWhirLadder])
  exact
    { numCols20 := rfl, foldK3 := rfl, ood2 := rfl, numRounds4 := rfl,
      shapeOk := by decide, flnPos := by decide, flnLe9 := by decide, m0EqAct := rfl,
      qEq := fun r => by fin_cases r <;> rfl,
      qPos := fun r => by fin_cases r <;> decide,
      qBound := fun r => by fin_cases r <;> decide,
      qpowPos := fun r => by fin_cases r <;> decide,
      qpowLt := fun r => by fin_cases r <;> decide,
      qpowEq := fun r => by fin_cases r <;> rfl,
      domEq := fun r => by fin_cases r <;> rfl,
      domLe32 := fun r => by fin_cases r <;> decide,
      nEq := fun r => by fin_cases r <;> rfl,
      d0Eq := rfl, d1Eq := rfl, d2Eq := rfl, d3Eq := rfl,
      κGe3 := fun r => by fin_cases r <;> decide,
      step0Ok := v7JRound0_step0_ok,
      rcOk := fun r => by fin_cases r; exact v7JRound0_ok; exact v7JRound1_ok; exact v7JRound2_ok; exact v7JRound3_ok,
      sub1Ok := fun r => by fin_cases r; exact h0.1; exact h1.1; exact h2.1; exact h3.1,
      sub2Ok := fun r => by fin_cases r; exact h0.2.1; exact h1.2.1; exact h2.2.1; exact h3.2.1,
      sub3Ok := fun r => by fin_cases r; exact h0.2.2.1; exact h1.2.2.1; exact h2.2.2.1; exact h3.2.2.1,
      oodShiftOk := fun r => by fin_cases r; exact h0.2.2.2; exact h1.2.2.2; exact h2.2.2.2; exact h3.2.2.2 }

theorem v7JTransCtx_ok (evalPointArr targetsArr : Array GoldilocksExt5) :
    (v7JTransCtx evalPointArr targetsArr).OK := whirQromCtx_ok_of_eq v7JTransCtx_ok_0

private theorem v7JZkCtx_ok_0 : (v7JZkCtx #[] #[]).OK := by
  have hfull := v7JZkWhirLadder_fullQrom_ok
  have h0 := hfull.2.2 v7JZkRound0 (by simp [v7JZkWhirLadder])
  have h1 := hfull.2.2 v7JZkRound1 (by simp [v7JZkWhirLadder])
  have h2 := hfull.2.2 v7JZkRound2 (by simp [v7JZkWhirLadder])
  have h3 := hfull.2.2 v7JZkRound3 (by simp [v7JZkWhirLadder])
  exact
    { numCols20 := rfl, foldK3 := rfl, ood2 := rfl, numRounds4 := rfl,
      shapeOk := by decide, flnPos := by decide, flnLe9 := by decide, m0EqAct := rfl,
      qEq := fun r => by fin_cases r <;> rfl,
      qPos := fun r => by fin_cases r <;> decide,
      qBound := fun r => by fin_cases r <;> decide,
      qpowPos := fun r => by fin_cases r <;> decide,
      qpowLt := fun r => by fin_cases r <;> decide,
      qpowEq := fun r => by fin_cases r <;> rfl,
      domEq := fun r => by fin_cases r <;> rfl,
      domLe32 := fun r => by fin_cases r <;> decide,
      nEq := fun r => by fin_cases r <;> rfl,
      d0Eq := rfl, d1Eq := rfl, d2Eq := rfl, d3Eq := rfl,
      κGe3 := fun r => by fin_cases r <;> decide,
      step0Ok := v7JZkRound0_step0_ok,
      rcOk := fun r => by fin_cases r; exact v7JZkRound0_ok; exact v7JZkRound1_ok; exact v7JZkRound2_ok; exact v7JZkRound3_ok,
      sub1Ok := fun r => by fin_cases r; exact h0.1; exact h1.1; exact h2.1; exact h3.1,
      sub2Ok := fun r => by fin_cases r; exact h0.2.1; exact h1.2.1; exact h2.2.1; exact h3.2.1,
      sub3Ok := fun r => by fin_cases r; exact h0.2.2.1; exact h1.2.2.1; exact h2.2.2.1; exact h3.2.2.1,
      oodShiftOk := fun r => by fin_cases r; exact h0.2.2.2; exact h1.2.2.2; exact h2.2.2.2; exact h3.2.2.2 }

theorem v7JZkCtx_ok (evalPointArr targetsArr : Array GoldilocksExt5) :
    (v7JZkCtx evalPointArr targetsArr).OK := whirQromCtx_ok_of_eq v7JZkCtx_ok_0

private theorem cdhz25TransCtx_ok_0 : (cdhz25TransCtx #[] #[]).OK := by
  have hfull := cdhz25WhirLadder_fullQrom_ok
  have h0 := hfull.2.2 cdhz25Round0 (by simp [cdhz25WhirLadder])
  have h1 := hfull.2.2 cdhz25Round1 (by simp [cdhz25WhirLadder])
  have h2 := hfull.2.2 cdhz25Round2 (by simp [cdhz25WhirLadder])
  have h3 := hfull.2.2 cdhz25Round3 (by simp [cdhz25WhirLadder])
  exact
    { numCols20 := rfl, foldK3 := rfl, ood2 := rfl, numRounds4 := rfl,
      shapeOk := by decide, flnPos := by decide, flnLe9 := by decide, m0EqAct := rfl,
      qEq := fun r => by fin_cases r <;> rfl,
      qPos := fun r => by fin_cases r <;> decide,
      qBound := fun r => by fin_cases r <;> decide,
      qpowPos := fun r => by fin_cases r <;> decide,
      qpowLt := fun r => by fin_cases r <;> decide,
      qpowEq := fun r => by fin_cases r <;> rfl,
      domEq := fun r => by fin_cases r <;> rfl,
      domLe32 := fun r => by fin_cases r <;> decide,
      nEq := fun r => by fin_cases r <;> rfl,
      d0Eq := rfl, d1Eq := rfl, d2Eq := rfl, d3Eq := rfl,
      κGe3 := fun r => by fin_cases r <;> decide,
      step0Ok := cdhz25Round0_step0_ok,
      rcOk := fun r => by fin_cases r; exact cdhz25Round0_ok; exact cdhz25Round1_ok; exact cdhz25Round2_ok; exact cdhz25Round3_ok,
      sub1Ok := fun r => by fin_cases r; exact h0.1; exact h1.1; exact h2.1; exact h3.1,
      sub2Ok := fun r => by fin_cases r; exact h0.2.1; exact h1.2.1; exact h2.2.1; exact h3.2.1,
      sub3Ok := fun r => by fin_cases r; exact h0.2.2.1; exact h1.2.2.1; exact h2.2.2.1; exact h3.2.2.1,
      oodShiftOk := fun r => by fin_cases r; exact h0.2.2.2; exact h1.2.2.2; exact h2.2.2.2; exact h3.2.2.2 }

theorem cdhz25TransCtx_ok (evalPointArr targetsArr : Array GoldilocksExt5) :
    (cdhz25TransCtx evalPointArr targetsArr).OK := whirQromCtx_ok_of_eq cdhz25TransCtx_ok_0

private theorem cdhz25ZkCtx_ok_0 : (cdhz25ZkCtx #[] #[]).OK := by
  have hfull := cdhz25ZkWhirLadder_fullQrom_ok
  have h0 := hfull.2.2 cdhz25ZkRound0 (by simp [cdhz25ZkWhirLadder])
  have h1 := hfull.2.2 cdhz25ZkRound1 (by simp [cdhz25ZkWhirLadder])
  have h2 := hfull.2.2 cdhz25ZkRound2 (by simp [cdhz25ZkWhirLadder])
  have h3 := hfull.2.2 cdhz25ZkRound3 (by simp [cdhz25ZkWhirLadder])
  exact
    { numCols20 := rfl, foldK3 := rfl, ood2 := rfl, numRounds4 := rfl,
      shapeOk := by decide, flnPos := by decide, flnLe9 := by decide, m0EqAct := rfl,
      qEq := fun r => by fin_cases r <;> rfl,
      qPos := fun r => by fin_cases r <;> decide,
      qBound := fun r => by fin_cases r <;> decide,
      qpowPos := fun r => by fin_cases r <;> decide,
      qpowLt := fun r => by fin_cases r <;> decide,
      qpowEq := fun r => by fin_cases r <;> rfl,
      domEq := fun r => by fin_cases r <;> rfl,
      domLe32 := fun r => by fin_cases r <;> decide,
      nEq := fun r => by fin_cases r <;> rfl,
      d0Eq := rfl, d1Eq := rfl, d2Eq := rfl, d3Eq := rfl,
      κGe3 := fun r => by fin_cases r <;> decide,
      step0Ok := cdhz25ZkRound0_step0_ok,
      rcOk := fun r => by fin_cases r; exact cdhz25ZkRound0_ok; exact cdhz25ZkRound1_ok; exact cdhz25ZkRound2_ok; exact cdhz25ZkRound3_ok,
      sub1Ok := fun r => by fin_cases r; exact h0.1; exact h1.1; exact h2.1; exact h3.1,
      sub2Ok := fun r => by fin_cases r; exact h0.2.1; exact h1.2.1; exact h2.2.1; exact h3.2.1,
      sub3Ok := fun r => by fin_cases r; exact h0.2.2.1; exact h1.2.2.1; exact h2.2.2.1; exact h3.2.2.1,
      oodShiftOk := fun r => by fin_cases r; exact h0.2.2.2; exact h1.2.2.2; exact h2.2.2.2; exact h3.2.2.2 }

theorem cdhz25ZkCtx_ok (evalPointArr targetsArr : Array GoldilocksExt5) :
    (cdhz25ZkCtx evalPointArr targetsArr).OK := whirQromCtx_ok_of_eq cdhz25ZkCtx_ok_0

/-! ## 2. Direct Forgery & Committed Opening Predicates (`P0-1` — ZERO Wrapper Assumptions!) -/

/-- Deterministically extract `root0` from bytes `[4..68)` of `proof`. -/
def proofRoot0 (proof : ByteArray) : Option Digest64 :=
  (TwoCursor.mk proof 4 proof.size).readFrontDigest64.map Prod.snd

/-- **Valid Committed Transparent Opening in `D`:**
there exist `C = 20` degree-`< rc0.cert.d` polynomials `v_0, ..., v_{19}` agreeing with
`dbExtractTransCols D p root0` on `B ⊆ D₀` (`|B| ≥ rc0.cert.thrLo`) whose multilinear evaluations
at `evalPointArr` equal `targetsArr` for EVERY column `c < 20`! -/
def ExistsValidWhirOpeningTransparent (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (evalPointArr targetsArr : Array GoldilocksExt5) (root0 : Digest64) : Prop :=
  ∃ v : Fin 20 → Fp5Model[X],
    (∀ c : Fin 20, (v c).degree < rc0.cert.d) ∧
    (∃ B ⊆ cosetDom0 (p.roundDomain 0) (p.roundLeaves 0),
      rc0.cert.thrLo ≤ B.card ∧
      ∀ c : Fin 20, ∀ x ∈ B, dbExtractTransCols D p root0 c x = (v c).eval x) ∧
    (∀ c : Fin 20,
      Multilinear.mleEval (polyTable p.logNumRows (v c))
        (arrayToFinExt5 p.logNumRows evalPointArr) =
      GoldilocksExt5.toModel targetsArr[c.val]!)

/-- **Valid Committed MSB-Blinded ZK Opening in `D`:**
there exist `C = 20` degree-`< rc0.cert.d` MSB-extended polynomials `v_0, ..., v_{19}` agreeing
with `dbExtractZkCols D p root0` on `B ⊆ D₀` (`|B| ≥ rc0.cert.thrLo`) whose multilinear
evaluations at `extPoint = evalPointArr ++ [0]` equal `targetsArr` for EVERY column `c < 20`! -/
def ExistsValidWhirOpeningZk (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (evalPointArr targetsArr : Array GoldilocksExt5) (root0 : Digest64) : Prop :=
  ∃ v : Fin 20 → Fp5Model[X],
    (∀ c : Fin 20, (v c).degree < rc0.cert.d) ∧
    (∃ B ⊆ cosetDom0 (p.zkExtParams.roundDomain 0) (p.zkExtParams.roundLeaves 0),
      rc0.cert.thrLo ≤ B.card ∧
      ∀ c : Fin 20, ∀ x ∈ B, dbExtractZkCols D p root0 c x = (v c).eval x) ∧
    (∀ c : Fin 20,
      Multilinear.mleEval (polyTable (p.logNumRows + 1) (v c))
        (fun i : Fin (p.logNumRows + 1) =>
          if i.val < p.logNumRows then GoldilocksExt5.toModel evalPointArr[i.val]! else 0) =
      GoldilocksExt5.toModel targetsArr[c.val]!)

/-- **Direct Transparent Forgery Event (`WhirForgeTransparent`, `P0-1`):**
executable `verifyTransparentMultiWith (whirOracleOfDb s.2)` accepts on `proofOf s.1`, yet NO valid
committed transparent opening exists in `s.2` for `(evalPointArr, targetsArr, root0)`!
ZERO `round1EntryClaim`, ZERO `round0TranscriptKeysInDb`, ZERO `round0MerkleKeysInDb`! -/
def WhirForgeTransparent {A : Type*} (ctx : WhirQromCtx)
    (proofOf : A → ByteArray) (s : COState A WhirQromX WhirQromY) : Prop :=
  ∃ root0 : Digest64,
    proofRoot0 (proofOf s.1) = some root0 ∧
    Cryptix.CertiWHIR.verifyTransparentMultiWith (whirOracleOfDb s.2) ctx.p
      ctx.evalPointArr ctx.targetsArr (proofOf s.1) = true ∧
    ¬ ExistsValidWhirOpeningTransparent s.2 ctx.p ctx.rc0 ctx.evalPointArr ctx.targetsArr root0

/-- **Direct ZK Forgery Event (`WhirForgeZk`, `P0-1`):**
executable `verifyZkMultiWith (whirOracleOfDb s.2)` accepts on `proofOf s.1`, yet NO valid
committed MSB-blinded opening exists in `s.2` for `(evalPointArr, targetsArr, root0)`!
ZERO `round1EntryClaim`, ZERO `round0TranscriptKeysInDb`, ZERO `round0MerkleKeysInDb`! -/
def WhirForgeZk {A : Type*} (ctx : WhirQromCtx)
    (proofOf : A → ByteArray) (s : COState A WhirQromX WhirQromY) : Prop :=
  ∃ root0 : Digest64,
    proofRoot0 (proofOf s.1) = some root0 ∧
    Cryptix.CertiWHIR.verifyZkMultiWith (whirOracleOfDb s.2) ctx.p
      ctx.evalPointArr ctx.targetsArr (proofOf s.1) = true ∧
    ¬ ExistsValidWhirOpeningZk s.2 ctx.p ctx.rc0 ctx.evalPointArr ctx.targetsArr root0

/-! ## 4. Modular 4-Round + Terminal Sumcheck Causal Reduction -/

/-- **Stage 0 (`whirRound0_forward_and_peel`):**
Aligns Setup `r = 2` (`combRand`) and Round `0` (`r = 3..8`) inside `D` from `InterRoundKeysInDb 0 2`,
producing `dbR8Entry ctx D (k0.yAbsPow 0) = some e1` AND a backward-peel theorem turning any
valid Round-1 entry claim `(P₁ ∈ L₁, e1.claim = whirClaimSum e1.wt (polyTable ctx.m1 P₁))` into a
Round-0 batched codeword `(P₀, B₀)` matching `r1.batchedClaim ctx`! -/
private theorem whirRound0_forward_and_peel
    {ctx : WhirQromCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBad ctx D)
    {st1 : Digest64} {r1 : R1State} (hr1Db : dbR1OfSt ctx D st1 = some r1)
    -- Setup `r = 2`
    {ch1 chAfterOod0 chCore : V7Challenger} {cOod0 cCore : TwoCursor}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} {combRand claim0 : GoldilocksExt5}
    {yO00 yO01 y2 : WhirQromY}
    (hm1 : ChMeta ch1 1 st1 ByteArray.empty)
    (hoods0 : readOodSamplesWith (whirOracleOfDb D) cOod0 ch1 2 = some (cCore, chAfterOod0, baseOods))
    (hbo0 : (baseOods[0]!).1 = r1.ood0Pt0) (hbo1 : (baseOods[1]!).1 = r1.ood0Pt1)
    (hcomb : sampleChallengeExt5With (whirOracleOfDb D) chAfterOod0 = some (chCore, combRand))
    (hDO00 : D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO00)
    (hDO01 : D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO01)
    (hD2 : D (absorb2Key 2 st1 (yO00 0) (yO01 0)) = some y2)
    (hclaim0 : GoldilocksExt5.toModel claim0 =
      r1.batchedClaim ctx +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2)
    -- Round 0 execution + keys
    {root0 : Digest64} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    (rd0 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 0 cCore chCore claim0 root0
      batchGamma zookRhoOpt ctx.rc0.numQueries ctx.pAct.foldingFactor)
    (k0 : InterRoundKeysInDb D ctx.pAct 0 2 cCore chCore claim0 root0
      batchGamma zookRhoOpt ctx.rc0.numQueries ctx.pAct.foldingFactor rd0)
    (hfqAlign : ∀ (i : Fin rd0.queries.size),
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩
      let w₀ := dbRound0Word ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) :
    ∃ (e1 : RoundEntryState ctx.m1) (qPts0 : Fin ctx.rc0.numQueries → Fp5Model),
      dbR8Entry ctx D (k0.yAbsPow 0) = some e1 ∧
      e1.root = rd0.nextRoot ∧
      e1.claim = GoldilocksExt5.toModel rd0.claimOut ∧
      e1.wt = whirWeightShift
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
          (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[1]!)
            (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[0]!)
              (whirWeight0 ctx.evalPt (GoldilocksExt5.toModel combRand)
                (GoldilocksExt5.toModel (baseOods[0]!).1)
                (GoldilocksExt5.toModel (baseOods[1]!).1)))))
        (GoldilocksExt5.toModel rd0.shiftRand)
        (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)
        (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) qPts0 ∧
      (∀ j : Fin ctx.rc0.numQueries,
        qPts0 j = GoldilocksExt5.toModel (rd0.foldedQueries[j.val]!).1) ∧
      rd0.nextOod.size = 2 ∧
      rd0.foldedQueries.size = ctx.rc0.numQueries ∧
      ((∃ P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 e1.root,
          e1.claim = whirClaimSum e1.wt (polyTable ctx.m1 P₁)) →
        ∃ (P₀ : Fp5Model[X]) (B₀ : Finset Fp5Model),
          P₀.degree < ctx.rc0.cert.d ∧
          B₀ ⊆ cosetDom0 ctx.logDom0 ctx.logLeaves0 ∧
          ctx.rc0.cert.thrLo ≤ B₀.card ∧
          (∀ x ∈ B₀, dbRound0Word ctx D r1 x = P₀.eval x) ∧
          r1.batchedClaim ctx = Multilinear.mleEval (polyTable ctx.m0 P₀) ctx.evalPt) := by
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAt ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDb D
  have hood2Act : ctx.pAct.oodSamples = 2 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.ood2
  -- === Round 2: baseOods observations + combRand ===
  obtain ⟨hboSz, chs0_1, _, chs0_2, h010, h020, h02L, _, _, h01st, h02st⟩ :=
    readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  have hm1_1 : ChMeta (chs0_1 1) 1 st1 ByteArray.empty := by
    have hfl : chFlushWith H (chs0_1 0) = chs0_1 0 := by rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
    have hst := h01st 0
    change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hst
    exact sampleChallengeExt5With_meta (by rw [hfl, h010]; exact hm1) hst
  have hm1_2 : ChMeta (chs0_2 0) 1 st1 ByteArray.empty := by
    rw [h020]
    have hfl : chFlushWith H (chs0_1 1) = chs0_1 1 := by unfold chFlushWith; simp [hm1_1.2.2.2.2]
    have hst := h01st 1
    change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hst
    exact sampleChallengeExt5With_meta (by rw [hfl]; exact hm1_1) hst
  have hdO00 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[0]!).2) = yO00 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDO00
  have hdO01 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[1]!).2) = yO01 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDO01
  have hm_ood0_1 : ChMeta (chs0_2 1) 1 st1 (digest64Bytes (yO00 0)) := by
    have hst0 := (h02st 0).2
    change chs0_2 1 = observeTaggedWith H (chs0_2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[0]'(by omega)).2) at hst0
    rw [← hbo0E] at hst0; rw [hst0]; unfold observeTaggedWith; rw [hdO00]
    exact observeDigest64_meta_empty hm1_2 (yO00 0)
  have hm_ood0_2 : ChMeta chAfterOod0 1 st1 (digest64PairBytes (yO00 0) (yO01 0)) := by
    have hst1 := (h02st 1).2
    change chs0_2 (Fin.last 2) = observeTaggedWith H (chs0_2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[1]'(by omega)).2) at hst1
    rw [← hbo1E] at hst1; rw [← h02L, hst1]; unfold observeTaggedWith; rw [hdO01]
    exact observeDigest64_meta_one hm_ood0_1 (yO01 0)
  obtain ⟨hmFl2, hal2⟩ := chFlushWith_aligned_abs hNoCol hm_ood0_2
    (by rw [digest64PairBytes_size]; decide) (by decide)
    (absorbMsg_digest64Pair_size_le 2 st1 _ _) hD2
  have hm2 : ChMeta chCore 2 (y2 0) ByteArray.empty := sampleChallengeExt5With_meta hmFl2 hcomb
  have hPreO00 := dbPreimageExt5_of_noCol hNoCol hDO00
  have hPreO01 := dbPreimageExt5_of_noCol hNoCol hDO01
  have hNoR2 : ¬ whirR2BadAt ctx D st1 (digest64PairBytes (yO00 0) (yO01 0)) y2 := fun hbad =>
    hNoKey _ y2 hD2 (Or.inl ⟨_, 2, st1, digest64PairBytes (yO00 0) (yO01 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inl ⟨rfl, hbad⟩)⟩)
  have hNoHit2 : ¬ xofHit1 (xofWords fun i : Fin 24 => y2 i.succ)
      (combRandBad (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
          ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r1))
        ctx.evalPt (r1.batchedClaim ctx)
        (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel (baseOods[0]!).2)
        (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel (baseOods[1]!).2)) := fun hh =>
    hNoR2 ⟨yO00 0, yO01 0, r1, (baseOods[0]!).2, (baseOods[1]!).2,
      decodeDigest64Pair_eq _ _, hr1Db, hPreO00, hPreO01, hh⟩
  obtain ⟨p2, x2, hsc2, hNoCombBad'⟩ := xofHit1_not_elim hNoHit2
  have hcombEq := (sampleChallengeExt5With_eq_of_aligned_some hal2 hsc2 hcomb).1
  have hNoCombBad : ¬ combRandBad
      (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r1))
      ctx.evalPt (r1.batchedClaim ctx)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel (baseOods[0]!).2)
      (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel (baseOods[1]!).2)
      (GoldilocksExt5.toModel combRand) := by rw [hcombEq]; exact hNoCombBad'
  let r2 : R2State := ⟨r1, (baseOods[0]!).2, (baseOods[1]!).2, combRand⟩
  have hr2Db : dbR2OfSt ctx D (y2 0) = some r2 :=
    dbR2OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hD2) hr1Db hPreO00 hPreO01 (hcombEq ▸ hsc2)
  have hr2Cl : r2.claim0 ctx = GoldilocksExt5.toModel claim0 := by
    unfold R2State.claim0; dsimp only [r2]; rw [hclaim0]
  -- === Rounds 3, 4, 5: 3 sumcheck steps ===
  obtain ⟨_, hchSc0, hchScL, hsig0, hsigL⟩ := k0.hSc0
  obtain ⟨_, _, _, hsc0_s, hsc0_e⟩ := k0.hScStep 0
  obtain ⟨_, _, _, hsc1_s, hsc1_e⟩ := k0.hScStep 1
  obtain ⟨_, _, _, hsc2_s, hsc2_e⟩ := k0.hScStep 2
  change sampleChallengeExt5With H
    (observeTaggedWith H (k0.chsSc 0) .whirSumcheck (encodeSumcheckRound (k0.c0s 0) (k0.c2s 0))) =
    some (k0.chsSc 1, rd0.roundAlphas[0]!) at hsc0_s
  change k0.sigmasSc 1 = sumcheckEvalDeg2 (k0.c0s 0)
    (sumcheckRecoverC1 (k0.sigmasSc 0) (k0.c0s 0) (k0.c2s 0)) (k0.c2s 0) rd0.roundAlphas[0]! at hsc0_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (k0.chsSc 1) .whirSumcheck (encodeSumcheckRound (k0.c0s 1) (k0.c2s 1))) =
    some (k0.chsSc 2, rd0.roundAlphas[1]!) at hsc1_s
  change k0.sigmasSc 2 = sumcheckEvalDeg2 (k0.c0s 1)
    (sumcheckRecoverC1 (k0.sigmasSc 1) (k0.c0s 1) (k0.c2s 1)) (k0.c2s 1) rd0.roundAlphas[1]! at hsc1_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (k0.chsSc 2) .whirSumcheck (encodeSumcheckRound (k0.c0s 2) (k0.c2s 2))) =
    some (k0.chsSc (Fin.last 3), rd0.roundAlphas[2]!) at hsc2_s
  change k0.sigmasSc (Fin.last 3) = sumcheckEvalDeg2 (k0.c0s 2)
    (sumcheckRecoverC1 (k0.sigmasSc 2) (k0.c0s 2) (k0.c2s 2)) (k0.c2s 2) rd0.roundAlphas[2]! at hsc2_e
  rw [hchSc0] at hsc0_s; rw [hsig0] at hsc0_e
  -- Round 3 (step 0)
  obtain ⟨yS0, y3, hDS0, hDA3, hm3⟩ := k0.hScDb 0
  change D (absorb1Key 3 (k0.chsSc 0).state (yS0 0)) = some y3 at hDA3
  change ChMeta (k0.chsSc 1) 3 (y3 0) ByteArray.empty at hm3
  rw [hchSc0, hm2.2.2.2.1] at hDA3
  have hdS0 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k0.c0s 0) (k0.c2s 0)) = yS0 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS0
  have hPreS0 := dbPreimageSc_of_noCol hNoCol hDS0
  have hm_sc0 : ChMeta (observeTaggedWith H chCore .whirSumcheck (encodeSumcheckRound (k0.c0s 0) (k0.c2s 0)))
      2 (y2 0) (digest64Bytes (yS0 0)) := by
    unfold observeTaggedWith; rw [hdS0]; exact observeDigest64_meta_empty hm2 (yS0 0)
  obtain ⟨_, hal3⟩ := chFlushWith_aligned_abs hNoCol hm_sc0
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 3 _ _) hDA3
  have hNoR3 : ¬ whirR3BadAt ctx D (y2 0) (digest64Bytes (yS0 0)) y3 := fun hb =>
    hNoKey _ y3 hDA3 (Or.inl ⟨_, 3, y2 0, digest64Bytes (yS0 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))⟩)
  let w₀ := dbRound0Word ctx D r1
  let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
    ctx.rc0.cert.d ctx.rc0.cert.thrLo w₀
  let wt0 := whirWeight0 ctx.evalPt (GoldilocksExt5.toModel combRand)
    (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1)
  have hNoHit3 : ¬ xofHit1 (xofWords fun i : Fin 24 => y3 i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 2) ((ctx.rc0.cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)) α0M ∨
      scStepBad (m := ctx.m1 + 2) L₀ (fun P => polyTable (ctx.m1 + 3) P) wt0
        (r2.claim0 ctx) (GoldilocksExt5.toModel (k0.c0s 0)) (GoldilocksExt5.toModel (k0.c2s 0)) α0M :=
    fun hh => hNoR3 ⟨yS0 0, r2, k0.c0s 0, k0.c2s 0, decodeDigest64_digest64Bytes _, hr2Db, hPreS0, hh⟩
  obtain ⟨p3, x3, hsc3, hNoBad3'⟩ := xofHit1_not_elim hNoHit3
  have hα0Eq := (sampleChallengeExt5With_eq_of_aligned_some hal3 hsc3 hsc0_s).1
  have hNoBad3 : ¬ (lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 2) ((ctx.rc0.cert.thrLo + 1) / 2)
        (evenWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel rd0.roundAlphas[0]!) ∨
      scStepBad (m := ctx.m1 + 2) L₀ (fun P => polyTable (ctx.m1 + 3) P) wt0
        (r2.claim0 ctx) (GoldilocksExt5.toModel (k0.c0s 0)) (GoldilocksExt5.toModel (k0.c2s 0))
        (GoldilocksExt5.toModel rd0.roundAlphas[0]!)) := by
    have : (ctx.rc0.cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1 = (ctx.rc0.cert.thrLo + 1) / 2 := by omega
    rw [← this, hα0Eq]; exact hNoBad3'
  let r3 : R3State := ⟨r2, k0.c0s 0, k0.c2s 0, rd0.roundAlphas[0]!⟩
  have hr3Db : dbR3OfSt ctx D (y3 0) = some r3 :=
    dbR3OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hDA3) hr2Db hPreS0 (hα0Eq ▸ hsc3)
  have hr3Cl : r3.claim1 ctx = GoldilocksExt5.toModel (k0.sigmasSc 1) := by
    unfold R3State.claim1; dsimp only [r3]; rw [hr2Cl, hsc0_e, sumcheckEvalDeg2_refines]
  -- Round 4 (step 1)
  obtain ⟨yS1, y4, hDS1, hDA4, hm4⟩ := k0.hScDb 1
  change D (absorb1Key 4 (k0.chsSc 1).state (yS1 0)) = some y4 at hDA4
  change ChMeta (k0.chsSc 2) 4 (y4 0) ByteArray.empty at hm4
  rw [hm3.2.2.2.1] at hDA4
  have hdS1 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k0.c0s 1) (k0.c2s 1)) = yS1 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS1
  have hPreS1 := dbPreimageSc_of_noCol hNoCol hDS1
  have hm_sc1 : ChMeta (observeTaggedWith H (k0.chsSc 1) .whirSumcheck (encodeSumcheckRound (k0.c0s 1) (k0.c2s 1)))
      3 (y3 0) (digest64Bytes (yS1 0)) := by
    unfold observeTaggedWith; rw [hdS1]; exact observeDigest64_meta_empty hm3 (yS1 0)
  obtain ⟨_, hal4⟩ := chFlushWith_aligned_abs hNoCol hm_sc1
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 4 _ _) hDA4
  have hNoR4 : ¬ whirR4BadAt ctx D (y3 0) (digest64Bytes (yS1 0)) y4 := fun hb =>
    hNoKey _ y4 hDA4 (Or.inl ⟨_, 4, y3 0, digest64Bytes (yS1 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))⟩)
  let α0M := GoldilocksExt5.toModel rd0.roundAlphas[0]!
  let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
  let wt1 := foldFirst α0M wt0
  have hNoHit4 : ¬ xofHit1 (xofWords fun i : Fin 24 => y4 i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 4) ((ctx.rc0.cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)) α1M ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1 ctx) (GoldilocksExt5.toModel (k0.c0s 1)) (GoldilocksExt5.toModel (k0.c2s 1)) α1M :=
    fun hh => hNoR4 ⟨yS1 0, r3, k0.c0s 1, k0.c2s 1, decodeDigest64_digest64Bytes _, hr3Db, hPreS1, hh⟩
  obtain ⟨p4, x4, hsc4, hNoBad4'⟩ := xofHit1_not_elim hNoHit4
  have hα1Eq := (sampleChallengeExt5With_eq_of_aligned_some hal4 hsc4 hsc1_s).1
  have hNoBad4 : ¬ (lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 4) ((ctx.rc0.cert.thrLo + 3) / 4)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel rd0.roundAlphas[1]!) ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1 ctx) (GoldilocksExt5.toModel (k0.c0s 1)) (GoldilocksExt5.toModel (k0.c2s 1))
        (GoldilocksExt5.toModel rd0.roundAlphas[1]!)) := by
    have : (ctx.rc0.cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2 = (ctx.rc0.cert.thrLo + 3) / 4 := by omega
    rw [← this, hα1Eq]; exact hNoBad4'
  let r4 : R4State := ⟨r3, k0.c0s 1, k0.c2s 1, rd0.roundAlphas[1]!⟩
  have hr4Db : dbR4OfSt ctx D (y4 0) = some r4 :=
    dbR4OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hDA4) hr3Db hPreS1 (hα1Eq ▸ hsc4)
  have hr4Cl : r4.claim2 ctx = GoldilocksExt5.toModel (k0.sigmasSc 2) := by
    unfold R4State.claim2; dsimp only [r4]; rw [hr3Cl, hsc1_e, sumcheckEvalDeg2_refines]
  -- Round 5 (step 2)
  obtain ⟨yS2, y5, hDS2, hDA5, hm5'⟩ := k0.hScDb 2
  change D (absorb1Key 5 (k0.chsSc 2).state (yS2 0)) = some y5 at hDA5
  change ChMeta (k0.chsSc (Fin.last 3)) 5 (y5 0) ByteArray.empty at hm5'
  rw [hm4.2.2.2.1] at hDA5
  have hm5 : ChMeta rd0.t1 5 (y5 0) ByteArray.empty := by rwa [← hchScL]
  have hdS2 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k0.c0s 2) (k0.c2s 2)) = yS2 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS2
  have hPreS2 := dbPreimageSc_of_noCol hNoCol hDS2
  have hm_sc2 : ChMeta (observeTaggedWith H (k0.chsSc 2) .whirSumcheck (encodeSumcheckRound (k0.c0s 2) (k0.c2s 2)))
      4 (y4 0) (digest64Bytes (yS2 0)) := by
    unfold observeTaggedWith; rw [hdS2]; exact observeDigest64_meta_empty hm4 (yS2 0)
  obtain ⟨_, hal5⟩ := chFlushWith_aligned_abs hNoCol hm_sc2
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 5 _ _) hDA5
  have hNoR5 : ¬ whirR5BadAt ctx D (y4 0) (digest64Bytes (yS2 0)) y5 := fun hb =>
    hNoKey _ y5 hDA5 (Or.inl ⟨_, 5, y4 0, digest64Bytes (yS2 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))⟩)
  let α1M := GoldilocksExt5.toModel rd0.roundAlphas[1]!
  let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
  let wt2 := foldFirst α1M wt1
  have hNoHit5 : ¬ xofHit1 (xofWords fun i : Fin 24 => y5 i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 8) ((ctx.rc0.cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)) α2M ∨
      scStepBad (m := ctx.m1) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2 ctx) (GoldilocksExt5.toModel (k0.c0s 2)) (GoldilocksExt5.toModel (k0.c2s 2)) α2M :=
    fun hh => hNoR5 ⟨yS2 0, r4, k0.c0s 2, k0.c2s 2, decodeDigest64_digest64Bytes _, hr4Db, hPreS2, hh⟩
  obtain ⟨p5, x5, hsc5, hNoBad5'⟩ := xofHit1_not_elim hNoHit5
  have hα2Eq := (sampleChallengeExt5With_eq_of_aligned_some hal5 hsc5 hsc2_s).1
  have hNoBad5 : ¬ (lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 8) ((ctx.rc0.cert.thrLo + 7) / 8)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel rd0.roundAlphas[2]!) ∨
      scStepBad (m := ctx.m1) L₀
        (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2 ctx) (GoldilocksExt5.toModel (k0.c0s 2)) (GoldilocksExt5.toModel (k0.c2s 2))
        (GoldilocksExt5.toModel rd0.roundAlphas[2]!)) := by
    have : (ctx.rc0.cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3 = (ctx.rc0.cert.thrLo + 7) / 8 := by omega
    rw [← this, hα2Eq]; exact hNoBad5'
  let r5 : R5State := ⟨r4, k0.c0s 2, k0.c2s 2, rd0.roundAlphas[2]!⟩
  have hr5Db : dbR5OfSt ctx D (y5 0) = some r5 :=
    dbR5OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hDA5) hr4Db hPreS2 (hα2Eq ▸ hsc5)
  have hr5Cl : r5.claim3 ctx = GoldilocksExt5.toModel rd0.claim1 := by
    unfold R5State.claim3; dsimp only [r5]
    rw [hr4Cl, ← hsigL, hsc2_e, sumcheckEvalDeg2_refines]
  -- === Round 6: nextRoot + nextOod pts ===
  have hoods1 : readOodSamplesWith H rd0.c2 (rd0.t1.observeDigest64 rd0.nextRoot) 2 =
      some (rd0.c3, rd0.t3, rd0.nextOod) := by rw [← hood2Act]; exact rd0.hoods
  obtain ⟨ho1Sz, chs1_1, _, chs1_2, h110, h120, h12L, _, _, h11st, h12st⟩ :=
    readOodSamplesWith_extract hoods1
  have ho10E : rd0.nextOod[0]! = rd0.nextOod[0]'(by omega) := getElem!_pos rd0.nextOod 0 (by omega)
  have ho11E : rd0.nextOod[1]! = rd0.nextOod[1]'(by omega) := getElem!_pos rd0.nextOod 1 (by omega)
  have hDRoot : D (absorb1Key 6 (y5 0) rd0.nextRoot) = some k0.yRoot := by
    have h := k0.hRootDb; rw [hm5.2.2.2.1] at h; exact h
  have hm_r1 : ChMeta (chs1_1 0) 5 (y5 0) (digest64Bytes rd0.nextRoot) := by
    rw [h110]; exact observeDigest64_meta_empty hm5 rd0.nextRoot
  obtain ⟨hmFl6, hal6⟩ := chFlushWith_aligned_abs hNoCol hm_r1
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 6 _ _) hDRoot
  have hNoR6 : ¬ whirR6BadAt ctx D (digest64Bytes rd0.nextRoot) k0.yRoot := fun hb =>
    hNoKey _ k0.yRoot hDRoot (Or.inl ⟨_, 6, y5 0, digest64Bytes rd0.nextRoot, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))))⟩)
  have hNoHit6 : ¬ xofHit2 (xofWords fun i : Fin 24 => k0.yRoot i.succ)
      (fun z0 => ∃ P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 rd0.nextRoot,
        ∃ P₂ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 rd0.nextRoot, P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False) := fun hh =>
    hNoR6 ⟨rd0.nextRoot, decodeDigest64_digest64Bytes _, hh⟩
  obtain ⟨p6a, z10', p6b, z11', hsc6a, hsc6c, hsc6, hNoOod1Col, _⟩ := xofHit2_not_elim hNoHit6
  have hs10 := h11st 0
  change sampleChallengeExt5With H (chs1_1 0) = some (chs1_1 1, (rd0.nextOod[0]'(by omega)).1) at hs10
  rw [← ho10E] at hs10
  obtain ⟨hz10Eq, hal6b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal6 hsc6a hs10
  have hfl6_1 : chFlushWith H (chs1_1 1) = chs1_1 1 := by
    have hm6a := sampleChallengeExt5With_meta hmFl6 hs10
    unfold chFlushWith; simp [hm6a.2.2.2.2]
  have hs11 := h11st 1
  change sampleChallengeExt5With H (chs1_1 1) = some (chs1_1 (Fin.last 2), (rd0.nextOod[1]'(by omega)).1) at hs11
  rw [← ho11E] at hs11
  have hz11Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl6_1]) hsc6c hs11).1
  have hOod1Uniq : ∀ P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 rd0.nextRoot,
      ∀ P₂ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 rd0.nextRoot,
        P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) =
          P₂.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) → P₁ = P₂ := by
    intro P₁ hP₁ P₂ hP₂ hev; by_contra hne
    exact hNoOod1Col ⟨P₁, hP₁, P₂, hP₂, hne, by rw [← hz10Eq]; exact hev⟩
  let r6 : R6State := ⟨r5, rd0.nextRoot, (rd0.nextOod[0]!).1, (rd0.nextOod[1]!).1⟩
  have hr6Db : dbR6OfSt ctx D (k0.yRoot 0) = some r6 :=
    dbR6OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hDRoot) hr5Db (hz10Eq ▸ hz11Eq ▸ hsc6)
  have hm6_1 : ChMeta (chs1_1 1) 6 (k0.yRoot 0) ByteArray.empty :=
    sampleChallengeExt5With_meta hmFl6 hs10
  have hm6_2 : ChMeta (chs1_2 0) 6 (k0.yRoot 0) ByteArray.empty := by
    rw [h120]; exact sampleChallengeExt5With_meta (by rw [hfl6_1]; exact hm6_1) hs11
  -- === Round 7 & 8: nextOod vals + PoW + queries + shiftRand ===
  have hdO10 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[0]!).2) = k0.yOod0 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) k0.hOod0Db
  have hdO11 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[1]!).2) = k0.yOod1 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) k0.hOod1Db
  have hPreO10 := dbPreimageExt5_of_noCol hNoCol k0.hOod0Db
  have hPreO11 := dbPreimageExt5_of_noCol hNoCol k0.hOod1Db
  have hm_ood1_1 : ChMeta (chs1_2 1) 6 (k0.yRoot 0) (digest64Bytes (k0.yOod0 0)) := by
    have hst0 := (h12st 0).2
    change chs1_2 1 = observeTaggedWith H (chs1_2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[0]'(by omega)).2) at hst0
    rw [← ho10E] at hst0; rw [hst0]; unfold observeTaggedWith; rw [hdO10]
    exact observeDigest64_meta_empty hm6_2 (k0.yOod0 0)
  have hm_ood1_2 : ChMeta rd0.t3 6 (k0.yRoot 0) (digest64PairBytes (k0.yOod0 0) (k0.yOod1 0)) := by
    have hst1 := (h12st 1).2
    change chs1_2 (Fin.last 2) = observeTaggedWith H (chs1_2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[1]'(by omega)).2) at hst1
    rw [← ho11E] at hst1; rw [← h12L, hst1]; unfold observeTaggedWith; rw [hdO11]
    exact observeDigest64_meta_one hm_ood1_1 (k0.yOod1 0)
  obtain ⟨hmFl7, _, _, _⟩ := chFlushWith_meta hm_ood1_2
    (by rw [digest64PairBytes_size]; decide)
    (absorbMsg_digest64Pair_size_le 7 _ _ _) k0.hFlDb
  have hdPowEq : H.hashBytes .whirPow (powMsg k0.nonce.val (k0.yFl 0)) = k0.yPow 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) k0.hPowDb
  have hpowUnp : k0.tPow = chFlushWith H rd0.t3 ∧ k0.dPow = k0.yPow 0 :=
    powDigestWith_unp k0.hPowExt.2.1 hmFl7.2.2.2.1 hdPowEq
  have hm_t4 : ChMeta rd0.t4 7 (k0.yFl 0) (digest64Bytes (k0.yPow 0)) := by
    rw [k0.hPowExt.2.2.2, hpowUnp.1, hpowUnp.2]; exact observeDigest64_meta_empty hmFl7 (k0.yPow 0)
  obtain ⟨_, hal8⟩ := chFlushWith_aligned_pow hNoCol hm_t4 (by decide) k0.hAbsPowDb k0.hPowDb rfl
  have hq0Bound : ctx.rc0.numQueries + 60 ≤ 192 := hctx.qBound 0
  have hq0Le192 : ctx.rc0.numQueries ≤ 192 := by omega
  obtain ⟨halAfterQ, hqSz, hqVal⟩ :=
    sampleQueryIndicesWith_eq_of_aligned_flush hal8 (show 0 < ctx.rc0.numQueries from hctx.qPos 0)
      hq0Le192 rd0.hqs
  let r7 : R7State := ⟨r6, (rd0.nextOod[0]!).2, (rd0.nextOod[1]!).2⟩
  have hAbs7 := dbAbsorbInfo_of_noCol hNoCol k0.hFlDb
  have hr7Db : dbR7OfSt ctx D (k0.yFl 0) = some r7 :=
    dbR7OfSt_eq hAbs7 hr6Db hPreO10 hPreO11
  have hNoPow : ¬ whirPow0BadAt ctx D (k0.yFl 0) k0.yPow := fun hb =>
    hNoKey _ k0.yPow k0.hPowDb (Or.inr ⟨_, k0.nonce.val, k0.yFl 0, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
      ⟨_, hAbs7, Or.inl ⟨rfl, hb⟩⟩⟩)
  have hlogLt : ctx.logLeaves0 < 64 := by
    have := hctx.domEq 0; have := hctx.domLe32 0; change ctx.logLeavesAt 0 < 64; omega
  let wsPow := xofWords fun i : Fin 24 => k0.yPow i.succ
  let qIdx : Fin ctx.rc0.numQueries → Fin (2 ^ ctx.logLeaves0) := fun j =>
    ⟨maskQueryWord ctx.logLeaves0 (wsPow ⟨j.val, by omega⟩), maskQueryWord_lt hlogLt _⟩
  let qPts0 : Fin ctx.rc0.numQueries → Fp5Model := fun j =>
    cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)
  have hqIdxEq : ∀ j : Fin ctx.rc0.numQueries,
      (⟨rd0.queries[j.val]'(by omega), k0.hOpenExt.2.1 j.val (by omega)⟩ : Fin (2 ^ ctx.logLeaves0)) =
        qIdx j := fun j => Fin.ext (hqVal j)
  have hNoPowBody : ¬ ((checkPowDigest ctx.rc0.qpow (k0.yPow 0) = true ∧
      ∀ j : Fin ctx.rc0.numQueries, qIdx j ∈ r8BadQuerySet ctx D r7) ∨
    xofHitAt wsPow ctx.rc0.numQueries fun srM =>
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      shiftBatchBad (dbRound1JohnsonList D ctx.pAct ctx.rc1 rd0.nextRoot)
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2) (r5.claim3 ctx)
        (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) (GoldilocksExt5.toModel (rd0.nextOod[0]!).2)
        (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) (GoldilocksExt5.toModel (rd0.nextOod[1]!).2)
        qPts0 (fun j => w₃ (qPts0 j)) srM) := fun hb =>
    hNoPow ⟨hlogLt, hq0Bound, r7, hr7Db, hb⟩
  have hpowChk0 : checkPowDigest ctx.rc0.qpow (k0.yPow 0) = true := by
    have h1 := k0.hPowExt.2.2.1; rw [hctx.qpowEq 0, hpowUnp.2] at h1; exact h1
  have hNotAllInB : ¬ ∀ j : Fin ctx.rc0.numQueries, qIdx j ∈ r8BadQuerySet ctx D r7 := fun hall =>
    hNoPowBody (Or.inl ⟨hpowChk0, hall⟩)
  have hflT5 : chFlushWith H rd0.t5 = rd0.t5 := by unfold chFlushWith; simp [halAfterQ.1]
  obtain ⟨p8, x8, hsc8, hNoShift'⟩ := xofHitAt_not_elim (fun hh => hNoPowBody (Or.inr hh))
  have hsrEq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hflT5]) hsc8 rd0.hshift).1
  have hNoShift : ¬ shiftBatchBad (dbRound1JohnsonList D ctx.pAct ctx.rc1 rd0.nextRoot)
      (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2) (r5.claim3 ctx)
      (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) (GoldilocksExt5.toModel (rd0.nextOod[0]!).2)
      (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) (GoldilocksExt5.toModel (rd0.nextOod[1]!).2)
      qPts0
      (fun j => foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j))
      (GoldilocksExt5.toModel rd0.shiftRand) := by rw [hsrEq]; exact hNoShift'
  -- Build `dbR8Entry ctx D (k0.yAbsPow 0) = some e1`
  have hR8Eq := dbR8Entry_eq hlogLt hq0Bound (dbAbsorbInfo_of_noCol hNoCol k0.hAbsPowDb) hr7Db
    (dbPowInfo_of_noCol hNoCol k0.hPowDb) (hsrEq ▸ hsc8)
  have hclOutEq : GoldilocksExt5.toModel rd0.claimOut =
      r5.claim3 ctx +
      GoldilocksExt5.toModel rd0.shiftRand * GoldilocksExt5.toModel (rd0.nextOod[0]!).2 +
      (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd0.nextOod[1]!).2 +
      ∑ j : Fin ctx.rc0.numQueries,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
          foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
            (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) := by
    rw [rd0.hclOut, ← hr5Cl]
    have ho1Sum : ∑ i : Fin rd0.nextOod.size,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (1 + i.val) * GoldilocksExt5.toModel rd0.nextOod[i.val].2 =
        GoldilocksExt5.toModel rd0.shiftRand * GoldilocksExt5.toModel (rd0.nextOod[0]!).2 +
        (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd0.nextOod[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr ho1Sz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, ho10E, ho11E]
    have hfqSum : ∑ j : Fin rd0.foldedQueries.size,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (1 + rd0.nextOod.size + j.val) *
          GoldilocksExt5.toModel rd0.foldedQueries[j.val].2 =
        ∑ j : Fin ctx.rc0.numQueries,
          (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
            foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
              (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) := by
      rw [← Equiv.sum_comp (finCongr (rd0.hfqSz.trans hqSz).symm)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have halj := (hfqAlign ⟨j.val, by omega⟩).1
      rw [hqIdxEq j] at halj
      simp only [finCongr_apply, Fin.val_cast, ho1Sz]
      rw [halj]
    rw [ho1Sum, hfqSum]; ring
  have hqPts0Eq : ∀ j : Fin ctx.rc0.numQueries,
      qPts0 j = GoldilocksExt5.toModel (rd0.foldedQueries[j.val]!).1 := fun j => by
    have hptj := (hfqAlign ⟨j.val, by omega⟩).2
    rw [hqIdxEq j] at hptj
    rw [getElem!_pos rd0.foldedQueries j.val (by have := rd0.hfqSz; omega), hptj]
  let e1 : RoundEntryState ctx.m1 :=
    ⟨rd0.nextRoot,
     whirWeightShift (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2)
       (GoldilocksExt5.toModel rd0.shiftRand)
       (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)
       (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) qPts0,
     r5.claim3 ctx +
       GoldilocksExt5.toModel rd0.shiftRand * GoldilocksExt5.toModel (rd0.nextOod[0]!).2 +
       (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd0.nextOod[1]!).2 +
       ∑ j : Fin ctx.rc0.numQueries,
         (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
           foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
             (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j)⟩
  refine ⟨e1, qPts0, hR8Eq, rfl, hclOutEq.symm,
    by dsimp only [e1, wt2, wt1, wt0, α1M, α0M]; rw [hbo0, hbo1]; rfl,
    hqPts0Eq, ho1Sz, rd0.hfqSz.trans hqSz, ?_⟩
  -- === Backward Peel from Round 1 Entry Claim to Round 0 Batched Codeword `(P₀, B₀)` ===
  rintro ⟨P₁, hP₁L1, hR1Cl⟩
  have hP1Deg1 : P₁.degree < (2 ^ ctx.m1 : ℕ) := by
    rw [← hctx.d1Eq]; exact (mem_singleJohnsonList.mp hP₁L1).1
  have hR1_exp : e1.claim =
      whirClaimSum (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2) (polyTable ctx.m1 P₁) +
      GoldilocksExt5.toModel rd0.shiftRand * P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) +
      (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) +
      ∑ j : Fin ctx.rc0.numQueries,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) * P₁.eval (qPts0 j) := by
    rw [hR1Cl]
    exact whirClaimSum_whirWeightShift _ _ _ _ _ hP1Deg1
  have hShiftZero :
      (r5.claim3 ctx - whirClaimSum (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2)
          (polyTable ctx.m1 P₁)) +
        GoldilocksExt5.toModel rd0.shiftRand *
          (GoldilocksExt5.toModel (rd0.nextOod[0]!).2 - P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)) +
        (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 *
          (GoldilocksExt5.toModel (rd0.nextOod[1]!).2 - P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[1]!).1)) +
        ∑ j : Fin ctx.rc0.numQueries,
          (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
            (foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
                (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) - P₁.eval (qPts0 j)) = 0 := by
    have hsub := sub_eq_zero.mpr (hR1_exp)
    dsimp only [e1] at hsub
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linear_combination hsub
  have hP1Match :
      r5.claim3 ctx = whirClaimSum (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2)
        (polyTable ctx.m1 P₁) ∧
      GoldilocksExt5.toModel (rd0.nextOod[0]!).2 = P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) ∧
      ∀ j : Fin ctx.rc0.numQueries,
        foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
          (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) = P₁.eval (qPts0 j) := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne; exact hNoShift ⟨P₁, hP₁L1, Or.inl hne, hShiftZero⟩
    · by_contra hne; exact hNoShift ⟨P₁, hP₁L1, Or.inr (Or.inl hne), hShiftZero⟩
    · intro j; by_contra hne
      exact hNoShift ⟨P₁, hP₁L1, Or.inr (Or.inr (Or.inr ⟨j, hne⟩)), hShiftZero⟩
  let G : Finset (Fin (2 ^ ctx.logLeaves0)) := Finset.univ.filter fun idx =>
    foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
      (cosetRep3 ctx.logDom0 ctx.logLeaves0) (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
    P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)
  have hGcard : ctx.rc0.cert.thrLo ≤ 8 * G.card := by
    by_contra hlt; push Not at hlt
    have hBeqG : r8BadQuerySet ctx D r7 = G :=
      r8BadQuerySet_eq_of_unique hP₁L1 hP1Match.2.1.symm
        (fun P hP hev => hOod1Uniq P hP P₁ hP₁L1 (hev.trans hP1Match.2.1)) hlt
    apply hNotAllInB; intro j; rw [hBeqG]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP1Match.2.2 j⟩
  have hP1Deg : P₁.degree < (ctx.rc0.cert.d / 8 : ℕ) := by
    have hd1 := (mem_singleJohnsonList.mp hP₁L1).1
    have hdEq : ctx.rc0.cert.d / 8 = ctx.rc1.cert.d := by have := hctx.d0Div8; omega
    rwa [hdEq]
  rcases whir_three_fold_reconstruct (hctx.domEq 0) (hctx.domLe32 0) (hctx.κGe3 0)
      (hctx.sub1Ok 0) (hctx.sub2Ok 0) (hctx.sub3Ok 0) w₀ α0M α1M
      (GoldilocksExt5.toModel rd0.roundAlphas[2]!) hP1Deg hGcard
      (fun idx hidx => (Finset.mem_filter.mp hidx).2) with
    hL1 | hL2 | hL3 | ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hFold3⟩
  · exact False.elim (hNoBad3 (Or.inl hL1))
  · exact False.elim (hNoBad4 (Or.inl hL2))
  · exact False.elim (hNoBad5 (Or.inl hL3))
  · have hP₀L0 : P₀ ∈ L₀ := by
      rw [mem_singleJohnsonList]
      refine ⟨hP₀Deg, hB₀Card.trans (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hB₀Sub hx, hB₀Ag x hx⟩)⟩
    have hpt3 : polyTable ctx.m1 P₁ =
        foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
          (foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P₀))) := by
      rw [← hFold3, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly]
    have hCl2 : r4.claim2 ctx = whirClaimSum wt2
        (foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P₀))) := by
      by_contra hne
      refine hNoBad5 (Or.inr ⟨P₀, hP₀L0, hne, ?_⟩)
      rw [← hpt3]; exact hP1Match.1
    have hCl1 : r3.claim1 ctx = whirClaimSum wt1
        (foldFirst α0M (polyTable (ctx.m1 + 3) P₀)) := by
      by_contra hne; exact hNoBad4 (Or.inr ⟨P₀, hP₀L0, hne, hCl2⟩)
    have hCl0 : r2.claim0 ctx = whirClaimSum wt0 (polyTable (ctx.m1 + 3) P₀) := by
      by_contra hne; exact hNoBad3 (Or.inr ⟨P₀, hP₀L0, hne, hCl1⟩)
    have hP₀Deg2 : P₀.degree < (2 ^ ctx.m0 : ℕ) := by rwa [← hctx.d0Eq]
    have hwt0Exp := whirClaimSum_whirWeight0 ctx.evalPt (GoldilocksExt5.toModel combRand)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1) hP₀Deg2
    have hBatchedEq : r1.batchedClaim ctx =
        Multilinear.mleEval (polyTable ctx.m0 P₀) ctx.evalPt := by
      by_contra hne
      refine hNoCombBad ⟨P₀, hP₀L0, Or.inl hne, ?_⟩
      have hsub := sub_eq_zero.mpr (hCl0.trans hwt0Exp)
      dsimp only [R2State.claim0, r2] at hsub
      linear_combination hsub
    exact ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩

/-- **Stage 1 & 2 (`whirInterRound_step` — Shared for Round `1` (`rBase = 8`) AND Round `2` (`rBase = 14`)):**
Aligns 3 sumcheck steps, next-root + OOD uniqueness, PoW + pruned Merkle query opening + shift
batching inside `D`, producing `dbInterNextEntry ctx k entryOf rBase D (kd.yAbsPow 0) = some eOut`
AND a backward-peel theorem turning a Round-`kNext` entry claim into a Round-`k` entry claim! -/
private theorem whirInterRound_step
    {ctx : WhirQromCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {k kNext : Fin 4} {mOut : ℕ} {rBase : UInt64}
    (hkNe0 : k.val ≠ 0)
    (hdNext : (ctx.rcAt kNext).cert.d = 2 ^ mOut)
    (hdDiv8 : (ctx.rcAt k).cert.d = 8 * (ctx.rcAt kNext).cert.d)
    (hrAbs1 : isWhirAbsSqzRound (rBase + 1) = true)
    (hrAbs2 : isWhirAbsSqzRound (rBase + 2) = true)
    (hrAbs3 : isWhirAbsSqzRound (rBase + 3) = true)
    (hrAbs4 : isWhirAbsSqzRound (rBase + 4) = true)
    (hrPow6 : isWhirPowRound (rBase + 6) = true)
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hNoSc1 : ∀ stP d y, D (absorb1Key (rBase + 1) stP d) = some y →
      ¬ whirInterSc1BadAt ctx k entryOf D stP (digest64Bytes d) y)
    (hNoSc2 : ∀ stP d y, D (absorb1Key (rBase + 2) stP d) = some y →
      ¬ whirInterSc2BadAt ctx k entryOf rBase D stP (digest64Bytes d) y)
    (hNoSc3 : ∀ stP d y, D (absorb1Key (rBase + 3) stP d) = some y →
      ¬ whirInterSc3BadAt ctx k entryOf rBase D stP (digest64Bytes d) y)
    (hNoOod : ∀ stP d y, D (absorb1Key (rBase + 4) stP d) = some y →
      ¬ whirInterOodBadAt ctx kNext D (digest64Bytes d) y)
    (hNoPow : ∀ nonce stP y, D (powKey nonce stP) = some y →
      (∃ info, dbAbsorbInfo D stP = some info ∧ info.1 = rBase + 5) →
      ¬ whirInterPowBadAt ctx k kNext entryOf rBase D stP y)
    -- Input Round-`k` entry state + challenger metadata
    {stIn : Digest64} {eIn : RoundEntryState (mOut + 3)}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5} {curRoot : Digest64}
    {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5} {foldStartOut : ℕ}
    (heInDb : entryOf D stIn = some eIn)
    (hmIn : ChMeta chIn rBase stIn ByteArray.empty)
    (heInRoot : eIn.root = curRoot)
    (hclIn : eIn.claim = GoldilocksExt5.toModel claimIn)
    (rd : WhirInterRoundData (whirOracleOfDb D) ctx.pAct k.val curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut)
    (kd : InterRoundKeysInDb D ctx.pAct k.val rBase curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut rd) :
    ∃ (eOut : RoundEntryState mOut) (qPts : Fin (ctx.rcAt k).numQueries → Fp5Model),
      dbInterNextEntry ctx k entryOf rBase D (kd.yAbsPow 0) = some eOut ∧
      eOut.root = rd.nextRoot ∧
      eOut.claim = GoldilocksExt5.toModel rd.claimOut ∧
      eOut.wt = whirWeightShift
        (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[2]!)
          (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[1]!)
            (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[0]!) eIn.wt)))
        (GoldilocksExt5.toModel rd.shiftRand)
        (GoldilocksExt5.toModel (rd.nextOod[0]!).1)
        (GoldilocksExt5.toModel (rd.nextOod[1]!).1) qPts ∧
      (∀ j : Fin (ctx.rcAt k).numQueries,
        qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) ∧
      rd.nextOod.size = 2 ∧
      rd.foldedQueries.size = (ctx.rcAt k).numQueries ∧
      ((∃ PNext ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) eOut.root,
          eOut.claim = whirClaimSum eOut.wt (polyTable mOut PNext)) →
        ∃ PIn ∈ dbRoundJohnsonList D ctx.pAct k.val (ctx.rcAt k) eIn.root,
          eIn.claim = whirClaimSum eIn.wt (polyTable (mOut + 3) PIn)) := by
  subst heInRoot
  let H := whirOracleOfDb D
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hood2Act : ctx.pAct.oodSamples = 2 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.ood2
  have hsaltLe := shapeValid_zkSaltBytes_le_qrom hctx
  have h23 : (2 : ℕ) ^ 3 = 8 := rfl
  -- === 3 sumcheck steps (`rBase + 1, +2, +3`) ===
  obtain ⟨_, hchSc0, hchScL, hsig0, hsigL⟩ := kd.hSc0
  obtain ⟨_, _, _, hsc0_s, hsc0_e⟩ := kd.hScStep 0
  obtain ⟨_, _, _, hsc1_s, hsc1_e⟩ := kd.hScStep 1
  obtain ⟨_, _, _, hsc2_s, hsc2_e⟩ := kd.hScStep 2
  change sampleChallengeExt5With H
    (observeTaggedWith H (kd.chsSc 0) .whirSumcheck (encodeSumcheckRound (kd.c0s 0) (kd.c2s 0))) =
    some (kd.chsSc 1, rd.roundAlphas[0]!) at hsc0_s
  change kd.sigmasSc 1 = sumcheckEvalDeg2 (kd.c0s 0)
    (sumcheckRecoverC1 (kd.sigmasSc 0) (kd.c0s 0) (kd.c2s 0)) (kd.c2s 0) rd.roundAlphas[0]! at hsc0_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (kd.chsSc 1) .whirSumcheck (encodeSumcheckRound (kd.c0s 1) (kd.c2s 1))) =
    some (kd.chsSc 2, rd.roundAlphas[1]!) at hsc1_s
  change kd.sigmasSc 2 = sumcheckEvalDeg2 (kd.c0s 1)
    (sumcheckRecoverC1 (kd.sigmasSc 1) (kd.c0s 1) (kd.c2s 1)) (kd.c2s 1) rd.roundAlphas[1]! at hsc1_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (kd.chsSc 2) .whirSumcheck (encodeSumcheckRound (kd.c0s 2) (kd.c2s 2))) =
    some (kd.chsSc (Fin.last 3), rd.roundAlphas[2]!) at hsc2_s
  change kd.sigmasSc (Fin.last 3) = sumcheckEvalDeg2 (kd.c0s 2)
    (sumcheckRecoverC1 (kd.sigmasSc 2) (kd.c0s 2) (kd.c2s 2)) (kd.c2s 2) rd.roundAlphas[2]! at hsc2_e
  rw [hchSc0] at hsc0_s; rw [hsig0] at hsc0_e
  let w₀ := dbExtractRoundWord D ctx.pAct k.val eIn.root
  let L₀ := dbRoundJohnsonList D ctx.pAct k.val (ctx.rcAt k) eIn.root
  -- Step 1 (`rBase + 1`)
  obtain ⟨yS0, yA1, hDS0, hDA1, hm1⟩ := kd.hScDb 0
  have hr1E : rBase + (0 + 1 : ℕ).toUInt64 = rBase + 1 := rfl
  change D (absorb1Key (rBase + (0 + 1 : ℕ).toUInt64) (kd.chsSc 0).state (yS0 0)) = some yA1 at hDA1
  change ChMeta (kd.chsSc 1) (rBase + (0 + 1 : ℕ).toUInt64) (yA1 0) ByteArray.empty at hm1
  rw [hr1E, hchSc0, hmIn.2.2.2.1] at hDA1
  rw [hr1E] at hm1
  have hdS0 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kd.c0s 0) (kd.c2s 0)) = yS0 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS0
  have hPreS0 := dbPreimageSc_of_noCol hNoCol hDS0
  have hm_sc0 : ChMeta (observeTaggedWith H chIn .whirSumcheck (encodeSumcheckRound (kd.c0s 0) (kd.c2s 0)))
      rBase stIn (digest64Bytes (yS0 0)) := by
    unfold observeTaggedWith; rw [hdS0]; exact observeDigest64_meta_empty hmIn (yS0 0)
  obtain ⟨_, hal1⟩ := chFlushWith_aligned_abs hNoCol hm_sc0
    (by rw [digest64Bytes_size]; decide) hrAbs1 (absorbMsg_digest64_size_le (rBase + 1) _ _) hDA1
  have hNoHit1 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA1 i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))) α0M ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) eIn.wt
        eIn.claim (GoldilocksExt5.toModel (kd.c0s 0)) (GoldilocksExt5.toModel (kd.c2s 0)) α0M :=
    fun hh => hNoSc1 stIn (yS0 0) yA1 hDA1
      ⟨yS0 0, eIn, kd.c0s 0, kd.c2s 0, decodeDigest64_digest64Bytes _, heInDb, hPreS0, hh⟩
  obtain ⟨p1, x1, hsc1, hNoBad1'⟩ := xofHit1_not_elim hNoHit1
  have hα0Eq := (sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1 hsc0_s).1
  have hNoBad1 : ¬ (lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 1) / 2)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rd.roundAlphas[0]!) ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) eIn.wt
        eIn.claim (GoldilocksExt5.toModel (kd.c0s 0)) (GoldilocksExt5.toModel (kd.c2s 0))
        (GoldilocksExt5.toModel rd.roundAlphas[0]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1 = ((ctx.rcAt k).cert.thrLo + 1) / 2 := by omega
    rw [← this, hα0Eq]; exact hNoBad1'
  let s1 : InterSc1State mOut := ⟨eIn, kd.c0s 0, kd.c2s 0, rd.roundAlphas[0]!⟩
  have hs1Db : dbInterSc1 entryOf rBase D (yA1 0) = some s1 :=
    dbInterSc1_eq (dbAbsorbInfo_of_noCol hNoCol hDA1) heInDb hPreS0 (hα0Eq ▸ hsc1)
  have hs1Cl : s1.claim1 = GoldilocksExt5.toModel (kd.sigmasSc 1) := by
    unfold InterSc1State.claim1; dsimp only [s1]; rw [hclIn, hsc0_e, sumcheckEvalDeg2_refines]
  -- Step 2 (`rBase + 2`)
  obtain ⟨yS1, yA2, hDS1, hDA2, hm2⟩ := kd.hScDb 1
  have hr2E : rBase + (1 + 1 : ℕ).toUInt64 = rBase + 2 := rfl
  have hr12 : (rBase + 1) + 1 = rBase + 2 := by rw [add_assoc]; rfl
  change D (absorb1Key (rBase + (1 + 1 : ℕ).toUInt64) (kd.chsSc 1).state (yS1 0)) = some yA2 at hDA2
  change ChMeta (kd.chsSc 2) (rBase + (1 + 1 : ℕ).toUInt64) (yA2 0) ByteArray.empty at hm2
  rw [hr2E, hm1.2.2.2.1] at hDA2; rw [hr2E] at hm2
  have hdS1 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kd.c0s 1) (kd.c2s 1)) = yS1 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS1
  have hPreS1 := dbPreimageSc_of_noCol hNoCol hDS1
  have hm_sc1 : ChMeta (observeTaggedWith H (kd.chsSc 1) .whirSumcheck (encodeSumcheckRound (kd.c0s 1) (kd.c2s 1)))
      (rBase + 1) (yA1 0) (digest64Bytes (yS1 0)) := by
    unfold observeTaggedWith; rw [hdS1]; exact observeDigest64_meta_empty hm1 (yS1 0)
  obtain ⟨_, hal2⟩ := chFlushWith_aligned_abs hNoCol hm_sc1
    (by rw [digest64Bytes_size]; decide) (hr12.symm ▸ hrAbs2)
    (absorbMsg_digest64_size_le ((rBase + 1) + 1) _ _) (by rw [hr12]; exact hDA2)
  let α0M := GoldilocksExt5.toModel rd.roundAlphas[0]!
  let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
  have hNoHit2 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA2 i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))) α1M ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (kd.c0s 1)) (GoldilocksExt5.toModel (kd.c2s 1)) α1M :=
    fun hh => hNoSc2 (yA1 0) (yS1 0) yA2 hDA2
      ⟨yS1 0, s1, kd.c0s 1, kd.c2s 1, decodeDigest64_digest64Bytes _, hs1Db, hPreS1, hh⟩
  obtain ⟨p2, x2, hsc2, hNoBad2'⟩ := xofHit1_not_elim hNoHit2
  have hα1Eq := (sampleChallengeExt5With_eq_of_aligned_some hal2 hsc2 hsc1_s).1
  have hNoBad2 : ¬ (lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 3) / 4)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rd.roundAlphas[1]!) ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (kd.c0s 1)) (GoldilocksExt5.toModel (kd.c2s 1))
        (GoldilocksExt5.toModel rd.roundAlphas[1]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2 = ((ctx.rcAt k).cert.thrLo + 3) / 4 := by omega
    rw [← this, hα1Eq]; exact hNoBad2'
  let s2 : InterSc2State mOut := ⟨s1, kd.c0s 1, kd.c2s 1, rd.roundAlphas[1]!⟩
  have hs2Db : dbInterSc2 entryOf rBase D (yA2 0) = some s2 :=
    dbInterSc2_eq (dbAbsorbInfo_of_noCol hNoCol hDA2) hs1Db hPreS1 (hα1Eq ▸ hsc2)
  have hs2Cl : s2.claim2 = GoldilocksExt5.toModel (kd.sigmasSc 2) := by
    unfold InterSc2State.claim2; dsimp only [s2]; rw [hs1Cl, hsc1_e, sumcheckEvalDeg2_refines]
  -- Step 3 (`rBase + 3`)
  obtain ⟨yS2, yA3, hDS2, hDA3, hm3'⟩ := kd.hScDb 2
  have hr3E : rBase + (2 + 1 : ℕ).toUInt64 = rBase + 3 := rfl
  have hr23 : (rBase + 2) + 1 = rBase + 3 := by rw [add_assoc]; rfl
  change D (absorb1Key (rBase + (2 + 1 : ℕ).toUInt64) (kd.chsSc 2).state (yS2 0)) = some yA3 at hDA3
  change ChMeta (kd.chsSc (Fin.last 3)) (rBase + (2 + 1 : ℕ).toUInt64) (yA3 0) ByteArray.empty at hm3'
  rw [hr3E, hm2.2.2.2.1] at hDA3; rw [hr3E] at hm3'
  have hm3 : ChMeta rd.t1 (rBase + 3) (yA3 0) ByteArray.empty := by rwa [← hchScL]
  have hdS2 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kd.c0s 2) (kd.c2s 2)) = yS2 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS2
  have hPreS2 := dbPreimageSc_of_noCol hNoCol hDS2
  have hm_sc2 : ChMeta (observeTaggedWith H (kd.chsSc 2) .whirSumcheck (encodeSumcheckRound (kd.c0s 2) (kd.c2s 2)))
      (rBase + 2) (yA2 0) (digest64Bytes (yS2 0)) := by
    unfold observeTaggedWith; rw [hdS2]; exact observeDigest64_meta_empty hm2 (yS2 0)
  obtain ⟨_, hal3⟩ := chFlushWith_aligned_abs hNoCol hm_sc2
    (by rw [digest64Bytes_size]; decide) (hr23.symm ▸ hrAbs3)
    (absorbMsg_digest64_size_le ((rBase + 2) + 1) _ _) (by rw [hr23]; exact hDA3)
  let α1M := GoldilocksExt5.toModel rd.roundAlphas[1]!
  let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
  have hNoHit3 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA3 i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))) α2M ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (kd.c0s 2)) (GoldilocksExt5.toModel (kd.c2s 2)) α2M :=
    fun hh => hNoSc3 (yA2 0) (yS2 0) yA3 hDA3
      ⟨yS2 0, s2, kd.c0s 2, kd.c2s 2, decodeDigest64_digest64Bytes _, hs2Db, hPreS2, hh⟩
  obtain ⟨p3, x3, hsc3, hNoBad3'⟩ := xofHit1_not_elim hNoHit3
  have hα2Eq := (sampleChallengeExt5With_eq_of_aligned_some hal3 hsc3 hsc2_s).1
  have hNoBad3 : ¬ (lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 7) / 8)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rd.roundAlphas[2]!) ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (kd.c0s 2)) (GoldilocksExt5.toModel (kd.c2s 2))
        (GoldilocksExt5.toModel rd.roundAlphas[2]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3 = ((ctx.rcAt k).cert.thrLo + 7) / 8 := by omega
    rw [← this, hα2Eq]; exact hNoBad3'
  let s3 : InterSc3State mOut := ⟨s2, kd.c0s 2, kd.c2s 2, rd.roundAlphas[2]!⟩
  have hs3Db : dbInterSc3 entryOf rBase D (yA3 0) = some s3 :=
    dbInterSc3_eq (dbAbsorbInfo_of_noCol hNoCol hDA3) hs2Db hPreS2 (hα2Eq ▸ hsc3)
  have hs3Cl : s3.claim3 = GoldilocksExt5.toModel rd.claim1 := by
    unfold InterSc3State.claim3; dsimp only [s3]
    rw [hs2Cl, ← hsigL, hsc2_e, sumcheckEvalDeg2_refines]
  -- === Step 4 (`rBase + 4`): nextRoot + nextOod pts ===
  have hoodsN : readOodSamplesWith H rd.c2 (rd.t1.observeDigest64 rd.nextRoot) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by rw [← hood2Act]; exact rd.hoods
  obtain ⟨hoSz, chs1, _, chs2, h10, h20, h2L, _, _, h1st, h2st⟩ := readOodSamplesWith_extract hoodsN
  have ho0E : rd.nextOod[0]! = rd.nextOod[0]'(by omega) := getElem!_pos rd.nextOod 0 (by omega)
  have ho1E : rd.nextOod[1]! = rd.nextOod[1]'(by omega) := getElem!_pos rd.nextOod 1 (by omega)
  have hr34 : (rBase + 3) + 1 = rBase + 4 := by rw [add_assoc]; rfl
  have hDRoot : D (absorb1Key (rBase + 4) (yA3 0) rd.nextRoot) = some kd.yRoot := by
    have h := kd.hRootDb; rw [hm3.2.2.2.1] at h; exact h
  have hm_nr : ChMeta (chs1 0) (rBase + 3) (yA3 0) (digest64Bytes rd.nextRoot) := by
    rw [h10]; exact observeDigest64_meta_empty hm3 rd.nextRoot
  obtain ⟨hmFl4, hal4⟩ := chFlushWith_aligned_abs hNoCol hm_nr
    (by rw [digest64Bytes_size]; decide) (hr34.symm ▸ hrAbs4)
    (absorbMsg_digest64_size_le ((rBase + 3) + 1) _ _) (by rw [hr34]; exact hDRoot)
  have hNoHit4 : ¬ xofHit2 (xofWords fun i : Fin 24 => kd.yRoot i.succ)
      (fun z0 => ∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) rd.nextRoot,
        ∃ P₂ ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) rd.nextRoot,
          P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False) := fun hh =>
    hNoOod (yA3 0) rd.nextRoot kd.yRoot hDRoot ⟨rd.nextRoot, decodeDigest64_digest64Bytes _, hh⟩
  obtain ⟨p4a, z0', p4b, z1', hsc4a, hsc4c, hsc4, hNoOodCol, _⟩ := xofHit2_not_elim hNoHit4
  have hs0 := h1st 0
  change sampleChallengeExt5With H (chs1 0) = some (chs1 1, (rd.nextOod[0]'(by omega)).1) at hs0
  rw [← ho0E] at hs0
  obtain ⟨hz0Eq, hal4b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal4 hsc4a hs0
  have hfl4_1 : chFlushWith H (chs1 1) = chs1 1 := by
    have hm4a := sampleChallengeExt5With_meta hmFl4 hs0
    unfold chFlushWith; simp [hm4a.2.2.2.2]
  have hs1 := h1st 1
  change sampleChallengeExt5With H (chs1 1) = some (chs1 (Fin.last 2), (rd.nextOod[1]'(by omega)).1) at hs1
  rw [← ho1E] at hs1
  have hz1Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl4_1]) hsc4c hs1).1
  have hOodUniq : ∀ P₁ ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) rd.nextRoot,
      ∀ P₂ ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) rd.nextRoot,
        P₁.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) =
          P₂.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) → P₁ = P₂ := by
    intro P₁ hP₁ P₂ hP₂ hev; by_contra hne
    exact hNoOodCol ⟨P₁, hP₁, P₂, hP₂, hne, by rw [← hz0Eq]; exact hev⟩
  let s4 : InterOodPtState mOut := ⟨s3, rd.nextRoot, (rd.nextOod[0]!).1, (rd.nextOod[1]!).1⟩
  have hs4Db : dbInterOodPt entryOf rBase D (kd.yRoot 0) = some s4 :=
    dbInterOodPt_eq (dbAbsorbInfo_of_noCol hNoCol hDRoot) hs3Db (hz0Eq ▸ hz1Eq ▸ hsc4)
  have hm4_1 : ChMeta (chs1 1) (rBase + 4) (kd.yRoot 0) ByteArray.empty := by
    rw [← hr34]; exact sampleChallengeExt5With_meta hmFl4 hs0
  have hm4_2 : ChMeta (chs2 0) (rBase + 4) (kd.yRoot 0) ByteArray.empty := by
    rw [h20]; exact sampleChallengeExt5With_meta (by rw [hfl4_1]; exact hm4_1) hs1
  -- === Step 5 & 6 (`rBase + 5, +6`): nextOod vals + PoW + queries + Merkle + shiftRand ===
  have hdO0 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[0]!).2) = kd.yOod0 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) kd.hOod0Db
  have hdO1 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[1]!).2) = kd.yOod1 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) kd.hOod1Db
  have hPreO0 := dbPreimageExt5_of_noCol hNoCol kd.hOod0Db
  have hPreO1 := dbPreimageExt5_of_noCol hNoCol kd.hOod1Db
  have hm_ood1 : ChMeta (chs2 1) (rBase + 4) (kd.yRoot 0) (digest64Bytes (kd.yOod0 0)) := by
    have hst0 := (h2st 0).2
    change chs2 1 = observeTaggedWith H (chs2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[0]'(by omega)).2) at hst0
    rw [← ho0E] at hst0; rw [hst0]; unfold observeTaggedWith; rw [hdO0]
    exact observeDigest64_meta_empty hm4_2 (kd.yOod0 0)
  have hm_ood2 : ChMeta rd.t3 (rBase + 4) (kd.yRoot 0) (digest64PairBytes (kd.yOod0 0) (kd.yOod1 0)) := by
    have hst1 := (h2st 1).2
    change chs2 (Fin.last 2) = observeTaggedWith H (chs2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[1]'(by omega)).2) at hst1
    rw [← ho1E] at hst1; rw [← h2L, hst1]; unfold observeTaggedWith; rw [hdO1]
    exact observeDigest64_meta_one hm_ood1 (kd.yOod1 0)
  have hr45 : (rBase + 4) + 1 = rBase + 5 := by rw [add_assoc]; rfl
  have hr56 : (rBase + 5) + 1 = rBase + 6 := by rw [add_assoc]; rfl
  obtain ⟨hmFl5, _, _, _⟩ := chFlushWith_meta hm_ood2
    (by rw [digest64PairBytes_size]; decide)
    (absorbMsg_digest64Pair_size_le ((rBase + 4) + 1) _ _ _) (by rw [hr45]; exact kd.hFlDb)
  have hdPowEq : H.hashBytes .whirPow (powMsg kd.nonce.val (kd.yFl 0)) = kd.yPow 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) kd.hPowDb
  have hpowUnp : kd.tPow = chFlushWith H rd.t3 ∧ kd.dPow = kd.yPow 0 :=
    powDigestWith_unp kd.hPowExt.2.1 hmFl5.2.2.2.1 hdPowEq
  have hm_t4 : ChMeta rd.t4 (rBase + 5) (kd.yFl 0) (digest64Bytes (kd.yPow 0)) := by
    rw [kd.hPowExt.2.2.2, hpowUnp.1, hpowUnp.2, ← hr45]
    exact observeDigest64_meta_empty hmFl5 (kd.yPow 0)
  obtain ⟨_, hal6⟩ := chFlushWith_aligned_pow hNoCol hm_t4 (hr56.symm ▸ hrPow6)
    (by rw [hr56]; exact kd.hAbsPowDb) kd.hPowDb rfl
  have hqBound := hctx.qBound k
  have hqLe192 : (ctx.rcAt k).numQueries ≤ 192 := by omega
  obtain ⟨halAfterQ, hqSz, hqVal⟩ :=
    sampleQueryIndicesWith_eq_of_aligned_flush hal6 (hctx.qPos k) hqLe192 rd.hqs
  let s5 : InterOodValState mOut := ⟨s4, (rd.nextOod[0]!).2, (rd.nextOod[1]!).2⟩
  have hAbs5 := dbAbsorbInfo_of_noCol hNoCol kd.hFlDb
  have hs5Db : dbInterOodVal entryOf rBase D (kd.yFl 0) = some s5 :=
    dbInterOodVal_eq hAbs5 hs4Db hPreO0 hPreO1
  have hNoPowK : ¬ whirInterPowBadAt ctx k kNext entryOf rBase D (kd.yFl 0) kd.yPow :=
    hNoPow kd.nonce.val (kd.yFl 0) kd.yPow kd.hPowDb ⟨_, hAbs5, rfl⟩
  have hlogLt : ctx.logLeavesAt k < 64 := by
    have := hctx.domEq k; have := hctx.domLe32 k; omega
  let wsPow := xofWords fun i : Fin 24 => kd.yPow i.succ
  let qIdx : Fin (ctx.rcAt k).numQueries → Fin (2 ^ ctx.logLeavesAt k) := fun j =>
    ⟨maskQueryWord (ctx.logLeavesAt k) (wsPow ⟨j.val, by omega⟩), maskQueryWord_lt hlogLt _⟩
  let qPts : Fin (ctx.rcAt k).numQueries → Fp5Model := fun j =>
    cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) (qIdx j)
  have hqIdxEq : ∀ j : Fin (ctx.rcAt k).numQueries,
      (⟨rd.queries[j.val]'(by omega), kd.hOpenExt.2.1 j.val (by omega)⟩ : Fin (2 ^ ctx.logLeavesAt k)) =
        qIdx j := fun j => Fin.ext (hqVal j)
  have hNoPowBody : ¬ ((checkPowDigest (ctx.rcAt k).qpow (kd.yPow 0) = true ∧
      ∀ j : Fin (ctx.rcAt k).numQueries, qIdx j ∈ interBadQuerySet ctx k kNext D s5) ∨
    xofHitAt wsPow (ctx.rcAt k).numQueries fun srM =>
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      shiftBatchBad (dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) rd.nextRoot)
        s3.wt3 s3.claim3
        (GoldilocksExt5.toModel (rd.nextOod[0]!).1) (GoldilocksExt5.toModel (rd.nextOod[0]!).2)
        (GoldilocksExt5.toModel (rd.nextOod[1]!).1) (GoldilocksExt5.toModel (rd.nextOod[1]!).2)
        qPts (fun j => w₃ (qPts j)) srM) := fun hb =>
    hNoPowK ⟨hlogLt, hqBound, s5, hs5Db, hb⟩
  have hpowChk : checkPowDigest (ctx.rcAt k).qpow (kd.yPow 0) = true := by
    have h1 := kd.hPowExt.2.2.1; rw [hctx.qpowEq k, hpowUnp.2] at h1; exact h1
  have hNotAllInB : ¬ ∀ j : Fin (ctx.rcAt k).numQueries, qIdx j ∈ interBadQuerySet ctx k kNext D s5 :=
    fun hall => hNoPowBody (Or.inl ⟨hpowChk, hall⟩)
  have hflT5 : chFlushWith H rd.t5 = rd.t5 := by unfold chFlushWith; simp [halAfterQ.1]
  obtain ⟨p6, x6, hsc6, hNoShift'⟩ := xofHitAt_not_elim (fun hh => hNoPowBody (Or.inr hh))
  have hsrEq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hflT5]) hsc6 rd.hshift).1
  have hNoShift : ¬ shiftBatchBad (dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) rd.nextRoot)
      s3.wt3 s3.claim3
      (GoldilocksExt5.toModel (rd.nextOod[0]!).1) (GoldilocksExt5.toModel (rd.nextOod[0]!).2)
      (GoldilocksExt5.toModel (rd.nextOod[1]!).1) (GoldilocksExt5.toModel (rd.nextOod[1]!).2)
      qPts
      (fun j => foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j))
      (GoldilocksExt5.toModel rd.shiftRand) := by rw [hsrEq]; exact hNoShift'
  -- === Align opened Round-`k` folded queries with `w₃` on `dbExtractRoundWord D ctx.pAct k.val eIn.root` ===
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hfqAlign : ∀ i : Fin rd.queries.size,
      let idx : Fin (2 ^ ctx.logLeavesAt k) := ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      GoldilocksExt5.toModel (rd.foldedQueries[i.val]'(by have := rd.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) ∧
      GoldilocksExt5.toModel (rd.foldedQueries[i.val]'(by have := rd.hfqSz; omega)).1 =
        cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx := by
    intro i
    obtain ⟨vals, xLeaf, foldedPtBase, foldedVal, hdec0, hxLeaf, hfold, hfqEq⟩ :=
      rd.hfqProps i.val i.isLt
    have hkBeq : (k.val == 0) = false := beq_false_of_ne hkNe0
    rw [hkBeq, ite_eq_right Bool.false_ne_true, hk3Act, h23] at hdec0
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := kd.hOpenExt.2.2.1 i.val i.isLt
    rw [hkBeq, ite_eq_right Bool.false_ne_true, hk3Act, h23] at hpSz
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz]; unfold whirMaxHashBytes; omega
    have hqiSome : rd.queries[i.val]? = some rd.queries[i.val] := Array.getElem?_eq_getElem i.isLt
    obtain ⟨hRecLf, hRecNd⟩ := kd.hMkDb i.val rd.queries[i.val] lf hlfSz hqiSome hor
    have hleafDb : dbExtractMerkleLeaf D ctx.pAct.mode.leafDomain eIn.root
        (ctx.pAct.roundLeaves k.val) rd.queries[i.val] = some (rd.payloads[i.val]! ++ salt) := by
      rw [← hlfEq]
      exact dbExtractMerkleLeaf_of_prunedOpening hNoCol hLeafDomNe kd.hOpenExt.2.2.2
        hqiSome hor hlfSz hRecLf hRecNd
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel vals[u.val]! =
          w₀ (cosetDom0Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
            ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩ u) := fun u =>
      (dbExtractRoundWord_at_leaf (hctx.domEq k) (hctx.domLe32 k)
        ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩ u hleafDb hpSz hsSz hdec0).symm
    have hxBase : xLeaf = cosetLeafBasePt (ctx.logDomAt k) (ctx.logLeavesAt k) rd.queries[i.val] := by
      have h1 := cosetLeafPoint_eq_some (by have := hctx.domEq k; omega) (hctx.domLe32 k)
        (show rd.queries[i.val] < 2 ^ ctx.logLeavesAt k from kd.hOpenExt.2.1 i.val i.isLt)
      rw [getElem!_pos rd.queries i.val i.isLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rd.roundAlphas = #[rd.roundAlphas[0]!, rd.roundAlphas[1]!, rd.roundAlphas[2]!] := by
      apply Array.ext
      · simp [kd.hScLen]
      · intro j hj1 hj2
        have hlt3 : j < 3 := by simp at hj2; exact hj2
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rd.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rd.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rd.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf vals
        (cosetLeafBasePt (ctx.logDomAt k) (ctx.logLeavesAt k) rd.queries[i.val])
        #[rd.roundAlphas[0]!, rd.roundAlphas[1]!, rd.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (hctx.domEq k) (hctx.domLe32 k)
      ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩ w₀ hvalsAg hfold3
    rw [hfqEq]
    exact ⟨hfAlign.1, by rw [goldilocksExt5_toModel_embed]; exact hfAlign.2⟩
  -- === Build `dbInterNextEntry = some eOut` ===
  have hNextEq := dbInterNextEntry_eq (ctx := ctx) (k := k) (entryOf := entryOf) (rBase := rBase)
    hlogLt hqBound (dbAbsorbInfo_of_noCol hNoCol kd.hAbsPowDb) hs5Db
    (dbPowInfo_of_noCol hNoCol kd.hPowDb) (hsrEq ▸ hsc6)
  have hclOutEq : GoldilocksExt5.toModel rd.claimOut =
      s3.claim3 +
      GoldilocksExt5.toModel rd.shiftRand * GoldilocksExt5.toModel (rd.nextOod[0]!).2 +
      (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd.nextOod[1]!).2 +
      ∑ j : Fin (ctx.rcAt k).numQueries,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
          foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
            (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) := by
    rw [rd.hclOut, ← hs3Cl]
    have hoSum : ∑ i : Fin rd.nextOod.size,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (1 + i.val) * GoldilocksExt5.toModel rd.nextOod[i.val].2 =
        GoldilocksExt5.toModel rd.shiftRand * GoldilocksExt5.toModel (rd.nextOod[0]!).2 +
        (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd.nextOod[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr hoSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, ho0E, ho1E]
    have hfqSum : ∑ j : Fin rd.foldedQueries.size,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (1 + rd.nextOod.size + j.val) *
          GoldilocksExt5.toModel rd.foldedQueries[j.val].2 =
        ∑ j : Fin (ctx.rcAt k).numQueries,
          (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
            foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
              (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) := by
      rw [← Equiv.sum_comp (finCongr (rd.hfqSz.trans hqSz).symm)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have halj := (hfqAlign ⟨j.val, by omega⟩).1
      rw [hqIdxEq j] at halj
      simp only [finCongr_apply, Fin.val_cast, hoSz]
      rw [halj]
    rw [hoSum, hfqSum]; ring
  have hqPtsEq : ∀ j : Fin (ctx.rcAt k).numQueries,
      qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1 := fun j => by
    have hptj := (hfqAlign ⟨j.val, by omega⟩).2
    rw [hqIdxEq j] at hptj
    rw [getElem!_pos rd.foldedQueries j.val (by have := rd.hfqSz; omega), hptj]
  let eOut : RoundEntryState mOut :=
    ⟨rd.nextRoot,
     whirWeightShift s3.wt3 (GoldilocksExt5.toModel rd.shiftRand)
       (GoldilocksExt5.toModel (rd.nextOod[0]!).1) (GoldilocksExt5.toModel (rd.nextOod[1]!).1) qPts,
     s3.claim3 +
       GoldilocksExt5.toModel rd.shiftRand * GoldilocksExt5.toModel (rd.nextOod[0]!).2 +
       (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd.nextOod[1]!).2 +
       ∑ j : Fin (ctx.rcAt k).numQueries,
         (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
           foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
             (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j)⟩
  refine ⟨eOut, qPts, hNextEq, rfl, hclOutEq.symm, rfl, hqPtsEq, hoSz, rd.hfqSz.trans hqSz, ?_⟩
  -- === Backward Peel: Round `kNext` entry claim → Round `k` entry claim ===
  rintro ⟨PNext, hPL, hNextCl⟩
  have hPNDeg2 : PNext.degree < (2 ^ mOut : ℕ) := by
    rw [← hdNext]; exact (mem_singleJohnsonList.mp hPL).1
  have hExp : eOut.claim =
      whirClaimSum s3.wt3 (polyTable mOut PNext) +
      GoldilocksExt5.toModel rd.shiftRand * PNext.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) +
      (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * PNext.eval (GoldilocksExt5.toModel (rd.nextOod[1]!).1) +
      ∑ j : Fin (ctx.rcAt k).numQueries,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) * PNext.eval (qPts j) := by
    rw [hNextCl]; exact whirClaimSum_whirWeightShift _ _ _ _ _ hPNDeg2
  have hShiftZero :
      (s3.claim3 - whirClaimSum s3.wt3 (polyTable mOut PNext)) +
        GoldilocksExt5.toModel rd.shiftRand *
          (GoldilocksExt5.toModel (rd.nextOod[0]!).2 - PNext.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1)) +
        (GoldilocksExt5.toModel rd.shiftRand) ^ 2 *
          (GoldilocksExt5.toModel (rd.nextOod[1]!).2 - PNext.eval (GoldilocksExt5.toModel (rd.nextOod[1]!).1)) +
        ∑ j : Fin (ctx.rcAt k).numQueries,
          (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
            (foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
                (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) - PNext.eval (qPts j)) = 0 := by
    have hsub := sub_eq_zero.mpr hExp
    dsimp only [eOut] at hsub
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linear_combination hsub
  have hPMatch :
      s3.claim3 = whirClaimSum s3.wt3 (polyTable mOut PNext) ∧
      GoldilocksExt5.toModel (rd.nextOod[0]!).2 = PNext.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) ∧
      ∀ j : Fin (ctx.rcAt k).numQueries,
        foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
          (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) = PNext.eval (qPts j) := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne; exact hNoShift ⟨PNext, hPL, Or.inl hne, hShiftZero⟩
    · by_contra hne; exact hNoShift ⟨PNext, hPL, Or.inr (Or.inl hne), hShiftZero⟩
    · intro j; by_contra hne; exact hNoShift ⟨PNext, hPL, Or.inr (Or.inr (Or.inr ⟨j, hne⟩)), hShiftZero⟩
  let G : Finset (Fin (2 ^ ctx.logLeavesAt k)) := Finset.univ.filter fun idx =>
    foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
      (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
    PNext.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx)
  have hGcard : (ctx.rcAt k).cert.thrLo ≤ 8 * G.card := by
    by_contra hlt; push Not at hlt
    have hBeqG : interBadQuerySet ctx k kNext D s5 = G :=
      interBadQuerySet_eq_of_unique hPL hPMatch.2.1.symm
        (fun P hP hev => hOodUniq P hP PNext hPL (hev.trans hPMatch.2.1)) hlt
    apply hNotAllInB; intro j; rw [hBeqG]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPMatch.2.2 j⟩
  have hPNDeg8 : PNext.degree < ((ctx.rcAt k).cert.d / 8 : ℕ) := by
    have hd1 := (mem_singleJohnsonList.mp hPL).1
    have hdEq : (ctx.rcAt k).cert.d / 8 = (ctx.rcAt kNext).cert.d := by omega
    rwa [hdEq]
  rcases whir_three_fold_reconstruct (hctx.domEq k) (hctx.domLe32 k) (hctx.κGe3 k)
      (hctx.sub1Ok k) (hctx.sub2Ok k) (hctx.sub3Ok k) w₀ α0M α1M
      (GoldilocksExt5.toModel rd.roundAlphas[2]!) hPNDeg8 hGcard
      (fun idx hidx => (Finset.mem_filter.mp hidx).2) with
    hL1 | hL2 | hL3 | ⟨PIn, BIn, hPDeg, hBSub, hBCard, hBAg, hFold3⟩
  · exact False.elim (hNoBad1 (Or.inl hL1))
  · exact False.elim (hNoBad2 (Or.inl hL2))
  · exact False.elim (hNoBad3 (Or.inl hL3))
  · have hPInL : PIn ∈ L₀ := by
      dsimp only [L₀, dbRoundJohnsonList]; rw [mem_singleJohnsonList]
      refine ⟨hPDeg, hBCard.trans (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hBSub hx, hBAg x hx⟩)⟩
    have hpt3 : polyTable mOut PNext =
        foldFirst (GoldilocksExt5.toModel rd.roundAlphas[2]!)
          (foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) PIn))) := by
      rw [← hFold3, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly]
    have hCl2 : s2.claim2 = whirClaimSum s2.wt2
        (foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) PIn))) := by
      by_contra hne
      refine hNoBad3 (Or.inr ⟨PIn, hPInL, hne, ?_⟩)
      rw [← hpt3]; exact hPMatch.1
    have hCl1 : s1.claim1 = whirClaimSum s1.wt1 (foldFirst α0M (polyTable (mOut + 3) PIn)) := by
      by_contra hne; exact hNoBad2 (Or.inr ⟨PIn, hPInL, hne, hCl2⟩)
    have hCl0 : eIn.claim = whirClaimSum eIn.wt (polyTable (mOut + 3) PIn) := by
      by_contra hne; exact hNoBad1 (Or.inr ⟨PIn, hPInL, hne, hCl1⟩)
    exact ⟨PIn, hPInL, hCl0⟩

/-- **Stage 3 (`whirFinalRound_step` — Final Round `3`, `r = 21..25`):**
Aligns Round 3 sumcheck (`r = 21..23`), residual absorption (`r = 24`), and PoW + residual query
consistency (`r = 25`) inside `D`, producing `dbTermStart ctx D (k3.y25 0) = some ts0` AND a
backward-peel theorem turning `(ts0.claim = whirClaimSum ts0.wt ts0.poly)` into a Round-3 entry
claim! -/
private theorem whirFinalRound_step
    {ctx : WhirQromCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBad ctx D)
    {st20 : Digest64} {e3 : RoundEntryState ctx.m3}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5} {curRoot : Digest64}
    (he3Db : dbR20Entry ctx D st20 = some e3)
    (hmIn : ChMeta chIn 20 st20 ByteArray.empty)
    (he3Root : e3.root = curRoot)
    (hclIn : e3.claim = GoldilocksExt5.toModel claimIn)
    (rd3 : WhirFinalRoundData (whirOracleOfDb D) ctx.pAct 3 curIn chIn claimIn curRoot ctx.rc3.numQueries)
    (k3 : FinalRoundKeysInDb D ctx.pAct curIn chIn claimIn curRoot ctx.rc3.numQueries rd3) :
    ∃ (ts0 : TermScState ctx.fln),
      dbTermStart ctx D (k3.y25 0) = some ts0 ∧
      ts0.wt = foldFirst (GoldilocksExt5.toModel rd3.roundAlphas[2]!)
        (foldFirst (GoldilocksExt5.toModel rd3.roundAlphas[1]!)
          (foldFirst (GoldilocksExt5.toModel rd3.roundAlphas[0]!) e3.wt)) ∧
      ts0.poly = polyTable ctx.fln (polyOfArrayExt5 rd3.residual) ∧
      ts0.claim = GoldilocksExt5.toModel rd3.claimOut ∧
      (ts0.claim = whirClaimSum ts0.wt ts0.poly →
        ∃ P3 ∈ dbRoundJohnsonList D ctx.pAct 3 ctx.rc3 e3.root,
          e3.claim = whirClaimSum e3.wt (polyTable ctx.m3 P3)) := by
  subst he3Root
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAt ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDb D
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hsaltLe := shapeValid_zkSaltBytes_le_qrom hctx
  have h23 : (2 : ℕ) ^ 3 = 8 := rfl
  -- === 3 sumcheck steps (`r = 21, 22, 23`) ===
  obtain ⟨_, hchSc0, hchScL, hsig0, hsigL⟩ := k3.hSc0
  obtain ⟨_, _, _, hsc0_s, hsc0_e⟩ := k3.hScStep 0
  obtain ⟨_, _, _, hsc1_s, hsc1_e⟩ := k3.hScStep 1
  obtain ⟨_, _, _, hsc2_s, hsc2_e⟩ := k3.hScStep 2
  change sampleChallengeExt5With H
    (observeTaggedWith H (k3.chsSc 0) .whirSumcheck (encodeSumcheckRound (k3.c0s 0) (k3.c2s 0))) =
    some (k3.chsSc 1, rd3.roundAlphas[0]!) at hsc0_s
  change k3.sigmasSc 1 = sumcheckEvalDeg2 (k3.c0s 0)
    (sumcheckRecoverC1 (k3.sigmasSc 0) (k3.c0s 0) (k3.c2s 0)) (k3.c2s 0) rd3.roundAlphas[0]! at hsc0_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (k3.chsSc 1) .whirSumcheck (encodeSumcheckRound (k3.c0s 1) (k3.c2s 1))) =
    some (k3.chsSc 2, rd3.roundAlphas[1]!) at hsc1_s
  change k3.sigmasSc 2 = sumcheckEvalDeg2 (k3.c0s 1)
    (sumcheckRecoverC1 (k3.sigmasSc 1) (k3.c0s 1) (k3.c2s 1)) (k3.c2s 1) rd3.roundAlphas[1]! at hsc1_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (k3.chsSc 2) .whirSumcheck (encodeSumcheckRound (k3.c0s 2) (k3.c2s 2))) =
    some (k3.chsSc (Fin.last 3), rd3.roundAlphas[2]!) at hsc2_s
  change k3.sigmasSc (Fin.last 3) = sumcheckEvalDeg2 (k3.c0s 2)
    (sumcheckRecoverC1 (k3.sigmasSc 2) (k3.c0s 2) (k3.c2s 2)) (k3.c2s 2) rd3.roundAlphas[2]! at hsc2_e
  rw [hchSc0] at hsc0_s; rw [hsig0] at hsc0_e
  let w₀ := dbExtractRoundWord D ctx.pAct 3 e3.root
  let L₀ := dbRoundJohnsonList D ctx.pAct 3 ctx.rc3 e3.root
  -- Round 21
  obtain ⟨yS0, y21, hDS0, hDA21, hm21⟩ := k3.hScDb 0
  change D (absorb1Key 21 (k3.chsSc 0).state (yS0 0)) = some y21 at hDA21
  change ChMeta (k3.chsSc 1) 21 (y21 0) ByteArray.empty at hm21
  rw [hchSc0, hmIn.2.2.2.1] at hDA21
  have hdS0 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k3.c0s 0) (k3.c2s 0)) = yS0 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS0
  have hPreS0 := dbPreimageSc_of_noCol hNoCol hDS0
  have hm_sc0 : ChMeta (observeTaggedWith H chIn .whirSumcheck (encodeSumcheckRound (k3.c0s 0) (k3.c2s 0)))
      20 st20 (digest64Bytes (yS0 0)) := by
    unfold observeTaggedWith; rw [hdS0]; exact observeDigest64_meta_empty hmIn (yS0 0)
  obtain ⟨_, hal21⟩ := chFlushWith_aligned_abs hNoCol hm_sc0
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 21 _ _) hDA21
  have hNoR21 : ¬ whirInterSc1BadAt ctx 3 (dbR20Entry ctx) D st20 (digest64Bytes (yS0 0)) y21 := fun hb =>
    hNoKey _ y21 hDA21 (Or.inl ⟨_, 21, st20, digest64Bytes (yS0 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))))))))))))⟩)
  have hNoHit1 : ¬ xofHit1 (xofWords fun i : Fin 24 => y21 i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 ctx.logDom3 ctx.logLeaves3)
        (ctx.rc3.cert.d / 2) ((ctx.rc3.cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 ctx.logDom3 ctx.logLeaves3))
        (oddWord w₀ (cosetRep1 ctx.logDom3 ctx.logLeaves3)) α0M ∨
      scStepBad (m := ctx.m4 + 2) L₀ (fun P => polyTable (ctx.m4 + 3) P) e3.wt
        e3.claim (GoldilocksExt5.toModel (k3.c0s 0)) (GoldilocksExt5.toModel (k3.c2s 0)) α0M :=
    fun hh => hNoR21 ⟨yS0 0, e3, k3.c0s 0, k3.c2s 0, decodeDigest64_digest64Bytes _, he3Db, hPreS0, hh⟩
  obtain ⟨p1, x1, hsc1, hNoBad1'⟩ := xofHit1_not_elim hNoHit1
  have hα0Eq := (sampleChallengeExt5With_eq_of_aligned_some hal21 hsc1 hsc0_s).1
  have hNoBad1 : ¬ (lineFoldMcaBad (cosetDom1 ctx.logDom3 ctx.logLeaves3)
        (ctx.rc3.cert.d / 2) ((ctx.rc3.cert.thrLo + 1) / 2)
        (evenWord w₀ (cosetRep1 ctx.logDom3 ctx.logLeaves3))
        (oddWord w₀ (cosetRep1 ctx.logDom3 ctx.logLeaves3))
        (GoldilocksExt5.toModel rd3.roundAlphas[0]!) ∨
      scStepBad (m := ctx.m4 + 2) L₀ (fun P => polyTable (ctx.m4 + 3) P) e3.wt
        e3.claim (GoldilocksExt5.toModel (k3.c0s 0)) (GoldilocksExt5.toModel (k3.c2s 0))
        (GoldilocksExt5.toModel rd3.roundAlphas[0]!)) := by
    have : (ctx.rc3.cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1 = (ctx.rc3.cert.thrLo + 1) / 2 := by omega
    rw [← this, hα0Eq]; exact hNoBad1'
  let s1 : InterSc1State ctx.m4 := ⟨e3, k3.c0s 0, k3.c2s 0, rd3.roundAlphas[0]!⟩
  have hs1Db : dbInterSc1 (dbR20Entry ctx) 20 D (y21 0) = some s1 :=
    dbInterSc1_eq (dbAbsorbInfo_of_noCol hNoCol hDA21) he3Db hPreS0 (hα0Eq ▸ hsc1)
  have hs1Cl : s1.claim1 = GoldilocksExt5.toModel (k3.sigmasSc 1) := by
    unfold InterSc1State.claim1; dsimp only [s1]; rw [hclIn, hsc0_e, sumcheckEvalDeg2_refines]
  -- Round 22
  obtain ⟨yS1, y22, hDS1, hDA22, hm22⟩ := k3.hScDb 1
  change D (absorb1Key 22 (k3.chsSc 1).state (yS1 0)) = some y22 at hDA22
  change ChMeta (k3.chsSc 2) 22 (y22 0) ByteArray.empty at hm22
  rw [hm21.2.2.2.1] at hDA22
  have hdS1 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k3.c0s 1) (k3.c2s 1)) = yS1 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS1
  have hPreS1 := dbPreimageSc_of_noCol hNoCol hDS1
  have hm_sc1 : ChMeta (observeTaggedWith H (k3.chsSc 1) .whirSumcheck (encodeSumcheckRound (k3.c0s 1) (k3.c2s 1)))
      21 (y21 0) (digest64Bytes (yS1 0)) := by
    unfold observeTaggedWith; rw [hdS1]; exact observeDigest64_meta_empty hm21 (yS1 0)
  obtain ⟨_, hal22⟩ := chFlushWith_aligned_abs hNoCol hm_sc1
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 22 _ _) hDA22
  have hNoR22 : ¬ whirInterSc2BadAt ctx 3 (dbR20Entry ctx) 20 D (y21 0) (digest64Bytes (yS1 0)) y22 := fun hb =>
    hNoKey _ y22 hDA22 (Or.inl ⟨_, 22, y21 0, digest64Bytes (yS1 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))))))))))))))⟩)
  let α0M := GoldilocksExt5.toModel rd3.roundAlphas[0]!
  let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom3 ctx.logLeaves3)
  have hNoHit2 : ¬ xofHit1 (xofWords fun i : Fin 24 => y22 i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 ctx.logDom3 ctx.logLeaves3)
        (ctx.rc3.cert.d / 4) ((ctx.rc3.cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 ctx.logDom3 ctx.logLeaves3))
        (oddWord w₁ (cosetRep2 ctx.logDom3 ctx.logLeaves3)) α1M ∨
      scStepBad (m := ctx.m4 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m4 + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (k3.c0s 1)) (GoldilocksExt5.toModel (k3.c2s 1)) α1M :=
    fun hh => hNoR22 ⟨yS1 0, s1, k3.c0s 1, k3.c2s 1, decodeDigest64_digest64Bytes _, hs1Db, hPreS1, hh⟩
  obtain ⟨p2, x2, hsc2, hNoBad2'⟩ := xofHit1_not_elim hNoHit2
  have hα1Eq := (sampleChallengeExt5With_eq_of_aligned_some hal22 hsc2 hsc1_s).1
  have hNoBad2 : ¬ (lineFoldMcaBad (cosetDom2 ctx.logDom3 ctx.logLeaves3)
        (ctx.rc3.cert.d / 4) ((ctx.rc3.cert.thrLo + 3) / 4)
        (evenWord w₁ (cosetRep2 ctx.logDom3 ctx.logLeaves3))
        (oddWord w₁ (cosetRep2 ctx.logDom3 ctx.logLeaves3))
        (GoldilocksExt5.toModel rd3.roundAlphas[1]!) ∨
      scStepBad (m := ctx.m4 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m4 + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (k3.c0s 1)) (GoldilocksExt5.toModel (k3.c2s 1))
        (GoldilocksExt5.toModel rd3.roundAlphas[1]!)) := by
    have : (ctx.rc3.cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2 = (ctx.rc3.cert.thrLo + 3) / 4 := by omega
    rw [← this, hα1Eq]; exact hNoBad2'
  let s2 : InterSc2State ctx.m4 := ⟨s1, k3.c0s 1, k3.c2s 1, rd3.roundAlphas[1]!⟩
  have hs2Db : dbInterSc2 (dbR20Entry ctx) 20 D (y22 0) = some s2 :=
    dbInterSc2_eq (dbAbsorbInfo_of_noCol hNoCol hDA22) hs1Db hPreS1 (hα1Eq ▸ hsc2)
  have hs2Cl : s2.claim2 = GoldilocksExt5.toModel (k3.sigmasSc 2) := by
    unfold InterSc2State.claim2; dsimp only [s2]; rw [hs1Cl, hsc1_e, sumcheckEvalDeg2_refines]
  -- Round 23
  obtain ⟨yS2, y23, hDS2, hDA23, hm23'⟩ := k3.hScDb 2
  change D (absorb1Key 23 (k3.chsSc 2).state (yS2 0)) = some y23 at hDA23
  change ChMeta (k3.chsSc (Fin.last 3)) 23 (y23 0) ByteArray.empty at hm23'
  rw [hm22.2.2.2.1] at hDA23
  have hm23 : ChMeta rd3.t1 23 (y23 0) ByteArray.empty := by rwa [← hchScL]
  have hdS2 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k3.c0s 2) (k3.c2s 2)) = yS2 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS2
  have hPreS2 := dbPreimageSc_of_noCol hNoCol hDS2
  have hm_sc2 : ChMeta (observeTaggedWith H (k3.chsSc 2) .whirSumcheck (encodeSumcheckRound (k3.c0s 2) (k3.c2s 2)))
      22 (y22 0) (digest64Bytes (yS2 0)) := by
    unfold observeTaggedWith; rw [hdS2]; exact observeDigest64_meta_empty hm22 (yS2 0)
  obtain ⟨_, hal23⟩ := chFlushWith_aligned_abs hNoCol hm_sc2
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 23 _ _) hDA23
  have hNoR23 : ¬ whirInterSc3BadAt ctx 3 (dbR20Entry ctx) 20 D (y22 0) (digest64Bytes (yS2 0)) y23 := fun hb =>
    hNoKey _ y23 hDA23 (Or.inl ⟨_, 23, y22 0, digest64Bytes (yS2 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))))))))))))))⟩)
  let α1M := GoldilocksExt5.toModel rd3.roundAlphas[1]!
  let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom3 ctx.logLeaves3)
  have hNoHit3 : ¬ xofHit1 (xofWords fun i : Fin 24 => y23 i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 ctx.logDom3 ctx.logLeaves3)
        (ctx.rc3.cert.d / 8) ((ctx.rc3.cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 ctx.logDom3 ctx.logLeaves3))
        (oddWord w₂ (cosetRep3 ctx.logDom3 ctx.logLeaves3)) α2M ∨
      scStepBad (m := ctx.m4) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m4 + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (k3.c0s 2)) (GoldilocksExt5.toModel (k3.c2s 2)) α2M :=
    fun hh => hNoR23 ⟨yS2 0, s2, k3.c0s 2, k3.c2s 2, decodeDigest64_digest64Bytes _, hs2Db, hPreS2, hh⟩
  obtain ⟨p3, x3, hsc3, hNoBad3'⟩ := xofHit1_not_elim hNoHit3
  have hα2Eq := (sampleChallengeExt5With_eq_of_aligned_some hal23 hsc3 hsc2_s).1
  have hNoBad3 : ¬ (lineFoldMcaBad (cosetDom3 ctx.logDom3 ctx.logLeaves3)
        (ctx.rc3.cert.d / 8) ((ctx.rc3.cert.thrLo + 7) / 8)
        (evenWord w₂ (cosetRep3 ctx.logDom3 ctx.logLeaves3))
        (oddWord w₂ (cosetRep3 ctx.logDom3 ctx.logLeaves3))
        (GoldilocksExt5.toModel rd3.roundAlphas[2]!) ∨
      scStepBad (m := ctx.m4) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m4 + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (k3.c0s 2)) (GoldilocksExt5.toModel (k3.c2s 2))
        (GoldilocksExt5.toModel rd3.roundAlphas[2]!)) := by
    have : (ctx.rc3.cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3 = (ctx.rc3.cert.thrLo + 7) / 8 := by omega
    rw [← this, hα2Eq]; exact hNoBad3'
  let s3 : InterSc3State ctx.m4 := ⟨s2, k3.c0s 2, k3.c2s 2, rd3.roundAlphas[2]!⟩
  have hs3Db : dbInterSc3 (dbR20Entry ctx) 20 D (y23 0) = some s3 :=
    dbInterSc3_eq (dbAbsorbInfo_of_noCol hNoCol hDA23) hs2Db hPreS2 (hα2Eq ▸ hsc3)
  have hs3Cl : s3.claim3 = GoldilocksExt5.toModel rd3.claimOut := by
    unfold InterSc3State.claim3; dsimp only [s3]
    rw [hs2Cl, ← hsigL, hsc2_e, sumcheckEvalDeg2_refines]
  -- === Round 24 & 25: residual + PoW + residual query consistency ===
  have hD24 : D (absorb1Key 24 (y23 0) (k3.yRes 0)) = some k3.y24 := by
    have h := k3.h24Db; rw [hm23.2.2.2.1] at h; exact h
  have hdRes : H.hashBytes .whirSumcheck rd3.resBytes = k3.yRes 0 := by
    rw [rd3.hresBytes]
    exact whirOracleOfDb_hashBytes_ne_sqz (by decide) (resArrBytes_size_le k3.hResLe) k3.hResDb
  have hPreRes := dbPreimageRes_of_noCol hNoCol rd3.hresSz k3.hResDb
  have hm_res : ChMeta (observeTaggedWith H rd3.t1 .whirSumcheck rd3.resBytes)
      23 (y23 0) (digest64Bytes (k3.yRes 0)) := by
    unfold observeTaggedWith; rw [hdRes]; exact observeDigest64_meta_empty hm23 (k3.yRes 0)
  obtain ⟨hmFl24, _, _, _⟩ := chFlushWith_meta hm_res
    (by rw [digest64Bytes_size]; decide) (absorbMsg_digest64_size_le 24 _ _) hD24
  have hdPowEq : H.hashBytes .whirPow (powMsg k3.nonce.val (k3.y24 0)) = k3.yPow 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) k3.hPowDb
  have hpowUnp : k3.tPow = chFlushWith H (observeTaggedWith H rd3.t1 .whirSumcheck rd3.resBytes) ∧
      k3.dPow = k3.yPow 0 :=
    powDigestWith_unp k3.hPowExt.2.1 hmFl24.2.2.2.1 hdPowEq
  have hm_t4 : ChMeta rd3.t4 24 (k3.y24 0) (digest64Bytes (k3.yPow 0)) := by
    rw [k3.hPowExt.2.2.2, hpowUnp.1, hpowUnp.2]
    exact observeDigest64_meta_empty hmFl24 (k3.yPow 0)
  obtain ⟨_, hal25⟩ := chFlushWith_aligned_pow hNoCol hm_t4 (by decide) k3.h25Db k3.hPowDb rfl
  have hq3Bound : ctx.rc3.numQueries + 60 ≤ 192 := hctx.qBound 3
  have hq3Le192 : ctx.rc3.numQueries ≤ 192 := by omega
  obtain ⟨_, hqSz, hqVal⟩ :=
    sampleQueryIndicesWith_eq_of_aligned_flush hal25 (show 0 < ctx.rc3.numQueries from hctx.qPos 3)
      hq3Le192 rd3.hqs
  let r24 : R24State ctx := ⟨s3, rd3.residual⟩
  have hAbs24 := dbAbsorbInfo_of_noCol hNoCol hD24
  have hr24Db : dbR24OfSt ctx D (k3.y24 0) = some r24 :=
    dbR24OfSt_eq hAbs24 hs3Db hPreRes
  have hTermStartDb := dbTermStart_eq (dbAbsorbInfo_of_noCol hNoCol k3.h25Db) hr24Db
  have hr24s3 : r24.s3 = s3 := rfl
  have hr24res : r24.residual = rd3.residual := rfl
  rw [hr24s3, hr24res] at hTermStartDb
  have hNoPow3 : ¬ whirPow3BadAt ctx D (k3.y24 0) k3.yPow := fun hb =>
    hNoKey _ k3.yPow k3.hPowDb (Or.inr ⟨_, k3.nonce.val, k3.y24 0, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
      ⟨_, hAbs24, Or.inr (Or.inr (Or.inr ⟨rfl, hb⟩))⟩⟩)
  have hlogLt : ctx.logLeaves3 < 64 := by
    have := hctx.domEq 3; have := hctx.domLe32 3; change ctx.logLeavesAt 3 < 64; omega
  let wsPow := xofWords fun i : Fin 24 => k3.yPow i.succ
  let qIdx : Fin ctx.rc3.numQueries → Fin (2 ^ ctx.logLeaves3) := fun j =>
    ⟨maskQueryWord ctx.logLeaves3 (wsPow ⟨j.val, by omega⟩), maskQueryWord_lt hlogLt _⟩
  have hqIdxEq : ∀ j : Fin ctx.rc3.numQueries,
      (⟨rd3.queries[j.val]'(by omega), k3.hOpenExt.2.1 j.val (by omega)⟩ : Fin (2 ^ ctx.logLeaves3)) =
        qIdx j := fun j => Fin.ext (hqVal j)
  have hpowChk3 : checkPowDigest ctx.rc3.qpow (k3.yPow 0) = true := by
    have h1 := k3.hPowExt.2.2.1; rw [hctx.qpowEq 3, hpowUnp.2] at h1; exact h1
  have hNotAllInB3 : ¬ ∀ j : Fin ctx.rc3.numQueries, qIdx j ∈ r25BadQuerySet ctx D r24 := fun hall =>
    hNoPow3 ⟨hlogLt, hq3Bound, r24, hr24Db, hpowChk3, hall⟩
  -- Every opened Round-3 query satisfies `w₃ (cosetDom3Pt (qIdx j)) = (polyOfArrayExt5 rd3.residual).eval (...)`!
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hqMatchRes : ∀ j : Fin ctx.rc3.numQueries,
      foldWordStep (GoldilocksExt5.toModel rd3.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom3 ctx.logLeaves3)
        (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 (qIdx j)) =
      (polyOfArrayExt5 rd3.residual).eval
        (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 (qIdx j)) := by
    intro j
    have hjLt : j.val < rd3.queries.size := by omega
    obtain ⟨vals, xLeaf, foldedPtBase, foldedVal, hdec, hxLeaf, hfold, _, hhorner⟩ :=
      rd3.hfqProps j.val hjLt
    rw [hk3Act, h23] at hdec
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := k3.hOpenExt.2.2.1 j.val hjLt
    rw [hk3Act, h23] at hpSz
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz]; unfold whirMaxHashBytes; omega
    have hqiSome : rd3.queries[j.val]? = some rd3.queries[j.val] := Array.getElem?_eq_getElem hjLt
    obtain ⟨hRecLf, hRecNd⟩ := k3.hMkDb j.val rd3.queries[j.val] lf hlfSz hqiSome hor
    have hleafDb : dbExtractMerkleLeaf D ctx.pAct.mode.leafDomain e3.root
        (ctx.pAct.roundLeaves 3) rd3.queries[j.val] = some (rd3.payloads[j.val]! ++ salt) := by
      rw [← hlfEq]
      exact dbExtractMerkleLeaf_of_prunedOpening hNoCol hLeafDomNe k3.hOpenExt.2.2.2
        hqiSome hor hlfSz hRecLf hRecNd
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel vals[u.val]! =
          w₀ (cosetDom0Pt ctx.logDom3 ctx.logLeaves3
            ⟨rd3.queries[j.val], k3.hOpenExt.2.1 j.val hjLt⟩ u) := fun u =>
      (dbExtractRoundWord_at_leaf (hctx.domEq 3) (hctx.domLe32 3)
        ⟨rd3.queries[j.val], k3.hOpenExt.2.1 j.val hjLt⟩ u hleafDb hpSz hsSz hdec).symm
    have hxBase : xLeaf = cosetLeafBasePt ctx.logDom3 ctx.logLeaves3 rd3.queries[j.val] := by
      have h1 := cosetLeafPoint_eq_some (logDom := ctx.logDom3) (logLeaves := ctx.logLeaves3)
        (by have : ctx.logDom3 = ctx.logLeaves3 + 3 := hctx.domEq 3; omega)
        (hctx.domLe32 3)
        (show rd3.queries[j.val] < 2 ^ ctx.logLeaves3 from k3.hOpenExt.2.1 j.val hjLt)
      rw [getElem!_pos rd3.queries j.val hjLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rd3.roundAlphas = #[rd3.roundAlphas[0]!, rd3.roundAlphas[1]!, rd3.roundAlphas[2]!] := by
      apply Array.ext
      · simp [k3.hScLen]
      · intro m hm1 hm2
        have hlt3 : m < 3 := by simp at hm2; exact hm2
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rd3.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rd3.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rd3.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf vals
        (cosetLeafBasePt ctx.logDom3 ctx.logLeaves3 rd3.queries[j.val])
        #[rd3.roundAlphas[0]!, rd3.roundAlphas[1]!, rd3.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (logDom := ctx.logDom3) (logLeaves := ctx.logLeaves3)
      (hctx.domEq 3) (hctx.domLe32 3)
      ⟨rd3.queries[j.val], k3.hOpenExt.2.1 j.val hjLt⟩ w₀ hvalsAg hfold3
    have hf1 : GoldilocksExt5.toModel foldedVal =
        foldWordStep (GoldilocksExt5.toModel rd3.roundAlphas[2]!) w₂
          (cosetRep3 ctx.logDom3 ctx.logLeaves3)
          (cosetDom3Pt ctx.logDom3 ctx.logLeaves3
            ⟨rd3.queries[j.val], k3.hOpenExt.2.1 j.val hjLt⟩) := hfAlign.1
    rw [← hqIdxEq j, ← hf1, hhorner, evalUnivariateHorner_refines,
      goldilocksExt5_toModel_embed, hfAlign.2]
  -- 3-step folding reconstruction on `P_res := polyOfArrayExt5 rd3.residual`!
  let G3 : Finset (Fin (2 ^ ctx.logLeaves3)) := Finset.univ.filter fun idx =>
    foldWordStep (GoldilocksExt5.toModel rd3.roundAlphas[2]!) w₂
      (cosetRep3 ctx.logDom3 ctx.logLeaves3)
      (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx) =
    (polyOfArrayExt5 rd3.residual).eval (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx)
  have hG3card : ctx.rc3.cert.thrLo ≤ 8 * G3.card := by
    by_contra hlt; push Not at hlt
    have hlt' : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves3) =>
        foldWordStep (GoldilocksExt5.toModel r24.s3.α2)
          (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.α1)
            (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.s1.α0)
              (dbExtractRoundWord D ctx.pAct 3 r24.s3.s2.s1.entry.root)
              (cosetRep1 ctx.logDom3 ctx.logLeaves3))
            (cosetRep2 ctx.logDom3 ctx.logLeaves3))
          (cosetRep3 ctx.logDom3 ctx.logLeaves3)
          (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx) =
        (polyOfArrayExt5 r24.residual).eval (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx)).card <
          ctx.rc3.cert.thrLo := by
      have hcard : (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves3) =>
          foldWordStep (GoldilocksExt5.toModel r24.s3.α2)
            (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.α1)
              (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.s1.α0)
                (dbExtractRoundWord D ctx.pAct 3 r24.s3.s2.s1.entry.root)
                (cosetRep1 ctx.logDom3 ctx.logLeaves3))
              (cosetRep2 ctx.logDom3 ctx.logLeaves3))
            (cosetRep3 ctx.logDom3 ctx.logLeaves3)
            (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx) =
          (polyOfArrayExt5 r24.residual).eval (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx)).card =
          G3.card := congrArg Finset.card (Finset.ext fun idx => by simp [G3, r24, s3, s2, s1, w₂, w₁, w₀, α1M, α0M])
      omega
    have hBeq := r25BadQuerySet_eq hlt'
    apply hNotAllInB3; intro j; rw [hBeq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqMatchRes j⟩
  have hResDeg : (polyOfArrayExt5 rd3.residual).degree < (ctx.rc3.cert.d / 8 : ℕ) := by
    have h1 := polyOfArrayExt5_degree_lt rd3.residual
    have hdEq : ctx.rc3.cert.d / 8 = rd3.residual.size := by
      rw [rd3.hresSz]; have := hctx.d3Div8; change ctx.rc3.cert.d / 8 = 2 ^ ctx.m4; omega
    rwa [hdEq]
  refine ⟨⟨s3.wt3, polyTable ctx.fln (polyOfArrayExt5 rd3.residual), s3.claim3⟩,
    hTermStartDb, rfl, rfl, hs3Cl, ?_⟩
  intro hTermCl
  rcases whir_three_fold_reconstruct (hctx.domEq 3) (hctx.domLe32 3) (hctx.κGe3 3)
      (hctx.sub1Ok 3) (hctx.sub2Ok 3) (hctx.sub3Ok 3) w₀ α0M α1M
      (GoldilocksExt5.toModel rd3.roundAlphas[2]!) hResDeg hG3card
      (fun idx hidx => (Finset.mem_filter.mp hidx).2) with
    hL1 | hL2 | hL3 | ⟨P3, B3, hPDeg, hBSub, hBCard, hBAg, hFold3⟩
  · exact False.elim (hNoBad1 (Or.inl hL1))
  · exact False.elim (hNoBad2 (Or.inl hL2))
  · exact False.elim (hNoBad3 (Or.inl hL3))
  · have hP3L : P3 ∈ L₀ := by
      dsimp only [L₀, dbRoundJohnsonList]; rw [mem_singleJohnsonList]
      refine ⟨hPDeg, hBCard.trans (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hBSub hx, hBAg x hx⟩)⟩
    have hpt3 : polyTable ctx.fln (polyOfArrayExt5 rd3.residual) =
        foldFirst (GoldilocksExt5.toModel rd3.roundAlphas[2]!)
          (foldFirst α1M (foldFirst α0M (polyTable (ctx.m4 + 3) P3))) := by
      rw [← hFold3, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly]; rfl
    have hCl2 : s2.claim2 = whirClaimSum s2.wt2
        (foldFirst α1M (foldFirst α0M (polyTable (ctx.m4 + 3) P3))) := by
      by_contra hne
      refine hNoBad3 (Or.inr ⟨P3, hP3L, hne, ?_⟩)
      rw [← hpt3]; exact hTermCl
    have hCl1 : s1.claim1 = whirClaimSum s1.wt1 (foldFirst α0M (polyTable (ctx.m4 + 3) P3)) := by
      by_contra hne; exact hNoBad2 (Or.inr ⟨P3, hP3L, hne, hCl2⟩)
    have hCl0 : e3.claim = whirClaimSum e3.wt (polyTable ctx.m3 P3) := by
      by_contra hne; exact hNoBad1 (Or.inr ⟨P3, hP3L, hne, hCl1⟩)
    exact ⟨P3, hP3L, hCl0⟩

/-! ### Stage 4: Exact Multilinear Terminal Weight Alignment (`whirTermWeight_align`) -/

private theorem mleEval_foldFirst3 {m : ℕ} (a0 a1 a2 : Fp5Model)
    (w : (Fin (m + 3) → Bool) → Fp5Model) (s : Fin m → Fp5Model) :
    Multilinear.mleEval (foldFirst a2 (foldFirst a1 (foldFirst a0 w))) s =
      Multilinear.mleEval w (Fin.cons a0 (Fin.cons a1 (Fin.cons a2 s))) := by
  rw [mleEval_foldFirst, mleEval_foldFirst, mleEval_foldFirst]

private theorem fin_sum_append_arr {α : Type*} (a b : Array α) (f : α → Fp5Model) :
    (∑ i : Fin (a ++ b).size, f (a ++ b)[i.val]) =
      (∑ i : Fin a.size, f a[i.val]) + (∑ i : Fin b.size, f b[i.val]) := by
  rw [← Equiv.sum_comp (finCongr (Array.size_append).symm), Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Array.getElem_append_left i.isLt]
  · simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      Array.getElem_append_right (Nat.le_add_right a.size j.val), Nat.add_sub_cancel_left]

private theorem arr_getElem!_append_left {α : Type*} [Inhabited α] (a b : Array α) {i : ℕ}
    (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos (a ++ b) i (by simp; omega), getElem!_pos a i h, Array.getElem_append_left h]

private theorem arr_getElem!_append_right {α : Type*} [Inhabited α] (a b : Array α) {i : ℕ}
    (h1 : a.size ≤ i) (h2 : i < a.size + b.size) : (a ++ b)[i]! = b[i - a.size]! := by
  rw [getElem!_pos (a ++ b) i (by simp; omega), getElem!_pos b (i - a.size) (by omega),
    Array.getElem_append_right h1]

private theorem univW_extract_eq (fullPoint : Array GoldilocksExt5) (off m : ℕ)
    (h : off + m = fullPoint.size) (z : GoldilocksExt5) :
    GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval z (fullPoint.extract off fullPoint.size)) =
      ∏ j : Fin m,
        ((1 - GoldilocksExt5.toModel fullPoint[off + j.val]!) +
          GoldilocksExt5.toModel fullPoint[off + j.val]! * (GoldilocksExt5.toModel z) ^ (2 ^ j.val)) := by
  rw [univariateWeightEval_refines]
  have hsz : (fullPoint.extract off fullPoint.size).size = m := by
    rw [Array.size_extract]; omega
  rw [← Equiv.prod_comp (finCongr hsz.symm)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [finCongr_apply, Fin.val_cast, Array.getElem_extract,
    getElem!_pos fullPoint (off + j.val) (by omega)]

private theorem gluedRound_sum_eq {H : WhirHashOracle} {p : WhirParams} {r : ℕ}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5}
    {rootIn : Digest64} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    {qCount foldStart m : ℕ}
    (rd : WhirInterRoundData H p r curIn chIn claimIn rootIn batchGamma zookRhoOpt qCount foldStart)
    (fullPoint : Array GoldilocksExt5) (hsz : foldStart + m = fullPoint.size)
    (ho2 : rd.nextOod.size = 2) (hfq : rd.foldedQueries.size = qCount)
    (qPts : Fin qCount → Fp5Model)
    (hqPts : ∀ j : Fin qCount, qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) :
    (∑ i : Fin rd.gluedAdded.size,
      GoldilocksExt5.toModel rd.gluedAdded[i.val].scalar *
        GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval rd.gluedAdded[i.val].point
          (fullPoint.extract rd.gluedAdded[i.val].foldStart fullPoint.size))) =
    GoldilocksExt5.toModel rd.shiftRand *
      (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[foldStart + j.val]!) +
        GoldilocksExt5.toModel fullPoint[foldStart + j.val]! *
          (GoldilocksExt5.toModel (rd.nextOod[0]!).1) ^ (2 ^ j.val))) +
    (GoldilocksExt5.toModel rd.shiftRand) ^ 2 *
      (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[foldStart + j.val]!) +
        GoldilocksExt5.toModel fullPoint[foldStart + j.val]! *
          (GoldilocksExt5.toModel (rd.nextOod[1]!).1) ^ (2 ^ j.val))) +
    ∑ i : Fin qCount, (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + i.val) *
      (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[foldStart + j.val]!) +
        GoldilocksExt5.toModel fullPoint[foldStart + j.val]! * (qPts i) ^ (2 ^ j.val))) := by
  have hglSz : rd.gluedAdded.size = 2 + qCount := by rw [rd.hglSz, ho2, hfq]
  have hpows := powersExt5_refines rd.shiftRand (rd.nextOod.size + rd.foldedQueries.size + 1)
  rw [← Equiv.sum_comp (finCongr hglSz.symm), Fin.sum_univ_add, Fin.sum_univ_two]
  have hO : ∀ t : Fin 2,
      GoldilocksExt5.toModel (rd.gluedAdded[t.val]'(by omega)).scalar =
        (GoldilocksExt5.toModel rd.shiftRand) ^ (1 + t.val) ∧
      (rd.gluedAdded[t.val]'(by omega)).foldStart = foldStart ∧
      (rd.gluedAdded[t.val]'(by omega)).point = (rd.nextOod[t.val]!).1 := fun t => by
    have h1 := rd.hglOod t.val (by omega)
    have hlt : 1 + t.val < (powersExt5 rd.shiftRand (rd.nextOod.size + rd.foldedQueries.size + 1)).size := by
      rw [hpows.1]; omega
    rw [h1]
    exact ⟨by rw [getElem!_pos _ (1 + t.val) hlt, hpows.2 (1 + t.val) hlt], rfl,
      (congrArg Prod.fst (getElem!_pos rd.nextOod t.val (by omega))).symm⟩
  have hO0 := hO 0; have hO1 := hO 1
  simp only [Fin.val_zero, Fin.val_one] at hO0 hO1
  simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one]
  rw [hO0.1, hO0.2.1, hO0.2.2, hO1.1, hO1.2.1, hO1.2.2,
    univW_extract_eq fullPoint foldStart m hsz, univW_extract_eq fullPoint foldStart m hsz]
  simp only [add_zero, pow_one]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hgi := rd.hglQ i.val (by omega)
  have hidx : rd.gluedAdded[2 + i.val]'(by omega) =
      rd.gluedAdded[rd.nextOod.size + i.val]'(by omega) := by congr 1; omega
  rw [hidx, hgi]; dsimp only
  have hlt : 1 + rd.nextOod.size + i.val <
      (powersExt5 rd.shiftRand (rd.nextOod.size + rd.foldedQueries.size + 1)).size := by
    rw [hpows.1]; omega
  rw [getElem!_pos _ (1 + rd.nextOod.size + i.val) hlt, hpows.2 _ hlt, ho2,
    univW_extract_eq fullPoint foldStart m hsz, hqPts i,
    getElem!_pos rd.foldedQueries i.val (by omega)]

/-- **Stage 4 (`whirTermWeight_align`):**
Certifies that the causal terminal multilinear weight `ts0.wt` evaluated at `td.tail` equals
executable `td.termW` bit-for-bit (`Multilinear.mleEval ts0.wt (arrayToFinExt5 ctx.fln td.tail) = td.termW.toModel`)! -/
private theorem whirTermWeight_align
    {ctx : WhirQromCtx} (hctx : ctx.OK) {H : WhirHashOracle}
    {evalPoint : Array GoldilocksExt5}
    (hevalSz : evalPoint.size = ctx.m0)
    (hevalPt : ∀ i : Fin ctx.m0, GoldilocksExt5.toModel evalPoint[i.val]! = ctx.evalPt i)
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} (hboSz : baseOods.size = 2)
    {combRand : GoldilocksExt5}
    {c0 : TwoCursor} {ch0 : V7Challenger} {cl0 : GoldilocksExt5} {r0 : Digest64}
    {bg : GoldilocksExt5} {zOpt : Option GoldilocksExt5}
    (rd0 : WhirInterRoundData H ctx.pAct 0 c0 ch0 cl0 r0 bg zOpt ctx.rc0.numQueries ctx.pAct.foldingFactor)
    (rd1 : WhirInterRoundData H ctx.pAct 1 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot bg zOpt
      ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
    (rd2 : WhirInterRoundData H ctx.pAct 2 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot bg zOpt
      ctx.rc2.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
    (rd3 : WhirFinalRoundData H ctx.pAct 3 rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot ctx.rc3.numQueries)
    (td : WhirTermData H ctx.pAct rd3.c5 rd3.t5 evalPoint rd3.claimOut baseOods combRand
      (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
      ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual)
    (hal0 : rd0.roundAlphas.size = 3) (hal1 : rd1.roundAlphas.size = 3)
    (hal2 : rd2.roundAlphas.size = 3) (hal3 : rd3.roundAlphas.size = 3)
    (htailSz : td.tail.size = ctx.fln)
    (ho0 : rd0.nextOod.size = 2) (ho1 : rd1.nextOod.size = 2) (ho2 : rd2.nextOod.size = 2)
    (hfq0 : rd0.foldedQueries.size = ctx.rc0.numQueries)
    (hfq1 : rd1.foldedQueries.size = ctx.rc1.numQueries)
    (hfq2 : rd2.foldedQueries.size = ctx.rc2.numQueries)
    (qPts0 : Fin ctx.rc0.numQueries → Fp5Model)
    (qPts1 : Fin ctx.rc1.numQueries → Fp5Model)
    (qPts2 : Fin ctx.rc2.numQueries → Fp5Model)
    (hq0 : ∀ j, qPts0 j = GoldilocksExt5.toModel (rd0.foldedQueries[j.val]!).1)
    (hq1 : ∀ j, qPts1 j = GoldilocksExt5.toModel (rd1.foldedQueries[j.val]!).1)
    (hq2 : ∀ j, qPts2 j = GoldilocksExt5.toModel (rd2.foldedQueries[j.val]!).1) :
    let wt0 := whirWeight0 ctx.evalPt (GoldilocksExt5.toModel combRand)
      (GoldilocksExt5.toModel (baseOods[0]!).1) (GoldilocksExt5.toModel (baseOods[1]!).1)
    let wt1 := whirWeightShift
      (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[1]!)
          (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[0]!) wt0)))
      (GoldilocksExt5.toModel rd0.shiftRand)
      (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) qPts0
    let wt2 := whirWeightShift
      (foldFirst (GoldilocksExt5.toModel rd1.roundAlphas[2]!)
        (foldFirst (GoldilocksExt5.toModel rd1.roundAlphas[1]!)
          (foldFirst (GoldilocksExt5.toModel rd1.roundAlphas[0]!) wt1)))
      (GoldilocksExt5.toModel rd1.shiftRand)
      (GoldilocksExt5.toModel (rd1.nextOod[0]!).1) (GoldilocksExt5.toModel (rd1.nextOod[1]!).1) qPts1
    let wt3 := whirWeightShift
      (foldFirst (GoldilocksExt5.toModel rd2.roundAlphas[2]!)
        (foldFirst (GoldilocksExt5.toModel rd2.roundAlphas[1]!)
          (foldFirst (GoldilocksExt5.toModel rd2.roundAlphas[0]!) wt2)))
      (GoldilocksExt5.toModel rd2.shiftRand)
      (GoldilocksExt5.toModel (rd2.nextOod[0]!).1) (GoldilocksExt5.toModel (rd2.nextOod[1]!).1) qPts2
    let wt4 := foldFirst (GoldilocksExt5.toModel rd3.roundAlphas[2]!)
      (foldFirst (GoldilocksExt5.toModel rd3.roundAlphas[1]!)
        (foldFirst (GoldilocksExt5.toModel rd3.roundAlphas[0]!) wt3))
    Multilinear.mleEval wt4 (arrayToFinExt5 ctx.fln td.tail) = GoldilocksExt5.toModel td.termW := by
  intro wt0 wt1 wt2 wt3 wt4
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  let allFolds := ((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas
  let fullPoint := allFolds ++ td.tail
  have hfpSz : fullPoint.size = ctx.m0 := td.hfullSz.trans hevalSz
  have hfp0 : 0 + ctx.m0 = fullPoint.size := by omega
  have hfp1 : 3 + ctx.m1 = fullPoint.size := by rw [hfpSz]; unfold WhirQromCtx.m0; omega
  have hfp2 : 6 + ctx.m2 = fullPoint.size := by rw [hfpSz]; unfold WhirQromCtx.m0 WhirQromCtx.m1; omega
  have hfp3 : 9 + ctx.m3 = fullPoint.size := by
    rw [hfpSz]; unfold WhirQromCtx.m0 WhirQromCtx.m1 WhirQromCtx.m2; omega
  have hfp4 : 12 + ctx.m4 = fullPoint.size := by
    rw [hfpSz]; unfold WhirQromCtx.m0 WhirQromCtx.m1 WhirQromCtx.m2 WhirQromCtx.m3; omega
  let suf (off m : ℕ) : Fin m → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[off + i.val]!
  have hfpIdx :
      fullPoint[0]! = rd0.roundAlphas[0]! ∧ fullPoint[1]! = rd0.roundAlphas[1]! ∧ fullPoint[2]! = rd0.roundAlphas[2]! ∧
      fullPoint[3]! = rd1.roundAlphas[0]! ∧ fullPoint[4]! = rd1.roundAlphas[1]! ∧ fullPoint[5]! = rd1.roundAlphas[2]! ∧
      fullPoint[6]! = rd2.roundAlphas[0]! ∧ fullPoint[7]! = rd2.roundAlphas[1]! ∧ fullPoint[8]! = rd2.roundAlphas[2]! ∧
      fullPoint[9]! = rd3.roundAlphas[0]! ∧ fullPoint[10]! = rd3.roundAlphas[1]! ∧ fullPoint[11]! = rd3.roundAlphas[2]! := by
    have h012 : ∀ j (hj : j < 3), fullPoint[j]! = rd0.roundAlphas[j]! := fun j hj => by
      dsimp only [fullPoint, allFolds]
      rw [arr_getElem!_append_left _ _ (by simp [hal0, hal1, hal2, hal3]; omega),
        arr_getElem!_append_left _ _ (by simp [hal0, hal1, hal2]; omega),
        arr_getElem!_append_left _ _ (by simp [hal0, hal1]; omega),
        arr_getElem!_append_left _ _ (by omega)]
    have h345 : ∀ j (hj : j < 3), fullPoint[3 + j]! = rd1.roundAlphas[j]! := fun j hj => by
      dsimp only [fullPoint, allFolds]
      rw [arr_getElem!_append_left _ _ (by simp [hal0, hal1, hal2, hal3]; omega),
        arr_getElem!_append_left _ _ (by simp [hal0, hal1, hal2]; omega),
        arr_getElem!_append_left _ _ (by simp [hal0, hal1]; omega),
        arr_getElem!_append_right _ _ (by omega) (by omega)]
      simp [hal0]
    have h678 : ∀ j (hj : j < 3), fullPoint[6 + j]! = rd2.roundAlphas[j]! := fun j hj => by
      dsimp only [fullPoint, allFolds]
      rw [arr_getElem!_append_left _ _ (by simp [hal0, hal1, hal2, hal3]; omega),
        arr_getElem!_append_left _ _ (by simp [hal0, hal1, hal2]; omega),
        arr_getElem!_append_right _ _ (by simp [hal0, hal1]) (by simp [hal0, hal1, hal2]; omega)]
      simp [hal0, hal1]
    have h910 : ∀ j (hj : j < 3), fullPoint[9 + j]! = rd3.roundAlphas[j]! := fun j hj => by
      dsimp only [fullPoint, allFolds]
      rw [arr_getElem!_append_left _ _ (by simp [hal0, hal1, hal2, hal3]; omega),
        arr_getElem!_append_right _ _ (by simp [hal0, hal1, hal2]) (by simp [hal0, hal1, hal2, hal3]; omega)]
      simp [hal0, hal1, hal2]
    exact ⟨h012 0 (by decide), h012 1 (by decide), h012 2 (by decide),
      h345 0 (by decide), h345 1 (by decide), h345 2 (by decide),
      h678 0 (by decide), h678 1 (by decide), h678 2 (by decide),
      h910 0 (by decide), h910 1 (by decide), h910 2 (by decide)⟩
  have hcons3 : ∀ (off m : ℕ),
      Fin.cons (GoldilocksExt5.toModel fullPoint[off]!)
        (Fin.cons (GoldilocksExt5.toModel fullPoint[off + 1]!)
          (Fin.cons (GoldilocksExt5.toModel fullPoint[off + 2]!) (suf (off + 3) m))) =
      suf off (m + 3) := fun off m => by
    funext i
    refine Fin.cases (by simp [suf]) (fun i1 => ?_) i
    refine Fin.cases (by simp [suf]) (fun i2 => ?_) i1
    refine Fin.cases (by simp only [Fin.cons_succ, Fin.cons_zero, suf, Fin.val_succ, Fin.val_zero]) (fun i3 => ?_) i2
    simp only [Fin.cons_succ, suf, Fin.val_succ]
    congr 2; omega
  have hsuf4 : arrayToFinExt5 ctx.fln td.tail = suf 12 ctx.m4 := by
    funext i
    unfold arrayToFinExt5; dsimp only [suf, fullPoint]
    have haSz : allFolds.size = 12 := by simp [allFolds, hal0, hal1, hal2, hal3]
    have hm4 : ctx.m4 = ctx.fln := rfl
    rw [arr_getElem!_append_right allFolds td.tail (by omega)
      (by rw [haSz, htailSz]; have := i.isLt; omega)]
    simp [haSz]
  -- Expand `Multilinear.mleEval wt4 (suf 12 ctx.m4)` backward through all 4 rounds
  rw [hsuf4]
  have hw4 : Multilinear.mleEval wt4 (suf 12 ctx.m4) =
      Multilinear.mleEval wt3 (suf 9 ctx.m3) := by
    rw [show Multilinear.mleEval wt4 (suf 12 ctx.m4) =
        Multilinear.mleEval wt3
          (Fin.cons (GoldilocksExt5.toModel rd3.roundAlphas[0]!)
            (Fin.cons (GoldilocksExt5.toModel rd3.roundAlphas[1]!)
              (Fin.cons (GoldilocksExt5.toModel rd3.roundAlphas[2]!) (suf 12 ctx.m4))))
      from mleEval_foldFirst3 _ _ _ wt3 (suf 12 ctx.m4)]
    rw [← hfpIdx.2.2.2.2.2.2.2.2.2.1, ← hfpIdx.2.2.2.2.2.2.2.2.2.2.1,
      ← hfpIdx.2.2.2.2.2.2.2.2.2.2.2]
    exact congrArg (Multilinear.mleEval wt3) (hcons3 9 ctx.m4)
  have hw3 : Multilinear.mleEval
      (foldFirst (GoldilocksExt5.toModel rd2.roundAlphas[2]!)
        (foldFirst (GoldilocksExt5.toModel rd2.roundAlphas[1]!)
          (foldFirst (GoldilocksExt5.toModel rd2.roundAlphas[0]!) wt2)))
      (suf 9 ctx.m3) = Multilinear.mleEval wt2 (suf 6 ctx.m2) := by
    rw [show Multilinear.mleEval
          (foldFirst (GoldilocksExt5.toModel rd2.roundAlphas[2]!)
            (foldFirst (GoldilocksExt5.toModel rd2.roundAlphas[1]!)
              (foldFirst (GoldilocksExt5.toModel rd2.roundAlphas[0]!) wt2)))
          (suf 9 ctx.m3) =
        Multilinear.mleEval wt2
          (Fin.cons (GoldilocksExt5.toModel rd2.roundAlphas[0]!)
            (Fin.cons (GoldilocksExt5.toModel rd2.roundAlphas[1]!)
              (Fin.cons (GoldilocksExt5.toModel rd2.roundAlphas[2]!) (suf 9 ctx.m3))))
      from mleEval_foldFirst3 _ _ _ wt2 (suf 9 ctx.m3)]
    rw [← hfpIdx.2.2.2.2.2.2.1, ← hfpIdx.2.2.2.2.2.2.2.1, ← hfpIdx.2.2.2.2.2.2.2.2.1]
    exact congrArg (Multilinear.mleEval wt2) (hcons3 6 ctx.m3)
  have hw2 : Multilinear.mleEval
      (foldFirst (GoldilocksExt5.toModel rd1.roundAlphas[2]!)
        (foldFirst (GoldilocksExt5.toModel rd1.roundAlphas[1]!)
          (foldFirst (GoldilocksExt5.toModel rd1.roundAlphas[0]!) wt1)))
      (suf 6 ctx.m2) = Multilinear.mleEval wt1 (suf 3 ctx.m1) := by
    rw [show Multilinear.mleEval
          (foldFirst (GoldilocksExt5.toModel rd1.roundAlphas[2]!)
            (foldFirst (GoldilocksExt5.toModel rd1.roundAlphas[1]!)
              (foldFirst (GoldilocksExt5.toModel rd1.roundAlphas[0]!) wt1)))
          (suf 6 ctx.m2) =
        Multilinear.mleEval wt1
          (Fin.cons (GoldilocksExt5.toModel rd1.roundAlphas[0]!)
            (Fin.cons (GoldilocksExt5.toModel rd1.roundAlphas[1]!)
              (Fin.cons (GoldilocksExt5.toModel rd1.roundAlphas[2]!) (suf 6 ctx.m2))))
      from mleEval_foldFirst3 _ _ _ wt1 (suf 6 ctx.m2)]
    rw [← hfpIdx.2.2.2.1, ← hfpIdx.2.2.2.2.1, ← hfpIdx.2.2.2.2.2.1]
    exact congrArg (Multilinear.mleEval wt1) (hcons3 3 ctx.m2)
  have hw1 : Multilinear.mleEval
      (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[1]!)
          (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[0]!) wt0)))
      (suf 3 ctx.m1) = Multilinear.mleEval wt0 (suf 0 ctx.m0) := by
    rw [show Multilinear.mleEval
          (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
            (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[1]!)
              (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[0]!) wt0)))
          (suf 3 ctx.m1) =
        Multilinear.mleEval wt0
          (Fin.cons (GoldilocksExt5.toModel rd0.roundAlphas[0]!)
            (Fin.cons (GoldilocksExt5.toModel rd0.roundAlphas[1]!)
              (Fin.cons (GoldilocksExt5.toModel rd0.roundAlphas[2]!) (suf 3 ctx.m1))))
      from mleEval_foldFirst3 _ _ _ wt0 (suf 3 ctx.m1)]
    rw [← hfpIdx.1, ← hfpIdx.2.1, ← hfpIdx.2.2.1]
    exact congrArg (Multilinear.mleEval wt0) (hcons3 0 ctx.m1)
  rw [hw4]
  dsimp only [wt3]; rw [mleEval_whirWeightShift, hw3]
  dsimp only [wt2]; rw [mleEval_whirWeightShift, hw2]
  dsimp only [wt1]; rw [mleEval_whirWeightShift, hw1]
  dsimp only [wt0]
  rw [mleEval_whirWeight0]
  -- Expand executable `td.termW` via `evalGluedWeight_refines`, `td.hbaseW`, `eqEval_refines`
  have hglRef := (evalGluedWeight_refines td.htermW).2
  have heqRef := eqEval_refines td.heq
  have hbaseW : GoldilocksExt5.toModel td.baseW =
      eqPoly ctx.evalPt (suf 0 ctx.m0) +
      GoldilocksExt5.toModel combRand *
        (∏ j : Fin ctx.m0, (((1 : Fp5Model) - suf 0 ctx.m0 j) + suf 0 ctx.m0 j *
          (GoldilocksExt5.toModel (baseOods[0]!).1) ^ (2 ^ j.val))) +
      (GoldilocksExt5.toModel combRand) ^ 2 *
        (∏ j : Fin ctx.m0, (((1 : Fp5Model) - suf 0 ctx.m0 j) + suf 0 ctx.m0 j *
          (GoldilocksExt5.toModel (baseOods[1]!).1) ^ (2 ^ j.val))) := by
    rw [td.hbaseW, heqRef.2]
    have heqPt : eqPoly (fun i : Fin evalPoint.size => GoldilocksExt5.toModel evalPoint[i.val])
        (fun i : Fin evalPoint.size => GoldilocksExt5.toModel (fullPoint[i.val]'(by omega))) =
        eqPoly ctx.evalPt (suf 0 ctx.m0) := by
      unfold eqPoly
      rw [← Equiv.prod_comp (finCongr hevalSz.symm)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [finCongr_apply, Fin.val_cast, ← getElem!_pos evalPoint i.val (by omega), hevalPt i]
      dsimp only [suf]; simp [getElem!_pos fullPoint i.val (by omega)]
    have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
    have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
    have hboSum : ∑ i : Fin baseOods.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
          GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval baseOods[i.val].1 fullPoint) =
        GoldilocksExt5.toModel combRand *
          (∏ j : Fin ctx.m0, (((1 : Fp5Model) - suf 0 ctx.m0 j) + suf 0 ctx.m0 j *
            (GoldilocksExt5.toModel (baseOods[0]!).1) ^ (2 ^ j.val))) +
        (GoldilocksExt5.toModel combRand) ^ 2 *
          (∏ j : Fin ctx.m0, (((1 : Fp5Model) - suf 0 ctx.m0 j) + suf 0 ctx.m0 j *
            (GoldilocksExt5.toModel (baseOods[1]!).1) ^ (2 ^ j.val))) := by
      rw [← Equiv.sum_comp (finCongr hboSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, hbo0E, hbo1E]
      have hexAll : fullPoint = fullPoint.extract 0 fullPoint.size := by
        apply Array.ext
        · simp
        · intro i hi1 hi2; simp
      conv_lhs => rw [hexAll]
      rw [univW_extract_eq fullPoint 0 ctx.m0 hfp0, univW_extract_eq fullPoint 0 ctx.m0 hfp0]
    rw [heqPt, hboSum, add_assoc]
  let glTerm : GluedClaim → Fp5Model := fun g =>
    GoldilocksExt5.toModel g.scalar *
      GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval g.point
        (fullPoint.extract g.foldStart fullPoint.size))
  have hglSplit :
      (∑ i : Fin ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded).size,
        glTerm ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded)[i.val]) =
      (∑ i : Fin rd0.gluedAdded.size, glTerm rd0.gluedAdded[i.val]) +
      (∑ i : Fin rd1.gluedAdded.size, glTerm rd1.gluedAdded[i.val]) +
      (∑ i : Fin rd2.gluedAdded.size, glTerm rd2.gluedAdded[i.val]) := by
    rw [fin_sum_append_arr (f := glTerm), fin_sum_append_arr (f := glTerm)]
  rw [hglRef, hbaseW]
  change _ = _ + ∑ i : Fin ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded).size,
    glTerm ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded)[i.val]
  rw [hglSplit]
  dsimp only [glTerm]
  have hs0 := gluedRound_sum_eq (m := ctx.m1) rd0 fullPoint (by rw [hk3Act]; exact hfp1) ho0 hfq0 qPts0 hq0
  have hs1 := gluedRound_sum_eq (m := ctx.m2) rd1 fullPoint (by rw [hk3Act]; exact hfp2) ho1 hfq1 qPts1 hq1
  have hs2 := gluedRound_sum_eq (m := ctx.m3) rd2 fullPoint (by rw [hk3Act]; exact hfp3) ho2 hfq2 qPts2 hq2
  rw [hs0, hs1, hs2]
  dsimp only [suf]
  simp only [hk3Act, show (3 : ℕ) + 3 = 6 from rfl, show (6 : ℕ) + 3 = 9 from rfl]
  ring

/-! ### Stage 5: Terminal Sumcheck Induction `j = 0..fln` (`whirTerm_peel`) -/

/-- **Stage 5 (`whirTerm_peel`):**
Forward induction on `dbTermState ctx D j` (`j = 0..ctx.fln`) + base equality `claimFin = termW * resEval`
at `j = ctx.fln` + backward induction via `¬ whirTermBadAt` → `ts0.claim = whirClaimSum ts0.wt ts0.poly`! -/
private theorem whirTerm_peel
    {ctx : WhirQromCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBad ctx D)
    {st25 : Digest64} {ts0 : TermScState ctx.fln}
    {curIn : TwoCursor} {chIn : V7Challenger} {evalPoint : Array GoldilocksExt5}
    {claimIn : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {combRand : GoldilocksExt5} {allFolds : Array GoldilocksExt5}
    {glued : Array GluedClaim} {residual : Array GoldilocksExt5}
    (hStartDb : dbTermStart ctx D st25 = some ts0)
    (hmIn : ChMeta chIn 25 st25 ByteArray.empty)
    (hPoly0 : ts0.poly = polyTable ctx.fln (polyOfArrayExt5 residual))
    (hCl0 : ts0.claim = GoldilocksExt5.toModel claimIn)
    (td : WhirTermData (whirOracleOfDb D) ctx.pAct curIn chIn evalPoint claimIn baseOods combRand
      allFolds glued residual)
    (kt : TermKeysInDb D ctx.pAct curIn chIn evalPoint claimIn baseOods combRand
      allFolds glued residual td)
    (hWAlign : Multilinear.mleEval ts0.wt (arrayToFinExt5 ctx.fln td.tail) =
      GoldilocksExt5.toModel td.termW) :
    ts0.claim = whirClaimSum ts0.wt ts0.poly := by
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAt ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDb D
  have hflnDef : ctx.pAct.logFinalPolyLen = ctx.fln := rfl
  have hflnLe9 := hctx.flnLe9
  let tailSuf : (j : ℕ) → Fin (ctx.fln - j) → Fp5Model := fun j i =>
    GoldilocksExt5.toModel td.tail[j + i.val]!
  let tsAt : (j : ℕ) → TermScState (ctx.fln - j) :=
    termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail
  -- Forward induction: align `dbTermState`, `ChMeta`, `claim`, `mleEval wt`, `mleEval poly`, and `¬ scStepBad`
  have hFwd : ∀ j (hj : j ≤ ctx.fln),
      dbTermState ctx D j (kt.chsSc ⟨j, by omega⟩).state = some (tsAt j) ∧
      ChMeta (kt.chsSc ⟨j, by omega⟩) (25 + j.toUInt64) (kt.chsSc ⟨j, by omega⟩).state ByteArray.empty ∧
      (tsAt j).claim = GoldilocksExt5.toModel (kt.sigmasSc ⟨j, by omega⟩) ∧
      Multilinear.mleEval (tsAt j).wt (tailSuf j) =
        Multilinear.mleEval ts0.wt (arrayToFinExt5 ctx.fln td.tail) ∧
      Multilinear.mleEval (tsAt j).poly (tailSuf j) =
        Multilinear.mleEval ts0.poly (arrayToFinExt5 ctx.fln td.tail) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) = 0 := Fin.ext rfl
      rw [h0, kt.hSc0.2.1, kt.hSc0.2.2.2.1]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold dbTermState; rw [hmIn.2.2.2.1, hStartDb]; rfl
      · simpa [hmIn.2.2.2.1] using hmIn
      · dsimp only [tsAt, termScStateAt]; rw [castTermScState_claim]; exact hCl0
      · dsimp only [tsAt, termScStateAt]; rw [mleEval_castTerm_wt]; congr 1; funext i
        simp [tailSuf, arrayToFinExt5]
      · dsimp only [tsAt, termScStateAt]; rw [mleEval_castTerm_poly]; congr 1; funext i
        simp [tailSuf, arrayToFinExt5]
    | succ j ih =>
      intro hj1
      have hj : j < ctx.fln := by omega
      obtain ⟨hDbPrev, hmPrev, hClPrev, hWtPrev, hPolyPrev⟩ := ih (by omega)
      let jf : Fin ctx.pAct.logFinalPolyLen := ⟨j, by omega⟩
      obtain ⟨ySc, yAbs, hDSc, hDAbs, hmNext⟩ := kt.hScDb jf
      obtain ⟨_, _, _, hsc_s, hsc_e⟩ := kt.hScStep jf
      have hcastEq : jf.castSucc = (⟨j, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      have hsuccEq : jf.succ = (⟨j + 1, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      rw [hcastEq] at hDAbs hsc_s hsc_e
      rw [hsuccEq] at hmNext hsc_s hsc_e
      have h25j : (25 : UInt64) + j.toUInt64 + 1 = (25 : UInt64) + (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        have : j < 9 := by omega
        simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have h26j : (26 + j).toUInt64 = (25 : UInt64) + (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        have : j < 9 := by omega
        simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have htn : ((25 : UInt64) + (j + 1).toUInt64).toNat = 26 + j := by
        have : j < 9 := by omega
        simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have hrAbs : isWhirAbsSqzRound ((25 : UInt64) + (j + 1).toUInt64) = true := by
        unfold isWhirAbsSqzRound
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, htn]
        exact Or.inr ⟨by omega, by omega⟩
      have hdSc : H.hashBytes .whirSumcheck (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)) = ySc 0 :=
        whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDSc
      have hPreSc := dbPreimageSc_of_noCol hNoCol hDSc
      have hmObs : ChMeta (observeTaggedWith H (kt.chsSc ⟨j, by omega⟩) .whirSumcheck
            (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)))
          (25 + j.toUInt64) (kt.chsSc ⟨j, by omega⟩).state (digest64Bytes (ySc 0)) := by
        unfold observeTaggedWith; rw [hdSc]; exact observeDigest64_meta_empty hmPrev (ySc 0)
      obtain ⟨_, hal⟩ := chFlushWith_aligned_abs hNoCol hmObs
        (by rw [digest64Bytes_size]; decide) (h25j.symm ▸ hrAbs)
        (absorbMsg_digest64_size_le ((25 + j.toUInt64) + 1) _ _) (by rw [h25j]; exact hDAbs)
      have hNoTermBad : ¬ whirTermBadAt ctx D j (kt.chsSc ⟨j, by omega⟩).state (digest64Bytes (ySc 0)) yAbs := by
        intro hb
        refine hNoKey _ yAbs hDAbs (Or.inl ⟨_, (25 : UInt64) + (j + 1).toUInt64,
          (kt.chsSc ⟨j, by omega⟩).state, digest64Bytes (ySc 0), rfl,
          by simp [jf, BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))))))))))))))))⟩)
        have hsub : ((25 : UInt64) + (j + 1).toUInt64).toNat - 26 = j := by omega
        rwa [hsub]
      have hNoHit : ¬ xofHit1 (xofWords fun i : Fin 24 => yAbs i.succ) fun αM =>
          let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) (tsAt j)
          scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X]) (fun _ => ts.poly) ts.wt
            ts.claim (GoldilocksExt5.toModel (kt.c0s jf)) (GoldilocksExt5.toModel (kt.c2s jf)) αM :=
        fun hh => hNoTermBad ⟨hj, ySc 0, tsAt j, kt.c0s jf, kt.c2s jf,
          decodeDigest64_digest64Bytes _, hDbPrev, hPreSc, hh⟩
      obtain ⟨p, x, hsc, _⟩ := xofHit1_not_elim hNoHit
      have hαEq := (sampleChallengeExt5With_eq_of_aligned_some hal hsc hsc_s).1
      have hNextDb : dbTermState ctx D (j + 1) (yAbs 0) = some (tsAt (j + 1)) := by
        unfold dbTermState
        rw [dite_eq_left hj, dbAbsorbInfo_of_noCol hNoCol hDAbs, Option.bind_some]; dsimp only [jf]
        rw [h26j, ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
          hDbPrev, Option.bind_some, hPreSc, Option.bind_some]
        rw [hsc, Option.map_some]; dsimp only; rw [← hαEq]
        dsimp only [jf]
        rw [show tsAt (j + 1) = _ from termScStateAt_succ ts0 kt.c0s kt.c2s td.tail hj]
        rfl
      have hConsPt :
          Fin.cons (GoldilocksExt5.toModel td.tail[j]!) (tailSuf (j + 1)) ∘
            finCongr (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) =
          tailSuf j := by
        funext i
        dsimp only [Function.comp_apply]
        generalize hhi : finCongr (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) i = hi
        revert hhi
        refine Fin.cases (fun hhi => ?_) (fun i' hhi => ?_) hi
        · have hi0 : i.val = 0 := by simpa using congrArg Fin.val hhi
          simp [tailSuf, hi0]
        · have hiS : i.val = i'.val + 1 := by simpa using congrArg Fin.val hhi
          simp only [Fin.cons_succ, tailSuf, hiS]
          rw [show j + 1 + i'.val = j + (i'.val + 1) by omega]
      have hTsSucc : tsAt (j + 1) =
          termScStepOpt (castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) (tsAt j))
            (kt.c0s ⟨j, hj⟩) (kt.c2s ⟨j, hj⟩) td.tail[j]! :=
        termScStateAt_succ ts0 kt.c0s kt.c2s td.tail hj
      refine ⟨by rw [hmNext.2.2.2.1]; exact hNextDb,
        by rw [hmNext.2.2.2.1]; exact hmNext, ?_, ?_, ?_⟩
      · rw [hTsSucc]; unfold termScStepOpt; dsimp only
        rw [castTermScState_claim, hClPrev, hsc_e, sumcheckEvalDeg2_refines]
      · rw [hTsSucc, termScStepOpt_mleEval_wt, mleEval_castTerm_wt, hConsPt]; exact hWtPrev
      · rw [hTsSucc, termScStepOpt_mleEval_poly, mleEval_castTerm_poly, hConsPt]; exact hPolyPrev
  -- Base case at `j = ctx.fln`: `tsAt ctx.fln` lives on `Fin 0 → Bool`
  have hBase : (tsAt ctx.fln).claim = whirClaimSum (tsAt ctx.fln).wt (tsAt ctx.fln).poly := by
    obtain ⟨_, _, hClF, hWtF, hPolyF⟩ := hFwd ctx.fln le_rfl
    have hLast : (⟨ctx.fln, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) =
        Fin.last ctx.pAct.logFinalPolyLen := Fin.ext rfl
    rw [hLast, kt.hSc0.2.2.2.2] at hClF
    have h0mle : ∀ (f : (Fin (ctx.fln - ctx.fln) → Bool) → Fp5Model)
        (pt : Fin (ctx.fln - ctx.fln) → Fp5Model),
        Multilinear.mleEval f pt = f (fun i => absurd i.isLt (by omega)) := fun f pt => by
      let _ : Unique (Fin (ctx.fln - ctx.fln) → Bool) :=
        { default := fun i => absurd i.isLt (by omega),
          uniq := fun g => funext fun i => absurd i.isLt (by omega) }
      unfold Multilinear.mleEval eqPoly
      rw [Fintype.sum_unique]
      have hemp : (Finset.univ : Finset (Fin (ctx.fln - ctx.fln))) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i _ => absurd i.isLt (by omega)
      rw [hemp, Finset.prod_empty, mul_one]; rfl
    have h0sum : whirClaimSum (tsAt ctx.fln).wt (tsAt ctx.fln).poly =
        (tsAt ctx.fln).wt (fun i => absurd i.isLt (by omega)) *
        (tsAt ctx.fln).poly (fun i => absurd i.isLt (by omega)) := by
      let _ : Unique (Fin (ctx.fln - ctx.fln) → Bool) :=
        { default := fun i => absurd i.isLt (by omega),
          uniq := fun g => funext fun i => absurd i.isLt (by omega) }
      unfold whirClaimSum; rw [Fintype.sum_unique]; rfl
    have hResEval := mleEval_refines td.hresEval
    have hPolyEval : Multilinear.mleEval ts0.poly (arrayToFinExt5 ctx.fln td.tail) =
        GoldilocksExt5.toModel td.resEval := by
      rw [hPoly0, hResEval.2]
      have hcong : ∀ (a b : ℕ) (h : a = b) (P : Fp5Model[X]) (u : Fin a → Fp5Model) (v : Fin b → Fp5Model),
          (∀ i : Fin a, u i = v (finCongr h i)) →
          Multilinear.mleEval (polyTable a P) u = Multilinear.mleEval (polyTable b P) v := by
        intro a b h; subst h; intro P u v huv; congr 1; funext i; exact huv i
      exact hcong ctx.fln td.tail.size kt.hTailSz.symm _ _ _ fun i => by
        simp [arrayToFinExt5, getElem!_pos td.tail i.val (by rw [kt.hTailSz]; exact i.isLt)]
        rfl
    rw [h0mle] at hWtF hPolyF
    rw [h0sum, hWtF, hPolyF, hWAlign, hPolyEval, hClF, td.hcheck]
    change GoldilocksExt5.toModel (td.termW * td.resEval) = _
    exact GoldilocksExt5.toModel_mul _ _
  -- Backward induction `j = ctx.fln .. 0` via `¬ whirTermBadAt`
  have hBwd : ∀ d (hd : d ≤ ctx.fln),
      (tsAt (ctx.fln - d)).claim = whirClaimSum (tsAt (ctx.fln - d)).wt (tsAt (ctx.fln - d)).poly := by
    intro d
    induction d with
    | zero => intro _; simpa using hBase
    | succ d ih =>
      intro hd
      set j := ctx.fln - (d + 1)
      have hj : j < ctx.fln := by omega
      have hj1 : j + 1 = ctx.fln - d := by omega
      have hNext := ih (by omega)
      rw [← hj1] at hNext
      obtain ⟨hDbPrev, hmPrev, _, _, _⟩ := hFwd j (by omega)
      let jf : Fin ctx.pAct.logFinalPolyLen := ⟨j, by omega⟩
      obtain ⟨ySc, yAbs, hDSc, hDAbs, _⟩ := kt.hScDb jf
      obtain ⟨_, _, _, hsc_s, _⟩ := kt.hScStep jf
      have hcastEq : jf.castSucc = (⟨j, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      have hsuccEq : jf.succ = (⟨j + 1, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      rw [hcastEq] at hDAbs hsc_s
      rw [hsuccEq] at hsc_s
      have h25j : (25 : UInt64) + j.toUInt64 + 1 = (25 : UInt64) + (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        have : j < 9 := by omega
        simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have htn : ((25 : UInt64) + (j + 1).toUInt64).toNat = 26 + j := by
        have : j < 9 := by omega
        simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have hrAbs : isWhirAbsSqzRound ((25 : UInt64) + (j + 1).toUInt64) = true := by
        unfold isWhirAbsSqzRound
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, htn]
        exact Or.inr ⟨by omega, by omega⟩
      have hdSc : H.hashBytes .whirSumcheck (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)) = ySc 0 :=
        whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDSc
      have hPreSc := dbPreimageSc_of_noCol hNoCol hDSc
      have hmObs : ChMeta (observeTaggedWith H (kt.chsSc ⟨j, by omega⟩) .whirSumcheck
            (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)))
          (25 + j.toUInt64) (kt.chsSc ⟨j, by omega⟩).state (digest64Bytes (ySc 0)) := by
        unfold observeTaggedWith; rw [hdSc]; exact observeDigest64_meta_empty hmPrev (ySc 0)
      obtain ⟨_, hal⟩ := chFlushWith_aligned_abs hNoCol hmObs
        (by rw [digest64Bytes_size]; decide) (h25j.symm ▸ hrAbs)
        (absorbMsg_digest64_size_le ((25 + j.toUInt64) + 1) _ _) (by rw [h25j]; exact hDAbs)
      have hNoTermBad : ¬ whirTermBadAt ctx D j (kt.chsSc ⟨j, by omega⟩).state (digest64Bytes (ySc 0)) yAbs := by
        intro hb
        refine hNoKey _ yAbs hDAbs (Or.inl ⟨_, (25 : UInt64) + (j + 1).toUInt64,
          (kt.chsSc ⟨j, by omega⟩).state, digest64Bytes (ySc 0), rfl,
          by simp [jf, BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))))))))))))))))⟩)
        have hsub : ((25 : UInt64) + (j + 1).toUInt64).toNat - 26 = j := by omega
        rwa [hsub]
      let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) (tsAt j)
      have hNoHit : ¬ xofHit1 (xofWords fun i : Fin 24 => yAbs i.succ) fun αM =>
          scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X]) (fun _ => ts.poly) ts.wt
            ts.claim (GoldilocksExt5.toModel (kt.c0s jf)) (GoldilocksExt5.toModel (kt.c2s jf)) αM :=
        fun hh => hNoTermBad ⟨hj, ySc 0, tsAt j, kt.c0s jf, kt.c2s jf,
          decodeDigest64_digest64Bytes _, hDbPrev, hPreSc, hh⟩
      obtain ⟨p, x, hsc, hNoSc'⟩ := xofHit1_not_elim hNoHit
      have hαEq := (sampleChallengeExt5With_eq_of_aligned_some hal hsc hsc_s).1
      have hNoSc : ¬ scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X])
          (fun _ => ts.poly) ts.wt ts.claim
          (GoldilocksExt5.toModel (kt.c0s jf)) (GoldilocksExt5.toModel (kt.c2s jf))
          (GoldilocksExt5.toModel td.tail[j]!) := by rw [hαEq]; exact hNoSc'
      have hTsSucc := termScStateAt_succ ts0 kt.c0s kt.c2s td.tail hj
      change (termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail (j + 1)).claim =
        whirClaimSum (termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail (j + 1)).wt
          (termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail (j + 1)).poly at hNext
      rw [hTsSucc] at hNext
      unfold termScStepOpt at hNext
      have htsEq : ts.claim = whirClaimSum ts.wt ts.poly := by
        by_contra hne
        exact hNoSc ⟨0, Finset.mem_singleton_self 0, hne, hNext⟩
      dsimp only [ts] at htsEq
      rwa [castTermScState_claim, whirClaimSum_castTerm] at htsEq
  have h0 := hBwd ctx.fln le_rfl
  rw [Nat.sub_self] at h0
  dsimp only [tsAt, termScStateAt] at h0
  rwa [castTermScState_claim, whirClaimSum_castTerm] at h0

/-! ### Shared Rounds 1..3 + Terminal Sumcheck Composition Helper -/

/-- Composes Rounds `1, 2, 3` and Terminal Sumcheck (`j = 0..fln`) from `dbR8Entry = some e1`
to deduce `∃ P₁ ∈ L₁, e1.claim = whirClaimSum e1.wt (polyTable ctx.m1 P₁)`! -/
private theorem whirRounds1ToTerm_implies_r1Entry
    {ctx : WhirQromCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBad ctx D)
    {evalPoint : Array GoldilocksExt5}
    (hevalSz : evalPoint.size = ctx.m0)
    (hevalPt : ∀ i : Fin ctx.m0, GoldilocksExt5.toModel evalPoint[i.val]! = ctx.evalPt i)
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} (hboSz : baseOods.size = 2)
    {combRand : GoldilocksExt5}
    {c0 : TwoCursor} {ch0 : V7Challenger} {cl0 : GoldilocksExt5} {r0 : Digest64}
    {bg : GoldilocksExt5} {zOpt : Option GoldilocksExt5}
    (rd0 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 0 c0 ch0 cl0 r0 bg zOpt
      ctx.rc0.numQueries ctx.pAct.foldingFactor)
    (rd1 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 1 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot
      bg zOpt ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
    (rd2 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 2 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot
      bg zOpt ctx.rc2.numQueries
      (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
    (rd3 : WhirFinalRoundData (whirOracleOfDb D) ctx.pAct 3 rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot
      ctx.rc3.numQueries)
    (td : WhirTermData (whirOracleOfDb D) ctx.pAct rd3.c5 rd3.t5 evalPoint rd3.claimOut baseOods
      combRand (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
      ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual)
    (k0 : InterRoundKeysInDb D ctx.pAct 0 2 c0 ch0 cl0 r0 bg zOpt ctx.rc0.numQueries
      ctx.pAct.foldingFactor rd0)
    (k1 : InterRoundKeysInDb D ctx.pAct 1 8 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot bg zOpt
      ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd1)
    (k2 : InterRoundKeysInDb D ctx.pAct 2 14 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot bg zOpt
      ctx.rc2.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd2)
    (k3 : FinalRoundKeysInDb D ctx.pAct rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot ctx.rc3.numQueries rd3)
    (kt : TermKeysInDb D ctx.pAct rd3.c5 rd3.t5 evalPoint rd3.claimOut baseOods combRand
      (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
      ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual td)
    {e1 : RoundEntryState ctx.m1} {qPts0 : Fin ctx.rc0.numQueries → Fp5Model}
    (he1Db : dbR8Entry ctx D (k0.yAbsPow 0) = some e1)
    (he1Root : e1.root = rd0.nextRoot)
    (he1Cl : e1.claim = GoldilocksExt5.toModel rd0.claimOut)
    (he1Wt : e1.wt = whirWeightShift
      (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[1]!)
          (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[0]!)
            (whirWeight0 ctx.evalPt (GoldilocksExt5.toModel combRand)
              (GoldilocksExt5.toModel (baseOods[0]!).1)
              (GoldilocksExt5.toModel (baseOods[1]!).1)))))
      (GoldilocksExt5.toModel rd0.shiftRand)
      (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)
      (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) qPts0)
    (hq0 : ∀ j, qPts0 j = GoldilocksExt5.toModel (rd0.foldedQueries[j.val]!).1)
    (ho0 : rd0.nextOod.size = 2) (hfq0 : rd0.foldedQueries.size = ctx.rc0.numQueries) :
    ∃ P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 e1.root,
      e1.claim = whirClaimSum e1.wt (polyTable ctx.m1 P₁) := by
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAt ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  -- Round 1 (`r = 9..14`)
  obtain ⟨e2, qPts1, he2Db, he2Root, he2Cl, he2Wt, hq1, ho1, hfq1, hPeel1⟩ :=
    whirInterRound_step (k := 1) (kNext := 2) (mOut := ctx.m2) (rBase := 8) hctx hNoCol
      (by decide) hctx.d2Eq hctx.d1Div8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun stP d y hD hb => hNoKey _ y hD (Or.inl ⟨_, 9, stP, digest64Bytes d, rfl,
        by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))))⟩))
      (fun stP d y hD hb => hNoKey _ y hD (Or.inl ⟨_, 10, stP, digest64Bytes d, rfl,
        by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))))))⟩))
      (fun stP d y hD hb => hNoKey _ y hD (Or.inl ⟨_, 11, stP, digest64Bytes d, rfl,
        by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))))))⟩))
      (fun stP d y hD hb => hNoKey _ y hD (Or.inl ⟨_, 12, stP, digest64Bytes d, rfl,
        by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))))))))⟩))
      (fun nonce stP y hD ⟨info, hi, hir⟩ hb => hNoKey _ y hD (Or.inr ⟨_, nonce, stP, rfl,
        by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
        ⟨info, hi, Or.inr (Or.inl ⟨hir, hb⟩)⟩⟩))
      he1Db k0.hMetaOut he1Root he1Cl rd1 k1
  -- Round 2 (`r = 15..20`)
  obtain ⟨e3, qPts2, he3Db, he3Root, he3Cl, he3Wt, hq2, ho2, hfq2, hPeel2⟩ :=
    whirInterRound_step (k := 2) (kNext := 3) (mOut := ctx.m3) (rBase := 14) hctx hNoCol
      (by decide) hctx.d3Eq hctx.d2Div8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun stP d y hD hb => hNoKey _ y hD (Or.inl ⟨_, 15, stP, digest64Bytes d, rfl,
        by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))))))))⟩))
      (fun stP d y hD hb => hNoKey _ y hD (Or.inl ⟨_, 16, stP, digest64Bytes d, rfl,
        by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))))))))))⟩))
      (fun stP d y hD hb => hNoKey _ y hD (Or.inl ⟨_, 17, stP, digest64Bytes d, rfl,
        by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))))))))))⟩))
      (fun stP d y hD hb => hNoKey _ y hD (Or.inl ⟨_, 18, stP, digest64Bytes d, rfl,
        by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))))))))))))⟩))
      (fun nonce stP y hD ⟨info, hi, hir⟩ hb => hNoKey _ y hD (Or.inr ⟨_, nonce, stP, rfl,
        by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
        ⟨info, hi, Or.inr (Or.inr (Or.inl ⟨hir, hb⟩))⟩⟩))
      he2Db k1.hMetaOut he2Root he2Cl rd2 k2
  -- Round 3 (`r = 21..25`)
  obtain ⟨ts0, hStartDb, hts0Wt, hts0Poly, hts0Cl, hPeel3⟩ :=
    whirFinalRound_step hctx hNoBad he3Db k2.hMetaOut he3Root he3Cl rd3 k3
  -- Terminal Weight Alignment + Terminal Sumcheck Peel (`j = 0..fln`)
  have hWAlign : Multilinear.mleEval ts0.wt (arrayToFinExt5 ctx.fln td.tail) =
      GoldilocksExt5.toModel td.termW := by
    have hw := whirTermWeight_align hctx hevalSz hevalPt hboSz rd0 rd1 rd2 rd3 td
      k0.hScLen k1.hScLen k2.hScLen k3.hScLen kt.hTailSz
      ho0 ho1 ho2 hfq0 hfq1 hfq2 qPts0 qPts1 qPts2 hq0 hq1 hq2
    rw [hts0Wt, he3Wt, he2Wt, he1Wt]
    exact hw
  have hTermCl : ts0.claim = whirClaimSum ts0.wt ts0.poly :=
    whirTerm_peel hctx hNoBad hStartDb k3.hMetaOut hts0Poly hts0Cl td kt hWAlign
  -- Compose Backward Peels: Terminal → Round 3 → Round 2 → Round 1!
  obtain ⟨P3, hP3L, hP3Cl⟩ := hPeel3 hTermCl
  obtain ⟨P2, hP2L, hP2Cl⟩ := hPeel2 ⟨P3, hP3L, hP3Cl⟩
  exact hPeel1 ⟨P2, hP2L, hP2Cl⟩

/-! ## 5. Full 4-Round + Terminal Forgery-Implies-Bad Reductions (`Transparent` & `ZK`) -/

/-- **Full 4-Round + Terminal Causal Reduction (Transparent Mode):**
If `AllQueriesInDb H D (whirVerComp ctx (proofOf a))` and `WhirForgeTransparent ctx proofOf (a, D)`,
then `WhirDbBad ctx D` — covering ALL Rounds `0..3` and Terminal Sumcheck forgeries! -/
theorem whirForgeTransparent_implies_bad_of_allQueries {A : Type*}
    {ctx : WhirQromCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .transparent)
    (proofOf : A → ByteArray) (a : A) (D : WhirQromX → Option WhirQromY)
    (hAll : ∃ H : WhirQromX → WhirQromY, AllQueriesInDb H D (whirVerComp ctx (proofOf a)))
    (hf : WhirForgeTransparent ctx proofOf (a, D)) :
    WhirDbBad ctx D := by
  by_contra hNoBad
  obtain ⟨H_or, hAllH⟩ := hAll
  obtain ⟨root0', hpr0, hacc, hNoOpen⟩ := hf
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAt ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDb D
  obtain ⟨_, _, hevalSz, htargSz, _⟩ := verifyTransparentMultiWith_guards_full hacc
  obtain ⟨cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0, batchGamma, baseOods, combRand,
    y1, yO0, yO1, y2, hcur0, hr0Read, hy1, hDO0, hDO1, hD2, _, hgamma, hoods0, hcomb, hcl0Eq,
    rd0, rd1, rd2, rd3, td, ⟨k0⟩, ⟨k1⟩, ⟨k2⟩, ⟨k3⟩, ⟨kt⟩⟩ :=
    whirVerComp_records_all_keys_transparent hNoCol hctx hmode hacc hAllH
  have hroot0Eq : root0 = root0' := by
    unfold proofRoot0 at hpr0; rw [← hcur0, hr0Read, Option.map_some] at hpr0
    exact Option.some.inj hpr0
  subst hroot0Eq
  have hpActEq : ctx.pAct = ctx.p := by unfold WhirQromCtx.pAct; rw [hmode]
  rw [hctx.ood2] at hoods0
  -- (1) Round 1 causal alignment (`r = 1`: `batchGamma, ood0Pt0, ood0Pt1`)
  set ch0 := initWhirChallengerMultiWith H ctx.p ctx.evalPointArr ctx.targetsArr
  have hm0 : ChMeta ch0 0 ch0.state ByteArray.empty := chInitWith_meta H _
  have hm_r0 : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hmFl1, hal1⟩ := chFlushWith_aligned_abs hNoCol hm_r0
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 1 _ _) hy1
  have hNoR1 : ¬ whirR1TransBad ctx D (digest64Bytes root0) y1 := fun hb =>
    hNoKey _ y1 hy1 (Or.inl ⟨_, 1, ch0.state, digest64Bytes root0, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inl ⟨rfl, Or.inl ⟨hmode, hb⟩⟩⟩)
  have hNoR1Body : ¬ (xofScanThreeExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = none ∨
      xofHit1 (xofWords fun i : Fin 24 => y1 i.succ) fun γM =>
        colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
          (dbExtractTransCols D ctx.p root0) γM ∨
        colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
          (dbExtractTransCols D ctx.p root0) ctx.evalPt ctx.targets γM) := fun hb =>
    hNoR1 ⟨root0, decodeDigest64_digest64Bytes _, hb⟩
  obtain ⟨p1a, γ1, p1b, z00_1, p1c, z01_1, hsc1a, hsc1c, hsc1e, hsc1⟩ :=
    xofScanThreeExt5_of_ne_none (fun hn => hNoR1Body (Or.inl hn))
  obtain ⟨hγEq, hal1b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1a hgamma
  have hm1 : ChMeta ch2 1 (y1 0) ByteArray.empty := sampleChallengeExt5With_meta hmFl1 hgamma
  obtain ⟨hboSz, chs0_1, _, _, h010, _, _, _, _, h01st, _⟩ := readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  have hfl1b : chFlushWith H (chs0_1 0) = chs0_1 0 := by rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
  have hs00 := h01st 0
  change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hs00
  rw [← hbo0E] at hs00
  obtain ⟨hz00Eq, hal1c⟩ := sampleChallengeExt5With_eq_of_aligned_some (by rw [hfl1b, h010]; exact hal1b) hsc1c hs00
  have hfl1c : chFlushWith H (chs0_1 1) = chs0_1 1 := by
    have hm1b := sampleChallengeExt5With_meta (by rw [hfl1b, h010]; exact hm1) hs00
    unfold chFlushWith; simp [hm1b.2.2.2.2]
  have hs01 := h01st 1
  change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hs01
  rw [← hbo1E] at hs01
  have hz01Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1c]) hsc1e hs01).1
  let r1 : R1State := ⟨root0, none, none, batchGamma, (baseOods[0]!).1, (baseOods[1]!).1⟩
  have hr1Db : dbR1OfSt ctx D (y1 0) = some r1 :=
    dbR1OfSt_eq_trans hmode (dbAbsorbInfo_of_noCol hNoCol hy1) (hγEq ▸ hz00Eq ▸ hz01Eq ▸ hsc1)
  have hNoColMca : ¬ colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo 20 (dbExtractTransCols D ctx.p root0)
      (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1a, γ1, hsc1a, Or.inl (hγEq ▸ hb)⟩))
  have hNoColCl : ¬ colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo 20 (dbExtractTransCols D ctx.p root0)
      ctx.evalPt ctx.targets (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1a, γ1, hsc1a, Or.inr (hγEq ▸ hb)⟩))
  -- (2) Align `claim0` and Round-0 folded queries
  have hcl0' : GoldilocksExt5.toModel claim0 =
      r1.batchedClaim ctx +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
    rw [hcl0Eq]
    have hbt : ∑ c : Fin ctx.targetsArr.size,
        GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val =
        r1.batchedClaim ctx := by
      unfold R1State.batchedClaim WhirQromCtx.targets arrayToFinExt5; dsimp only [r1]
      have ht20 : ctx.targetsArr.size = 20 := htargSz.trans hctx.numCols20
      rw [← Equiv.sum_comp (finCongr ht20.symm)]
      refine Finset.sum_congr rfl fun c _ => by
        simp only [finCongr_apply, Fin.val_cast, getElem!_pos ctx.targetsArr c.val (by omega)]
    have ho0 : ∑ i : Fin baseOods.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) * GoldilocksExt5.toModel baseOods[i.val].2 =
        GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
        (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr hboSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, hbo0E, hbo1E]
    rw [hbt, ho0]; ring
  have hlogL0 : ctx.p.roundLeaves 0 = ctx.logLeaves0 := by unfold WhirQromCtx.logLeaves0; rw [hpActEq]
  have hlogD0 : ctx.p.roundDomain 0 = ctx.logDom0 := by unfold WhirQromCtx.logDom0; rw [hpActEq]
  have hfqAlign0 : ∀ i : Fin rd0.queries.size,
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩
      let w₀ := dbRound0Word ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx := by
    intro i
    obtain ⟨combinedVals, xLeaf, foldedPtBase, foldedVal, hdec0, hxLeaf, hfold, hfqEq⟩ :=
      rd0.hfqProps i.val i.isLt
    simp only [beq_self_eq_true, ↓reduceIte] at hdec0
    obtain ⟨cols, baseComb, hdec, hbc, hcvEq⟩ := hdec0
    have hk3Act : ctx.pAct.foldingFactor = 3 := by rw [hpActEq]; exact hctx.foldK3
    have h2k : 2 ^ ctx.pAct.foldingFactor = 8 := by rw [hk3Act]; rfl
    rw [h2k] at hdec hbc
    rw [hcvEq] at hfold
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := k0.hOpenExt.2.2.1 i.val i.isLt
    simp only [beq_self_eq_true, ↓reduceIte, h2k] at hpSz
    have hsalt0 : ctx.p.zkSaltBytes = 0 := zkSaltBytes_eq_zero_of_transparent hctx.shapeOk hmode
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hpActEq, hctx.numCols20, hsalt0]
      simp only [whirMaxHashBytes, whirRound0Cols]; omega
    have hqiSome : rd0.queries[i.val]? = some rd0.queries[i.val] := Array.getElem?_eq_getElem i.isLt
    obtain ⟨hRecLf, hRecNd⟩ := k0.hMkDb i.val rd0.queries[i.val] lf hlfSz hqiSome hor
    have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by rw [hpActEq, hmode]; decide
    have hleafDb : dbExtractMerkleLeaf D ctx.pAct.mode.leafDomain root0 ctx.logLeaves0 rd0.queries[i.val] =
        some (rd0.payloads[i.val]! ++ salt) := by
      rw [← hlfEq]
      exact dbExtractMerkleLeaf_of_prunedOpening hNoCol hLeafDomNe k0.hOpenExt.2.2.2
        hqiSome hor hlfSz hRecLf hRecNd
    have hcolsSz : cols.size = 20 :=
      decodeBaseColsLeaf_size (by simpa [whirRound0Cols, hpActEq, hctx.numCols20] using hdec)
    have hextr : cols.extract 0 ctx.pAct.numCols = cols := by
      apply Array.ext
      · simp [hpActEq, hctx.numCols20, hcolsSz]
      · intro m hm1 hm2; simp [Array.getElem_extract]
    rw [hextr] at hbc
    have hbcRef := combineBaseColsLeaf_refines hcolsSz hbc
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel baseComb[u.val]! =
          dbRound0Word ctx D r1
            (cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u) := by
      intro u; rw [hbcRef.2 u]; unfold dbRound0Word; rw [hmode]; dsimp only [r1]
      refine Finset.sum_congr rfl fun c _ => congrArg ((GoldilocksExt5.toModel batchGamma) ^ c.val * ·) ?_
      unfold dbExtractTransCols; rw [hlogD0, hlogL0]
      exact (dbExtractBaseCol_at_leaf (hctx.domEq 0) (hctx.domLe32 0)
        ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u (by rw [← hpActEq]; exact hleafDb)
        (by simpa [whirRound0Cols, hpActEq] using hpSz) (by rw [← hpActEq]; exact hsSz)
        (by simpa [whirRound0Cols, hpActEq] using hdec) c.val).symm
    have hxBase : xLeaf = cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 rd0.queries[i.val] := by
      have h1 := cosetLeafPoint_eq_some (logDom := ctx.logDom0) (logLeaves := ctx.logLeaves0)
        (by have : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0; omega)
        (hctx.domLe32 0)
        (show rd0.queries[i.val] < 2 ^ ctx.logLeaves0 from k0.hOpenExt.2.1 i.val i.isLt)
      rw [getElem!_pos rd0.queries i.val i.isLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rd0.roundAlphas = #[rd0.roundAlphas[0]!, rd0.roundAlphas[1]!, rd0.roundAlphas[2]!] := by
      apply Array.ext
      · simp [k0.hScLen]
      · intro m hm1 hm2
        have hlt3 : m < 3 := by simp at hm2; exact hm2
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rd0.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rd0.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rd0.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf baseComb (cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 rd0.queries[i.val])
        #[rd0.roundAlphas[0]!, rd0.roundAlphas[1]!, rd0.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (hctx.domEq 0) (hctx.domLe32 0)
      ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ (dbRound0Word ctx D r1) hvalsAg hfold3
    rw [hfqEq]
    exact ⟨hfAlign.1, by rw [goldilocksExt5_toModel_embed]; exact hfAlign.2⟩
  -- (3) Compose Stage 0 + Stages 1..5 (`whirRounds1ToTerm_implies_r1Entry`) → `(P₀, B₀)`!
  obtain ⟨e1, qPts0, he1Db, he1Root, he1Cl, he1Wt, hq0, ho0, hfq0, hPeel0⟩ :=
    whirRound0_forward_and_peel hctx hNoBad hr1Db hm1 hoods0 rfl rfl hcomb hDO0 hDO1 hD2 hcl0'
      rd0 k0 hfqAlign0
  have hm0Eq := hctx.m0_eq_trans hmode
  have hevalM0 : ctx.evalPointArr.size = ctx.m0 := hevalSz.trans hm0Eq.symm
  have hevalPt : ∀ i : Fin ctx.m0, GoldilocksExt5.toModel ctx.evalPointArr[i.val]! = ctx.evalPt i := fun i => by
    unfold WhirQromCtx.evalPt arrayToFinExt5; simp only [hmode]
  have hR1Entry := whirRounds1ToTerm_implies_r1Entry hctx hNoBad hevalM0 hevalPt hboSz
    rd0 rd1 rd2 rd3 td k0 k1 k2 k3 kt he1Db he1Root he1Cl he1Wt hq0 ho0 hfq0
  obtain ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩ := hPeel0 hR1Entry
  -- (4) Peel `batchGamma` (`¬ colMcaBad` + `¬ colClaimBad`) → `ExistsValidWhirOpeningTransparent`!
  have hB₀Ag' : ∀ x ∈ B₀,
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        dbExtractTransCols D ctx.p root0 c x = P₀.eval x := fun x hx => by
    have h := hB₀Ag x hx; unfold dbRound0Word at h; rw [hmode] at h; exact h
  have hexV : ∃ v : Fin 20 → Fp5Model[X],
      (∀ c, (v c).degree < ctx.rc0.cert.d) ∧
      ∀ c, ∀ x ∈ B₀, dbExtractTransCols D ctx.p root0 c x = (v c).eval x := by
    by_contra hno; exact hNoColMca ⟨P₀, hP₀Deg, B₀, hB₀Sub, hB₀Card, hB₀Ag', hno⟩
  obtain ⟨v, hvDeg, hvAg⟩ := hexV
  have hvL : v ∈ tupleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo 20 (dbExtractTransCols D ctx.p root0) := by
    rw [mem_tupleJohnsonList]
    refine ⟨hvDeg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun c => hvAg c x hx⟩)⟩
  have hP₀EqSum : P₀ = ∑ c : Fin 20,
      Polynomial.C ((GoldilocksExt5.toModel batchGamma) ^ c.val) * v c := by
    refine poly_eq_of_agree_on_finset hP₀Deg ?_ ((d0_le_thrLo hctx).trans hB₀Card) ?_
    · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro c _; exact degree_C_mul_lt (hvDeg c)
    · intro x hx
      rw [← hB₀Ag' x hx, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [hvAg c x hx]
  have hSumMle : ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        Multilinear.mleEval (polyTable ctx.m0 (v c)) ctx.evalPt =
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val * ctx.targets c := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun c : Fin 20 => (GoldilocksExt5.toModel batchGamma) ^ c.val) v) ctx.evalPt
    rw [← hP₀EqSum] at hlin
    rw [← hlin, ← hBatchedEq]
    unfold R1State.batchedClaim; dsimp only [r1]
    refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hvEval : ∀ c : Fin 20,
      Multilinear.mleEval (polyTable ctx.m0 (v c)) ctx.evalPt = ctx.targets c := fun c => by
    by_contra hne; exact hNoColCl ⟨v, hvL, ⟨c, hne⟩, hSumMle⟩
  have hm0Eq : ctx.m0 = ctx.p.logNumRows := hctx.m0_eq_trans hmode
  apply hNoOpen
  refine ⟨v, hvDeg, ⟨B₀, by rw [hlogD0, hlogL0]; exact hB₀Sub, hB₀Card, hvAg⟩, fun c => ?_⟩
  have hc := hvEval c
  unfold WhirQromCtx.evalPt WhirQromCtx.targets arrayToFinExt5 at hc
  simp only [hmode] at hc
  rw [← hc]
  clear hc hSumMle hNoColCl hNoColMca hP₀EqSum hvL hvAg hvDeg hBatchedEq hB₀Ag' hB₀Ag hB₀Card hB₀Sub
    hevalPt hR1Entry hPeel0
  revert hm0Eq; generalize ctx.m0 = m0'; rintro rfl; rfl

/-- **Full 4-Round + Terminal Causal Reduction (ZK Mode):**
If `AllQueriesInDb H D (whirVerComp ctx (proofOf a))` and `WhirForgeZk ctx proofOf (a, D)`,
then `WhirDbBad ctx D` — covering ALL Rounds `0..3` and Terminal Sumcheck forgeries! -/
theorem whirForgeZk_implies_bad_of_allQueries {A : Type*}
    {ctx : WhirQromCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    (proofOf : A → ByteArray) (a : A) (D : WhirQromX → Option WhirQromY)
    (hAll : ∃ H : WhirQromX → WhirQromY, AllQueriesInDb H D (whirVerComp ctx (proofOf a)))
    (hf : WhirForgeZk ctx proofOf (a, D)) :
    WhirDbBad ctx D := by
  by_contra hNoBad
  obtain ⟨H_or, hAllH⟩ := hAll
  obtain ⟨root0', hpr0, hacc, hNoOpen⟩ := hf
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAt ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDb D
  obtain ⟨_, hsalt64, _, hevalSz, htargSz, _⟩ := verifyZkMultiWith_guards_full hacc
  obtain ⟨cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0, maskTarget, zookRho,
    batchGamma, baseOods, combRand, yMask, y1, yO0, yO1, y2,
    hcur0, hr0Read, _, hDMask, hy1, hDO0, hDO1, hD2, _, hrho, hgamma, hoods0, hcomb, hcl0Eq,
    rd0, rd1, rd2, rd3, td, ⟨k0⟩, ⟨k1⟩, ⟨k2⟩, ⟨k3⟩, ⟨kt⟩⟩ :=
    whirVerComp_records_all_keys_zk hNoCol hctx hmode hacc hAllH
  have hroot0Eq : root0 = root0' := by
    unfold proofRoot0 at hpr0; rw [← hcur0, hr0Read, Option.map_some] at hpr0
    exact Option.some.inj hpr0
  subst hroot0Eq
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromCtx.pAct; rw [hmode]
  rw [hctx.ood2] at hoods0
  -- (1) Round 1 ZK causal alignment (`r = 1`: `maskTarget`, `zookRho, batchGamma, ood0Pt0, ood0Pt1`)
  set ch0 := initWhirChallengerMultiWith H ctx.p ctx.evalPointArr ctx.targetsArr
  have hm0 : ChMeta ch0 0 ch0.state ByteArray.empty := chInitWith_meta H _
  have hdMask : H.hashBytes .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty maskTarget) = yMask 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDMask
  have hPreMask := dbPreimageExt5_of_noCol hNoCol hDMask
  have hm_r0_2 : ChMeta (observeTaggedWith H (ch0.observeDigest64 root0) .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty maskTarget))
      0 ch0.state (digest64PairBytes root0 (yMask 0)) := by
    unfold observeTaggedWith; rw [hdMask]
    exact observeDigest64_meta_one (observeDigest64_meta_empty hm0 root0) (yMask 0)
  obtain ⟨hmFl1, hal1⟩ := chFlushWith_aligned_abs hNoCol hm_r0_2
    (by rw [digest64PairBytes_size]; decide) (by decide)
    (absorbMsg_digest64Pair_size_le 1 _ _ _) hy1
  have hNoR1 : ¬ whirR1ZkBad ctx D (digest64PairBytes root0 (yMask 0)) y1 := fun hb =>
    hNoKey _ y1 hy1 (Or.inl ⟨_, 1, ch0.state, digest64PairBytes root0 (yMask 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inl ⟨rfl, Or.inr ⟨hmode, hb⟩⟩⟩)
  let uCols := dbExtractZkCols D ctx.p root0
  let uMask := dbExtractZkMaskCol D ctx.p root0
  let mtM := GoldilocksExt5.toModel maskTarget
  have hNoR1Body : ¬ (xofScanFourExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = none ∨
      xofHit2 (xofWords fun i : Fin 24 => y1 i.succ)
        (fun ρM =>
          colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 2
            ![uCols 0, uMask] ρM ∨
          colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 2
            ![uCols 0, uMask] ctx.evalPt ![ctx.targets 0, mtM] ρM)
        (fun ρM γM =>
          colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
            (zkShiftCols uCols uMask ρM) γM ∨
          colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
            (zkShiftCols uCols uMask ρM) ctx.evalPt (zkShiftTargets ctx.targets mtM ρM) γM)) :=
    fun hb => hNoR1 ⟨root0, yMask 0, maskTarget, decodeDigest64Pair_eq _ _, hPreMask, hb⟩
  obtain ⟨p1a, ρ1, p1b, γ1, p1c, z00_1, p1d, z01_1, hsc1a, hsc1c, hsc1e, hsc1g, hsc1Two, hsc1⟩ :=
    xofScanFourExt5_of_ne_none (fun hn => hNoR1Body (Or.inl hn))
  obtain ⟨hρEq, hal1b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1a hrho
  have hm1a : ChMeta ch3 1 (y1 0) ByteArray.empty := sampleChallengeExt5With_meta hmFl1 hrho
  have hfl1a : chFlushWith H ch3 = ch3 := by unfold chFlushWith; simp [hm1a.2.2.2.2]
  obtain ⟨hγEq, hal1c⟩ := sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1a]) hsc1c hgamma
  have hm1 : ChMeta ch4 1 (y1 0) ByteArray.empty :=
    sampleChallengeExt5With_meta (by rw [hfl1a]; exact hm1a) hgamma
  obtain ⟨hboSz, chs0_1, _, _, h010, _, _, _, _, h01st, _⟩ := readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  have hfl1b : chFlushWith H (chs0_1 0) = chs0_1 0 := by rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
  have hs00 := h01st 0
  change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hs00
  rw [← hbo0E] at hs00
  obtain ⟨hz00Eq, hal1d⟩ := sampleChallengeExt5With_eq_of_aligned_some
    (by rw [hfl1b, h010]; exact hal1c) hsc1e hs00
  have hfl1c : chFlushWith H (chs0_1 1) = chs0_1 1 := by
    have hm1b := sampleChallengeExt5With_meta (by rw [hfl1b, h010]; exact hm1) hs00
    unfold chFlushWith; simp [hm1b.2.2.2.2]
  have hs01 := h01st 1
  change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hs01
  rw [← hbo1E] at hs01
  have hz01Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1c]) hsc1g hs01).1
  let r1 : R1State := ⟨root0, some maskTarget, some zookRho, batchGamma, (baseOods[0]!).1, (baseOods[1]!).1⟩
  have hr1Db : dbR1OfSt ctx D (y1 0) = some r1 :=
    dbR1OfSt_eq_zk hmode (dbAbsorbInfo_of_noCol hNoCol hy1) hPreMask
      (hρEq ▸ hγEq ▸ hz00Eq ▸ hz01Eq ▸ hsc1)
  have hNoRhoMca : ¬ colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 2
      ![uCols 0, uMask] (GoldilocksExt5.toModel zookRho) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inl (Or.inl (hρEq ▸ hb))⟩))
  have hNoRhoCl : ¬ colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 2
      ![uCols 0, uMask] ctx.evalPt ![ctx.targets 0, mtM] (GoldilocksExt5.toModel zookRho) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inl (Or.inr (hρEq ▸ hb))⟩))
  have hNoGamMca : ¬ colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
      (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inr (Or.inl (hρEq ▸ hγEq ▸ hb))⟩))
  have hNoGamCl : ¬ colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
      (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) ctx.evalPt
      (zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho))
      (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inr (Or.inr (hρEq ▸ hγEq ▸ hb))⟩))
  -- (2) Align `claim0` and Round-0 ZK folded queries
  have hcl0' : GoldilocksExt5.toModel claim0 =
      r1.batchedClaim ctx +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
    rw [hcl0Eq]
    have hbt : (∑ c : Fin ctx.targetsArr.size,
        GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho =
        r1.batchedClaim ctx := by
      change _ + _ = (∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho
      have ht20 : ctx.targetsArr.size = 20 := htargSz.trans hctx.numCols20
      refine congrArg (· + GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho) ?_
      unfold WhirQromCtx.targets arrayToFinExt5
      rw [← Equiv.sum_comp (finCongr ht20.symm)]
      refine Finset.sum_congr rfl fun c _ => by
        simp only [finCongr_apply, Fin.val_cast, getElem!_pos ctx.targetsArr c.val (by omega)]
    have ho0 : ∑ i : Fin baseOods.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) * GoldilocksExt5.toModel baseOods[i.val].2 =
        GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
        (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr hboSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, hbo0E, hbo1E]
    rw [hbt, ho0]; ring
  have hlogL0 : ctx.p.zkExtParams.roundLeaves 0 = ctx.logLeaves0 := by unfold WhirQromCtx.logLeaves0; rw [hpActEq]
  have hlogD0 : ctx.p.zkExtParams.roundDomain 0 = ctx.logDom0 := by unfold WhirQromCtx.logDom0; rw [hpActEq]
  have hfqAlign0 : ∀ i : Fin rd0.queries.size,
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩
      let w₀ := dbRound0Word ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx := by
    intro i
    obtain ⟨combinedVals, xLeaf, foldedPtBase, foldedVal, hdec0, hxLeaf, hfold, hfqEq⟩ :=
      rd0.hfqProps i.val i.isLt
    simp only [beq_self_eq_true, ↓reduceIte] at hdec0
    obtain ⟨cols, baseComb, hdec, hbc, hcvEq⟩ := hdec0
    have hk3Act : ctx.pAct.foldingFactor = 3 := by rw [hpActEq]; exact hctx.foldK3
    have h2k : 2 ^ ctx.pAct.foldingFactor = 8 := by rw [hk3Act]; rfl
    rw [h2k] at hdec hbc
    rw [hcvEq] at hfold
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := k0.hOpenExt.2.2.1 i.val i.isLt
    simp only [beq_self_eq_true, ↓reduceIte, h2k] at hpSz
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hpActEq]
      change (whirRound0Cols ctx.p.numCols (some zookRho)) * 8 * 8 + ctx.p.zkSaltBytes ≤ whirMaxHashBytes
      rw [hctx.numCols20, hsalt64]; simp only [whirMaxHashBytes, whirRound0Cols]; omega
    have hqiSome : rd0.queries[i.val]? = some rd0.queries[i.val] := Array.getElem?_eq_getElem i.isLt
    obtain ⟨hRecLf, hRecNd⟩ := k0.hMkDb i.val rd0.queries[i.val] lf hlfSz hqiSome hor
    have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
      rw [hpActEq]; change ctx.p.mode.leafDomain ≠ .whirSqueeze; rw [hmode]; decide
    have hleafDb : dbExtractMerkleLeaf D ctx.p.mode.leafDomain root0 ctx.logLeaves0 rd0.queries[i.val] =
        some (rd0.payloads[i.val]! ++ salt) := by
      rw [← hlfEq]
      have h1 := dbExtractMerkleLeaf_of_prunedOpening hNoCol hLeafDomNe k0.hOpenExt.2.2.2
        hqiSome hor hlfSz hRecLf hRecNd
      have hdm : ctx.pAct.mode.leafDomain = ctx.p.mode.leafDomain := by rw [hpActEq]; rfl
      rwa [hdm] at h1
    have hcolsSz : cols.size = 25 :=
      decodeBaseColsLeaf_size (by
        have hnc : ctx.pAct.numCols = 20 := by rw [hpActEq]; exact hctx.numCols20
        simpa [whirRound0Cols, hnc] using hdec)
    have hwitSz : (cols.extract 0 ctx.pAct.numCols).size = 20 := by
      have hnc : ctx.pAct.numCols = 20 := by rw [hpActEq]; exact hctx.numCols20
      rw [Array.size_extract, hcolsSz, hnc]; omega
    have hbcRef := combineBaseColsLeaf_refines hwitSz hbc
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel ((whirRound0CombinedVals ctx.pAct cols baseComb (some zookRho))[u.val]!) =
          dbRound0Word ctx D r1
            (cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u) := by
      intro u
      rw [whirRound0CombinedVals_zk_refines hk3Act, hbcRef.2 u]
      unfold dbRound0Word; rw [hmode]; dsimp only [r1]
      have hncAct : ctx.pAct.numCols = ctx.p.numCols := by rw [hpActEq]; rfl
      have hsaltAct : ctx.pAct.zkSaltBytes = ctx.p.zkSaltBytes := by rw [hpActEq]; rfl
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun c _ => congrArg ((GoldilocksExt5.toModel batchGamma) ^ c.val * ·) ?_
        have hexC : (cols.extract 0 ctx.pAct.numCols)[c.val]! = cols[c.val]! := by
          have hltE : c.val < (cols.extract 0 ctx.pAct.numCols).size := by rw [hwitSz]; exact c.isLt
          rw [getElem!_pos _ c.val hltE, Array.getElem_extract]
          simp [getElem!_pos cols c.val (by omega)]
        rw [hexC]; unfold dbExtractZkCols; rw [hlogD0, hlogL0]
        exact (dbExtractBaseCol_at_leaf (hctx.domEq 0) (hctx.domLe32 0)
          ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u hleafDb
          (by simpa [whirRound0Cols, hncAct] using hpSz) (by rwa [← hsaltAct])
          (by simpa [whirRound0Cols, hncAct] using hdec) c.val).symm
      · refine congrArg (GoldilocksExt5.toModel zookRho * ·) ?_
        conv_lhs => rw [hncAct]
        have hmk := dbExtractZkMaskCol_at_leaf (p := ctx.p)
          (by rw [hlogD0, hlogL0]; exact hctx.domEq 0)
          (by rw [hlogD0]; exact hctx.domLe32 0)
          ⟨rd0.queries[i.val], by rw [hlogL0]; exact k0.hOpenExt.2.1 i.val i.isLt⟩ u
          (hlogL0.symm ▸ hleafDb)
          (by simpa [whirRound0Cols, hncAct] using hpSz) (by rwa [← hsaltAct])
          (by simpa [whirRound0Cols, hncAct] using hdec)
        have hptEq : cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u =
            cosetDom0Pt (ctx.p.zkExtParams.roundDomain 0) (ctx.p.zkExtParams.roundLeaves 0)
              ⟨rd0.queries[i.val], by rw [hlogL0]; exact k0.hOpenExt.2.1 i.val i.isLt⟩ u := by
          unfold cosetDom0Pt cosetLeafBasePt; simp only [hlogD0, hlogL0]
        rw [hptEq, hmk]
    have hxBase : xLeaf = cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 rd0.queries[i.val] := by
      have h1 := cosetLeafPoint_eq_some (logDom := ctx.logDom0) (logLeaves := ctx.logLeaves0)
        (by have : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0; omega)
        (hctx.domLe32 0)
        (show rd0.queries[i.val] < 2 ^ ctx.logLeaves0 from k0.hOpenExt.2.1 i.val i.isLt)
      rw [getElem!_pos rd0.queries i.val i.isLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rd0.roundAlphas = #[rd0.roundAlphas[0]!, rd0.roundAlphas[1]!, rd0.roundAlphas[2]!] := by
      apply Array.ext
      · simp [k0.hScLen]
      · intro m hm1 hm2
        have hlt3 : m < 3 := by simp at hm2; exact hm2
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rd0.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rd0.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rd0.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf (whirRound0CombinedVals ctx.pAct cols baseComb (some zookRho))
        (cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 rd0.queries[i.val])
        #[rd0.roundAlphas[0]!, rd0.roundAlphas[1]!, rd0.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (hctx.domEq 0) (hctx.domLe32 0)
      ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ (dbRound0Word ctx D r1) hvalsAg hfold3
    rw [hfqEq]
    exact ⟨hfAlign.1, by rw [goldilocksExt5_toModel_embed]; exact hfAlign.2⟩
  -- (3) Compose Stage 0 + Stages 1..5 (`whirRounds1ToTerm_implies_r1Entry`) → `(P₀, B₀)`!
  obtain ⟨e1, qPts0, he1Db, he1Root, he1Cl, he1Wt, hq0, ho0, hfq0, hPeel0⟩ :=
    whirRound0_forward_and_peel hctx hNoBad hr1Db hm1 hoods0 rfl rfl hcomb hDO0 hDO1 hD2 hcl0'
      rd0 k0 hfqAlign0
  have hm0Eq := hctx.m0_eq_zk hmode
  have hevalM0 : (ctx.evalPointArr.push GoldilocksExt5.zero).size = ctx.m0 := by
    rw [Array.size_push, hevalSz, hm0Eq]
  have hevalPt : ∀ i : Fin ctx.m0,
      GoldilocksExt5.toModel (ctx.evalPointArr.push GoldilocksExt5.zero)[i.val]! = ctx.evalPt i := fun i => by
    unfold WhirQromCtx.evalPt; simp only [hmode]
    rw [getElem!_pos (ctx.evalPointArr.push GoldilocksExt5.zero) i.val (by omega)]
    by_cases hi : i.val < ctx.p.logNumRows
    · rw [ite_eq_left hi, Array.getElem_push_lt (by omega), getElem!_pos ctx.evalPointArr i.val (by omega)]
    · have heq : i.val = ctx.evalPointArr.size := by omega
      rw [ite_eq_right hi]
      have hidx : (ctx.evalPointArr.push GoldilocksExt5.zero)[i.val]'(by rw [Array.size_push]; omega) =
          (ctx.evalPointArr.push GoldilocksExt5.zero)[ctx.evalPointArr.size]'(by simp) := by
        congr 1
      rw [hidx, Array.getElem_push_eq]; exact GoldilocksExt5.toModel_zero
  have hR1Entry := whirRounds1ToTerm_implies_r1Entry hctx hNoBad hevalM0 hevalPt hboSz
    rd0 rd1 rd2 rd3 td k0 k1 k2 k3 kt he1Db he1Root he1Cl he1Wt hq0 ho0 hfq0
  obtain ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩ := hPeel0 hR1Entry
  -- (4) 2-Stage ZOOK Peeling: `batchGamma` then `zookRho` → `ExistsValidWhirOpeningZk`!
  have hShiftWord : ∀ x,
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho) c x =
      dbRound0Word ctx D r1 x := fun x => by
    unfold dbRound0Word zkShiftCols; rw [hmode]; dsimp only [r1, uCols, uMask]
    exact zkShift_sum_eq (fun c => dbExtractZkCols D ctx.p root0 c x)
      (dbExtractZkMaskCol D ctx.p root0 x)
      (GoldilocksExt5.toModel batchGamma) (GoldilocksExt5.toModel zookRho)
  have hShiftTarg :
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c =
      r1.batchedClaim ctx := by
    unfold R1State.batchedClaim zkShiftTargets; dsimp only [r1, mtM]
    rw [zkShift_sum_eq ctx.targets (GoldilocksExt5.toModel maskTarget)
      (GoldilocksExt5.toModel batchGamma) (GoldilocksExt5.toModel zookRho)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => mul_comm _ _) (mul_comm _ _)
  have hexV' : ∃ v' : Fin 20 → Fp5Model[X],
      (∀ c, (v' c).degree < ctx.rc0.cert.d) ∧
      ∀ c, ∀ x ∈ B₀, zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho) c x = (v' c).eval x := by
    by_contra hno
    exact hNoGamMca ⟨P₀, hP₀Deg, B₀, hB₀Sub, hB₀Card,
      fun x hx => (hShiftWord x).trans (hB₀Ag x hx), hno⟩
  obtain ⟨v', hv'Deg, hv'Ag⟩ := hexV'
  have hv'L : v' ∈ tupleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
      (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) := by
    rw [mem_tupleJohnsonList]
    refine ⟨hv'Deg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun c => hv'Ag c x hx⟩)⟩
  have hP₀EqSum : P₀ = ∑ c : Fin 20,
      Polynomial.C ((GoldilocksExt5.toModel batchGamma) ^ c.val) * v' c := by
    refine poly_eq_of_agree_on_finset hP₀Deg ?_ ((d0_le_thrLo hctx).trans hB₀Card) ?_
    · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro c _; exact degree_C_mul_lt (hv'Deg c)
    · intro x hx
      rw [← hB₀Ag x hx, ← hShiftWord x, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [hv'Ag c x hx]
  have hSumMle1 : ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        Multilinear.mleEval (polyTable ctx.m0 (v' c)) ctx.evalPt =
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun c : Fin 20 => (GoldilocksExt5.toModel batchGamma) ^ c.val) v') ctx.evalPt
    rw [← hP₀EqSum] at hlin; rw [← hlin, ← hBatchedEq, hShiftTarg]
  have hv'Eval : ∀ c : Fin 20,
      Multilinear.mleEval (polyTable ctx.m0 (v' c)) ctx.evalPt =
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c := fun c => by
    by_contra hne; exact hNoGamCl ⟨v', hv'L, ⟨c, hne⟩, hSumMle1⟩
  have hRhoWord : ∀ x ∈ B₀,
      ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * ![uCols 0, uMask] k x =
        (v' 0).eval x := fun x hx => by
    rw [Fin.sum_univ_two]
    have h0 := hv'Ag 0 x hx; unfold zkShiftCols at h0
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte] at h0 ⊢
    exact h0
  have hexU : ∃ u : Fin 2 → Fp5Model[X],
      (∀ k, (u k).degree < ctx.rc0.cert.d) ∧
      ∀ k, ∀ x ∈ B₀, ![uCols 0, uMask] k x = (u k).eval x := by
    by_contra hno; exact hNoRhoMca ⟨v' 0, hv'Deg 0, B₀, hB₀Sub, hB₀Card, hRhoWord, hno⟩
  obtain ⟨u, huDeg, huAg⟩ := hexU
  have huL : u ∈ tupleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo 2 ![uCols 0, uMask] := by
    rw [mem_tupleJohnsonList]
    refine ⟨huDeg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun k => huAg k x hx⟩)⟩
  have hv'0EqSum : v' 0 = ∑ k : Fin 2,
      Polynomial.C ((GoldilocksExt5.toModel zookRho) ^ k.val) * u k := by
    refine poly_eq_of_agree_on_finset (hv'Deg 0) ?_ ((d0_le_thrLo hctx).trans hB₀Card) ?_
    · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro k _; exact degree_C_mul_lt (huDeg k)
    · intro x hx
      rw [← hRhoWord x hx, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [huAg k x hx]
  have hSumMle2 : ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val *
        Multilinear.mleEval (polyTable ctx.m0 (u k)) ctx.evalPt =
      ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * ![ctx.targets 0, mtM] k := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun k : Fin 2 => (GoldilocksExt5.toModel zookRho) ^ k.val) u) ctx.evalPt
    rw [← hv'0EqSum] at hlin; rw [← hlin, hv'Eval 0, Fin.sum_univ_two]
    unfold zkShiftTargets
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
  have hu0Eval : Multilinear.mleEval (polyTable ctx.m0 (u 0)) ctx.evalPt = ctx.targets 0 := by
    by_contra hne; exact hNoRhoCl ⟨u, huL, ⟨0, hne⟩, hSumMle2⟩
  let v : Fin 20 → Fp5Model[X] := fun c => if c.val = 0 then u 0 else v' c
  have hvDeg : ∀ c : Fin 20, (v c).degree < ctx.rc0.cert.d := fun c => by
    dsimp only [v]; split_ifs; exact huDeg 0; exact hv'Deg c
  have hvAg : ∀ c : Fin 20, ∀ x ∈ B₀, dbExtractZkCols D ctx.p root0 c x = (v c).eval x := fun c x hx => by
    dsimp only [v]
    by_cases hc0 : c.val = 0
    · rw [ite_eq_left hc0]; have hc : c = 0 := Fin.ext hc0; rw [hc]; exact huAg 0 x hx
    · rw [ite_eq_right hc0]; have h := hv'Ag c x hx; unfold zkShiftCols at h; rw [ite_eq_right hc0] at h; exact h
  have hvEval : ∀ c : Fin 20,
      Multilinear.mleEval (polyTable ctx.m0 (v c)) ctx.evalPt = ctx.targets c := fun c => by
    dsimp only [v]
    by_cases hc0 : c.val = 0
    · have hc : c = 0 := Fin.ext hc0; rw [ite_eq_left hc0, hc]; exact hu0Eval
    · rw [ite_eq_right hc0]; have h := hv'Eval c; unfold zkShiftTargets at h; rw [ite_eq_right hc0] at h; exact h
  have hm0Eq : ctx.m0 = ctx.p.logNumRows + 1 := hctx.m0_eq_zk hmode
  apply hNoOpen
  refine ⟨v, hvDeg, ⟨B₀, by rw [hlogD0, hlogL0]; exact hB₀Sub, hB₀Card, hvAg⟩, fun c => ?_⟩
  have hc := hvEval c
  unfold WhirQromCtx.evalPt WhirQromCtx.targets arrayToFinExt5 at hc
  simp only [hmode] at hc
  rw [← hc]
  exact mleEval_polyTable_cast_zk hm0Eq (v c) ctx.evalPointArr

/-! ## 6. Unconditional Full-Protocol 128-bit PQ QROM-Q1 Soundness (`runVerifierInQrom`, All 4 Locked Presets) -/

private theorem mul_63_64_le_sq {Q Nv : ℕ} :
    (63 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 ≤
      ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  rw [Nat.cast_add]
  have hsq : (0 : ℝ) ≤ ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 := sq_nonneg _
  generalize (2 : ℝ) ^ 128 = T at hsq ⊢
  linarith

private theorem mul_63_64_lt_one {k N : ℕ} (hN : N ≤ 2 ^ k) :
    (63 / 64 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 < (1 : ℝ) := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hNr : (N : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hN
  have hratio : (N : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one hkpos).mpr hNr
  have hsq : ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 ≤ 1 := by
    calc ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hkpos.le) hratio 2
      _ = 1 := one_pow 2
  linarith

theorem qrom_soundness_whir_v7_transparent_128 {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr)
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQrom (v7JTransCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 :=
  (runVerifierInQrom_measProb_le (v7JTransCtx_ok evalPointArr targetsArr) proofOf hAdvU hψ0 hNv hN
    _ (fun s D hAll hf =>
      whirForgeTransparent_implies_bad_of_allQueries (v7JTransCtx_ok evalPointArr targetsArr) rfl
        (fun s' => proofOf (verSavedAdv s')) s D hAll hf)).trans mul_63_64_le_sq

set_option maxRecDepth 2000 in
theorem qrom_soundness_whir_v7_transparent_128_sub_one {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr)
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQrom (v7JTransCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) :=
  lt_of_le_of_lt
    (runVerifierInQrom_measProb_le (v7JTransCtx_ok evalPointArr targetsArr) proofOf hAdvU hψ0 hNv hN
      _ (fun s D hAll hf =>
        whirForgeTransparent_implies_bad_of_allQueries (v7JTransCtx_ok evalPointArr targetsArr) rfl
          (fun s' => proofOf (verSavedAdv s')) s D hAll hf))
    (mul_63_64_lt_one hN)

theorem qrom_soundness_whir_v7_transparent_128_decay {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr)
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))] :
    measProb
      (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr)
        (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))
      (runVerifierInQrom (v7JTransCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
        1 / (2 : ℝ) ^ (2 * s) := by
  have hN128 : Q + Nv ≤ 2 ^ 128 := hN.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 := qrom_soundness_whir_v7_transparent_128 evalPointArr targetsArr hAdvU hψ0 hNv hN128 proofOf
  rw [← Nat.cast_add] at h1
  exact h1.trans (whir_qrom_128_decay hs hN)

theorem qrom_soundness_whir_v7_zk_128 {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZk (v7JZkCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeZk (v7JZkCtx evalPointArr targetsArr)
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQrom (v7JZkCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 :=
  (runVerifierInQrom_measProb_le (v7JZkCtx_ok evalPointArr targetsArr) proofOf hAdvU hψ0 hNv hN
    _ (fun s D hAll hf =>
      whirForgeZk_implies_bad_of_allQueries (v7JZkCtx_ok evalPointArr targetsArr) rfl
        (fun s' => proofOf (verSavedAdv s')) s D hAll hf)).trans mul_63_64_le_sq

set_option maxRecDepth 2000 in
theorem qrom_soundness_whir_v7_zk_128_sub_one {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZk (v7JZkCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeZk (v7JZkCtx evalPointArr targetsArr)
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQrom (v7JZkCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) :=
  lt_of_le_of_lt
    (runVerifierInQrom_measProb_le (v7JZkCtx_ok evalPointArr targetsArr) proofOf hAdvU hψ0 hNv hN
      _ (fun s D hAll hf =>
        whirForgeZk_implies_bad_of_allQueries (v7JZkCtx_ok evalPointArr targetsArr) rfl
          (fun s' => proofOf (verSavedAdv s')) s D hAll hf))
    (mul_63_64_lt_one hN)

theorem qrom_soundness_whir_cdhz25_transparent_128 {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparent (cdhz25TransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeTransparent (cdhz25TransCtx evalPointArr targetsArr)
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQrom (cdhz25TransCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 :=
  (runVerifierInQrom_measProb_le (cdhz25TransCtx_ok evalPointArr targetsArr) proofOf hAdvU hψ0 hNv hN
    _ (fun s D hAll hf =>
      whirForgeTransparent_implies_bad_of_allQueries (cdhz25TransCtx_ok evalPointArr targetsArr) rfl
        (fun s' => proofOf (verSavedAdv s')) s D hAll hf)).trans mul_63_64_le_sq

theorem qrom_soundness_whir_cdhz25_zk_128 {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZk (cdhz25ZkCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeZk (cdhz25ZkCtx evalPointArr targetsArr)
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQrom (cdhz25ZkCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 :=
  (runVerifierInQrom_measProb_le (cdhz25ZkCtx_ok evalPointArr targetsArr) proofOf hAdvU hψ0 hNv hN
    _ (fun s D hAll hf =>
      whirForgeZk_implies_bad_of_allQueries (cdhz25ZkCtx_ok evalPointArr targetsArr) rfl
        (fun s' => proofOf (verSavedAdv s')) s D hAll hf)).trans mul_63_64_le_sq

/-! ## 8. Generalized `R`-Round Causal Reduction & All 9 Option D2 Presets (`2 ≤ R ≤ 6`, locked `R ∈ {5, 6}`) -/

/-- Option D2 generalized QROM contexts (`Hop 4` `R = 5` & `Hop 3` `R ∈ {5, 6}`). -/
def hop4V7JZkCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop4V7JParams .zk, hop4V7JZkWhirLadder.rounds, evalPointArr, targetsArr⟩

def hop4Cdhz25ZkCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop4Cdhz25Params .zk, hop4Cdhz25ZkWhirLadder.rounds, evalPointArr, targetsArr⟩

def hop4V7JTransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop4V7JParams .transparent, hop4V7JTransWhirLadder.rounds, evalPointArr, targetsArr⟩

def hop4Cdhz25TransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop4Cdhz25Params .transparent, hop4Cdhz25TransWhirLadder.rounds, evalPointArr, targetsArr⟩

def hop3V7J1ShB8Ctx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop3V7J1ShB8Params, hop3V7J1ShB8WhirLadder.rounds, evalPointArr, targetsArr⟩

def hop4V7JM24TransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop4V7JM24TransParams, hop4V7JM24TransWhirLadder.rounds, evalPointArr, targetsArr⟩

def hop4Cdhz25M24TransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop4Cdhz25M24TransParams, hop4Cdhz25M24TransWhirLadder.rounds, evalPointArr, targetsArr⟩

def hop3V7J1ShCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop3V7J1ShParams, hop3V7J1ShWhirLadder.rounds, evalPointArr, targetsArr⟩

def hop3V7J5ShCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop3V7J5ShParams, hop3V7J5ShWhirLadder.rounds, evalPointArr, targetsArr⟩

def hop3V7J5ShB4Ctx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop3V7J5ShB4Params, hop3V7J5ShB4WhirLadder.rounds, evalPointArr, targetsArr⟩

def hop3V7J8ShCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop3V7J8ShParams, hop3V7J8ShWhirLadder.rounds, evalPointArr, targetsArr⟩

def hop3V7J8ShB4Ctx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop3V7J8ShB4Params, hop3V7J8ShB4WhirLadder.rounds, evalPointArr, targetsArr⟩

/-- Direct generalized transparent forgery event (`2 ≤ R ≤ 6`, covering locked `R ∈ {4, 5, 6}`
presets) over `whirOracleOfDbFor ctx.numRounds`. -/
def WhirForgeTransparentGen {A : Type*} (ctx : WhirQromGenCtx)
    (proofOf : A → ByteArray) (s : COState A WhirQromX WhirQromY) : Prop :=
  ∃ root0 : Digest64,
    proofRoot0 (proofOf s.1) = some root0 ∧
    Cryptix.CertiWHIR.verifyTransparentMultiWith (whirOracleOfDbFor ctx.numRounds s.2) ctx.p
      ctx.evalPointArr ctx.targetsArr (proofOf s.1) = true ∧
    ¬ ExistsValidWhirOpeningTransparent s.2 ctx.p (ctx.rcAt 0) ctx.evalPointArr ctx.targetsArr root0

/-- Direct generalized ZK forgery event (`2 ≤ R ≤ 6`, covering locked `R ∈ {4, 5, 6}`
presets) over `whirOracleOfDbFor ctx.numRounds`. -/
def WhirForgeZkGen {A : Type*} (ctx : WhirQromGenCtx)
    (proofOf : A → ByteArray) (s : COState A WhirQromX WhirQromY) : Prop :=
  ∃ root0 : Digest64,
    proofRoot0 (proofOf s.1) = some root0 ∧
    Cryptix.CertiWHIR.verifyZkMultiWith (whirOracleOfDbFor ctx.numRounds s.2) ctx.p
      ctx.evalPointArr ctx.targetsArr (proofOf s.1) = true ∧
    ¬ ExistsValidWhirOpeningZk s.2 ctx.p (ctx.rcAt 0) ctx.evalPointArr ctx.targetsArr root0

private theorem d0_le_thrLo_gen {ctx : WhirQromGenCtx} (hctx : ctx.OK) :
    (ctx.rcAt 0).cert.d ≤ (ctx.rcAt 0).cert.thrLo := by
  have h1 := hctx.step0Ok259.1.1.D_lt
  have h3 : 1 ≤ 2 ^ (ctx.rcAt 0).cert.κ := Nat.one_le_two_pow
  unfold WhirMCA.WhirCert.D at h1
  unfold WhirMCA.WhirCert.d
  omega

/-! ### Generalized Stage Proofs (`R ∈ {4, 5, 6}`) -/

private theorem isWhirAbsSqzRoundFor_num {R n : ℕ} (hR : 2 ≤ R) (h1 : 1 ≤ n) (h6 : n ≤ 6) :
    isWhirAbsSqzRoundFor R n.toUInt64 = true := by
  have htn : n.toUInt64.toNat = n := by simp [Nat.toUInt64]; omega
  unfold isWhirAbsSqzRoundFor
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · left; left; left; omega
  · left; left; left; omega
  · left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩

private theorem isWhirPowRoundFor_eight {R : ℕ} (hR : 2 ≤ R) :
    isWhirPowRoundFor R 8 = true := by
  unfold isWhirPowRoundFor
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  right; refine ⟨⟨by decide, ?_⟩, by decide⟩
  change 8 < 6 * R; omega

/-- **Generalized Stage 0 (`whirRound0Gen_forward_and_peel`):**
Aligns Setup `r = 2` and Round `0` (`r = 3..8`) inside `D` for ANY `R ∈ {2..6}`, returning
`dbRoundEntryGen ctx 1 D (k0.yAbsPow 0) = some e1` and the backward peel to `(P₀, B₀)`. -/
private theorem whirRound0Gen_forward_and_peel
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGen ctx D)
    {st1 : Digest64} {r1 : R1State} (hr1Db : dbR1OfStGen ctx D st1 = some r1)
    {ch1 chAfterOod0 chCore : V7Challenger} {cOod0 cCore : TwoCursor}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} {combRand claim0 : GoldilocksExt5}
    {yO00 yO01 y2 : WhirQromY}
    (hm1 : ChMeta ch1 1 st1 ByteArray.empty)
    (hoods0 : readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cOod0 ch1 2 =
      some (cCore, chAfterOod0, baseOods))
    (hbo0 : (baseOods[0]!).1 = r1.ood0Pt0) (hbo1 : (baseOods[1]!).1 = r1.ood0Pt1)
    (hcomb : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) chAfterOod0 =
      some (chCore, combRand))
    (hDO00 : D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO00)
    (hDO01 : D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO01)
    (hD2 : D (absorb2Key 2 st1 (yO00 0) (yO01 0)) = some y2)
    (hclaim0 : GoldilocksExt5.toModel claim0 =
      r1.batchedClaimGen ctx +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2)
    {root0 : Digest64} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    {foldStartOut : ℕ}
    (rd0 : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct 0 cCore chCore claim0 root0
      batchGamma zookRhoOpt (ctx.rcAt 0).numQueries foldStartOut)
    (k0 : InterRoundKeysInDbGen ctx.numRounds D ctx.pAct 0 2 cCore chCore claim0 root0
      batchGamma zookRhoOpt (ctx.rcAt 0).numQueries foldStartOut rd0)
    (hfqAlign : ∀ (i : Fin rd0.queries.size),
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩
      let w₀ := dbRound0WordGen ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) :
    ∃ (e1 : RoundEntryState ctx.m1) (qPts0 : Fin (ctx.rcAt 0).numQueries → Fp5Model),
      dbRoundEntryGen ctx 1 D (k0.yAbsPow 0) = some e1 ∧
      e1.root = rd0.nextRoot ∧
      e1.claim = GoldilocksExt5.toModel rd0.claimOut ∧
      e1.wt = whirWeightShift
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
          (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[1]!)
            (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[0]!)
              (whirWeight0 (ctx.evalPt3 (by have := hctx.numRoundsGe2; omega))
                (GoldilocksExt5.toModel combRand)
                (GoldilocksExt5.toModel (baseOods[0]!).1)
                (GoldilocksExt5.toModel (baseOods[1]!).1)))))
        (GoldilocksExt5.toModel rd0.shiftRand)
        (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)
        (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) qPts0 ∧
      (∀ j : Fin (ctx.rcAt 0).numQueries,
        qPts0 j = GoldilocksExt5.toModel (rd0.foldedQueries[j.val]!).1) ∧
      rd0.nextOod.size = 2 ∧
      rd0.foldedQueries.size = (ctx.rcAt 0).numQueries ∧
      ((∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) e1.root,
          e1.claim = whirClaimSum e1.wt (polyTable ctx.m1 P₁)) →
        ∃ (P₀ : Fp5Model[X]) (B₀ : Finset Fp5Model),
          P₀.degree < (ctx.rcAt 0).cert.d ∧
          B₀ ⊆ cosetDom0 ctx.logDom0 ctx.logLeaves0 ∧
          (ctx.rcAt 0).cert.thrLo ≤ B₀.card ∧
          (∀ x ∈ B₀, dbRound0WordGen ctx D r1 x = P₀.eval x) ∧
          r1.batchedClaimGen ctx = Multilinear.mleEval (polyTable ctx.m0 P₀) ctx.evalPt) := by
  have hRge2 := hctx.numRoundsGe2
  have hm1Ge : 1 ≤ ctx.numRounds := by omega
  have h0Lt : 0 < ctx.numRounds := by omega
  have h1Lt : 1 < ctx.numRounds := by omega
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGen ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDbFor ctx.numRounds D
  have hood2Act : ctx.pAct.oodSamples = 2 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.ood2
  -- === Round 2: baseOods observations + combRand ===
  obtain ⟨hboSz, chs0_1, _, chs0_2, h010, h020, h02L, _, _, h01st, h02st⟩ :=
    readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  have hm1_1 : ChMeta (chs0_1 1) 1 st1 ByteArray.empty := by
    have hfl : chFlushWith H (chs0_1 0) = chs0_1 0 := by rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
    have hst := h01st 0
    change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hst
    exact sampleChallengeExt5With_meta (by rw [hfl, h010]; exact hm1) hst
  have hm1_2 : ChMeta (chs0_2 0) 1 st1 ByteArray.empty := by
    rw [h020]
    have hfl : chFlushWith H (chs0_1 1) = chs0_1 1 := by unfold chFlushWith; simp [hm1_1.2.2.2.2]
    have hst := h01st 1
    change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hst
    exact sampleChallengeExt5With_meta (by rw [hfl]; exact hm1_1) hst
  have hdO00 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[0]!).2) = yO00 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDO00
  have hdO01 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[1]!).2) = yO01 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDO01
  have hm_ood0_1 : ChMeta (chs0_2 1) 1 st1 (digest64Bytes (yO00 0)) := by
    have hst0 := (h02st 0).2
    change chs0_2 1 = observeTaggedWith H (chs0_2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[0]'(by omega)).2) at hst0
    rw [← hbo0E] at hst0; rw [hst0]; unfold observeTaggedWith; rw [hdO00]
    exact observeDigest64_meta_empty hm1_2 (yO00 0)
  have hm_ood0_2 : ChMeta chAfterOod0 1 st1 (digest64PairBytes (yO00 0) (yO01 0)) := by
    have hst1 := (h02st 1).2
    change chs0_2 (Fin.last 2) = observeTaggedWith H (chs0_2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[1]'(by omega)).2) at hst1
    rw [← hbo1E] at hst1; rw [← h02L, hst1]; unfold observeTaggedWith; rw [hdO01]
    exact observeDigest64_meta_one hm_ood0_1 (yO01 0)
  obtain ⟨hmFl2, hal2⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_ood0_2
    (by rw [digest64PairBytes_size]; decide)
    (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64Pair_size_le 2 st1 _ _) hD2
  have hm2 : ChMeta chCore 2 (y2 0) ByteArray.empty := sampleChallengeExt5With_meta hmFl2 hcomb
  have hPreO00 := dbPreimageExt5_of_noCol hNoCol hDO00
  have hPreO01 := dbPreimageExt5_of_noCol hNoCol hDO01
  have hNoR2 : ¬ whirR2BadAtGen ctx D st1 (digest64PairBytes (yO00 0) (yO01 0)) y2 := fun hbad =>
    hNoKey _ y2 hD2 (Or.inl ⟨_, 2, st1, digest64PairBytes (yO00 0) (yO01 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inl ⟨rfl, hbad⟩)⟩)
  have hNoHit2 : ¬ xofHit1 (xofWords fun i : Fin 24 => y2 i.succ)
      (combRandBad (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
          (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WordGen ctx D r1))
        ctx.evalPt (r1.batchedClaimGen ctx)
        (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel (baseOods[0]!).2)
        (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel (baseOods[1]!).2)) := fun hh =>
    hNoR2 ⟨yO00 0, yO01 0, r1, (baseOods[0]!).2, (baseOods[1]!).2,
      decodeDigest64Pair_eq _ _, hr1Db, hPreO00, hPreO01, hh⟩
  obtain ⟨p2, x2, hsc2, hNoCombBad'⟩ := xofHit1_not_elim hNoHit2
  have hcombEq := (sampleChallengeExt5With_eq_of_aligned_some hal2 hsc2 hcomb).1
  have hNoCombBad : ¬ combRandBad
      (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WordGen ctx D r1))
      ctx.evalPt (r1.batchedClaimGen ctx)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel (baseOods[0]!).2)
      (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel (baseOods[1]!).2)
      (GoldilocksExt5.toModel combRand) := by rw [hcombEq]; exact hNoCombBad'
  let r2 : R2State := ⟨r1, (baseOods[0]!).2, (baseOods[1]!).2, combRand⟩
  have hr2Db : dbR2OfStGen ctx D (y2 0) = some r2 :=
    dbR2OfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hD2) hr1Db hPreO00 hPreO01 (hcombEq ▸ hsc2)
  have hr2Cl : r2.claim0Gen ctx = GoldilocksExt5.toModel claim0 := by
    unfold R2State.claim0Gen; dsimp only [r2]; rw [hclaim0]
  -- === Rounds 3, 4, 5: 3 sumcheck steps ===
  obtain ⟨_, hchSc0, hchScL, hsig0, hsigL⟩ := k0.hSc0
  obtain ⟨_, _, _, hsc0_s, hsc0_e⟩ := k0.hScStep 0
  obtain ⟨_, _, _, hsc1_s, hsc1_e⟩ := k0.hScStep 1
  obtain ⟨_, _, _, hsc2_s, hsc2_e⟩ := k0.hScStep 2
  change sampleChallengeExt5With H
    (observeTaggedWith H (k0.chsSc 0) .whirSumcheck (encodeSumcheckRound (k0.c0s 0) (k0.c2s 0))) =
    some (k0.chsSc 1, rd0.roundAlphas[0]!) at hsc0_s
  change k0.sigmasSc 1 = sumcheckEvalDeg2 (k0.c0s 0)
    (sumcheckRecoverC1 (k0.sigmasSc 0) (k0.c0s 0) (k0.c2s 0)) (k0.c2s 0) rd0.roundAlphas[0]! at hsc0_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (k0.chsSc 1) .whirSumcheck (encodeSumcheckRound (k0.c0s 1) (k0.c2s 1))) =
    some (k0.chsSc 2, rd0.roundAlphas[1]!) at hsc1_s
  change k0.sigmasSc 2 = sumcheckEvalDeg2 (k0.c0s 1)
    (sumcheckRecoverC1 (k0.sigmasSc 1) (k0.c0s 1) (k0.c2s 1)) (k0.c2s 1) rd0.roundAlphas[1]! at hsc1_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (k0.chsSc 2) .whirSumcheck (encodeSumcheckRound (k0.c0s 2) (k0.c2s 2))) =
    some (k0.chsSc (Fin.last 3), rd0.roundAlphas[2]!) at hsc2_s
  change k0.sigmasSc (Fin.last 3) = sumcheckEvalDeg2 (k0.c0s 2)
    (sumcheckRecoverC1 (k0.sigmasSc 2) (k0.c0s 2) (k0.c2s 2)) (k0.c2s 2) rd0.roundAlphas[2]! at hsc2_e
  rw [hchSc0] at hsc0_s; rw [hsig0] at hsc0_e
  let w₀ := dbRound0WordGen ctx D r1
  let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
    (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
  let wt0 := whirWeight0 (ctx.evalPt3 hm1Ge) (GoldilocksExt5.toModel combRand)
    (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1)
  -- Round 3
  obtain ⟨yS0, y3, hDS0, hDA3, hm3⟩ := k0.hScDb 0
  change D (absorb1Key 3 (k0.chsSc 0).state (yS0 0)) = some y3 at hDA3
  change ChMeta (k0.chsSc 1) 3 (y3 0) ByteArray.empty at hm3
  rw [hchSc0, hm2.2.2.2.1] at hDA3
  have hdS0 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k0.c0s 0) (k0.c2s 0)) = yS0 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS0
  have hPreS0 := dbPreimageSc_of_noCol hNoCol hDS0
  have hm_sc0 : ChMeta (observeTaggedWith H chCore .whirSumcheck (encodeSumcheckRound (k0.c0s 0) (k0.c2s 0)))
      2 (y2 0) (digest64Bytes (yS0 0)) := by
    unfold observeTaggedWith; rw [hdS0]; exact observeDigest64_meta_empty hm2 (yS0 0)
  obtain ⟨_, hal3⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc0
    (by rw [digest64Bytes_size]; decide)
    (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64_size_le 3 _ _) hDA3
  have hNoR3 : ¬ whirR3BadAtGen ctx D (y2 0) (digest64Bytes (yS0 0)) y3 := fun hb =>
    hNoKey _ y3 hDA3 (Or.inl ⟨_, 3, y2 0, digest64Bytes (yS0 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))⟩)
  have hNoHit3 : ¬ xofHit1 (xofWords fun i : Fin 24 => y3 i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 2) (((ctx.rcAt 0).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)) α0M ∨
      scStepBad (m := ctx.m1 + 2) L₀ (fun P => polyTable (ctx.m1 + 3) P) wt0
        (r2.claim0Gen ctx) (GoldilocksExt5.toModel (k0.c0s 0)) (GoldilocksExt5.toModel (k0.c2s 0)) α0M :=
    fun hh => hNoR3 ⟨hm1Ge, yS0 0, r2, k0.c0s 0, k0.c2s 0, decodeDigest64_digest64Bytes _, hr2Db, hPreS0, hh⟩
  obtain ⟨p3, x3, hsc3, hNoBad3'⟩ := xofHit1_not_elim hNoHit3
  have hα0Eq := (sampleChallengeExt5With_eq_of_aligned_some hal3 hsc3 hsc0_s).1
  have hNoBad3 : ¬ (lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 2) (((ctx.rcAt 0).cert.thrLo + 1) / 2)
        (evenWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel rd0.roundAlphas[0]!) ∨
      scStepBad (m := ctx.m1 + 2) L₀ (fun P => polyTable (ctx.m1 + 3) P) wt0
        (r2.claim0Gen ctx) (GoldilocksExt5.toModel (k0.c0s 0)) (GoldilocksExt5.toModel (k0.c2s 0))
        (GoldilocksExt5.toModel rd0.roundAlphas[0]!)) := by
    have : ((ctx.rcAt 0).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1 = ((ctx.rcAt 0).cert.thrLo + 1) / 2 := by omega
    rw [← this, hα0Eq]; exact hNoBad3'
  let r3 : R3State := ⟨r2, k0.c0s 0, k0.c2s 0, rd0.roundAlphas[0]!⟩
  have hr3Db : dbR3OfStGen ctx D (y3 0) = some r3 :=
    dbR3OfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hDA3) hr2Db hPreS0 (hα0Eq ▸ hsc3)
  have hr3Cl : r3.claim1Gen ctx = GoldilocksExt5.toModel (k0.sigmasSc 1) := by
    unfold R3State.claim1Gen; dsimp only [r3]; rw [hr2Cl, hsc0_e, sumcheckEvalDeg2_refines]
  -- Round 4
  obtain ⟨yS1, y4, hDS1, hDA4, hm4⟩ := k0.hScDb 1
  change D (absorb1Key 4 (k0.chsSc 1).state (yS1 0)) = some y4 at hDA4
  change ChMeta (k0.chsSc 2) 4 (y4 0) ByteArray.empty at hm4
  rw [hm3.2.2.2.1] at hDA4
  have hdS1 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k0.c0s 1) (k0.c2s 1)) = yS1 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS1
  have hPreS1 := dbPreimageSc_of_noCol hNoCol hDS1
  have hm_sc1 : ChMeta (observeTaggedWith H (k0.chsSc 1) .whirSumcheck (encodeSumcheckRound (k0.c0s 1) (k0.c2s 1)))
      3 (y3 0) (digest64Bytes (yS1 0)) := by
    unfold observeTaggedWith; rw [hdS1]; exact observeDigest64_meta_empty hm3 (yS1 0)
  obtain ⟨_, hal4⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc1
    (by rw [digest64Bytes_size]; decide)
    (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64_size_le 4 _ _) hDA4
  have hNoR4 : ¬ whirR4BadAtGen ctx D (y3 0) (digest64Bytes (yS1 0)) y4 := fun hb =>
    hNoKey _ y4 hDA4 (Or.inl ⟨_, 4, y3 0, digest64Bytes (yS1 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))⟩)
  let α0M := GoldilocksExt5.toModel rd0.roundAlphas[0]!
  let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
  let wt1 := foldFirst α0M wt0
  have hNoHit4 : ¬ xofHit1 (xofWords fun i : Fin 24 => y4 i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 4) (((ctx.rcAt 0).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)) α1M ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1Gen ctx) (GoldilocksExt5.toModel (k0.c0s 1)) (GoldilocksExt5.toModel (k0.c2s 1)) α1M :=
    fun hh => hNoR4 ⟨hm1Ge, yS1 0, r3, k0.c0s 1, k0.c2s 1, decodeDigest64_digest64Bytes _, hr3Db, hPreS1, hh⟩
  obtain ⟨p4, x4, hsc4, hNoBad4'⟩ := xofHit1_not_elim hNoHit4
  have hα1Eq := (sampleChallengeExt5With_eq_of_aligned_some hal4 hsc4 hsc1_s).1
  have hNoBad4 : ¬ (lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 4) (((ctx.rcAt 0).cert.thrLo + 3) / 4)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel rd0.roundAlphas[1]!) ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1Gen ctx) (GoldilocksExt5.toModel (k0.c0s 1)) (GoldilocksExt5.toModel (k0.c2s 1))
        (GoldilocksExt5.toModel rd0.roundAlphas[1]!)) := by
    have : ((ctx.rcAt 0).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2 = ((ctx.rcAt 0).cert.thrLo + 3) / 4 := by omega
    rw [← this, hα1Eq]; exact hNoBad4'
  let r4 : R4State := ⟨r3, k0.c0s 1, k0.c2s 1, rd0.roundAlphas[1]!⟩
  have hr4Db : dbR4OfStGen ctx D (y4 0) = some r4 :=
    dbR4OfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hDA4) hr3Db hPreS1 (hα1Eq ▸ hsc4)
  have hr4Cl : r4.claim2Gen ctx = GoldilocksExt5.toModel (k0.sigmasSc 2) := by
    unfold R4State.claim2Gen; dsimp only [r4]; rw [hr3Cl, hsc1_e, sumcheckEvalDeg2_refines]
  -- Round 5
  obtain ⟨yS2, y5, hDS2, hDA5, hm5'⟩ := k0.hScDb 2
  change D (absorb1Key 5 (k0.chsSc 2).state (yS2 0)) = some y5 at hDA5
  change ChMeta (k0.chsSc (Fin.last 3)) 5 (y5 0) ByteArray.empty at hm5'
  rw [hm4.2.2.2.1] at hDA5
  have hm5 : ChMeta rd0.t1 5 (y5 0) ByteArray.empty := by rwa [← hchScL]
  have hdS2 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k0.c0s 2) (k0.c2s 2)) = yS2 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS2
  have hPreS2 := dbPreimageSc_of_noCol hNoCol hDS2
  have hm_sc2 : ChMeta (observeTaggedWith H (k0.chsSc 2) .whirSumcheck (encodeSumcheckRound (k0.c0s 2) (k0.c2s 2)))
      4 (y4 0) (digest64Bytes (yS2 0)) := by
    unfold observeTaggedWith; rw [hdS2]; exact observeDigest64_meta_empty hm4 (yS2 0)
  obtain ⟨_, hal5⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc2
    (by rw [digest64Bytes_size]; decide)
    (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64_size_le 5 _ _) hDA5
  have hNoR5 : ¬ whirR5BadAtGen ctx D (y4 0) (digest64Bytes (yS2 0)) y5 := fun hb =>
    hNoKey _ y5 hDA5 (Or.inl ⟨_, 5, y4 0, digest64Bytes (yS2 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))⟩)
  let α1M := GoldilocksExt5.toModel rd0.roundAlphas[1]!
  let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
  let wt2 := foldFirst α1M wt1
  have hNoHit5 : ¬ xofHit1 (xofWords fun i : Fin 24 => y5 i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 8) (((ctx.rcAt 0).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)) α2M ∨
      scStepBad (m := ctx.m1) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2Gen ctx) (GoldilocksExt5.toModel (k0.c0s 2)) (GoldilocksExt5.toModel (k0.c2s 2)) α2M :=
    fun hh => hNoR5 ⟨hm1Ge, yS2 0, r4, k0.c0s 2, k0.c2s 2, decodeDigest64_digest64Bytes _, hr4Db, hPreS2, hh⟩
  obtain ⟨p5, x5, hsc5, hNoBad5'⟩ := xofHit1_not_elim hNoHit5
  have hα2Eq := (sampleChallengeExt5With_eq_of_aligned_some hal5 hsc5 hsc2_s).1
  have hNoBad5 : ¬ (lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 8) (((ctx.rcAt 0).cert.thrLo + 7) / 8)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel rd0.roundAlphas[2]!) ∨
      scStepBad (m := ctx.m1) L₀
        (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2Gen ctx) (GoldilocksExt5.toModel (k0.c0s 2)) (GoldilocksExt5.toModel (k0.c2s 2))
        (GoldilocksExt5.toModel rd0.roundAlphas[2]!)) := by
    have : ((ctx.rcAt 0).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3 = ((ctx.rcAt 0).cert.thrLo + 7) / 8 := by omega
    rw [← this, hα2Eq]; exact hNoBad5'
  let r5 : R5State := ⟨r4, k0.c0s 2, k0.c2s 2, rd0.roundAlphas[2]!⟩
  have hr5Db : dbR5OfStGen ctx D (y5 0) = some r5 :=
    dbR5OfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hDA5) hr4Db hPreS2 (hα2Eq ▸ hsc5)
  have hr5Cl : r5.claim3Gen ctx = GoldilocksExt5.toModel rd0.claim1 := by
    unfold R5State.claim3Gen; dsimp only [r5]
    rw [hr4Cl, ← hsigL, hsc2_e, sumcheckEvalDeg2_refines]
  -- === Round 6: nextRoot + nextOod pts ===
  have hoods1 : readOodSamplesWith H rd0.c2 (rd0.t1.observeDigest64 rd0.nextRoot) 2 =
      some (rd0.c3, rd0.t3, rd0.nextOod) := by rw [← hood2Act]; exact rd0.hoods
  obtain ⟨ho1Sz, chs1_1, _, chs1_2, h110, h120, h12L, _, _, h11st, h12st⟩ :=
    readOodSamplesWith_extract hoods1
  have ho10E : rd0.nextOod[0]! = rd0.nextOod[0]'(by omega) := getElem!_pos rd0.nextOod 0 (by omega)
  have ho11E : rd0.nextOod[1]! = rd0.nextOod[1]'(by omega) := getElem!_pos rd0.nextOod 1 (by omega)
  have hDRoot : D (absorb1Key 6 (y5 0) rd0.nextRoot) = some k0.yRoot := by
    have h := k0.hRootDb; rw [hm5.2.2.2.1] at h; exact h
  have hm_r1 : ChMeta (chs1_1 0) 5 (y5 0) (digest64Bytes rd0.nextRoot) := by
    rw [h110]; exact observeDigest64_meta_empty hm5 rd0.nextRoot
  obtain ⟨hmFl6, hal6⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_r1
    (by rw [digest64Bytes_size]; decide)
    (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64_size_le 6 _ _) hDRoot
  have hNoR6 : ¬ whirR6BadAtGen ctx D (digest64Bytes rd0.nextRoot) k0.yRoot := fun hb =>
    hNoKey _ k0.yRoot hDRoot (Or.inl ⟨_, 6, y5 0, digest64Bytes rd0.nextRoot, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))))⟩)
  have hNoHit6 : ¬ xofHit2 (xofWords fun i : Fin 24 => k0.yRoot i.succ)
      (fun z0 => ∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot,
        ∃ P₂ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot, P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False) := fun hh =>
    hNoR6 ⟨rd0.nextRoot, decodeDigest64_digest64Bytes _, hh⟩
  obtain ⟨p6a, z10', p6b, z11', hsc6a, hsc6c, hsc6, hNoOod1Col, _⟩ := xofHit2_not_elim hNoHit6
  have hs10 := h11st 0
  change sampleChallengeExt5With H (chs1_1 0) = some (chs1_1 1, (rd0.nextOod[0]'(by omega)).1) at hs10
  rw [← ho10E] at hs10
  obtain ⟨hz10Eq, hal6b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal6 hsc6a hs10
  have hfl6_1 : chFlushWith H (chs1_1 1) = chs1_1 1 := by
    have hm6a := sampleChallengeExt5With_meta hmFl6 hs10
    unfold chFlushWith; simp [hm6a.2.2.2.2]
  have hs11 := h11st 1
  change sampleChallengeExt5With H (chs1_1 1) = some (chs1_1 (Fin.last 2), (rd0.nextOod[1]'(by omega)).1) at hs11
  rw [← ho11E] at hs11
  have hz11Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl6_1]) hsc6c hs11).1
  have hOod1Uniq : ∀ P₁ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot,
      ∀ P₂ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot,
        P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) =
          P₂.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) → P₁ = P₂ := by
    intro P₁ hP₁ P₂ hP₂ hev; by_contra hne
    exact hNoOod1Col ⟨P₁, hP₁, P₂, hP₂, hne, by rw [← hz10Eq]; exact hev⟩
  let r6 : R6State := ⟨r5, rd0.nextRoot, (rd0.nextOod[0]!).1, (rd0.nextOod[1]!).1⟩
  have hr6Db : dbR6OfStGen ctx D (k0.yRoot 0) = some r6 :=
    dbR6OfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hDRoot) hr5Db (hz10Eq ▸ hz11Eq ▸ hsc6)
  have hm6_1 : ChMeta (chs1_1 1) 6 (k0.yRoot 0) ByteArray.empty :=
    sampleChallengeExt5With_meta hmFl6 hs10
  have hm6_2 : ChMeta (chs1_2 0) 6 (k0.yRoot 0) ByteArray.empty := by
    rw [h120]; exact sampleChallengeExt5With_meta (by rw [hfl6_1]; exact hm6_1) hs11
  -- === Round 7 & 8: nextOod vals + PoW + queries + shiftRand ===
  have hdO10 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[0]!).2) = k0.yOod0 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) k0.hOod0Db
  have hdO11 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[1]!).2) = k0.yOod1 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) k0.hOod1Db
  have hPreO10 := dbPreimageExt5_of_noCol hNoCol k0.hOod0Db
  have hPreO11 := dbPreimageExt5_of_noCol hNoCol k0.hOod1Db
  have hm_ood1_1 : ChMeta (chs1_2 1) 6 (k0.yRoot 0) (digest64Bytes (k0.yOod0 0)) := by
    have hst0 := (h12st 0).2
    change chs1_2 1 = observeTaggedWith H (chs1_2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[0]'(by omega)).2) at hst0
    rw [← ho10E] at hst0; rw [hst0]; unfold observeTaggedWith; rw [hdO10]
    exact observeDigest64_meta_empty hm6_2 (k0.yOod0 0)
  have hm_ood1_2 : ChMeta rd0.t3 6 (k0.yRoot 0) (digest64PairBytes (k0.yOod0 0) (k0.yOod1 0)) := by
    have hst1 := (h12st 1).2
    change chs1_2 (Fin.last 2) = observeTaggedWith H (chs1_2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[1]'(by omega)).2) at hst1
    rw [← ho11E] at hst1; rw [← h12L, hst1]; unfold observeTaggedWith; rw [hdO11]
    exact observeDigest64_meta_one hm_ood1_1 (k0.yOod1 0)
  obtain ⟨hmFl7, _, _, _⟩ := chFlushWith_meta_for (R := ctx.numRounds) hm_ood1_2
    (by rw [digest64PairBytes_size]; decide)
    (absorbMsg_digest64Pair_size_le 7 _ _ _) k0.hFlDb
  have hdPowEq : H.hashBytes .whirPow (powMsg k0.nonce.val (k0.yFl 0)) = k0.yPow 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) k0.hPowDb
  have hpowUnp : k0.tPow = chFlushWith H rd0.t3 ∧ k0.dPow = k0.yPow 0 :=
    powDigestWith_unp k0.hPowExt.2.1 hmFl7.2.2.2.1 hdPowEq
  have hm_t4 : ChMeta rd0.t4 7 (k0.yFl 0) (digest64Bytes (k0.yPow 0)) := by
    rw [k0.hPowExt.2.2.2, hpowUnp.1, hpowUnp.2]; exact observeDigest64_meta_empty hmFl7 (k0.yPow 0)
  obtain ⟨_, hal8⟩ := chFlushWith_aligned_pow_for (R := ctx.numRounds) hNoCol hm_t4
    (isWhirPowRoundFor_eight hRge2) k0.hAbsPowDb k0.hPowDb rfl
  have hq0Bound : (ctx.rcAt 0).numQueries + 60 ≤ 192 := hctx.qBound 0 h0Lt
  have hq0Le192 : (ctx.rcAt 0).numQueries ≤ 192 := by omega
  obtain ⟨halAfterQ, hqSz, hqVal⟩ :=
    sampleQueryIndicesWith_eq_of_aligned_flush hal8 (hctx.qPos 0 h0Lt) hq0Le192 rd0.hqs
  let r7 : R7State := ⟨r6, (rd0.nextOod[0]!).2, (rd0.nextOod[1]!).2⟩
  have hAbs7 := dbAbsorbInfo_of_noCol hNoCol k0.hFlDb
  have hr7Db : dbR7OfStGen ctx D (k0.yFl 0) = some r7 :=
    dbR7OfStGen_eq hAbs7 hr6Db hPreO10 hPreO11
  have hNoPow : ¬ whirPow0BadAtGen ctx D (k0.yFl 0) k0.yPow := fun hb =>
    hNoKey _ k0.yPow k0.hPowDb (Or.inr ⟨_, k0.nonce.val, k0.yFl 0, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
      ⟨_, hAbs7, Or.inl ⟨rfl, hb⟩⟩⟩)
  have hlogLt : ctx.logLeaves0 < 64 := by
    have := hctx.domEq 0 h0Lt; have := hctx.domLe32 0 h0Lt; change ctx.logLeavesAt 0 < 64; omega
  let wsPow := xofWords fun i : Fin 24 => k0.yPow i.succ
  let qIdx : Fin (ctx.rcAt 0).numQueries → Fin (2 ^ ctx.logLeaves0) := fun j =>
    ⟨maskQueryWord ctx.logLeaves0 (wsPow ⟨j.val, by omega⟩), maskQueryWord_lt hlogLt _⟩
  let qPts0 : Fin (ctx.rcAt 0).numQueries → Fp5Model := fun j =>
    cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)
  have hqIdxEq : ∀ j : Fin (ctx.rcAt 0).numQueries,
      (⟨rd0.queries[j.val]'(by omega), k0.hOpenExt.2.1 j.val (by omega)⟩ : Fin (2 ^ ctx.logLeaves0)) =
        qIdx j := fun j => Fin.ext (hqVal j)
  have hNoPowBody : ¬ ((checkPowDigest (ctx.rcAt 0).qpow (k0.yPow 0) = true ∧
      ∀ j : Fin (ctx.rcAt 0).numQueries, qIdx j ∈ r8BadQuerySetGen ctx D r7) ∨
    xofHitAt wsPow (ctx.rcAt 0).numQueries fun srM =>
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      shiftBatchBad (dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot)
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2) (r5.claim3Gen ctx)
        (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) (GoldilocksExt5.toModel (rd0.nextOod[0]!).2)
        (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) (GoldilocksExt5.toModel (rd0.nextOod[1]!).2)
        qPts0 (fun j => w₃ (qPts0 j)) srM) := fun hb =>
    hNoPow ⟨hm1Ge, hlogLt, hq0Bound, r7, hr7Db, hb⟩
  have hpowChk0 : checkPowDigest (ctx.rcAt 0).qpow (k0.yPow 0) = true := by
    have h1 := k0.hPowExt.2.2.1; rw [hctx.qpowEq 0 h0Lt, hpowUnp.2] at h1; exact h1
  have hNotAllInB : ¬ ∀ j : Fin (ctx.rcAt 0).numQueries, qIdx j ∈ r8BadQuerySetGen ctx D r7 := fun hall =>
    hNoPowBody (Or.inl ⟨hpowChk0, hall⟩)
  have hflT5 : chFlushWith H rd0.t5 = rd0.t5 := by unfold chFlushWith; simp [halAfterQ.1]
  obtain ⟨p8, x8, hsc8, hNoShift'⟩ := xofHitAt_not_elim (fun hh => hNoPowBody (Or.inr hh))
  have hsrEq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hflT5]) hsc8 rd0.hshift).1
  have hNoShift : ¬ shiftBatchBad (dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot)
      (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2) (r5.claim3Gen ctx)
      (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) (GoldilocksExt5.toModel (rd0.nextOod[0]!).2)
      (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) (GoldilocksExt5.toModel (rd0.nextOod[1]!).2)
      qPts0
      (fun j => foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j))
      (GoldilocksExt5.toModel rd0.shiftRand) := by rw [hsrEq]; exact hNoShift'
  have hR8Eq := dbR8EntryGen_eq hm1Ge hlogLt hq0Bound (dbAbsorbInfo_of_noCol hNoCol k0.hAbsPowDb) hr7Db
    (dbPowInfo_of_noCol hNoCol k0.hPowDb) (hsrEq ▸ hsc8)
  have hclOutEq : GoldilocksExt5.toModel rd0.claimOut =
      r5.claim3Gen ctx +
      GoldilocksExt5.toModel rd0.shiftRand * GoldilocksExt5.toModel (rd0.nextOod[0]!).2 +
      (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd0.nextOod[1]!).2 +
      ∑ j : Fin (ctx.rcAt 0).numQueries,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
          foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
            (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) := by
    rw [rd0.hclOut, ← hr5Cl]
    have ho1Sum : ∑ i : Fin rd0.nextOod.size,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (1 + i.val) * GoldilocksExt5.toModel rd0.nextOod[i.val].2 =
        GoldilocksExt5.toModel rd0.shiftRand * GoldilocksExt5.toModel (rd0.nextOod[0]!).2 +
        (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd0.nextOod[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr ho1Sz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, ho10E, ho11E]
    have hfqSum : ∑ j : Fin rd0.foldedQueries.size,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (1 + rd0.nextOod.size + j.val) *
          GoldilocksExt5.toModel rd0.foldedQueries[j.val].2 =
        ∑ j : Fin (ctx.rcAt 0).numQueries,
          (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
            foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
              (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) := by
      rw [← Equiv.sum_comp (finCongr (rd0.hfqSz.trans hqSz).symm)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have halj := (hfqAlign ⟨j.val, by omega⟩).1
      rw [hqIdxEq j] at halj
      simp only [finCongr_apply, Fin.val_cast, ho1Sz]; rw [halj]
    rw [ho1Sum, hfqSum]; ring
  have hqPts0Eq : ∀ j : Fin (ctx.rcAt 0).numQueries,
      qPts0 j = GoldilocksExt5.toModel (rd0.foldedQueries[j.val]!).1 := fun j => by
    have hptj := (hfqAlign ⟨j.val, by omega⟩).2
    rw [hqIdxEq j] at hptj
    rw [getElem!_pos rd0.foldedQueries j.val (by have := rd0.hfqSz; omega), hptj]
  let e1 : RoundEntryState ctx.m1 :=
    ⟨rd0.nextRoot,
     whirWeightShift (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2)
       (GoldilocksExt5.toModel rd0.shiftRand)
       (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)
       (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) qPts0,
     r5.claim3Gen ctx +
       GoldilocksExt5.toModel rd0.shiftRand * GoldilocksExt5.toModel (rd0.nextOod[0]!).2 +
       (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd0.nextOod[1]!).2 +
       ∑ j : Fin (ctx.rcAt 0).numQueries,
         (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
           foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
             (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j)⟩
  refine ⟨e1, qPts0, hR8Eq, rfl, hclOutEq.symm,
    by dsimp only [e1, wt2, wt1, wt0, α1M, α0M]; rw [hbo0, hbo1],
    hqPts0Eq, ho1Sz, rd0.hfqSz.trans hqSz, ?_⟩
  -- Backward peel from Round 1 entry claim to Round 0 batched codeword `(P₀, B₀)`
  rintro ⟨P₁, hP₁L1, hR1Cl⟩
  have hP1Deg1 : P₁.degree < (2 ^ ctx.m1 : ℕ) := by
    change P₁.degree < (2 ^ ctx.mAt 1 : ℕ)
    rw [← hctx.dEq 1 h1Lt]; exact (mem_singleJohnsonList.mp hP₁L1).1
  have hR1_exp : e1.claim =
      whirClaimSum (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2) (polyTable ctx.m1 P₁) +
      GoldilocksExt5.toModel rd0.shiftRand * P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) +
      (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) +
      ∑ j : Fin (ctx.rcAt 0).numQueries,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) * P₁.eval (qPts0 j) := by
    rw [hR1Cl]; exact whirClaimSum_whirWeightShift _ _ _ _ _ hP1Deg1
  have hShiftZero :
      (r5.claim3Gen ctx - whirClaimSum (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2)
          (polyTable ctx.m1 P₁)) +
        GoldilocksExt5.toModel rd0.shiftRand *
          (GoldilocksExt5.toModel (rd0.nextOod[0]!).2 - P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)) +
        (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 *
          (GoldilocksExt5.toModel (rd0.nextOod[1]!).2 - P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[1]!).1)) +
        ∑ j : Fin (ctx.rcAt 0).numQueries,
          (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
            (foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
                (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) - P₁.eval (qPts0 j)) = 0 := by
    have hsub := sub_eq_zero.mpr hR1_exp
    dsimp only [e1] at hsub
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linear_combination hsub
  have hP1Match :
      r5.claim3Gen ctx = whirClaimSum (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2)
        (polyTable ctx.m1 P₁) ∧
      GoldilocksExt5.toModel (rd0.nextOod[0]!).2 = P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) ∧
      ∀ j : Fin (ctx.rcAt 0).numQueries,
        foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
          (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) = P₁.eval (qPts0 j) := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne; exact hNoShift ⟨P₁, hP₁L1, Or.inl hne, hShiftZero⟩
    · by_contra hne; exact hNoShift ⟨P₁, hP₁L1, Or.inr (Or.inl hne), hShiftZero⟩
    · intro j; by_contra hne; exact hNoShift ⟨P₁, hP₁L1, Or.inr (Or.inr (Or.inr ⟨j, hne⟩)), hShiftZero⟩
  let G : Finset (Fin (2 ^ ctx.logLeaves0)) := Finset.univ.filter fun idx =>
    foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
      (cosetRep3 ctx.logDom0 ctx.logLeaves0) (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
    P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)
  have hGcard : (ctx.rcAt 0).cert.thrLo ≤ 8 * G.card := by
    by_contra hlt; push Not at hlt
    have hBeqG : r8BadQuerySetGen ctx D r7 = G :=
      r8BadQuerySetGen_eq_of_unique hP₁L1 hP1Match.2.1.symm
        (fun P hP hev => hOod1Uniq P hP P₁ hP₁L1 (hev.trans hP1Match.2.1)) hlt
    apply hNotAllInB; intro j; rw [hBeqG]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP1Match.2.2 j⟩
  have hP1Deg : P₁.degree < ((ctx.rcAt 0).cert.d / 8 : ℕ) := by
    have hd1 := (mem_singleJohnsonList.mp hP₁L1).1
    have hdEq : (ctx.rcAt 0).cert.d / 8 = (ctx.rcAt 1).cert.d := by
      have h8 : (ctx.rcAt 0).cert.d = 8 * (ctx.rcAt 1).cert.d := hctx.dDiv8 (k := 0) h1Lt
      omega
    rwa [hdEq]
  rcases whir_three_fold_reconstruct_259 (hctx.domEq 0 h0Lt) (hctx.domLe32 0 h0Lt) (hctx.κGe3 0 h0Lt)
      (hctx.sub1Ok259 0 h0Lt) (hctx.sub2Ok259 0 h0Lt) (hctx.sub3Ok259 0 h0Lt) w₀ α0M α1M
      (GoldilocksExt5.toModel rd0.roundAlphas[2]!) hP1Deg hGcard
      (fun idx hidx => (Finset.mem_filter.mp hidx).2) with
    hL1 | hL2 | hL3 | ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hFold3⟩
  · exact False.elim (hNoBad3 (Or.inl hL1))
  · exact False.elim (hNoBad4 (Or.inl hL2))
  · exact False.elim (hNoBad5 (Or.inl hL3))
  · have hP₀L0 : P₀ ∈ L₀ := by
      rw [mem_singleJohnsonList]
      refine ⟨hP₀Deg, hB₀Card.trans (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hB₀Sub hx, hB₀Ag x hx⟩)⟩
    have hpt3 : polyTable ctx.m1 P₁ =
        foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
          (foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P₀))) := by
      rw [← hFold3, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly]
    have hCl2 : r4.claim2Gen ctx = whirClaimSum wt2
        (foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P₀))) := by
      by_contra hne; refine hNoBad5 (Or.inr ⟨P₀, hP₀L0, hne, ?_⟩); rw [← hpt3]; exact hP1Match.1
    have hCl1 : r3.claim1Gen ctx = whirClaimSum wt1 (foldFirst α0M (polyTable (ctx.m1 + 3) P₀)) := by
      by_contra hne; exact hNoBad4 (Or.inr ⟨P₀, hP₀L0, hne, hCl2⟩)
    have hCl0 : r2.claim0Gen ctx = whirClaimSum wt0 (polyTable (ctx.m1 + 3) P₀) := by
      by_contra hne; exact hNoBad3 (Or.inr ⟨P₀, hP₀L0, hne, hCl1⟩)
    have hP₀Deg2 : P₀.degree < (2 ^ (ctx.m1 + 3) : ℕ) := by
      have hmEq : ctx.m1 + 3 = ctx.m0 := by unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega
      rw [hmEq]; change P₀.degree < (2 ^ ctx.mAt 0 : ℕ)
      rw [← hctx.dEq 0 h0Lt]; exact hP₀Deg
    have hwt0Exp := whirClaimSum_whirWeight0 (ctx.evalPt3 hm1Ge) (GoldilocksExt5.toModel combRand)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1) hP₀Deg2
    rw [mleEval_polyTable_evalPt3 hm1Ge P₀] at hwt0Exp
    have hBatchedEq : r1.batchedClaimGen ctx = Multilinear.mleEval (polyTable ctx.m0 P₀) ctx.evalPt := by
      by_contra hne
      refine hNoCombBad ⟨P₀, hP₀L0, Or.inl hne, ?_⟩
      have hsub := sub_eq_zero.mpr (hCl0.trans hwt0Exp)
      dsimp only [R2State.claim0Gen, r2] at hsub
      linear_combination hsub
    exact ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩

/-! ### Unified Inductive Chain Composition (`whirInterChainGen_peel`: Rounds `1..R-1` + Terminal!) -/

private theorem whirInterChain_exists_suffix {H : WhirHashOracle} {p : WhirParams}
    {bg : GoldilocksExt5} {zOpt : Option GoldilocksExt5} {qAt : ℕ → ℕ}
    {r rem : ℕ} {c0 cE : TwoCursor} {ch0 chE : V7Challenger} {cl0 clE : GoldilocksExt5}
    {r0 rE : Digest64} {f0 fE : Array GoldilocksExt5} {g0 gE : Array GluedClaim}
    (chain : WhirInterChain H p bg zOpt qAt r rem c0 ch0 cl0 r0 f0 g0 cE chE clE rE fE gE) :
    ∃ fTail gTail, fE = f0 ++ fTail ∧ gE = g0 ++ gTail := by
  induction chain with
  | nil => exact ⟨#[], #[], by simp, by simp⟩
  | cons rd rest ih =>
    obtain ⟨fT, gT, hf, hg⟩ := ih
    exact ⟨rd.roundAlphas ++ fT, rd.gluedAdded ++ gT,
      by rw [hf, Array.append_assoc], by rw [hg, Array.append_assoc]⟩

private theorem whirInterChain_folds_size {H : WhirHashOracle} {p : WhirParams}
    {bg : GoldilocksExt5} {zOpt : Option GoldilocksExt5} {qAt : ℕ → ℕ}
    (hk3 : p.foldingFactor = 3)
    {r rem : ℕ} {c0 cE : TwoCursor} {ch0 chE : V7Challenger} {cl0 clE : GoldilocksExt5}
    {r0 rE : Digest64} {f0 fE : Array GoldilocksExt5} {g0 gE : Array GluedClaim}
    (chain : WhirInterChain H p bg zOpt qAt r rem c0 ch0 cl0 r0 f0 g0 cE chE clE rE fE gE) :
    fE.size = f0.size + 3 * rem := by
  induction chain with
  | nil => simp
  | cons rd rest ih =>
    have hal : rd.roundAlphas.size = 3 := by
      have := (runSumcheckRoundsWith_extract rd.hsc).1; omega
    rw [ih, Array.size_append, hal]; omega

private theorem arr_getElem!_suf_cons3 (fullPoint : Array GoldilocksExt5) (off m : ℕ) :
    let suf (o k : ℕ) : Fin k → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[o + i.val]!
    Fin.cons (GoldilocksExt5.toModel fullPoint[off]!)
      (Fin.cons (GoldilocksExt5.toModel fullPoint[off + 1]!)
        (Fin.cons (GoldilocksExt5.toModel fullPoint[off + 2]!) (suf (off + 3) m))) =
    suf off (m + 3) := by
  intro suf; funext i
  refine Fin.cases (by simp [suf]) (fun i1 => ?_) i
  refine Fin.cases (by simp [suf]) (fun i2 => ?_) i1
  refine Fin.cases (by simp only [Fin.cons_succ, Fin.cons_zero, suf, Fin.val_succ, Fin.val_zero]) (fun i3 => ?_) i2
  simp only [Fin.cons_succ, suf, Fin.val_succ]; congr 2; omega

private theorem gluedRound_sum_eq_at {H : WhirHashOracle} {p : WhirParams} {r : ℕ}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5}
    {rootIn : Digest64} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    {qCount foldStart o m : ℕ}
    (rd : WhirInterRoundData H p r curIn chIn claimIn rootIn batchGamma zookRhoOpt qCount foldStart)
    (ho : foldStart = o) (fullPoint : Array GoldilocksExt5) (hsz : o + m = fullPoint.size)
    (ho2 : rd.nextOod.size = 2) (hfq : rd.foldedQueries.size = qCount)
    (qPts : Fin qCount → Fp5Model)
    (hqPts : ∀ j : Fin qCount, qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) :
    (∑ i : Fin rd.gluedAdded.size,
      GoldilocksExt5.toModel rd.gluedAdded[i.val].scalar *
        GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval rd.gluedAdded[i.val].point
          (fullPoint.extract rd.gluedAdded[i.val].foldStart fullPoint.size))) =
    GoldilocksExt5.toModel rd.shiftRand *
      (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[o + j.val]!) +
        GoldilocksExt5.toModel fullPoint[o + j.val]! *
          (GoldilocksExt5.toModel (rd.nextOod[0]!).1) ^ (2 ^ j.val))) +
    (GoldilocksExt5.toModel rd.shiftRand) ^ 2 *
      (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[o + j.val]!) +
        GoldilocksExt5.toModel fullPoint[o + j.val]! *
          (GoldilocksExt5.toModel (rd.nextOod[1]!).1) ^ (2 ^ j.val))) +
    ∑ i : Fin qCount,
      (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + i.val) *
        (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[o + j.val]!) +
          GoldilocksExt5.toModel fullPoint[o + j.val]! * (qPts i) ^ (2 ^ j.val))) := by
  subst ho
  exact gluedRound_sum_eq rd fullPoint hsz ho2 hfq qPts hqPts

/-- **Generalized Final Round Step (`whirFinalRoundGen_step`):**
Works uniformly at `rFin = ctx.numRounds - 1` for ANY `R ∈ {4, 5, 6}`! -/
theorem whirFinalRoundGen_step
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGen ctx D)
    {rFin : ℕ} (hrFinEq : rFin = ctx.numRounds - 1)
    {stIn : Digest64} {eFin : RoundEntryState (ctx.mAt (ctx.numRounds - 1))}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5} {curRoot : Digest64}
    (heFinDb : dbRoundEntryGen ctx (ctx.numRounds - 1) D stIn = some eFin)
    (hmIn : ChMeta chIn (6 * rFin + 2).toUInt64 stIn ByteArray.empty)
    (heFinRoot : eFin.root = curRoot)
    (hclIn : eFin.claim = GoldilocksExt5.toModel claimIn)
    (rdFin : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct rFin
      curIn chIn claimIn curRoot (ctx.rcAt rFin).numQueries)
    (kFin : FinalRoundKeysInDbGen ctx.numRounds rFin D ctx.pAct curIn chIn claimIn curRoot
      (ctx.rcAt rFin).numQueries rdFin) :
    ∃ (ts0 : TermScState ctx.fln),
      dbTermStartGen ctx D (kFin.yPowAbs 0) = some ts0 ∧
      (∀ s : Fin ctx.fln → Fp5Model,
        Multilinear.mleEval ts0.wt s =
          Multilinear.mleEval
            (foldFirst (GoldilocksExt5.toModel rdFin.roundAlphas[2]!)
              (foldFirst (GoldilocksExt5.toModel rdFin.roundAlphas[1]!)
                (foldFirst (GoldilocksExt5.toModel rdFin.roundAlphas[0]!)
                  (castRoundEntry (WhirQromGenCtx.OK.mAt_step (by have := hctx.numRoundsGe2; omega : ctx.numRounds - 1 < ctx.numRounds)) eFin).wt)))
            (s ∘ finCongr (by unfold WhirQromGenCtx.mAt; have := hctx.numRoundsGe2; omega))) ∧
      ts0.poly = polyTable ctx.fln (polyOfArrayExt5 rdFin.residual) ∧
      ts0.claim = GoldilocksExt5.toModel rdFin.claimOut ∧
      (ts0.claim = whirClaimSum ts0.wt ts0.poly →
        ∃ PFin ∈ dbRoundJohnsonList D ctx.pAct (ctx.numRounds - 1) (ctx.rcAt (ctx.numRounds - 1)) eFin.root,
          eFin.claim = whirClaimSum eFin.wt (polyTable (ctx.mAt (ctx.numRounds - 1)) PFin)) := by
  subst hrFinEq; subst heFinRoot
  have hRge2 := hctx.numRoundsGe2
  have hR6 := hctx.numRoundsLe6
  let k := ctx.numRounds - 1
  have hkLt : k < ctx.numRounds := by omega
  have hmeq : ctx.mAt (k + 1) = ctx.fln := by unfold WhirQromGenCtx.mAt; dsimp only [k]; omega
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGen ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDbFor ctx.numRounds D
  let rBase : UInt64 := (6 * k + 2).toUInt64
  let mOut := ctx.mAt (k + 1)
  let eFinC : RoundEntryState (mOut + 3) := castRoundEntry (WhirQromGenCtx.OK.mAt_step hkLt) eFin
  have heFinCDb : dbEntryAtGen ctx k D stIn = some eFinC := dbEntryAtGen_eq hkLt heFinDb
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hsaltLe := shapeValid_zkSaltBytes_le_qrom_gen hctx
  have h23 : (2 : ℕ) ^ 3 = 8 := rfl
  have hrSc1 : (rBase + 1).toNat = 6 * k + 3 := by dsimp only [rBase, k]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc2 : (rBase + 2).toNat = 6 * k + 4 := by dsimp only [rBase, k]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc3 : (rBase + 3).toNat = 6 * k + 5 := by dsimp only [rBase, k]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrAbs1 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 1) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc1]
    left; right; dsimp only [k]; omega
  have hrAbs2 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 2) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc2]
    left; right; dsimp only [k]; omega
  have hrAbs3 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 3) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc3]
    left; right; dsimp only [k]; omega
  have hrPowFin : isWhirPowRoundFor ctx.numRounds (6 * ctx.numRounds + 1).toUInt64 = true := by
    have htn : (6 * ctx.numRounds + 1).toUInt64.toNat = 6 * ctx.numRounds + 1 := by simp [Nat.toUInt64]; omega
    unfold isWhirPowRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
    left; exact ⟨by omega, trivial⟩
  have hNoSc1 : ∀ stP d y, D (absorb1Key (rBase + 1) stP d) = some y →
      ¬ whirInterSc1BadAtGen ctx k (dbEntryAtGen ctx k) D stP (digest64Bytes d) y := fun stP d y hD hb => by
    refine hNoKey _ y hD (Or.inl ⟨_, rBase + 1, stP, digest64Bytes d, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))⟩)
    have hkEq : ((rBase + 1).toNat - 3) / 6 = k := by omega
    rwa [hkEq]
  have hNoSc2 : ∀ stP d y, D (absorb1Key (rBase + 2) stP d) = some y →
      ¬ whirInterSc2BadAtGen ctx k (dbEntryAtGen ctx k) rBase D stP (digest64Bytes d) y := fun stP d y hD hb => by
    refine hNoKey _ y hD (Or.inl ⟨_, rBase + 2, stP, digest64Bytes d, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)))))))⟩)
    have hkEq : ((rBase + 2).toNat - 3) / 6 = k := by omega
    rwa [hkEq]
  have hNoSc3 : ∀ stP d y, D (absorb1Key (rBase + 3) stP d) = some y →
      ¬ whirInterSc3BadAtGen ctx k (dbEntryAtGen ctx k) rBase D stP (digest64Bytes d) y := fun stP d y hD hb => by
    refine hNoKey _ y hD (Or.inl ⟨_, rBase + 3, stP, digest64Bytes d, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))))⟩)
    have hkEq : ((rBase + 3).toNat - 3) / 6 = k := by omega
    rwa [hkEq]
  -- === 3 sumcheck steps ===
  obtain ⟨_, hchSc0, hchScL, hsig0, hsigL⟩ := kFin.hSc0
  obtain ⟨_, _, _, hsc0_s, hsc0_e⟩ := kFin.hScStep 0
  obtain ⟨_, _, _, hsc1_s, hsc1_e⟩ := kFin.hScStep 1
  obtain ⟨_, _, _, hsc2_s, hsc2_e⟩ := kFin.hScStep 2
  change sampleChallengeExt5With H
    (observeTaggedWith H (kFin.chsSc 0) .whirSumcheck (encodeSumcheckRound (kFin.c0s 0) (kFin.c2s 0))) =
    some (kFin.chsSc 1, rdFin.roundAlphas[0]!) at hsc0_s
  change kFin.sigmasSc 1 = sumcheckEvalDeg2 (kFin.c0s 0)
    (sumcheckRecoverC1 (kFin.sigmasSc 0) (kFin.c0s 0) (kFin.c2s 0)) (kFin.c2s 0) rdFin.roundAlphas[0]! at hsc0_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (kFin.chsSc 1) .whirSumcheck (encodeSumcheckRound (kFin.c0s 1) (kFin.c2s 1))) =
    some (kFin.chsSc 2, rdFin.roundAlphas[1]!) at hsc1_s
  change kFin.sigmasSc 2 = sumcheckEvalDeg2 (kFin.c0s 1)
    (sumcheckRecoverC1 (kFin.sigmasSc 1) (kFin.c0s 1) (kFin.c2s 1)) (kFin.c2s 1) rdFin.roundAlphas[1]! at hsc1_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (kFin.chsSc 2) .whirSumcheck (encodeSumcheckRound (kFin.c0s 2) (kFin.c2s 2))) =
    some (kFin.chsSc (Fin.last 3), rdFin.roundAlphas[2]!) at hsc2_s
  change kFin.sigmasSc (Fin.last 3) = sumcheckEvalDeg2 (kFin.c0s 2)
    (sumcheckRecoverC1 (kFin.sigmasSc 2) (kFin.c0s 2) (kFin.c2s 2)) (kFin.c2s 2) rdFin.roundAlphas[2]! at hsc2_e
  rw [hchSc0] at hsc0_s; rw [hsig0] at hsc0_e
  have heFinCRoot : eFinC.root = eFin.root := castRoundEntry_root _ eFin
  have heFinCCl : eFinC.claim = GoldilocksExt5.toModel claimIn := (castRoundEntry_claim _ eFin).trans hclIn
  let w₀ := dbExtractRoundWord D ctx.pAct k eFinC.root
  let L₀ := dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) eFinC.root
  -- Step 1
  obtain ⟨yS0, yA1, hDS0, hDA1, hm1⟩ := kFin.hScDb 0
  have hr1E : rBase + (0 + 1 : ℕ).toUInt64 = rBase + 1 := rfl
  change D (absorb1Key (rBase + (0 + 1 : ℕ).toUInt64) (kFin.chsSc 0).state (yS0 0)) = some yA1 at hDA1
  change ChMeta (kFin.chsSc 1) (rBase + (0 + 1 : ℕ).toUInt64) (yA1 0) ByteArray.empty at hm1
  rw [hr1E, hchSc0, hmIn.2.2.2.1] at hDA1; rw [hr1E] at hm1
  have hdS0 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kFin.c0s 0) (kFin.c2s 0)) = yS0 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS0
  have hPreS0 := dbPreimageSc_of_noCol hNoCol hDS0
  have hm_sc0 : ChMeta (observeTaggedWith H chIn .whirSumcheck (encodeSumcheckRound (kFin.c0s 0) (kFin.c2s 0)))
      rBase stIn (digest64Bytes (yS0 0)) := by
    unfold observeTaggedWith; rw [hdS0]; exact observeDigest64_meta_empty hmIn (yS0 0)
  obtain ⟨_, hal1⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc0
    (by rw [digest64Bytes_size]; decide) hrAbs1 (absorbMsg_digest64_size_le (rBase + 1) _ _) hDA1
  have hNoHit1 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA1 i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))) α0M ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) eFinC.wt
        eFinC.claim (GoldilocksExt5.toModel (kFin.c0s 0)) (GoldilocksExt5.toModel (kFin.c2s 0)) α0M :=
    fun hh => hNoSc1 stIn (yS0 0) yA1 hDA1
      ⟨yS0 0, eFinC, kFin.c0s 0, kFin.c2s 0, decodeDigest64_digest64Bytes _, heFinCDb, hPreS0, hh⟩
  obtain ⟨p1, x1, hsc1, hNoBad1'⟩ := xofHit1_not_elim hNoHit1
  have hα0Eq := (sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1 hsc0_s).1
  have hNoBad1 : ¬ (lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 1) / 2)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rdFin.roundAlphas[0]!) ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) eFinC.wt
        eFinC.claim (GoldilocksExt5.toModel (kFin.c0s 0)) (GoldilocksExt5.toModel (kFin.c2s 0))
        (GoldilocksExt5.toModel rdFin.roundAlphas[0]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1 = ((ctx.rcAt k).cert.thrLo + 1) / 2 := by omega
    rw [← this, hα0Eq]; exact hNoBad1'
  let s1 : InterSc1State mOut := ⟨eFinC, kFin.c0s 0, kFin.c2s 0, rdFin.roundAlphas[0]!⟩
  have hs1Db : dbInterSc1 (dbEntryAtGen ctx k) rBase D (yA1 0) = some s1 :=
    dbInterSc1_eq (dbAbsorbInfo_of_noCol hNoCol hDA1) heFinCDb hPreS0 (hα0Eq ▸ hsc1)
  have hs1Cl : s1.claim1 = GoldilocksExt5.toModel (kFin.sigmasSc 1) := by
    unfold InterSc1State.claim1; dsimp only [s1]; rw [heFinCCl, hsc0_e, sumcheckEvalDeg2_refines]
  -- Step 2
  obtain ⟨yS1, yA2, hDS1, hDA2, hm2⟩ := kFin.hScDb 1
  have hr2E : rBase + (1 + 1 : ℕ).toUInt64 = rBase + 2 := rfl
  have hr12 : (rBase + 1) + 1 = rBase + 2 := by rw [add_assoc]; rfl
  change D (absorb1Key (rBase + (1 + 1 : ℕ).toUInt64) (kFin.chsSc 1).state (yS1 0)) = some yA2 at hDA2
  change ChMeta (kFin.chsSc 2) (rBase + (1 + 1 : ℕ).toUInt64) (yA2 0) ByteArray.empty at hm2
  rw [hr2E, hm1.2.2.2.1] at hDA2; rw [hr2E] at hm2
  have hdS1 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kFin.c0s 1) (kFin.c2s 1)) = yS1 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS1
  have hPreS1 := dbPreimageSc_of_noCol hNoCol hDS1
  have hm_sc1 : ChMeta (observeTaggedWith H (kFin.chsSc 1) .whirSumcheck (encodeSumcheckRound (kFin.c0s 1) (kFin.c2s 1)))
      (rBase + 1) (yA1 0) (digest64Bytes (yS1 0)) := by
    unfold observeTaggedWith; rw [hdS1]; exact observeDigest64_meta_empty hm1 (yS1 0)
  obtain ⟨_, hal2⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc1
    (by rw [digest64Bytes_size]; decide) (hr12.symm ▸ hrAbs2)
    (absorbMsg_digest64_size_le ((rBase + 1) + 1) _ _) (by rw [hr12]; exact hDA2)
  let α0M := GoldilocksExt5.toModel rdFin.roundAlphas[0]!
  let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
  have hNoHit2 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA2 i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))) α1M ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (kFin.c0s 1)) (GoldilocksExt5.toModel (kFin.c2s 1)) α1M :=
    fun hh => hNoSc2 (yA1 0) (yS1 0) yA2 hDA2
      ⟨yS1 0, s1, kFin.c0s 1, kFin.c2s 1, decodeDigest64_digest64Bytes _, hs1Db, hPreS1, hh⟩
  obtain ⟨p2, x2, hsc2, hNoBad2'⟩ := xofHit1_not_elim hNoHit2
  have hα1Eq := (sampleChallengeExt5With_eq_of_aligned_some hal2 hsc2 hsc1_s).1
  have hNoBad2 : ¬ (lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 3) / 4)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rdFin.roundAlphas[1]!) ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (kFin.c0s 1)) (GoldilocksExt5.toModel (kFin.c2s 1))
        (GoldilocksExt5.toModel rdFin.roundAlphas[1]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2 = ((ctx.rcAt k).cert.thrLo + 3) / 4 := by omega
    rw [← this, hα1Eq]; exact hNoBad2'
  let s2 : InterSc2State mOut := ⟨s1, kFin.c0s 1, kFin.c2s 1, rdFin.roundAlphas[1]!⟩
  have hs2Db : dbInterSc2 (dbEntryAtGen ctx k) rBase D (yA2 0) = some s2 :=
    dbInterSc2_eq (dbAbsorbInfo_of_noCol hNoCol hDA2) hs1Db hPreS1 (hα1Eq ▸ hsc2)
  have hs2Cl : s2.claim2 = GoldilocksExt5.toModel (kFin.sigmasSc 2) := by
    unfold InterSc2State.claim2; dsimp only [s2]; rw [hs1Cl, hsc1_e, sumcheckEvalDeg2_refines]
  -- Step 3
  obtain ⟨yS2, yA3, hDS2, hDA3, hm3'⟩ := kFin.hScDb 2
  have hr3E : rBase + (2 + 1 : ℕ).toUInt64 = rBase + 3 := rfl
  have hr23 : (rBase + 2) + 1 = rBase + 3 := by rw [add_assoc]; rfl
  change D (absorb1Key (rBase + (2 + 1 : ℕ).toUInt64) (kFin.chsSc 2).state (yS2 0)) = some yA3 at hDA3
  change ChMeta (kFin.chsSc (Fin.last 3)) (rBase + (2 + 1 : ℕ).toUInt64) (yA3 0) ByteArray.empty at hm3'
  rw [hr3E, hm2.2.2.2.1] at hDA3; rw [hr3E] at hm3'
  have hm3 : ChMeta rdFin.t1 (rBase + 3) (yA3 0) ByteArray.empty := by rwa [← hchScL]
  have hdS2 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kFin.c0s 2) (kFin.c2s 2)) = yS2 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS2
  have hPreS2 := dbPreimageSc_of_noCol hNoCol hDS2
  have hm_sc2 : ChMeta (observeTaggedWith H (kFin.chsSc 2) .whirSumcheck (encodeSumcheckRound (kFin.c0s 2) (kFin.c2s 2)))
      (rBase + 2) (yA2 0) (digest64Bytes (yS2 0)) := by
    unfold observeTaggedWith; rw [hdS2]; exact observeDigest64_meta_empty hm2 (yS2 0)
  obtain ⟨_, hal3⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc2
    (by rw [digest64Bytes_size]; decide) (hr23.symm ▸ hrAbs3)
    (absorbMsg_digest64_size_le ((rBase + 2) + 1) _ _) (by rw [hr23]; exact hDA3)
  let α1M := GoldilocksExt5.toModel rdFin.roundAlphas[1]!
  let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
  have hNoHit3 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA3 i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))) α2M ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (kFin.c0s 2)) (GoldilocksExt5.toModel (kFin.c2s 2)) α2M :=
    fun hh => hNoSc3 (yA2 0) (yS2 0) yA3 hDA3
      ⟨yS2 0, s2, kFin.c0s 2, kFin.c2s 2, decodeDigest64_digest64Bytes _, hs2Db, hPreS2, hh⟩
  obtain ⟨p3, x3, hsc3, hNoBad3'⟩ := xofHit1_not_elim hNoHit3
  have hα2Eq := (sampleChallengeExt5With_eq_of_aligned_some hal3 hsc3 hsc2_s).1
  have hNoBad3 : ¬ (lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 7) / 8)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rdFin.roundAlphas[2]!) ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (kFin.c0s 2)) (GoldilocksExt5.toModel (kFin.c2s 2))
        (GoldilocksExt5.toModel rdFin.roundAlphas[2]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3 = ((ctx.rcAt k).cert.thrLo + 7) / 8 := by omega
    rw [← this, hα2Eq]; exact hNoBad3'
  let s3 : InterSc3State mOut := ⟨s2, kFin.c0s 2, kFin.c2s 2, rdFin.roundAlphas[2]!⟩
  have hs3Db : dbInterSc3 (dbEntryAtGen ctx k) rBase D (yA3 0) = some s3 :=
    dbInterSc3_eq (dbAbsorbInfo_of_noCol hNoCol hDA3) hs2Db hPreS2 (hα2Eq ▸ hsc3)
  have hs3Cl : s3.claim3 = GoldilocksExt5.toModel rdFin.claimOut := by
    unfold InterSc3State.claim3; dsimp only [s3]
    rw [hs2Cl, ← hsigL, hsc2_e, sumcheckEvalDeg2_refines]
  -- === Residual + PoW + query consistency (`6*R`, `6*R + 1`) ===
  have hDResAbs : D (absorb1Key (6 * ctx.numRounds).toUInt64 (yA3 0) (kFin.yRes 0)) = some kFin.yResAbs := by
    have h := kFin.hResAbsDb; rw [hm3.2.2.2.1] at h; exact h
  have hdRes : H.hashBytes .whirSumcheck rdFin.resBytes = kFin.yRes 0 := by
    rw [rdFin.hresBytes]
    exact whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (resArrBytes_size_le kFin.hResLe) kFin.hResDb
  have hPreRes := dbPreimageRes_of_noCol hNoCol rdFin.hresSz kFin.hResDb
  have hm_res : ChMeta (observeTaggedWith H rdFin.t1 .whirSumcheck rdFin.resBytes)
      (rBase + 3) (yA3 0) (digest64Bytes (kFin.yRes 0)) := by
    unfold observeTaggedWith; rw [hdRes]; exact observeDigest64_meta_empty hm3 (kFin.yRes 0)
  have h6R : (rBase + 3) + 1 = (6 * ctx.numRounds).toUInt64 := by
    apply UInt64.toNat_inj.mp; dsimp only [rBase, k]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have h6R1 : (6 * ctx.numRounds).toUInt64 + 1 = (6 * ctx.numRounds + 1).toUInt64 := by
    apply UInt64.toNat_inj.mp; simp [Nat.toUInt64, UInt64.toNat_add]
  obtain ⟨hmFlRes, _, _, _⟩ := chFlushWith_meta_for (R := ctx.numRounds) hm_res
    (by rw [digest64Bytes_size]; decide)
    (absorbMsg_digest64_size_le ((rBase + 3) + 1) _ _) (by rw [h6R]; exact hDResAbs)
  have hdPowEq : H.hashBytes .whirPow (powMsg kFin.nonce.val (kFin.yResAbs 0)) = kFin.yPow 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) kFin.hPowDb
  have hpowUnp : kFin.tPow = chFlushWith H (observeTaggedWith H rdFin.t1 .whirSumcheck rdFin.resBytes) ∧
      kFin.dPow = kFin.yPow 0 :=
    powDigestWith_unp kFin.hPowExt.2.1 hmFlRes.2.2.2.1 hdPowEq
  have hm_t4 : ChMeta rdFin.t4 (6 * ctx.numRounds).toUInt64 (kFin.yResAbs 0) (digest64Bytes (kFin.yPow 0)) := by
    rw [kFin.hPowExt.2.2.2, hpowUnp.1, hpowUnp.2, ← h6R]
    exact observeDigest64_meta_empty hmFlRes (kFin.yPow 0)
  obtain ⟨_, halFin⟩ := chFlushWith_aligned_pow_for (R := ctx.numRounds) hNoCol hm_t4
    (h6R1.symm ▸ hrPowFin) (by rw [h6R1]; exact kFin.hPowAbsDb) kFin.hPowDb rfl
  have hqBound := hctx.qBound k hkLt
  have hqLe192 : (ctx.rcAt k).numQueries ≤ 192 := by omega
  obtain ⟨_, hqSz, hqVal⟩ :=
    sampleQueryIndicesWith_eq_of_aligned_flush halFin (hctx.qPos k hkLt) hqLe192 rdFin.hqs
  let rFinSt : FinalResStateGen ctx := ⟨s3, rdFin.residual⟩
  have hAbsRes := dbAbsorbInfo_of_noCol hNoCol hDResAbs
  have hrFinDb : dbFinalResGen ctx D (kFin.yResAbs 0) = some rFinSt :=
    dbFinalResGen_eq hAbsRes hs3Db hPreRes
  have hTermStartDb := dbTermStartGen_eq (by omega) (dbAbsorbInfo_of_noCol hNoCol kFin.hPowAbsDb) hrFinDb
  have hNoPowFin : ¬ whirFinalPowBadAtGen ctx D (kFin.yResAbs 0) kFin.yPow := fun hb => by
    have h6Rn : (6 * ctx.numRounds).toUInt64.toNat = 6 * ctx.numRounds := by simp [Nat.toUInt64]; omega
    exact hNoKey _ kFin.yPow kFin.hPowDb (Or.inr ⟨_, kFin.nonce.val, kFin.yResAbs 0, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
      ⟨_, hAbsRes, Or.inr (Or.inr ⟨h6Rn, hb⟩)⟩⟩)
  have hlogLt : ctx.logLeavesAt k < 64 := by
    have := hctx.domEq k hkLt; have := hctx.domLe32 k hkLt; omega
  let wsPow := xofWords fun i : Fin 24 => kFin.yPow i.succ
  let qIdx : Fin (ctx.rcAt k).numQueries → Fin (2 ^ ctx.logLeavesAt k) := fun j =>
    ⟨maskQueryWord (ctx.logLeavesAt k) (wsPow ⟨j.val, by omega⟩), maskQueryWord_lt hlogLt _⟩
  have hqIdxEq : ∀ j : Fin (ctx.rcAt k).numQueries,
      (⟨rdFin.queries[j.val]'(by omega), kFin.hOpenExt.2.1 j.val (by omega)⟩ : Fin (2 ^ ctx.logLeavesAt k)) =
        qIdx j := fun j => Fin.ext (hqVal j)
  have hpowChkFin : checkPowDigest (ctx.rcAt k).qpow (kFin.yPow 0) = true := by
    have h1 := kFin.hPowExt.2.2.1; rw [hctx.qpowEq k hkLt, hpowUnp.2] at h1; exact h1
  have hNotAllInBFin : ¬ ∀ j : Fin (ctx.rcAt k).numQueries,
      qIdx j ∈ finalPowBadQuerySetGen ctx D rFinSt := fun hall =>
    hNoPowFin ⟨hlogLt, hqBound, rFinSt, hrFinDb, hpowChkFin, hall⟩
  -- Every opened final-round query matches `(polyOfArrayExt5 rdFin.residual).eval`
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromGenCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hqMatchRes : ∀ j : Fin (ctx.rcAt k).numQueries,
      foldWordStep (GoldilocksExt5.toModel rdFin.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) (qIdx j)) =
      (polyOfArrayExt5 rdFin.residual).eval
        (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) (qIdx j)) := by
    intro j
    have hjLt : j.val < rdFin.queries.size := by omega
    obtain ⟨vals, xLeaf, foldedPtBase, foldedVal, hdec, hxLeaf, hfold, _, hhorner⟩ :=
      rdFin.hfqProps j.val hjLt
    rw [hk3Act, h23] at hdec
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := kFin.hOpenExt.2.2.1 j.val hjLt
    rw [hk3Act, h23] at hpSz
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz]; unfold whirMaxHashBytes; omega
    have hqiSome : rdFin.queries[j.val]? = some rdFin.queries[j.val] := Array.getElem?_eq_getElem hjLt
    obtain ⟨hRecLf, hRecNd⟩ := kFin.hMkDb j.val rdFin.queries[j.val] lf hlfSz hqiSome hor
    have hleafDb : dbExtractMerkleLeaf D ctx.pAct.mode.leafDomain eFin.root
        (ctx.pAct.roundLeaves k) rdFin.queries[j.val] = some (rdFin.payloads[j.val]! ++ salt) := by
      rw [← hlfEq]
      exact dbExtractMerkleLeaf_of_prunedOpening_for (R := ctx.numRounds) hNoCol hLeafDomNe
        kFin.hOpenExt.2.2.2 hqiSome hor hlfSz hRecLf hRecNd
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel vals[u.val]! =
          w₀ (cosetDom0Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
            ⟨rdFin.queries[j.val], kFin.hOpenExt.2.1 j.val hjLt⟩ u) := fun u =>
      (dbExtractRoundWord_at_leaf (hctx.domEq k hkLt) (hctx.domLe32 k hkLt)
        ⟨rdFin.queries[j.val], kFin.hOpenExt.2.1 j.val hjLt⟩ u
        (by rw [heFinCRoot]; exact hleafDb) hpSz hsSz hdec).symm
    have hxBase : xLeaf = cosetLeafBasePt (ctx.logDomAt k) (ctx.logLeavesAt k) rdFin.queries[j.val] := by
      have h1 := cosetLeafPoint_eq_some (by have := hctx.domEq k hkLt; omega) (hctx.domLe32 k hkLt)
        (show rdFin.queries[j.val] < 2 ^ ctx.logLeavesAt k from kFin.hOpenExt.2.1 j.val hjLt)
      rw [getElem!_pos rdFin.queries j.val hjLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rdFin.roundAlphas = #[rdFin.roundAlphas[0]!, rdFin.roundAlphas[1]!, rdFin.roundAlphas[2]!] := by
      apply Array.ext
      · simp [kFin.hScLen]
      · intro m hm1 hm2
        have hlt3 : m < 3 := by simp at hm2; exact hm2
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rdFin.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rdFin.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rdFin.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf vals
        (cosetLeafBasePt (ctx.logDomAt k) (ctx.logLeavesAt k) rdFin.queries[j.val])
        #[rdFin.roundAlphas[0]!, rdFin.roundAlphas[1]!, rdFin.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (hctx.domEq k hkLt) (hctx.domLe32 k hkLt)
      ⟨rdFin.queries[j.val], kFin.hOpenExt.2.1 j.val hjLt⟩ w₀ hvalsAg hfold3
    have hf1 : GoldilocksExt5.toModel foldedVal =
        foldWordStep (GoldilocksExt5.toModel rdFin.roundAlphas[2]!) w₂
          (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
          (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
            ⟨rdFin.queries[j.val], kFin.hOpenExt.2.1 j.val hjLt⟩) := hfAlign.1
    rw [← hqIdxEq j, ← hf1, hhorner, evalUnivariateHorner_refines,
      goldilocksExt5_toModel_embed, hfAlign.2]
  -- 3-step folding reconstruction on `polyOfArrayExt5 rdFin.residual`
  let GFin : Finset (Fin (2 ^ ctx.logLeavesAt k)) := Finset.univ.filter fun idx =>
    foldWordStep (GoldilocksExt5.toModel rdFin.roundAlphas[2]!) w₂
      (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
    (polyOfArrayExt5 rdFin.residual).eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx)
  have hGFinCard : (ctx.rcAt k).cert.thrLo ≤ 8 * GFin.card := by
    by_contra hlt; push Not at hlt
    have hBeq := finalPowBadQuerySetGen_eq (ctx := ctx) (D := D) (rFin := rFinSt) hlt
    apply hNotAllInBFin; intro j; rw [hBeq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqMatchRes j⟩
  have hResDeg : (polyOfArrayExt5 rdFin.residual).degree < ((ctx.rcAt k).cert.d / 8 : ℕ) := by
    have h1 := polyOfArrayExt5_degree_lt rdFin.residual
    have hdEq : (ctx.rcAt k).cert.d / 8 = rdFin.residual.size := by
      have h8 : (ctx.rcAt k).cert.d = 8 * 2 ^ ctx.fln := hctx.dFinDiv8
      rw [rdFin.hresSz]; change (ctx.rcAt k).cert.d / 8 = 2 ^ ctx.fln; omega
    rwa [hdEq]
  let ts0 : TermScState ctx.fln :=
    ⟨fun f => s3.wt3 (f ∘ finCongr hmeq),
     polyTable ctx.fln (polyOfArrayExt5 rdFin.residual), s3.claim3⟩
  have hMleTs0 : ∀ s : Fin ctx.fln → Fp5Model,
      Multilinear.mleEval ts0.wt s = Multilinear.mleEval s3.wt3 (s ∘ finCongr hmeq) := fun s => by
    have haux : ∀ (a b : ℕ) (h : a = b) (w : (Fin a → Bool) → Fp5Model) (pt : Fin b → Fp5Model),
        Multilinear.mleEval (fun f : Fin b → Bool => w (f ∘ finCongr h)) pt =
          Multilinear.mleEval w (pt ∘ finCongr h) := by
      intro a b h; subst h; intros; rfl
    exact haux mOut ctx.fln hmeq s3.wt3 s
  refine ⟨ts0, hTermStartDb, hMleTs0, rfl, hs3Cl, ?_⟩
  intro hTermCl
  rcases whir_three_fold_reconstruct_259 (hctx.domEq k hkLt) (hctx.domLe32 k hkLt) (hctx.κGe3 k hkLt)
      (hctx.sub1Ok259 k hkLt) (hctx.sub2Ok259 k hkLt) (hctx.sub3Ok259 k hkLt) w₀ α0M α1M
      (GoldilocksExt5.toModel rdFin.roundAlphas[2]!) hResDeg hGFinCard
      (fun idx hidx => (Finset.mem_filter.mp hidx).2) with
    hL1 | hL2 | hL3 | ⟨PFin, BFin, hPDeg, hBSub, hBCard, hBAg, hFold3⟩
  · exact False.elim (hNoBad1 (Or.inl hL1))
  · exact False.elim (hNoBad2 (Or.inl hL2))
  · exact False.elim (hNoBad3 (Or.inl hL3))
  · have hPFinL : PFin ∈ L₀ := by
      dsimp only [L₀, dbRoundJohnsonList]; rw [mem_singleJohnsonList]
      refine ⟨hPDeg, hBCard.trans (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hBSub hx, hBAg x hx⟩)⟩
    have hpt3 : polyTable mOut (polyOfArrayExt5 rdFin.residual) =
        foldFirst (GoldilocksExt5.toModel rdFin.roundAlphas[2]!)
          (foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) PFin))) := by
      rw [← hFold3, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly]
    have hSumEq : whirClaimSum ts0.wt ts0.poly =
        whirClaimSum s3.wt3 (polyTable mOut (polyOfArrayExt5 rdFin.residual)) := by
      have haux : ∀ (a b : ℕ) (h : a = b) (w : (Fin a → Bool) → Fp5Model) (P : Fp5Model[X]),
          whirClaimSum (fun f : Fin b → Bool => w (f ∘ finCongr h)) (polyTable b P) =
            whirClaimSum w (polyTable a P) := by
        intro a b h; subst h; intros; rfl
      exact haux mOut ctx.fln hmeq s3.wt3 (polyOfArrayExt5 rdFin.residual)
    have hCl2 : s2.claim2 = whirClaimSum s2.wt2
        (foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) PFin))) := by
      by_contra hne
      refine hNoBad3 (Or.inr ⟨PFin, hPFinL, hne, ?_⟩)
      change s3.claim3 = whirClaimSum s3.wt3 _
      rw [← hpt3, ← hSumEq]; exact hTermCl
    have hCl1 : s1.claim1 = whirClaimSum s1.wt1 (foldFirst α0M (polyTable (mOut + 3) PFin)) := by
      by_contra hne; exact hNoBad2 (Or.inr ⟨PFin, hPFinL, hne, hCl2⟩)
    have hCl0 : eFinC.claim = whirClaimSum eFinC.wt (polyTable (mOut + 3) PFin) := by
      by_contra hne; exact hNoBad1 (Or.inr ⟨PFin, hPFinL, hne, hCl1⟩)
    rw [castRoundEntry_claim, whirClaimSum_castRoundEntry] at hCl0
    exact ⟨PFin, by dsimp only [L₀] at hPFinL; rwa [heFinCRoot] at hPFinL, hCl0⟩

/-- **Generalized Terminal Sumcheck Peel (`whirTermGen_peel`):**
Induction over `dbTermStateGen ctx D j` (`j = 0..ctx.fln`) starting at round `6 * R + 1`! -/
theorem whirTermGen_peel
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGen ctx D)
    {stFin : Digest64} {ts0 : TermScState ctx.fln}
    {curIn : TwoCursor} {chIn : V7Challenger} {evalPoint : Array GoldilocksExt5}
    {claimIn : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {combRand : GoldilocksExt5} {allFolds : Array GoldilocksExt5}
    {glued : Array GluedClaim} {residual : Array GoldilocksExt5}
    (hStartDb : dbTermStartGen ctx D stFin = some ts0)
    (hmIn : ChMeta chIn (6 * ctx.numRounds + 1).toUInt64 stFin ByteArray.empty)
    (hPoly0 : ts0.poly = polyTable ctx.fln (polyOfArrayExt5 residual))
    (hCl0 : ts0.claim = GoldilocksExt5.toModel claimIn)
    (td : WhirTermData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct curIn chIn evalPoint claimIn
      baseOods combRand allFolds glued residual)
    (kt : TermKeysInDbGen ctx.numRounds D ctx.pAct curIn chIn evalPoint claimIn baseOods combRand
      allFolds glued residual td)
    (hWAlign : Multilinear.mleEval ts0.wt (arrayToFinExt5 ctx.fln td.tail) =
      GoldilocksExt5.toModel td.termW) :
    ts0.claim = whirClaimSum ts0.wt ts0.poly := by
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGen ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDbFor ctx.numRounds D
  have hR6 := hctx.numRoundsLe6
  have hflnLe9 := hctx.flnLe9
  have hflnEq : ctx.pAct.logFinalPolyLen = ctx.fln := rfl
  let tailSuf : (j : ℕ) → Fin (ctx.fln - j) → Fp5Model := fun j i =>
    GoldilocksExt5.toModel td.tail[j + i.val]!
  let tsAt : (j : ℕ) → TermScState (ctx.fln - j) :=
    termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail
  have hFwd : ∀ j (hj : j ≤ ctx.fln),
      dbTermStateGen ctx D j (kt.chsSc ⟨j, by omega⟩).state = some (tsAt j) ∧
      ChMeta (kt.chsSc ⟨j, by omega⟩) ((6 * ctx.numRounds + 1).toUInt64 + j.toUInt64)
        (kt.chsSc ⟨j, by omega⟩).state ByteArray.empty ∧
      (tsAt j).claim = GoldilocksExt5.toModel (kt.sigmasSc ⟨j, by omega⟩) ∧
      Multilinear.mleEval (tsAt j).wt (tailSuf j) =
        Multilinear.mleEval ts0.wt (arrayToFinExt5 ctx.fln td.tail) ∧
      Multilinear.mleEval (tsAt j).poly (tailSuf j) =
        Multilinear.mleEval ts0.poly (arrayToFinExt5 ctx.fln td.tail) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) = 0 := Fin.ext rfl
      rw [h0, kt.hSc0.2.1, kt.hSc0.2.2.2.1]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold dbTermStateGen; rw [hmIn.2.2.2.1, hStartDb]; rfl
      · simpa [hmIn.2.2.2.1] using hmIn
      · dsimp only [tsAt, termScStateAt]; rw [castTermScState_claim]; exact hCl0
      · dsimp only [tsAt, termScStateAt]; rw [mleEval_castTerm_wt]; congr 1; funext i
        simp [tailSuf, arrayToFinExt5]
      · dsimp only [tsAt, termScStateAt]; rw [mleEval_castTerm_poly]; congr 1; funext i
        simp [tailSuf, arrayToFinExt5]
    | succ j ih =>
      intro hj1
      have hj : j < ctx.fln := by omega
      obtain ⟨hDbPrev, hmPrev, hClPrev, hWtPrev, hPolyPrev⟩ := ih (by omega)
      let jf : Fin ctx.pAct.logFinalPolyLen := ⟨j, by omega⟩
      obtain ⟨ySc, yAbs, hDSc, hDAbs, hmNext⟩ := kt.hScDb jf
      obtain ⟨_, _, _, hsc_s, hsc_e⟩ := kt.hScStep jf
      have hcastEq : jf.castSucc = (⟨j, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      have hsuccEq : jf.succ = (⟨j + 1, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      rw [hcastEq] at hDAbs hsc_s hsc_e
      rw [hsuccEq] at hmNext hsc_s hsc_e
      have hStepR : (6 * ctx.numRounds + 1).toUInt64 + j.toUInt64 + 1 =
          (6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp; simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have hTermR : (6 * ctx.numRounds + 2 + j).toUInt64 =
          (6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp; simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have htn : ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64).toNat =
          6 * ctx.numRounds + 2 + j := by
        simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have hrAbs : isWhirAbsSqzRoundFor ctx.numRounds
          ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64) = true := by
        unfold isWhirAbsSqzRoundFor
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
        right; omega
      have hdSc : H.hashBytes .whirSumcheck (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)) = ySc 0 :=
        whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDSc
      have hPreSc := dbPreimageSc_of_noCol hNoCol hDSc
      have hmObs : ChMeta (observeTaggedWith H (kt.chsSc ⟨j, by omega⟩) .whirSumcheck
            (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)))
          ((6 * ctx.numRounds + 1).toUInt64 + j.toUInt64) (kt.chsSc ⟨j, by omega⟩).state
          (digest64Bytes (ySc 0)) := by
        unfold observeTaggedWith; rw [hdSc]; exact observeDigest64_meta_empty hmPrev (ySc 0)
      obtain ⟨_, hal⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hmObs
        (by rw [digest64Bytes_size]; decide) (hStepR.symm ▸ hrAbs)
        (absorbMsg_digest64_size_le (((6 * ctx.numRounds + 1).toUInt64 + j.toUInt64) + 1) _ _)
        (by rw [hStepR]; exact hDAbs)
      have hNoTermBad : ¬ whirTermBadAtGen ctx D j (kt.chsSc ⟨j, by omega⟩).state (digest64Bytes (ySc 0)) yAbs := by
        intro hb
        refine hNoKey _ yAbs hDAbs (Or.inl ⟨_, (6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64,
          (kt.chsSc ⟨j, by omega⟩).state, digest64Bytes (ySc 0), rfl,
          by simp [jf, BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)))))))))⟩)
        have hsub : ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64).toNat -
            (6 * ctx.numRounds + 2) = j := by omega
        rwa [hsub]
      have hNoHit : ¬ xofHit1 (xofWords fun i : Fin 24 => yAbs i.succ) fun αM =>
          let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) (tsAt j)
          scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X]) (fun _ => ts.poly) ts.wt
            ts.claim (GoldilocksExt5.toModel (kt.c0s jf)) (GoldilocksExt5.toModel (kt.c2s jf)) αM :=
        fun hh => hNoTermBad ⟨hj, ySc 0, tsAt j, kt.c0s jf, kt.c2s jf,
          decodeDigest64_digest64Bytes _, hDbPrev, hPreSc, hh⟩
      obtain ⟨p, x, hsc, _⟩ := xofHit1_not_elim hNoHit
      have hαEq := (sampleChallengeExt5With_eq_of_aligned_some hal hsc hsc_s).1
      have hNextDb : dbTermStateGen ctx D (j + 1) (yAbs 0) = some (tsAt (j + 1)) := by
        unfold dbTermStateGen
        rw [dite_eq_left hj, dbAbsorbInfo_of_noCol hNoCol hDAbs, Option.bind_some]; dsimp only [jf]
        rw [hTermR, ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
          hDbPrev, Option.bind_some, hPreSc, Option.bind_some]
        rw [hsc, Option.map_some]; dsimp only; rw [← hαEq]
        dsimp only [jf]
        rw [show tsAt (j + 1) = _ from termScStateAt_succ ts0 kt.c0s kt.c2s td.tail hj]
        rfl
      have hConsPt :
          Fin.cons (GoldilocksExt5.toModel td.tail[j]!) (tailSuf (j + 1)) ∘
            finCongr (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) =
          tailSuf j := by
        funext i; dsimp only [Function.comp_apply]
        generalize hhi : finCongr (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) i = hi
        revert hhi
        refine Fin.cases (fun hhi => ?_) (fun i' hhi => ?_) hi
        · have hi0 : i.val = 0 := by simpa using congrArg Fin.val hhi
          simp [tailSuf, hi0]
        · have hiS : i.val = i'.val + 1 := by simpa using congrArg Fin.val hhi
          simp only [Fin.cons_succ, tailSuf, hiS]
          rw [show j + 1 + i'.val = j + (i'.val + 1) by omega]
      have hTsSucc : tsAt (j + 1) =
          termScStepOpt (castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) (tsAt j))
            (kt.c0s ⟨j, hj⟩) (kt.c2s ⟨j, hj⟩) td.tail[j]! :=
        termScStateAt_succ ts0 kt.c0s kt.c2s td.tail hj
      refine ⟨by rw [hmNext.2.2.2.1]; exact hNextDb,
        by rw [hmNext.2.2.2.1]; exact hmNext, ?_, ?_, ?_⟩
      · rw [hTsSucc]; unfold termScStepOpt; dsimp only
        rw [castTermScState_claim, hClPrev, hsc_e, sumcheckEvalDeg2_refines]
      · rw [hTsSucc, termScStepOpt_mleEval_wt, mleEval_castTerm_wt, hConsPt]; exact hWtPrev
      · rw [hTsSucc, termScStepOpt_mleEval_poly, mleEval_castTerm_poly, hConsPt]; exact hPolyPrev
  -- Base case `j = ctx.fln`
  have hBase : (tsAt ctx.fln).claim = whirClaimSum (tsAt ctx.fln).wt (tsAt ctx.fln).poly := by
    obtain ⟨_, _, hClF, hWtF, hPolyF⟩ := hFwd ctx.fln le_rfl
    have hLast : (⟨ctx.fln, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) =
        Fin.last ctx.pAct.logFinalPolyLen := Fin.ext hflnEq.symm
    rw [hLast, kt.hSc0.2.2.2.2] at hClF
    have h0mle : ∀ (f : (Fin (ctx.fln - ctx.fln) → Bool) → Fp5Model)
        (pt : Fin (ctx.fln - ctx.fln) → Fp5Model),
        Multilinear.mleEval f pt = f (fun i => absurd i.isLt (by omega)) := fun f pt => by
      let _ : Unique (Fin (ctx.fln - ctx.fln) → Bool) :=
        { default := fun i => absurd i.isLt (by omega),
          uniq := fun g => funext fun i => absurd i.isLt (by omega) }
      unfold Multilinear.mleEval eqPoly
      rw [Fintype.sum_unique]
      have hemp : (Finset.univ : Finset (Fin (ctx.fln - ctx.fln))) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i _ => absurd i.isLt (by omega)
      rw [hemp, Finset.prod_empty, mul_one]; rfl
    have h0sum : whirClaimSum (tsAt ctx.fln).wt (tsAt ctx.fln).poly =
        (tsAt ctx.fln).wt (fun i => absurd i.isLt (by omega)) *
        (tsAt ctx.fln).poly (fun i => absurd i.isLt (by omega)) := by
      let _ : Unique (Fin (ctx.fln - ctx.fln) → Bool) :=
        { default := fun i => absurd i.isLt (by omega),
          uniq := fun g => funext fun i => absurd i.isLt (by omega) }
      unfold whirClaimSum; rw [Fintype.sum_unique]; rfl
    have hResEval := mleEval_refines td.hresEval
    have hPolyEval : Multilinear.mleEval ts0.poly (arrayToFinExt5 ctx.fln td.tail) =
        GoldilocksExt5.toModel td.resEval := by
      rw [hPoly0, hResEval.2]
      have hcong : ∀ (a b : ℕ) (h : a = b) (P : Fp5Model[X]) (u : Fin a → Fp5Model) (v : Fin b → Fp5Model),
          (∀ i : Fin a, u i = v (finCongr h i)) →
          Multilinear.mleEval (polyTable a P) u = Multilinear.mleEval (polyTable b P) v := by
        intro a b h; subst h; intro P u v huv; congr 1; funext i; exact huv i
      exact hcong ctx.fln td.tail.size kt.hTailSz.symm _ _ _ fun i => by
        simp [arrayToFinExt5, getElem!_pos td.tail i.val (by rw [kt.hTailSz]; exact i.isLt)]
        rfl
    rw [h0mle] at hWtF hPolyF
    rw [h0sum, hWtF, hPolyF, hWAlign, hPolyEval, hClF, td.hcheck]
    change GoldilocksExt5.toModel (td.termW * td.resEval) = _
    exact GoldilocksExt5.toModel_mul _ _
  -- Backward induction `j = ctx.fln .. 0`
  have hBwd : ∀ d (hd : d ≤ ctx.fln),
      (tsAt (ctx.fln - d)).claim = whirClaimSum (tsAt (ctx.fln - d)).wt (tsAt (ctx.fln - d)).poly := by
    intro d
    induction d with
    | zero => intro _; simpa using hBase
    | succ d ih =>
      intro hd
      set j := ctx.fln - (d + 1)
      have hj : j < ctx.fln := by omega
      have hj1 : j + 1 = ctx.fln - d := by omega
      have hNext := ih (by omega)
      rw [← hj1] at hNext
      obtain ⟨hDbPrev, hmPrev, _, _, _⟩ := hFwd j (by omega)
      let jf : Fin ctx.pAct.logFinalPolyLen := ⟨j, by omega⟩
      obtain ⟨ySc, yAbs, hDSc, hDAbs, _⟩ := kt.hScDb jf
      obtain ⟨_, _, _, hsc_s, _⟩ := kt.hScStep jf
      have hcastEq : jf.castSucc = (⟨j, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      have hsuccEq : jf.succ = (⟨j + 1, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      rw [hcastEq] at hDAbs hsc_s; rw [hsuccEq] at hsc_s
      have hStepR : (6 * ctx.numRounds + 1).toUInt64 + j.toUInt64 + 1 =
          (6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp; simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have htn : ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64).toNat =
          6 * ctx.numRounds + 2 + j := by
        simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have hrAbs : isWhirAbsSqzRoundFor ctx.numRounds
          ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64) = true := by
        unfold isWhirAbsSqzRoundFor
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
        right; omega
      have hdSc : H.hashBytes .whirSumcheck (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)) = ySc 0 :=
        whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDSc
      have hPreSc := dbPreimageSc_of_noCol hNoCol hDSc
      have hmObs : ChMeta (observeTaggedWith H (kt.chsSc ⟨j, by omega⟩) .whirSumcheck
            (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)))
          ((6 * ctx.numRounds + 1).toUInt64 + j.toUInt64) (kt.chsSc ⟨j, by omega⟩).state
          (digest64Bytes (ySc 0)) := by
        unfold observeTaggedWith; rw [hdSc]; exact observeDigest64_meta_empty hmPrev (ySc 0)
      obtain ⟨_, hal⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hmObs
        (by rw [digest64Bytes_size]; decide) (hStepR.symm ▸ hrAbs)
        (absorbMsg_digest64_size_le (((6 * ctx.numRounds + 1).toUInt64 + j.toUInt64) + 1) _ _)
        (by rw [hStepR]; exact hDAbs)
      have hNoTermBad : ¬ whirTermBadAtGen ctx D j (kt.chsSc ⟨j, by omega⟩).state (digest64Bytes (ySc 0)) yAbs := by
        intro hb
        refine hNoKey _ yAbs hDAbs (Or.inl ⟨_, (6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64,
          (kt.chsSc ⟨j, by omega⟩).state, digest64Bytes (ySc 0), rfl,
          by simp [jf, BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)))))))))⟩)
        have hsub : ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64).toNat -
            (6 * ctx.numRounds + 2) = j := by omega
        rwa [hsub]
      let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) (tsAt j)
      have hNoHit : ¬ xofHit1 (xofWords fun i : Fin 24 => yAbs i.succ) fun αM =>
          scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X]) (fun _ => ts.poly) ts.wt
            ts.claim (GoldilocksExt5.toModel (kt.c0s jf)) (GoldilocksExt5.toModel (kt.c2s jf)) αM :=
        fun hh => hNoTermBad ⟨hj, ySc 0, tsAt j, kt.c0s jf, kt.c2s jf,
          decodeDigest64_digest64Bytes _, hDbPrev, hPreSc, hh⟩
      obtain ⟨p, x, hsc, hNoSc'⟩ := xofHit1_not_elim hNoHit
      have hαEq := (sampleChallengeExt5With_eq_of_aligned_some hal hsc hsc_s).1
      have hNoSc : ¬ scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X])
          (fun _ => ts.poly) ts.wt ts.claim
          (GoldilocksExt5.toModel (kt.c0s jf)) (GoldilocksExt5.toModel (kt.c2s jf))
          (GoldilocksExt5.toModel td.tail[j]!) := by rw [hαEq]; exact hNoSc'
      have hTsSucc := termScStateAt_succ ts0 kt.c0s kt.c2s td.tail hj
      change (termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail (j + 1)).claim =
        whirClaimSum (termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail (j + 1)).wt
          (termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail (j + 1)).poly at hNext
      rw [hTsSucc] at hNext
      unfold termScStepOpt at hNext
      have htsEq : ts.claim = whirClaimSum ts.wt ts.poly := by
        by_contra hne; exact hNoSc ⟨0, Finset.mem_singleton_self 0, hne, hNext⟩
      dsimp only [ts] at htsEq
      rwa [castTermScState_claim, whirClaimSum_castTerm] at htsEq
  have h0 := hBwd ctx.fln le_rfl
  rw [Nat.sub_self] at h0
  dsimp only [tsAt, termScStateAt] at h0
  rwa [castTermScState_claim, whirClaimSum_castTerm] at h0



/-- **Unified Inductive Peel across Rounds `r .. R - 1` + Terminal Sumcheck (`whirInterChainGen_peel`):**
Simultaneously propagates the exact multilinear weight evaluation invariant forward AND peels
the Johnson-list claim backward across ALL `rem` remaining intermediate rounds, the final round
`rFin = R - 1`, and the `ctx.fln` terminal sumcheck rounds — uniformly for ANY `R ∈ {4, 5, 6}`! -/
private theorem whirInterChainGen_peel
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGen ctx D)
    {evalPoint : Array GoldilocksExt5}
    (hevalSz : evalPoint.size = ctx.m0)
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} {combRand : GoldilocksExt5}
    {bg : GoldilocksExt5} {zOpt : Option GoldilocksExt5}
    {rFin : ℕ} (hrFinEq : rFin = ctx.numRounds - 1)
    {curEnd : TwoCursor} {chEnd : V7Challenger} {claimEnd : GoldilocksExt5} {rootEnd : Digest64}
    {foldsEnd : Array GoldilocksExt5} {gluedEnd : Array GluedClaim}
    (rdFin : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct rFin
      curEnd chEnd claimEnd rootEnd (ctx.rcAt rFin).numQueries)
    (td : WhirTermData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct rdFin.c5 rdFin.t5 evalPoint
      rdFin.claimOut baseOods combRand (foldsEnd ++ rdFin.roundAlphas) gluedEnd rdFin.residual)
    (kFin : FinalRoundKeysInDbGen ctx.numRounds rFin D ctx.pAct curEnd chEnd claimEnd rootEnd
      (ctx.rcAt rFin).numQueries rdFin)
    (kTerm : TermKeysInDbGen ctx.numRounds D ctx.pAct rdFin.c5 rdFin.t5 evalPoint rdFin.claimOut
      baseOods combRand (foldsEnd ++ rdFin.roundAlphas) gluedEnd rdFin.residual td)
    {r rem : ℕ} {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5}
    {rootIn : Digest64} {foldsIn : Array GoldilocksExt5} {gluedIn : Array GluedClaim}
    (chain : WhirInterChain (whirOracleOfDbFor ctx.numRounds D) ctx.pAct bg zOpt
      (fun k => (ctx.rcAt k).numQueries) r rem curIn chIn claimIn rootIn foldsIn gluedIn
      curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd)
    (kChain : InterChainKeysInDbGen ctx.numRounds D ctx.pAct bg zOpt
      (fun k => (ctx.rcAt k).numQueries) chain)
    (hr1 : 1 ≤ r) (hsum : r + rem = ctx.numRounds - 1)
    (hFoldsSz : foldsIn.size = 3 * r)
    {stIn : Digest64} {eIn : RoundEntryState (ctx.mAt r)}
    (heInDb : dbRoundEntryGen ctx r D stIn = some eIn)
    (hmIn : ChMeta chIn (6 * r + 2).toUInt64 stIn ByteArray.empty)
    (heInRoot : eIn.root = rootIn)
    (hclIn : eIn.claim = GoldilocksExt5.toModel claimIn)
    (hWtAlign :
      let fullPoint := (foldsEnd ++ rdFin.roundAlphas) ++ td.tail
      let suf (o k : ℕ) : Fin k → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[o + i.val]!
      let glTerm (g : GluedClaim) : Fp5Model :=
        GoldilocksExt5.toModel g.scalar *
          GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval g.point
            (fullPoint.extract g.foldStart fullPoint.size))
      Multilinear.mleEval eIn.wt (suf (3 * r) (ctx.mAt r)) =
        GoldilocksExt5.toModel td.baseW + ∑ i : Fin gluedIn.size, glTerm gluedIn[i.val]) :
    ∃ PIn ∈ dbRoundJohnsonList D ctx.pAct r (ctx.rcAt r) eIn.root,
      eIn.claim = whirClaimSum eIn.wt (polyTable (ctx.mAt r) PIn) := by
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  revert rdFin td kFin kTerm hr1 hsum hFoldsSz stIn eIn heInDb hmIn heInRoot hclIn hWtAlign
  induction kChain with
  | @nil r cur ch claim root folds glued =>
    intro rdFin td kFin kTerm hr1 hsum hFoldsSz stIn eIn heInDb hmIn heInRoot hclIn hWtAlign
    have hrEq : r = ctx.numRounds - 1 := by omega
    subst hrEq
    have hRge2 := hctx.numRoundsGe2
    let fullPoint := (folds ++ rdFin.roundAlphas) ++ td.tail
    let suf (o k : ℕ) : Fin k → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[o + i.val]!
    have hmIn' : ChMeta ch (6 * rFin + 2).toUInt64 stIn ByteArray.empty := by
      rw [hrFinEq]; exact hmIn
    obtain ⟨ts0, hStartDb, hMleTs0, hPoly0, hCl0, hPeelFin⟩ :=
      whirFinalRoundGen_step hctx hNoBad hrFinEq heInDb hmIn' heInRoot hclIn rdFin kFin
    have hWAlignTerm : Multilinear.mleEval ts0.wt (arrayToFinExt5 ctx.fln td.tail) =
        GoldilocksExt5.toModel td.termW := by
      have hglRef := (evalGluedWeight_refines td.htermW).2
      rw [hglRef, ← hWtAlign]
      rw [hMleTs0, mleEval_foldFirst3, mleEval_castRoundEntry]
      have hfpFin : ∀ t (ht : t < 3), fullPoint[3 * (ctx.numRounds - 1) + t]! = rdFin.roundAlphas[t]! := fun t ht => by
        dsimp only [fullPoint]
        rw [arr_getElem!_append_left (folds ++ rdFin.roundAlphas) td.tail
              (by rw [Array.size_append, hFoldsSz, kFin.hScLen]; omega),
            arr_getElem!_append_right folds rdFin.roundAlphas (by omega)
              (by rw [hFoldsSz, kFin.hScLen]; omega)]
        simp [hFoldsSz]
      have hTailSuf : arrayToFinExt5 ctx.fln td.tail ∘
          finCongr (by unfold WhirQromGenCtx.mAt; omega : ctx.mAt ((ctx.numRounds - 1) + 1) = ctx.fln) =
          suf (3 * (ctx.numRounds - 1) + 3) (ctx.mAt ((ctx.numRounds - 1) + 1)) := by
        funext i; dsimp only [Function.comp_apply, arrayToFinExt5, suf, fullPoint]
        have hszFR : (folds ++ rdFin.roundAlphas).size = 3 * (ctx.numRounds - 1) + 3 := by
          rw [Array.size_append, hFoldsSz, kFin.hScLen]
        have hiLt : i.val < ctx.fln := by
          have := i.isLt; unfold WhirQromGenCtx.mAt at this; omega
        rw [arr_getElem!_append_right (folds ++ rdFin.roundAlphas) td.tail
          (by omega) (by rw [hszFR, kTerm.hTailSz]; exact Nat.add_lt_add_left hiLt _)]
        simp [hszFR]
      rw [hTailSuf, ← hfpFin 0 (by decide), ← hfpFin 1 (by decide), ← hfpFin 2 (by decide),
        arr_getElem!_suf_cons3]
      congr 1
    have hTermEq := whirTermGen_peel hctx hNoBad hStartDb kFin.hMetaOut hPoly0 hCl0 td kTerm hWAlignTerm
    exact hPeelFin hTermEq
  | @cons r rem cur ch claim root folds glued curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd
      rd rest kd kRest ih =>
    intro rdFin td kFin kTerm hr1 hsum hFoldsSz stIn eIn heInDb hmIn heInRoot hclIn hWtAlign
    have hkNext : r + 1 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
    have hkLt : r < ctx.numRounds := by omega
    let fullPoint := (foldsEnd ++ rdFin.roundAlphas) ++ td.tail
    have hfpSz : fullPoint.size = ctx.m0 := td.hfullSz.trans hevalSz
    let suf (o k : ℕ) : Fin k → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[o + i.val]!
    let glTerm (g : GluedClaim) : Fp5Model :=
      GoldilocksExt5.toModel g.scalar *
        GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval g.point
          (fullPoint.extract g.foldStart fullPoint.size))
    obtain ⟨eOut, qPts, heOutDb, heOutRoot, heOutCl, heOutWt, hqPts, hoSz, hfqSz, hPeelStep⟩ :=
      whirInterRoundGen_step hctx hNoBad hr1 hkNext heInDb hmIn heInRoot hclIn rd kd
    have hNextR : (6 * r + 2).toUInt64 + 6 = (6 * (r + 1) + 2).toUInt64 := by
      apply UInt64.toNat_inj.mp; have := hctx.numRoundsLe6
      simp [Nat.toUInt64, UInt64.toNat_add]; omega
    have hmNext : ChMeta rd.t6 (6 * (r + 1) + 2).toUInt64 (kd.yAbsPow 0) ByteArray.empty := by
      rw [← hNextR]; exact kd.hMetaOut
    have hFoldsNext : (folds ++ rd.roundAlphas).size = 3 * (r + 1) := by
      have h1 : (folds ++ rd.roundAlphas).size = folds.size + rd.roundAlphas.size := Array.size_append
      have h2 := kd.hScLen
      omega
    have hWtNext : Multilinear.mleEval eOut.wt (suf (3 * (r + 1)) (ctx.mAt (r + 1))) =
        GoldilocksExt5.toModel td.baseW +
          ∑ i : Fin (glued ++ rd.gluedAdded).size, glTerm (glued ++ rd.gluedAdded)[i.val] := by
      obtain ⟨fTail, _, hfEq, _⟩ := whirInterChain_exists_suffix rest
      have hfpRd : ∀ t (ht : t < 3), fullPoint[3 * r + t]! = rd.roundAlphas[t]! := fun t ht => by
        dsimp only [fullPoint]
        have hlt2 : 3 * r + t < foldsEnd.size := by
          have h1 : ((folds ++ rd.roundAlphas) ++ fTail).size =
              (folds ++ rd.roundAlphas).size + fTail.size := Array.size_append
          rw [hfEq]; omega
        have hlt1 : 3 * r + t < (foldsEnd ++ rdFin.roundAlphas).size := by
          have h1 : (foldsEnd ++ rdFin.roundAlphas).size = foldsEnd.size + rdFin.roundAlphas.size :=
            Array.size_append
          omega
        have hsc3 := kd.hScLen
        rw [arr_getElem!_append_left (foldsEnd ++ rdFin.roundAlphas) td.tail hlt1,
            arr_getElem!_append_left foldsEnd rdFin.roundAlphas hlt2,
            hfEq,
            arr_getElem!_append_left (folds ++ rd.roundAlphas) fTail (by omega),
            arr_getElem!_append_right folds rd.roundAlphas (by omega) (by omega)]
        simp [hFoldsSz]
      have hFoldSzFull : 3 * (r + 1) + ctx.mAt (r + 1) = fullPoint.size := by
        rw [hfpSz]; unfold WhirQromGenCtx.m0 WhirQromGenCtx.mAt; omega
      have hGlRd := gluedRound_sum_eq_at (m := ctx.mAt (r + 1)) rd (by omega : folds.size + ctx.pAct.foldingFactor = 3 * (r + 1))
        fullPoint hFoldSzFull hoSz hfqSz qPts hqPts
      rw [heOutWt, mleEval_whirWeightShift, mleEval_foldFirst3, mleEval_castRoundEntry]
      have h3r3 : 3 * (r + 1) = 3 * r + 3 := by omega
      have hFoldBack :
          Multilinear.mleEval eIn.wt
            ((Fin.cons (GoldilocksExt5.toModel rd.roundAlphas[0]!)
              (Fin.cons (GoldilocksExt5.toModel rd.roundAlphas[1]!)
                (Fin.cons (GoldilocksExt5.toModel rd.roundAlphas[2]!)
                  (suf (3 * (r + 1)) (ctx.mAt (r + 1)))))) ∘
              finCongr (WhirQromGenCtx.OK.mAt_step hkLt)) =
          Multilinear.mleEval eIn.wt (suf (3 * r) (ctx.mAt r)) := by
        rw [h3r3, ← hfpRd 0 (by decide), ← hfpRd 1 (by decide), ← hfpRd 2 (by decide),
          arr_getElem!_suf_cons3]
        congr 1
      rw [hFoldBack, hWtAlign, fin_sum_append_arr (f := glTerm)]
      dsimp only [glTerm, suf]
      rw [hGlRd]; ring
    exact hPeelStep (ih rdFin td kFin kTerm (by omega) (by omega) hFoldsNext heOutDb hmNext
      heOutRoot heOutCl hWtNext)

/-! ### Full Generalized Transparent & ZK Causal Reductions (`R ∈ {4, 5, 6}`) -/

private theorem whirCoreGen_implies_r1Entry
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGen ctx D)
    {evalPoint : Array GoldilocksExt5}
    (hevalSz : evalPoint.size = ctx.m0)
    (hevalPt : ∀ i : Fin ctx.m0, GoldilocksExt5.toModel evalPoint[i.val]! = ctx.evalPt i)
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} (hboSz : baseOods.size = 2)
    {combRand : GoldilocksExt5}
    {curInit : TwoCursor} {chInit : V7Challenger} {claimInit : GoldilocksExt5}
    {root0 : Digest64} {bg : GoldilocksExt5} {zOpt : Option GoldilocksExt5}
    {curMid : TwoCursor} {chMid : V7Challenger} {claimMid : GoldilocksExt5} {rootMid : Digest64}
    {foldsMid : Array GoldilocksExt5} {gluedMid : Array GluedClaim}
    {rFin : ℕ} (hrFinEq : rFin = ctx.numRounds - 1)
    {rd0 : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct 0 curInit chInit
      claimInit root0 bg zOpt (ctx.rcAt 0).numQueries ((#[] : Array GoldilocksExt5).size + ctx.pAct.foldingFactor)}
    {rest : WhirInterChain (whirOracleOfDbFor ctx.numRounds D) ctx.pAct bg zOpt
      (fun k => (ctx.rcAt k).numQueries) 1 (ctx.numRounds - 2) rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot
      (#[] ++ rd0.roundAlphas) (#[] ++ rd0.gluedAdded) curMid chMid claimMid rootMid foldsMid gluedMid}
    (rdFin : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct rFin
      curMid chMid claimMid rootMid (ctx.rcAt rFin).numQueries)
    (td : WhirTermData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct rdFin.c5 rdFin.t5 evalPoint
      rdFin.claimOut baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual)
    (k0 : InterRoundKeysInDbGen ctx.numRounds D ctx.pAct 0 2 curInit chInit claimInit root0 bg zOpt
      (ctx.rcAt 0).numQueries ((#[] : Array GoldilocksExt5).size + ctx.pAct.foldingFactor) rd0)
    (kRest : InterChainKeysInDbGen ctx.numRounds D ctx.pAct bg zOpt
      (fun k => (ctx.rcAt k).numQueries) rest)
    (kFin : FinalRoundKeysInDbGen ctx.numRounds rFin D ctx.pAct curMid chMid claimMid rootMid
      (ctx.rcAt rFin).numQueries rdFin)
    (kTerm : TermKeysInDbGen ctx.numRounds D ctx.pAct rdFin.c5 rdFin.t5 evalPoint rdFin.claimOut
      baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual td)
    {e1 : RoundEntryState ctx.m1} {qPts0 : Fin (ctx.rcAt 0).numQueries → Fp5Model}
    (he1Db : dbRoundEntryGen ctx 1 D (k0.yAbsPow 0) = some e1)
    (he1Root : e1.root = rd0.nextRoot)
    (he1Cl : e1.claim = GoldilocksExt5.toModel rd0.claimOut)
    (he1Wt : e1.wt = whirWeightShift
      (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[1]!)
          (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[0]!)
            (whirWeight0 (ctx.evalPt3 (by have := hctx.numRoundsGe2; omega))
              (GoldilocksExt5.toModel combRand)
              (GoldilocksExt5.toModel (baseOods[0]!).1)
              (GoldilocksExt5.toModel (baseOods[1]!).1)))))
      (GoldilocksExt5.toModel rd0.shiftRand)
      (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)
      (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) qPts0)
    (hq0 : ∀ j, qPts0 j = GoldilocksExt5.toModel (rd0.foldedQueries[j.val]!).1)
    (ho0 : rd0.nextOod.size = 2) (hfq0 : rd0.foldedQueries.size = (ctx.rcAt 0).numQueries) :
    ∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) e1.root,
      e1.claim = whirClaimSum e1.wt (polyTable ctx.m1 P₁) := by
  have hRge2 := hctx.numRoundsGe2
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  let fullPoint := (foldsMid ++ rdFin.roundAlphas) ++ td.tail
  have hfpSz : fullPoint.size = ctx.m0 := td.hfullSz.trans hevalSz
  let suf (o k : ℕ) : Fin k → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[o + i.val]!
  let glTerm (g : GluedClaim) : Fp5Model :=
    GoldilocksExt5.toModel g.scalar *
      GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval g.point
        (fullPoint.extract g.foldStart fullPoint.size))
  -- Establish base weight alignment at Round 1 (`r = 1`): `e1.wt` at `suf 3 ctx.m1 = baseW + glSum (#[] ++ rd0.gluedAdded)`
  have hWt1 : Multilinear.mleEval e1.wt (suf 3 ctx.m1) =
      GoldilocksExt5.toModel td.baseW +
        ∑ i : Fin (#[] ++ rd0.gluedAdded).size, glTerm (#[] ++ rd0.gluedAdded)[i.val] := by
    obtain ⟨fTail, _, hfEq, _⟩ := whirInterChain_exists_suffix rest
    have hfp0 : ∀ t (ht : t < 3), fullPoint[t]! = rd0.roundAlphas[t]! := fun t ht => by
      dsimp only [fullPoint]
      rw [arr_getElem!_append_left (foldsMid ++ rdFin.roundAlphas) td.tail
            (by rw [Array.size_append, hfEq, Array.size_append, Array.empty_append, k0.hScLen]; omega),
          arr_getElem!_append_left foldsMid rdFin.roundAlphas
            (by rw [hfEq, Array.size_append, Array.empty_append, k0.hScLen]; omega),
          hfEq, Array.empty_append,
          arr_getElem!_append_left rd0.roundAlphas fTail (by rw [k0.hScLen]; omega)]
    have heqRef := eqEval_refines td.heq
    have hfp0Sz : 0 + ctx.m0 = fullPoint.size := by omega
    have hfp1Sz : (#[] : Array GoldilocksExt5).size + ctx.pAct.foldingFactor + ctx.m1 = fullPoint.size := by
      rw [hfpSz, hk3Act]; simp only [Array.size_empty, zero_add]
      unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega
    have hbaseW : GoldilocksExt5.toModel td.baseW =
        eqPoly ctx.evalPt (suf 0 ctx.m0) +
        GoldilocksExt5.toModel combRand *
          (∏ j : Fin ctx.m0, (((1 : Fp5Model) - suf 0 ctx.m0 j) + suf 0 ctx.m0 j *
            (GoldilocksExt5.toModel (baseOods[0]!).1) ^ (2 ^ j.val))) +
        (GoldilocksExt5.toModel combRand) ^ 2 *
          (∏ j : Fin ctx.m0, (((1 : Fp5Model) - suf 0 ctx.m0 j) + suf 0 ctx.m0 j *
            (GoldilocksExt5.toModel (baseOods[1]!).1) ^ (2 ^ j.val))) := by
      rw [td.hbaseW, heqRef.2]
      have heqPt : eqPoly (fun i : Fin evalPoint.size => GoldilocksExt5.toModel evalPoint[i.val])
          (fun i : Fin evalPoint.size => GoldilocksExt5.toModel (fullPoint[i.val]'(by omega))) =
          eqPoly ctx.evalPt (suf 0 ctx.m0) := by
        unfold eqPoly
        rw [← Equiv.prod_comp (finCongr hevalSz.symm)]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [finCongr_apply, Fin.val_cast, ← getElem!_pos evalPoint i.val (by omega), hevalPt i]
        dsimp only [suf]; simp [getElem!_pos fullPoint i.val (by omega)]
      have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
      have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
      have hboSum : ∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval baseOods[i.val].1 fullPoint) =
          GoldilocksExt5.toModel combRand *
            (∏ j : Fin ctx.m0, (((1 : Fp5Model) - suf 0 ctx.m0 j) + suf 0 ctx.m0 j *
              (GoldilocksExt5.toModel (baseOods[0]!).1) ^ (2 ^ j.val))) +
          (GoldilocksExt5.toModel combRand) ^ 2 *
            (∏ j : Fin ctx.m0, (((1 : Fp5Model) - suf 0 ctx.m0 j) + suf 0 ctx.m0 j *
              (GoldilocksExt5.toModel (baseOods[1]!).1) ^ (2 ^ j.val))) := by
        rw [← Equiv.sum_comp (finCongr hboSz.symm), Fin.sum_univ_two]
        simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, hbo0E, hbo1E]
        have hexAll : fullPoint = fullPoint.extract 0 fullPoint.size := by
          apply Array.ext
          · simp
          · intro i hi1 hi2; simp
        conv_lhs => rw [hexAll]
        rw [univW_extract_eq fullPoint 0 ctx.m0 hfp0Sz, univW_extract_eq fullPoint 0 ctx.m0 hfp0Sz]
      rw [heqPt, hboSum, add_assoc]
    have hfp1Sz' : 3 + ctx.m1 = fullPoint.size := by
      rw [hfpSz]; unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega
    have hGl0 := gluedRound_sum_eq_at (m := ctx.m1) rd0 (by simp [hk3Act]) fullPoint hfp1Sz' ho0 hfq0 qPts0 hq0
    rw [he1Wt, mleEval_whirWeightShift, mleEval_foldFirst3,
      ← hfp0 0 (by decide), ← hfp0 1 (by decide), ← hfp0 2 (by decide)]
    have hcons0 := arr_getElem!_suf_cons3 fullPoint 0 ctx.m1
    simp only [Nat.zero_add] at hcons0
    rw [hcons0, mleEval_whirWeight0]
    have hm13 : ctx.m1 + 3 = ctx.m0 := by unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega
    have hEqC : eqPoly (ctx.evalPt3 (by omega)) (suf 0 (ctx.m1 + 3)) = eqPoly ctx.evalPt (suf 0 ctx.m0) := by
      unfold eqPoly
      rw [← Equiv.prod_comp (finCongr hm13)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [WhirQromGenCtx.evalPt3, suf, finCongr_apply, Fin.val_cast]; rfl
    have hProdC : ∀ z : Fp5Model,
        (∏ j : Fin (ctx.m1 + 3), ((1 - suf 0 (ctx.m1 + 3) j) + suf 0 (ctx.m1 + 3) j * z ^ (2 ^ j.val))) =
        (∏ j : Fin ctx.m0, ((1 - suf 0 ctx.m0 j) + suf 0 ctx.m0 j * z ^ (2 ^ j.val))) := fun z => by
      rw [← Equiv.prod_comp (finCongr hm13)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [suf, finCongr_apply, Fin.val_cast]
    dsimp only [suf] at hEqC hProdC; simp only [Nat.zero_add] at hEqC hProdC
    have hGlSum : (∑ i : Fin (#[] ++ rd0.gluedAdded).size, glTerm (#[] ++ rd0.gluedAdded)[i.val]) =
        ∑ i : Fin rd0.gluedAdded.size,
          GoldilocksExt5.toModel rd0.gluedAdded[i.val].scalar *
            GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval rd0.gluedAdded[i.val].point
              (fullPoint.extract rd0.gluedAdded[i.val].foldStart fullPoint.size)) :=
      Finset.sum_equiv (finCongr (by simp : (#[] ++ rd0.gluedAdded).size = rd0.gluedAdded.size))
        (by simp) (fun i _ => by simp [glTerm])
    rw [hEqC, hProdC, hProdC, hbaseW, hGlSum, hGl0]
    dsimp only [suf]; simp only [Nat.zero_add]; ring
  have hm1In : ChMeta rd0.t6 (6 * 1 + 2).toUInt64 (k0.yAbsPow 0) ByteArray.empty := k0.hMetaOut
  exact whirInterChainGen_peel hctx hNoBad hevalSz hrFinEq rdFin td kFin kTerm rest kRest
    le_rfl (by omega) (by simp [k0.hScLen]) he1Db hm1In he1Root he1Cl hWt1

private theorem peel_chain_head {H : WhirHashOracle} {p : WhirParams}
    {bg : GoldilocksExt5} {zOpt : Option GoldilocksExt5} {qAt : ℕ → ℕ}
    {R R' : ℕ} (hR' : R = R') (hR : 2 ≤ R') {c0 cM : TwoCursor} {ch0 chM : V7Challenger}
    {cl0 clM : GoldilocksExt5} {r0 rM : Digest64}
    {fM : Array GoldilocksExt5} {gM : Array GluedClaim}
    (chain : WhirInterChain H p bg zOpt qAt 0 (R - 1) c0 ch0 cl0 r0 #[] #[] cM chM clM rM fM gM) :
    ∀ {D : WhirQromX → Option WhirQromY} (hH : H = whirOracleOfDbFor R' D),
      InterChainKeysInDbGen R' D p bg zOpt qAt (hH ▸ chain) →
      ∃ (rd0 : WhirInterRoundData (whirOracleOfDbFor R' D) p 0 c0 ch0 cl0 r0 bg zOpt (qAt 0)
          ((#[] : Array GoldilocksExt5).size + p.foldingFactor))
        (rest : WhirInterChain (whirOracleOfDbFor R' D) p bg zOpt qAt 1 (R' - 2) rd0.c5 rd0.t6
          rd0.claimOut rd0.nextRoot (#[] ++ rd0.roundAlphas) (#[] ++ rd0.gluedAdded)
          cM chM clM rM fM gM),
        Nonempty (InterRoundKeysInDbGen R' D p 0 2 c0 ch0 cl0 r0 bg zOpt (qAt 0)
          ((#[] : Array GoldilocksExt5).size + p.foldingFactor) rd0) ∧
        Nonempty (InterChainKeysInDbGen R' D p bg zOpt qAt rest) := by
  subst hR'
  intro D hH kChain
  subst hH
  have hsub : R - 1 = (R - 2) + 1 := by omega
  generalize hrem : R - 1 = rem at chain kChain hsub
  cases kChain with
  | nil => omega
  | @cons _ rem' _ _ _ _ _ _ _ _ _ _ _ _ rd0 rest k0 kRest =>
    have hremEq : rem' = R - 2 := by omega
    subst hremEq
    exact ⟨rd0, rest, ⟨k0⟩, ⟨kRest⟩⟩

/-- **Full Generalized `R`-Round + Terminal Causal Reduction (Transparent Mode, `R ∈ {4, 5, 6}`):** -/
theorem whirForgeTransparentGen_implies_bad_of_allQueries {A : Type*}
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .transparent)
    (proofOf : A → ByteArray) (a : A) (D : WhirQromX → Option WhirQromY)
    (hAll : ∃ H : WhirQromX → WhirQromY, AllQueriesInDb H D (whirVerCompGen ctx (proofOf a)))
    (hf : WhirForgeTransparentGen ctx proofOf (a, D)) :
    WhirDbBadGen ctx D := by
  by_contra hNoBad
  obtain ⟨H_or, hAllH⟩ := hAll
  obtain ⟨root0', hpr0, hacc, hNoOpen⟩ := hf
  have hRge2 := hctx.numRoundsGe2
  have h0Lt : 0 < ctx.numRounds := by omega
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGen ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDbFor ctx.numRounds D
  obtain ⟨_, _, hevalSz, htargSz, _⟩ := verifyTransparentMultiWith_guards_full hacc
  obtain ⟨cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0, batchGamma, baseOods, combRand,
    y1, yO0, yO1, y2, hcur0, hr0Read, hy1, hDO0, hDO1, hD2, _, hgamma, hoods0, hcomb, hcl0Eq,
    ⟨coreKeys⟩⟩ :=
    whirVerCompGen_records_all_keys_transparent hNoCol hctx hmode hacc hAllH
  have hroot0Eq : root0 = root0' := by
    unfold proofRoot0 at hpr0; rw [← hcur0, hr0Read, Option.map_some] at hpr0
    exact Option.some.inj hpr0
  subst hroot0Eq
  have hpActEq : ctx.pAct = ctx.p := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hpR : ctx.pAct.numRounds = ctx.numRounds := WhirQromGenCtx.OK.pAct_numRounds (ctx := ctx)
  rw [hctx.ood2] at hoods0
  -- Peel Round 0 off `coreKeys.ext.inter`
  obtain ⟨rd0, rest, ⟨k0⟩, ⟨kRest⟩⟩ := peel_chain_head hpR hRge2 coreKeys.ext.inter rfl coreKeys.kInter
  -- (1) Round 1 transparent causal alignment (`r = 1`)
  set ch0 := initWhirChallengerMultiWith H ctx.p ctx.evalPointArr ctx.targetsArr
  have hm0 : ChMeta ch0 0 ch0.state ByteArray.empty := chInitWith_meta H _
  have hm_r0 : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hmFl1, hal1⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_r0
    (by rw [digest64Bytes_size]; decide) (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64_size_le 1 _ _) hy1
  have hNoR1 : ¬ whirR1TransBadGen ctx D (digest64Bytes root0) y1 := fun hb =>
    hNoKey _ y1 hy1 (Or.inl ⟨_, 1, ch0.state, digest64Bytes root0, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inl ⟨rfl, Or.inl ⟨hmode, hb⟩⟩⟩)
  have hNoR1Body : ¬ (xofScanThreeExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = none ∨
      xofHit1 (xofWords fun i : Fin 24 => y1 i.succ) fun γM =>
        colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
          (dbExtractTransCols D ctx.p root0) γM ∨
        colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
          (dbExtractTransCols D ctx.p root0) ctx.evalPt ctx.targets γM) := fun hb =>
    hNoR1 ⟨root0, decodeDigest64_digest64Bytes _, hb⟩
  obtain ⟨p1a, γ1, p1b, z00_1, p1c, z01_1, hsc1a, hsc1c, hsc1e, hsc1⟩ :=
    xofScanThreeExt5_of_ne_none (fun hn => hNoR1Body (Or.inl hn))
  obtain ⟨hγEq, hal1b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1a hgamma
  have hm1 : ChMeta ch2 1 (y1 0) ByteArray.empty := sampleChallengeExt5With_meta hmFl1 hgamma
  obtain ⟨hboSz, chs0_1, _, _, h010, _, _, _, _, h01st, _⟩ := readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  have hfl1b : chFlushWith H (chs0_1 0) = chs0_1 0 := by rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
  have hs00 := h01st 0
  change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hs00
  rw [← hbo0E] at hs00
  obtain ⟨hz00Eq, hal1c⟩ := sampleChallengeExt5With_eq_of_aligned_some
    (by rw [hfl1b, h010]; exact hal1b) hsc1c hs00
  have hfl1c : chFlushWith H (chs0_1 1) = chs0_1 1 := by
    have hm1b := sampleChallengeExt5With_meta (by rw [hfl1b, h010]; exact hm1) hs00
    unfold chFlushWith; simp [hm1b.2.2.2.2]
  have hs01 := h01st 1
  change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hs01
  rw [← hbo1E] at hs01
  have hz01Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1c]) hsc1e hs01).1
  let r1 : R1State := ⟨root0, none, none, batchGamma, (baseOods[0]!).1, (baseOods[1]!).1⟩
  have hr1Db : dbR1OfStGen ctx D (y1 0) = some r1 :=
    dbR1OfStGen_eq_trans hmode (dbAbsorbInfo_of_noCol hNoCol hy1) (hγEq ▸ hz00Eq ▸ hz01Eq ▸ hsc1)
  have hNoColMca : ¬ colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (dbExtractTransCols D ctx.p root0)
      (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1a, γ1, hsc1a, Or.inl (hγEq ▸ hb)⟩))
  have hNoColCl : ¬ colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (dbExtractTransCols D ctx.p root0)
      ctx.evalPt ctx.targets (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1a, γ1, hsc1a, Or.inr (hγEq ▸ hb)⟩))
  -- (2) Align `claim0` and Round-0 folded queries
  have hcl0' : GoldilocksExt5.toModel claim0 =
      r1.batchedClaimGen ctx +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
    rw [hcl0Eq]
    have hbt : ∑ c : Fin ctx.targetsArr.size,
        GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val =
        r1.batchedClaimGen ctx := by
      unfold R1State.batchedClaimGen WhirQromGenCtx.targets arrayToFinExt5; dsimp only [r1]
      have ht20 : ctx.targetsArr.size = 20 := htargSz.trans hctx.numCols20
      rw [← Equiv.sum_comp (finCongr ht20.symm)]
      refine Finset.sum_congr rfl fun c _ => by
        simp only [finCongr_apply, Fin.val_cast, getElem!_pos ctx.targetsArr c.val (by omega)]
    have ho0 : ∑ i : Fin baseOods.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) * GoldilocksExt5.toModel baseOods[i.val].2 =
        GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
        (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr hboSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, hbo0E, hbo1E]
    rw [hbt, ho0]; ring
  have hlogL0 : ctx.p.roundLeaves 0 = ctx.logLeaves0 := by unfold WhirQromGenCtx.logLeaves0; rw [hpActEq]
  have hlogD0 : ctx.p.roundDomain 0 = ctx.logDom0 := by unfold WhirQromGenCtx.logDom0; rw [hpActEq]
  have hfqAlign0 : ∀ i : Fin rd0.queries.size,
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩
      let w₀ := dbRound0WordGen ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx := by
    intro i
    obtain ⟨combinedVals, xLeaf, foldedPtBase, foldedVal, hdec0, hxLeaf, hfold, hfqEq⟩ :=
      rd0.hfqProps i.val i.isLt
    simp only [beq_self_eq_true, ↓reduceIte] at hdec0
    obtain ⟨cols, baseComb, hdec, hbc, hcvEq⟩ := hdec0
    have hk3Act : ctx.pAct.foldingFactor = 3 := by rw [hpActEq]; exact hctx.foldK3
    have h2k : 2 ^ ctx.pAct.foldingFactor = 8 := by rw [hk3Act]; rfl
    rw [h2k] at hdec hbc; rw [hcvEq] at hfold
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := k0.hOpenExt.2.2.1 i.val i.isLt
    simp only [beq_self_eq_true, ↓reduceIte, h2k] at hpSz
    have hsalt0 : ctx.p.zkSaltBytes = 0 := zkSaltBytes_eq_zero_of_transparent hctx.shapeOk hmode
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hpActEq, hctx.numCols20, hsalt0]
      simp only [whirMaxHashBytes, whirRound0Cols]; omega
    have hqiSome : rd0.queries[i.val]? = some rd0.queries[i.val] := Array.getElem?_eq_getElem i.isLt
    obtain ⟨hRecLf, hRecNd⟩ := k0.hMkDb i.val rd0.queries[i.val] lf hlfSz hqiSome hor
    have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by rw [hpActEq, hmode]; decide
    have hleafDb : dbExtractMerkleLeaf D ctx.pAct.mode.leafDomain root0 ctx.logLeaves0 rd0.queries[i.val] =
        some (rd0.payloads[i.val]! ++ salt) := by
      rw [← hlfEq]
      exact dbExtractMerkleLeaf_of_prunedOpening_for (R := ctx.numRounds) hNoCol hLeafDomNe
        k0.hOpenExt.2.2.2 hqiSome hor hlfSz hRecLf hRecNd
    have hcolsSz : cols.size = 20 :=
      decodeBaseColsLeaf_size (by simpa [whirRound0Cols, hpActEq, hctx.numCols20] using hdec)
    have hextr : cols.extract 0 ctx.pAct.numCols = cols := by
      apply Array.ext
      · simp [hpActEq, hctx.numCols20, hcolsSz]
      · intro m hm1 hm2; simp [Array.getElem_extract]
    rw [hextr] at hbc
    have hbcRef := combineBaseColsLeaf_refines hcolsSz hbc
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel baseComb[u.val]! =
          dbRound0WordGen ctx D r1
            (cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u) := by
      intro u; rw [hbcRef.2 u]; unfold dbRound0WordGen; rw [hmode]; dsimp only [r1]
      refine Finset.sum_congr rfl fun c _ => congrArg ((GoldilocksExt5.toModel batchGamma) ^ c.val * ·) ?_
      unfold dbExtractTransCols; rw [hlogD0, hlogL0]
      exact (dbExtractBaseCol_at_leaf (hctx.domEq 0 h0Lt) (hctx.domLe32 0 h0Lt)
        ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u (by rw [← hpActEq]; exact hleafDb)
        (by simpa [whirRound0Cols, hpActEq] using hpSz) (by rw [← hpActEq]; exact hsSz)
        (by simpa [whirRound0Cols, hpActEq] using hdec) c.val).symm
    have hxBase : xLeaf = cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 rd0.queries[i.val] := by
      have h1 := cosetLeafPoint_eq_some (logDom := ctx.logDom0) (logLeaves := ctx.logLeaves0)
        (by have : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0Lt; omega)
        (hctx.domLe32 0 h0Lt)
        (show rd0.queries[i.val] < 2 ^ ctx.logLeaves0 from k0.hOpenExt.2.1 i.val i.isLt)
      rw [getElem!_pos rd0.queries i.val i.isLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rd0.roundAlphas = #[rd0.roundAlphas[0]!, rd0.roundAlphas[1]!, rd0.roundAlphas[2]!] := by
      apply Array.ext
      · simp [k0.hScLen]
      · intro m hm1 hm2
        have hlt3 : m < 3 := by simp at hm2; exact hm2
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rd0.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rd0.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rd0.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf baseComb (cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 rd0.queries[i.val])
        #[rd0.roundAlphas[0]!, rd0.roundAlphas[1]!, rd0.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (hctx.domEq 0 h0Lt) (hctx.domLe32 0 h0Lt)
      ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ (dbRound0WordGen ctx D r1) hvalsAg hfold3
    rw [hfqEq]
    exact ⟨hfAlign.1, by rw [goldilocksExt5_toModel_embed]; exact hfAlign.2⟩
  -- (3) Compose Stage 0 + Inductive Chain (`whirCoreGen_implies_r1Entry`) → `(P₀, B₀)`
  obtain ⟨e1, qPts0, he1Db, he1Root, he1Cl, he1Wt, hq0, ho0, hfq0, hPeel0⟩ :=
    whirRound0Gen_forward_and_peel hctx hNoBad hr1Db hm1 hoods0 rfl rfl hcomb hDO0 hDO1 hD2 hcl0'
      rd0 k0 hfqAlign0
  have hm0Eq := hctx.m0_eq_trans hmode
  have hevalM0 : ctx.evalPointArr.size = ctx.m0 := hevalSz.trans hm0Eq.symm
  have hevalPt : ∀ i : Fin ctx.m0, GoldilocksExt5.toModel ctx.evalPointArr[i.val]! = ctx.evalPt i := fun i => by
    unfold WhirQromGenCtx.evalPt arrayToFinExt5; simp only [hmode]
  have hR1Entry := whirCoreGen_implies_r1Entry hctx hNoBad hevalM0 hevalPt hboSz
    (by rw [hpR]) coreKeys.ext.rdFin coreKeys.ext.td k0 kRest coreKeys.kFin coreKeys.kTerm
    he1Db he1Root he1Cl he1Wt hq0 ho0 hfq0
  obtain ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩ := hPeel0 hR1Entry
  -- (4) Peel `batchGamma` → `ExistsValidWhirOpeningTransparent`!
  have hB₀Ag' : ∀ x ∈ B₀,
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        dbExtractTransCols D ctx.p root0 c x = P₀.eval x := fun x hx => by
    have h := hB₀Ag x hx; unfold dbRound0WordGen at h; rw [hmode] at h; exact h
  have hexV : ∃ v : Fin 20 → Fp5Model[X],
      (∀ c, (v c).degree < (ctx.rcAt 0).cert.d) ∧
      ∀ c, ∀ x ∈ B₀, dbExtractTransCols D ctx.p root0 c x = (v c).eval x := by
    by_contra hno; exact hNoColMca ⟨P₀, hP₀Deg, B₀, hB₀Sub, hB₀Card, hB₀Ag', hno⟩
  obtain ⟨v, hvDeg, hvAg⟩ := hexV
  have hvL : v ∈ tupleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (dbExtractTransCols D ctx.p root0) := by
    rw [mem_tupleJohnsonList]
    refine ⟨hvDeg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun c => hvAg c x hx⟩)⟩
  have hP₀EqSum : P₀ = ∑ c : Fin 20,
      Polynomial.C ((GoldilocksExt5.toModel batchGamma) ^ c.val) * v c := by
    refine poly_eq_of_agree_on_finset hP₀Deg ?_ ((d0_le_thrLo_gen hctx).trans hB₀Card) ?_
    · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro c _; exact degree_C_mul_lt (hvDeg c)
    · intro x hx
      rw [← hB₀Ag' x hx, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [hvAg c x hx]
  have hSumMle : ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        Multilinear.mleEval (polyTable ctx.m0 (v c)) ctx.evalPt =
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val * ctx.targets c := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun c : Fin 20 => (GoldilocksExt5.toModel batchGamma) ^ c.val) v) ctx.evalPt
    rw [← hP₀EqSum] at hlin; rw [← hlin, ← hBatchedEq]
    unfold R1State.batchedClaimGen; dsimp only [r1]
    refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hvEval : ∀ c : Fin 20,
      Multilinear.mleEval (polyTable ctx.m0 (v c)) ctx.evalPt = ctx.targets c := fun c => by
    by_contra hne; exact hNoColCl ⟨v, hvL, ⟨c, hne⟩, hSumMle⟩
  apply hNoOpen
  refine ⟨v, hvDeg, ⟨B₀, by rw [hlogD0, hlogL0]; exact hB₀Sub, hB₀Card, hvAg⟩, fun c => ?_⟩
  have hc := hvEval c
  unfold WhirQromGenCtx.evalPt WhirQromGenCtx.targets arrayToFinExt5 at hc
  simp only [hmode] at hc
  rw [← hc]
  clear hc hSumMle hNoColCl hNoColMca hP₀EqSum hvL hvAg hvDeg hBatchedEq hB₀Ag' hB₀Ag hB₀Card hB₀Sub
    hevalPt hR1Entry hPeel0
  revert hm0Eq; generalize ctx.m0 = m0'; rintro rfl; rfl

/-- **Full Generalized `R`-Round + Terminal Causal Reduction (ZK Mode, `R ∈ {4, 5, 6}`):** -/
theorem whirForgeZkGen_implies_bad_of_allQueries {A : Type*}
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    (proofOf : A → ByteArray) (a : A) (D : WhirQromX → Option WhirQromY)
    (hAll : ∃ H : WhirQromX → WhirQromY, AllQueriesInDb H D (whirVerCompGen ctx (proofOf a)))
    (hf : WhirForgeZkGen ctx proofOf (a, D)) :
    WhirDbBadGen ctx D := by
  by_contra hNoBad
  obtain ⟨H_or, hAllH⟩ := hAll
  obtain ⟨root0', hpr0, hacc, hNoOpen⟩ := hf
  have hRge2 := hctx.numRoundsGe2
  have h0Lt : 0 < ctx.numRounds := by omega
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGen ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDbFor ctx.numRounds D
  obtain ⟨_, hsalt64, _, hevalSz, htargSz, _⟩ := verifyZkMultiWith_guards_full hacc
  obtain ⟨cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0, maskTarget, zookRho,
    batchGamma, baseOods, combRand, yMask, y1, yO0, yO1, y2,
    hcur0, hr0Read, _, hDMask, hy1, hDO0, hDO1, hD2, _, hrho, hgamma, hoods0, hcomb, hcl0Eq,
    ⟨coreKeys⟩⟩ :=
    whirVerCompGen_records_all_keys_zk hNoCol hctx hmode hacc hAllH
  have hroot0Eq : root0 = root0' := by
    unfold proofRoot0 at hpr0; rw [← hcur0, hr0Read, Option.map_some] at hpr0
    exact Option.some.inj hpr0
  subst hroot0Eq
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hpR : ctx.pAct.numRounds = ctx.numRounds := WhirQromGenCtx.OK.pAct_numRounds (ctx := ctx)
  rw [hctx.ood2] at hoods0
  -- Peel Round 0 off `coreKeys.ext.inter`
  obtain ⟨rd0, rest, ⟨k0⟩, ⟨kRest⟩⟩ := peel_chain_head hpR hRge2 coreKeys.ext.inter rfl coreKeys.kInter
  -- (1) Round 1 ZK causal alignment
  set ch0 := initWhirChallengerMultiWith H ctx.p ctx.evalPointArr ctx.targetsArr
  have hm0 : ChMeta ch0 0 ch0.state ByteArray.empty := chInitWith_meta H _
  have hdMask : H.hashBytes .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty maskTarget) = yMask 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDMask
  have hPreMask := dbPreimageExt5_of_noCol hNoCol hDMask
  have hm_r0_2 : ChMeta (observeTaggedWith H (ch0.observeDigest64 root0) .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty maskTarget))
      0 ch0.state (digest64PairBytes root0 (yMask 0)) := by
    unfold observeTaggedWith; rw [hdMask]
    exact observeDigest64_meta_one (observeDigest64_meta_empty hm0 root0) (yMask 0)
  obtain ⟨hmFl1, hal1⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_r0_2
    (by rw [digest64PairBytes_size]; decide) (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64Pair_size_le 1 _ _ _) hy1
  have hNoR1 : ¬ whirR1ZkBadGen ctx D (digest64PairBytes root0 (yMask 0)) y1 := fun hb =>
    hNoKey _ y1 hy1 (Or.inl ⟨_, 1, ch0.state, digest64PairBytes root0 (yMask 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inl ⟨rfl, Or.inr ⟨hmode, hb⟩⟩⟩)
  let uCols := dbExtractZkCols D ctx.p root0
  let uMask := dbExtractZkMaskCol D ctx.p root0
  let mtM := GoldilocksExt5.toModel maskTarget
  have hNoR1Body : ¬ (xofScanFourExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = none ∨
      xofHit2 (xofWords fun i : Fin 24 => y1 i.succ)
        (fun ρM =>
          colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2
            ![uCols 0, uMask] ρM ∨
          colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2
            ![uCols 0, uMask] ctx.evalPt ![ctx.targets 0, mtM] ρM)
        (fun ρM γM =>
          colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
            (zkShiftCols uCols uMask ρM) γM ∨
          colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
            (zkShiftCols uCols uMask ρM) ctx.evalPt (zkShiftTargets ctx.targets mtM ρM) γM)) :=
    fun hb => hNoR1 ⟨root0, yMask 0, maskTarget, decodeDigest64Pair_eq _ _, hPreMask, hb⟩
  obtain ⟨p1a, ρ1, p1b, γ1, p1c, z00_1, p1d, z01_1, hsc1a, hsc1c, hsc1e, hsc1g, hsc1Two, hsc1⟩ :=
    xofScanFourExt5_of_ne_none (fun hn => hNoR1Body (Or.inl hn))
  obtain ⟨hρEq, hal1b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1a hrho
  have hm1a : ChMeta ch3 1 (y1 0) ByteArray.empty := sampleChallengeExt5With_meta hmFl1 hrho
  have hfl1a : chFlushWith H ch3 = ch3 := by unfold chFlushWith; simp [hm1a.2.2.2.2]
  obtain ⟨hγEq, hal1c⟩ := sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1a]) hsc1c hgamma
  have hm1 : ChMeta ch4 1 (y1 0) ByteArray.empty :=
    sampleChallengeExt5With_meta (by rw [hfl1a]; exact hm1a) hgamma
  obtain ⟨hboSz, chs0_1, _, _, h010, _, _, _, _, h01st, _⟩ := readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  have hfl1b : chFlushWith H (chs0_1 0) = chs0_1 0 := by rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
  have hs00 := h01st 0
  change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hs00
  rw [← hbo0E] at hs00
  obtain ⟨hz00Eq, hal1d⟩ := sampleChallengeExt5With_eq_of_aligned_some
    (by rw [hfl1b, h010]; exact hal1c) hsc1e hs00
  have hfl1c : chFlushWith H (chs0_1 1) = chs0_1 1 := by
    have hm1b := sampleChallengeExt5With_meta (by rw [hfl1b, h010]; exact hm1) hs00
    unfold chFlushWith; simp [hm1b.2.2.2.2]
  have hs01 := h01st 1
  change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hs01
  rw [← hbo1E] at hs01
  have hz01Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1c]) hsc1g hs01).1
  let r1 : R1State := ⟨root0, some maskTarget, some zookRho, batchGamma, (baseOods[0]!).1, (baseOods[1]!).1⟩
  have hr1Db : dbR1OfStGen ctx D (y1 0) = some r1 :=
    dbR1OfStGen_eq_zk hmode (dbAbsorbInfo_of_noCol hNoCol hy1) hPreMask
      (hρEq ▸ hγEq ▸ hz00Eq ▸ hz01Eq ▸ hsc1)
  have hNoRhoMca : ¬ colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2
      ![uCols 0, uMask] (GoldilocksExt5.toModel zookRho) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inl (Or.inl (hρEq ▸ hb))⟩))
  have hNoRhoCl : ¬ colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2
      ![uCols 0, uMask] ctx.evalPt ![ctx.targets 0, mtM] (GoldilocksExt5.toModel zookRho) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inl (Or.inr (hρEq ▸ hb))⟩))
  have hNoGamMca : ¬ colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
      (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inr (Or.inl (hρEq ▸ hγEq ▸ hb))⟩))
  have hNoGamCl : ¬ colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
      (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) ctx.evalPt
      (zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho))
      (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inr (Or.inr (hρEq ▸ hγEq ▸ hb))⟩))
  -- (2) Align `claim0` and Round-0 ZK folded queries
  have hcl0' : GoldilocksExt5.toModel claim0 =
      r1.batchedClaimGen ctx +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
    rw [hcl0Eq]
    have hbt : (∑ c : Fin ctx.targetsArr.size,
        GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho =
        r1.batchedClaimGen ctx := by
      change _ + _ = (∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho
      have ht20 : ctx.targetsArr.size = 20 := htargSz.trans hctx.numCols20
      refine congrArg (· + GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho) ?_
      unfold WhirQromGenCtx.targets arrayToFinExt5
      rw [← Equiv.sum_comp (finCongr ht20.symm)]
      refine Finset.sum_congr rfl fun c _ => by
        simp only [finCongr_apply, Fin.val_cast, getElem!_pos ctx.targetsArr c.val (by omega)]
    have ho0 : ∑ i : Fin baseOods.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) * GoldilocksExt5.toModel baseOods[i.val].2 =
        GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
        (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr hboSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, hbo0E, hbo1E]
    rw [hbt, ho0]; ring
  have hlogL0 : ctx.p.zkExtParams.roundLeaves 0 = ctx.logLeaves0 := by unfold WhirQromGenCtx.logLeaves0; rw [hpActEq]
  have hlogD0 : ctx.p.zkExtParams.roundDomain 0 = ctx.logDom0 := by unfold WhirQromGenCtx.logDom0; rw [hpActEq]
  have hfqAlign0 : ∀ i : Fin rd0.queries.size,
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩
      let w₀ := dbRound0WordGen ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx := by
    intro i
    obtain ⟨combinedVals, xLeaf, foldedPtBase, foldedVal, hdec0, hxLeaf, hfold, hfqEq⟩ :=
      rd0.hfqProps i.val i.isLt
    simp only [beq_self_eq_true, ↓reduceIte] at hdec0
    obtain ⟨cols, baseComb, hdec, hbc, hcvEq⟩ := hdec0
    have hk3Act : ctx.pAct.foldingFactor = 3 := by rw [hpActEq]; exact hctx.foldK3
    have h2k : 2 ^ ctx.pAct.foldingFactor = 8 := by rw [hk3Act]; rfl
    rw [h2k] at hdec hbc; rw [hcvEq] at hfold
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := k0.hOpenExt.2.2.1 i.val i.isLt
    simp only [beq_self_eq_true, ↓reduceIte, h2k] at hpSz
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hpActEq]
      change (whirRound0Cols ctx.p.numCols (some zookRho)) * 8 * 8 + ctx.p.zkSaltBytes ≤ whirMaxHashBytes
      rw [hctx.numCols20, hsalt64]; simp only [whirMaxHashBytes, whirRound0Cols]; omega
    have hqiSome : rd0.queries[i.val]? = some rd0.queries[i.val] := Array.getElem?_eq_getElem i.isLt
    obtain ⟨hRecLf, hRecNd⟩ := k0.hMkDb i.val rd0.queries[i.val] lf hlfSz hqiSome hor
    have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
      rw [hpActEq]; change ctx.p.mode.leafDomain ≠ .whirSqueeze; rw [hmode]; decide
    have hleafDb : dbExtractMerkleLeaf D ctx.p.mode.leafDomain root0 ctx.logLeaves0 rd0.queries[i.val] =
        some (rd0.payloads[i.val]! ++ salt) := by
      rw [← hlfEq]
      have h1 := dbExtractMerkleLeaf_of_prunedOpening_for (R := ctx.numRounds) hNoCol hLeafDomNe
        k0.hOpenExt.2.2.2 hqiSome hor hlfSz hRecLf hRecNd
      have hdm : ctx.pAct.mode.leafDomain = ctx.p.mode.leafDomain := by rw [hpActEq]; rfl
      rwa [hdm] at h1
    have hcolsSz : cols.size = 25 :=
      decodeBaseColsLeaf_size (by
        have hnc : ctx.pAct.numCols = 20 := by rw [hpActEq]; exact hctx.numCols20
        simpa [whirRound0Cols, hnc] using hdec)
    have hwitSz : (cols.extract 0 ctx.pAct.numCols).size = 20 := by
      have hnc : ctx.pAct.numCols = 20 := by rw [hpActEq]; exact hctx.numCols20
      rw [Array.size_extract, hcolsSz, hnc]; omega
    have hbcRef := combineBaseColsLeaf_refines hwitSz hbc
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel ((whirRound0CombinedVals ctx.pAct cols baseComb (some zookRho))[u.val]!) =
          dbRound0WordGen ctx D r1
            (cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u) := by
      intro u
      rw [whirRound0CombinedVals_zk_refines hk3Act, hbcRef.2 u]
      unfold dbRound0WordGen; rw [hmode]; dsimp only [r1]
      have hncAct : ctx.pAct.numCols = ctx.p.numCols := by rw [hpActEq]; rfl
      have hsaltAct : ctx.pAct.zkSaltBytes = ctx.p.zkSaltBytes := by rw [hpActEq]; rfl
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun c _ => congrArg ((GoldilocksExt5.toModel batchGamma) ^ c.val * ·) ?_
        have hexC : (cols.extract 0 ctx.pAct.numCols)[c.val]! = cols[c.val]! := by
          have hltE : c.val < (cols.extract 0 ctx.pAct.numCols).size := by rw [hwitSz]; exact c.isLt
          rw [getElem!_pos _ c.val hltE, Array.getElem_extract]
          simp [getElem!_pos cols c.val (by omega)]
        rw [hexC]; unfold dbExtractZkCols; rw [hlogD0, hlogL0]
        exact (dbExtractBaseCol_at_leaf (hctx.domEq 0 h0Lt) (hctx.domLe32 0 h0Lt)
          ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u hleafDb
          (by simpa [whirRound0Cols, hncAct] using hpSz) (by rwa [← hsaltAct])
          (by simpa [whirRound0Cols, hncAct] using hdec) c.val).symm
      · refine congrArg (GoldilocksExt5.toModel zookRho * ·) ?_
        conv_lhs => rw [hncAct]
        have hmk := dbExtractZkMaskCol_at_leaf (p := ctx.p)
          (by rw [hlogD0, hlogL0]; exact hctx.domEq 0 h0Lt)
          (by rw [hlogD0]; exact hctx.domLe32 0 h0Lt)
          ⟨rd0.queries[i.val], by rw [hlogL0]; exact k0.hOpenExt.2.1 i.val i.isLt⟩ u
          (hlogL0.symm ▸ hleafDb)
          (by simpa [whirRound0Cols, hncAct] using hpSz) (by rwa [← hsaltAct])
          (by simpa [whirRound0Cols, hncAct] using hdec)
        have hptEq : cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u =
            cosetDom0Pt (ctx.p.zkExtParams.roundDomain 0) (ctx.p.zkExtParams.roundLeaves 0)
              ⟨rd0.queries[i.val], by rw [hlogL0]; exact k0.hOpenExt.2.1 i.val i.isLt⟩ u := by
          unfold cosetDom0Pt cosetLeafBasePt; simp only [hlogD0, hlogL0]
        rw [hptEq, hmk]
    have hxBase : xLeaf = cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 rd0.queries[i.val] := by
      have h1 := cosetLeafPoint_eq_some (logDom := ctx.logDom0) (logLeaves := ctx.logLeaves0)
        (by have : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0Lt; omega)
        (hctx.domLe32 0 h0Lt)
        (show rd0.queries[i.val] < 2 ^ ctx.logLeaves0 from k0.hOpenExt.2.1 i.val i.isLt)
      rw [getElem!_pos rd0.queries i.val i.isLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rd0.roundAlphas = #[rd0.roundAlphas[0]!, rd0.roundAlphas[1]!, rd0.roundAlphas[2]!] := by
      apply Array.ext
      · simp [k0.hScLen]
      · intro m hm1 hm2
        have hlt3 : m < 3 := by simp at hm2; exact hm2
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rd0.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rd0.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rd0.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf (whirRound0CombinedVals ctx.pAct cols baseComb (some zookRho))
        (cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 rd0.queries[i.val])
        #[rd0.roundAlphas[0]!, rd0.roundAlphas[1]!, rd0.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (hctx.domEq 0 h0Lt) (hctx.domLe32 0 h0Lt)
      ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ (dbRound0WordGen ctx D r1) hvalsAg hfold3
    rw [hfqEq]
    exact ⟨hfAlign.1, by rw [goldilocksExt5_toModel_embed]; exact hfAlign.2⟩
  -- (3) Compose Stage 0 + Inductive Chain → `(P₀, B₀)`
  obtain ⟨e1, qPts0, he1Db, he1Root, he1Cl, he1Wt, hq0, ho0, hfq0, hPeel0⟩ :=
    whirRound0Gen_forward_and_peel hctx hNoBad hr1Db hm1 hoods0 rfl rfl hcomb hDO0 hDO1 hD2 hcl0'
      rd0 k0 hfqAlign0
  have hm0Eq := hctx.m0_eq_zk hmode
  have hevalM0 : (ctx.evalPointArr.push GoldilocksExt5.zero).size = ctx.m0 := by
    rw [Array.size_push, hevalSz, hm0Eq]
  have hevalPt : ∀ i : Fin ctx.m0,
      GoldilocksExt5.toModel (ctx.evalPointArr.push GoldilocksExt5.zero)[i.val]! = ctx.evalPt i := fun i => by
    unfold WhirQromGenCtx.evalPt; simp only [hmode]
    rw [getElem!_pos (ctx.evalPointArr.push GoldilocksExt5.zero) i.val (by omega)]
    by_cases hi : i.val < ctx.p.logNumRows
    · rw [ite_eq_left hi, Array.getElem_push_lt (by omega), getElem!_pos ctx.evalPointArr i.val (by omega)]
    · rw [ite_eq_right hi]
      have hiEq : i.val = ctx.evalPointArr.size := by omega
      simp only [hiEq, Array.getElem_push_eq]
      exact GoldilocksExt5.toModel_zero
  have hR1Entry := whirCoreGen_implies_r1Entry hctx hNoBad hevalM0 hevalPt hboSz
    (by rw [hpR]) coreKeys.ext.rdFin coreKeys.ext.td k0 kRest coreKeys.kFin coreKeys.kTerm
    he1Db he1Root he1Cl he1Wt hq0 ho0 hfq0
  obtain ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩ := hPeel0 hR1Entry
  -- (4) 2-Stage ZOOK Peeling → `ExistsValidWhirOpeningZk`!
  have hShiftWord : ∀ x,
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho) c x =
      dbRound0WordGen ctx D r1 x := fun x => by
    unfold dbRound0WordGen zkShiftCols; rw [hmode]; dsimp only [r1, uCols, uMask]
    exact zkShift_sum_eq (fun c => dbExtractZkCols D ctx.p root0 c x)
      (dbExtractZkMaskCol D ctx.p root0 x)
      (GoldilocksExt5.toModel batchGamma) (GoldilocksExt5.toModel zookRho)
  have hShiftTarg :
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c =
      r1.batchedClaimGen ctx := by
    unfold R1State.batchedClaimGen zkShiftTargets; dsimp only [r1, mtM]
    rw [zkShift_sum_eq ctx.targets (GoldilocksExt5.toModel maskTarget)
      (GoldilocksExt5.toModel batchGamma) (GoldilocksExt5.toModel zookRho)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => mul_comm _ _) (mul_comm _ _)
  have hexV' : ∃ v' : Fin 20 → Fp5Model[X],
      (∀ c, (v' c).degree < (ctx.rcAt 0).cert.d) ∧
      ∀ c, ∀ x ∈ B₀, zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho) c x = (v' c).eval x := by
    by_contra hno
    exact hNoGamMca ⟨P₀, hP₀Deg, B₀, hB₀Sub, hB₀Card,
      fun x hx => (hShiftWord x).trans (hB₀Ag x hx), hno⟩
  obtain ⟨v', hv'Deg, hv'Ag⟩ := hexV'
  have hv'L : v' ∈ tupleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
      (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) := by
    rw [mem_tupleJohnsonList]
    refine ⟨hv'Deg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun c => hv'Ag c x hx⟩)⟩
  have hP₀EqSum : P₀ = ∑ c : Fin 20,
      Polynomial.C ((GoldilocksExt5.toModel batchGamma) ^ c.val) * v' c := by
    refine poly_eq_of_agree_on_finset hP₀Deg ?_ ((d0_le_thrLo_gen hctx).trans hB₀Card) ?_
    · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro c _; exact degree_C_mul_lt (hv'Deg c)
    · intro x hx
      rw [← hB₀Ag x hx, ← hShiftWord x, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [hv'Ag c x hx]
  have hSumMle1 : ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        Multilinear.mleEval (polyTable ctx.m0 (v' c)) ctx.evalPt =
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun c : Fin 20 => (GoldilocksExt5.toModel batchGamma) ^ c.val) v') ctx.evalPt
    rw [← hP₀EqSum] at hlin; rw [← hlin, ← hBatchedEq, hShiftTarg]
  have hv'Eval : ∀ c : Fin 20,
      Multilinear.mleEval (polyTable ctx.m0 (v' c)) ctx.evalPt =
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c := fun c => by
    by_contra hne; exact hNoGamCl ⟨v', hv'L, ⟨c, hne⟩, hSumMle1⟩
  have hRhoWord : ∀ x ∈ B₀,
      ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * ![uCols 0, uMask] k x =
        (v' 0).eval x := fun x hx => by
    rw [Fin.sum_univ_two]
    have h0 := hv'Ag 0 x hx; unfold zkShiftCols at h0
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte] at h0 ⊢
    exact h0
  have hexU : ∃ u : Fin 2 → Fp5Model[X],
      (∀ k, (u k).degree < (ctx.rcAt 0).cert.d) ∧
      ∀ k, ∀ x ∈ B₀, ![uCols 0, uMask] k x = (u k).eval x := by
    by_contra hno; exact hNoRhoMca ⟨v' 0, hv'Deg 0, B₀, hB₀Sub, hB₀Card, hRhoWord, hno⟩
  obtain ⟨u, huDeg, huAg⟩ := hexU
  have huL : u ∈ tupleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask] := by
    rw [mem_tupleJohnsonList]
    refine ⟨huDeg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun k => huAg k x hx⟩)⟩
  have hv'0EqSum : v' 0 = ∑ k : Fin 2,
      Polynomial.C ((GoldilocksExt5.toModel zookRho) ^ k.val) * u k := by
    refine poly_eq_of_agree_on_finset (hv'Deg 0) ?_ ((d0_le_thrLo_gen hctx).trans hB₀Card) ?_
    · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro k _; exact degree_C_mul_lt (huDeg k)
    · intro x hx
      rw [← hRhoWord x hx, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [huAg k x hx]
  have hSumMle2 : ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val *
        Multilinear.mleEval (polyTable ctx.m0 (u k)) ctx.evalPt =
      ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * ![ctx.targets 0, mtM] k := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun k : Fin 2 => (GoldilocksExt5.toModel zookRho) ^ k.val) u) ctx.evalPt
    rw [← hv'0EqSum] at hlin; rw [← hlin, hv'Eval 0, Fin.sum_univ_two]
    unfold zkShiftTargets
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
  have hu0Eval : Multilinear.mleEval (polyTable ctx.m0 (u 0)) ctx.evalPt = ctx.targets 0 := by
    by_contra hne; exact hNoRhoCl ⟨u, huL, ⟨0, hne⟩, hSumMle2⟩
  let v : Fin 20 → Fp5Model[X] := fun c => if c.val = 0 then u 0 else v' c
  have hvDeg : ∀ c : Fin 20, (v c).degree < (ctx.rcAt 0).cert.d := fun c => by
    dsimp only [v]; split_ifs; exact huDeg 0; exact hv'Deg c
  have hvAg : ∀ c : Fin 20, ∀ x ∈ B₀, dbExtractZkCols D ctx.p root0 c x = (v c).eval x := fun c x hx => by
    dsimp only [v]
    by_cases hc0 : c.val = 0
    · rw [ite_eq_left hc0]; have hc : c = 0 := Fin.ext hc0; rw [hc]; exact huAg 0 x hx
    · rw [ite_eq_right hc0]; have h := hv'Ag c x hx; unfold zkShiftCols at h; rw [ite_eq_right hc0] at h; exact h
  have hvEval : ∀ c : Fin 20,
      Multilinear.mleEval (polyTable ctx.m0 (v c)) ctx.evalPt = ctx.targets c := fun c => by
    dsimp only [v]
    by_cases hc0 : c.val = 0
    · have hc : c = 0 := Fin.ext hc0; rw [ite_eq_left hc0, hc]; exact hu0Eval
    · rw [ite_eq_right hc0]; have h := hv'Eval c; unfold zkShiftTargets at h; rw [ite_eq_right hc0] at h; exact h
  apply hNoOpen
  refine ⟨v, hvDeg, ⟨B₀, by rw [hlogD0, hlogL0]; exact hB₀Sub, hB₀Card, hvAg⟩, fun c => ?_⟩
  have hc := hvEval c
  unfold WhirQromGenCtx.evalPt WhirQromGenCtx.targets arrayToFinExt5 at hc
  simp only [hmode] at hc
  rw [← hc]
  exact mleEval_polyTable_cast_zk hm0Eq (v c) ctx.evalPointArr

/-! ### Generalized 128-bit PQ QROM-Q1 Soundness (`2 ≤ R ≤ 6`, covering locked `R ∈ {4, 5, 6}`) -/

private theorem mul_62_64_le_sq {Q Nv : ℕ} :
    (62 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 ≤
      ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  rw [Nat.cast_add]
  have hsq : (0 : ℝ) ≤ ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 := sq_nonneg _
  generalize (2 : ℝ) ^ 128 = T at hsq ⊢
  linarith

private theorem mul_62_64_lt_one {k N : ℕ} (hN : N ≤ 2 ^ k) :
    (62 / 64 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 < (1 : ℝ) := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hNr : (N : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hN
  have hratio : (N : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one hkpos).mpr hNr
  have hsq : ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 ≤ 1 := by
    calc ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hkpos.le) hratio 2
      _ = 1 := one_pow 2
  linarith

set_option maxRecDepth 2000 in
/-- Generic 128-bit PQ QROM-Q1 soundness theorem for ANY `2 ≤ R ≤ 6` transparent context
(covering all locked `R ∈ {4, 5, 6}` presets). -/
theorem qrom_soundness_whir_gen_transparent_128 {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .transparent)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen ctx
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 ∧
    measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have h1 := runVerifierInQromGen_measProb_le hctx proofOf hAdvU hψ0 hNv hN _
    (fun s D hAll hf => whirForgeTransparentGen_implies_bad_of_allQueries hctx hmode
      (fun s' => proofOf (verSavedAdv s')) s D hAll hf)
  exact ⟨h1.trans mul_62_64_le_sq, lt_of_le_of_lt h1 (mul_62_64_lt_one (k := 128) hN)⟩

set_option maxRecDepth 2000 in
/-- Generic 128-bit PQ QROM-Q1 decay corollary for ANY `2 ≤ R ≤ 6` transparent context:
whenever `Q + Nv ≤ 2 ^ (128 - s)` (for example `s = 50`, `Q + Nv ≤ 2 ^ 78`), the forgery
probability decays quadratically to `≤ 1 / 2 ^ (2 * s)` (`≤ 2 ^ (-100)` at `s = 50`). -/
theorem qrom_soundness_whir_gen_transparent_128_decay {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .transparent)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen ctx
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))] :
    measProb
      (WhirForgeTransparentGen ctx
        (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
        1 / (2 : ℝ) ^ (2 * s) := by
  have hN128 : Q + Nv ≤ 2 ^ 128 := hN.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 := (qrom_soundness_whir_gen_transparent_128 hctx hmode hAdvU hψ0 hNv hN128 proofOf).1
  rw [← Nat.cast_add] at h1
  exact h1.trans (whir_qrom_128_decay hs hN)

set_option maxRecDepth 2000 in
/-- Generic 128-bit PQ QROM-Q1 soundness theorem for ANY `2 ≤ R ≤ 6` ZK context
(covering all locked `R ∈ {4, 5, 6}` presets). -/
theorem qrom_soundness_whir_gen_zk_128 {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkGen ctx
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeZkGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have h1 := runVerifierInQromGen_measProb_le hctx proofOf hAdvU hψ0 hNv hN _
    (fun s D hAll hf => whirForgeZkGen_implies_bad_of_allQueries hctx hmode
      (fun s' => proofOf (verSavedAdv s')) s D hAll hf)
  exact ⟨h1.trans mul_62_64_le_sq, lt_of_le_of_lt h1 (mul_62_64_lt_one (k := 128) hN)⟩

set_option maxRecDepth 2000 in
/-- Generic 128-bit PQ QROM-Q1 decay corollary for ANY `2 ≤ R ≤ 6` ZK context:
whenever `Q + Nv ≤ 2 ^ (128 - s)` (for example `s = 50`, `Q + Nv ≤ 2 ^ 78`), the forgery
probability decays quadratically to `≤ 1 / 2 ^ (2 * s)` (`≤ 2 ^ (-100)` at `s = 50`). -/
theorem qrom_soundness_whir_gen_zk_128_decay {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkGen ctx
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))] :
    measProb
      (WhirForgeZkGen ctx
        (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
        1 / (2 : ℝ) ^ (2 * s) := by
  have hN128 : Q + Nv ≤ 2 ^ 128 := hN.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 := (qrom_soundness_whir_gen_zk_128 hctx hmode hAdvU hψ0 hNv hN128 proofOf).1
  rw [← Nat.cast_add] at h1
  exact h1.trans (whir_qrom_128_decay hs hN)

/-! ## 9. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Qrom.whirOracleOfDb_queries_hit_db' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirOracleOfDb_queries_hit_db

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_transparent_128

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_zk_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_zk_128

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_cdhz25_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_cdhz25_transparent_128

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_cdhz25_zk_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_cdhz25_zk_128

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_transparent_128

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_zk_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_zk_128

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_transparent_128_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_transparent_128_decay

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_zk_128_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_zk_128_decay

/-! ## 10. QROM-128 Soundness for `verifyWhirZkWithWeightWith` (`F9 05`) -/

/-- **Valid Committed ZK Opening with `ExtraMaskOpening` (`verifyWhirZkWithWeightWith`, `F9 05`):**
Definitionally identical (`rfl`) to `Exec.TraceExtract.ExistsValidWhirZkWithWeightOpening`
(`BaseFieldExtract.lean:322-339`):
there exist `20` degree-`< rc0.cert.d` MSB-extended witness polynomials `v_0..v_19` AND a
degree-`< rc0.cert.d` `GoldilocksExt5` masking polynomial `gMask` agreeing with the committed
Round-0 Merkle tree `(dbExtractZkCols, dbExtractZkMaskCol)` on `B ⊆ D₀` (`|B| ≥ rc0.cert.thrLo`),
such that:
1. Every witness column `v_c` evaluates at `(evalPoint, em.msbCoord)` to `targetsExt[c]`,
2. Every witness column's MSB half matches `em.rDots[c]` against `em.msbWeights`, AND
3. `gMask`'s MSB half `g(off) := gMask.coeff (2^m + off)` matches `em.maskEval` against `em.msbWeights`! -/
def ExistsValidWhirOpeningZkWithWeight (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (evalPoint targetsExt : Array GoldilocksExt5) (em : ExtraMaskOpening)
    (root0 : Digest64) : Prop :=
  ∃ (v : Fin 20 → Fp5Model[X]) (gMask : Fp5Model[X]),
    (∀ c : Fin 20, (v c).degree < rc0.cert.d) ∧
    gMask.degree < rc0.cert.d ∧
    (∃ B ⊆ cosetDom0 (p.zkExtParams.roundDomain 0) (p.zkExtParams.roundLeaves 0),
      rc0.cert.thrLo ≤ B.card ∧
      (∀ c : Fin 20, ∀ x ∈ B, dbExtractZkCols D p root0 c x = (v c).eval x) ∧
      (∀ x ∈ B, dbExtractZkMaskCol D p root0 x = gMask.eval x)) ∧
    (∀ c : Fin 20,
      Multilinear.mleEval (polyTable (p.logNumRows + 1) (v c))
        (arrayToFinExt5 (p.logNumRows + 1) (evalPoint.push em.msbCoord)) =
      GoldilocksExt5.toModel targetsExt[c.val]!) ∧
    (∀ c : Fin 20,
      Exec.Hop4AirSound.maskInner em.msbWeights (fun off => (v c).coeff (2 ^ p.logNumRows + off)) =
      GoldilocksExt5.toModel em.rDots[c.val]!) ∧
    Exec.Hop4AirSound.maskInner em.msbWeights (fun off => gMask.coeff (2 ^ p.logNumRows + off)) =
      GoldilocksExt5.toModel em.maskEval

/-- **Direct ZK Forgery Event with `ExtraMaskOpening` (`WhirForgeZkWithWeightGen`, `F9 05`):**
executable `verifyWhirZkWithWeightWith (whirOracleOfDbFor ctx.numRounds s.2) ... (some em)`
accepts and returns `(root0, maskTarget)`, yet NO valid committed ZK-with-weight opening
`ExistsValidWhirOpeningZkWithWeight` exists in `s.2` for `(evalPointArr, targetsArr, em, root0)`! -/
def WhirForgeZkWithWeightGen {A : Type*} (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (proofOf : A → ByteArray) (s : COState A WhirQromX WhirQromY) : Prop :=
  ∃ (root0 : Digest64) (maskTarget : GoldilocksExt5),
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (whirOracleOfDbFor ctx.numRounds s.2) ctx.p
      ctx.evalPointArr ctx.targetsArr (some em) (proofOf s.1) = some (root0, maskTarget) ∧
    ¬ ExistsValidWhirOpeningZkWithWeight s.2 ctx.p (ctx.rcAt 0) ctx.evalPointArr ctx.targetsArr
      em root0

private theorem xofScanFiveExt5_unpack {ws : Fin 192 → UInt64} {p5 : ℕ}
    {ρ γ β o0 o1 : GoldilocksExt5}
    (h : xofScanFiveExt5 ws 0 = some (p5, ρ, γ, β, o0, o1)) :
    ∃ p1 p2 p3 p4,
      xofScanExt5 ws 0 = some (p1, ρ) ∧
      xofScanExt5 ws p1 = some (p2, γ) ∧
      xofScanExt5 ws p2 = some (p3, β) ∧
      xofScanExt5 ws p3 = some (p4, o0) ∧
      xofScanExt5 ws p4 = some (p5, o1) := by
  unfold xofScanFiveExt5 at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨p1, r1⟩, h1, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨p2, r2⟩, h2, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨p3, r3⟩, h3, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨p4, r4⟩, h4, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨p5', r5⟩, h5, h⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨p1, p2, p3, p4, h1, h2, h3, h4, h5⟩

/-- **Stage 0 (`whirRound0GenWithWeight_forward_and_peel`, `F9 05`):**
Aligns Setup `r = 2` (`combRand`) and Round `0` (`r = 3..8`) inside `D` for ANY `R ∈ {2..6}`,
returning `dbRoundEntryGenWithWeight ctx em 1 D (k0.yAbsPow 0) = some e1` and the backward peel
to `(P₀, B₀)` matching `r1.batchedClaimGen ctx em = mleEval P₀ extPt + β * maskInner (hiCoeffs P₀)`. -/
private theorem whirRound0GenWithWeight_forward_and_peel
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {em : ExtraMaskOpening}
    (hmsbSz : em.msbWeights.size ≤ 2 ^ (ctx.m0 - 1))
    {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGenWithWeight ctx em D)
    {st1 : Digest64} {r1 : R1WeightState} (hr1Db : dbR1WeightOfStGen D st1 = some r1)
    {ch1 chAfterOod0 chCore : V7Challenger} {cOod0 cCore : TwoCursor}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} {combRand claim0 : GoldilocksExt5}
    {yO00 yO01 y2 : WhirQromY}
    (hm1 : ChMeta ch1 1 st1 ByteArray.empty)
    (hoods0 : readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cOod0 ch1 2 =
      some (cCore, chAfterOod0, baseOods))
    (hbo0 : (baseOods[0]!).1 = r1.ood0Pt0) (hbo1 : (baseOods[1]!).1 = r1.ood0Pt1)
    (hcomb : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) chAfterOod0 =
      some (chCore, combRand))
    (hDO00 : D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO00)
    (hDO01 : D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO01)
    (hD2 : D (absorb2Key 2 st1 (yO00 0) (yO01 0)) = some y2)
    (hclaim0 : GoldilocksExt5.toModel claim0 =
      r1.batchedClaimGen ctx em +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2)
    {root0 : Digest64} {batchGamma zookRho : GoldilocksExt5} {foldStartOut : ℕ}
    (rd0 : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct 0 cCore chCore claim0 root0
      batchGamma (some zookRho) (ctx.rcAt 0).numQueries foldStartOut)
    (k0 : InterRoundKeysInDbGen ctx.numRounds D ctx.pAct 0 2 cCore chCore claim0 root0
      batchGamma (some zookRho) (ctx.rcAt 0).numQueries foldStartOut rd0)
    (hfqAlign : ∀ (i : Fin rd0.queries.size),
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩
      let w₀ := dbRound0WeightWordGen ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) :
    ∃ (e1 : RoundEntryState ctx.m1) (qPts0 : Fin (ctx.rcAt 0).numQueries → Fp5Model),
      dbRoundEntryGenWithWeight ctx em 1 D (k0.yAbsPow 0) = some e1 ∧
      e1.root = rd0.nextRoot ∧
      e1.claim = GoldilocksExt5.toModel rd0.claimOut ∧
      e1.wt = whirWeightShift
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
          (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[1]!)
            (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[0]!)
              (whirWeight0WithMask (ctx.evalPtWithMsb3 (by have := hctx.numRoundsGe2; omega) em.msbCoord)
                em.msbWeights (GoldilocksExt5.toModel r1.betaMask)
                (GoldilocksExt5.toModel combRand)
                (GoldilocksExt5.toModel (baseOods[0]!).1)
                (GoldilocksExt5.toModel (baseOods[1]!).1)))))
        (GoldilocksExt5.toModel rd0.shiftRand)
        (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)
        (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) qPts0 ∧
      (∀ j : Fin (ctx.rcAt 0).numQueries,
        qPts0 j = GoldilocksExt5.toModel (rd0.foldedQueries[j.val]!).1) ∧
      rd0.nextOod.size = 2 ∧
      rd0.foldedQueries.size = (ctx.rcAt 0).numQueries ∧
      ((∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) e1.root,
          e1.claim = whirClaimSum e1.wt (polyTable ctx.m1 P₁)) →
        ∃ (P₀ : Fp5Model[X]) (B₀ : Finset Fp5Model),
          P₀.degree < (ctx.rcAt 0).cert.d ∧
          B₀ ⊆ cosetDom0 ctx.logDom0 ctx.logLeaves0 ∧
          (ctx.rcAt 0).cert.thrLo ≤ B₀.card ∧
          (∀ x ∈ B₀, dbRound0WeightWordGen ctx D r1 x = P₀.eval x) ∧
          r1.batchedClaimGen ctx em =
            Multilinear.mleEval (polyTable ctx.m0 P₀) (ctx.evalPtWithMsb em.msbCoord) +
            GoldilocksExt5.toModel r1.betaMask *
              Exec.Hop4AirSound.maskInner em.msbWeights
                (fun off => P₀.coeff (2 ^ (ctx.m0 - 1) + off))) := by
  have hRge2 := hctx.numRoundsGe2
  have hm1Ge : 1 ≤ ctx.numRounds := by omega
  have h0Lt : 0 < ctx.numRounds := by omega
  have h1Lt : 1 < ctx.numRounds := by omega
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGenWithWeight ctx em D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDbFor ctx.numRounds D
  have hood2Act : ctx.pAct.oodSamples = 2 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.ood2
  -- === Round 2: baseOods observations + combRand ===
  obtain ⟨hboSz, chs0_1, _, chs0_2, h010, h020, h02L, _, _, h01st, h02st⟩ :=
    readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  have hm1_1 : ChMeta (chs0_1 1) 1 st1 ByteArray.empty := by
    have hfl : chFlushWith H (chs0_1 0) = chs0_1 0 := by rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
    have hst := h01st 0
    change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hst
    exact sampleChallengeExt5With_meta (by rw [hfl, h010]; exact hm1) hst
  have hm1_2 : ChMeta (chs0_2 0) 1 st1 ByteArray.empty := by
    rw [h020]
    have hfl : chFlushWith H (chs0_1 1) = chs0_1 1 := by unfold chFlushWith; simp [hm1_1.2.2.2.2]
    have hst := h01st 1
    change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hst
    exact sampleChallengeExt5With_meta (by rw [hfl]; exact hm1_1) hst
  have hdO00 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[0]!).2) = yO00 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDO00
  have hdO01 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[1]!).2) = yO01 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDO01
  have hm_ood0_1 : ChMeta (chs0_2 1) 1 st1 (digest64Bytes (yO00 0)) := by
    have hst0 := (h02st 0).2
    change chs0_2 1 = observeTaggedWith H (chs0_2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[0]'(by omega)).2) at hst0
    rw [← hbo0E] at hst0; rw [hst0]; unfold observeTaggedWith; rw [hdO00]
    exact observeDigest64_meta_empty hm1_2 (yO00 0)
  have hm_ood0_2 : ChMeta chAfterOod0 1 st1 (digest64PairBytes (yO00 0) (yO01 0)) := by
    have hst1 := (h02st 1).2
    change chs0_2 (Fin.last 2) = observeTaggedWith H (chs0_2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[1]'(by omega)).2) at hst1
    rw [← hbo1E] at hst1; rw [← h02L, hst1]; unfold observeTaggedWith; rw [hdO01]
    exact observeDigest64_meta_one hm_ood0_1 (yO01 0)
  obtain ⟨hmFl2, hal2⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_ood0_2
    (by rw [digest64PairBytes_size]; decide)
    (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64Pair_size_le 2 st1 _ _) hD2
  have hm2 : ChMeta chCore 2 (y2 0) ByteArray.empty := sampleChallengeExt5With_meta hmFl2 hcomb
  have hPreO00 := dbPreimageExt5_of_noCol hNoCol hDO00
  have hPreO01 := dbPreimageExt5_of_noCol hNoCol hDO01
  have hNoR2 : ¬ whirR2WeightBadAtGen ctx em D st1 (digest64PairBytes (yO00 0) (yO01 0)) y2 := fun hbad =>
    hNoKey _ y2 hD2 (Or.inl ⟨_, 2, st1, digest64PairBytes (yO00 0) (yO01 0), rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inl ⟨rfl, hbad⟩)⟩)
  have hNoHit2 : ¬ xofHit1 (xofWords fun i : Fin 24 => y2 i.succ)
      (combRandBadWithMask (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
          (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WeightWordGen ctx D r1))
        (ctx.evalPtWithMsb em.msbCoord) em.msbWeights
        (GoldilocksExt5.toModel r1.betaMask) (r1.batchedClaimGen ctx em)
        (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel (baseOods[0]!).2)
        (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel (baseOods[1]!).2)) := fun hh =>
    hNoR2 ⟨yO00 0, yO01 0, r1, (baseOods[0]!).2, (baseOods[1]!).2,
      decodeDigest64Pair_eq _ _, hr1Db, hPreO00, hPreO01, hh⟩
  obtain ⟨p2, x2, hsc2, hNoCombBad'⟩ := xofHit1_not_elim hNoHit2
  have hcombEq := (sampleChallengeExt5With_eq_of_aligned_some hal2 hsc2 hcomb).1
  have hNoCombBad : ¬ combRandBadWithMask
      (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WeightWordGen ctx D r1))
      (ctx.evalPtWithMsb em.msbCoord) em.msbWeights
      (GoldilocksExt5.toModel r1.betaMask) (r1.batchedClaimGen ctx em)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel (baseOods[0]!).2)
      (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel (baseOods[1]!).2)
      (GoldilocksExt5.toModel combRand) := by rw [hcombEq]; exact hNoCombBad'
  let r2 : R2WeightState := ⟨r1, (baseOods[0]!).2, (baseOods[1]!).2, combRand⟩
  have hr2Db : dbR2WeightOfStGen D (y2 0) = some r2 :=
    dbR2WeightOfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hD2) hr1Db hPreO00 hPreO01 (hcombEq ▸ hsc2)
  have hr2Cl : r2.claim0Gen ctx em = GoldilocksExt5.toModel claim0 := by
    unfold R2WeightState.claim0Gen; dsimp only [r2]; rw [hclaim0]
  -- === Rounds 3, 4, 5: 3 sumcheck steps ===
  obtain ⟨_, hchSc0, hchScL, hsig0, hsigL⟩ := k0.hSc0
  obtain ⟨_, _, _, hsc0_s, hsc0_e⟩ := k0.hScStep 0
  obtain ⟨_, _, _, hsc1_s, hsc1_e⟩ := k0.hScStep 1
  obtain ⟨_, _, _, hsc2_s, hsc2_e⟩ := k0.hScStep 2
  change sampleChallengeExt5With H
    (observeTaggedWith H (k0.chsSc 0) .whirSumcheck (encodeSumcheckRound (k0.c0s 0) (k0.c2s 0))) =
    some (k0.chsSc 1, rd0.roundAlphas[0]!) at hsc0_s
  change k0.sigmasSc 1 = sumcheckEvalDeg2 (k0.c0s 0)
    (sumcheckRecoverC1 (k0.sigmasSc 0) (k0.c0s 0) (k0.c2s 0)) (k0.c2s 0) rd0.roundAlphas[0]! at hsc0_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (k0.chsSc 1) .whirSumcheck (encodeSumcheckRound (k0.c0s 1) (k0.c2s 1))) =
    some (k0.chsSc 2, rd0.roundAlphas[1]!) at hsc1_s
  change k0.sigmasSc 2 = sumcheckEvalDeg2 (k0.c0s 1)
    (sumcheckRecoverC1 (k0.sigmasSc 1) (k0.c0s 1) (k0.c2s 1)) (k0.c2s 1) rd0.roundAlphas[1]! at hsc1_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (k0.chsSc 2) .whirSumcheck (encodeSumcheckRound (k0.c0s 2) (k0.c2s 2))) =
    some (k0.chsSc (Fin.last 3), rd0.roundAlphas[2]!) at hsc2_s
  change k0.sigmasSc (Fin.last 3) = sumcheckEvalDeg2 (k0.c0s 2)
    (sumcheckRecoverC1 (k0.sigmasSc 2) (k0.c0s 2) (k0.c2s 2)) (k0.c2s 2) rd0.roundAlphas[2]! at hsc2_e
  rw [hchSc0] at hsc0_s; rw [hsig0] at hsc0_e
  let w₀ := dbRound0WeightWordGen ctx D r1
  let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
    (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
  let wt0 := whirWeight0WithMask (ctx.evalPtWithMsb3 hm1Ge em.msbCoord) em.msbWeights
    (GoldilocksExt5.toModel r1.betaMask) (GoldilocksExt5.toModel combRand)
    (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1)
  -- Round 3
  obtain ⟨yS0, y3, hDS0, hDA3, hm3⟩ := k0.hScDb 0
  change D (absorb1Key 3 (k0.chsSc 0).state (yS0 0)) = some y3 at hDA3
  change ChMeta (k0.chsSc 1) 3 (y3 0) ByteArray.empty at hm3
  rw [hchSc0, hm2.2.2.2.1] at hDA3
  have hdS0 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k0.c0s 0) (k0.c2s 0)) = yS0 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS0
  have hPreS0 := dbPreimageSc_of_noCol hNoCol hDS0
  have hm_sc0 : ChMeta (observeTaggedWith H chCore .whirSumcheck (encodeSumcheckRound (k0.c0s 0) (k0.c2s 0)))
      2 (y2 0) (digest64Bytes (yS0 0)) := by
    unfold observeTaggedWith; rw [hdS0]; exact observeDigest64_meta_empty hm2 (yS0 0)
  obtain ⟨_, hal3⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc0
    (by rw [digest64Bytes_size]; decide)
    (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64_size_le 3 _ _) hDA3
  have hNoR3 : ¬ whirR3WeightBadAtGen ctx em D (y2 0) (digest64Bytes (yS0 0)) y3 := fun hb =>
    hNoKey _ y3 hDA3 (Or.inl ⟨_, 3, y2 0, digest64Bytes (yS0 0), rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))⟩)
  have hNoHit3 : ¬ xofHit1 (xofWords fun i : Fin 24 => y3 i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 2) (((ctx.rcAt 0).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)) α0M ∨
      scStepBad (m := ctx.m1 + 2) L₀ (fun P => polyTable (ctx.m1 + 3) P) wt0
        (r2.claim0Gen ctx em) (GoldilocksExt5.toModel (k0.c0s 0)) (GoldilocksExt5.toModel (k0.c2s 0)) α0M :=
    fun hh => hNoR3 ⟨hm1Ge, yS0 0, r2, k0.c0s 0, k0.c2s 0, decodeDigest64_digest64Bytes _, hr2Db, hPreS0, hh⟩
  obtain ⟨p3, x3, hsc3, hNoBad3'⟩ := xofHit1_not_elim hNoHit3
  have hα0Eq := (sampleChallengeExt5With_eq_of_aligned_some hal3 hsc3 hsc0_s).1
  have hNoBad3 : ¬ (lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 2) (((ctx.rcAt 0).cert.thrLo + 1) / 2)
        (evenWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel rd0.roundAlphas[0]!) ∨
      scStepBad (m := ctx.m1 + 2) L₀ (fun P => polyTable (ctx.m1 + 3) P) wt0
        (r2.claim0Gen ctx em) (GoldilocksExt5.toModel (k0.c0s 0)) (GoldilocksExt5.toModel (k0.c2s 0))
        (GoldilocksExt5.toModel rd0.roundAlphas[0]!)) := by
    have : ((ctx.rcAt 0).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1 = ((ctx.rcAt 0).cert.thrLo + 1) / 2 := by omega
    rw [← this, hα0Eq]; exact hNoBad3'
  let r3 : R3WeightState := ⟨r2, k0.c0s 0, k0.c2s 0, rd0.roundAlphas[0]!⟩
  have hr3Db : dbR3WeightOfStGen D (y3 0) = some r3 :=
    dbR3WeightOfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hDA3) hr2Db hPreS0 (hα0Eq ▸ hsc3)
  have hr3Cl : r3.claim1Gen ctx em = GoldilocksExt5.toModel (k0.sigmasSc 1) := by
    unfold R3WeightState.claim1Gen; dsimp only [r3]; rw [hr2Cl, hsc0_e, sumcheckEvalDeg2_refines]
  -- Round 4
  obtain ⟨yS1, y4, hDS1, hDA4, hm4⟩ := k0.hScDb 1
  change D (absorb1Key 4 (k0.chsSc 1).state (yS1 0)) = some y4 at hDA4
  change ChMeta (k0.chsSc 2) 4 (y4 0) ByteArray.empty at hm4
  rw [hm3.2.2.2.1] at hDA4
  have hdS1 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k0.c0s 1) (k0.c2s 1)) = yS1 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS1
  have hPreS1 := dbPreimageSc_of_noCol hNoCol hDS1
  have hm_sc1 : ChMeta (observeTaggedWith H (k0.chsSc 1) .whirSumcheck (encodeSumcheckRound (k0.c0s 1) (k0.c2s 1)))
      3 (y3 0) (digest64Bytes (yS1 0)) := by
    unfold observeTaggedWith; rw [hdS1]; exact observeDigest64_meta_empty hm3 (yS1 0)
  obtain ⟨_, hal4⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc1
    (by rw [digest64Bytes_size]; decide)
    (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64_size_le 4 _ _) hDA4
  have hNoR4 : ¬ whirR4WeightBadAtGen ctx em D (y3 0) (digest64Bytes (yS1 0)) y4 := fun hb =>
    hNoKey _ y4 hDA4 (Or.inl ⟨_, 4, y3 0, digest64Bytes (yS1 0), rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))⟩)
  let α0M := GoldilocksExt5.toModel rd0.roundAlphas[0]!
  let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
  let wt1 := foldFirst α0M wt0
  have hNoHit4 : ¬ xofHit1 (xofWords fun i : Fin 24 => y4 i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 4) (((ctx.rcAt 0).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)) α1M ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1Gen ctx em) (GoldilocksExt5.toModel (k0.c0s 1)) (GoldilocksExt5.toModel (k0.c2s 1)) α1M :=
    fun hh => hNoR4 ⟨hm1Ge, yS1 0, r3, k0.c0s 1, k0.c2s 1, decodeDigest64_digest64Bytes _, hr3Db, hPreS1, hh⟩
  obtain ⟨p4, x4, hsc4, hNoBad4'⟩ := xofHit1_not_elim hNoHit4
  have hα1Eq := (sampleChallengeExt5With_eq_of_aligned_some hal4 hsc4 hsc1_s).1
  have hNoBad4 : ¬ (lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 4) (((ctx.rcAt 0).cert.thrLo + 3) / 4)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel rd0.roundAlphas[1]!) ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1Gen ctx em) (GoldilocksExt5.toModel (k0.c0s 1)) (GoldilocksExt5.toModel (k0.c2s 1))
        (GoldilocksExt5.toModel rd0.roundAlphas[1]!)) := by
    have : ((ctx.rcAt 0).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2 = ((ctx.rcAt 0).cert.thrLo + 3) / 4 := by omega
    rw [← this, hα1Eq]; exact hNoBad4'
  let r4 : R4WeightState := ⟨r3, k0.c0s 1, k0.c2s 1, rd0.roundAlphas[1]!⟩
  have hr4Db : dbR4WeightOfStGen D (y4 0) = some r4 :=
    dbR4WeightOfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hDA4) hr3Db hPreS1 (hα1Eq ▸ hsc4)
  have hr4Cl : r4.claim2Gen ctx em = GoldilocksExt5.toModel (k0.sigmasSc 2) := by
    unfold R4WeightState.claim2Gen; dsimp only [r4]; rw [hr3Cl, hsc1_e, sumcheckEvalDeg2_refines]
  -- Round 5
  obtain ⟨yS2, y5, hDS2, hDA5, hm5'⟩ := k0.hScDb 2
  change D (absorb1Key 5 (k0.chsSc 2).state (yS2 0)) = some y5 at hDA5
  change ChMeta (k0.chsSc (Fin.last 3)) 5 (y5 0) ByteArray.empty at hm5'
  rw [hm4.2.2.2.1] at hDA5
  have hm5 : ChMeta rd0.t1 5 (y5 0) ByteArray.empty := by rwa [← hchScL]
  have hdS2 : H.hashBytes .whirSumcheck (encodeSumcheckRound (k0.c0s 2) (k0.c2s 2)) = yS2 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS2
  have hPreS2 := dbPreimageSc_of_noCol hNoCol hDS2
  have hm_sc2 : ChMeta (observeTaggedWith H (k0.chsSc 2) .whirSumcheck (encodeSumcheckRound (k0.c0s 2) (k0.c2s 2)))
      4 (y4 0) (digest64Bytes (yS2 0)) := by
    unfold observeTaggedWith; rw [hdS2]; exact observeDigest64_meta_empty hm4 (yS2 0)
  obtain ⟨_, hal5⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc2
    (by rw [digest64Bytes_size]; decide)
    (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64_size_le 5 _ _) hDA5
  have hNoR5 : ¬ whirR5WeightBadAtGen ctx em D (y4 0) (digest64Bytes (yS2 0)) y5 := fun hb =>
    hNoKey _ y5 hDA5 (Or.inl ⟨_, 5, y4 0, digest64Bytes (yS2 0), rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))⟩)
  let α1M := GoldilocksExt5.toModel rd0.roundAlphas[1]!
  let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
  let wt2 := foldFirst α1M wt1
  have hNoHit5 : ¬ xofHit1 (xofWords fun i : Fin 24 => y5 i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 8) (((ctx.rcAt 0).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)) α2M ∨
      scStepBad (m := ctx.m1) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2Gen ctx em) (GoldilocksExt5.toModel (k0.c0s 2)) (GoldilocksExt5.toModel (k0.c2s 2)) α2M :=
    fun hh => hNoR5 ⟨hm1Ge, yS2 0, r4, k0.c0s 2, k0.c2s 2, decodeDigest64_digest64Bytes _, hr4Db, hPreS2, hh⟩
  obtain ⟨p5, x5, hsc5, hNoBad5'⟩ := xofHit1_not_elim hNoHit5
  have hα2Eq := (sampleChallengeExt5With_eq_of_aligned_some hal5 hsc5 hsc2_s).1
  have hNoBad5 : ¬ (lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 8) (((ctx.rcAt 0).cert.thrLo + 7) / 8)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel rd0.roundAlphas[2]!) ∨
      scStepBad (m := ctx.m1) L₀
        (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2Gen ctx em) (GoldilocksExt5.toModel (k0.c0s 2)) (GoldilocksExt5.toModel (k0.c2s 2))
        (GoldilocksExt5.toModel rd0.roundAlphas[2]!)) := by
    have : ((ctx.rcAt 0).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3 = ((ctx.rcAt 0).cert.thrLo + 7) / 8 := by omega
    rw [← this, hα2Eq]; exact hNoBad5'
  let r5 : R5WeightState := ⟨r4, k0.c0s 2, k0.c2s 2, rd0.roundAlphas[2]!⟩
  have hr5Db : dbR5WeightOfStGen D (y5 0) = some r5 :=
    dbR5WeightOfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hDA5) hr4Db hPreS2 (hα2Eq ▸ hsc5)
  have hr5Cl : r5.claim3Gen ctx em = GoldilocksExt5.toModel rd0.claim1 := by
    unfold R5WeightState.claim3Gen; dsimp only [r5]
    rw [hr4Cl, ← hsigL, hsc2_e, sumcheckEvalDeg2_refines]
  -- === Round 6: nextRoot + nextOod pts ===
  have hoods1 : readOodSamplesWith H rd0.c2 (rd0.t1.observeDigest64 rd0.nextRoot) 2 =
      some (rd0.c3, rd0.t3, rd0.nextOod) := by rw [← hood2Act]; exact rd0.hoods
  obtain ⟨ho1Sz, chs1_1, _, chs1_2, h110, h120, h12L, _, _, h11st, h12st⟩ :=
    readOodSamplesWith_extract hoods1
  have ho10E : rd0.nextOod[0]! = rd0.nextOod[0]'(by omega) := getElem!_pos rd0.nextOod 0 (by omega)
  have ho11E : rd0.nextOod[1]! = rd0.nextOod[1]'(by omega) := getElem!_pos rd0.nextOod 1 (by omega)
  have hDRoot : D (absorb1Key 6 (y5 0) rd0.nextRoot) = some k0.yRoot := by
    have h := k0.hRootDb; rw [hm5.2.2.2.1] at h; exact h
  have hm_r1 : ChMeta (chs1_1 0) 5 (y5 0) (digest64Bytes rd0.nextRoot) := by
    rw [h110]; exact observeDigest64_meta_empty hm5 rd0.nextRoot
  obtain ⟨hmFl6, hal6⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_r1
    (by rw [digest64Bytes_size]; decide)
    (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64_size_le 6 _ _) hDRoot
  have hNoR6 : ¬ whirR6BadAtGen ctx D (digest64Bytes rd0.nextRoot) k0.yRoot := fun hb =>
    hNoKey _ k0.yRoot hDRoot (Or.inl ⟨_, 6, y5 0, digest64Bytes rd0.nextRoot, rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))))⟩)
  have hNoHit6 : ¬ xofHit2 (xofWords fun i : Fin 24 => k0.yRoot i.succ)
      (fun z0 => ∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot,
        ∃ P₂ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot, P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False) := fun hh =>
    hNoR6 ⟨rd0.nextRoot, decodeDigest64_digest64Bytes _, hh⟩
  obtain ⟨p6a, z10', p6b, z11', hsc6a, hsc6c, hsc6, hNoOod1Col, _⟩ := xofHit2_not_elim hNoHit6
  have hs10 := h11st 0
  change sampleChallengeExt5With H (chs1_1 0) = some (chs1_1 1, (rd0.nextOod[0]'(by omega)).1) at hs10
  rw [← ho10E] at hs10
  obtain ⟨hz10Eq, hal6b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal6 hsc6a hs10
  have hfl6_1 : chFlushWith H (chs1_1 1) = chs1_1 1 := by
    have hm6a := sampleChallengeExt5With_meta hmFl6 hs10
    unfold chFlushWith; simp [hm6a.2.2.2.2]
  have hs11 := h11st 1
  change sampleChallengeExt5With H (chs1_1 1) = some (chs1_1 (Fin.last 2), (rd0.nextOod[1]'(by omega)).1) at hs11
  rw [← ho11E] at hs11
  have hz11Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl6_1]) hsc6c hs11).1
  have hOod1Uniq : ∀ P₁ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot,
      ∀ P₂ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot,
        P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) =
          P₂.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) → P₁ = P₂ := by
    intro P₁ hP₁ P₂ hP₂ hev; by_contra hne
    exact hNoOod1Col ⟨P₁, hP₁, P₂, hP₂, hne, by rw [← hz10Eq]; exact hev⟩
  let r6 : R6WeightState := ⟨r5, rd0.nextRoot, (rd0.nextOod[0]!).1, (rd0.nextOod[1]!).1⟩
  have hr6Db : dbR6WeightOfStGen D (k0.yRoot 0) = some r6 :=
    dbR6WeightOfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hDRoot) hr5Db (hz10Eq ▸ hz11Eq ▸ hsc6)
  have hm6_1 : ChMeta (chs1_1 1) 6 (k0.yRoot 0) ByteArray.empty :=
    sampleChallengeExt5With_meta hmFl6 hs10
  have hm6_2 : ChMeta (chs1_2 0) 6 (k0.yRoot 0) ByteArray.empty := by
    rw [h120]; exact sampleChallengeExt5With_meta (by rw [hfl6_1]; exact hm6_1) hs11
  -- === Round 7 & 8: nextOod vals + PoW + queries + shiftRand ===
  have hdO10 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[0]!).2) = k0.yOod0 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) k0.hOod0Db
  have hdO11 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[1]!).2) = k0.yOod1 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) k0.hOod1Db
  have hPreO10 := dbPreimageExt5_of_noCol hNoCol k0.hOod0Db
  have hPreO11 := dbPreimageExt5_of_noCol hNoCol k0.hOod1Db
  have hm_ood1_1 : ChMeta (chs1_2 1) 6 (k0.yRoot 0) (digest64Bytes (k0.yOod0 0)) := by
    have hst0 := (h12st 0).2
    change chs1_2 1 = observeTaggedWith H (chs1_2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[0]'(by omega)).2) at hst0
    rw [← ho10E] at hst0; rw [hst0]; unfold observeTaggedWith; rw [hdO10]
    exact observeDigest64_meta_empty hm6_2 (k0.yOod0 0)
  have hm_ood1_2 : ChMeta rd0.t3 6 (k0.yRoot 0) (digest64PairBytes (k0.yOod0 0) (k0.yOod1 0)) := by
    have hst1 := (h12st 1).2
    change chs1_2 (Fin.last 2) = observeTaggedWith H (chs1_2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd0.nextOod[1]'(by omega)).2) at hst1
    rw [← ho11E] at hst1; rw [← h12L, hst1]; unfold observeTaggedWith; rw [hdO11]
    exact observeDigest64_meta_one hm_ood1_1 (k0.yOod1 0)
  obtain ⟨hmFl7, _, _, _⟩ := chFlushWith_meta_for (R := ctx.numRounds) hm_ood1_2
    (by rw [digest64PairBytes_size]; decide)
    (absorbMsg_digest64Pair_size_le 7 _ _ _) k0.hFlDb
  have hdPowEq : H.hashBytes .whirPow (powMsg k0.nonce.val (k0.yFl 0)) = k0.yPow 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) k0.hPowDb
  have hpowUnp : k0.tPow = chFlushWith H rd0.t3 ∧ k0.dPow = k0.yPow 0 :=
    powDigestWith_unp k0.hPowExt.2.1 hmFl7.2.2.2.1 hdPowEq
  have hm_t4 : ChMeta rd0.t4 7 (k0.yFl 0) (digest64Bytes (k0.yPow 0)) := by
    rw [k0.hPowExt.2.2.2, hpowUnp.1, hpowUnp.2]; exact observeDigest64_meta_empty hmFl7 (k0.yPow 0)
  obtain ⟨_, hal8⟩ := chFlushWith_aligned_pow_for (R := ctx.numRounds) hNoCol hm_t4
    (isWhirPowRoundFor_eight hRge2) k0.hAbsPowDb k0.hPowDb rfl
  have hq0Bound : (ctx.rcAt 0).numQueries + 60 ≤ 192 := hctx.qBound 0 h0Lt
  have hq0Le192 : (ctx.rcAt 0).numQueries ≤ 192 := by omega
  obtain ⟨halAfterQ, hqSz, hqVal⟩ :=
    sampleQueryIndicesWith_eq_of_aligned_flush hal8 (hctx.qPos 0 h0Lt) hq0Le192 rd0.hqs
  let r7 : R7WeightState := ⟨r6, (rd0.nextOod[0]!).2, (rd0.nextOod[1]!).2⟩
  have hAbs7 := dbAbsorbInfo_of_noCol hNoCol k0.hFlDb
  have hr7Db : dbR7WeightOfStGen D (k0.yFl 0) = some r7 :=
    dbR7WeightOfStGen_eq hAbs7 hr6Db hPreO10 hPreO11
  have hNoPow : ¬ whirPow0WeightBadAtGen ctx em D (k0.yFl 0) k0.yPow := fun hb =>
    hNoKey _ k0.yPow k0.hPowDb (Or.inr ⟨_, k0.nonce.val, k0.yFl 0, rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
      ⟨_, hAbs7, Or.inl ⟨rfl, hb⟩⟩⟩)
  have hlogLt : ctx.logLeaves0 < 64 := by
    have := hctx.domEq 0 h0Lt; have := hctx.domLe32 0 h0Lt; change ctx.logLeavesAt 0 < 64; omega
  let wsPow := xofWords fun i : Fin 24 => k0.yPow i.succ
  let qIdx : Fin (ctx.rcAt 0).numQueries → Fin (2 ^ ctx.logLeaves0) := fun j =>
    ⟨maskQueryWord ctx.logLeaves0 (wsPow ⟨j.val, by omega⟩), maskQueryWord_lt hlogLt _⟩
  let qPts0 : Fin (ctx.rcAt 0).numQueries → Fp5Model := fun j =>
    cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)
  have hqIdxEq : ∀ j : Fin (ctx.rcAt 0).numQueries,
      (⟨rd0.queries[j.val]'(by omega), k0.hOpenExt.2.1 j.val (by omega)⟩ : Fin (2 ^ ctx.logLeaves0)) =
        qIdx j := fun j => Fin.ext (hqVal j)
  have hNoPowBody : ¬ ((checkPowDigest (ctx.rcAt 0).qpow (k0.yPow 0) = true ∧
      ∀ j : Fin (ctx.rcAt 0).numQueries, qIdx j ∈ r8WeightBadQuerySetGen ctx D r7) ∨
    xofHitAt wsPow (ctx.rcAt 0).numQueries fun srM =>
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      shiftBatchBad (dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot)
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2) (r5.claim3Gen ctx em)
        (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) (GoldilocksExt5.toModel (rd0.nextOod[0]!).2)
        (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) (GoldilocksExt5.toModel (rd0.nextOod[1]!).2)
        qPts0 (fun j => w₃ (qPts0 j)) srM) := fun hb =>
    hNoPow ⟨hm1Ge, hlogLt, hq0Bound, r7, hr7Db, hb⟩
  have hpowChk0 : checkPowDigest (ctx.rcAt 0).qpow (k0.yPow 0) = true := by
    have h1 := k0.hPowExt.2.2.1; rw [hctx.qpowEq 0 h0Lt, hpowUnp.2] at h1; exact h1
  have hNotAllInB : ¬ ∀ j : Fin (ctx.rcAt 0).numQueries, qIdx j ∈ r8WeightBadQuerySetGen ctx D r7 := fun hall =>
    hNoPowBody (Or.inl ⟨hpowChk0, hall⟩)
  have hflT5 : chFlushWith H rd0.t5 = rd0.t5 := by unfold chFlushWith; simp [halAfterQ.1]
  obtain ⟨p8, x8, hsc8, hNoShift'⟩ := xofHitAt_not_elim (fun hh => hNoPowBody (Or.inr hh))
  have hsrEq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hflT5]) hsc8 rd0.hshift).1
  have hNoShift : ¬ shiftBatchBad (dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) rd0.nextRoot)
      (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2) (r5.claim3Gen ctx em)
      (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) (GoldilocksExt5.toModel (rd0.nextOod[0]!).2)
      (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) (GoldilocksExt5.toModel (rd0.nextOod[1]!).2)
      qPts0
      (fun j => foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j))
      (GoldilocksExt5.toModel rd0.shiftRand) := by rw [hsrEq]; exact hNoShift'
  have hR8Eq := dbR8WeightEntryGen_eq (ctx := ctx) (em := em) hm1Ge hlogLt hq0Bound
    (dbAbsorbInfo_of_noCol hNoCol k0.hAbsPowDb) hr7Db
    (dbPowInfo_of_noCol hNoCol k0.hPowDb) (hsrEq ▸ hsc8)
  have hclOutEq : GoldilocksExt5.toModel rd0.claimOut =
      r5.claim3Gen ctx em +
      GoldilocksExt5.toModel rd0.shiftRand * GoldilocksExt5.toModel (rd0.nextOod[0]!).2 +
      (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd0.nextOod[1]!).2 +
      ∑ j : Fin (ctx.rcAt 0).numQueries,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
          foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
            (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) := by
    rw [rd0.hclOut, ← hr5Cl]
    have ho1Sum : ∑ i : Fin rd0.nextOod.size,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (1 + i.val) * GoldilocksExt5.toModel rd0.nextOod[i.val].2 =
        GoldilocksExt5.toModel rd0.shiftRand * GoldilocksExt5.toModel (rd0.nextOod[0]!).2 +
        (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd0.nextOod[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr ho1Sz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, ho10E, ho11E]
    have hfqSum : ∑ j : Fin rd0.foldedQueries.size,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (1 + rd0.nextOod.size + j.val) *
          GoldilocksExt5.toModel rd0.foldedQueries[j.val].2 =
        ∑ j : Fin (ctx.rcAt 0).numQueries,
          (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
            foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
              (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) := by
      rw [← Equiv.sum_comp (finCongr (rd0.hfqSz.trans hqSz).symm)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have halj := (hfqAlign ⟨j.val, by omega⟩).1
      rw [hqIdxEq j] at halj
      simp only [finCongr_apply, Fin.val_cast, ho1Sz]; rw [halj]
    rw [ho1Sum, hfqSum]; ring
  have hqPts0Eq : ∀ j : Fin (ctx.rcAt 0).numQueries,
      qPts0 j = GoldilocksExt5.toModel (rd0.foldedQueries[j.val]!).1 := fun j => by
    have hptj := (hfqAlign ⟨j.val, by omega⟩).2
    rw [hqIdxEq j] at hptj
    rw [getElem!_pos rd0.foldedQueries j.val (by have := rd0.hfqSz; omega), hptj]
  let e1 : RoundEntryState ctx.m1 :=
    ⟨rd0.nextRoot,
     whirWeightShift (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2)
       (GoldilocksExt5.toModel rd0.shiftRand)
       (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)
       (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) qPts0,
     r5.claim3Gen ctx em +
       GoldilocksExt5.toModel rd0.shiftRand * GoldilocksExt5.toModel (rd0.nextOod[0]!).2 +
       (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd0.nextOod[1]!).2 +
       ∑ j : Fin (ctx.rcAt 0).numQueries,
         (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
           foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
             (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j)⟩
  refine ⟨e1, qPts0, hR8Eq, rfl, hclOutEq.symm,
    by dsimp only [e1, wt2, wt1, wt0, α1M, α0M]; rw [hbo0, hbo1],
    hqPts0Eq, ho1Sz, rd0.hfqSz.trans hqSz, ?_⟩
  -- Backward peel from Round 1 entry claim to Round 0 batched codeword `(P₀, B₀)`
  rintro ⟨P₁, hP₁L1, hR1Cl⟩
  have hP1Deg1 : P₁.degree < (2 ^ ctx.m1 : ℕ) := by
    change P₁.degree < (2 ^ ctx.mAt 1 : ℕ)
    rw [← hctx.dEq 1 h1Lt]; exact (mem_singleJohnsonList.mp hP₁L1).1
  have hR1_exp : e1.claim =
      whirClaimSum (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2) (polyTable ctx.m1 P₁) +
      GoldilocksExt5.toModel rd0.shiftRand * P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) +
      (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 * P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) +
      ∑ j : Fin (ctx.rcAt 0).numQueries,
        (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) * P₁.eval (qPts0 j) := by
    rw [hR1Cl]; exact whirClaimSum_whirWeightShift _ _ _ _ _ hP1Deg1
  have hShiftZero :
      (r5.claim3Gen ctx em - whirClaimSum (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2)
          (polyTable ctx.m1 P₁)) +
        GoldilocksExt5.toModel rd0.shiftRand *
          (GoldilocksExt5.toModel (rd0.nextOod[0]!).2 - P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)) +
        (GoldilocksExt5.toModel rd0.shiftRand) ^ 2 *
          (GoldilocksExt5.toModel (rd0.nextOod[1]!).2 - P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[1]!).1)) +
        ∑ j : Fin (ctx.rcAt 0).numQueries,
          (GoldilocksExt5.toModel rd0.shiftRand) ^ (3 + j.val) *
            (foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
                (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) - P₁.eval (qPts0 j)) = 0 := by
    have hsub := sub_eq_zero.mpr hR1_exp
    dsimp only [e1] at hsub
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linear_combination hsub
  have hP1Match :
      r5.claim3Gen ctx em = whirClaimSum (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!) wt2)
        (polyTable ctx.m1 P₁) ∧
      GoldilocksExt5.toModel (rd0.nextOod[0]!).2 = P₁.eval (GoldilocksExt5.toModel (rd0.nextOod[0]!).1) ∧
      ∀ j : Fin (ctx.rcAt 0).numQueries,
        foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
          (cosetRep3 ctx.logDom0 ctx.logLeaves0) (qPts0 j) = P₁.eval (qPts0 j) := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne; exact hNoShift ⟨P₁, hP₁L1, Or.inl hne, hShiftZero⟩
    · by_contra hne; exact hNoShift ⟨P₁, hP₁L1, Or.inr (Or.inl hne), hShiftZero⟩
    · intro j; by_contra hne; exact hNoShift ⟨P₁, hP₁L1, Or.inr (Or.inr (Or.inr ⟨j, hne⟩)), hShiftZero⟩
  let G : Finset (Fin (2 ^ ctx.logLeaves0)) := Finset.univ.filter fun idx =>
    foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
      (cosetRep3 ctx.logDom0 ctx.logLeaves0) (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
    P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)
  have hGcard : (ctx.rcAt 0).cert.thrLo ≤ 8 * G.card := by
    by_contra hlt; push Not at hlt
    have hBeqG : r8WeightBadQuerySetGen ctx D r7 = G :=
      r8WeightBadQuerySetGen_eq_of_unique hP₁L1 hP1Match.2.1.symm
        (fun P hP hev => hOod1Uniq P hP P₁ hP₁L1 (hev.trans hP1Match.2.1)) hlt
    apply hNotAllInB; intro j; rw [hBeqG]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP1Match.2.2 j⟩
  have hP1Deg : P₁.degree < ((ctx.rcAt 0).cert.d / 8 : ℕ) := by
    have hd1 := (mem_singleJohnsonList.mp hP₁L1).1
    have hdEq : (ctx.rcAt 0).cert.d / 8 = (ctx.rcAt 1).cert.d := by
      have h8 : (ctx.rcAt 0).cert.d = 8 * (ctx.rcAt 1).cert.d := hctx.dDiv8 (k := 0) h1Lt
      omega
    rwa [hdEq]
  rcases whir_three_fold_reconstruct_259 (hctx.domEq 0 h0Lt) (hctx.domLe32 0 h0Lt) (hctx.κGe3 0 h0Lt)
      (hctx.sub1Ok259 0 h0Lt) (hctx.sub2Ok259 0 h0Lt) (hctx.sub3Ok259 0 h0Lt) w₀ α0M α1M
      (GoldilocksExt5.toModel rd0.roundAlphas[2]!) hP1Deg hGcard
      (fun idx hidx => (Finset.mem_filter.mp hidx).2) with
    hL1 | hL2 | hL3 | ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hFold3⟩
  · exact False.elim (hNoBad3 (Or.inl hL1))
  · exact False.elim (hNoBad4 (Or.inl hL2))
  · exact False.elim (hNoBad5 (Or.inl hL3))
  · have hP₀L0 : P₀ ∈ L₀ := by
      rw [mem_singleJohnsonList]
      refine ⟨hP₀Deg, hB₀Card.trans (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hB₀Sub hx, hB₀Ag x hx⟩)⟩
    have hpt3 : polyTable ctx.m1 P₁ =
        foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
          (foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P₀))) := by
      rw [← hFold3, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly]
    have hCl2 : r4.claim2Gen ctx em = whirClaimSum wt2
        (foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P₀))) := by
      by_contra hne; refine hNoBad5 (Or.inr ⟨P₀, hP₀L0, hne, ?_⟩); rw [← hpt3]; exact hP1Match.1
    have hCl1 : r3.claim1Gen ctx em = whirClaimSum wt1 (foldFirst α0M (polyTable (ctx.m1 + 3) P₀)) := by
      by_contra hne; exact hNoBad4 (Or.inr ⟨P₀, hP₀L0, hne, hCl2⟩)
    have hCl0 : r2.claim0Gen ctx em = whirClaimSum wt0 (polyTable (ctx.m1 + 3) P₀) := by
      by_contra hne; exact hNoBad3 (Or.inr ⟨P₀, hP₀L0, hne, hCl1⟩)
    have hmEq : ctx.m1 + 3 = ctx.m0 := by
      unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega
    have hP₀Deg2 : P₀.degree < (2 ^ (ctx.m1 + 3) : ℕ) := by
      rw [hmEq]; change P₀.degree < (2 ^ ctx.mAt 0 : ℕ)
      rw [← hctx.dEq 0 h0Lt]; exact hP₀Deg
    have hwt0Exp := whirClaimSum_whirWeight0WithMask (by omega : 1 ≤ ctx.m1 + 3)
      (ctx.evalPtWithMsb3 hm1Ge em.msbCoord) em.msbWeights (by rw [hmEq]; exact hmsbSz)
      (GoldilocksExt5.toModel r1.betaMask) (GoldilocksExt5.toModel combRand)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1) hP₀Deg2
    rw [mleEval_polyTable_evalPtWithMsb3 hm1Ge em.msbCoord P₀] at hwt0Exp
    have hpowEq : 2 ^ (ctx.m1 + 3 - 1) = 2 ^ (ctx.m0 - 1) := by rw [hmEq]
    simp_rw [hpowEq] at hwt0Exp
    have hBatchedEq : r1.batchedClaimGen ctx em =
        Multilinear.mleEval (polyTable ctx.m0 P₀) (ctx.evalPtWithMsb em.msbCoord) +
        GoldilocksExt5.toModel r1.betaMask *
          Exec.Hop4AirSound.maskInner em.msbWeights (fun off => P₀.coeff (2 ^ (ctx.m0 - 1) + off)) := by
      by_contra hne
      refine hNoCombBad ⟨P₀, hP₀L0, Or.inl hne, ?_⟩
      have hsub := sub_eq_zero.mpr (hCl0.trans hwt0Exp)
      dsimp only [R2WeightState.claim0Gen, r2] at hsub
      linear_combination hsub
    exact ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩

/-- **Generalized Final Round Step (`whirFinalRoundGenWithWeight_step`, `F9 05`):**
Works uniformly at `rFin = ctx.numRounds - 1` for ANY `R ∈ {4, 5, 6}`! -/
private theorem whirFinalRoundGenWithWeight_step
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGenWithWeight ctx em D)
    {rFin : ℕ} (hrFinEq : rFin = ctx.numRounds - 1)
    {stIn : Digest64} {eFin : RoundEntryState (ctx.mAt (ctx.numRounds - 1))}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5} {curRoot : Digest64}
    (heFinDb : dbRoundEntryGenWithWeight ctx em (ctx.numRounds - 1) D stIn = some eFin)
    (hmIn : ChMeta chIn (6 * rFin + 2).toUInt64 stIn ByteArray.empty)
    (heFinRoot : eFin.root = curRoot)
    (hclIn : eFin.claim = GoldilocksExt5.toModel claimIn)
    (rdFin : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct rFin
      curIn chIn claimIn curRoot (ctx.rcAt rFin).numQueries)
    (kFin : FinalRoundKeysInDbGen ctx.numRounds rFin D ctx.pAct curIn chIn claimIn curRoot
      (ctx.rcAt rFin).numQueries rdFin) :
    ∃ (ts0 : TermScState ctx.fln),
      dbTermStartGenWithWeight ctx em D (kFin.yPowAbs 0) = some ts0 ∧
      (∀ s : Fin ctx.fln → Fp5Model,
        Multilinear.mleEval ts0.wt s =
          Multilinear.mleEval
            (foldFirst (GoldilocksExt5.toModel rdFin.roundAlphas[2]!)
              (foldFirst (GoldilocksExt5.toModel rdFin.roundAlphas[1]!)
                (foldFirst (GoldilocksExt5.toModel rdFin.roundAlphas[0]!)
                  (castRoundEntry (WhirQromGenCtx.OK.mAt_step (by have := hctx.numRoundsGe2; omega : ctx.numRounds - 1 < ctx.numRounds)) eFin).wt)))
            (s ∘ finCongr (by unfold WhirQromGenCtx.mAt; have := hctx.numRoundsGe2; omega))) ∧
      ts0.poly = polyTable ctx.fln (polyOfArrayExt5 rdFin.residual) ∧
      ts0.claim = GoldilocksExt5.toModel rdFin.claimOut ∧
      (ts0.claim = whirClaimSum ts0.wt ts0.poly →
        ∃ PFin ∈ dbRoundJohnsonList D ctx.pAct (ctx.numRounds - 1) (ctx.rcAt (ctx.numRounds - 1)) eFin.root,
          eFin.claim = whirClaimSum eFin.wt (polyTable (ctx.mAt (ctx.numRounds - 1)) PFin)) := by
  subst hrFinEq; subst heFinRoot
  have hRge2 := hctx.numRoundsGe2
  have hR6 := hctx.numRoundsLe6
  let k := ctx.numRounds - 1
  have hkLt : k < ctx.numRounds := by omega
  have hmeq : ctx.mAt (k + 1) = ctx.fln := by unfold WhirQromGenCtx.mAt; dsimp only [k]; omega
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGenWithWeight ctx em D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDbFor ctx.numRounds D
  let rBase : UInt64 := (6 * k + 2).toUInt64
  let mOut := ctx.mAt (k + 1)
  let eFinC : RoundEntryState (mOut + 3) := castRoundEntry (WhirQromGenCtx.OK.mAt_step hkLt) eFin
  have heFinCDb : dbEntryAtGenWithWeight ctx em k D stIn = some eFinC :=
    dbEntryAtGenWithWeight_eq hkLt heFinDb
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hsaltLe := shapeValid_zkSaltBytes_le_qrom_gen hctx
  have h23 : (2 : ℕ) ^ 3 = 8 := rfl
  have hrSc1 : (rBase + 1).toNat = 6 * k + 3 := by dsimp only [rBase, k]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc2 : (rBase + 2).toNat = 6 * k + 4 := by dsimp only [rBase, k]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc3 : (rBase + 3).toNat = 6 * k + 5 := by dsimp only [rBase, k]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrAbs1 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 1) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc1]
    left; right; dsimp only [k]; omega
  have hrAbs2 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 2) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc2]
    left; right; dsimp only [k]; omega
  have hrAbs3 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 3) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc3]
    left; right; dsimp only [k]; omega
  have hrPowFin : isWhirPowRoundFor ctx.numRounds (6 * ctx.numRounds + 1).toUInt64 = true := by
    have htn : (6 * ctx.numRounds + 1).toUInt64.toNat = 6 * ctx.numRounds + 1 := by simp [Nat.toUInt64]; omega
    unfold isWhirPowRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
    left; exact ⟨by omega, trivial⟩
  have hNoSc1 : ∀ stP d y, D (absorb1Key (rBase + 1) stP d) = some y →
      ¬ whirInterSc1BadAtGen ctx k (dbEntryAtGenWithWeight ctx em k) D stP (digest64Bytes d) y := fun stP d y hD hb => by
    refine hNoKey _ y hD (Or.inl ⟨_, rBase + 1, stP, digest64Bytes d, rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))⟩)
    have hkEq : ((rBase + 1).toNat - 3) / 6 = k := by omega
    rwa [hkEq]
  have hNoSc2 : ∀ stP d y, D (absorb1Key (rBase + 2) stP d) = some y →
      ¬ whirInterSc2BadAtGen ctx k (dbEntryAtGenWithWeight ctx em k) rBase D stP (digest64Bytes d) y := fun stP d y hD hb => by
    refine hNoKey _ y hD (Or.inl ⟨_, rBase + 2, stP, digest64Bytes d, rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)))))))⟩)
    have hkEq : ((rBase + 2).toNat - 3) / 6 = k := by omega
    rwa [hkEq]
  have hNoSc3 : ∀ stP d y, D (absorb1Key (rBase + 3) stP d) = some y →
      ¬ whirInterSc3BadAtGen ctx k (dbEntryAtGenWithWeight ctx em k) rBase D stP (digest64Bytes d) y := fun stP d y hD hb => by
    refine hNoKey _ y hD (Or.inl ⟨_, rBase + 3, stP, digest64Bytes d, rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))))⟩)
    have hkEq : ((rBase + 3).toNat - 3) / 6 = k := by omega
    rwa [hkEq]
  obtain ⟨_, hchSc0, hchScL, hsig0, hsigL⟩ := kFin.hSc0
  obtain ⟨_, _, _, hsc0_s, hsc0_e⟩ := kFin.hScStep 0
  obtain ⟨_, _, _, hsc1_s, hsc1_e⟩ := kFin.hScStep 1
  obtain ⟨_, _, _, hsc2_s, hsc2_e⟩ := kFin.hScStep 2
  change sampleChallengeExt5With H
    (observeTaggedWith H (kFin.chsSc 0) .whirSumcheck (encodeSumcheckRound (kFin.c0s 0) (kFin.c2s 0))) =
    some (kFin.chsSc 1, rdFin.roundAlphas[0]!) at hsc0_s
  change kFin.sigmasSc 1 = sumcheckEvalDeg2 (kFin.c0s 0)
    (sumcheckRecoverC1 (kFin.sigmasSc 0) (kFin.c0s 0) (kFin.c2s 0)) (kFin.c2s 0) rdFin.roundAlphas[0]! at hsc0_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (kFin.chsSc 1) .whirSumcheck (encodeSumcheckRound (kFin.c0s 1) (kFin.c2s 1))) =
    some (kFin.chsSc 2, rdFin.roundAlphas[1]!) at hsc1_s
  change kFin.sigmasSc 2 = sumcheckEvalDeg2 (kFin.c0s 1)
    (sumcheckRecoverC1 (kFin.sigmasSc 1) (kFin.c0s 1) (kFin.c2s 1)) (kFin.c2s 1) rdFin.roundAlphas[1]! at hsc1_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (kFin.chsSc 2) .whirSumcheck (encodeSumcheckRound (kFin.c0s 2) (kFin.c2s 2))) =
    some (kFin.chsSc (Fin.last 3), rdFin.roundAlphas[2]!) at hsc2_s
  change kFin.sigmasSc (Fin.last 3) = sumcheckEvalDeg2 (kFin.c0s 2)
    (sumcheckRecoverC1 (kFin.sigmasSc 2) (kFin.c0s 2) (kFin.c2s 2)) (kFin.c2s 2) rdFin.roundAlphas[2]! at hsc2_e
  rw [hchSc0] at hsc0_s; rw [hsig0] at hsc0_e
  have heFinCRoot : eFinC.root = eFin.root := castRoundEntry_root _ eFin
  have heFinCCl : eFinC.claim = GoldilocksExt5.toModel claimIn := (castRoundEntry_claim _ eFin).trans hclIn
  let w₀ := dbExtractRoundWord D ctx.pAct k eFinC.root
  let L₀ := dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) eFinC.root
  -- Step 1
  obtain ⟨yS0, yA1, hDS0, hDA1, hm1⟩ := kFin.hScDb 0
  have hr1E : rBase + (0 + 1 : ℕ).toUInt64 = rBase + 1 := rfl
  change D (absorb1Key (rBase + (0 + 1 : ℕ).toUInt64) (kFin.chsSc 0).state (yS0 0)) = some yA1 at hDA1
  change ChMeta (kFin.chsSc 1) (rBase + (0 + 1 : ℕ).toUInt64) (yA1 0) ByteArray.empty at hm1
  rw [hr1E, hchSc0, hmIn.2.2.2.1] at hDA1; rw [hr1E] at hm1
  have hdS0 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kFin.c0s 0) (kFin.c2s 0)) = yS0 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS0
  have hPreS0 := dbPreimageSc_of_noCol hNoCol hDS0
  have hm_sc0 : ChMeta (observeTaggedWith H chIn .whirSumcheck (encodeSumcheckRound (kFin.c0s 0) (kFin.c2s 0)))
      rBase stIn (digest64Bytes (yS0 0)) := by
    unfold observeTaggedWith; rw [hdS0]; exact observeDigest64_meta_empty hmIn (yS0 0)
  obtain ⟨_, hal1⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc0
    (by rw [digest64Bytes_size]; decide) hrAbs1 (absorbMsg_digest64_size_le (rBase + 1) _ _) hDA1
  have hNoHit1 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA1 i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))) α0M ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) eFinC.wt
        eFinC.claim (GoldilocksExt5.toModel (kFin.c0s 0)) (GoldilocksExt5.toModel (kFin.c2s 0)) α0M :=
    fun hh => hNoSc1 stIn (yS0 0) yA1 hDA1
      ⟨yS0 0, eFinC, kFin.c0s 0, kFin.c2s 0, decodeDigest64_digest64Bytes _, heFinCDb, hPreS0, hh⟩
  obtain ⟨p1, x1, hsc1, hNoBad1'⟩ := xofHit1_not_elim hNoHit1
  have hα0Eq := (sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1 hsc0_s).1
  have hNoBad1 : ¬ (lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 1) / 2)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rdFin.roundAlphas[0]!) ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) eFinC.wt
        eFinC.claim (GoldilocksExt5.toModel (kFin.c0s 0)) (GoldilocksExt5.toModel (kFin.c2s 0))
        (GoldilocksExt5.toModel rdFin.roundAlphas[0]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1 = ((ctx.rcAt k).cert.thrLo + 1) / 2 := by omega
    rw [← this, hα0Eq]; exact hNoBad1'
  let s1 : InterSc1State mOut := ⟨eFinC, kFin.c0s 0, kFin.c2s 0, rdFin.roundAlphas[0]!⟩
  have hs1Db : dbInterSc1 (dbEntryAtGenWithWeight ctx em k) rBase D (yA1 0) = some s1 :=
    dbInterSc1_eq (dbAbsorbInfo_of_noCol hNoCol hDA1) heFinCDb hPreS0 (hα0Eq ▸ hsc1)
  have hs1Cl : s1.claim1 = GoldilocksExt5.toModel (kFin.sigmasSc 1) := by
    unfold InterSc1State.claim1; dsimp only [s1]; rw [heFinCCl, hsc0_e, sumcheckEvalDeg2_refines]
  -- Step 2
  obtain ⟨yS1, yA2, hDS1, hDA2, hm2⟩ := kFin.hScDb 1
  have hr2E : rBase + (1 + 1 : ℕ).toUInt64 = rBase + 2 := rfl
  have hr12 : (rBase + 1) + 1 = rBase + 2 := by rw [add_assoc]; rfl
  change D (absorb1Key (rBase + (1 + 1 : ℕ).toUInt64) (kFin.chsSc 1).state (yS1 0)) = some yA2 at hDA2
  change ChMeta (kFin.chsSc 2) (rBase + (1 + 1 : ℕ).toUInt64) (yA2 0) ByteArray.empty at hm2
  rw [hr2E, hm1.2.2.2.1] at hDA2; rw [hr2E] at hm2
  have hdS1 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kFin.c0s 1) (kFin.c2s 1)) = yS1 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS1
  have hPreS1 := dbPreimageSc_of_noCol hNoCol hDS1
  have hm_sc1 : ChMeta (observeTaggedWith H (kFin.chsSc 1) .whirSumcheck (encodeSumcheckRound (kFin.c0s 1) (kFin.c2s 1)))
      (rBase + 1) (yA1 0) (digest64Bytes (yS1 0)) := by
    unfold observeTaggedWith; rw [hdS1]; exact observeDigest64_meta_empty hm1 (yS1 0)
  obtain ⟨_, hal2⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc1
    (by rw [digest64Bytes_size]; decide) (hr12.symm ▸ hrAbs2)
    (absorbMsg_digest64_size_le ((rBase + 1) + 1) _ _) (by rw [hr12]; exact hDA2)
  let α0M := GoldilocksExt5.toModel rdFin.roundAlphas[0]!
  let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
  have hNoHit2 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA2 i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))) α1M ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (kFin.c0s 1)) (GoldilocksExt5.toModel (kFin.c2s 1)) α1M :=
    fun hh => hNoSc2 (yA1 0) (yS1 0) yA2 hDA2
      ⟨yS1 0, s1, kFin.c0s 1, kFin.c2s 1, decodeDigest64_digest64Bytes _, hs1Db, hPreS1, hh⟩
  obtain ⟨p2, x2, hsc2, hNoBad2'⟩ := xofHit1_not_elim hNoHit2
  have hα1Eq := (sampleChallengeExt5With_eq_of_aligned_some hal2 hsc2 hsc1_s).1
  have hNoBad2 : ¬ (lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 3) / 4)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rdFin.roundAlphas[1]!) ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (kFin.c0s 1)) (GoldilocksExt5.toModel (kFin.c2s 1))
        (GoldilocksExt5.toModel rdFin.roundAlphas[1]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2 = ((ctx.rcAt k).cert.thrLo + 3) / 4 := by omega
    rw [← this, hα1Eq]; exact hNoBad2'
  let s2 : InterSc2State mOut := ⟨s1, kFin.c0s 1, kFin.c2s 1, rdFin.roundAlphas[1]!⟩
  have hs2Db : dbInterSc2 (dbEntryAtGenWithWeight ctx em k) rBase D (yA2 0) = some s2 :=
    dbInterSc2_eq (dbAbsorbInfo_of_noCol hNoCol hDA2) hs1Db hPreS1 (hα1Eq ▸ hsc2)
  have hs2Cl : s2.claim2 = GoldilocksExt5.toModel (kFin.sigmasSc 2) := by
    unfold InterSc2State.claim2; dsimp only [s2]; rw [hs1Cl, hsc1_e, sumcheckEvalDeg2_refines]
  -- Step 3
  obtain ⟨yS2, yA3, hDS2, hDA3, hm3'⟩ := kFin.hScDb 2
  have hr3E : rBase + (2 + 1 : ℕ).toUInt64 = rBase + 3 := rfl
  have hr23 : (rBase + 2) + 1 = rBase + 3 := by rw [add_assoc]; rfl
  change D (absorb1Key (rBase + (2 + 1 : ℕ).toUInt64) (kFin.chsSc 2).state (yS2 0)) = some yA3 at hDA3
  change ChMeta (kFin.chsSc (Fin.last 3)) (rBase + (2 + 1 : ℕ).toUInt64) (yA3 0) ByteArray.empty at hm3'
  rw [hr3E, hm2.2.2.2.1] at hDA3; rw [hr3E] at hm3'
  have hm3 : ChMeta rdFin.t1 (rBase + 3) (yA3 0) ByteArray.empty := by rwa [← hchScL]
  have hdS2 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kFin.c0s 2) (kFin.c2s 2)) = yS2 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS2
  have hPreS2 := dbPreimageSc_of_noCol hNoCol hDS2
  have hm_sc2 : ChMeta (observeTaggedWith H (kFin.chsSc 2) .whirSumcheck (encodeSumcheckRound (kFin.c0s 2) (kFin.c2s 2)))
      (rBase + 2) (yA2 0) (digest64Bytes (yS2 0)) := by
    unfold observeTaggedWith; rw [hdS2]; exact observeDigest64_meta_empty hm2 (yS2 0)
  obtain ⟨_, hal3⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc2
    (by rw [digest64Bytes_size]; decide) (hr23.symm ▸ hrAbs3)
    (absorbMsg_digest64_size_le ((rBase + 2) + 1) _ _) (by rw [hr23]; exact hDA3)
  let α1M := GoldilocksExt5.toModel rdFin.roundAlphas[1]!
  let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
  have hNoHit3 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA3 i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))) α2M ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (kFin.c0s 2)) (GoldilocksExt5.toModel (kFin.c2s 2)) α2M :=
    fun hh => hNoSc3 (yA2 0) (yS2 0) yA3 hDA3
      ⟨yS2 0, s2, kFin.c0s 2, kFin.c2s 2, decodeDigest64_digest64Bytes _, hs2Db, hPreS2, hh⟩
  obtain ⟨p3, x3, hsc3, hNoBad3'⟩ := xofHit1_not_elim hNoHit3
  have hα2Eq := (sampleChallengeExt5With_eq_of_aligned_some hal3 hsc3 hsc2_s).1
  have hNoBad3 : ¬ (lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 7) / 8)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rdFin.roundAlphas[2]!) ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (kFin.c0s 2)) (GoldilocksExt5.toModel (kFin.c2s 2))
        (GoldilocksExt5.toModel rdFin.roundAlphas[2]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3 = ((ctx.rcAt k).cert.thrLo + 7) / 8 := by omega
    rw [← this, hα2Eq]; exact hNoBad3'
  let s3 : InterSc3State mOut := ⟨s2, kFin.c0s 2, kFin.c2s 2, rdFin.roundAlphas[2]!⟩
  have hs3Db : dbInterSc3 (dbEntryAtGenWithWeight ctx em k) rBase D (yA3 0) = some s3 :=
    dbInterSc3_eq (dbAbsorbInfo_of_noCol hNoCol hDA3) hs2Db hPreS2 (hα2Eq ▸ hsc3)
  have hs3Cl : s3.claim3 = GoldilocksExt5.toModel rdFin.claimOut := by
    unfold InterSc3State.claim3; dsimp only [s3]
    rw [hs2Cl, ← hsigL, hsc2_e, sumcheckEvalDeg2_refines]
  -- === Residual + PoW + query consistency (`6*R`, `6*R + 1`) ===
  have hDResAbs : D (absorb1Key (6 * ctx.numRounds).toUInt64 (yA3 0) (kFin.yRes 0)) = some kFin.yResAbs := by
    have h := kFin.hResAbsDb; rw [hm3.2.2.2.1] at h; exact h
  have hdRes : H.hashBytes .whirSumcheck rdFin.resBytes = kFin.yRes 0 := by
    rw [rdFin.hresBytes]
    exact whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (resArrBytes_size_le kFin.hResLe) kFin.hResDb
  have hPreRes := dbPreimageRes_of_noCol hNoCol rdFin.hresSz kFin.hResDb
  have hm_res : ChMeta (observeTaggedWith H rdFin.t1 .whirSumcheck rdFin.resBytes)
      (rBase + 3) (yA3 0) (digest64Bytes (kFin.yRes 0)) := by
    unfold observeTaggedWith; rw [hdRes]; exact observeDigest64_meta_empty hm3 (kFin.yRes 0)
  have h6R : (rBase + 3) + 1 = (6 * ctx.numRounds).toUInt64 := by
    apply UInt64.toNat_inj.mp; dsimp only [rBase, k]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have h6R1 : (6 * ctx.numRounds).toUInt64 + 1 = (6 * ctx.numRounds + 1).toUInt64 := by
    apply UInt64.toNat_inj.mp; simp [Nat.toUInt64, UInt64.toNat_add]
  obtain ⟨hmFlRes, _, _, _⟩ := chFlushWith_meta_for (R := ctx.numRounds) hm_res
    (by rw [digest64Bytes_size]; decide)
    (absorbMsg_digest64_size_le ((rBase + 3) + 1) _ _) (by rw [h6R]; exact hDResAbs)
  have hdPowEq : H.hashBytes .whirPow (powMsg kFin.nonce.val (kFin.yResAbs 0)) = kFin.yPow 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) kFin.hPowDb
  have hpowUnp : kFin.tPow = chFlushWith H (observeTaggedWith H rdFin.t1 .whirSumcheck rdFin.resBytes) ∧
      kFin.dPow = kFin.yPow 0 :=
    powDigestWith_unp kFin.hPowExt.2.1 hmFlRes.2.2.2.1 hdPowEq
  have hm_t4 : ChMeta rdFin.t4 (6 * ctx.numRounds).toUInt64 (kFin.yResAbs 0) (digest64Bytes (kFin.yPow 0)) := by
    rw [kFin.hPowExt.2.2.2, hpowUnp.1, hpowUnp.2, ← h6R]
    exact observeDigest64_meta_empty hmFlRes (kFin.yPow 0)
  obtain ⟨_, halFin⟩ := chFlushWith_aligned_pow_for (R := ctx.numRounds) hNoCol hm_t4
    (h6R1.symm ▸ hrPowFin) (by rw [h6R1]; exact kFin.hPowAbsDb) kFin.hPowDb rfl
  have hqBound := hctx.qBound k hkLt
  have hqLe192 : (ctx.rcAt k).numQueries ≤ 192 := by omega
  obtain ⟨_, hqSz, hqVal⟩ :=
    sampleQueryIndicesWith_eq_of_aligned_flush halFin (hctx.qPos k hkLt) hqLe192 rdFin.hqs
  let rFinSt : FinalResStateGen ctx := ⟨s3, rdFin.residual⟩
  have hAbsRes := dbAbsorbInfo_of_noCol hNoCol hDResAbs
  have hrFinDb : dbFinalResGenWithWeight ctx em D (kFin.yResAbs 0) = some rFinSt :=
    dbFinalResGenWithWeight_eq hAbsRes hs3Db hPreRes
  have hTermStartDb := dbTermStartGenWithWeight_eq (by omega)
    (dbAbsorbInfo_of_noCol hNoCol kFin.hPowAbsDb) hrFinDb
  have hNoPowFin : ¬ whirFinalPowBadAtGenWithWeight ctx em D (kFin.yResAbs 0) kFin.yPow := fun hb => by
    have h6Rn : (6 * ctx.numRounds).toUInt64.toNat = 6 * ctx.numRounds := by simp [Nat.toUInt64]; omega
    exact hNoKey _ kFin.yPow kFin.hPowDb (Or.inr ⟨_, kFin.nonce.val, kFin.yResAbs 0, rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
      ⟨_, hAbsRes, Or.inr (Or.inr ⟨h6Rn, hb⟩)⟩⟩)
  have hlogLt : ctx.logLeavesAt k < 64 := by
    have := hctx.domEq k hkLt; have := hctx.domLe32 k hkLt; omega
  let wsPow := xofWords fun i : Fin 24 => kFin.yPow i.succ
  let qIdx : Fin (ctx.rcAt k).numQueries → Fin (2 ^ ctx.logLeavesAt k) := fun j =>
    ⟨maskQueryWord (ctx.logLeavesAt k) (wsPow ⟨j.val, by omega⟩), maskQueryWord_lt hlogLt _⟩
  have hqIdxEq : ∀ j : Fin (ctx.rcAt k).numQueries,
      (⟨rdFin.queries[j.val]'(by omega), kFin.hOpenExt.2.1 j.val (by omega)⟩ : Fin (2 ^ ctx.logLeavesAt k)) =
        qIdx j := fun j => Fin.ext (hqVal j)
  have hpowChkFin : checkPowDigest (ctx.rcAt k).qpow (kFin.yPow 0) = true := by
    have h1 := kFin.hPowExt.2.2.1; rw [hctx.qpowEq k hkLt, hpowUnp.2] at h1; exact h1
  have hNotAllInBFin : ¬ ∀ j : Fin (ctx.rcAt k).numQueries,
      qIdx j ∈ finalPowBadQuerySetGen ctx D rFinSt := fun hall =>
    hNoPowFin ⟨hlogLt, hqBound, rFinSt, hrFinDb, hpowChkFin, hall⟩
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromGenCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hqMatchRes : ∀ j : Fin (ctx.rcAt k).numQueries,
      foldWordStep (GoldilocksExt5.toModel rdFin.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) (qIdx j)) =
      (polyOfArrayExt5 rdFin.residual).eval
        (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) (qIdx j)) := by
    intro j
    have hjLt : j.val < rdFin.queries.size := by omega
    obtain ⟨vals, xLeaf, foldedPtBase, foldedVal, hdec, hxLeaf, hfold, _, hhorner⟩ :=
      rdFin.hfqProps j.val hjLt
    rw [hk3Act, h23] at hdec
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := kFin.hOpenExt.2.2.1 j.val hjLt
    rw [hk3Act, h23] at hpSz
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz]; unfold whirMaxHashBytes; omega
    have hqiSome : rdFin.queries[j.val]? = some rdFin.queries[j.val] := Array.getElem?_eq_getElem hjLt
    obtain ⟨hRecLf, hRecNd⟩ := kFin.hMkDb j.val rdFin.queries[j.val] lf hlfSz hqiSome hor
    have hleafDb : dbExtractMerkleLeaf D ctx.pAct.mode.leafDomain eFin.root
        (ctx.pAct.roundLeaves k) rdFin.queries[j.val] = some (rdFin.payloads[j.val]! ++ salt) := by
      rw [← hlfEq]
      exact dbExtractMerkleLeaf_of_prunedOpening_for (R := ctx.numRounds) hNoCol hLeafDomNe
        kFin.hOpenExt.2.2.2 hqiSome hor hlfSz hRecLf hRecNd
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel vals[u.val]! =
          w₀ (cosetDom0Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
            ⟨rdFin.queries[j.val], kFin.hOpenExt.2.1 j.val hjLt⟩ u) := fun u =>
      (dbExtractRoundWord_at_leaf (hctx.domEq k hkLt) (hctx.domLe32 k hkLt)
        ⟨rdFin.queries[j.val], kFin.hOpenExt.2.1 j.val hjLt⟩ u
        (by rw [heFinCRoot]; exact hleafDb) hpSz hsSz hdec).symm
    have hxBase : xLeaf = cosetLeafBasePt (ctx.logDomAt k) (ctx.logLeavesAt k) rdFin.queries[j.val] := by
      have h1 := cosetLeafPoint_eq_some (by have := hctx.domEq k hkLt; omega) (hctx.domLe32 k hkLt)
        (show rdFin.queries[j.val] < 2 ^ ctx.logLeavesAt k from kFin.hOpenExt.2.1 j.val hjLt)
      rw [getElem!_pos rdFin.queries j.val hjLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rdFin.roundAlphas = #[rdFin.roundAlphas[0]!, rdFin.roundAlphas[1]!, rdFin.roundAlphas[2]!] := by
      apply Array.ext
      · simp [kFin.hScLen]
      · intro m hm1 hm2
        have hlt3 : m < 3 := by simp at hm2; exact hm2
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rdFin.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rdFin.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rdFin.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf vals
        (cosetLeafBasePt (ctx.logDomAt k) (ctx.logLeavesAt k) rdFin.queries[j.val])
        #[rdFin.roundAlphas[0]!, rdFin.roundAlphas[1]!, rdFin.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (hctx.domEq k hkLt) (hctx.domLe32 k hkLt)
      ⟨rdFin.queries[j.val], kFin.hOpenExt.2.1 j.val hjLt⟩ w₀ hvalsAg hfold3
    have hf1 : GoldilocksExt5.toModel foldedVal =
        foldWordStep (GoldilocksExt5.toModel rdFin.roundAlphas[2]!) w₂
          (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
          (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
            ⟨rdFin.queries[j.val], kFin.hOpenExt.2.1 j.val hjLt⟩) := hfAlign.1
    rw [← hqIdxEq j, ← hf1, hhorner, evalUnivariateHorner_refines,
      goldilocksExt5_toModel_embed, hfAlign.2]
  let GFin : Finset (Fin (2 ^ ctx.logLeavesAt k)) := Finset.univ.filter fun idx =>
    foldWordStep (GoldilocksExt5.toModel rdFin.roundAlphas[2]!) w₂
      (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
    (polyOfArrayExt5 rdFin.residual).eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx)
  have hGFinCard : (ctx.rcAt k).cert.thrLo ≤ 8 * GFin.card := by
    by_contra hlt; push Not at hlt
    have hBeq := finalPowBadQuerySetGen_eq (ctx := ctx) (D := D) (rFin := rFinSt) hlt
    apply hNotAllInBFin; intro j; rw [hBeq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqMatchRes j⟩
  have hResDeg : (polyOfArrayExt5 rdFin.residual).degree < ((ctx.rcAt k).cert.d / 8 : ℕ) := by
    have h1 := polyOfArrayExt5_degree_lt rdFin.residual
    have hdEq : (ctx.rcAt k).cert.d / 8 = rdFin.residual.size := by
      have h8 : (ctx.rcAt k).cert.d = 8 * 2 ^ ctx.fln := hctx.dFinDiv8
      rw [rdFin.hresSz]; change (ctx.rcAt k).cert.d / 8 = 2 ^ ctx.fln; omega
    rwa [hdEq]
  let ts0 : TermScState ctx.fln :=
    ⟨fun f => s3.wt3 (f ∘ finCongr hmeq),
     polyTable ctx.fln (polyOfArrayExt5 rdFin.residual), s3.claim3⟩
  have hMleTs0 : ∀ s : Fin ctx.fln → Fp5Model,
      Multilinear.mleEval ts0.wt s = Multilinear.mleEval s3.wt3 (s ∘ finCongr hmeq) := fun s => by
    have haux : ∀ (a b : ℕ) (h : a = b) (w : (Fin a → Bool) → Fp5Model) (pt : Fin b → Fp5Model),
        Multilinear.mleEval (fun f : Fin b → Bool => w (f ∘ finCongr h)) pt =
          Multilinear.mleEval w (pt ∘ finCongr h) := by
      intro a b h; subst h; intros; rfl
    exact haux mOut ctx.fln hmeq s3.wt3 s
  refine ⟨ts0, hTermStartDb, hMleTs0, rfl, hs3Cl, ?_⟩
  intro hTermCl
  rcases whir_three_fold_reconstruct_259 (hctx.domEq k hkLt) (hctx.domLe32 k hkLt) (hctx.κGe3 k hkLt)
      (hctx.sub1Ok259 k hkLt) (hctx.sub2Ok259 k hkLt) (hctx.sub3Ok259 k hkLt) w₀ α0M α1M
      (GoldilocksExt5.toModel rdFin.roundAlphas[2]!) hResDeg hGFinCard
      (fun idx hidx => (Finset.mem_filter.mp hidx).2) with
    hL1 | hL2 | hL3 | ⟨PFin, BFin, hPDeg, hBSub, hBCard, hBAg, hFold3⟩
  · exact False.elim (hNoBad1 (Or.inl hL1))
  · exact False.elim (hNoBad2 (Or.inl hL2))
  · exact False.elim (hNoBad3 (Or.inl hL3))
  · have hPFinL : PFin ∈ L₀ := by
      dsimp only [L₀, dbRoundJohnsonList]; rw [mem_singleJohnsonList]
      refine ⟨hPDeg, hBCard.trans (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hBSub hx, hBAg x hx⟩)⟩
    have hpt3 : polyTable mOut (polyOfArrayExt5 rdFin.residual) =
        foldFirst (GoldilocksExt5.toModel rdFin.roundAlphas[2]!)
          (foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) PFin))) := by
      rw [← hFold3, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly]
    have hSumEq : whirClaimSum ts0.wt ts0.poly =
        whirClaimSum s3.wt3 (polyTable mOut (polyOfArrayExt5 rdFin.residual)) := by
      have haux : ∀ (a b : ℕ) (h : a = b) (w : (Fin a → Bool) → Fp5Model) (P : Fp5Model[X]),
          whirClaimSum (fun f : Fin b → Bool => w (f ∘ finCongr h)) (polyTable b P) =
            whirClaimSum w (polyTable a P) := by
        intro a b h; subst h; intros; rfl
      exact haux mOut ctx.fln hmeq s3.wt3 (polyOfArrayExt5 rdFin.residual)
    have hCl2 : s2.claim2 = whirClaimSum s2.wt2
        (foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) PFin))) := by
      by_contra hne
      refine hNoBad3 (Or.inr ⟨PFin, hPFinL, hne, ?_⟩)
      change s3.claim3 = whirClaimSum s3.wt3 _
      rw [← hpt3, ← hSumEq]; exact hTermCl
    have hCl1 : s1.claim1 = whirClaimSum s1.wt1 (foldFirst α0M (polyTable (mOut + 3) PFin)) := by
      by_contra hne; exact hNoBad2 (Or.inr ⟨PFin, hPFinL, hne, hCl2⟩)
    have hCl0 : eFinC.claim = whirClaimSum eFinC.wt (polyTable (mOut + 3) PFin) := by
      by_contra hne; exact hNoBad1 (Or.inr ⟨PFin, hPFinL, hne, hCl1⟩)
    rw [castRoundEntry_claim, whirClaimSum_castRoundEntry] at hCl0
    exact ⟨PFin, by dsimp only [L₀] at hPFinL; rwa [heFinCRoot] at hPFinL, hCl0⟩

/-- **Generalized Terminal Sumcheck Peel (`whirTermGenWithWeight_peel`, `F9 05`):** -/
private theorem whirTermGenWithWeight_peel
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGenWithWeight ctx em D)
    {stFin : Digest64} {ts0 : TermScState ctx.fln}
    {betaMask : GoldilocksExt5}
    {curIn : TwoCursor} {chIn : V7Challenger} {evalPoint : Array GoldilocksExt5}
    {claimIn : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {combRand : GoldilocksExt5} {allFolds : Array GoldilocksExt5}
    {glued : Array GluedClaim} {residual : Array GoldilocksExt5}
    (hStartDb : dbTermStartGenWithWeight ctx em D stFin = some ts0)
    (hmIn : ChMeta chIn (6 * ctx.numRounds + 1).toUInt64 stFin ByteArray.empty)
    (hPoly0 : ts0.poly = polyTable ctx.fln (polyOfArrayExt5 residual))
    (hCl0 : ts0.claim = GoldilocksExt5.toModel claimIn)
    (td : WhirTermWeightData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct em betaMask curIn chIn
      evalPoint claimIn baseOods combRand allFolds glued residual)
    (kt : TermWeightKeysInDbGen ctx.numRounds D ctx.pAct em betaMask curIn chIn evalPoint claimIn
      baseOods combRand allFolds glued residual td)
    (hWAlign : Multilinear.mleEval ts0.wt (arrayToFinExt5 ctx.fln td.tail) =
      GoldilocksExt5.toModel td.termW) :
    ts0.claim = whirClaimSum ts0.wt ts0.poly := by
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGenWithWeight ctx em D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDbFor ctx.numRounds D
  have hR6 := hctx.numRoundsLe6
  have hflnLe9 := hctx.flnLe9
  have hflnEq : ctx.pAct.logFinalPolyLen = ctx.fln := rfl
  let tailSuf : (j : ℕ) → Fin (ctx.fln - j) → Fp5Model := fun j i =>
    GoldilocksExt5.toModel td.tail[j + i.val]!
  let tsAt : (j : ℕ) → TermScState (ctx.fln - j) :=
    termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail
  have hFwd : ∀ j (hj : j ≤ ctx.fln),
      dbTermStateGenWithWeight ctx em D j (kt.chsSc ⟨j, by omega⟩).state = some (tsAt j) ∧
      ChMeta (kt.chsSc ⟨j, by omega⟩) ((6 * ctx.numRounds + 1).toUInt64 + j.toUInt64)
        (kt.chsSc ⟨j, by omega⟩).state ByteArray.empty ∧
      (tsAt j).claim = GoldilocksExt5.toModel (kt.sigmasSc ⟨j, by omega⟩) ∧
      Multilinear.mleEval (tsAt j).wt (tailSuf j) =
        Multilinear.mleEval ts0.wt (arrayToFinExt5 ctx.fln td.tail) ∧
      Multilinear.mleEval (tsAt j).poly (tailSuf j) =
        Multilinear.mleEval ts0.poly (arrayToFinExt5 ctx.fln td.tail) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) = 0 := Fin.ext rfl
      rw [h0, kt.hSc0.2.1, kt.hSc0.2.2.2.1]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold dbTermStateGenWithWeight; rw [hmIn.2.2.2.1, hStartDb]; rfl
      · simpa [hmIn.2.2.2.1] using hmIn
      · dsimp only [tsAt, termScStateAt]; rw [castTermScState_claim]; exact hCl0
      · dsimp only [tsAt, termScStateAt]; rw [mleEval_castTerm_wt]; congr 1; funext i
        simp [tailSuf, arrayToFinExt5]
      · dsimp only [tsAt, termScStateAt]; rw [mleEval_castTerm_poly]; congr 1; funext i
        simp [tailSuf, arrayToFinExt5]
    | succ j ih =>
      intro hj1
      have hj : j < ctx.fln := by omega
      obtain ⟨hDbPrev, hmPrev, hClPrev, hWtPrev, hPolyPrev⟩ := ih (by omega)
      let jf : Fin ctx.pAct.logFinalPolyLen := ⟨j, by omega⟩
      obtain ⟨ySc, yAbs, hDSc, hDAbs, hmNext⟩ := kt.hScDb jf
      obtain ⟨_, _, _, hsc_s, hsc_e⟩ := kt.hScStep jf
      have hcastEq : jf.castSucc = (⟨j, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      have hsuccEq : jf.succ = (⟨j + 1, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      rw [hcastEq] at hDAbs hsc_s hsc_e
      rw [hsuccEq] at hmNext hsc_s hsc_e
      have hStepR : (6 * ctx.numRounds + 1).toUInt64 + j.toUInt64 + 1 =
          (6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp; simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have hTermR : (6 * ctx.numRounds + 2 + j).toUInt64 =
          (6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp; simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have htn : ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64).toNat =
          6 * ctx.numRounds + 2 + j := by
        simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have hrAbs : isWhirAbsSqzRoundFor ctx.numRounds
          ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64) = true := by
        unfold isWhirAbsSqzRoundFor
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
        right; omega
      have hdSc : H.hashBytes .whirSumcheck (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)) = ySc 0 :=
        whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDSc
      have hPreSc := dbPreimageSc_of_noCol hNoCol hDSc
      have hmObs : ChMeta (observeTaggedWith H (kt.chsSc ⟨j, by omega⟩) .whirSumcheck
            (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)))
          ((6 * ctx.numRounds + 1).toUInt64 + j.toUInt64) (kt.chsSc ⟨j, by omega⟩).state
          (digest64Bytes (ySc 0)) := by
        unfold observeTaggedWith; rw [hdSc]; exact observeDigest64_meta_empty hmPrev (ySc 0)
      obtain ⟨_, hal⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hmObs
        (by rw [digest64Bytes_size]; decide) (hStepR.symm ▸ hrAbs)
        (absorbMsg_digest64_size_le (((6 * ctx.numRounds + 1).toUInt64 + j.toUInt64) + 1) _ _)
        (by rw [hStepR]; exact hDAbs)
      have hNoTermBad : ¬ whirTermBadAtGenWithWeight ctx em D j
          (kt.chsSc ⟨j, by omega⟩).state (digest64Bytes (ySc 0)) yAbs := by
        intro hb
        refine hNoKey _ yAbs hDAbs (Or.inl ⟨_, (6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64,
          (kt.chsSc ⟨j, by omega⟩).state, digest64Bytes (ySc 0), rfl,
          by simp only [jf, BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)))))))))⟩)
        have hsub : ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64).toNat -
            (6 * ctx.numRounds + 2) = j := by omega
        rwa [hsub]
      have hNoHit : ¬ xofHit1 (xofWords fun i : Fin 24 => yAbs i.succ) fun αM =>
          let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) (tsAt j)
          scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X]) (fun _ => ts.poly) ts.wt
            ts.claim (GoldilocksExt5.toModel (kt.c0s jf)) (GoldilocksExt5.toModel (kt.c2s jf)) αM :=
        fun hh => hNoTermBad ⟨hj, ySc 0, tsAt j, kt.c0s jf, kt.c2s jf,
          decodeDigest64_digest64Bytes _, hDbPrev, hPreSc, hh⟩
      obtain ⟨p, x, hsc, _⟩ := xofHit1_not_elim hNoHit
      have hαEq := (sampleChallengeExt5With_eq_of_aligned_some hal hsc hsc_s).1
      have hNextDb : dbTermStateGenWithWeight ctx em D (j + 1) (yAbs 0) = some (tsAt (j + 1)) := by
        unfold dbTermStateGenWithWeight
        rw [dite_eq_left hj, dbAbsorbInfo_of_noCol hNoCol hDAbs, Option.bind_some]; dsimp only [jf]
        rw [hTermR, ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
          hDbPrev, Option.bind_some, hPreSc, Option.bind_some]
        rw [hsc, Option.map_some]; dsimp only; rw [← hαEq]
        dsimp only [jf]
        rw [show tsAt (j + 1) = _ from termScStateAt_succ ts0 kt.c0s kt.c2s td.tail hj]
        rfl
      have hConsPt :
          Fin.cons (GoldilocksExt5.toModel td.tail[j]!) (tailSuf (j + 1)) ∘
            finCongr (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) =
          tailSuf j := by
        funext i; dsimp only [Function.comp_apply]
        generalize hhi : finCongr (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) i = hi
        revert hhi
        refine Fin.cases (fun hhi => ?_) (fun i' hhi => ?_) hi
        · have hi0 : i.val = 0 := by simpa using congrArg Fin.val hhi
          simp [tailSuf, hi0]
        · have hiS : i.val = i'.val + 1 := by simpa using congrArg Fin.val hhi
          simp only [Fin.cons_succ, tailSuf, hiS]
          rw [show j + 1 + i'.val = j + (i'.val + 1) by omega]
      have hTsSucc : tsAt (j + 1) =
          termScStepOpt (castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) (tsAt j))
            (kt.c0s ⟨j, hj⟩) (kt.c2s ⟨j, hj⟩) td.tail[j]! :=
        termScStateAt_succ ts0 kt.c0s kt.c2s td.tail hj
      refine ⟨by rw [hmNext.2.2.2.1]; exact hNextDb,
        by rw [hmNext.2.2.2.1]; exact hmNext, ?_, ?_, ?_⟩
      · rw [hTsSucc]; unfold termScStepOpt; dsimp only
        rw [castTermScState_claim, hClPrev, hsc_e, sumcheckEvalDeg2_refines]
      · rw [hTsSucc, termScStepOpt_mleEval_wt, mleEval_castTerm_wt, hConsPt]; exact hWtPrev
      · rw [hTsSucc, termScStepOpt_mleEval_poly, mleEval_castTerm_poly, hConsPt]; exact hPolyPrev
  have hBase : (tsAt ctx.fln).claim = whirClaimSum (tsAt ctx.fln).wt (tsAt ctx.fln).poly := by
    obtain ⟨_, _, hClF, hWtF, hPolyF⟩ := hFwd ctx.fln le_rfl
    have hLast : (⟨ctx.fln, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) =
        Fin.last ctx.pAct.logFinalPolyLen := Fin.ext hflnEq.symm
    rw [hLast, kt.hSc0.2.2.2.2] at hClF
    have h0mle : ∀ (f : (Fin (ctx.fln - ctx.fln) → Bool) → Fp5Model)
        (pt : Fin (ctx.fln - ctx.fln) → Fp5Model),
        Multilinear.mleEval f pt = f (fun i => absurd i.isLt (by omega)) := fun f pt => by
      let _ : Unique (Fin (ctx.fln - ctx.fln) → Bool) :=
        { default := fun i => absurd i.isLt (by omega),
          uniq := fun g => funext fun i => absurd i.isLt (by omega) }
      unfold Multilinear.mleEval eqPoly
      rw [Fintype.sum_unique]
      have hemp : (Finset.univ : Finset (Fin (ctx.fln - ctx.fln))) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i _ => absurd i.isLt (by omega)
      rw [hemp, Finset.prod_empty, mul_one]; rfl
    have h0sum : whirClaimSum (tsAt ctx.fln).wt (tsAt ctx.fln).poly =
        (tsAt ctx.fln).wt (fun i => absurd i.isLt (by omega)) *
        (tsAt ctx.fln).poly (fun i => absurd i.isLt (by omega)) := by
      let _ : Unique (Fin (ctx.fln - ctx.fln) → Bool) :=
        { default := fun i => absurd i.isLt (by omega),
          uniq := fun g => funext fun i => absurd i.isLt (by omega) }
      unfold whirClaimSum; rw [Fintype.sum_unique]; rfl
    have hResEval := mleEval_refines td.hresEval
    have hPolyEval : Multilinear.mleEval ts0.poly (arrayToFinExt5 ctx.fln td.tail) =
        GoldilocksExt5.toModel td.resEval := by
      rw [hPoly0, hResEval.2]
      have hcong : ∀ (a b : ℕ) (h : a = b) (P : Fp5Model[X]) (u : Fin a → Fp5Model) (v : Fin b → Fp5Model),
          (∀ i : Fin a, u i = v (finCongr h i)) →
          Multilinear.mleEval (polyTable a P) u = Multilinear.mleEval (polyTable b P) v := by
        intro a b h; subst h; intro P u v huv; congr 1; funext i; exact huv i
      exact hcong ctx.fln td.tail.size kt.hTailSz.symm _ _ _ fun i => by
        simp [arrayToFinExt5, getElem!_pos td.tail i.val (by rw [kt.hTailSz]; exact i.isLt)]
        rfl
    rw [h0mle] at hWtF hPolyF
    rw [h0sum, hWtF, hPolyF, hWAlign, hPolyEval, hClF, td.hcheck]
    change GoldilocksExt5.toModel (td.termW * td.resEval) = _
    exact GoldilocksExt5.toModel_mul _ _
  have hBwd : ∀ d (hd : d ≤ ctx.fln),
      (tsAt (ctx.fln - d)).claim = whirClaimSum (tsAt (ctx.fln - d)).wt (tsAt (ctx.fln - d)).poly := by
    intro d
    induction d with
    | zero => intro _; simpa using hBase
    | succ d ih =>
      intro hd
      set j := ctx.fln - (d + 1)
      have hj : j < ctx.fln := by omega
      have hj1 : j + 1 = ctx.fln - d := by omega
      have hNext := ih (by omega)
      rw [← hj1] at hNext
      obtain ⟨hDbPrev, hmPrev, _, _, _⟩ := hFwd j (by omega)
      let jf : Fin ctx.pAct.logFinalPolyLen := ⟨j, by omega⟩
      obtain ⟨ySc, yAbs, hDSc, hDAbs, _⟩ := kt.hScDb jf
      obtain ⟨_, _, _, hsc_s, _⟩ := kt.hScStep jf
      have hcastEq : jf.castSucc = (⟨j, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      have hsuccEq : jf.succ = (⟨j + 1, by omega⟩ : Fin (ctx.pAct.logFinalPolyLen + 1)) := Fin.ext rfl
      rw [hcastEq] at hDAbs hsc_s; rw [hsuccEq] at hsc_s
      have hStepR : (6 * ctx.numRounds + 1).toUInt64 + j.toUInt64 + 1 =
          (6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp; simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have htn : ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64).toNat =
          6 * ctx.numRounds + 2 + j := by
        simp [Nat.toUInt64, UInt64.toNat_add]; omega
      have hrAbs : isWhirAbsSqzRoundFor ctx.numRounds
          ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64) = true := by
        unfold isWhirAbsSqzRoundFor
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
        right; omega
      have hdSc : H.hashBytes .whirSumcheck (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)) = ySc 0 :=
        whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDSc
      have hPreSc := dbPreimageSc_of_noCol hNoCol hDSc
      have hmObs : ChMeta (observeTaggedWith H (kt.chsSc ⟨j, by omega⟩) .whirSumcheck
            (encodeSumcheckRound (kt.c0s jf) (kt.c2s jf)))
          ((6 * ctx.numRounds + 1).toUInt64 + j.toUInt64) (kt.chsSc ⟨j, by omega⟩).state
          (digest64Bytes (ySc 0)) := by
        unfold observeTaggedWith; rw [hdSc]; exact observeDigest64_meta_empty hmPrev (ySc 0)
      obtain ⟨_, hal⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hmObs
        (by rw [digest64Bytes_size]; decide) (hStepR.symm ▸ hrAbs)
        (absorbMsg_digest64_size_le (((6 * ctx.numRounds + 1).toUInt64 + j.toUInt64) + 1) _ _)
        (by rw [hStepR]; exact hDAbs)
      have hNoTermBad : ¬ whirTermBadAtGenWithWeight ctx em D j
          (kt.chsSc ⟨j, by omega⟩).state (digest64Bytes (ySc 0)) yAbs := by
        intro hb
        refine hNoKey _ yAbs hDAbs (Or.inl ⟨_, (6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64,
          (kt.chsSc ⟨j, by omega⟩).state, digest64Bytes (ySc 0), rfl,
          by simp only [jf, BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)))))))))⟩)
        have hsub : ((6 * ctx.numRounds + 1).toUInt64 + (j + 1).toUInt64).toNat -
            (6 * ctx.numRounds + 2) = j := by omega
        rwa [hsub]
      let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) (tsAt j)
      have hNoHit : ¬ xofHit1 (xofWords fun i : Fin 24 => yAbs i.succ) fun αM =>
          scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X]) (fun _ => ts.poly) ts.wt
            ts.claim (GoldilocksExt5.toModel (kt.c0s jf)) (GoldilocksExt5.toModel (kt.c2s jf)) αM :=
        fun hh => hNoTermBad ⟨hj, ySc 0, tsAt j, kt.c0s jf, kt.c2s jf,
          decodeDigest64_digest64Bytes _, hDbPrev, hPreSc, hh⟩
      obtain ⟨p, x, hsc, hNoSc'⟩ := xofHit1_not_elim hNoHit
      have hαEq := (sampleChallengeExt5With_eq_of_aligned_some hal hsc hsc_s).1
      have hNoSc : ¬ scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X])
          (fun _ => ts.poly) ts.wt ts.claim
          (GoldilocksExt5.toModel (kt.c0s jf)) (GoldilocksExt5.toModel (kt.c2s jf))
          (GoldilocksExt5.toModel td.tail[j]!) := by rw [hαEq]; exact hNoSc'
      have hTsSucc := termScStateAt_succ ts0 kt.c0s kt.c2s td.tail hj
      change (termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail (j + 1)).claim =
        whirClaimSum (termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail (j + 1)).wt
          (termScStateAt ctx.fln ts0 kt.c0s kt.c2s td.tail (j + 1)).poly at hNext
      rw [hTsSucc] at hNext
      unfold termScStepOpt at hNext
      have htsEq : ts.claim = whirClaimSum ts.wt ts.poly := by
        by_contra hne; exact hNoSc ⟨0, Finset.mem_singleton_self 0, hne, hNext⟩
      dsimp only [ts] at htsEq
      rwa [castTermScState_claim, whirClaimSum_castTerm] at htsEq
  have h0 := hBwd ctx.fln le_rfl
  rw [Nat.sub_self] at h0
  dsimp only [tsAt, termScStateAt] at h0
  rwa [castTermScState_claim, whirClaimSum_castTerm] at h0

/-- **Unified Inductive Peel across Rounds `r .. R - 1` + Terminal Sumcheck (`WithWeight`, `F9 05`):** -/
private theorem whirInterChainGenWithWeight_peel
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGenWithWeight ctx em D)
    {evalPoint : Array GoldilocksExt5}
    (hevalSz : evalPoint.size = ctx.m0)
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} {combRand betaMask : GoldilocksExt5}
    {bg zookRho : GoldilocksExt5}
    {rFin : ℕ} (hrFinEq : rFin = ctx.numRounds - 1)
    {curEnd : TwoCursor} {chEnd : V7Challenger} {claimEnd : GoldilocksExt5} {rootEnd : Digest64}
    {foldsEnd : Array GoldilocksExt5} {gluedEnd : Array GluedClaim}
    (rdFin : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct rFin
      curEnd chEnd claimEnd rootEnd (ctx.rcAt rFin).numQueries)
    (td : WhirTermWeightData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct em betaMask rdFin.c5 rdFin.t5
      evalPoint rdFin.claimOut baseOods combRand (foldsEnd ++ rdFin.roundAlphas) gluedEnd rdFin.residual)
    (kFin : FinalRoundKeysInDbGen ctx.numRounds rFin D ctx.pAct curEnd chEnd claimEnd rootEnd
      (ctx.rcAt rFin).numQueries rdFin)
    (kTerm : TermWeightKeysInDbGen ctx.numRounds D ctx.pAct em betaMask rdFin.c5 rdFin.t5 evalPoint
      rdFin.claimOut baseOods combRand (foldsEnd ++ rdFin.roundAlphas) gluedEnd rdFin.residual td)
    {r rem : ℕ} {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5}
    {rootIn : Digest64} {foldsIn : Array GoldilocksExt5} {gluedIn : Array GluedClaim}
    (chain : WhirInterChain (whirOracleOfDbFor ctx.numRounds D) ctx.pAct bg (some zookRho)
      (fun k => (ctx.rcAt k).numQueries) r rem curIn chIn claimIn rootIn foldsIn gluedIn
      curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd)
    (kChain : InterChainKeysInDbGen ctx.numRounds D ctx.pAct bg (some zookRho)
      (fun k => (ctx.rcAt k).numQueries) chain)
    (hr1 : 1 ≤ r) (hsum : r + rem = ctx.numRounds - 1)
    (hFoldsSz : foldsIn.size = 3 * r)
    {stIn : Digest64} {eIn : RoundEntryState (ctx.mAt r)}
    (heInDb : dbRoundEntryGenWithWeight ctx em r D stIn = some eIn)
    (hmIn : ChMeta chIn (6 * r + 2).toUInt64 stIn ByteArray.empty)
    (heInRoot : eIn.root = rootIn)
    (hclIn : eIn.claim = GoldilocksExt5.toModel claimIn)
    (hWtAlign :
      let fullPoint := (foldsEnd ++ rdFin.roundAlphas) ++ td.tail
      let suf (o k : ℕ) : Fin k → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[o + i.val]!
      let glTerm (g : GluedClaim) : Fp5Model :=
        GoldilocksExt5.toModel g.scalar *
          GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval g.point
            (fullPoint.extract g.foldStart fullPoint.size))
      Multilinear.mleEval eIn.wt (suf (3 * r) (ctx.mAt r)) =
        GoldilocksExt5.toModel td.baseW + ∑ i : Fin gluedIn.size, glTerm gluedIn[i.val]) :
    ∃ PIn ∈ dbRoundJohnsonList D ctx.pAct r (ctx.rcAt r) eIn.root,
      eIn.claim = whirClaimSum eIn.wt (polyTable (ctx.mAt r) PIn) := by
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  revert rdFin td kFin kTerm hr1 hsum hFoldsSz stIn eIn heInDb hmIn heInRoot hclIn hWtAlign
  induction kChain with
  | @nil r cur ch claim root folds glued =>
    intro rdFin td kFin kTerm hr1 hsum hFoldsSz stIn eIn heInDb hmIn heInRoot hclIn hWtAlign
    have hrEq : r = ctx.numRounds - 1 := by omega
    subst hrEq
    have hRge2 := hctx.numRoundsGe2
    let fullPoint := (folds ++ rdFin.roundAlphas) ++ td.tail
    let suf (o k : ℕ) : Fin k → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[o + i.val]!
    have hmIn' : ChMeta ch (6 * rFin + 2).toUInt64 stIn ByteArray.empty := by
      rw [hrFinEq]; exact hmIn
    obtain ⟨ts0, hStartDb, hMleTs0, hPoly0, hCl0, hPeelFin⟩ :=
      whirFinalRoundGenWithWeight_step hctx hNoBad hrFinEq heInDb hmIn' heInRoot hclIn rdFin kFin
    have hWAlignTerm : Multilinear.mleEval ts0.wt (arrayToFinExt5 ctx.fln td.tail) =
        GoldilocksExt5.toModel td.termW := by
      have hglRef := (evalGluedWeight_refines td.htermW).2
      rw [hglRef, ← hWtAlign]
      rw [hMleTs0, mleEval_foldFirst3, mleEval_castRoundEntry]
      have hfpFin : ∀ t (ht : t < 3), fullPoint[3 * (ctx.numRounds - 1) + t]! = rdFin.roundAlphas[t]! := fun t ht => by
        dsimp only [fullPoint]
        rw [arr_getElem!_append_left (folds ++ rdFin.roundAlphas) td.tail
              (by rw [Array.size_append, hFoldsSz, kFin.hScLen]; omega),
            arr_getElem!_append_right folds rdFin.roundAlphas (by omega)
              (by rw [hFoldsSz, kFin.hScLen]; omega)]
        simp [hFoldsSz]
      have hTailSuf : arrayToFinExt5 ctx.fln td.tail ∘
          finCongr (by unfold WhirQromGenCtx.mAt; omega : ctx.mAt ((ctx.numRounds - 1) + 1) = ctx.fln) =
          suf (3 * (ctx.numRounds - 1) + 3) (ctx.mAt ((ctx.numRounds - 1) + 1)) := by
        funext i; dsimp only [Function.comp_apply, arrayToFinExt5, suf, fullPoint]
        have hszFR : (folds ++ rdFin.roundAlphas).size = 3 * (ctx.numRounds - 1) + 3 := by
          rw [Array.size_append, hFoldsSz, kFin.hScLen]
        have hiLt : i.val < ctx.fln := by
          have := i.isLt; unfold WhirQromGenCtx.mAt at this; omega
        rw [arr_getElem!_append_right (folds ++ rdFin.roundAlphas) td.tail
          (by omega) (by rw [hszFR, kTerm.hTailSz]; exact Nat.add_lt_add_left hiLt _)]
        simp [hszFR]
      rw [hTailSuf, ← hfpFin 0 (by decide), ← hfpFin 1 (by decide), ← hfpFin 2 (by decide),
        arr_getElem!_suf_cons3]
      congr 1
    have hTermEq := whirTermGenWithWeight_peel hctx hNoBad hStartDb kFin.hMetaOut hPoly0 hCl0
      td kTerm hWAlignTerm
    exact hPeelFin hTermEq
  | @cons r rem cur ch claim root folds glued curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd
      rd rest kd kRest ih =>
    intro rdFin td kFin kTerm hr1 hsum hFoldsSz stIn eIn heInDb hmIn heInRoot hclIn hWtAlign
    have hkNext : r + 1 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
    have hkLt : r < ctx.numRounds := by omega
    let fullPoint := (foldsEnd ++ rdFin.roundAlphas) ++ td.tail
    have hfpSz : fullPoint.size = ctx.m0 := td.hfullSz.trans hevalSz
    let suf (o k : ℕ) : Fin k → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[o + i.val]!
    let glTerm (g : GluedClaim) : Fp5Model :=
      GoldilocksExt5.toModel g.scalar *
        GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval g.point
          (fullPoint.extract g.foldStart fullPoint.size))
    obtain ⟨eOut, qPts, heOutDb, heOutRoot, heOutCl, heOutWt, hqPts, hoSz, hfqSz, hPeelStep⟩ :=
      whirInterRoundGenWithWeight_step hctx hNoBad hr1 hkNext heInDb hmIn heInRoot hclIn rd kd
    have hNextR : (6 * r + 2).toUInt64 + 6 = (6 * (r + 1) + 2).toUInt64 := by
      apply UInt64.toNat_inj.mp; have := hctx.numRoundsLe6
      simp [Nat.toUInt64, UInt64.toNat_add]; omega
    have hmNext : ChMeta rd.t6 (6 * (r + 1) + 2).toUInt64 (kd.yAbsPow 0) ByteArray.empty := by
      rw [← hNextR]; exact kd.hMetaOut
    have hFoldsNext : (folds ++ rd.roundAlphas).size = 3 * (r + 1) := by
      have h1 : (folds ++ rd.roundAlphas).size = folds.size + rd.roundAlphas.size := Array.size_append
      have h2 := kd.hScLen
      omega
    have hWtNext : Multilinear.mleEval eOut.wt (suf (3 * (r + 1)) (ctx.mAt (r + 1))) =
        GoldilocksExt5.toModel td.baseW +
          ∑ i : Fin (glued ++ rd.gluedAdded).size, glTerm (glued ++ rd.gluedAdded)[i.val] := by
      obtain ⟨fTail, _, hfEq, _⟩ := whirInterChain_exists_suffix rest
      have hfpRd : ∀ t (ht : t < 3), fullPoint[3 * r + t]! = rd.roundAlphas[t]! := fun t ht => by
        dsimp only [fullPoint]
        have hlt2 : 3 * r + t < foldsEnd.size := by
          have h1 : ((folds ++ rd.roundAlphas) ++ fTail).size =
              (folds ++ rd.roundAlphas).size + fTail.size := Array.size_append
          rw [hfEq]; omega
        have hlt1 : 3 * r + t < (foldsEnd ++ rdFin.roundAlphas).size := by
          have h1 : (foldsEnd ++ rdFin.roundAlphas).size = foldsEnd.size + rdFin.roundAlphas.size :=
            Array.size_append
          omega
        have hsc3 := kd.hScLen
        rw [arr_getElem!_append_left (foldsEnd ++ rdFin.roundAlphas) td.tail hlt1,
            arr_getElem!_append_left foldsEnd rdFin.roundAlphas hlt2,
            hfEq,
            arr_getElem!_append_left (folds ++ rd.roundAlphas) fTail (by omega),
            arr_getElem!_append_right folds rd.roundAlphas (by omega) (by omega)]
        simp [hFoldsSz]
      have hFoldSzFull : 3 * (r + 1) + ctx.mAt (r + 1) = fullPoint.size := by
        rw [hfpSz]; unfold WhirQromGenCtx.m0 WhirQromGenCtx.mAt; omega
      have hGlRd := gluedRound_sum_eq_at (m := ctx.mAt (r + 1)) rd
        (by omega : folds.size + ctx.pAct.foldingFactor = 3 * (r + 1))
        fullPoint hFoldSzFull hoSz hfqSz qPts hqPts
      rw [heOutWt, mleEval_whirWeightShift, mleEval_foldFirst3, mleEval_castRoundEntry]
      have h3r3 : 3 * (r + 1) = 3 * r + 3 := by omega
      have hFoldBack :
          Multilinear.mleEval eIn.wt
            ((Fin.cons (GoldilocksExt5.toModel rd.roundAlphas[0]!)
              (Fin.cons (GoldilocksExt5.toModel rd.roundAlphas[1]!)
                (Fin.cons (GoldilocksExt5.toModel rd.roundAlphas[2]!)
                  (suf (3 * (r + 1)) (ctx.mAt (r + 1)))))) ∘
              finCongr (WhirQromGenCtx.OK.mAt_step hkLt)) =
          Multilinear.mleEval eIn.wt (suf (3 * r) (ctx.mAt r)) := by
        rw [h3r3, ← hfpRd 0 (by decide), ← hfpRd 1 (by decide), ← hfpRd 2 (by decide),
          arr_getElem!_suf_cons3]
        congr 1
      rw [hFoldBack, hWtAlign, fin_sum_append_arr (f := glTerm)]
      dsimp only [glTerm, suf]
      rw [hGlRd]; ring
    exact hPeelStep (ih rdFin td kFin kTerm (by omega) (by omega) hFoldsNext heOutDb hmNext
      heOutRoot heOutCl hWtNext)

private theorem whirCoreGenWithWeight_implies_r1Entry
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGenWithWeight ctx em D)
    (hevalSz : (ctx.evalPointArr.push em.msbCoord).size = ctx.m0)
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} (hboSz : baseOods.size = 2)
    {combRand betaMask : GoldilocksExt5}
    {curInit : TwoCursor} {chInit : V7Challenger} {claimInit : GoldilocksExt5}
    {root0 : Digest64} {bg zookRho : GoldilocksExt5}
    {curMid : TwoCursor} {chMid : V7Challenger} {claimMid : GoldilocksExt5} {rootMid : Digest64}
    {foldsMid : Array GoldilocksExt5} {gluedMid : Array GluedClaim}
    {rFin : ℕ} (hrFinEq : rFin = ctx.numRounds - 1)
    {rd0 : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct 0 curInit chInit
      claimInit root0 bg (some zookRho) (ctx.rcAt 0).numQueries
      ((#[] : Array GoldilocksExt5).size + ctx.pAct.foldingFactor)}
    {rest : WhirInterChain (whirOracleOfDbFor ctx.numRounds D) ctx.pAct bg (some zookRho)
      (fun k => (ctx.rcAt k).numQueries) 1 (ctx.numRounds - 2) rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot
      (#[] ++ rd0.roundAlphas) (#[] ++ rd0.gluedAdded) curMid chMid claimMid rootMid foldsMid gluedMid}
    (rdFin : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct rFin
      curMid chMid claimMid rootMid (ctx.rcAt rFin).numQueries)
    (td : WhirTermWeightData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct em betaMask rdFin.c5 rdFin.t5
      (ctx.evalPointArr.push em.msbCoord) rdFin.claimOut baseOods combRand
      (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual)
    (k0 : InterRoundKeysInDbGen ctx.numRounds D ctx.pAct 0 2 curInit chInit claimInit root0 bg
      (some zookRho) (ctx.rcAt 0).numQueries
      ((#[] : Array GoldilocksExt5).size + ctx.pAct.foldingFactor) rd0)
    (kRest : InterChainKeysInDbGen ctx.numRounds D ctx.pAct bg (some zookRho)
      (fun k => (ctx.rcAt k).numQueries) rest)
    (kFin : FinalRoundKeysInDbGen ctx.numRounds rFin D ctx.pAct curMid chMid claimMid rootMid
      (ctx.rcAt rFin).numQueries rdFin)
    (kTerm : TermWeightKeysInDbGen ctx.numRounds D ctx.pAct em betaMask rdFin.c5 rdFin.t5
      (ctx.evalPointArr.push em.msbCoord) rdFin.claimOut baseOods combRand
      (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual td)
    {e1 : RoundEntryState ctx.m1} {qPts0 : Fin (ctx.rcAt 0).numQueries → Fp5Model}
    (he1Db : dbRoundEntryGenWithWeight ctx em 1 D (k0.yAbsPow 0) = some e1)
    (he1Root : e1.root = rd0.nextRoot)
    (he1Cl : e1.claim = GoldilocksExt5.toModel rd0.claimOut)
    (he1Wt : e1.wt = whirWeightShift
      (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[2]!)
        (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[1]!)
          (foldFirst (GoldilocksExt5.toModel rd0.roundAlphas[0]!)
            (whirWeight0WithMask (ctx.evalPtWithMsb3 (by have := hctx.numRoundsGe2; omega) em.msbCoord)
              em.msbWeights (GoldilocksExt5.toModel betaMask)
              (GoldilocksExt5.toModel combRand)
              (GoldilocksExt5.toModel (baseOods[0]!).1)
              (GoldilocksExt5.toModel (baseOods[1]!).1)))))
      (GoldilocksExt5.toModel rd0.shiftRand)
      (GoldilocksExt5.toModel (rd0.nextOod[0]!).1)
      (GoldilocksExt5.toModel (rd0.nextOod[1]!).1) qPts0)
    (hq0 : ∀ j, qPts0 j = GoldilocksExt5.toModel (rd0.foldedQueries[j.val]!).1)
    (ho0 : rd0.nextOod.size = 2) (hfq0 : rd0.foldedQueries.size = (ctx.rcAt 0).numQueries) :
    ∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) e1.root,
      e1.claim = whirClaimSum e1.wt (polyTable ctx.m1 P₁) := by
  have hRge2 := hctx.numRoundsGe2
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  let extPtArr := ctx.evalPointArr.push em.msbCoord
  let fullPoint := (foldsMid ++ rdFin.roundAlphas) ++ td.tail
  have hfpSz : fullPoint.size = ctx.m0 := td.hfullSz.trans hevalSz
  let suf (o k : ℕ) : Fin k → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[o + i.val]!
  let glTerm (g : GluedClaim) : Fp5Model :=
    GoldilocksExt5.toModel g.scalar *
      GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval g.point
        (fullPoint.extract g.foldStart fullPoint.size))
  have hm0Ge1 : 1 ≤ ctx.m0 := by unfold WhirQromGenCtx.m0 WhirQromGenCtx.mAt; omega
  have hm0Le65 : ctx.m0 ≤ 65 := by
    have := hctx.flnLe9; have := hctx.numRoundsLe6
    unfold WhirQromGenCtx.m0 WhirQromGenCtx.mAt; omega
  have hWt1 : Multilinear.mleEval e1.wt (suf 3 ctx.m1) =
      GoldilocksExt5.toModel td.baseW +
        ∑ i : Fin (#[] ++ rd0.gluedAdded).size, glTerm (#[] ++ rd0.gluedAdded)[i.val] := by
    obtain ⟨fTail, _, hfEq, _⟩ := whirInterChain_exists_suffix rest
    have hfp0 : ∀ t (ht : t < 3), fullPoint[t]! = rd0.roundAlphas[t]! := fun t ht => by
      dsimp only [fullPoint]
      rw [arr_getElem!_append_left (foldsMid ++ rdFin.roundAlphas) td.tail
            (by rw [Array.size_append, hfEq, Array.size_append, Array.empty_append, k0.hScLen]; omega),
          arr_getElem!_append_left foldsMid rdFin.roundAlphas
            (by rw [hfEq, Array.size_append, Array.empty_append, k0.hScLen]; omega),
          hfEq, Array.empty_append,
          arr_getElem!_append_left rd0.roundAlphas fTail (by rw [k0.hScLen]; omega)]
    have heqRef := eqEval_refines td.heq
    have hfp0Sz : 0 + ctx.m0 = fullPoint.size := by omega
    have hbaseW : GoldilocksExt5.toModel td.baseW =
        eqPoly (ctx.evalPtWithMsb em.msbCoord) (arrayToFinExt5 ctx.m0 fullPoint) +
        GoldilocksExt5.toModel betaMask * GoldilocksExt5.toModel td.sparseW +
        GoldilocksExt5.toModel combRand *
          (∏ j : Fin ctx.m0, (((1 : Fp5Model) - arrayToFinExt5 ctx.m0 fullPoint j) +
            arrayToFinExt5 ctx.m0 fullPoint j *
              (GoldilocksExt5.toModel (baseOods[0]!).1) ^ (2 ^ j.val))) +
        (GoldilocksExt5.toModel combRand) ^ 2 *
          (∏ j : Fin ctx.m0, (((1 : Fp5Model) - arrayToFinExt5 ctx.m0 fullPoint j) +
            arrayToFinExt5 ctx.m0 fullPoint j *
              (GoldilocksExt5.toModel (baseOods[1]!).1) ^ (2 ^ j.val))) := by
      rw [td.hbaseW, heqRef.2]
      have hextSz : extPtArr.size = ctx.m0 := hevalSz
      have heqPt : eqPoly (fun i : Fin extPtArr.size => GoldilocksExt5.toModel extPtArr[i.val])
          (fun i : Fin extPtArr.size => GoldilocksExt5.toModel (fullPoint[i.val]'(by omega))) =
          eqPoly (ctx.evalPtWithMsb em.msbCoord) (arrayToFinExt5 ctx.m0 fullPoint) := by
        unfold eqPoly WhirQromGenCtx.evalPtWithMsb arrayToFinExt5
        rw [← Equiv.prod_comp (finCongr hextSz.symm)]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [finCongr_apply, Fin.val_cast,
          getElem!_pos (ctx.evalPointArr.push em.msbCoord) i.val (by omega),
          getElem!_pos fullPoint i.val (by omega)]
        rfl
      have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
      have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
      have hboSum : ∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval baseOods[i.val].1 fullPoint) =
          GoldilocksExt5.toModel combRand *
            (∏ j : Fin ctx.m0, (((1 : Fp5Model) - arrayToFinExt5 ctx.m0 fullPoint j) +
              arrayToFinExt5 ctx.m0 fullPoint j *
                (GoldilocksExt5.toModel (baseOods[0]!).1) ^ (2 ^ j.val))) +
          (GoldilocksExt5.toModel combRand) ^ 2 *
            (∏ j : Fin ctx.m0, (((1 : Fp5Model) - arrayToFinExt5 ctx.m0 fullPoint j) +
              arrayToFinExt5 ctx.m0 fullPoint j *
                (GoldilocksExt5.toModel (baseOods[1]!).1) ^ (2 ^ j.val))) := by
        rw [← Equiv.sum_comp (finCongr hboSz.symm), Fin.sum_univ_two]
        simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, hbo0E, hbo1E]
        have hexAll : fullPoint = fullPoint.extract 0 fullPoint.size := by
          apply Array.ext
          · simp
          · intro i hi1 hi2; simp
        conv_lhs => rw [hexAll]
        rw [univW_extract_eq fullPoint 0 ctx.m0 hfp0Sz, univW_extract_eq fullPoint 0 ctx.m0 hfp0Sz]
        simp only [Nat.zero_add, arrayToFinExt5]
      rw [heqPt, hboSum]; ring
    have hfp1Sz' : 3 + ctx.m1 = fullPoint.size := by
      rw [hfpSz]; unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega
    have hGl0 := gluedRound_sum_eq_at (m := ctx.m1) rd0 (by simp [hk3Act]) fullPoint hfp1Sz' ho0 hfq0 qPts0 hq0
    rw [he1Wt, mleEval_whirWeightShift, mleEval_foldFirst3,
      ← hfp0 0 (by decide), ← hfp0 1 (by decide), ← hfp0 2 (by decide)]
    have hcons0 := arr_getElem!_suf_cons3 fullPoint 0 ctx.m1
    simp only [Nat.zero_add] at hcons0
    rw [hcons0]
    have hm13 : ctx.m1 + 3 = ctx.m0 := by unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega
    have hWtCast :
        Multilinear.mleEval
          (whirWeight0WithMask (ctx.evalPtWithMsb3 (by omega) em.msbCoord) em.msbWeights
            (GoldilocksExt5.toModel betaMask) (GoldilocksExt5.toModel combRand)
            (GoldilocksExt5.toModel (baseOods[0]!).1) (GoldilocksExt5.toModel (baseOods[1]!).1))
          (fun i : Fin (ctx.m1 + 3) => GoldilocksExt5.toModel fullPoint[i.val]!) =
        Multilinear.mleEval
          (whirWeight0WithMask (ctx.evalPtWithMsb em.msbCoord) em.msbWeights
            (GoldilocksExt5.toModel betaMask) (GoldilocksExt5.toModel combRand)
            (GoldilocksExt5.toModel (baseOods[0]!).1) (GoldilocksExt5.toModel (baseOods[1]!).1))
          (arrayToFinExt5 ctx.m0 fullPoint) := by
      have haux : ∀ (a b : ℕ) (h : a = b) (eA : Fin a → Fp5Model) (eB : Fin b → Fp5Model)
          (sA : Fin a → Fp5Model) (sB : Fin b → Fp5Model),
          (∀ i : Fin a, eA i = eB (finCongr h i)) →
          (∀ i : Fin a, sA i = sB (finCongr h i)) →
          Multilinear.mleEval
            (whirWeight0WithMask eA em.msbWeights (GoldilocksExt5.toModel betaMask)
              (GoldilocksExt5.toModel combRand) (GoldilocksExt5.toModel (baseOods[0]!).1)
              (GoldilocksExt5.toModel (baseOods[1]!).1)) sA =
          Multilinear.mleEval
            (whirWeight0WithMask eB em.msbWeights (GoldilocksExt5.toModel betaMask)
              (GoldilocksExt5.toModel combRand) (GoldilocksExt5.toModel (baseOods[0]!).1)
              (GoldilocksExt5.toModel (baseOods[1]!).1)) sB := by
        intro a b h; subst h; intro eA eB sA sB he hs
        have heEq : eA = eB := funext he
        have hsEq : sA = sB := funext hs
        rw [heEq, hsEq]
      exact haux (ctx.m1 + 3) ctx.m0 hm13 _ _ _ _ (fun _ => rfl) (fun i => by simp [arrayToFinExt5])
    rw [hWtCast, mleEval_whirWeight0WithMask hm0Ge1 hm0Le65 (ctx.evalPtWithMsb em.msbCoord)
      em.msbWeights fullPoint hfpSz td.sparseW td.hsparse]
    have hGlSum : (∑ i : Fin (#[] ++ rd0.gluedAdded).size, glTerm (#[] ++ rd0.gluedAdded)[i.val]) =
        ∑ i : Fin rd0.gluedAdded.size,
          GoldilocksExt5.toModel rd0.gluedAdded[i.val].scalar *
            GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval rd0.gluedAdded[i.val].point
              (fullPoint.extract rd0.gluedAdded[i.val].foldStart fullPoint.size)) :=
      Finset.sum_equiv (finCongr (by simp : (#[] ++ rd0.gluedAdded).size = rd0.gluedAdded.size))
        (by simp) (fun i _ => by simp [glTerm])
    rw [hbaseW, hGlSum, hGl0]
    dsimp only [suf]; ring
  have hm1In : ChMeta rd0.t6 (6 * 1 + 2).toUInt64 (k0.yAbsPow 0) ByteArray.empty := k0.hMetaOut
  exact whirInterChainGenWithWeight_peel hctx hNoBad hevalSz hrFinEq rdFin td kFin kTerm rest kRest
    le_rfl (by omega) (by simp [k0.hScLen]) he1Db hm1In he1Root he1Cl hWt1

/-- **Full Generalized `R`-Round + Terminal Causal Reduction (`verifyWhirZkWithWeightWith`, `F9 05`):**
Performs the 3-stage Round-0 peeling (`β → γ → ρ`) recovering BOTH the 20 committed MSB-extended
witness polynomials `v_0..v_19` AND the committed masking polynomial `gMask` satisfying ALL 6
clauses of `ExistsValidWhirOpeningZkWithWeight`! -/
theorem whirForgeZkWithWeightGen_implies_bad_of_allQueries {A : Type*}
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {em : ExtraMaskOpening} (proofOf : A → ByteArray) (a : A)
    (D : WhirQromX → Option WhirQromY)
    (hAll : ∃ H : WhirQromX → WhirQromY,
      AllQueriesInDb H D (whirVerCompGenWithWeight ctx em (proofOf a)))
    (hf : WhirForgeZkWithWeightGen ctx em proofOf (a, D)) :
    WhirDbBadGenWithWeight ctx em D := by
  by_contra hNoBad
  obtain ⟨H_or, hAllH⟩ := hAll
  obtain ⟨root0, maskTarget, hacc, hNoOpen⟩ := hf
  have hRge2 := hctx.numRoundsGe2
  have h0Lt : 0 < ctx.numRounds := by omega
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGenWithWeight ctx em D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  let H := whirOracleOfDbFor ctx.numRounds D
  obtain ⟨cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, ch7, claim0, zookRho, batchGamma, betaMask,
    baseOods, combRand, yMask, yMsb, yRDots, yMaskEval, y1, yO0, yO1, y2, hrdotsLe,
    hsalt64, hevalSz, htargSz, hrdotsSz, hmsbSz,
    _, _, _, hDMask, hDMsb, hDRDots, hDMaskEval, hy1, hDO0, hDO1, hD2, _,
    hrho, hgamma, hbeta, hoods0, hcomb, hcl0Eq, ⟨coreKeys⟩⟩ :=
    whirVerCompGenWithWeight_records_all_keys hNoCol hctx hmode hacc hAllH
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hpR : ctx.pAct.numRounds = ctx.numRounds := WhirQromGenCtx.OK.pAct_numRounds (ctx := ctx)
  have hood2Zk : ctx.p.zkExtParams.oodSamples = 2 := hctx.ood2
  rw [hood2Zk] at hoods0
  -- Peel Round 0 off `coreKeys.inter`
  obtain ⟨rd0, rest, ⟨k0⟩, ⟨kRest⟩⟩ := peel_chain_head hpR hRge2 coreKeys.inter rfl coreKeys.kInter
  -- (1) Round 1 5-digest causal alignment (`r = 1`)
  set ch0 := initWhirChallengerMultiWith H ctx.p ctx.evalPointArr ctx.targetsArr
  have hm0 : ChMeta ch0 0 ch0.state ByteArray.empty := chInitWith_meta H _
  have hdMask : H.hashBytes .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty maskTarget) = yMask 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDMask
  have hdMsb : H.hashBytes .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord) = yMsb 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDMsb
  have hdRDots : H.hashBytes .whirSumcheck (encodeExt5Arr em.rDots) = yRDots 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (resArrBytes_size_le hrdotsLe) hDRDots
  have hdMaskEval : H.hashBytes .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval) = yMaskEval 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hDMaskEval
  have hPreMask := dbPreimageExt5_of_noCol hNoCol hDMask
  set chMt := observeTaggedWith H (ch0.observeDigest64 root0) .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
  set chEm0 := observeTaggedWith H chMt .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
  set chEm1 := observeTaggedWith H chEm0 .whirSumcheck (encodeExt5Arr em.rDots)
  set chEm2 := observeTaggedWith H chEm1 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
  have hmEm2 : ChMeta chEm2 0 ch0.state
      (digest64FiveBytes root0 (yMask 0) (yMsb 0) (yRDots 0) (yMaskEval 0)) := by
    have hm1a : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
      observeDigest64_meta_empty hm0 root0
    have hm1b : ChMeta chMt 0 ch0.state (digest64Bytes root0 ++ digest64Bytes (yMask 0)) := by
      dsimp only [chMt]; unfold observeTaggedWith; rw [hdMask]; exact observeDigest64_meta_append hm1a _
    have hm1c : ChMeta chEm0 0 ch0.state
        ((digest64Bytes root0 ++ digest64Bytes (yMask 0)) ++ digest64Bytes (yMsb 0)) := by
      dsimp only [chEm0]; unfold observeTaggedWith; rw [hdMsb]; exact observeDigest64_meta_append hm1b _
    have hm1d : ChMeta chEm1 0 ch0.state
        (((digest64Bytes root0 ++ digest64Bytes (yMask 0)) ++ digest64Bytes (yMsb 0)) ++
          digest64Bytes (yRDots 0)) := by
      dsimp only [chEm1]; unfold observeTaggedWith; rw [hdRDots]; exact observeDigest64_meta_append hm1c _
    dsimp only [chEm2]; unfold observeTaggedWith; rw [hdMaskEval]
    exact observeDigest64_meta_append hm1d _
  obtain ⟨hmFl1, hal1⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hmEm2
    (by rw [digest64FiveBytes_size]; decide) (isWhirAbsSqzRoundFor_num hRge2 (by decide) (by decide))
    (absorbMsg_digest64Five_size_le 1 _ _ _ _ _ _) hy1
  have hNoR1 : ¬ whirR1WeightBadGen ctx em D
      (digest64FiveBytes root0 (yMask 0) (yMsb 0) (yRDots 0) (yMaskEval 0)) y1 := fun hb =>
    hNoKey _ y1 hy1 (Or.inl ⟨_, 1, ch0.state,
      digest64FiveBytes root0 (yMask 0) (yMsb 0) (yRDots 0) (yMaskEval 0), rfl,
      by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inl ⟨rfl, hb⟩⟩)
  let D0 := cosetDom0 ctx.logDom0 ctx.logLeaves0
  let extPt := ctx.evalPtWithMsb em.msbCoord
  let mleFn : Fp5Model[X] → Fp5Model := fun P => Multilinear.mleEval (polyTable ctx.m0 P) extPt
  let hiMaskFn : Fp5Model[X] → Fp5Model := fun P =>
    Exec.Hop4AirSound.maskInner em.msbWeights (fun off => P.coeff (2 ^ (ctx.m0 - 1) + off))
  let uCols := dbExtractZkCols D ctx.p root0
  let uMask := dbExtractZkMaskCol D ctx.p root0
  let mtM := GoldilocksExt5.toModel maskTarget
  let rDotsV := arrayToFinExt5 20 em.rDots
  let me := GoldilocksExt5.toModel em.maskEval
  have hNoHit1 : ¬ xofHit3Five (xofWords fun i : Fin 24 => y1 i.succ)
      (fun ρM =>
        colMcaBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask] ρM ∨
        colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask]
          mleFn ![ctx.targets 0, mtM] ρM ∨
        colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask]
          hiMaskFn ![rDotsV 0, me] ρM)
      (fun ρM γM =>
        colMcaBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρM) γM ∨
        colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρM)
          mleFn (zkShiftTargets ctx.targets mtM ρM) γM ∨
        colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρM)
          hiMaskFn (zkShiftTargets rDotsV me ρM) γM)
      (fun ρM γM βM =>
        let w₀ : Fp5Model → Fp5Model := fun x =>
          (∑ c : Fin 20, γM ^ c.val * uCols c x) + ρM * uMask x
        let L₀ := singleJohnsonList D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
        let baseT := (∑ c : Fin 20, ctx.targets c * γM ^ c.val) + mtM * ρM
        let extraT := (∑ c : Fin 20, rDotsV c * γM ^ c.val) + me * ρM
        betaMaskClaimBad L₀ extPt em.msbWeights baseT extraT βM) := fun hh =>
    hNoR1 ⟨root0, yMask 0, yMsb 0, yRDots 0, yMaskEval 0, maskTarget,
      decodeDigest64Five_eq _ _ _ _ _, hPreMask, hh⟩
  obtain ⟨p5, ρ1, γ1, β1, z00_1, z01_1, hsc5, hNoP1', hNoP2', hNoP3'⟩ :=
    xofHit3Five_not_elim hNoHit1
  obtain ⟨p1a, p1b, p1c, p1d, hsc1a, hsc1b, hsc1c, hsc1d, hsc1e⟩ := xofScanFiveExt5_unpack hsc5
  obtain ⟨hρEq, hal1b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1a hrho
  have hm1a : ChMeta ch3 1 (y1 0) ByteArray.empty := sampleChallengeExt5With_meta hmFl1 hrho
  have hfl1a : chFlushWith H ch3 = ch3 := by unfold chFlushWith; simp [hm1a.2.2.2.2]
  obtain ⟨hγEq, hal1c⟩ := sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1a]) hsc1b hgamma
  have hm1b : ChMeta ch4 1 (y1 0) ByteArray.empty :=
    sampleChallengeExt5With_meta (by rw [hfl1a]; exact hm1a) hgamma
  have hfl1b : chFlushWith H ch4 = ch4 := by unfold chFlushWith; simp [hm1b.2.2.2.2]
  obtain ⟨hβEq, hal1d⟩ := sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1b]) hsc1c hbeta
  have hm1 : ChMeta ch5 1 (y1 0) ByteArray.empty :=
    sampleChallengeExt5With_meta (by rw [hfl1b]; exact hm1b) hbeta
  obtain ⟨hboSz, chs0_1, _, _, h010, _, _, _, _, h01st, _⟩ := readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  have hfl1c : chFlushWith H (chs0_1 0) = chs0_1 0 := by rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
  have hs00 := h01st 0
  change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hs00
  rw [← hbo0E] at hs00
  obtain ⟨hz00Eq, hal1e⟩ := sampleChallengeExt5With_eq_of_aligned_some
    (by rw [hfl1c, h010]; exact hal1d) hsc1d hs00
  have hfl1d : chFlushWith H (chs0_1 1) = chs0_1 1 := by
    have hm1c := sampleChallengeExt5With_meta (by rw [hfl1c, h010]; exact hm1) hs00
    unfold chFlushWith; simp [hm1c.2.2.2.2]
  have hs01 := h01st 1
  change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hs01
  rw [← hbo1E] at hs01
  have hz01Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1d]) hsc1e hs01).1
  let r1 : R1WeightState :=
    ⟨root0, maskTarget, zookRho, batchGamma, betaMask, (baseOods[0]!).1, (baseOods[1]!).1⟩
  have hr1Db : dbR1WeightOfStGen D (y1 0) = some r1 :=
    dbR1WeightOfStGen_eq (dbAbsorbInfo_of_noCol hNoCol hy1) hPreMask
      (hρEq ▸ hγEq ▸ hβEq ▸ hz00Eq ▸ hz01Eq ▸ hsc5)
  have hNoP1 : ¬ (colMcaBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask]
        (GoldilocksExt5.toModel zookRho) ∨
      colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask]
        mleFn ![ctx.targets 0, mtM] (GoldilocksExt5.toModel zookRho) ∨
      colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask]
        hiMaskFn ![rDotsV 0, me] (GoldilocksExt5.toModel zookRho)) := by
    rw [hρEq]; exact hNoP1'
  have hNoP2 : ¬ (colMcaBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
        (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) (GoldilocksExt5.toModel batchGamma) ∨
      colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
        (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho))
        mleFn (zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho))
        (GoldilocksExt5.toModel batchGamma) ∨
      colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
        (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho))
        hiMaskFn (zkShiftTargets rDotsV me (GoldilocksExt5.toModel zookRho))
        (GoldilocksExt5.toModel batchGamma)) := by
    rw [hρEq, hγEq]; exact hNoP2'
  have hNoBeta : ¬ betaMaskClaimBad
      (singleJohnsonList D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WeightWordGen ctx D r1))
      extPt em.msbWeights
      ((∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        mtM * GoldilocksExt5.toModel zookRho)
      ((∑ c : Fin 20, rDotsV c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        me * GoldilocksExt5.toModel zookRho)
      (GoldilocksExt5.toModel betaMask) := by
    unfold dbRound0WeightWordGen; dsimp only [r1]
    rw [hρEq, hγEq, hβEq]; exact hNoP3'
  -- (2) Align `claim0` and Round-0 ZK folded queries
  have hcl0' : GoldilocksExt5.toModel claim0 =
      r1.batchedClaimGen ctx em +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
    rw [hcl0Eq]
    have ht20 : ctx.targetsArr.size = 20 := htargSz.trans hctx.numCols20
    have hrd20 : em.rDots.size = 20 := hrdotsSz.trans hctx.numCols20
    have hBaseT : (∑ c : Fin ctx.targetsArr.size,
        (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel ctx.targetsArr[c.val]) +
        GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel maskTarget =
        (∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho := by
      refine congrArg₂ (· + ·) ?_ (mul_comm _ _)
      unfold WhirQromGenCtx.targets arrayToFinExt5
      rw [← Equiv.sum_comp (finCongr ht20.symm)]
      refine Finset.sum_congr rfl fun c _ => by
        simp only [finCongr_apply, Fin.val_cast, getElem!_pos ctx.targetsArr c.val (by omega)]
        exact mul_comm _ _
    have hExtraT : (∑ c : Fin em.rDots.size,
        (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel em.rDots[c.val]) +
        GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel em.maskEval =
        (∑ c : Fin 20, arrayToFinExt5 20 em.rDots c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        GoldilocksExt5.toModel em.maskEval * GoldilocksExt5.toModel zookRho := by
      refine congrArg₂ (· + ·) ?_ (mul_comm _ _)
      unfold arrayToFinExt5
      rw [← Equiv.sum_comp (finCongr hrd20.symm)]
      refine Finset.sum_congr rfl fun c _ => by
        simp only [finCongr_apply, Fin.val_cast, getElem!_pos em.rDots c.val (by omega)]
        exact mul_comm _ _
    have ho0 : ∑ i : Fin baseOods.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) * GoldilocksExt5.toModel baseOods[i.val].2 =
        GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
        (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr hboSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, hbo0E, hbo1E]
    rw [hBaseT, hExtraT, ho0]
    unfold R1WeightState.batchedClaimGen R1WeightState.baseClaimGen R1WeightState.extraClaimGen
    dsimp only [r1]; ring
  have hlogL0 : ctx.p.zkExtParams.roundLeaves 0 = ctx.logLeaves0 := by unfold WhirQromGenCtx.logLeaves0; rw [hpActEq]
  have hlogD0 : ctx.p.zkExtParams.roundDomain 0 = ctx.logDom0 := by unfold WhirQromGenCtx.logDom0; rw [hpActEq]
  have hfqAlign0 : ∀ i : Fin rd0.queries.size,
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩
      let w₀ := dbRound0WeightWordGen ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd0.roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (rd0.foldedQueries[i.val]'(by have := rd0.hfqSz; omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx := by
    intro i
    obtain ⟨combinedVals, xLeaf, foldedPtBase, foldedVal, hdec0, hxLeaf, hfold, hfqEq⟩ :=
      rd0.hfqProps i.val i.isLt
    simp only [beq_self_eq_true, ↓reduceIte] at hdec0
    obtain ⟨cols, baseComb, hdec, hbc, hcvEq⟩ := hdec0
    have hk3Act : ctx.pAct.foldingFactor = 3 := by rw [hpActEq]; exact hctx.foldK3
    have h2k : 2 ^ ctx.pAct.foldingFactor = 8 := by rw [hk3Act]; rfl
    rw [h2k] at hdec hbc; rw [hcvEq] at hfold
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := k0.hOpenExt.2.2.1 i.val i.isLt
    simp only [beq_self_eq_true, ↓reduceIte, h2k] at hpSz
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hpActEq]
      change (whirRound0Cols ctx.p.numCols (some zookRho)) * 8 * 8 + ctx.p.zkSaltBytes ≤ whirMaxHashBytes
      rw [hctx.numCols20, hsalt64]; simp only [whirMaxHashBytes, whirRound0Cols]; omega
    have hqiSome : rd0.queries[i.val]? = some rd0.queries[i.val] := Array.getElem?_eq_getElem i.isLt
    obtain ⟨hRecLf, hRecNd⟩ := k0.hMkDb i.val rd0.queries[i.val] lf hlfSz hqiSome hor
    have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
      rw [hpActEq]; change ctx.p.mode.leafDomain ≠ .whirSqueeze; rw [hmode]; decide
    have hleafDb : dbExtractMerkleLeaf D ctx.p.mode.leafDomain root0 ctx.logLeaves0 rd0.queries[i.val] =
        some (rd0.payloads[i.val]! ++ salt) := by
      rw [← hlfEq]
      have h1 := dbExtractMerkleLeaf_of_prunedOpening_for (R := ctx.numRounds) hNoCol hLeafDomNe
        k0.hOpenExt.2.2.2 hqiSome hor hlfSz hRecLf hRecNd
      have hdm : ctx.pAct.mode.leafDomain = ctx.p.mode.leafDomain := by rw [hpActEq]; rfl
      rwa [hdm] at h1
    have hcolsSz : cols.size = 25 :=
      decodeBaseColsLeaf_size (by
        have hnc : ctx.pAct.numCols = 20 := by rw [hpActEq]; exact hctx.numCols20
        simpa [whirRound0Cols, hnc] using hdec)
    have hwitSz : (cols.extract 0 ctx.pAct.numCols).size = 20 := by
      have hnc : ctx.pAct.numCols = 20 := by rw [hpActEq]; exact hctx.numCols20
      rw [Array.size_extract, hcolsSz, hnc]; omega
    have hbcRef := combineBaseColsLeaf_refines hwitSz hbc
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel ((whirRound0CombinedVals ctx.pAct cols baseComb (some zookRho))[u.val]!) =
          dbRound0WeightWordGen ctx D r1
            (cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u) := by
      intro u
      rw [whirRound0CombinedVals_zk_refines hk3Act, hbcRef.2 u]
      unfold dbRound0WeightWordGen; dsimp only [r1]
      have hncAct : ctx.pAct.numCols = ctx.p.numCols := by rw [hpActEq]; rfl
      have hsaltAct : ctx.pAct.zkSaltBytes = ctx.p.zkSaltBytes := by rw [hpActEq]; rfl
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun c _ => congrArg ((GoldilocksExt5.toModel batchGamma) ^ c.val * ·) ?_
        have hexC : (cols.extract 0 ctx.pAct.numCols)[c.val]! = cols[c.val]! := by
          have hltE : c.val < (cols.extract 0 ctx.pAct.numCols).size := by rw [hwitSz]; exact c.isLt
          rw [getElem!_pos _ c.val hltE, Array.getElem_extract]
          simp [getElem!_pos cols c.val (by omega)]
        rw [hexC]; unfold dbExtractZkCols; rw [hlogD0, hlogL0]
        exact (dbExtractBaseCol_at_leaf (hctx.domEq 0 h0Lt) (hctx.domLe32 0 h0Lt)
          ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u hleafDb
          (by simpa [whirRound0Cols, hncAct] using hpSz) (by rwa [← hsaltAct])
          (by simpa [whirRound0Cols, hncAct] using hdec) c.val).symm
      · refine congrArg (GoldilocksExt5.toModel zookRho * ·) ?_
        conv_lhs => rw [hncAct]
        have hmk := dbExtractZkMaskCol_at_leaf (p := ctx.p)
          (by rw [hlogD0, hlogL0]; exact hctx.domEq 0 h0Lt)
          (by rw [hlogD0]; exact hctx.domLe32 0 h0Lt)
          ⟨rd0.queries[i.val], by rw [hlogL0]; exact k0.hOpenExt.2.1 i.val i.isLt⟩ u
          (hlogL0.symm ▸ hleafDb)
          (by simpa [whirRound0Cols, hncAct] using hpSz) (by rwa [← hsaltAct])
          (by simpa [whirRound0Cols, hncAct] using hdec)
        have hptEq : cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ u =
            cosetDom0Pt (ctx.p.zkExtParams.roundDomain 0) (ctx.p.zkExtParams.roundLeaves 0)
              ⟨rd0.queries[i.val], by rw [hlogL0]; exact k0.hOpenExt.2.1 i.val i.isLt⟩ u := by
          unfold cosetDom0Pt cosetLeafBasePt; simp only [hlogD0, hlogL0]
        rw [hptEq, hmk]
    have hxBase : xLeaf = cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 rd0.queries[i.val] := by
      have h1 := cosetLeafPoint_eq_some (logDom := ctx.logDom0) (logLeaves := ctx.logLeaves0)
        (by have : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0Lt; omega)
        (hctx.domLe32 0 h0Lt)
        (show rd0.queries[i.val] < 2 ^ ctx.logLeaves0 from k0.hOpenExt.2.1 i.val i.isLt)
      rw [getElem!_pos rd0.queries i.val i.isLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rd0.roundAlphas = #[rd0.roundAlphas[0]!, rd0.roundAlphas[1]!, rd0.roundAlphas[2]!] := by
      apply Array.ext
      · simp [k0.hScLen]
      · intro m hm1 hm2
        have hlt3 : m < 3 := by simp at hm2; exact hm2
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rd0.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rd0.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rd0.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf (whirRound0CombinedVals ctx.pAct cols baseComb (some zookRho))
        (cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 rd0.queries[i.val])
        #[rd0.roundAlphas[0]!, rd0.roundAlphas[1]!, rd0.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (hctx.domEq 0 h0Lt) (hctx.domLe32 0 h0Lt)
      ⟨rd0.queries[i.val], k0.hOpenExt.2.1 i.val i.isLt⟩ (dbRound0WeightWordGen ctx D r1) hvalsAg hfold3
    rw [hfqEq]
    exact ⟨hfAlign.1, by rw [goldilocksExt5_toModel_embed]; exact hfAlign.2⟩
  -- (3) Compose Stage 0 + Inductive Chain → `(P₀, B₀)`
  have hm0Eq := hctx.m0_eq_zk hmode
  have hmsbSzM0 : em.msbWeights.size ≤ 2 ^ (ctx.m0 - 1) := by
    have : ctx.m0 - 1 = ctx.p.logNumRows := by omega
    rwa [this]
  obtain ⟨e1, qPts0, he1Db, he1Root, he1Cl, he1Wt, hq0, ho0, hfq0, hPeel0⟩ :=
    whirRound0GenWithWeight_forward_and_peel hctx hmsbSzM0 hNoBad hr1Db hm1 hoods0 rfl rfl hcomb
      hDO0 hDO1 hD2 hcl0' rd0 k0 hfqAlign0
  have hevalM0 : (ctx.evalPointArr.push em.msbCoord).size = ctx.m0 := by
    rw [Array.size_push, hevalSz, hm0Eq]
  have hR1Entry := whirCoreGenWithWeight_implies_r1Entry hctx hNoBad hevalM0 hboSz
    (by rw [hpR]) coreKeys.rdFin coreKeys.td k0 kRest coreKeys.kFin coreKeys.kTerm
    he1Db he1Root he1Cl he1Wt hq0 ho0 hfq0
  obtain ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩ := hPeel0 hR1Entry
  -- (4) 3-Stage Round-0 Peeling (`β → γ → ρ`) → `ExistsValidWhirOpeningZkWithWeight`!
  -- Stage 1: Peel `β` (`betaMask`)
  have hP₀L0 : P₀ ∈ singleJohnsonList D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo
      (dbRound0WeightWordGen ctx D r1) := by
    rw [mem_singleJohnsonList]
    refine ⟨hP₀Deg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, hB₀Ag x hx⟩)⟩
  have hBetaSep :
      ((∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        mtM * GoldilocksExt5.toModel zookRho = mleFn P₀) ∧
      ((∑ c : Fin 20, rDotsV c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        me * GoldilocksExt5.toModel zookRho = hiMaskFn P₀) := by
    have hBetaZero :
        (((∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
          mtM * GoldilocksExt5.toModel zookRho) - mleFn P₀) +
        GoldilocksExt5.toModel betaMask *
          (((∑ c : Fin 20, rDotsV c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
            me * GoldilocksExt5.toModel zookRho) - hiMaskFn P₀) = 0 := by
      have hsub := sub_eq_zero.mpr hBatchedEq
      unfold R1WeightState.batchedClaimGen R1WeightState.baseClaimGen R1WeightState.extraClaimGen at hsub
      dsimp only [r1, mleFn, hiMaskFn, extPt, mtM, rDotsV, me] at hsub ⊢
      linear_combination hsub
    refine ⟨?_, ?_⟩
    · by_contra hne; exact hNoBeta ⟨P₀, hP₀L0, Or.inl hne, hBetaZero⟩
    · by_contra hne; exact hNoBeta ⟨P₀, hP₀L0, Or.inr hne, hBetaZero⟩
  -- Stage 2: Peel `γ` (`batchGamma`)
  have hShiftWord : ∀ x,
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho) c x =
      dbRound0WeightWordGen ctx D r1 x := fun x => by
    unfold dbRound0WeightWordGen zkShiftCols; dsimp only [r1, uCols, uMask]
    exact zkShift_sum_eq (fun c => dbExtractZkCols D ctx.p root0 c x)
      (dbExtractZkMaskCol D ctx.p root0 x)
      (GoldilocksExt5.toModel batchGamma) (GoldilocksExt5.toModel zookRho)
  have hShiftTargBase :
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c =
      (∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        mtM * GoldilocksExt5.toModel zookRho := by
    unfold zkShiftTargets
    rw [zkShift_sum_eq ctx.targets mtM
      (GoldilocksExt5.toModel batchGamma) (GoldilocksExt5.toModel zookRho)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => mul_comm _ _) (mul_comm _ _)
  have hShiftTargExtra :
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftTargets rDotsV me (GoldilocksExt5.toModel zookRho) c =
      (∑ c : Fin 20, rDotsV c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        me * GoldilocksExt5.toModel zookRho := by
    unfold zkShiftTargets
    rw [zkShift_sum_eq rDotsV me
      (GoldilocksExt5.toModel batchGamma) (GoldilocksExt5.toModel zookRho)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => mul_comm _ _) (mul_comm _ _)
  have hexV' : ∃ v' : Fin 20 → Fp5Model[X],
      (∀ c, (v' c).degree < (ctx.rcAt 0).cert.d) ∧
      ∀ c, ∀ x ∈ B₀, zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho) c x = (v' c).eval x := by
    by_contra hno
    exact hNoP2 (Or.inl ⟨P₀, hP₀Deg, B₀, hB₀Sub, hB₀Card,
      fun x hx => (hShiftWord x).trans (hB₀Ag x hx), hno⟩)
  obtain ⟨v', hv'Deg, hv'Ag⟩ := hexV'
  have hv'L : v' ∈ tupleJohnsonList D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
      (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) := by
    rw [mem_tupleJohnsonList]
    refine ⟨hv'Deg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun c => hv'Ag c x hx⟩)⟩
  have hP₀EqSum : P₀ = ∑ c : Fin 20,
      Polynomial.C ((GoldilocksExt5.toModel batchGamma) ^ c.val) * v' c := by
    refine poly_eq_of_agree_on_finset hP₀Deg ?_ ((d0_le_thrLo_gen hctx).trans hB₀Card) ?_
    · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro c _; exact degree_C_mul_lt (hv'Deg c)
    · intro x hx
      rw [← hB₀Ag x hx, ← hShiftWord x, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [hv'Ag c x hx]
  have hSumMle1 : ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val * mleFn (v' c) =
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun c : Fin 20 => (GoldilocksExt5.toModel batchGamma) ^ c.val) v') extPt
    rw [← hP₀EqSum] at hlin
    dsimp only [mleFn]; rw [← hlin]; exact hBetaSep.1.symm.trans hShiftTargBase.symm
  have hSumMask1 : ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val * hiMaskFn (v' c) =
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftTargets rDotsV me (GoldilocksExt5.toModel zookRho) c := by
    have hlin := maskInner_poly_linear_comb (m0 := ctx.m0) em.msbWeights
      (fun c : Fin 20 => (GoldilocksExt5.toModel batchGamma) ^ c.val) v'
    rw [← hP₀EqSum] at hlin
    dsimp only [hiMaskFn]; rw [← hlin]; exact hBetaSep.2.symm.trans hShiftTargExtra.symm
  have hv'Mle : ∀ c : Fin 20,
      mleFn (v' c) = zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c := fun c => by
    by_contra hne; exact hNoP2 (Or.inr (Or.inl ⟨v', hv'L, ⟨c, hne⟩, hSumMle1⟩))
  have hv'Mask : ∀ c : Fin 20,
      hiMaskFn (v' c) = zkShiftTargets rDotsV me (GoldilocksExt5.toModel zookRho) c := fun c => by
    by_contra hne; exact hNoP2 (Or.inr (Or.inr ⟨v', hv'L, ⟨c, hne⟩, hSumMask1⟩))
  -- Stage 3: Peel `ρ` (`zookRho`) on `v' 0` vs `![uCols 0, uMask]`
  have hRhoWord : ∀ x ∈ B₀,
      ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * ![uCols 0, uMask] k x =
        (v' 0).eval x := fun x hx => by
    rw [Fin.sum_univ_two]
    have h0 := hv'Ag 0 x hx; unfold zkShiftCols at h0
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte] at h0 ⊢
    exact h0
  have hexU : ∃ u : Fin 2 → Fp5Model[X],
      (∀ k, (u k).degree < (ctx.rcAt 0).cert.d) ∧
      ∀ k, ∀ x ∈ B₀, ![uCols 0, uMask] k x = (u k).eval x := by
    by_contra hno
    exact hNoP1 (Or.inl ⟨v' 0, hv'Deg 0, B₀, hB₀Sub, hB₀Card, hRhoWord, hno⟩)
  obtain ⟨u, huDeg, huAg⟩ := hexU
  have huL : u ∈ tupleJohnsonList D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask] := by
    rw [mem_tupleJohnsonList]
    refine ⟨huDeg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun k => huAg k x hx⟩)⟩
  have hv'0EqSum : v' 0 = ∑ k : Fin 2,
      Polynomial.C ((GoldilocksExt5.toModel zookRho) ^ k.val) * u k := by
    refine poly_eq_of_agree_on_finset (hv'Deg 0) ?_ ((d0_le_thrLo_gen hctx).trans hB₀Card) ?_
    · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro k _; exact degree_C_mul_lt (huDeg k)
    · intro x hx
      rw [← hRhoWord x hx, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [huAg k x hx]
  have hSumMle2 : ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * mleFn (u k) =
      ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * ![ctx.targets 0, mtM] k := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun k : Fin 2 => (GoldilocksExt5.toModel zookRho) ^ k.val) u) extPt
    rw [← hv'0EqSum] at hlin
    dsimp only [mleFn]; rw [← hlin]; change mleFn (v' 0) = _; rw [hv'Mle 0, Fin.sum_univ_two]
    unfold zkShiftTargets
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
  have hSumMask2 : ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * hiMaskFn (u k) =
      ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * ![rDotsV 0, me] k := by
    have hlin := maskInner_poly_linear_comb (m0 := ctx.m0) em.msbWeights
      (fun k : Fin 2 => (GoldilocksExt5.toModel zookRho) ^ k.val) u
    rw [← hv'0EqSum] at hlin
    dsimp only [hiMaskFn]; rw [← hlin]; change hiMaskFn (v' 0) = _; rw [hv'Mask 0, Fin.sum_univ_two]
    unfold zkShiftTargets
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
  have hu0Mle : mleFn (u 0) = ctx.targets 0 := by
    by_contra hne; exact hNoP1 (Or.inr (Or.inl ⟨u, huL, ⟨0, hne⟩, hSumMle2⟩))
  have hu0Mask : hiMaskFn (u 0) = rDotsV 0 := by
    by_contra hne; exact hNoP1 (Or.inr (Or.inr ⟨u, huL, ⟨0, hne⟩, hSumMask2⟩))
  have hu1Mask : hiMaskFn (u 1) = me := by
    by_contra hne; exact hNoP1 (Or.inr (Or.inr ⟨u, huL, ⟨1, hne⟩, hSumMask2⟩))
  -- Assemble all 6 clauses of `ExistsValidWhirOpeningZkWithWeight`
  let v : Fin 20 → Fp5Model[X] := fun c => if c.val = 0 then u 0 else v' c
  let gMask : Fp5Model[X] := u 1
  have hvDeg : ∀ c : Fin 20, (v c).degree < (ctx.rcAt 0).cert.d := fun c => by
    dsimp only [v]; split_ifs; exact huDeg 0; exact hv'Deg c
  have hvAg : ∀ c : Fin 20, ∀ x ∈ B₀, dbExtractZkCols D ctx.p root0 c x = (v c).eval x := fun c x hx => by
    dsimp only [v]
    by_cases hc0 : c.val = 0
    · rw [ite_eq_left hc0]; have hc : c = 0 := Fin.ext hc0; rw [hc]; exact huAg 0 x hx
    · rw [ite_eq_right hc0]; have h := hv'Ag c x hx; unfold zkShiftCols at h; rw [ite_eq_right hc0] at h; exact h
  have hgAg : ∀ x ∈ B₀, dbExtractZkMaskCol D ctx.p root0 x = gMask.eval x := fun x hx =>
    huAg 1 x hx
  have hvMle : ∀ c : Fin 20, mleFn (v c) = ctx.targets c := fun c => by
    dsimp only [v]
    by_cases hc0 : c.val = 0
    · have hc : c = 0 := Fin.ext hc0; rw [ite_eq_left hc0, hc]; exact hu0Mle
    · rw [ite_eq_right hc0]; have h := hv'Mle c; unfold zkShiftTargets at h; rw [ite_eq_right hc0] at h; exact h
  have hvMask : ∀ c : Fin 20, hiMaskFn (v c) = rDotsV c := fun c => by
    dsimp only [v]
    by_cases hc0 : c.val = 0
    · have hc : c = 0 := Fin.ext hc0; rw [ite_eq_left hc0, hc]; exact hu0Mask
    · rw [ite_eq_right hc0]; have h := hv'Mask c; unfold zkShiftTargets at h; rw [ite_eq_right hc0] at h; exact h
  have hm0Sub1 : ctx.m0 - 1 = ctx.p.logNumRows := by omega
  apply hNoOpen
  refine ⟨v, gMask, hvDeg, huDeg 1,
    ⟨B₀, by rw [hlogD0, hlogL0]; exact hB₀Sub, hB₀Card, hvAg, hgAg⟩,
    fun c => ?_, fun c => ?_, ?_⟩
  · have hc := hvMle c
    dsimp only [mleFn, extPt] at hc
    unfold WhirQromGenCtx.evalPtWithMsb WhirQromGenCtx.targets arrayToFinExt5 at hc
    rw [← hc]
    have haux : ∀ (a b : ℕ) (h : a = b) (P : Fp5Model[X]) (arr : Array GoldilocksExt5),
        Multilinear.mleEval (polyTable a P) (arrayToFinExt5 a arr) =
          Multilinear.mleEval (polyTable b P) (arrayToFinExt5 b arr) := by
      intro a b h; subst h; intros; rfl
    exact haux (ctx.p.logNumRows + 1) ctx.m0 hm0Eq.symm (v c) (ctx.evalPointArr.push em.msbCoord)
  · have hc := hvMask c
    dsimp only [hiMaskFn, rDotsV, arrayToFinExt5] at hc
    rwa [hm0Sub1] at hc
  · have hg := hu1Mask
    dsimp only [hiMaskFn, me, gMask] at hg ⊢
    rwa [hm0Sub1] at hg

set_option maxRecDepth 2000 in
/-- **128-bit PQ QROM-Q1 Soundness for `verifyWhirZkWithWeightWith` (`F9 05`):**
For ANY `2 ≤ R ≤ 6` ZK ladder certified at `(7/8)/2^259` with `(ctx.rcAt 0).step0WeightOK259`
(`41 * L_J`), ANY `ExtraMaskOpening`, ANY `Q`-query quantum adversary, and ANY
`Nv ≥ whirVerifierQueryBound` with `Q + Nv ≤ 2^128`:
the probability that `verifyWhirZkWithWeightWith ... (some em)` accepts without a valid
6-clause committed ZK-with-weight opening `ExistsValidWhirOpeningZkWithWeight` in `D` is
`≤ ((Q + Nv) / 2^128)^2` and strictly `< 1`! -/
theorem qrom_soundness_whir_gen_zk_with_weight_128 {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    (hStep0W : (ctx.rcAt 0).step0WeightOK259)
    (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen ctx em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have h1 := runVerifierInQromGenWithWeight_measProb_le hctx hStep0W em proofOf hAdvU hψ0 hNv hN _
    (fun s D hAll hf => whirForgeZkWithWeightGen_implies_bad_of_allQueries hctx hmode
      (fun s' => proofOf (verSavedAdv s')) s D hAll hf)
  exact ⟨h1.trans mul_62_64_le_sq, lt_of_le_of_lt h1 (mul_62_64_lt_one (k := 128) hN)⟩

set_option maxRecDepth 2000 in
/-- **128-bit PQ QROM-Q1 Decay Corollary for `verifyWhirZkWithWeightWith` (`F9 05`):**
Whenever `Q + Nv ≤ 2 ^ (128 - s)`, the forgery probability decays quadratically to
`≤ 1 / 2 ^ (2 * s)`! -/
theorem qrom_soundness_whir_gen_zk_with_weight_128_decay {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    (hStep0W : (ctx.rcAt 0).step0WeightOK259)
    (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen ctx em
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))] :
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
        1 / (2 : ℝ) ^ (2 * s) := by
  have hN128 : Q + Nv ≤ 2 ^ 128 := hN.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 := (qrom_soundness_whir_gen_zk_with_weight_128 hctx hmode hStep0W em hAdvU hψ0 hNv hN128 proofOf).1
  rw [← Nat.cast_add] at h1
  exact h1.trans (whir_qrom_128_decay hs hN)

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_zk_with_weight_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_zk_with_weight_128

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_zk_with_weight_128_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_gen_zk_with_weight_128_decay

end Cryptix.CertiWHIR.Qrom

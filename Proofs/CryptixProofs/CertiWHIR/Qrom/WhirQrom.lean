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

/-! ## 3. Causal Preimage Lookup, Algebraic & Transcript-Alignment Helpers -/

theorem dbAbsorbInfo_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {r : UInt64} {stPrev : Digest64} {pend : ByteArray}
    {hsz : (absorbMsg r stPrev pend).size ≤ whirMaxHashBytes} {yAbs : WhirQromY}
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r stPrev pend) hsz)) = some yAbs) :
    dbAbsorbInfo D (yAbs 0) = some (r, stPrev, pend, yAbs) := by
  unfold dbAbsorbInfo
  rw [dbPreimage_of_eq hNoCol hAbs, Option.bind_some]
  simp only [absorbKeyInfoOfOpt, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg, Option.bind_some, hAbs,
    Option.map_some]

theorem dbPowInfo_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {nonce : UInt64} {stPrev : Digest64} {yPow : WhirQromY}
    (hPow : D (powKey nonce stPrev) = some yPow) :
    dbPowInfo D (yPow 0) = some (nonce, stPrev, yPow) := by
  unfold dbPowInfo
  rw [dbPreimage_of_eq hNoCol hPow, Option.bind_some]
  unfold powKey at hPow
  simp only [powKey, powKeyInfoOfOpt, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg, Option.bind_some, hPow,
    Option.map_some]

theorem dbPreimageExt5_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {dom : Blake2bDomain} {v : GoldilocksExt5} {y : WhirQromY}
    (hD : D (ext5HashKey dom v) = some y) :
    dbPreimageExt5 D dom (y 0) = some v := by
  unfold dbPreimageExt5
  rw [dbPreimage_of_eq hNoCol hD]
  simp only [taggedExt5OfOpt, ext5HashKey, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeExt5Bytes_pushBytes]

theorem dbPreimageSc_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c0 c2 : GoldilocksExt5} {y : WhirQromY}
    (hD : D (scHashKey c0 c2) = some y) :
    dbPreimageSc D (y 0) = some (c0, c2) := by
  unfold dbPreimageSc
  rw [dbPreimage_of_eq hNoCol hD]
  simp only [taggedScOfOpt, scHashKey, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeSumcheckRound_eq]

theorem dbPreimageRes_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {len : ℕ} {arr : Array GoldilocksExt5}
    (hsz : arr.size = len) {hle : arr.size ≤ 512} {y : WhirQromY}
    (hD : D (resHashKey arr hle) = some y) :
    dbPreimageRes D len (y 0) = some arr := by
  unfold dbPreimageRes
  rw [dbPreimage_of_eq hNoCol hD]
  simp only [taggedResOfOpt, resHashKey, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeExt5Arr_eq hsz]

private theorem sumcheckEvalDeg2_refines (claim c0 c2 α : GoldilocksExt5) :
    GoldilocksExt5.toModel (sumcheckEvalDeg2 c0 (sumcheckRecoverC1 claim c0 c2) c2 α) =
      (proverScPoly (GoldilocksExt5.toModel claim) (GoldilocksExt5.toModel c0)
        (GoldilocksExt5.toModel c2)).eval (GoldilocksExt5.toModel α) := by
  unfold sumcheckEvalDeg2 sumcheckRecoverC1
  change GoldilocksExt5.toModel (c0 + α * ((((claim - c0) - c0) - c2) + α * c2)) = _
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_add,
    GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_sub,
    GoldilocksExt5.toModel_mul, proverScPoly_eval]
  ring

private theorem poly_eq_of_agree_on_finset {d : ℕ} {P Q : Fp5Model[X]} {B : Finset Fp5Model}
    (hP : P.degree < d) (hQ : Q.degree < d) (hB : d ≤ B.card)
    (hag : ∀ x ∈ B, P.eval x = Q.eval x) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).natDegree < d := by
    have hd : (P - Q).degree < d := (Polynomial.degree_sub_le P Q).trans_lt (max_lt hP hQ)
    rw [Polynomial.degree_eq_natDegree hsub] at hd
    exact_mod_cast hd
  have hroots : B ⊆ (P - Q).roots.toFinset := fun x hx => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hag x hx, sub_self]
  have hle : B.card ≤ (P - Q).natDegree :=
    (Finset.card_le_card hroots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  omega

private theorem polyTable_linear_comb {m n : ℕ} (cs : Fin n → Fp5Model)
    (vs : Fin n → Fp5Model[X]) :
    Multilinear.mleEval (polyTable m (∑ k : Fin n, Polynomial.C (cs k) * vs k)) =
      fun pt => ∑ k : Fin n, cs k * Multilinear.mleEval (polyTable m (vs k)) pt := by
  funext pt
  unfold Multilinear.mleEval polyTable
  have hcoeff : ∀ b : Fin m → Bool,
      (∑ k : Fin n, Polynomial.C (cs k) * vs k).coeff (natOfBits b) =
        ∑ k : Fin n, cs k * (vs k).coeff (natOfBits b) := fun b => by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => Polynomial.coeff_C_mul _
  simp_rw [hcoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring

private theorem polyOfArrayExt5_degree_lt (arr : Array GoldilocksExt5) :
    (polyOfArrayExt5 arr).degree < (arr.size : ℕ) := by
  unfold polyOfArrayExt5
  refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  exact (Polynomial.degree_C_mul_X_pow_le i.val _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

private theorem mleEval_polyTable_cast_zk {m0 m1 : ℕ} (h : m0 = m1 + 1)
    (P : Fp5Model[X]) (arr : Array GoldilocksExt5) :
    Multilinear.mleEval (polyTable (m1 + 1) P)
      (fun i : Fin (m1 + 1) => if i.val < m1 then GoldilocksExt5.toModel arr[i.val]! else 0) =
    Multilinear.mleEval (polyTable m0 P)
      (fun i : Fin m0 => if i.val < m1 then GoldilocksExt5.toModel arr[i.val]! else 0) := by
  subst h; rfl

private theorem zkShift_sum_eq (f : Fin 20 → Fp5Model) (g γ ρ : Fp5Model) :
    (∑ c : Fin 20, γ ^ c.val * (if c.val = 0 then f 0 + ρ * g else f c)) =
    (∑ c : Fin 20, γ ^ c.val * f c) + ρ * g := by
  have h1 : (∑ c : Fin 20, γ ^ c.val * (if c.val = 0 then f 0 + ρ * g else f c)) =
      (f 0 + ρ * g) + ∑ i : Fin 19, γ ^ i.succ.val * f i.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, pow_zero, one_mul]
    exact congrArg ((f 0 + ρ * g) + ·) (Finset.sum_congr rfl fun i _ => by
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte])
  have h2 : (∑ c : Fin 20, γ ^ c.val * f c) =
      f 0 + ∑ i : Fin 19, γ ^ i.succ.val * f i.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul]
  rw [h1, h2, add_right_comm]

private theorem degree_C_mul_lt {d : ℕ} {a : Fp5Model} {P : Fp5Model[X]} (hP : P.degree < d) :
    (Polynomial.C a * P).degree < d := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Polynomial.degree_C_mul ha]; exact hP

private theorem d0_le_thrLo {ctx : WhirQromCtx} (hctx : ctx.OK) :
    ctx.rc0.cert.d ≤ ctx.rc0.cert.thrLo := by
  have h1 := hctx.step0Ok.1.1.D_lt
  have h3 : 1 ≤ 2 ^ ctx.rc0.cert.κ := Nat.one_le_two_pow
  unfold WhirMCA.WhirCert.D at h1
  unfold WhirMCA.WhirCert.d
  omega

private theorem zkSaltBytes_eq_zero_of_transparent {p : WhirParams}
    (hsh : p.shapeValid = true) (hm : p.mode = .transparent) :
    p.zkSaltBytes = 0 := by
  unfold WhirParams.shapeValid at hsh
  simp only [hm, Bool.and_eq_true, beq_iff_eq] at hsh
  exact hsh.2

private theorem shapeValid_zkSaltBytes_le_qrom {ctx : WhirQromCtx} (hctx : ctx.OK) :
    ctx.pAct.zkSaltBytes ≤ 64 := by
  have hs := hctx.shapeOk
  unfold WhirParams.shapeValid at hs
  simp only [Bool.and_eq_true] at hs
  have htail := hs.2
  unfold WhirQromCtx.pAct
  cases hm : ctx.p.mode
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [beq_iff_eq] at htail; omega
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at htail
    change ctx.p.zkSaltBytes ≤ 64; omega

private theorem forIn_list_option_push_size {α γ : Type}
    (sz : γ → ℕ) (f : α → γ → Option (ForInStep γ))
    (hf : ∀ a g s, f a g = some s → ∃ g', s = .yield g' ∧ sz g' = sz g + 1) :
    ∀ (xs : List α) (g res : γ), forIn xs g f = some res → sz res = sz g + xs.length
  | [], g, res, h => by simp at h; subst h; simp
  | a :: tl, g, res, h => by
    simp only [List.forIn_cons] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨s, hs, hcont⟩
    obtain ⟨g', rfl, hsz⟩ := hf a g s hs
    have htl := forIn_list_option_push_size sz f hf tl g' res hcont
    simp [List.length_cons, hsz, htl]; omega

private theorem decodeBaseColsLeaf_size {payload : ByteArray} {numCols leafLen : ℕ}
    {cols : Array (Array Goldilocks)}
    (hdec : decodeBaseColsLeaf payload numCols leafLen = some cols) :
    cols.size = numCols := by
  unfold decodeBaseColsLeaf at hdec
  split_ifs at hdec with hne
  dsimp only at hdec
  rw [range_zero_forIn_eq_list] at hdec
  rcases Option.bind_eq_some_iff.mp hdec with ⟨res, hloop, hret⟩
  injection hret with hcols
  have hsz := forIn_list_option_push_size
    (fun st : Array (Array Goldilocks) × ℕ => st.1.size) _
    (fun _ st s hs => by
      rcases Option.bind_eq_some_iff.mp hs with ⟨inner, _, hret2⟩
      injection hret2 with hsEq
      refine ⟨(st.1.push inner.2, inner.1), hsEq.symm, by simp [Array.size_push]⟩)
    (List.range numCols) (Array.mkEmpty numCols, 0) res hloop
  rw [← hcols, hsz]; simp

private theorem xofHit1_not_elim {ws : Fin 192 → UInt64} {P : Fp5Model → Prop}
    (h : ¬ xofHit1 ws P) :
    ∃ p x, xofScanExt5 ws 0 = some (p, x) ∧ ¬ P (GoldilocksExt5.toModel x) := by
  cases hsc : xofScanExt5 ws 0 with
  | none => exact False.elim (h (Or.inl hsc))
  | some px => exact ⟨px.1, px.2, rfl, fun hp => h (Or.inr ⟨px.1, px.2, hsc, hp⟩)⟩

private theorem xofHitAt_not_elim {ws : Fin 192 → UInt64} {pos : ℕ} {P : Fp5Model → Prop}
    (h : ¬ xofHitAt ws pos P) :
    ∃ p x, xofScanExt5 ws pos = some (p, x) ∧ ¬ P (GoldilocksExt5.toModel x) := by
  cases hsc : xofScanExt5 ws pos with
  | none => exact False.elim (h (Or.inl hsc))
  | some px => exact ⟨px.1, px.2, rfl, fun hp => h (Or.inr ⟨px.1, px.2, hsc, hp⟩)⟩

private theorem xofHit2_not_elim {ws : Fin 192 → UInt64} {P1 : Fp5Model → Prop}
    {P2 : Fp5Model → Fp5Model → Prop} (h : ¬ xofHit2 ws P1 P2) :
    ∃ p1 x1 p2 x2,
      xofScanExt5 ws 0 = some (p1, x1) ∧
      xofScanExt5 ws p1 = some (p2, x2) ∧
      xofScanTwoExt5 ws 0 = some (p2, x1, x2) ∧
      ¬ P1 (GoldilocksExt5.toModel x1) ∧
      ¬ P2 (GoldilocksExt5.toModel x1) (GoldilocksExt5.toModel x2) := by
  cases hsc : xofScanTwoExt5 ws 0 with
  | none => exact False.elim (h (Or.inl hsc))
  | some r =>
    rcases r with ⟨p2, x1, x2⟩
    have hscU := hsc
    unfold xofScanTwoExt5 at hscU
    rcases Option.bind_eq_some_iff.mp hscU with ⟨⟨p1, a1⟩, ha1, hb1⟩
    rcases Option.bind_eq_some_iff.mp hb1 with ⟨⟨p2', a2⟩, ha2, hret⟩
    injection hret with hEq; simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    exact ⟨p1, a1, p2', a2, ha1, ha2, rfl,
      fun h1 => h (Or.inr ⟨p2', a1, a2, hsc, Or.inl h1⟩),
      fun h2 => h (Or.inr ⟨p2', a1, a2, hsc, Or.inr h2⟩)⟩

private theorem xofScanThreeExt5_of_ne_none {ws : Fin 192 → UInt64}
    (hne : xofScanThreeExt5 ws 0 ≠ none) :
    ∃ p1 x1 p2 x2 p3 x3,
      xofScanExt5 ws 0 = some (p1, x1) ∧
      xofScanExt5 ws p1 = some (p2, x2) ∧
      xofScanExt5 ws p2 = some (p3, x3) ∧
      xofScanThreeExt5 ws 0 = some (p3, x1, x2, x3) := by
  cases hsc : xofScanThreeExt5 ws 0 with
  | none => exact False.elim (hne hsc)
  | some r =>
    rcases r with ⟨p3, x1, x2, x3⟩
    have hscU := hsc
    unfold xofScanThreeExt5 at hscU
    rcases Option.bind_eq_some_iff.mp hscU with ⟨⟨p1, a1⟩, ha1, hb1⟩
    rcases Option.bind_eq_some_iff.mp hb1 with ⟨⟨p2, a2⟩, ha2, hb2⟩
    rcases Option.bind_eq_some_iff.mp hb2 with ⟨⟨p3', a3⟩, ha3, hret⟩
    injection hret with hEq; simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
    exact ⟨p1, a1, p2, a2, p3', a3, ha1, ha2, ha3, rfl⟩

private theorem xofScanFourExt5_of_ne_none {ws : Fin 192 → UInt64}
    (hne : xofScanFourExt5 ws 0 ≠ none) :
    ∃ p1 x1 p2 x2 p3 x3 p4 x4,
      xofScanExt5 ws 0 = some (p1, x1) ∧
      xofScanExt5 ws p1 = some (p2, x2) ∧
      xofScanExt5 ws p2 = some (p3, x3) ∧
      xofScanExt5 ws p3 = some (p4, x4) ∧
      xofScanTwoExt5 ws 0 = some (p2, x1, x2) ∧
      xofScanFourExt5 ws 0 = some (p4, x1, x2, x3, x4) := by
  cases hsc : xofScanFourExt5 ws 0 with
  | none => exact False.elim (hne hsc)
  | some r =>
    rcases r with ⟨p4, x1, x2, x3, x4⟩
    have hscU := hsc
    unfold xofScanFourExt5 at hscU
    rcases Option.bind_eq_some_iff.mp hscU with ⟨⟨p1, a1⟩, ha1, hb1⟩
    rcases Option.bind_eq_some_iff.mp hb1 with ⟨⟨p2, a2⟩, ha2, hb2⟩
    rcases Option.bind_eq_some_iff.mp hb2 with ⟨⟨p3, a3⟩, ha3, hb3⟩
    rcases Option.bind_eq_some_iff.mp hb3 with ⟨⟨p4', a4⟩, ha4, hret⟩
    injection hret with hEq; simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hEq
    have h2 : xofScanTwoExt5 ws 0 = some (p2, a1, a2) := by
      dsimp only [xofScanTwoExt5]; rw [ha1]
      dsimp only [Option.bind_eq_bind, Option.bind_some]; rw [ha2]; rfl
    exact ⟨p1, a1, p2, a2, p3, a3, p4', a4, ha1, ha2, ha3, ha4, h2, rfl⟩

private theorem powDigestWith_unp {H : WhirHashOracle} {t3 tPow : V7Challenger}
    {nonce : Goldilocks} {dPow st7 d : Digest64}
    (hpowDig : powDigestWith H t3 nonce = (tPow, dPow))
    (hst : (chFlushWith H t3).state = st7)
    (hd : H.hashBytes .whirPow (powMsg nonce.val st7) = d) :
    tPow = chFlushWith H t3 ∧ dPow = d := by
  unfold powDigestWith at hpowDig
  rcases Prod.mk.inj hpowDig with ⟨h1, h2⟩
  refine ⟨h1.symm, ?_⟩
  rw [← h2, hst]; exact hd

/-! ### Causal DB Lookup Constructors (`dbR1OfSt`..`dbR8Entry`, `dbInter*`, `dbR24`, `dbTermState`) -/

private theorem dbR1OfSt_eq_trans {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    (hmode : ctx.p.mode = .transparent)
    {st0 root0 st1 : Digest64} {y1 : WhirQromY} {p1 : ℕ} {γ z0 z1 : GoldilocksExt5}
    (hA : dbAbsorbInfo D st1 = some (1, st0, digest64Bytes root0, y1))
    (hsc : xofScanThreeExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = some (p1, γ, z0, z1)) :
    dbR1OfSt ctx D st1 = some ⟨root0, none, none, γ, z0, z1⟩ := by
  unfold dbR1OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (1 : UInt64)), hmode]; dsimp only
  rw [decodeDigest64_digest64Bytes, Option.bind_some, hsc]; rfl

private theorem dbR1OfSt_eq_zk {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    (hmode : ctx.p.mode = .zk)
    {st0 root0 dM st1 : Digest64} {y1 : WhirQromY} {p1 : ℕ} {mt ρ γ z0 z1 : GoldilocksExt5}
    (hA : dbAbsorbInfo D st1 = some (1, st0, digest64PairBytes root0 dM, y1))
    (hmt : dbPreimageExt5 D .whirSumcheck dM = some mt)
    (hsc : xofScanFourExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = some (p1, ρ, γ, z0, z1)) :
    dbR1OfSt ctx D st1 = some ⟨root0, some mt, some ρ, γ, z0, z1⟩ := by
  unfold dbR1OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (1 : UInt64)), hmode]; dsimp only
  rw [decodeDigest64Pair_eq, Option.bind_some, hmt, Option.bind_some, hsc]; rfl

private theorem dbR2OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st1 d0 d1 st2 : Digest64} {r1 : R1State} {v0 v1 comb : GoldilocksExt5} {y2 : WhirQromY} {p2 : ℕ}
    (hA : dbAbsorbInfo D st2 = some (2, st1, digest64PairBytes d0 d1, y2))
    (hr1 : dbR1OfSt ctx D st1 = some r1)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1)
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y2 i.succ) 0 = some (p2, comb)) :
    dbR2OfSt ctx D st2 = some ⟨r1, v0, v1, comb⟩ := by
  unfold dbR2OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (2 : UInt64)), decodeDigest64Pair_eq, Option.bind_some,
    hr1, Option.bind_some, hv0, Option.bind_some, hv1, Option.bind_some, hsc]; rfl

private theorem dbR3OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st2 dSc st3 : Digest64} {r2 : R2State} {c0 c2 α0 : GoldilocksExt5} {y3 : WhirQromY} {p3 : ℕ}
    (hA : dbAbsorbInfo D st3 = some (3, st2, digest64Bytes dSc, y3))
    (hr2 : dbR2OfSt ctx D st2 = some r2)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y3 i.succ) 0 = some (p3, α0)) :
    dbR3OfSt ctx D st3 = some ⟨r2, c0, c2, α0⟩ := by
  unfold dbR3OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (3 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr2, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

private theorem dbR4OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st3 dSc st4 : Digest64} {r3 : R3State} {c0 c2 α1 : GoldilocksExt5} {y4 : WhirQromY} {p4 : ℕ}
    (hA : dbAbsorbInfo D st4 = some (4, st3, digest64Bytes dSc, y4))
    (hr3 : dbR3OfSt ctx D st3 = some r3)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y4 i.succ) 0 = some (p4, α1)) :
    dbR4OfSt ctx D st4 = some ⟨r3, c0, c2, α1⟩ := by
  unfold dbR4OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (4 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr3, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

private theorem dbR5OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st4 dSc st5 : Digest64} {r4 : R4State} {c0 c2 α2 : GoldilocksExt5} {y5 : WhirQromY} {p5 : ℕ}
    (hA : dbAbsorbInfo D st5 = some (5, st4, digest64Bytes dSc, y5))
    (hr4 : dbR4OfSt ctx D st4 = some r4)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y5 i.succ) 0 = some (p5, α2)) :
    dbR5OfSt ctx D st5 = some ⟨r4, c0, c2, α2⟩ := by
  unfold dbR5OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (5 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr4, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

private theorem dbR6OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st5 root1 st6 : Digest64} {r5 : R5State} {z0 z1 : GoldilocksExt5} {y6 : WhirQromY} {p6 : ℕ}
    (hA : dbAbsorbInfo D st6 = some (6, st5, digest64Bytes root1, y6))
    (hr5 : dbR5OfSt ctx D st5 = some r5)
    (hsc : xofScanTwoExt5 (xofWords fun i : Fin 24 => y6 i.succ) 0 = some (p6, z0, z1)) :
    dbR6OfSt ctx D st6 = some ⟨r5, root1, z0, z1⟩ := by
  unfold dbR6OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (6 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr5, Option.bind_some, hsc]; rfl

private theorem dbR7OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st6 d0 d1 st7 : Digest64} {r6 : R6State} {v0 v1 : GoldilocksExt5} {y7 : WhirQromY}
    (hA : dbAbsorbInfo D st7 = some (7, st6, digest64PairBytes d0 d1, y7))
    (hr6 : dbR6OfSt ctx D st6 = some r6)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1) :
    dbR7OfSt ctx D st7 = some ⟨r6, v0, v1⟩ := by
  unfold dbR7OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (7 : UInt64)), decodeDigest64Pair_eq, Option.bind_some,
    hr6, Option.bind_some, hv0, Option.bind_some, hv1, Option.map_some]

private theorem dbR8Entry_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    (hlog : ctx.logLeaves0 < 64) (hq : ctx.rc0.numQueries + 60 ≤ 192)
    {st7 dPow st8 : Digest64} {nonce : UInt64} {r7 : R7State} {y8 yPow : WhirQromY}
    {p8 : ℕ} {sr : GoldilocksExt5}
    (hA : dbAbsorbInfo D st8 = some (8, st7, digest64Bytes dPow, y8))
    (hr7 : dbR7OfSt ctx D st7 = some r7)
    (hPow : dbPowInfo D dPow = some (nonce, st7, yPow))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) ctx.rc0.numQueries = some (p8, sr)) :
    let ws := xofWords fun i : Fin 24 => yPow i.succ
    let srM := GoldilocksExt5.toModel sr
    let w₀ := dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1
    let α0M := GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0
    let α1M := GoldilocksExt5.toModel r7.r6.r5.r4.α1
    let α2M := GoldilocksExt5.toModel r7.r6.r5.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    let w₃ := foldWordStep α2M w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)
    let wt0 := whirWeight0 ctx.evalPt
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt0)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt1)
    let wt3 := foldFirst α2M (foldFirst α1M (foldFirst α0M wt0))
    let qPts : Fin ctx.rc0.numQueries → Fp5Model := fun j =>
      cosetDom3Pt ctx.logDom0 ctx.logLeaves0
        ⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩), maskQueryWord_lt hlog _⟩
    dbR8Entry ctx D st8 = some
      ⟨r7.r6.root1,
       whirWeightShift wt3 srM (GoldilocksExt5.toModel r7.r6.ood1Pt0)
         (GoldilocksExt5.toModel r7.r6.ood1Pt1) qPts,
       r7.r6.r5.claim3 ctx + srM * GoldilocksExt5.toModel r7.ood1Val0 +
         srM ^ 2 * GoldilocksExt5.toModel r7.ood1Val1 +
         ∑ j : Fin ctx.rc0.numQueries, srM ^ (3 + j.val) * w₃ (qPts j)⟩ := by
  unfold dbR8Entry
  rw [dite_eq_left hlog, dite_eq_left hq, hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (8 : UInt64)), decodeDigest64_digest64Bytes,
    Option.bind_some, hr7, Option.bind_some, hPow, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) ctx.rc0.numQueries).map _ = _
  rw [hsc]; rfl

private theorem dbInterSc1_eq {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {stPrev dSc st : Digest64} {entry : RoundEntryState (mOut + 3)}
    {c0 c2 α0 : GoldilocksExt5} {y : WhirQromY} {p : ℕ}
    (hA : dbAbsorbInfo D st = some (rBase + 1, stPrev, digest64Bytes dSc, y))
    (he : entryOf D stPrev = some entry)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (p, α0)) :
    dbInterSc1 entryOf rBase D st = some ⟨entry, c0, c2, α0⟩ := by
  unfold dbInterSc1; rw [hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    he, Option.bind_some, hSc, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbInterSc2_eq {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {stPrev dSc st : Digest64} {s1 : InterSc1State mOut}
    {c0 c2 α1 : GoldilocksExt5} {y : WhirQromY} {p : ℕ}
    (hA : dbAbsorbInfo D st = some (rBase + 2, stPrev, digest64Bytes dSc, y))
    (hs1 : dbInterSc1 entryOf rBase D stPrev = some s1)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (p, α1)) :
    dbInterSc2 entryOf rBase D st = some ⟨s1, c0, c2, α1⟩ := by
  unfold dbInterSc2; rw [hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    hs1, Option.bind_some, hSc, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbInterSc3_eq {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {stPrev dSc st : Digest64} {s2 : InterSc2State mOut}
    {c0 c2 α2 : GoldilocksExt5} {y : WhirQromY} {p : ℕ}
    (hA : dbAbsorbInfo D st = some (rBase + 3, stPrev, digest64Bytes dSc, y))
    (hs2 : dbInterSc2 entryOf rBase D stPrev = some s2)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (p, α2)) :
    dbInterSc3 entryOf rBase D st = some ⟨s2, c0, c2, α2⟩ := by
  unfold dbInterSc3; rw [hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    hs2, Option.bind_some, hSc, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbInterOodPt_eq {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {stPrev nextRoot st : Digest64} {s3 : InterSc3State mOut}
    {z0 z1 : GoldilocksExt5} {y : WhirQromY} {p : ℕ}
    (hA : dbAbsorbInfo D st = some (rBase + 4, stPrev, digest64Bytes nextRoot, y))
    (hs3 : dbInterSc3 entryOf rBase D stPrev = some s3)
    (hsc : xofScanTwoExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (p, z0, z1)) :
    dbInterOodPt entryOf rBase D st = some ⟨s3, nextRoot, z0, z1⟩ := by
  unfold dbInterOodPt; rw [hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    hs3, Option.bind_some]
  change (xofScanTwoExt5 (xofWords fun i : Fin 24 => y i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbInterOodVal_eq {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {stPrev d0 d1 st : Digest64} {s4 : InterOodPtState mOut}
    {v0 v1 : GoldilocksExt5} {y : WhirQromY}
    (hA : dbAbsorbInfo D st = some (rBase + 5, stPrev, digest64PairBytes d0 d1, y))
    (hs4 : dbInterOodPt entryOf rBase D stPrev = some s4)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1) :
    dbInterOodVal entryOf rBase D st = some ⟨s4, v0, v1⟩ := by
  unfold dbInterOodVal; rw [hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64Pair_eq, Option.bind_some,
    hs4, Option.bind_some, hv0, Option.bind_some, hv1, Option.map_some]

private theorem dbInterNextEntry_eq {ctx : WhirQromCtx} {k : Fin 4} {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    (hlog : ctx.logLeavesAt k < 64) (hq : (ctx.rcAt k).numQueries + 60 ≤ 192)
    {stPrev dPow st : Digest64} {nonce : UInt64} {s5 : InterOodValState mOut}
    {yAbs yPow : WhirQromY} {p : ℕ} {sr : GoldilocksExt5}
    (hA : dbAbsorbInfo D st = some (rBase + 6, stPrev, digest64Bytes dPow, yAbs))
    (hs5 : dbInterOodVal entryOf rBase D stPrev = some s5)
    (hPow : dbPowInfo D dPow = some (nonce, stPrev, yPow))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) (ctx.rcAt k).numQueries = some (p, sr)) :
    let ws := xofWords fun i : Fin 24 => yPow i.succ
    let srM := GoldilocksExt5.toModel sr
    let w₀ := dbExtractRoundWord D ctx.pAct k.val s5.s4.s3.s2.s1.entry.root
    let α0M := GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0
    let α1M := GoldilocksExt5.toModel s5.s4.s3.s2.α1
    let α2M := GoldilocksExt5.toModel s5.s4.s3.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let w₃ := foldWordStep α2M w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let qPts : Fin (ctx.rcAt k).numQueries → Fp5Model := fun j =>
      cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
        ⟨maskQueryWord (ctx.logLeavesAt k) (ws ⟨j.val, by omega⟩), maskQueryWord_lt hlog _⟩
    dbInterNextEntry ctx k entryOf rBase D st = some
      ⟨s5.s4.nextRoot,
       whirWeightShift s5.s4.s3.wt3 srM (GoldilocksExt5.toModel s5.s4.oodPt0)
         (GoldilocksExt5.toModel s5.s4.oodPt1) qPts,
       s5.s4.s3.claim3 + srM * GoldilocksExt5.toModel s5.oodVal0 +
         srM ^ 2 * GoldilocksExt5.toModel s5.oodVal1 +
         ∑ j : Fin (ctx.rcAt k).numQueries, srM ^ (3 + j.val) * w₃ (qPts j)⟩ := by
  unfold dbInterNextEntry
  rw [dite_eq_left hlog, dite_eq_left hq, hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    hs5, Option.bind_some, hPow, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) (ctx.rcAt k).numQueries).map _ = _
  rw [hsc]; rfl

private theorem dbR24OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st23 dRes st24 : Digest64} {s3 : InterSc3State ctx.m4} {res : Array GoldilocksExt5} {y24 : WhirQromY}
    (hA : dbAbsorbInfo D st24 = some (24, st23, digest64Bytes dRes, y24))
    (hs3 : dbInterSc3 (dbR20Entry ctx) 20 D st23 = some s3)
    (hRes : dbPreimageRes D (2 ^ ctx.fln) dRes = some res) :
    dbR24OfSt ctx D st24 = some ⟨s3, res⟩ := by
  unfold dbR24OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (24 : UInt64)), decodeDigest64_digest64Bytes,
    Option.bind_some, hs3, Option.bind_some, hRes, Option.map_some]

private theorem dbTermStart_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st24 pend st25 : Digest64} {r24 : R24State ctx} {y25 : WhirQromY}
    (hA : dbAbsorbInfo D st25 = some (25, st24, digest64Bytes pend, y25))
    (hr24 : dbR24OfSt ctx D st24 = some r24) :
    dbTermStart ctx D st25 =
      some ⟨r24.s3.wt3, polyTable ctx.fln (polyOfArrayExt5 r24.residual), r24.s3.claim3⟩ := by
  unfold dbTermStart; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (25 : UInt64)), hr24, Option.map_some]

private theorem r8BadQuerySet_eq_of_unique {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {r7 : R7State} {P₁ : Fp5Model[X]}
    (hP₁L1 : P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 r7.r6.root1)
    (hP₁Ood : P₁.eval (GoldilocksExt5.toModel r7.r6.ood1Pt0) = GoldilocksExt5.toModel r7.ood1Val0)
    (hUniq : ∀ P ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 r7.r6.root1,
      P.eval (GoldilocksExt5.toModel r7.r6.ood1Pt0) = GoldilocksExt5.toModel r7.ood1Val0 → P = P₁)
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
      foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
        (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
            (dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
          (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
        (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
      P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)).card < ctx.rc0.cert.thrLo) :
    r8BadQuerySet ctx D r7 =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
        foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
            (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
              (dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
            (cosetRep2 ctx.logDom0 ctx.logLeaves0))
          (cosetRep3 ctx.logDom0 ctx.logLeaves0)
          (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
        P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) := by
  classical
  unfold r8BadQuerySet r8BadQuerySetAux; dsimp only
  split_ifs with h1 h2
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2]
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2] at h2; exact False.elim (h2 hlt)
  · exact False.elim (h1 ⟨P₁, hP₁L1, hP₁Ood⟩)

private theorem interBadQuerySet_eq_of_unique {ctx : WhirQromCtx} {k kNext : Fin 4} {mOut : ℕ}
    {D : WhirQromX → Option WhirQromY} {s5 : InterOodValState mOut} {PNext : Fp5Model[X]}
    (hPL : PNext ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) s5.s4.nextRoot)
    (hPOod : PNext.eval (GoldilocksExt5.toModel s5.s4.oodPt0) = GoldilocksExt5.toModel s5.oodVal0)
    (hUniq : ∀ P ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) s5.s4.nextRoot,
      P.eval (GoldilocksExt5.toModel s5.s4.oodPt0) = GoldilocksExt5.toModel s5.oodVal0 → P = PNext)
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeavesAt k) =>
      foldWordStep (GoldilocksExt5.toModel s5.s4.s3.α2)
        (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.α1)
          (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0)
            (dbExtractRoundWord D ctx.pAct k.val s5.s4.s3.s2.s1.entry.root)
            (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
          (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
      PNext.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx)).card <
        (ctx.rcAt k).cert.thrLo) :
    interBadQuerySet ctx k kNext D s5 =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeavesAt k) =>
        foldWordStep (GoldilocksExt5.toModel s5.s4.s3.α2)
          (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.α1)
            (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0)
              (dbExtractRoundWord D ctx.pAct k.val s5.s4.s3.s2.s1.entry.root)
              (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
            (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
          (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
          (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
        PNext.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) := by
  classical
  unfold interBadQuerySet interBadQuerySetAux; dsimp only
  split_ifs with h1 h2
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2]
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2] at h2; exact False.elim (h2 hlt)
  · exact False.elim (h1 ⟨PNext, hPL, hPOod⟩)

private theorem r25BadQuerySet_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {r24 : R24State ctx}
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves3) =>
      foldWordStep (GoldilocksExt5.toModel r24.s3.α2)
        (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.α1)
          (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.s1.α0)
            (dbExtractRoundWord D ctx.pAct 3 r24.s3.s2.s1.entry.root)
            (cosetRep1 ctx.logDom3 ctx.logLeaves3))
          (cosetRep2 ctx.logDom3 ctx.logLeaves3))
        (cosetRep3 ctx.logDom3 ctx.logLeaves3)
        (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx) =
      (polyOfArrayExt5 r24.residual).eval (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx)).card <
        ctx.rc3.cert.thrLo) :
    r25BadQuerySet ctx D r24 =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves3) =>
        foldWordStep (GoldilocksExt5.toModel r24.s3.α2)
          (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.α1)
            (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.s1.α0)
              (dbExtractRoundWord D ctx.pAct 3 r24.s3.s2.s1.entry.root)
              (cosetRep1 ctx.logDom3 ctx.logLeaves3))
            (cosetRep2 ctx.logDom3 ctx.logLeaves3))
          (cosetRep3 ctx.logDom3 ctx.logLeaves3)
          (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx) =
        (polyOfArrayExt5 r24.residual).eval (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx) := by
  classical
  unfold r25BadQuerySet r25BadQuerySetAux; dsimp only
  rw [ite_eq_left hlt]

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

private theorem castTermScState_wt {a b : ℕ} (h : a = b) (ts : TermScState a) (f : Fin b → Bool) :
    (castTermScState h ts).wt f = ts.wt (f ∘ finCongr h) := by subst h; rfl

private theorem castTermScState_poly {a b : ℕ} (h : a = b) (ts : TermScState a) (f : Fin b → Bool) :
    (castTermScState h ts).poly f = ts.poly (f ∘ finCongr h) := by subst h; rfl

private theorem castTermScState_claim {a b : ℕ} (h : a = b) (ts : TermScState a) :
    (castTermScState h ts).claim = ts.claim := by subst h; rfl

private theorem whirClaimSum_castTerm {a b : ℕ} (h : a = b) (ts : TermScState a) :
    whirClaimSum (castTermScState h ts).wt (castTermScState h ts).poly =
      whirClaimSum ts.wt ts.poly := by subst h; rfl

private theorem mleEval_castTerm_wt {a b : ℕ} (h : a = b) (ts : TermScState a)
    (s : Fin b → Fp5Model) :
    Multilinear.mleEval (castTermScState h ts).wt s =
      Multilinear.mleEval ts.wt (s ∘ finCongr h) := by subst h; rfl

private theorem mleEval_castTerm_poly {a b : ℕ} (h : a = b) (ts : TermScState a)
    (s : Fin b → Fp5Model) :
    Multilinear.mleEval (castTermScState h ts).poly s =
      Multilinear.mleEval ts.poly (s ∘ finCongr h) := by subst h; rfl

/-- Recursive terminal sumcheck state at step `j ≤ fln` (top-level `def` for clean unfolding). -/
private noncomputable def termScStateAt (fln : ℕ) (ts0 : TermScState fln)
    (c0s c2s : Fin fln → GoldilocksExt5) (tail : Array GoldilocksExt5) :
    (j : ℕ) → TermScState (fln - j)
  | 0 => castTermScState (Nat.sub_zero fln).symm ts0
  | j + 1 =>
    if hj : j < fln then
      termScStepOpt
        (castTermScState (by omega : fln - j = (fln - (j + 1)) + 1)
          (termScStateAt fln ts0 c0s c2s tail j))
        (c0s ⟨j, hj⟩) (c2s ⟨j, hj⟩) tail[j]!
    else
      ⟨fun _ => 0, fun _ => 0, 0⟩

private theorem termScStateAt_succ {fln : ℕ} (ts0 : TermScState fln)
    (c0s c2s : Fin fln → GoldilocksExt5) (tail : Array GoldilocksExt5) {j : ℕ} (hj : j < fln) :
    termScStateAt fln ts0 c0s c2s tail (j + 1) =
      termScStepOpt
        (castTermScState (by omega : fln - j = (fln - (j + 1)) + 1)
          (termScStateAt fln ts0 c0s c2s tail j))
        (c0s ⟨j, hj⟩) (c2s ⟨j, hj⟩) tail[j]! := by
  rw [termScStateAt, dite_eq_left hj]

private theorem termScStepOpt_mleEval_wt {m : ℕ} (ts : TermScState (m + 1))
    (c0 c2 α : GoldilocksExt5) (s : Fin m → Fp5Model) :
    Multilinear.mleEval (termScStepOpt ts c0 c2 α).wt s =
      Multilinear.mleEval ts.wt (Fin.cons (GoldilocksExt5.toModel α) s) :=
  mleEval_foldFirst (GoldilocksExt5.toModel α) ts.wt s

private theorem termScStepOpt_mleEval_poly {m : ℕ} (ts : TermScState (m + 1))
    (c0 c2 α : GoldilocksExt5) (s : Fin m → Fp5Model) :
    Multilinear.mleEval (termScStepOpt ts c0 c2 α).poly s =
      Multilinear.mleEval ts.poly (Fin.cons (GoldilocksExt5.toModel α) s) :=
  mleEval_foldFirst (GoldilocksExt5.toModel α) ts.poly s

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

/-! ## 7. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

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

end Cryptix.CertiWHIR.Qrom

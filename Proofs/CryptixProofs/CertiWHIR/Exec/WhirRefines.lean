import Cryptix.CertiWHIR
import CryptixProofs.CertiFRI.P3.GoldilocksExt5
import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import CryptixProofs.CertiWHIR.Theory.Multilinear
import CryptixProofs.CertiWHIR.Theory.Sumcheck
import CryptixProofs.CertiWHIR.Theory.WhirMCA
import CryptixProofs.CertiWHIR.Theory.WhirRbr

/-!
# Executable-to-Model Refinement & Algebraic Soundness Bridge for `Cryptix.CertiWHIR`

Connects the Mathlib-free executable verifier (`Cryptix/CertiWHIR/{Params,Multilinear,Sumcheck,Wire,
Verify,VerifyZk}.lean`) directly to the mathematical models in `CryptixProofs.CertiWHIR.Theory.*`:

1. **`TwoCursor` framing & exact cursor meeting (`front == back`).**
2. **Odd-characteristic arithmetic, folding, sumcheck, and `powEval` weight refinement.**
3. **Executable `WhirParamCert` → `WhirMCA.WhirLadderCert` bridge** for ALL 4 locked presets
   (`v7JWhirLadder`, `v7JZkWhirLadder`, `cdhz25WhirLadder`, `cdhz25ZkWhirLadder`, matching
   `exec.params.activeParams`!).
4. **Executable oracle-parameterized verifier acceptance guards:**
   * `verifyTransparentMultiWith_guards`
   * `verifyZkMultiWith_maskTarget_before_zookRho`: proves directly from the executable Lean
     verifier that `maskTarget` is read AND observed under `.whirSumcheck` **strictly before**
     `zookRho` and `batchGamma` are squeezed (`P0-1.1`), AND `verifyWhirCoreWith` runs on the
     MSB-blinded parameter set `p.zkExtParams` at `evalPoint.push GoldilocksExt5.zero` (`P0-1.2`)!
5. **Explicit pruned binary Merkle binding (`whirPrunedOpening_binding_explicit`):**
   tracks the exact leaf byte arrays and `whirNode` internal compression pairs along accepted
   `prunedMmcs (whirMerkleHasherWith H leafDom)` openings.
6. **Genuine algebraic soundness peeling & backwards extraction (`P0-1.3`):**
   * `whir_transparent_claim_peeling`, `whir_zook_claim_peeling`,
     `whir_zook_p011_forgery_triggers_batch2`
   * `whir_sumcheck_chain_sound`, `whir_round_query_or_agree`,
     `whir_fold_step_mca_extract`, `whir_col_mca_peel_extract`, `whir_zook_col_mca_peel`
   * `transcriptStep`, `whirDoomedFin_not_stepBad`
-/

namespace Cryptix.CertiWHIR.Exec.Refines

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.PcsRbr
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Sumcheck
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.WhirRbr
open scoped BigOperators

/-! ## 1. `TwoCursor` Framing & Exact Cursor-Meeting Refinement -/

/-- Exact characterization of transparent `Ix 0.6.0` header decoding (`[0xF9, 0x04, 0x00, 0x06]`). -/
theorem twoCursor_init_transparent_iff (bytes : ByteArray) (c : TwoCursor) :
    TwoCursor.init bytes = some (.transparent, c) ↔
      4 ≤ bytes.size ∧ bytes[0]! = 0xF9 ∧ bytes[1]! = 0x04 ∧
        bytes[2]! = 0x00 ∧ bytes[3]! = 0x06 ∧ c = ⟨bytes, 4, bytes.size⟩ := by
  unfold TwoCursor.init
  constructor
  · intro h
    by_cases hsz : bytes.size < 4
    · simp [hsz] at h
    · simp only [hsz, ↓reduceIte] at h
      by_cases hhdr : bytes[0]! != 0xF9 || bytes[2]! != 0x00 || bytes[3]! != 0x06
      · simp [hhdr] at h
      · simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hm4 : bytes[1]! == 0x04
        · simp only [hm4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at h
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hhdr
          exact ⟨Nat.le_of_not_lt hsz, hhdr.1.1, eq_of_beq hm4, hhdr.1.2, hhdr.2, h.symm⟩
        · by_cases hm5 : bytes[1]! == 0x05 <;> simp [hm4, hm5] at h
  · rintro ⟨hsz, h0, h1, h2, h3, rfl⟩
    have hnot : ¬ bytes.size < 4 := Nat.not_lt.mpr hsz
    simp [hnot, h0, h1, h2, h3]

/-- Exact characterization of hiding ZK `Ix 0.6.0` header decoding (`[0xF9, 0x05, 0x00, 0x06]`). -/
theorem twoCursor_init_zk_iff (bytes : ByteArray) (c : TwoCursor) :
    TwoCursor.init bytes = some (.zk, c) ↔
      4 ≤ bytes.size ∧ bytes[0]! = 0xF9 ∧ bytes[1]! = 0x05 ∧
        bytes[2]! = 0x00 ∧ bytes[3]! = 0x06 ∧ c = ⟨bytes, 4, bytes.size⟩ := by
  unfold TwoCursor.init
  constructor
  · intro h
    by_cases hsz : bytes.size < 4
    · simp [hsz] at h
    · simp only [hsz, ↓reduceIte] at h
      by_cases hhdr : bytes[0]! != 0xF9 || bytes[2]! != 0x00 || bytes[3]! != 0x06
      · simp [hhdr] at h
      · simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hm4 : bytes[1]! == 0x04
        · simp [hm4] at h
        · by_cases hm5 : bytes[1]! == 0x05
          · simp only [hm4, Bool.false_eq_true, ↓reduceIte, hm5, Option.some.injEq,
              Prod.mk.injEq, true_and] at h
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hhdr
            exact ⟨Nat.le_of_not_lt hsz, hhdr.1.1, eq_of_beq hm5, hhdr.1.2, hhdr.2, h.symm⟩
          · simp [hm4, hm5] at h
  · rintro ⟨hsz, h0, h1, h2, h3, rfl⟩
    have hnot : ¬ bytes.size < 4 := Nat.not_lt.mpr hsz
    simp [hnot, h0, h1, h2, h3]

/-- Any header whose version bytes are not `[0x00, 0x06]` (e.g., `[0x01, 0x00]`) fails closed. -/
theorem twoCursor_init_none_of_bad_version (bytes : ByteArray)
    (hbad : bytes[2]! ≠ 0x00 ∨ bytes[3]! ≠ 0x06) :
    TwoCursor.init bytes = none := by
  unfold TwoCursor.init
  by_cases hsz : bytes.size < 4
  · simp [hsz]
  · rcases hbad with h2 | h3
    · simp [hsz, h2]
    · simp [hsz, h3]

/-- Transparent and ZK header prefixes are mutually disjoint (`0x04 ≠ 0x05`). -/
theorem twoCursor_init_mode_disjoint (bytes : ByteArray) (c1 c2 : TwoCursor) :
    ¬ (TwoCursor.init bytes = some (.transparent, c1) ∧
       TwoCursor.init bytes = some (.zk, c2)) := by
  rintro ⟨h1, h2⟩
  have heq := h1.symm.trans h2
  injection heq with hp
  cases congrArg Prod.fst hp

/-- Exact cursor-meeting characterization: `c.finish = true ↔ c.front = c.back`
(zero unread bytes and zero trailing bytes). -/
theorem twoCursor_finish_iff (c : TwoCursor) : c.finish = true ↔ c.front = c.back := by
  unfold TwoCursor.finish
  exact beq_iff_eq

/-- Front-cursor byte reads advance `front` by exactly `n`, preserve `back`, and enforce
`front + n ≤ back ≤ bytes.size`. -/
theorem readFrontBytes_cursor_eq {c c' : TwoCursor} {n : Nat} {bs : ByteArray}
    (h : c.readFrontBytes n = some (c', bs)) :
    c.front + n ≤ c.back ∧ c.back ≤ c.bytes.size ∧
      c'.bytes = c.bytes ∧ c'.front = c.front + n ∧ c'.back = c.back ∧
      bs = c.bytes.extract c.front (c.front + n) := by
  unfold TwoCursor.readFrontBytes at h
  by_cases hb : c.front + n ≤ c.back ∧ c.back ≤ c.bytes.size
  · simp only [decide_eq_true hb.1, decide_eq_true hb.2, Bool.and_self, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hb.1, hb.2, rfl, rfl, rfl, rfl⟩
  · have hfalse : (decide (c.front + n ≤ c.back) && decide (c.back ≤ c.bytes.size)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      tauto
    simp [hfalse] at h

/-- Back-cursor byte reads retreat `back` by exactly `n`, preserve `front`, and enforce
`front + n ≤ back ≤ bytes.size`. -/
theorem readBackBytes_cursor_eq {c c' : TwoCursor} {n : Nat} {bs : ByteArray}
    (h : c.readBackBytes n = some (c', bs)) :
    c.front + n ≤ c.back ∧ c.back ≤ c.bytes.size ∧
      c'.bytes = c.bytes ∧ c'.front = c.front ∧ c'.back = c.back - n ∧
      bs = c.bytes.extract (c.back - n) c.back := by
  unfold TwoCursor.readBackBytes at h
  by_cases hb : c.front + n ≤ c.back ∧ c.back ≤ c.bytes.size
  · simp only [decide_eq_true hb.1, decide_eq_true hb.2, Bool.and_self, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hb.1, hb.2, rfl, rfl, rfl, rfl⟩
  · have hfalse : (decide (c.front + n ≤ c.back) && decide (c.back ≤ c.bytes.size)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      tauto
    simp [hfalse] at h

/-- Reading a canonical `GoldilocksExt5` element from the front cursor advances `front` by `40`
and decodes via `GoldilocksExt5.ofBytesAt?`. -/
theorem readFrontExt5_sound {c c' : TwoCursor} {x : GoldilocksExt5}
    (h : c.readFrontExt5 = some (c', x)) :
    c.front + 40 ≤ c.back ∧ c.back ≤ c.bytes.size ∧
      c'.bytes = c.bytes ∧ c'.front = c.front + 40 ∧ c'.back = c.back ∧
      GoldilocksExt5.ofBytesAt? c.bytes c.front = some x := by
  unfold TwoCursor.readFrontExt5 at h
  by_cases hb : c.front + 40 ≤ c.back ∧ c.back ≤ c.bytes.size
  · simp only [decide_eq_true hb.1, decide_eq_true hb.2, Bool.and_self, ↓reduceIte] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨y, hy, hpair⟩
    cases hpair
    exact ⟨hb.1, hb.2, rfl, rfl, rfl, hy⟩
  · have hfalse : (decide (c.front + 40 ≤ c.back) && decide (c.back ≤ c.bytes.size)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      tauto
    simp [hfalse] at h

/-! ## 2. Odd-Characteristic Folding, Sumcheck, and Weight Refinement -/

/-- Exact refinement of executable `Cryptix.CertiWHIR.foldPair` to odd-characteristic folding
`(1 - α) * a + α * b` in `Fp5Model`. -/
theorem foldPair_refines (α a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (Cryptix.CertiWHIR.foldPair α a b) =
      (1 - GoldilocksExt5.toModel α) * GoldilocksExt5.toModel a +
        GoldilocksExt5.toModel α * GoldilocksExt5.toModel b := by
  change GoldilocksExt5.toModel ((1 - α) * a + α * b) = _
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub,
    GoldilocksExt5.toModel_one, GoldilocksExt5.toModel_mul]

/-- Exact refinement of `Cryptix.CertiWHIR.sumcheckRecoverC1` to `Cryptix.CertiWHIR.Sumcheck.recoverC1` (`d = 2`):
`c_1 = claim - 2 * c_0 - c_2`. -/
theorem sumcheckRecoverC1_refines (claim c0 c2 : GoldilocksExt5) :
    GoldilocksExt5.toModel (Cryptix.CertiWHIR.sumcheckRecoverC1 claim c0 c2) =
      Cryptix.CertiWHIR.Sumcheck.recoverC1 (d := 2)
        (GoldilocksExt5.toModel claim) (GoldilocksExt5.toModel c0)
        (fun _ => GoldilocksExt5.toModel c2) := by
  change GoldilocksExt5.toModel (((claim - c0) - c0) - c2) = _
  rw [GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_sub]
  unfold Cryptix.CertiWHIR.Sumcheck.recoverC1
  simp only [Nat.reduceSub, Finset.univ_unique, Finset.sum_singleton]
  ring

/-- Exact refinement of `Cryptix.CertiWHIR.sumcheckEvalDeg2` to `Cryptix.CertiWHIR.Sumcheck.evalReducedPoly`
for `c_1 = sumcheckRecoverC1 claim c0 c2`. -/
theorem sumcheckEvalDeg2_refines (claim c0 c2 α : GoldilocksExt5) :
    GoldilocksExt5.toModel
        (Cryptix.CertiWHIR.sumcheckEvalDeg2 c0 (Cryptix.CertiWHIR.sumcheckRecoverC1 claim c0 c2) c2 α) =
      Cryptix.CertiWHIR.Sumcheck.evalReducedPoly (d := 2)
        (GoldilocksExt5.toModel claim) (GoldilocksExt5.toModel c0)
        (fun _ => GoldilocksExt5.toModel c2) (GoldilocksExt5.toModel α) := by
  change GoldilocksExt5.toModel (c0 + α * (Cryptix.CertiWHIR.sumcheckRecoverC1 claim c0 c2 + α * c2)) = _
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_add,
    GoldilocksExt5.toModel_mul, sumcheckRecoverC1_refines]
  unfold Cryptix.CertiWHIR.Sumcheck.evalReducedPoly
  simp only [Nat.reduceSub, Finset.univ_unique, Finset.sum_singleton, Fin.val_eq_zero,
    Nat.zero_add]
  ring

/-- `sumcheckRecoverC1` always satisfies the executable odd-char degree-2 check `h(0) + h(1) = claim`. -/
theorem sumcheckCheckDeg2_recoverC1 (claim c0 c2 : GoldilocksExt5) :
    GoldilocksExt5.toModel c0 +
        (GoldilocksExt5.toModel c0 +
          GoldilocksExt5.toModel (Cryptix.CertiWHIR.sumcheckRecoverC1 claim c0 c2) +
          GoldilocksExt5.toModel c2) =
      GoldilocksExt5.toModel claim := by
  rw [sumcheckRecoverC1_refines]
  unfold Cryptix.CertiWHIR.Sumcheck.recoverC1
  simp only [Nat.reduceSub, Finset.univ_unique, Finset.sum_singleton]
  ring

/-- Exact refinement of one factor of `Cryptix.CertiWHIR.eqEval` to one factor of
`Cryptix.CertiWHIR.Multilinear.eqPoly`. -/
theorem eqFactor_refines (x y : GoldilocksExt5) :
    GoldilocksExt5.toModel
        (((GoldilocksExt5.one.sub x).mul (GoldilocksExt5.one.sub y)).add (x.mul y)) =
      (1 - GoldilocksExt5.toModel x) * (1 - GoldilocksExt5.toModel y) +
        GoldilocksExt5.toModel x * GoldilocksExt5.toModel y := by
  change GoldilocksExt5.toModel ((1 - x) * (1 - y) + x * y) = _
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub,
    GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_one, GoldilocksExt5.toModel_mul]

/-- Exact refinement of one factor of `Cryptix.CertiWHIR.univariateWeightEval` (`#431` `powEval` fix):
`(1 - s) + s * z^(2^j)` equals `(1 - s) * 1 + s * (tensorPoint z j)` in `Fp5Model`. -/
theorem univariateWeightFactor_refines (s z : GoldilocksExt5) (b : Bool)
    (hs : GoldilocksExt5.toModel s = bitF b) :
    GoldilocksExt5.toModel ((GoldilocksExt5.one.sub s).add (s.mul z)) =
      if b then GoldilocksExt5.toModel z else 1 := by
  change GoldilocksExt5.toModel ((1 - s) + s * z) = _
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_one,
    GoldilocksExt5.toModel_mul, hs]
  cases b <;> simp

/-! ## 3. Executable `WhirParamCert` → Mathematical `WhirMCA.WhirLadderCert` Bridge -/

/-- Convert an executable `Cryptix.CertiWHIR.WhirRoundCert` to a `Cryptix.CertiWHIR.WhirMCA.WhirRoundCert`. -/
def toMcaRoundCert (rc : Cryptix.CertiWHIR.WhirRoundCert) : Cryptix.CertiWHIR.WhirMCA.WhirRoundCert :=
  ⟨⟨rc.kappa, rc.logInvRate, rc.slackNum, rc.sqrtNum⟩, rc.numQueries, rc.queryPowBits⟩

/-- Convert an executable `Cryptix.CertiWHIR.WhirParamCert` to a `Cryptix.CertiWHIR.WhirMCA.WhirLadderCert`
using `c.params.activeParams` (transparent `c.params`, or MSB-blinded `c.params.zkExtParams` in ZK mode). -/
def toMcaLadderCert (c : Cryptix.CertiWHIR.WhirParamCert) : Cryptix.CertiWHIR.WhirMCA.WhirLadderCert where
  initLogMsg := c.params.activeParams.logNumRows
  initLogBlowup := c.params.activeParams.logBlowup0
  foldK := c.params.activeParams.foldingFactor
  domainShrink := c.params.activeParams.domainShrink
  logFinalPolyLen := c.params.activeParams.logFinalPolyLen
  oodSamples := c.params.activeParams.oodSamples
  qpow := c.params.activeParams.queryPowBits
  rounds := c.rounds.map toMcaRoundCert

/-- Mode-indexed `v7-J` MCA ladder (`v7JWhirLadder` for `.transparent`, MSB-blinded
`v7JZkWhirLadder` for `.zk`). -/
def v7JLadderFor : WhirMode → Cryptix.CertiWHIR.WhirMCA.WhirLadderCert
  | .transparent => Cryptix.CertiWHIR.WhirMCA.v7JWhirLadder
  | .zk => Cryptix.CertiWHIR.WhirMCA.v7JZkWhirLadder

/-- Mode-indexed `CDHZ25` MCA ladder (`cdhz25WhirLadder` for `.transparent`, MSB-blinded
`cdhz25ZkWhirLadder` for `.zk`). -/
def cdhz25LadderFor : WhirMode → Cryptix.CertiWHIR.WhirMCA.WhirLadderCert
  | .transparent => Cryptix.CertiWHIR.WhirMCA.cdhz25WhirLadder
  | .zk => Cryptix.CertiWHIR.WhirMCA.cdhz25ZkWhirLadder

/-- Exact active-ladder geometry match + threshold monotonicity between executable
`Cryptix.CertiWHIR.v7JCert mode` and `v7JLadderFor mode` (transparent `[100, 70, 54, 44]`
and MSB-blinded ZK `[84, 61, 49, 41]`). -/
theorem v7JCert_exec_matches_v7JWhirLadder (mode : WhirMode) :
    let exec := Cryptix.CertiWHIR.v7JCert mode
    let pAct := exec.params.activeParams
    let mca := v7JLadderFor mode
    pAct.logNumRows = mca.initLogMsg ∧
    pAct.logBlowup0 = mca.initLogBlowup ∧
    pAct.foldingFactor = mca.foldK ∧
    pAct.domainShrink = mca.domainShrink ∧
    pAct.logFinalPolyLen = mca.logFinalPolyLen ∧
    pAct.oodSamples = mca.oodSamples ∧
    pAct.queryPowBits = mca.qpow ∧
    exec.rounds.length = mca.rounds.length ∧
    (∀ i, ∀ (hi : i < exec.rounds.length),
      let er := exec.rounds[i]
      let mr := mca.rounds[i]'(by cases mode <;> simpa [exec, mca, v7JLadderFor,
        Cryptix.CertiWHIR.v7JCert, v7JWhirLadder, v7JZkWhirLadder] using hi)
      er.kappa = mr.cert.κ ∧
      er.logInvRate = mr.cert.R ∧
      er.numQueries = mr.numQueries ∧
      er.queryPowBits = mr.qpow ∧
      er.thrHi - 1 ≤ mr.cert.thrHi) ∧
    exec.checkOK = true ∧
    mca.OK := by
  cases mode with
  | transparent =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Cryptix.CertiWHIR.v7JCert_transparent_ok,
      v7JWhirLadder_ok⟩
    have haux : ∀ k : Fin 4,
        let er := (Cryptix.CertiWHIR.v7JCert .transparent).rounds[k.1]'k.2
        let mr := v7JWhirLadder.rounds[k.1]'k.2
        er.kappa = mr.cert.κ ∧ er.logInvRate = mr.cert.R ∧
        er.numQueries = mr.numQueries ∧ er.queryPowBits = mr.qpow ∧
        er.thrHi - 1 ≤ mr.cert.thrHi := by
      intro k; fin_cases k <;> decide +kernel
    intro i hi
    exact haux ⟨i, hi⟩
  | zk =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Cryptix.CertiWHIR.v7JCert_zk_ok,
      v7JZkWhirLadder_ok⟩
    have haux : ∀ k : Fin 4,
        let er := (Cryptix.CertiWHIR.v7JCert .zk).rounds[k.1]'k.2
        let mr := v7JZkWhirLadder.rounds[k.1]'k.2
        er.kappa = mr.cert.κ ∧ er.logInvRate = mr.cert.R ∧
        er.numQueries = mr.numQueries ∧ er.queryPowBits = mr.qpow ∧
        er.thrHi - 1 ≤ mr.cert.thrHi := by
      intro k; fin_cases k <;> decide +kernel
    intro i hi
    exact haux ⟨i, hi⟩

/-- Exact active-ladder geometry match + threshold monotonicity between executable
`Cryptix.CertiWHIR.cdhz25Cert mode` and `cdhz25LadderFor mode` (transparent `[106, 73, 56, 46]`
and MSB-blinded ZK `[86, 63, 50, 41]`). -/
theorem cdhz25Cert_exec_matches_cdhz25WhirLadder (mode : WhirMode) :
    let exec := Cryptix.CertiWHIR.cdhz25Cert mode
    let pAct := exec.params.activeParams
    let mca := cdhz25LadderFor mode
    pAct.logNumRows = mca.initLogMsg ∧
    pAct.logBlowup0 = mca.initLogBlowup ∧
    pAct.foldingFactor = mca.foldK ∧
    pAct.domainShrink = mca.domainShrink ∧
    pAct.logFinalPolyLen = mca.logFinalPolyLen ∧
    pAct.oodSamples = mca.oodSamples ∧
    pAct.queryPowBits = mca.qpow ∧
    exec.rounds.length = mca.rounds.length ∧
    (∀ i, ∀ (hi : i < exec.rounds.length),
      let er := exec.rounds[i]
      let mr := mca.rounds[i]'(by cases mode <;> simpa [exec, mca, cdhz25LadderFor,
        Cryptix.CertiWHIR.cdhz25Cert, cdhz25WhirLadder, cdhz25ZkWhirLadder] using hi)
      er.kappa = mr.cert.κ ∧
      er.logInvRate = mr.cert.R ∧
      er.numQueries = mr.numQueries ∧
      er.queryPowBits = mr.qpow ∧
      er.thrHi - 1 ≤ mr.cert.thrHi) ∧
    exec.checkOK = true ∧
    mca.OK := by
  cases mode with
  | transparent =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Cryptix.CertiWHIR.cdhz25Cert_transparent_ok,
      cdhz25WhirLadder_ok⟩
    have haux : ∀ k : Fin 4,
        let er := (Cryptix.CertiWHIR.cdhz25Cert .transparent).rounds[k.1]'k.2
        let mr := cdhz25WhirLadder.rounds[k.1]'k.2
        er.kappa = mr.cert.κ ∧ er.logInvRate = mr.cert.R ∧
        er.numQueries = mr.numQueries ∧ er.queryPowBits = mr.qpow ∧
        er.thrHi - 1 ≤ mr.cert.thrHi := by
      intro k; fin_cases k <;> decide +kernel
    intro i hi
    exact haux ⟨i, hi⟩
  | zk =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Cryptix.CertiWHIR.cdhz25Cert_zk_ok,
      cdhz25ZkWhirLadder_ok⟩
    have haux : ∀ k : Fin 4,
        let er := (Cryptix.CertiWHIR.cdhz25Cert .zk).rounds[k.1]'k.2
        let mr := cdhz25ZkWhirLadder.rounds[k.1]'k.2
        er.kappa = mr.cert.κ ∧ er.logInvRate = mr.cert.R ∧
        er.numQueries = mr.numQueries ∧ er.queryPowBits = mr.qpow ∧
        er.thrHi - 1 ≤ mr.cert.thrHi := by
      intro k; fin_cases k <;> decide +kernel
    intro i hi
    exact haux ⟨i, hi⟩

/-! ## 4. Executable Verifier Acceptance Guards (`P0-1.1` Strict FS Order & `P0-1.2` MSB Blinding) -/

/-- Acceptance by oracle-parameterized `Cryptix.CertiWHIR.verifyTransparentMultiWith H` enforces
exact transparent `Ix 0.6.0` framing (`[0xF9, 0x04, 0x00, 0x06]`), `p.mode = .transparent`,
`p.shapeValid = true`, exact `evalPoint`/`targets` lengths, exact Fiat-Shamir challenge
order (`root0` → `batchGamma` → `baseOods` → `combRand`), and acceptance of `verifyWhirCoreWith H ... none`. -/
theorem verifyTransparentMultiWith_guards {H : WhirHashOracle} {p : WhirParams}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (hacc : Cryptix.CertiWHIR.verifyTransparentMultiWith H p evalPoint targets proof = true) :
    p.mode = .transparent ∧
    p.shapeValid = true ∧
    evalPoint.size = p.logNumRows ∧
    targets.size = p.numCols ∧
    4 ≤ proof.size ∧
    proof[0]! = 0xF9 ∧ proof[1]! = 0x04 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
    ∃ (cur0 cur1 cur2 : TwoCursor) (ch2 ch3 ch4 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      let ch0 := initWhirChallengerMultiWith H p evalPoint targets
      let ch1 := ch0.observeDigest64 root0
      sampleChallengeExt5With H ch1 = some (ch2, batchGamma) ∧
      readOodSamplesWith H cur1 ch2 p.oodSamples = some (cur2, ch3, baseOods) ∧
      sampleChallengeExt5With H ch3 = some (ch4, combRand) ∧
      Cryptix.CertiWHIR.verifyWhirCoreWith H p cur2 ch4 evalPoint claim0 root0 batchGamma baseOods
        combRand none = true := by
  unfold Cryptix.CertiWHIR.verifyTransparentMultiWith at hacc
  rw [Option.isSome_iff_exists] at hacc
  obtain ⟨_, hrun⟩ := hacc
  by_cases hg : p.mode != .transparent || !p.shapeValid ||
      evalPoint.size != p.logNumRows || targets.size != p.numCols
  · simp [hg] at hrun
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrun
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
      Decidable.not_not] at hg
    obtain ⟨⟨⟨hmode, hshape⟩, heval⟩, htarg⟩ := hg
    cases hinit : TwoCursor.init proof with
    | none => simp [hinit] at hrun
    | some mc =>
      rcases mc with ⟨mode, cur0⟩
      simp [hinit] at hrun
      rcases hrun with ⟨rfl, hrun⟩
      have hhdr := (twoCursor_init_transparent_iff proof cur0).mp hinit
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur1, root0⟩, hroot0, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch2, batchGamma⟩, hgamma, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨_, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur2, ch3, baseOods⟩, hoods, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch4, combRand⟩, hcomb, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨claim0, _, hrun⟩
      refine ⟨hmode, Bool.eq_true_of_not_eq_false hshape, heval, htarg, hhdr.1, hhdr.2.1,
        hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, cur0, cur1, cur2, ch2, ch3, ch4, claim0,
        root0, batchGamma, baseOods, combRand, hhdr.2.2.2.2.2, hroot0, hgamma, hoods, hcomb, ?_⟩
      by_contra hcore
      have hcf : Cryptix.CertiWHIR.verifyWhirCoreWith H p cur2 ch4 evalPoint claim0 root0 batchGamma
          baseOods combRand none = false := Bool.eq_false_iff.mpr hcore
      simp [hcf] at hrun

/-- **Executable `P0-1.1` Strict ZOOK Fiat-Shamir Order + `P0-1.2` Unconditional MSB-Blinding Guard:**
Acceptance by `Cryptix.CertiWHIR.verifyZkMultiWith H` enforces:
1. Exact hiding ZK `Ix 0.6.0` framing (`[0xF9, 0x05, 0x00, 0x06]`), `p.mode = .zk`,
   `p.zkSaltBytes = 64`, `p.shapeValid = true`, `evalPoint.size = p.logNumRows`, `targets.size = p.numCols`.
2. **Strict `P0-1.1` FS order:** `root0` is read & observed, THEN `maskTarget` is read AND
   observed under `.whirSumcheck` (`ch2 = observeTaggedWith H ch1 .whirSumcheck ...`),
   STRICTLY BEFORE `zookRho` (`sampleChallengeExt5With H ch2 = some (ch3, zookRho)`) and
   `batchGamma` (`sampleChallengeExt5With H ch3 = some (ch4, batchGamma)`) are squeezed!
3. **Unconditional `P0-1.2` MSB blinding:** `verifyWhirCoreWith H` executes on `p.zkExtParams`
   (`logNumRows + 1`, `logFinalPolyLen + 1`) at `evalPoint.push GoldilocksExt5.zero`! -/
theorem verifyZkMultiWith_maskTarget_before_zookRho {H : WhirHashOracle} {p : WhirParams}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (hacc : Cryptix.CertiWHIR.verifyZkMultiWith H p evalPoint targets proof = true) :
    p.mode = .zk ∧
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    evalPoint.size = p.logNumRows ∧
    targets.size = p.numCols ∧
    4 ≤ proof.size ∧
    proof[0]! = 0xF9 ∧ proof[1]! = 0x05 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
    ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (maskTarget zookRho batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      cur1.readFrontExt5 = some (cur2, maskTarget) ∧
      let ch0 := initWhirChallengerMultiWith H p evalPoint targets
      let ch1 := ch0.observeDigest64 root0
      let ch2 := observeTaggedWith H ch1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      sampleChallengeExt5With H ch2 = some (ch3, zookRho) ∧
      sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
      readOodSamplesWith H cur2 ch4 p.oodSamples = some (cur3, ch5, baseOods) ∧
      sampleChallengeExt5With H ch5 = some (ch6, combRand) ∧
      Cryptix.CertiWHIR.verifyWhirCoreWith H p.zkExtParams cur3 ch6
        (evalPoint.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
        (some zookRho) = true := by
  unfold Cryptix.CertiWHIR.verifyZkMultiWith at hacc
  rw [Option.isSome_iff_exists] at hacc
  obtain ⟨_, hrun⟩ := hacc
  by_cases hg : p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      evalPoint.size != p.logNumRows || targets.size != p.numCols
  · simp [hg] at hrun
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrun
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
      Decidable.not_not] at hg
    obtain ⟨⟨⟨⟨hmode, hsalt⟩, hshape⟩, heval⟩, htarg⟩ := hg
    cases hinit : TwoCursor.init proof with
    | none => simp [hinit] at hrun
    | some mc =>
      rcases mc with ⟨mode, cur0⟩
      simp [hinit] at hrun
      rcases hrun with ⟨rfl, hrun⟩
      have hhdr := (twoCursor_init_zk_iff proof cur0).mp hinit
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur1, root0⟩, hroot0, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur2, maskTarget⟩, hmask, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch3, zookRho⟩, hrho, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch4, batchGamma⟩, hgamma, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨_, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur3, ch5, baseOods⟩, hoods, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch6, combRand⟩, hcomb, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨claim0, _, hrun⟩
      refine ⟨hmode, hsalt, Bool.eq_true_of_not_eq_false hshape, heval, htarg, hhdr.1, hhdr.2.1,
        hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6,
        claim0, root0, maskTarget, zookRho, batchGamma, baseOods, combRand,
        hhdr.2.2.2.2.2, hroot0, hmask, hrho, hgamma, hoods, hcomb, ?_⟩
      by_contra hcore
      have hcf : Cryptix.CertiWHIR.verifyWhirCoreWith H p.zkExtParams cur3 ch6
          (evalPoint.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
          (some zookRho) = false := Bool.eq_false_iff.mpr hcore
      simp [hcf] at hrun

/-- Specialization of `verifyTransparentMultiWith_guards` to concrete `BLAKE2b-512`. -/
theorem verifyTransparentMulti_guards {p : WhirParams}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (hacc : Cryptix.CertiWHIR.verifyTransparentMulti p evalPoint targets proof = true) :
    p.mode = .transparent ∧
    p.shapeValid = true ∧
    evalPoint.size = p.logNumRows ∧
    targets.size = p.numCols ∧
    4 ≤ proof.size ∧
    proof[0]! = 0xF9 ∧ proof[1]! = 0x04 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
    ∃ (cur2 : TwoCursor) (ch4 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
      Cryptix.CertiWHIR.verifyWhirCore p cur2 ch4 evalPoint claim0 root0 batchGamma baseOods combRand none =
        true := by
  have hg := verifyTransparentMultiWith_guards hacc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, cur2, _, _, ch4, claim0, root0, batchGamma,
    baseOods, combRand, _, _, _, _, _, hcore⟩ := hg
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, cur2, ch4, claim0, root0, batchGamma, baseOods,
    combRand, hcore⟩

/-- Specialization of `verifyZkMultiWith_maskTarget_before_zookRho` to concrete `BLAKE2b-512`. -/
theorem verifyZkMulti_guards {p : WhirParams}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (hacc : Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = true) :
    p.mode = .zk ∧
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    evalPoint.size = p.logNumRows ∧
    targets.size = p.numCols ∧
    4 ≤ proof.size ∧
    proof[0]! = 0xF9 ∧ proof[1]! = 0x05 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
    ∃ (cur3 : TwoCursor) (ch6 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (zookRho batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
      Cryptix.CertiWHIR.verifyWhirCore p.zkExtParams cur3 ch6 (evalPoint.push GoldilocksExt5.zero)
        claim0 root0 batchGamma baseOods combRand (some zookRho) = true := by
  have hg := verifyZkMultiWith_maskTarget_before_zookRho hacc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _, _, cur3, _, _, _, ch6, claim0, root0,
    _, zookRho, batchGamma, baseOods, combRand, _, _, _, _, _, _, _, hcore⟩ := hg
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, cur3, ch6, claim0, root0, zookRho, batchGamma,
    baseOods, combRand, hcore⟩

/-- Transparent verifier strictly rejects any ZK-prefixed proof (`0x05`). -/
theorem verifyTransparentMulti_rejects_zk_header {p : WhirParams}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (h1 : proof[1]! = 0x05) :
    Cryptix.CertiWHIR.verifyTransparentMulti p evalPoint targets proof = false := by
  by_contra hne
  have hacc := Bool.eq_true_of_not_eq_false hne
  have h04 := (verifyTransparentMulti_guards hacc).2.2.2.2.2.2.1
  rw [h1] at h04
  exact absurd h04 (by decide)

/-- ZK verifier strictly rejects any transparent-prefixed proof (`0x04`). -/
theorem verifyZkMulti_rejects_transparent_header {p : WhirParams}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (h1 : proof[1]! = 0x04) :
    Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = false := by
  by_contra hne
  have hacc := Bool.eq_true_of_not_eq_false hne
  have h05 := (verifyZkMulti_guards hacc).2.2.2.2.2.2.2.1
  rw [h1] at h05
  exact absurd h05 (by decide)

/-- Both transparent and ZK verifiers strictly reject any non-`[0x00, 0x06]` version header. -/
theorem verifyMulti_rejects_bad_version {p : WhirParams}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (hbad : proof[2]! ≠ 0x00 ∨ proof[3]! ≠ 0x06) :
    Cryptix.CertiWHIR.verifyMulti p evalPoint targets proof = false := by
  unfold Cryptix.CertiWHIR.verifyMulti Cryptix.CertiWHIR.verifyMultiWith
  cases p.mode with
  | transparent =>
    by_contra hne
    have h := verifyTransparentMultiWith_guards (Bool.eq_true_of_not_eq_false hne)
    rcases hbad with h2 | h3
    · exact h2 h.2.2.2.2.2.2.2.1
    · exact h3 h.2.2.2.2.2.2.2.2.1
  | zk =>
    by_contra hne
    have h := verifyZkMultiWith_maskTarget_before_zookRho (Bool.eq_true_of_not_eq_false hne)
    rcases hbad with h2 | h3
    · exact h2 h.2.2.2.2.2.2.2.2.1
    · exact h3 h.2.2.2.2.2.2.2.2.2.1

/-! ## 5. Explicit Pruned Binary Merkle Binding (`whirPrunedOpening_binding_explicit`) -/

/-- Single-height binary Merkle climb using `H.compressPair .whirNode`. -/
def whirClimbFold (H : WhirHashOracle) :
    (index : Nat) → (digest : Digest64) → (path : List Digest64) → Digest64
  | _, digest, [] => digest
  | index, digest, sibling :: rest =>
    let pair := if index % 2 = 0 then (digest, sibling) else (sibling, digest)
    whirClimbFold H (index / 2) (H.compressPair .whirNode pair.1 pair.2) rest

/-- Exact list of `whirNode` compression input pairs `(left, right)` queried while climbing a
single-height binary Merkle path from `(index, digest)`. -/
def whirClimbPairs (H : WhirHashOracle) :
    (index : Nat) → (digest : Digest64) → (path : List Digest64) → List (Digest64 × Digest64)
  | _, _, [] => []
  | index, digest, sibling :: rest =>
    let pair := if index % 2 = 0 then (digest, sibling) else (sibling, digest)
    pair :: whirClimbPairs H (index / 2) (H.compressPair .whirNode pair.1 pair.2) rest

private theorem hasHeight_singleton_false {logLeaves h : Nat} (hlt : h < logLeaves) :
    Merkle.hasHeight [{ width := 1, logHeight := logLeaves }] h = false := by
  simp [Merkle.hasHeight, Nat.ne_of_gt hlt]

private theorem climb_singleton_eq {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {logLeaves : Nat} {rows : List (Array ByteArray)} :
    ∀ (path : List Digest64) (h index : Nat) (digest : Digest64),
      path.length ≤ h → h ≤ logLeaves →
      Merkle.climb (whirMerkleHasherWith H leafDom)
        [{ width := 1, logHeight := logLeaves }] rows h index digest path =
      whirClimbFold H index digest path
  | [], _, _, _, _, _ => rfl
  | sib :: rest, h, index, digest, hlen, hle => by
    have hlt : h - 1 < logLeaves := by simp at hlen; omega
    have hlen' : rest.length ≤ h - 1 := by simp at hlen; omega
    simp only [Merkle.climb, Merkle.inject, hasHeight_singleton_false hlt, Bool.false_eq_true,
      ↓reduceIte, Merkle.parent, whirMerkleHasherWith, whirClimbFold]
    split_ifs with heven
    · exact climb_singleton_eq rest (h - 1) (index / 2)
        (H.compressPair .whirNode digest sib) hlen' (by omega)
    · exact climb_singleton_eq rest (h - 1) (index / 2)
        (H.compressPair .whirNode sib digest) hlen' (by omega)

/-- Explicit binding along two single-height climbs from the same index: either the starting
leaf digests are equal, or two distinct `whirNode` pairs actually queried along the two paths
collide under `H.compressPair .whirNode`. -/
theorem whirClimbFold_binding {H : WhirHashOracle} :
    ∀ (path₁ path₂ : List Digest64) (index : Nat) (d₁ d₂ : Digest64),
      path₁.length = path₂.length →
      whirClimbFold H index d₁ path₁ = whirClimbFold H index d₂ path₂ →
      d₁ = d₂ ∨
      ∃ p₁ ∈ whirClimbPairs H index d₁ path₁,
        ∃ p₂ ∈ whirClimbPairs H index d₂ path₂,
          p₁ ≠ p₂ ∧ H.compressPair .whirNode p₁.1 p₁.2 = H.compressPair .whirNode p₂.1 p₂.2
  | [], [], _, _, _, _, heq => .inl heq
  | [], _ :: _, _, _, _, hlen, _ => absurd hlen.symm (Nat.succ_ne_zero _)
  | _ :: _, [], _, _, _, hlen, _ => absurd hlen (Nat.succ_ne_zero _)
  | s₁ :: r₁, s₂ :: r₂, index, d₁, d₂, hlen, heq => by
    simp only [whirClimbFold] at heq
    set p₁ : Digest64 × Digest64 := if index % 2 = 0 then (d₁, s₁) else (s₁, d₁)
    set p₂ : Digest64 × Digest64 := if index % 2 = 0 then (d₂, s₂) else (s₂, d₂)
    rcases whirClimbFold_binding r₁ r₂ (index / 2)
      (H.compressPair .whirNode p₁.1 p₁.2) (H.compressPair .whirNode p₂.1 p₂.2)
      (Nat.succ.inj hlen) heq with hpar | ⟨q₁, hq₁, q₂, hq₂, hne, hcol⟩
    · by_cases hp : p₁ = p₂
      · left
        dsimp only [p₁, p₂] at hp
        split_ifs at hp with hev
        · exact (Prod.mk.inj hp).1
        · exact (Prod.mk.inj hp).2
      · right
        exact ⟨p₁, by simp [whirClimbPairs, p₁], p₂, by simp [whirClimbPairs, p₂], hp, hpar⟩
    · right
      exact ⟨q₁, List.mem_cons_of_mem _ hq₁, q₂, List.mem_cons_of_mem _ hq₂, hne, hcol⟩

/-- **Explicit Pruned Binary Merkle Binding for `Cryptix.CertiWHIR`:**
Given two accepted `prunedMmcs (whirMerkleHasherWith H leafDom)` openings against the same
`(root, logLeaves)` at the same leaf `index`, opening `leaf₁` and `leaf₂`, EITHER:
1. `leaf₁ = leaf₂`, OR
2. an explicit `leafDom` hash collision `H.hashBytes leafDom leaf₁ = H.hashBytes leafDom leaf₂`, OR
3. an explicit `whirNode` compression collision between two pairs queried along the restored
   paths `path₁` and `path₂`! -/
theorem whirPrunedOpening_binding_explicit {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {root : Digest64} {logLeaves : Nat}
    {indices₁ indices₂ : Array Nat}
    {openedRows₁ openedRows₂ : Array (Array (Array ByteArray))}
    {proof₁ proof₂ : PrunedPaths Digest64}
    (h₁ : (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
      #[{ width := 1, logHeight := logLeaves }] indices₁ openedRows₁ proof₁ = true)
    (h₂ : (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
      #[{ width := 1, logHeight := logLeaves }] indices₂ openedRows₂ proof₂ = true)
    {q₁ q₂ index : Nat} {leaf₁ leaf₂ : ByteArray}
    (hi₁ : indices₁[q₁]? = some index) (hr₁ : openedRows₁[q₁]? = some #[#[leaf₁]])
    (hi₂ : indices₂[q₂]? = some index) (hr₂ : openedRows₂[q₂]? = some #[#[leaf₂]]) :
    leaf₁ = leaf₂ ∨
    (leaf₁ ≠ leaf₂ ∧ H.hashBytes leafDom leaf₁ = H.hashBytes leafDom leaf₂) ∨
    ∃ (paths₁ paths₂ : Array (List Digest64)) (path₁ path₂ : List Digest64),
      restorePaths (whirMerkleHasherWith H leafDom)
        #[{ width := 1, logHeight := logLeaves }] indices₁ openedRows₁ proof₁ = some paths₁ ∧
      restorePaths (whirMerkleHasherWith H leafDom)
        #[{ width := 1, logHeight := logLeaves }] indices₂ openedRows₂ proof₂ = some paths₂ ∧
      paths₁[q₁]? = some path₁ ∧ paths₂[q₂]? = some path₂ ∧
      ∃ p₁ ∈ whirClimbPairs H index (H.hashBytes leafDom leaf₁) path₁,
        ∃ p₂ ∈ whirClimbPairs H index (H.hashBytes leafDom leaf₂) path₂,
          p₁ ≠ p₂ ∧ H.compressPair .whirNode p₁.1 p₁.2 = H.compressPair .whirNode p₂.1 p₂.2 := by
  obtain ⟨paths₁, hrest₁, hver₁⟩ := prunedMmcs_accepts h₁
  obtain ⟨paths₂, hrest₂, hver₂⟩ := prunedMmcs_accepts h₂
  -- Extract individual `verifyOpening` proofs at `q₁` and `q₂`.
  have hv₁ := hver₁
  have hv₂ := hver₂
  simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hv₁ hv₂
  have hq₁_lt : q₁ < indices₁.size := (Array.getElem?_eq_some_iff.mp hi₁).1
  have hq₂_lt : q₂ < indices₂.size := (Array.getElem?_eq_some_iff.mp hi₂).1
  have hop₁ := hv₁.2 q₁ hq₁_lt
  have hop₂ := hv₂.2 q₂ hq₂_lt
  rw [hi₁, hr₁] at hop₁
  rw [hi₂, hr₂] at hop₂
  cases hp₁ : paths₁[q₁]? with
  | none => simp [hp₁] at hop₁
  | some path₁ =>
    cases hp₂ : paths₂[q₂]? with
    | none => simp [hp₂] at hop₂
    | some path₂ =>
      simp only [hp₁] at hop₁
      simp only [hp₂] at hop₂
      obtain ⟨_, hlen₁, hroot₁⟩ := Merkle.verifyOpening_eq_true hop₁
      obtain ⟨_, hlen₂, hroot₂⟩ := Merkle.verifyOpening_eq_true hop₂
      have hmax : Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }] = logLeaves := by
        simp [Merkle.maxLogHeight]
      have hgd : ∀ leaf : ByteArray,
          Merkle.groupDigest (whirMerkleHasherWith H leafDom)
            [{ width := 1, logHeight := logLeaves }] [#[leaf]] logLeaves =
          H.hashBytes leafDom leaf := fun leaf => by
        simp [Merkle.groupDigest, Merkle.groupRows, whirMerkleHasherWith]
      change path₁.length = Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }] at hlen₁
      change path₂.length = Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }] at hlen₂
      change Merkle.climb (whirMerkleHasherWith H leafDom)
        [{ width := 1, logHeight := logLeaves }] [#[leaf₁]]
        (Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }]) index
        (Merkle.groupDigest (whirMerkleHasherWith H leafDom)
          [{ width := 1, logHeight := logLeaves }] [#[leaf₁]]
          (Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }])) path₁ = root at hroot₁
      change Merkle.climb (whirMerkleHasherWith H leafDom)
        [{ width := 1, logHeight := logLeaves }] [#[leaf₂]]
        (Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }]) index
        (Merkle.groupDigest (whirMerkleHasherWith H leafDom)
          [{ width := 1, logHeight := logLeaves }] [#[leaf₂]]
          (Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }])) path₂ = root at hroot₂
      simp only [hmax, hgd] at hlen₁ hlen₂ hroot₁ hroot₂
      rw [climb_singleton_eq path₁ logLeaves index _ hlen₁.le le_rfl] at hroot₁
      rw [climb_singleton_eq path₂ logLeaves index _ hlen₂.le le_rfl] at hroot₂
      rcases whirClimbFold_binding path₁ path₂ index
        (H.hashBytes leafDom leaf₁) (H.hashBytes leafDom leaf₂)
        (hlen₁.trans hlen₂.symm) (hroot₁.trans hroot₂.symm) with hdig | hnode
      · by_cases hlf : leaf₁ = leaf₂
        · exact .inl hlf
        · exact .inr (.inl ⟨hlf, hdig⟩)
      · exact .inr (.inr ⟨paths₁, paths₂, path₁, path₂, hrest₁, hrest₂, hp₁, hp₂, hnode⟩)

/-! ## 6. Genuine Algebraic Soundness Peeling & Backwards Extraction (`P0-1.3`) -/

/-- Extract the `(message, challenge)` pair at step `j < n` from a length-`n` transcript. -/
def transcriptStep {Msg : Type*} {Chal : ℕ → Type*} :
    ∀ {n : ℕ}, Transcript Msg Chal n → (j : ℕ) → j < n → Msg × Chal j
  | 0, .nil, _, hj => absurd hj (Nat.not_lt_zero _)
  | i + 1, .snoc t m c, j, hj =>
    if h : j = i then h ▸ (m, c)
    else transcriptStep t j (by omega)

/-- Unpacking `whirDoomedFin`: if a length-`n` finite WHIR transcript is doomed, then NO step
`j < n` triggered `whirStepBad`. -/
theorem whirDoomedFin_not_stepBad {lad : WhirLadderCert} :
    ∀ {n : ℕ} (t : Transcript (WhirMsgFin lad) (WhirChal Fp5Model (whirSchedule lad)) n),
      whirDoomedFin lad n t →
      ∀ (j : ℕ) (hj : j < n),
        ¬ whirStepBad (whirSchedule lad) j (transcriptStep t j hj).1.toWhirMsg
            (transcriptStep t j hj).2
  | 0, .nil, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | i + 1, .snoc t m c, ⟨hd, hnb⟩, j, hj => by
    by_cases heq : j = i
    · subst heq
      simpa [transcriptStep] using hnb
    · simpa [transcriptStep, heq] using whirDoomedFin_not_stepBad t hd j (by omega)

/-- Two polynomials over `Fp5Model` of degree `< d` agreeing on `B` with `d ≤ B.card` are equal. -/
theorem poly_eq_of_agree_gt_deg {p q : Fp5Model[X]} {d : ℕ} {B : Finset Fp5Model}
    (hp : p.degree < d) (hq : q.degree < d) (hB : d ≤ B.card)
    (hagree : ∀ x ∈ B, p.eval x = q.eval x) : p = q := by
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (p - q).degree < d := (degree_sub_le p q).trans_lt (max_lt hp hq)
  have hnat : (p - q).natDegree < d := by
    have hlt := hsub_deg
    rw [Polynomial.degree_eq_natDegree hsub_ne] at hlt
    exact_mod_cast hlt
  have hmem : ∀ x ∈ B, x ∈ (p - q).roots.toFinset := fun x hx => by
    rw [Multiset.mem_toFinset, mem_roots hsub_ne, IsRoot.def, eval_sub, hagree x hx, sub_self]
  have hcard : B.card ≤ (p - q).natDegree :=
    (Finset.card_le_card hmem).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

/-- **Transparent Multi-Column Claim Peeling (`batchGamma`, `.batch 200`):**
If `numCols ≤ 200` witness polynomials `v_c` satisfy the batched claim
`∑ c, γ^c * Multilinear.mleEval (v c) z = ∑ c, γ^c * targets c` yet some column `c` has
`Multilinear.mleEval (v c) z ≠ targets c`, then `stepBad (.batch 200)` fires at `γ`! -/
theorem whir_transparent_claim_peeling {m numCols : ℕ} (hC : numCols ≤ 200)
    (v : Fin numCols → (Fin m → Bool) → Fp5Model) (z : Fin m → Fp5Model)
    (targets : Fin numCols → Fp5Model) (γ : Fp5Model)
    (hbatched : ∑ c : Fin numCols, Multilinear.mleEval (v c) z * γ ^ c.val =
      ∑ c : Fin numCols, targets c * γ ^ c.val)
    (hfalse : ∃ c : Fin numCols, Multilinear.mleEval (v c) z ≠ targets c) :
    stepBad (.batch 200)
      (.batch (List.ofFn fun c : Fin numCols => Multilinear.mleEval (v c) z - targets c)) γ := by
  dsimp only [stepBad]
  refine ⟨by simp [hC], ?_, ?_⟩
  · obtain ⟨c₀, hc₀⟩ := hfalse
    exact ⟨Multilinear.mleEval (v c₀) z - targets c₀,
      List.mem_ofFn.mpr ⟨c₀, rfl⟩, sub_ne_zero.mpr hc₀⟩
  · have hlen : (List.ofFn fun c : Fin numCols => Multilinear.mleEval (v c) z - targets c).length =
        numCols := List.length_ofFn
    calc ∑ j : Fin (List.ofFn fun c : Fin numCols => Multilinear.mleEval (v c) z - targets c).length,
          (List.ofFn fun c : Fin numCols => Multilinear.mleEval (v c) z - targets c)[j.val] * γ ^ j.val
        = ∑ c : Fin numCols, (Multilinear.mleEval (v c) z - targets c) * γ ^ c.val := by
            refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
            simp only [List.getElem_ofFn, finCongr_apply, Fin.val_cast]
            rfl
      _ = (∑ c : Fin numCols, Multilinear.mleEval (v c) z * γ ^ c.val) -
          (∑ c : Fin numCols, targets c * γ ^ c.val) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := sub_eq_zero.mpr hbatched

/-- **Strict ZOOK Claim Peeling (`P0-1.1` Soundness Core — `.batch 2` + `.batch 200`):**
With `maskTarget` fixed BEFORE `ρ` (`zookRho`) and `ρ` fixed BEFORE `γ` (`batchGamma`):
if `(∑ c, γ^c * Multilinear.mleEval (v c) zExt) + ρ * Multilinear.mleEval g zExt =
    (∑ c, γ^c * targets c) + ρ * maskTarget`
yet `∃ c, Multilinear.mleEval (v c) zExt ≠ targets c`, then EITHER:
1. `stepBad (.batch 2) (.batch [Δ_0, Δ_g]) ρ` (valid pre-`ρ` message ONLY because `maskTarget`
   was read & observed strictly before `ρ`!), OR
2. `stepBad (.batch 200) (.batch (List.ofFn fun c => if c.val = 0 then Δ_0 + ρ * Δ_g else Δ_c)) γ`
   (valid pre-`γ` message)! -/
theorem whir_zook_claim_peeling {m numCols : ℕ} (hCpos : 0 < numCols) (hC : numCols ≤ 200)
    (v : Fin numCols → (Fin (m + 1) → Bool) → Fp5Model) (g : (Fin (m + 1) → Bool) → Fp5Model)
    (zExt : Fin (m + 1) → Fp5Model) (targets : Fin numCols → Fp5Model)
    (maskTarget ρ γ : Fp5Model)
    (hblinded : (∑ c : Fin numCols, Multilinear.mleEval (v c) zExt * γ ^ c.val) +
        Multilinear.mleEval g zExt * ρ =
      (∑ c : Fin numCols, targets c * γ ^ c.val) + maskTarget * ρ)
    (hfalse : ∃ c : Fin numCols, Multilinear.mleEval (v c) zExt ≠ targets c) :
    let Δ : Fin numCols → Fp5Model := fun c => Multilinear.mleEval (v c) zExt - targets c
    let Δg : Fp5Model := Multilinear.mleEval g zExt - maskTarget
    stepBad (.batch 2) (.batch [Δ ⟨0, hCpos⟩, Δg]) ρ ∨
    stepBad (.batch 200)
      (.batch (List.ofFn fun c : Fin numCols =>
        if c.val = 0 then Δ ⟨0, hCpos⟩ + Δg * ρ else Δ c)) γ := by
  intro Δ Δg
  have hsum0 : (∑ c : Fin numCols, Δ c * γ ^ c.val) + Δg * ρ = 0 := by
    have h1 : ∑ c : Fin numCols, Δ c * γ ^ c.val =
        (∑ c : Fin numCols, Multilinear.mleEval (v c) zExt * γ ^ c.val) -
        (∑ c : Fin numCols, targets c * γ ^ c.val) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by dsimp only [Δ]; ring
    rw [h1]
    dsimp only [Δg]
    have h2 : ((∑ c : Fin numCols, Multilinear.mleEval (v c) zExt * γ ^ c.val) +
          Multilinear.mleEval g zExt * ρ) -
        ((∑ c : Fin numCols, targets c * γ ^ c.val) + maskTarget * ρ) = 0 :=
      sub_eq_zero.mpr hblinded
    linear_combination h2
  by_cases hgt0 : ∃ c : Fin numCols, c.val ≠ 0 ∧ Δ c ≠ 0
  · right
    obtain ⟨c₁, hc₁ne, hc₁nz⟩ := hgt0
    let vec : Fin numCols → Fp5Model := fun c => if c.val = 0 then Δ ⟨0, hCpos⟩ + Δg * ρ else Δ c
    dsimp only [stepBad]
    refine ⟨by simp [hC], ?_, ?_⟩
    · refine ⟨vec c₁, List.mem_ofFn.mpr ⟨c₁, rfl⟩, ?_⟩
      simpa [vec, hc₁ne] using hc₁nz
    · have hlen : (List.ofFn vec).length = numCols := List.length_ofFn
      have hrewrite : ∑ c : Fin numCols, vec c * γ ^ c.val =
          (∑ c : Fin numCols, Δ c * γ ^ c.val) + Δg * ρ := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun c : Fin numCols => vec c * γ ^ c.val)
          (Finset.mem_univ (⟨0, hCpos⟩ : Fin numCols))
        have hsplitΔ := Finset.add_sum_erase Finset.univ (fun c : Fin numCols => Δ c * γ ^ c.val)
          (Finset.mem_univ (⟨0, hCpos⟩ : Fin numCols))
        rw [← hsplit, ← hsplitΔ]
        have hrest : ∑ x ∈ Finset.univ.erase (⟨0, hCpos⟩ : Fin numCols), vec x * γ ^ x.val =
            ∑ x ∈ Finset.univ.erase (⟨0, hCpos⟩ : Fin numCols), Δ x * γ ^ x.val := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne0 : x.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hx).1 (Fin.ext h0)
          simp [vec, hne0]
        rw [hrest]
        simp only [vec, ↓reduceIte, pow_zero, mul_one]
        ring
      calc ∑ j : Fin (List.ofFn vec).length, (List.ofFn vec)[j.val] * γ ^ j.val
          = ∑ c : Fin numCols, vec c * γ ^ c.val := by
              refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
              simp only [List.getElem_ofFn, finCongr_apply, Fin.val_cast]
              rfl
        _ = (∑ c : Fin numCols, Δ c * γ ^ c.val) + Δg * ρ := hrewrite
        _ = 0 := hsum0
  · left
    push Not at hgt0
    obtain ⟨c₀, hc₀⟩ := hfalse
    have hc₀0 : c₀ = ⟨0, hCpos⟩ := by
      by_contra hne
      have hv : c₀.val ≠ 0 := fun h => hne (Fin.ext h)
      exact sub_ne_zero.mpr hc₀ (hgt0 c₀ hv)
    subst hc₀0
    have hΔ0_ne : Δ ⟨0, hCpos⟩ ≠ 0 := sub_ne_zero.mpr hc₀
    have honly0 : ∑ c : Fin numCols, Δ c * γ ^ c.val = Δ ⟨0, hCpos⟩ := by
      rw [Finset.sum_eq_single (⟨0, hCpos⟩ : Fin numCols)]
      · simp
      · intro c _ hc
        have hv : c.val ≠ 0 := fun h => hc (Fin.ext h)
        simp [hgt0 c hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [honly0] at hsum0
    dsimp only [stepBad]
    refine ⟨le_rfl, ⟨Δ ⟨0, hCpos⟩, by simp, hΔ0_ne⟩, ?_⟩
    change ∑ j : Fin 2, [Δ ⟨0, hCpos⟩, Δg][j.val] * ρ ^ j.val = 0
    rw [Fin.sum_univ_two]
    simpa [pow_zero, pow_one, mul_one] using hsum0

/-- **Explicit `P0-1.1` Attack Regression Theorem:**
Under the fixed ZOOK FS order (`maskTarget` committed before `ρ`), the `P0-1.1` forgery
(`g ≡ 0`, false target `T*_0 ≠ f̃_0(z)`, honest `T_c = f̃_c(z)` for `c ≥ 1`) ALWAYS triggers
`stepBad (.batch 2) (.batch [f̃_0(z) - T*_0, -maskTarget]) ρ`! -/
theorem whir_zook_p011_forgery_triggers_batch2 {m numCols : ℕ} (hCpos : 0 < numCols)
    (v : Fin numCols → (Fin (m + 1) → Bool) → Fp5Model)
    (zExt : Fin (m + 1) → Fp5Model) (targets : Fin numCols → Fp5Model)
    (maskTarget ρ γ : Fp5Model)
    (hblinded : (∑ c : Fin numCols, Multilinear.mleEval (v c) zExt * γ ^ c.val) + 0 * ρ =
      (∑ c : Fin numCols, targets c * γ ^ c.val) + maskTarget * ρ)
    (hcol0_false : Multilinear.mleEval (v ⟨0, hCpos⟩) zExt ≠ targets ⟨0, hCpos⟩)
    (hrest_honest : ∀ c : Fin numCols, c.val ≠ 0 → Multilinear.mleEval (v c) zExt = targets c) :
    stepBad (.batch 2)
      (.batch [Multilinear.mleEval (v ⟨0, hCpos⟩) zExt - targets ⟨0, hCpos⟩, -maskTarget]) ρ := by
  have honly0 : ∑ c : Fin numCols, (Multilinear.mleEval (v c) zExt - targets c) * γ ^ c.val =
      Multilinear.mleEval (v ⟨0, hCpos⟩) zExt - targets ⟨0, hCpos⟩ := by
    rw [Finset.sum_eq_single (⟨0, hCpos⟩ : Fin numCols)]
    · simp
    · intro c _ hc
      have hv : c.val ≠ 0 := fun h => hc (Fin.ext h)
      simp [hrest_honest c hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub : ∑ c : Fin numCols, (Multilinear.mleEval (v c) zExt - targets c) * γ ^ c.val =
      (∑ c : Fin numCols, Multilinear.mleEval (v c) zExt * γ ^ c.val) -
      (∑ c : Fin numCols, targets c * γ ^ c.val) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have heq : (Multilinear.mleEval (v ⟨0, hCpos⟩) zExt - targets ⟨0, hCpos⟩) +
      (-maskTarget) * ρ = 0 := by
    rw [← honly0, hsub]
    linear_combination hblinded
  dsimp only [stepBad]
  refine ⟨le_rfl, ⟨_, by simp, sub_ne_zero.mpr hcol0_false⟩, ?_⟩
  change ∑ j : Fin 2,
    [Multilinear.mleEval (v ⟨0, hCpos⟩) zExt - targets ⟨0, hCpos⟩, -maskTarget][j.val] * ρ ^ j.val = 0
  rw [Fin.sum_univ_two]
  simpa [pow_zero, pow_one, mul_one] using heq

/-- **`k`-Round Odd-Characteristic Degree-2 Sumcheck Chain Soundness:**
If the initial claim `σ 0` disagrees with the true sum `H 0 (0) + H 0 (1)`, every round
`j < k` satisfies `h j (0) + h j (1) = σ j`, `σ (j + 1) = h j (α j)`, and the true round
polynomials chain via `H (j + 1) (0) + H (j + 1) (1) = H j (α j)`, and the final claim
matches `σ k = H k (0) + H k (1)` (or final target `T`), then SOME round `j < k` triggered
`stepBad .sumcheck (.sumcheck (σ j) (h j) (H j)) (α j)`! -/
theorem whir_sumcheck_chain_sound :
    ∀ {k : ℕ} (σ : Fin (k + 1) → Fp5Model) (h H : Fin k → Fp5Model[X])
      (α : Fin k → Fp5Model) (T : Fp5Model),
      (∀ j : Fin k, (H j).natDegree ≤ 2) →
      (∀ j : Fin k, (h j).natDegree ≤ 2) →
      (∀ j : Fin k, (h j).eval 0 + (h j).eval 1 = σ j.castSucc) →
      (∀ j : Fin k, σ j.succ = (h j).eval (α j)) →
      (∀ j : Fin k, (h_next : j.val + 1 < k) →
        (H ⟨j.val + 1, h_next⟩).eval 0 + (H ⟨j.val + 1, h_next⟩).eval 1 = (H j).eval (α j)) →
      (∀ (hk : 0 < k), (H ⟨k - 1, by omega⟩).eval (α ⟨k - 1, by omega⟩) = T) →
      (∀ (hk : 0 < k), σ 0 ≠ (H ⟨0, hk⟩).eval 0 + (H ⟨0, hk⟩).eval 1) →
      σ (Fin.last k) = T →
      0 < k →
      ∃ j : Fin k, stepBad .sumcheck (.sumcheck (σ j.castSucc) (h j) (H j)) (α j)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hk => absurd hk (Nat.lt_irrefl 0)
  | k + 1, σ, h, H, α, T, hHdeg, hhdeg, hchk, hupd, hchain, hlast, hinit, hfin, _ => by
    have h0_viol : σ 0 ≠ (H 0).eval 0 + (H 0).eval 1 := hinit (Nat.succ_pos k)
    by_cases hhit0 : (h 0).eval (α 0) = (H 0).eval (α 0)
    · exact ⟨0, hHdeg 0, hhdeg 0, hchk 0, h0_viol, hhit0⟩
    · cases k with
      | zero =>
        have h1 : σ (Fin.last 1) = (h 0).eval (α 0) := hupd 0
        have h2 : (H 0).eval (α 0) = T := hlast (Nat.succ_pos 0)
        exact absurd (h1.symm.trans (hfin.trans h2.symm)) hhit0
      | succ k' =>
        have hnext_viol : σ ⟨1, by omega⟩ ≠
            (H ⟨1, by omega⟩).eval 0 + (H ⟨1, by omega⟩).eval 1 := by
          have hc0 := hchain 0 (by simp)
          simp only [Fin.val_zero, zero_add] at hc0
          rw [show (⟨1, by omega⟩ : Fin (k' + 2 + 1)) = (0 : Fin (k' + 2)).succ from rfl,
            hupd 0, hc0]
          exact hhit0
        obtain ⟨j, hj⟩ := whir_sumcheck_chain_sound
          (k := k' + 1)
          (fun i => σ i.succ) (fun i => h i.succ) (fun i => H i.succ) (fun i => α i.succ) T
          (fun i => hHdeg i.succ) (fun i => hhdeg i.succ)
          (fun i => hchk i.succ) (fun i => hupd i.succ)
          (fun i hi => by
            have hci := hchain i.succ (by simp only [Fin.val_succ]; omega)
            simpa only [Fin.val_succ, Fin.succ_mk] using hci)
          (fun _ => hlast (Nat.succ_pos _))
          (fun _ => hnext_viol)
          hfin (Nat.succ_pos k')
        exact ⟨j.succ, hj⟩

/-- **Round Query+PoW Soundness (`stepBad (.queryPow rc)`):**
If a round passes PoW (`powVal.val = 0`) and all `rc.numQueries` queried points land in
agreement subset `B`, then EITHER `stepBad (.queryPow rc)` fires OR `rc.cert.thrLo ≤ B.card`! -/
theorem whir_round_query_or_agree {rc : WhirMCA.WhirRoundCert} (hrc : rc.OK)
    (B : Finset (Fin rc.cert.n))
    (c : StepChal Fp5Model (.queryPow rc))
    (hpow : c.1.val = 0) (hqs : ∀ t : Fin rc.numQueries, c.2 t ∈ B) :
    stepBad (.queryPow rc) (.queryPow rc.cert.n B) c ∨ rc.cert.thrLo ≤ B.card := by
  by_cases hle : B.card ≤ rc.cert.thrHi
  · left
    simp only [stepBad, ↓reduceDIte]
    exact ⟨hle, hpow, hqs⟩
  · right
    have hthr : rc.cert.thrLo ≤ rc.cert.thrHi :=
      (WhirCert.thrLo_le hrc.1).trans (WhirCert.thr_le hrc.1)
    omega

/-- **Odd-Char Binary-Fold MCA Extraction (`stepBad (.fold rc)`):**
If `(1 - α) * u₀ + α * u₁` agrees on `B ⊆ D` (`|D| = rc.cert.n`, `rc.cert.thrLo ≤ |B|`) with a
degree-`< rc.cert.d` polynomial `p`, then EITHER `stepBad (.fold rc)` fires at `α`, OR there
exist degree-`< rc.cert.d` polynomials `v₀, v₁` agreeing with `u₀, u₁` on all of `B`! -/
theorem whir_fold_step_mca_extract {rc : WhirMCA.WhirRoundCert}
    (D : Finset Fp5Model) (hD : D.card = rc.cert.n)
    (u₀ u₁ : Fp5Model → Fp5Model) (α : Fp5Model)
    (p : Fp5Model[X]) (hp : p.degree < rc.cert.d)
    (B : Finset Fp5Model) (hBD : B ⊆ D) (hBA : rc.cert.thrLo ≤ B.card)
    (hagree : ∀ x ∈ B, (1 - α) * u₀ x + α * u₁ x = p.eval x) :
    stepBad (.fold rc) (.fold D u₀ u₁) α ∨
    ∃ v₀ v₁ : Fp5Model[X], v₀.degree < rc.cert.d ∧ v₁.degree < rc.cert.d ∧
      ∀ x ∈ B, u₀ x = v₀.eval x ∧ u₁ x = v₁.eval x := by
  by_cases hex : ∃ v₀ v₁ : Fp5Model[X], v₀.degree < rc.cert.d ∧ v₁.degree < rc.cert.d ∧
      ∀ x ∈ B, u₀ x = v₀.eval x ∧ u₁ x = v₁.eval x
  · exact .inr hex
  · exact .inl ⟨hD, p, hp, B, hBD, hBA, hagree, hex⟩

/-- **Multi-Column Curve-MCA Extraction (`stepBad (.colMca rc0 m)`):**
If `∑ k : Fin m, β^k * u k` agrees on `B ⊆ D` (`|D| = rc0.cert.n`, `rc0.cert.thrLo ≤ |B|`)
with a degree-`< rc0.cert.d` polynomial `p`, then EITHER `stepBad (.colMca rc0 m)` fires at `β`,
OR every `u k` agrees on `B` with a degree-`< rc0.cert.d` polynomial `v k`! -/
theorem whir_col_mca_peel_extract {rc0 : WhirMCA.WhirRoundCert} {m : ℕ}
    (D : Finset Fp5Model) (hD : D.card = rc0.cert.n)
    (u : Fin m → Fp5Model → Fp5Model) (β : Fp5Model)
    (p : Fp5Model[X]) (hp : p.degree < rc0.cert.d)
    (B : Finset Fp5Model) (hBD : B ⊆ D) (hBA : rc0.cert.thrLo ≤ B.card)
    (hagree : ∀ x ∈ B, ∑ k : Fin m, β ^ (k : ℕ) * u k x = p.eval x) :
    stepBad (.colMca rc0 m) (.colMca m D u) β ∨
    ∃ v : Fin m → Fp5Model[X], (∀ k, (v k).degree < rc0.cert.d) ∧
      ∀ k, ∀ x ∈ B, u k x = (v k).eval x := by
  by_cases hex : ∃ v : Fin m → Fp5Model[X], (∀ k, (v k).degree < rc0.cert.d) ∧
      ∀ k, ∀ x ∈ B, u k x = (v k).eval x
  · exact .inr hex
  · left
    simp only [stepBad, ↓reduceDIte]
    exact ⟨hD, p, hp, B, hBD, hBA, hagree, hex⟩

private theorem degree_C_mul_lt {a : Fp5Model} {p : Fp5Model[X]} {d : ℕ}
    (hp : p.degree < d) : (Polynomial.C a * p).degree < d := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [Polynomial.degree_C_mul ha]
    exact hp

/-- **Round-0 ZOOK Two-Stage Column MCA Peeling (`.colMca rc0 numCols` + `.colMca rc0 2`):**
Given Round-0 combined ZK evaluations `(∑ c : Fin numCols, γ^c * u c x) + ρ * g x` agreeing with a
degree-`< rc0.cert.d` polynomial `P₀` on `B₀ ⊆ D₀` (`|B₀| ≥ rc0.cert.thrLo > rc0.cert.D`),
EITHER:
1. `stepBad (.colMca rc0 numCols)` fires at `γ` (on `[u_0 + ρ * g, u_1, ..., u_{C-1}]`), OR
2. `stepBad (.colMca rc0 2)` fires at `ρ` (on `[u_0, g]`, committed in `root0` BEFORE `ρ`!), OR
3. EVERY witness column `u c` AND mask column `g` agree on `B₀` with degree-`< rc0.cert.d`
   polynomials `v : Fin numCols → Fp5Model[X]` and `vg : Fp5Model[X]`, AND
   `P₀ = (∑ c : Fin numCols, Polynomial.C (γ ^ c.val) * v c) + Polynomial.C ρ * vg` identically! -/
theorem whir_zook_col_mca_peel {rc0 : WhirMCA.WhirRoundCert} (hrc0 : rc0.OK)
    {numCols : ℕ} (hCpos : 0 < numCols)
    (D₀ : Finset Fp5Model) (hD₀ : D₀.card = rc0.cert.n)
    (u : Fin numCols → Fp5Model → Fp5Model) (g : Fp5Model → Fp5Model) (ρ γ : Fp5Model)
    (P₀ : Fp5Model[X]) (hP₀ : P₀.degree < rc0.cert.d)
    (B₀ : Finset Fp5Model) (hBD : B₀ ⊆ D₀) (hBA : rc0.cert.thrLo ≤ B₀.card)
    (hagree : ∀ x ∈ B₀, (∑ c : Fin numCols, γ ^ c.val * u c x) + ρ * g x = P₀.eval x) :
    let uMix : Fin numCols → Fp5Model → Fp5Model :=
      fun c x => if c.val = 0 then u ⟨0, hCpos⟩ x + ρ * g x else u c x
    let uPair : Fin 2 → Fp5Model → Fp5Model := ![u ⟨0, hCpos⟩, g]
    stepBad (.colMca rc0 numCols) (.colMca numCols D₀ uMix) γ ∨
    stepBad (.colMca rc0 2) (.colMca 2 D₀ uPair) ρ ∨
    ∃ (v : Fin numCols → Fp5Model[X]) (vg : Fp5Model[X]),
      (∀ c, (v c).degree < rc0.cert.d) ∧ vg.degree < rc0.cert.d ∧
      (∀ c, ∀ x ∈ B₀, u c x = (v c).eval x) ∧ (∀ x ∈ B₀, g x = vg.eval x) ∧
      P₀ = (∑ c : Fin numCols, Polynomial.C (γ ^ c.val) * v c) + Polynomial.C ρ * vg := by
  intro uMix uPair
  have hagreeMix : ∀ x ∈ B₀, ∑ c : Fin numCols, γ ^ c.val * uMix c x = P₀.eval x := by
    intro x hx
    have hsplit := Finset.add_sum_erase Finset.univ (fun c : Fin numCols => γ ^ c.val * uMix c x)
      (Finset.mem_univ (⟨0, hCpos⟩ : Fin numCols))
    have hsplitU := Finset.add_sum_erase Finset.univ (fun c : Fin numCols => γ ^ c.val * u c x)
      (Finset.mem_univ (⟨0, hCpos⟩ : Fin numCols))
    rw [← hsplit]
    have hrest : ∑ c ∈ Finset.univ.erase (⟨0, hCpos⟩ : Fin numCols), γ ^ c.val * uMix c x =
        ∑ c ∈ Finset.univ.erase (⟨0, hCpos⟩ : Fin numCols), γ ^ c.val * u c x := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hne0 : c.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hc).1 (Fin.ext h0)
      simp [uMix, hne0]
    rw [hrest, ← hagree x hx, ← hsplitU]
    simp only [uMix, ↓reduceIte, pow_zero, one_mul]
    ring
  rcases whir_col_mca_peel_extract D₀ hD₀ uMix γ P₀ hP₀ B₀ hBD hBA hagreeMix with
    hbadγ | ⟨vMix, hvMixDeg, hvMixAg⟩
  · exact .inl hbadγ
  · have hagreePair : ∀ x ∈ B₀, ∑ k : Fin 2, ρ ^ (k : ℕ) * uPair k x = (vMix ⟨0, hCpos⟩).eval x := by
      intro x hx
      rw [Fin.sum_univ_two]
      have h0 : uPair 0 x = u ⟨0, hCpos⟩ x := rfl
      have h1 : uPair 1 x = g x := rfl
      rw [h0, h1, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
      have hm := hvMixAg ⟨0, hCpos⟩ x hx
      simpa [uMix] using hm
    rcases whir_col_mca_peel_extract D₀ hD₀ uPair ρ (vMix ⟨0, hCpos⟩) (hvMixDeg ⟨0, hCpos⟩)
        B₀ hBD hBA hagreePair with hbadρ | ⟨vPair, hvPairDeg, hvPairAg⟩
    · exact .inr (.inl hbadρ)
    · right; right
      let v : Fin numCols → Fp5Model[X] := fun c => if c.val = 0 then vPair 0 else vMix c
      let vg : Fp5Model[X] := vPair 1
      have hvDeg : ∀ c : Fin numCols, (v c).degree < rc0.cert.d := fun c => by
        dsimp only [v]; split_ifs
        · exact hvPairDeg 0
        · exact hvMixDeg c
      have hvgDeg : vg.degree < rc0.cert.d := hvPairDeg 1
      have hvAg : ∀ c : Fin numCols, ∀ x ∈ B₀, u c x = (v c).eval x := fun c x hx => by
        dsimp only [v]
        split_ifs with h0
        · have hceq : c = ⟨0, hCpos⟩ := Fin.ext h0
          subst hceq
          exact hvPairAg 0 x hx
        · have hm := hvMixAg c x hx
          simpa [uMix, h0] using hm
      have hvgAg : ∀ x ∈ B₀, g x = vg.eval x := fun x hx => hvPairAg 1 x hx
      have hcombDeg : ((∑ c : Fin numCols, Polynomial.C (γ ^ c.val) * v c) +
          Polynomial.C ρ * vg).degree < rc0.cert.d := by
        refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · refine (degree_sum_le Finset.univ _).trans_lt ?_
          rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
          intro c _
          exact degree_C_mul_lt (hvDeg c)
        · exact degree_C_mul_lt hvgDeg
      have hd_le_B : rc0.cert.d ≤ B₀.card := by
        have hDlt := hrc0.1.D_lt
        unfold WhirCert.D at hDlt
        unfold WhirCert.d
        have hpos : 1 ≤ 2 ^ rc0.cert.κ := Nat.one_le_pow _ 2 two_pos
        omega
      have hP₀_eq : P₀ = (∑ c : Fin numCols, Polynomial.C (γ ^ c.val) * v c) +
          Polynomial.C ρ * vg :=
        poly_eq_of_agree_gt_deg hP₀ hcombDeg hd_le_B fun x hx => by
          rw [← hagree x hx, eval_add, eval_finsetSum, eval_mul, eval_C, ← hvgAg x hx]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [eval_mul, eval_C, ← hvAg c x hx]
      exact ⟨v, vg, hvDeg, hvgDeg, hvAg, hvgAg, hP₀_eq⟩

end Cryptix.CertiWHIR.Exec.Refines

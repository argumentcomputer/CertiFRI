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

/-! ## 7. Executable Array/Loop, Weight, and Multilinear Refinements (`P0-1.B`) -/

/-- Exact alignment between an `Array GoldilocksExt5` of size `n` and `Fin n → Fp5Model`. -/
def arrayToFinExt5 {n : ℕ} (arr : Array GoldilocksExt5) (hsz : arr.size = n) :
    Fin n → Fp5Model :=
  fun i => GoldilocksExt5.toModel (arr[i.val]'(by omega))

/-- Univariate polynomial in `Fp5Model[X]` encoded by an `Array GoldilocksExt5` of monomial
coefficients (`coeffs[i]` = coefficient of `X^i`). -/
noncomputable def polyOfArrayExt5 (coeffs : Array GoldilocksExt5) : Fp5Model[X] :=
  ∑ i : Fin coeffs.size, Polynomial.C (GoldilocksExt5.toModel coeffs[i.val]) * Polynomial.X ^ i.val

theorem degree_polyOfArrayExt5_lt (coeffs : Array GoldilocksExt5) :
    (polyOfArrayExt5 coeffs).degree < coeffs.size := by
  unfold polyOfArrayExt5
  refine (degree_sum_le Finset.univ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  by_cases h0 : GoldilocksExt5.toModel coeffs[i.val] = 0
  · rw [h0]; simp
  · rw [Polynomial.degree_C_mul_X_pow i.val h0]
    exact_mod_cast i.isLt

theorem coeff_polyOfArrayExt5 (coeffs : Array GoldilocksExt5) (k : ℕ) :
    (polyOfArrayExt5 coeffs).coeff k =
      if h : k < coeffs.size then GoldilocksExt5.toModel (coeffs[k]'h) else 0 := by
  unfold polyOfArrayExt5
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < coeffs.size
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have hne : k ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : k ≠ i.val := fun h => hk (h ▸ i.isLt)
    simp [hne]

/-- Hypercube table `(Fin m → Bool) → Fp5Model` of a univariate polynomial `P : Fp5Model[X]`
using `Multilinear.natOfBits` (`b ↦ P.coeff (natOfBits b)`). -/
def polyTable (m : ℕ) (P : Fp5Model[X]) : (Fin m → Bool) → Fp5Model :=
  fun b => P.coeff (natOfBits b)

/-- Hypercube table directly from a length-`2^m` `Array GoldilocksExt5`. -/
def arrayTableExt5 {m : ℕ} (arr : Array GoldilocksExt5) (hsz : arr.size = 2 ^ m) :
    (Fin m → Bool) → Fp5Model :=
  fun b => GoldilocksExt5.toModel (arr[natOfBits b]'(by rw [hsz]; exact natOfBits_lt b))

theorem polyTable_polyOfArrayExt5 {m : ℕ} (arr : Array GoldilocksExt5) (hsz : arr.size = 2 ^ m) :
    polyTable m (polyOfArrayExt5 arr) = arrayTableExt5 arr hsz := by
  funext b
  have hlt : natOfBits b < arr.size := by rw [hsz]; exact natOfBits_lt b
  simp [polyTable, arrayTableExt5, coeff_polyOfArrayExt5, hlt]

theorem range_zero_forIn_eq_list {m : Type → Type} [Monad m] [LawfulMonad m]
    {β : Type} (n : Nat) (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [0:n] init f = forIn (List.range n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size, List.range_eq_range']

theorem list_forIn_yield_eq_foldlM {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (xs : List α) (init : β) (g : α → β → m β) :
    forIn xs init (fun a b => do let b' ← g a b; pure (ForInStep.yield b')) =
      xs.foldlM (fun b a => g a b) init := by
  induction xs generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.forIn_cons, List.foldlM_cons, bind_assoc]
    congr 1
    funext b'
    simp

theorem list_forIn_id_yield_eq_foldl {α β : Type} (xs : List α) (init : β) (g : α → β → β) :
    (forIn (m := Id) xs init (fun a b => pure (ForInStep.yield (g a b)))).run =
      xs.foldl (fun b a => g a b) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp [List.foldl_cons]

/-- Exact refinement of `Cryptix.CertiWHIR.powersExt5`: size is `len` and entry `i` refines `α^i`. -/
theorem powersExt5_refines (α : GoldilocksExt5) (len : Nat) :
    (powersExt5 α len).size = len ∧
    ∀ (i : Nat) (hi : i < (powersExt5 α len).size),
      GoldilocksExt5.toModel ((powersExt5 α len)[i]'hi) = (GoldilocksExt5.toModel α) ^ i := by
  let step : (Array GoldilocksExt5 × GoldilocksExt5) → Nat → (Array GoldilocksExt5 × GoldilocksExt5) :=
    fun s _ => (s.1.push s.2, s.2.mul α)
  have hloop : ∀ (n : Nat) (out : Array GoldilocksExt5) (cur : GoldilocksExt5) (k : Nat),
      GoldilocksExt5.toModel cur = (GoldilocksExt5.toModel α) ^ k →
      (∀ (j : Nat) (hj : j < out.size),
        GoldilocksExt5.toModel (out[j]'hj) = (GoldilocksExt5.toModel α) ^ j) →
      out.size = k →
      let res := (List.range n).foldl step (out, cur)
      res.1.size = k + n ∧
      (∀ (j : Nat) (hj : j < res.1.size),
        GoldilocksExt5.toModel (res.1[j]'hj) = (GoldilocksExt5.toModel α) ^ j) ∧
      GoldilocksExt5.toModel res.2 = (GoldilocksExt5.toModel α) ^ (k + n) := by
    intro n
    induction n with
    | zero =>
      intro out cur k hcur hout hsz
      exact ⟨by simpa using hsz, hout, by simpa using hcur⟩
    | succ n ih =>
      intro out cur k hcur hout hsz
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz1, hout1, hcur1⟩ := ih out cur k hcur hout hsz
      set res0 := (List.range n).foldl step (out, cur)
      refine ⟨by simp [step, hsz1]; omega, ?_, ?_⟩
      · intro j hj
        dsimp only [step] at hj ⊢
        rw [Array.getElem_push]
        split_ifs with hlt
        · exact hout1 j hlt
        · have hjEq : j = res0.1.size := by simp at hj; omega
          rw [hjEq, hsz1]
          exact hcur1
      · change GoldilocksExt5.toModel (res0.2 * α) = _
        rw [GoldilocksExt5.toModel_mul, hcur1, ← pow_succ, show k + (n + 1) = k + n + 1 by omega]
  have hrun : powersExt5 α len =
      ((List.range len).foldl step (Array.mkEmpty len, GoldilocksExt5.one)).1 := by
    unfold powersExt5
    change ((forIn (m := Id) [0:len] (Array.mkEmpty len, GoldilocksExt5.one)
      (fun _ s => pure (ForInStep.yield (step s 0)))).run).1 = _
    rw [range_zero_forIn_eq_list]
    exact congrArg Prod.fst (list_forIn_id_yield_eq_foldl (List.range len) _ (fun _ s => step s 0))
  have hone : GoldilocksExt5.toModel GoldilocksExt5.one = (GoldilocksExt5.toModel α) ^ 0 := by
    rw [pow_zero]
    exact GoldilocksExt5.toModel_one
  obtain ⟨hsz, hget, _⟩ := hloop len (Array.mkEmpty len) GoldilocksExt5.one 0
    hone (fun j hj => by simp at hj) (by simp)
  rw [hrun]
  exact ⟨by simpa using hsz, hget⟩

private theorem opt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem option_bind_some {α β : Type} (a : α) (f : α → Option β) :
    Option.bind (some a) f = f a := rfl

private theorem array_getElem_congr {α : Type*} (a : Array α) {i j : Nat}
    (hi : i < a.size) (hj : j < a.size) (h : i = j) :
    a[i]'hi = a[j]'hj := by
  subst h; rfl

theorem option_forIn_range_inv {β : Type} (n : Nat)
    (step : Nat → β → Option (ForInStep β)) (init out : β) (P : (k : Nat) → k ≤ n → β → Prop)
    (h0 : P 0 (Nat.zero_le n) init)
    (hstep : ∀ i (hi : i < n), ∀ b s, P i (Nat.le_of_lt hi) b → step i b = some s →
      ∃ b', s = ForInStep.yield b' ∧ P (i + 1) hi b')
    (h : forIn (m := Option) [0:n] init step = some out) :
    P n le_rfl out := by
  rw [range_zero_forIn_eq_list, List.range_eq_range'] at h
  have hgen : ∀ (m start : Nat) (b0 : β) (hsum : start + m = n),
      P start (by omega) b0 →
      forIn (m := Option) (List.range' start m) b0 step = some out → P n le_rfl out := by
    intro m
    induction m with
    | zero =>
      intro start b0 hsum hP hf
      simp only [List.range'_zero, List.forIn_nil, Option.pure_def, Option.some.injEq] at hf
      subst hf
      have hsn : start = n := by omega
      subst hsn
      exact hP
    | succ m ih =>
      intro start b0 hsum hP hf
      rw [List.range'_succ, List.forIn_cons] at hf
      rcases Option.bind_eq_some_iff.mp hf with ⟨s, hs, htail⟩
      obtain ⟨b', rfl, hP'⟩ := hstep start (by omega) b0 s hP hs
      exact ih (start + 1) b' (by omega) hP' htail
  exact hgen n 0 init (by omega) h0 h

theorem option_forIn_range_yield_eq_foldl {β : Type} (n : Nat) (init : β) (f : Nat → β → β) :
    forIn (m := Option) [0:n] init (fun i acc => pure (ForInStep.yield (f i acc))) =
      some ((List.range n).foldl (fun acc i => f i acc) init) := by
  rw [range_zero_forIn_eq_list]
  induction (List.range n) generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.forIn_cons, Option.pure_def, List.foldl_cons]
    exact ih (f a init)

/-- Exact refinement of the executable batched-target accumulation loop in `Verify.lean` and
`VerifyZk.lean`. -/
theorem batchedTarget_fold_refines (batchGamma : GoldilocksExt5)
    (targets : Array GoldilocksExt5) :
    let gammas := powersExt5 batchGamma targets.size
    GoldilocksExt5.toModel
      ((List.range targets.size).foldl
        (fun acc c => acc.add (gammas[c]!.mul targets[c]!)) GoldilocksExt5.zero) =
    ∑ c : Fin targets.size,
      GoldilocksExt5.toModel targets[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val := by
  intro gammas
  have hgam := powersExt5_refines batchGamma targets.size
  have hstep : ∀ (n : Nat) (hn : n ≤ targets.size),
      GoldilocksExt5.toModel
        ((List.range n).foldl
          (fun acc c => acc.add (gammas[c]!.mul targets[c]!)) GoldilocksExt5.zero) =
      ∑ c : Fin n,
        GoldilocksExt5.toModel (targets[c.val]'(by omega)) *
          (GoldilocksExt5.toModel batchGamma) ^ c.val := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, Fin.sum_univ_zero]
      exact GoldilocksExt5.toModel_zero
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.sum_univ_castSucc]
      have hlt : n < targets.size := by omega
      have hltg : n < gammas.size := by rw [hgam.1]; exact hlt
      change GoldilocksExt5.toModel (_ + gammas[n]! * targets[n]!) = _
      rw [GoldilocksExt5.toModel_add, ih (by omega), GoldilocksExt5.toModel_mul,
        getElem!_pos gammas n hltg, getElem!_pos targets n hlt, hgam.2 n hltg]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  exact hstep targets.size le_rfl

/-- Exact refinement of the `claim0` OOD-combination loop in `Verify.lean` and `VerifyZk.lean`. -/
theorem claim0_fold_refines (init combRand : GoldilocksExt5)
    (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) :
    let combPows := powersExt5 combRand (baseOods.size + 1)
    GoldilocksExt5.toModel
      ((List.range baseOods.size).foldl
        (fun acc i => acc.add (combPows[1 + i]!.mul baseOods[i]!.2)) init) =
    GoldilocksExt5.toModel init +
      ∑ i : Fin baseOods.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
          GoldilocksExt5.toModel (baseOods[i.val].2) := by
  intro combPows
  have hcp := powersExt5_refines combRand (baseOods.size + 1)
  have hstep : ∀ (n : Nat) (hn : n ≤ baseOods.size),
      GoldilocksExt5.toModel
        ((List.range n).foldl
          (fun acc i => acc.add (combPows[1 + i]!.mul baseOods[i]!.2)) init) =
      GoldilocksExt5.toModel init +
        ∑ i : Fin n,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel (baseOods[i.val]'(by omega)).2 := by
    intro n
    induction n with
    | zero =>
      intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.sum_univ_castSucc]
      have hlt : n < baseOods.size := by omega
      have hltc : 1 + n < combPows.size := by rw [hcp.1]; omega
      change GoldilocksExt5.toModel (_ + combPows[1 + n]! * baseOods[n]!.2) = _
      rw [GoldilocksExt5.toModel_add, ih (by omega), GoldilocksExt5.toModel_mul,
        getElem!_pos combPows (1 + n) hltc, getElem!_pos baseOods n hlt, hcp.2 (1 + n) hltc]
      simp only [Fin.val_castSucc, Fin.val_last, add_assoc]
  exact hstep baseOods.size le_rfl

/-- Multilinear weight polynomial for a univariate evaluation claim at `z ∈ Fp5Model`:
`univariateWeightPoly z s = ∏ j, ((1 - s j) + s j * z ^ (2 ^ j))`. -/
noncomputable def univariateWeightPoly {m : ℕ} (z : Fp5Model) (s : Fin m → Fp5Model) : Fp5Model :=
  ∏ j : Fin m, ((1 - s j) + s j * z ^ (2 ^ j.val))

theorem univariateWeightPoly_isMultilinear {m : ℕ} (z : Fp5Model) :
    IsMultilinear (univariateWeightPoly (m := m) z) := by
  intro s k α
  unfold univariateWeightPoly
  have hprod : ∀ t : Fp5Model,
      ∏ j : Fin m, ((1 - Function.update s k t j) + Function.update s k t j * z ^ (2 ^ j.val)) =
        ((1 - t) + t * z ^ (2 ^ k.val)) *
          ∏ j ∈ Finset.univ.erase k, ((1 - s j) + s j * z ^ (2 ^ j.val)) := fun t => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod α, hprod 0, hprod 1]
  ring

theorem univariateWeightPoly_bool {m : ℕ} (z : Fp5Model) (b : Fin m → Bool) :
    univariateWeightPoly z (fun j => bitF (b j)) = z ^ natOfBits b := by
  unfold univariateWeightPoly natOfBits
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hbj : b j
  · simp [hbj, bitF_false]
  · simp [hbj, bitF_true]

/-- **Exact sumcheck-to-univariate identity:** for any `P : Fp5Model[X]` with `P.degree < 2 ^ m`,
`whirClaimSum (univariateWeightPoly z) (polyTable m P) = P.eval z`! -/
theorem whirClaimSum_univariateWeightPoly {m : ℕ} (z : Fp5Model) {P : Fp5Model[X]}
    (hP : P.degree < (2 ^ m : ℕ)) :
    whirClaimSum (univariateWeightPoly z) (polyTable m P) = P.eval z := by
  unfold whirClaimSum polyTable
  have hpt : ∀ b : Fin m → Bool,
      univariateWeightPoly z (fun i => bitF (b i)) * P.coeff (natOfBits b) =
        P.coeff (natOfBits b) * z ^ natOfBits b := fun b => by
    rw [univariateWeightPoly_bool, mul_comm]
  simp_rw [hpt]
  let e : (Fin m → Bool) ≃ Fin (2 ^ m) :=
    Equiv.ofBijective (fun b => ⟨natOfBits b, natOfBits_lt b⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h => natOfBits_injective (congrArg Fin.val h), by simp⟩)
  calc ∑ b : Fin m → Bool, P.coeff (natOfBits b) * z ^ natOfBits b
      = ∑ i : Fin (2 ^ m), P.coeff i.val * z ^ i.val := by
          refine Fintype.sum_equiv e _ _ fun b => rfl
    _ = (∑ i : Fin (2 ^ m), Polynomial.C (P.coeff i.val) * Polynomial.X ^ i.val).eval z := by
          rw [eval_finsetSum]
          refine Finset.sum_congr rfl fun i _ => by simp
    _ = P.eval z := by
          congr 1
          rw [AddMonoidAlgebra.ext_iff]
          refine Finsupp.ext fun k => ?_
          rw [finsetSum_coeff]
          simp_rw [coeff_C_mul_X_pow]
          by_cases hk : k < 2 ^ m
          · rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro i _ hi
              have hne : k ≠ i.val := fun h => hi (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero]
            · exact ((Polynomial.degree_lt_iff_coeff_zero P (2 ^ m)).mp hP k (Nat.le_of_not_lt hk)).symm
            · intro i _
              have hne : k ≠ i.val := fun h => hk (h ▸ i.isLt)
              simp [hne]

/-- Exact sumcheck-to-MLE identity: `whirClaimSum (eqPoly z) f = mleEval f z`. -/
theorem whirClaimSum_eqPoly {m : ℕ} (z : Fin m → Fp5Model) (f : (Fin m → Bool) → Fp5Model) :
    whirClaimSum (eqPoly z) f = Multilinear.mleEval f z := by
  unfold whirClaimSum Multilinear.mleEval
  refine Finset.sum_congr rfl fun b _ => by rw [eqPoly_comm, mul_comm]

/-- Exact refinement of `Cryptix.CertiWHIR.eqEval` to `Multilinear.eqPoly`. -/
theorem eqEval_exec_refines {x y : Array GoldilocksExt5} {v : GoldilocksExt5}
    (h : Cryptix.CertiWHIR.eqEval x y = some v) :
    ∃ hxy : y.size = x.size,
      GoldilocksExt5.toModel v = eqPoly (arrayToFinExt5 x rfl) (arrayToFinExt5 y hxy) := by
  unfold Cryptix.CertiWHIR.eqEval at h
  by_cases hsz : (x.size != y.size) = true
  · simp [hsz] at h
  · have hszf : (x.size != y.size) = false := Bool.eq_false_iff.mpr hsz
    simp only [hszf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    have hxy : y.size = x.size := (bne_eq_false_iff_eq.mp hszf).symm
    refine ⟨hxy, ?_⟩
    rw [← h]
    change GoldilocksExt5.toModel ((forIn (m := Id) [0:x.size] GoldilocksExt5.one fun i acc =>
      let xi := x[i]!; let yi := y[i]!
      pure (ForInStep.yield (acc.mul (((GoldilocksExt5.one.sub xi).mul (GoldilocksExt5.one.sub yi)).add (xi.mul yi))))).run) = _
    rw [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl]
    have hstep : ∀ (n : Nat) (hn : n ≤ x.size),
        GoldilocksExt5.toModel
          ((List.range n).foldl (fun acc i =>
            let xi := x[i]!; let yi := y[i]!
            acc.mul (((GoldilocksExt5.one.sub xi).mul (GoldilocksExt5.one.sub yi)).add (xi.mul yi)))
            GoldilocksExt5.one) =
        ∏ i : Fin n,
          ((1 - GoldilocksExt5.toModel (x[i.val]'(by omega))) *
            (1 - GoldilocksExt5.toModel (y[i.val]'(by omega))) +
            GoldilocksExt5.toModel (x[i.val]'(by omega)) *
            GoldilocksExt5.toModel (y[i.val]'(by omega))) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [List.range_zero, List.foldl_nil, Fin.prod_univ_zero]
        exact GoldilocksExt5.toModel_one
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Fin.prod_univ_castSucc]
        have hltx : n < x.size := by omega
        have hlty : n < y.size := by omega
        change GoldilocksExt5.toModel (_ * (((GoldilocksExt5.one.sub x[n]!).mul (GoldilocksExt5.one.sub y[n]!)).add (x[n]!.mul y[n]!))) = _
        rw [GoldilocksExt5.toModel_mul, ih (by omega), eqFactor_refines,
          getElem!_pos x n hltx, getElem!_pos y n hlty]
        rfl
    exact hstep x.size le_rfl

/-- Exact refinement of `Cryptix.CertiWHIR.univariateWeightEval` to `univariateWeightPoly`. -/
theorem univariateWeightEval_exec_refines (z : GoldilocksExt5) (suffix : Array GoldilocksExt5) :
    GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval z suffix) =
      univariateWeightPoly (GoldilocksExt5.toModel z) (arrayToFinExt5 suffix rfl) := by
  unfold Cryptix.CertiWHIR.univariateWeightEval
  have hrun :
      (Id.run do
        let mut acc := GoldilocksExt5.one
        let mut zp := z
        for sj in suffix do
          let term := (GoldilocksExt5.one.sub sj).add (sj.mul zp)
          acc := acc.mul term
          zp := zp.mul zp
        return acc) =
      (suffix.toList.foldl
        (fun (s : GoldilocksExt5 × GoldilocksExt5) sj =>
          (s.1.mul ((GoldilocksExt5.one.sub sj).add (sj.mul s.2)), s.2.mul s.2))
        (GoldilocksExt5.one, z)).1 := by
    change ((forIn (m := Id) suffix (GoldilocksExt5.one, z)
      (fun sj s => pure (ForInStep.yield (s.1.mul ((GoldilocksExt5.one.sub sj).add (sj.mul s.2)), s.2.mul s.2)))).run).1 = _
    rw [← Array.forIn_toList]
    exact congrArg Prod.fst (list_forIn_id_yield_eq_foldl suffix.toList _ _)
  rw [hrun]
  have hlist : ∀ (l : List GoldilocksExt5) (acc zp : GoldilocksExt5) (k : Nat),
      GoldilocksExt5.toModel zp = (GoldilocksExt5.toModel z) ^ (2 ^ k) →
      GoldilocksExt5.toModel
        (l.foldl (fun (s : GoldilocksExt5 × GoldilocksExt5) sj =>
          (s.1.mul ((GoldilocksExt5.one.sub sj).add (sj.mul s.2)), s.2.mul s.2)) (acc, zp)).1 =
      GoldilocksExt5.toModel acc *
        ∏ j : Fin l.length,
          ((1 - GoldilocksExt5.toModel l[j.val]) +
            GoldilocksExt5.toModel l[j.val] * (GoldilocksExt5.toModel z) ^ (2 ^ (k + j.val))) := by
    intro l
    induction l with
    | nil =>
      intro acc zp k _
      simp
    | cons hd tl ih =>
      intro acc zp k hzp
      rw [List.foldl_cons]
      have hzp2 : GoldilocksExt5.toModel (zp.mul zp) = (GoldilocksExt5.toModel z) ^ (2 ^ (k + 1)) := by
        change GoldilocksExt5.toModel (zp * zp) = _
        rw [GoldilocksExt5.toModel_mul, hzp, ← pow_add, pow_succ, mul_two]
      rw [ih _ _ (k + 1) hzp2]
      change GoldilocksExt5.toModel (acc * ((1 - hd) + hd * zp)) * _ = _
      rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub,
        GoldilocksExt5.toModel_one, GoldilocksExt5.toModel_mul, hzp]
      have hprodSucc :
          (∏ j : Fin (hd :: tl).length,
            (1 - GoldilocksExt5.toModel (hd :: tl)[j.val] +
              GoldilocksExt5.toModel (hd :: tl)[j.val] * (GoldilocksExt5.toModel z) ^ 2 ^ (k + j.val))) =
          (1 - GoldilocksExt5.toModel hd + GoldilocksExt5.toModel hd * (GoldilocksExt5.toModel z) ^ 2 ^ k) *
            ∏ j : Fin tl.length,
              (1 - GoldilocksExt5.toModel tl[j.val] +
                GoldilocksExt5.toModel tl[j.val] * (GoldilocksExt5.toModel z) ^ 2 ^ (k + 1 + j.val)) := by
        have h1 := Fin.prod_univ_succ (fun j : Fin (tl.length + 1) =>
          1 - GoldilocksExt5.toModel (hd :: tl)[j.val] +
            GoldilocksExt5.toModel (hd :: tl)[j.val] * (GoldilocksExt5.toModel z) ^ 2 ^ (k + j.val))
        refine h1.trans ?_
        simp only [Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ]
        exact congrArg ((1 - GoldilocksExt5.toModel hd +
          GoldilocksExt5.toModel hd * (GoldilocksExt5.toModel z) ^ 2 ^ k) * ·)
          (Finset.prod_congr rfl fun j _ => by
            rw [show k + (j.val + 1) = k + 1 + j.val by omega])
      rw [hprodSucc, mul_assoc]
  rw [hlist suffix.toList GoldilocksExt5.one z 0 (by simp)]
  have hone : GoldilocksExt5.toModel GoldilocksExt5.one = 1 := GoldilocksExt5.toModel_one
  rw [hone, one_mul]
  unfold univariateWeightPoly arrayToFinExt5
  refine Fintype.prod_equiv (finCongr (by simp : suffix.toList.length = suffix.size)) _ _ fun j => ?_
  simp only [zero_add, finCongr_apply, Fin.val_cast, Array.getElem_toList]

/-- Exact refinement of `Cryptix.CertiWHIR.foldEvalStep` to `Multilinear.foldFirst`. -/
theorem foldEvalStep_exec_refines {m : ℕ} {evals next : Array GoldilocksExt5} {α : GoldilocksExt5}
    (hsz : evals.size = 2 ^ (m + 1))
    (h : Cryptix.CertiWHIR.foldEvalStep evals α = some next) :
    ∃ hnext : next.size = 2 ^ m,
      arrayTableExt5 next hnext =
        Multilinear.foldFirst (GoldilocksExt5.toModel α) (arrayTableExt5 evals hsz) := by
  unfold Cryptix.CertiWHIR.foldEvalStep at h
  have hpos : evals.size ≠ 0 := by rw [hsz]; exact (Nat.two_pow_pos _).ne'
  have heven : evals.size % 2 = 0 := by rw [hsz, pow_succ]; omega
  have hcond : (evals.size == 0 || evals.size % 2 != 0) = false := by
    simp [hpos, heven]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  have hhalf : evals.size / 2 = 2 ^ m := by rw [hsz, pow_succ]; omega
  let fstep : Array GoldilocksExt5 → Nat → Array GoldilocksExt5 :=
    fun acc i => acc.push (Cryptix.CertiWHIR.foldPair α evals[2 * i]! evals[2 * i + 1]!)
  have hloopSz : ∀ n : Nat,
      ((List.range n).foldl fstep (Array.mkEmpty (evals.size / 2))).size = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [fstep]
  have hloopGet : ∀ (n : Nat) (hn : n ≤ 2 ^ m) (j : Nat) (hj : j < n),
      GoldilocksExt5.toModel (((List.range n).foldl fstep (Array.mkEmpty (evals.size / 2)))[j]'(by
        rw [hloopSz n]; exact hj)) =
        (1 - GoldilocksExt5.toModel α) *
          GoldilocksExt5.toModel (evals[2 * j]'(by rw [hsz, pow_succ']; omega)) +
        GoldilocksExt5.toModel α *
          GoldilocksExt5.toModel (evals[2 * j + 1]'(by rw [hsz, pow_succ']; omega)) := by
    intro n
    induction n with
    | zero => intro _ _ hj; omega
    | succ n ih =>
      intro hn j hj
      have hfoldEq : (List.range (n + 1)).foldl fstep (Array.mkEmpty (evals.size / 2)) =
          ((List.range n).foldl fstep (Array.mkEmpty (evals.size / 2))).push
            (Cryptix.CertiWHIR.foldPair α evals[2 * n]! evals[2 * n + 1]!) := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hgetEq :
          ((List.range (n + 1)).foldl fstep (Array.mkEmpty (evals.size / 2)))[j]'(by rw [hloopSz]; exact hj) =
          (((List.range n).foldl fstep (Array.mkEmpty (evals.size / 2))).push
            (Cryptix.CertiWHIR.foldPair α evals[2 * n]! evals[2 * n + 1]!))[j]'(by
              rw [Array.size_push, hloopSz]; exact hj) := by
        congr 1
      rw [hgetEq, Array.getElem_push]
      split_ifs with hlt
      · have hlt' : j < n := by rw [hloopSz] at hlt; exact hlt
        exact ih (by omega) j hlt'
      · have hjEq : j = n := by rw [hloopSz] at hlt; omega
        subst hjEq
        have hlt0 : 2 * j < evals.size := by rw [hsz, pow_succ']; omega
        have hlt1 : 2 * j + 1 < evals.size := by rw [hsz, pow_succ']; omega
        rw [foldPair_refines, getElem!_pos evals (2 * j) hlt0, getElem!_pos evals (2 * j + 1) hlt1]
  have hnextEq : next = (List.range (2 ^ m)).foldl fstep (Array.mkEmpty (evals.size / 2)) := by
    rw [← h, ← hhalf]
    change (forIn (m := Id) [0:evals.size / 2] (Array.mkEmpty (evals.size / 2))
      (fun i acc => pure (ForInStep.yield (fstep acc i)))).run = _
    rw [range_zero_forIn_eq_list]
    exact list_forIn_id_yield_eq_foldl _ _ _
  have hnextSz : next.size = 2 ^ m := by rw [hnextEq]; exact hloopSz (2 ^ m)
  refine ⟨hnextSz, ?_⟩
  funext b
  simp only [arrayTableExt5, Multilinear.foldFirst]
  have hget := hloopGet (2 ^ m) le_rfl (natOfBits b) (natOfBits_lt b)
  have heq0 : natOfBits (Fin.cons false b) = 2 * natOfBits b := by
    simp [natOfBits_cons]
  have heq1 : natOfBits (Fin.cons true b) = 2 * natOfBits b + 1 := by
    simp [natOfBits_cons]; omega
  have hgetNext : next[natOfBits b]'(by rw [hnextSz]; exact natOfBits_lt b) =
      ((List.range (2 ^ m)).foldl fstep (Array.mkEmpty (evals.size / 2)))[natOfBits b]'(by
        rw [hloopSz]; exact natOfBits_lt b) := by
    congr 1
  rw [hgetNext, hget]
  congr 2 <;> congr 1 <;> simp [heq0, heq1]

/-- Exact refinement of `Cryptix.CertiWHIR.mleEval` to `Multilinear.mleEval`. -/
theorem mleEval_exec_refines {evals pt : Array GoldilocksExt5} {v : GoldilocksExt5}
    (h : Cryptix.CertiWHIR.mleEval evals pt = some v) :
    ∃ hsz : evals.size = 2 ^ pt.size,
      GoldilocksExt5.toModel v =
        Multilinear.mleEval (arrayTableExt5 evals hsz) (arrayToFinExt5 pt rfl) := by
  cases pt with
  | mk l =>
    unfold Cryptix.CertiWHIR.mleEval Cryptix.CertiWHIR.foldEvals at h
    by_cases hsz : (evals.size != 2 ^ (Array.mk l).size) = true
    · simp only [hsz, ↓reduceIte] at h; cases h
    · have hszf : (evals.size != 2 ^ (Array.mk l).size) = false := Bool.eq_false_iff.mpr hsz
      have heq : evals.size = 2 ^ l.length := by
        simpa using bne_eq_false_iff_eq.mp hszf
      simp only [hszf, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨heq, ?_⟩
      have hfor : ∀ (xs : List GoldilocksExt5) (cur fin : Array GoldilocksExt5)
          (hcur : cur.size = 2 ^ xs.length),
          forIn (m := Option) xs cur (fun α c =>
            match Cryptix.CertiWHIR.foldEvalStep c α with
            | some next => pure (ForInStep.yield next)
            | none => failure) = some fin →
          ∃ hfin : fin.size = 1,
            GoldilocksExt5.toModel (fin[0]'(by omega)) =
              Multilinear.mleEval (arrayTableExt5 cur hcur)
                (fun i : Fin xs.length => GoldilocksExt5.toModel xs[i.val]) := by
        intro xs
        induction xs with
        | nil =>
          intro cur fin hcur hf
          simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hf
          subst hf
          refine ⟨by simpa using hcur, ?_⟩
          unfold Multilinear.mleEval arrayTableExt5
          have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
            ext b; simp [funext_iff]
          rw [huniv, Finset.sum_singleton, eqPoly_zero, mul_one]
          rfl
        | cons α tl ih =>
          intro cur fin hcur hf
          simp only [List.forIn_cons] at hf
          cases hstep : Cryptix.CertiWHIR.foldEvalStep cur α with
          | none => simp [hstep, failure] at hf
          | some next =>
            simp only [hstep, Option.pure_def] at hf
            obtain ⟨hnext, htab⟩ := foldEvalStep_exec_refines (m := tl.length) (by simpa using hcur) hstep
            obtain ⟨hfin, hval⟩ := ih next fin hnext hf
            refine ⟨hfin, ?_⟩
            rw [hval, htab, mleEval_foldFirst]
            congr 1
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
      rcases Option.bind_eq_some_iff.mp h with ⟨fin, hfinRun, hfinCheck⟩
      rw [← Array.forIn_toList] at hfinRun
      obtain ⟨hfin1, hfinVal⟩ := hfor l evals fin heq hfinRun
      simp only [hfin1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfinCheck
      rw [← hfinCheck, getElem!_pos fin 0 (by omega), hfinVal]
      rfl

/-! ## 8. Odd-Characteristic Polynomial Folding & Reconstruction -/

/-- Even-index part of a polynomial `P : Fp5Model[X]` of degree `< 2 * d`:
`(polyEven d P)(Y) = ∑_{i < d} P_{2i} Y^i`. -/
noncomputable def polyEven (d : ℕ) (P : Fp5Model[X]) : Fp5Model[X] :=
  ∑ i : Fin d, Polynomial.C (P.coeff (2 * i.val)) * Polynomial.X ^ i.val

/-- Odd-index part of a polynomial `P : Fp5Model[X]` of degree `< 2 * d`:
`(polyOdd d P)(Y) = ∑_{i < d} P_{2i+1} Y^i`. -/
noncomputable def polyOdd (d : ℕ) (P : Fp5Model[X]) : Fp5Model[X] :=
  ∑ i : Fin d, Polynomial.C (P.coeff (2 * i.val + 1)) * Polynomial.X ^ i.val

/-- Odd-characteristic polynomial fold:
`polyFold d α P = (1 - α) * polyEven d P + α * polyOdd d P`. -/
noncomputable def polyFold (d : ℕ) (α : Fp5Model) (P : Fp5Model[X]) : Fp5Model[X] :=
  Polynomial.C (1 - α) * polyEven d P + Polynomial.C α * polyOdd d P

theorem coeff_polyEven (d : ℕ) (P : Fp5Model[X]) (k : ℕ) :
    (polyEven d P).coeff k = if k < d then P.coeff (2 * k) else 0 := by
  unfold polyEven
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < d
  · rw [ite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi; simp [show k ≠ i.val from fun h => hi (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [show k ≠ i.val from fun h => hk (h ▸ i.isLt)]

theorem coeff_polyOdd (d : ℕ) (P : Fp5Model[X]) (k : ℕ) :
    (polyOdd d P).coeff k = if k < d then P.coeff (2 * k + 1) else 0 := by
  unfold polyOdd
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < d
  · rw [ite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi; simp [show k ≠ i.val from fun h => hi (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [show k ≠ i.val from fun h => hk (h ▸ i.isLt)]

theorem degree_polyEven_lt (d : ℕ) (P : Fp5Model[X]) : (polyEven d P).degree < d := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_polyEven, ite_eq_right (not_lt.mpr hk)]

theorem degree_polyOdd_lt (d : ℕ) (P : Fp5Model[X]) : (polyOdd d P).degree < d := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_polyOdd, ite_eq_right (not_lt.mpr hk)]

theorem degree_polyFold_lt (d : ℕ) (α : Fp5Model) (P : Fp5Model[X]) :
    (polyFold d α P).degree < d :=
  (degree_add_le _ _).trans_lt (max_lt (degree_C_mul_lt (degree_polyEven_lt d P))
    (degree_C_mul_lt (degree_polyOdd_lt d P)))

/-- **Exact polynomial-to-multilinear fold identity:**
`polyTable m (polyFold (2^m) α P) = Multilinear.foldFirst α (polyTable (m + 1) P)`. -/
theorem polyTable_polyFold (m : ℕ) (α : Fp5Model) (P : Fp5Model[X]) :
    polyTable m (polyFold (2 ^ m) α P) = Multilinear.foldFirst α (polyTable (m + 1) P) := by
  funext b
  have hlt : natOfBits b < 2 ^ m := natOfBits_lt b
  have heq0 : natOfBits (Fin.cons false b) = 2 * natOfBits b := by simp [natOfBits_cons]
  have heq1 : natOfBits (Fin.cons true b) = 2 * natOfBits b + 1 := by simp [natOfBits_cons]; omega
  simp only [polyTable, polyFold, Multilinear.foldFirst, coeff_add, coeff_C_mul,
    coeff_polyEven, coeff_polyOdd, hlt, ↓reduceIte, heq0, heq1]

/-- Reconstruct a degree-`< 2 * d` polynomial from its even and odd parts `(v₀, v₁)`. -/
noncomputable def polyUnfold (d : ℕ) (v₀ v₁ : Fp5Model[X]) : Fp5Model[X] :=
  ∑ i : Fin d,
    (Polynomial.C (v₀.coeff i.val) * Polynomial.X ^ (2 * i.val) +
     Polynomial.C (v₁.coeff i.val) * Polynomial.X ^ (2 * i.val + 1))

theorem coeff_polyUnfold (d : ℕ) (v₀ v₁ : Fp5Model[X]) (k : ℕ) :
    (polyUnfold d v₀ v₁).coeff k =
      if k / 2 < d then
        if k % 2 = 0 then v₀.coeff (k / 2) else v₁.coeff (k / 2)
      else 0 := by
  unfold polyUnfold
  rw [finsetSum_coeff]
  simp_rw [coeff_add, coeff_C_mul_X_pow]
  by_cases hlt : k / 2 < d
  · rw [ite_eq_left hlt, Finset.sum_eq_single ⟨k / 2, hlt⟩]
    · by_cases hev : k % 2 = 0
      · have h1 : k = 2 * (k / 2) := by omega
        have h2 : ¬ k = 2 * (k / 2) + 1 := by omega
        rw [ite_eq_left hev, ite_eq_left h1, ite_eq_right h2, add_zero]
      · have h1 : ¬ k = 2 * (k / 2) := by omega
        have h2 : k = 2 * (k / 2) + 1 := by omega
        rw [ite_eq_right hev, ite_eq_right h1, ite_eq_left h2, zero_add]
    · intro i _ hi
      have hne : k / 2 ≠ i.val := fun h => hi (Fin.ext h.symm)
      have h1 : ¬ k = 2 * i.val := by omega
      have h2 : ¬ k = 2 * i.val + 1 := by omega
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hlt]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ¬ k = 2 * i.val := by have := i.isLt; omega
    have h2 : ¬ k = 2 * i.val + 1 := by have := i.isLt; omega
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]

theorem degree_polyUnfold_lt (d : ℕ) (v₀ v₁ : Fp5Model[X]) :
    (polyUnfold d v₀ v₁).degree < (2 * d : ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_polyUnfold, ite_eq_right (by omega)]

theorem polyEven_polyUnfold (d : ℕ) {v₀ v₁ : Fp5Model[X]} (hv₀ : v₀.degree < d) :
    polyEven d (polyUnfold d v₀ v₁) = v₀ := by
  rw [AddMonoidAlgebra.ext_iff]
  refine Finsupp.ext fun k => ?_
  rw [coeff_polyEven]
  by_cases hk : k < d
  · rw [ite_eq_left hk, coeff_polyUnfold]
    have h1 : 2 * k / 2 = k := by omega
    have h2 : 2 * k % 2 = 0 := by omega
    rw [h1, ite_eq_left hk, ite_eq_left h2]
  · rw [ite_eq_right hk]
    exact ((Polynomial.degree_lt_iff_coeff_zero v₀ d).mp hv₀ k (not_lt.mp hk)).symm

theorem polyOdd_polyUnfold (d : ℕ) {v₀ v₁ : Fp5Model[X]} (hv₁ : v₁.degree < d) :
    polyOdd d (polyUnfold d v₀ v₁) = v₁ := by
  rw [AddMonoidAlgebra.ext_iff]
  refine Finsupp.ext fun k => ?_
  rw [coeff_polyOdd]
  by_cases hk : k < d
  · rw [ite_eq_left hk, coeff_polyUnfold]
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : ¬ (2 * k + 1) % 2 = 0 := by omega
    rw [h1, ite_eq_left hk, ite_eq_right h2]
  · rw [ite_eq_right hk]
    exact ((Polynomial.degree_lt_iff_coeff_zero v₁ d).mp hv₁ k (not_lt.mp hk)).symm

theorem eval_polyUnfold (d : ℕ) {v₀ v₁ : Fp5Model[X]}
    (hv₀ : v₀.degree < d) (hv₁ : v₁.degree < d) (y : Fp5Model) :
    (polyUnfold d v₀ v₁).eval y = v₀.eval (y ^ 2) + y * v₁.eval (y ^ 2) := by
  have hsum : ∀ p : Fp5Model[X], p.degree < d →
      p.eval (y ^ 2) = ∑ i : Fin d, p.coeff i.val * (y ^ 2) ^ i.val := fun p hp => by
    have heq : p = ∑ i : Fin d, Polynomial.C (p.coeff i.val) * Polynomial.X ^ i.val := by
      rw [AddMonoidAlgebra.ext_iff]
      refine Finsupp.ext fun k => ?_
      rw [finsetSum_coeff]
      simp_rw [coeff_C_mul_X_pow]
      by_cases hk : k < d
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro i _ hi; simp [show k ≠ i.val from fun h => hi (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.degree_lt_iff_coeff_zero p d).mp hp k (not_lt.mp hk)
        · intro i _; simp [show k ≠ i.val from fun h => hk (h ▸ i.isLt)]
    conv_lhs => rw [heq]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hsum v₀ hv₀, hsum v₁ hv₁]
  unfold polyUnfold
  rw [eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_succ, pow_mul]
  ring

/-- **Odd-Char Binary-Fold Reconstruction (`whir_line_fold_reconstruct`).** -/
theorem whir_line_fold_reconstruct {d A : ℕ} (hdA : d ≤ A)
    {Dsq : Finset Fp5Model} {u u₀ u₁ : Fp5Model → Fp5Model} {α : Fp5Model}
    {Q : Fp5Model[X]} (hQ : Q.degree < d)
    {B : Finset Fp5Model} (_hBD : B ⊆ Dsq) (hBA : A ≤ B.card)
    (hagree : ∀ z ∈ B, (1 - α) * u₀ z + α * u₁ z = Q.eval z)
    (hex : ∃ v₀ v₁ : Fp5Model[X], v₀.degree < d ∧ v₁.degree < d ∧
      ∀ z ∈ B, u₀ z = v₀.eval z ∧ u₁ z = v₁.eval z) :
    ∃ P : Fp5Model[X], P.degree < (2 * d : ℕ) ∧ polyFold d α P = Q ∧
      ∀ y : Fp5Model, y ≠ 0 → y ^ 2 ∈ B →
        u₀ (y ^ 2) = (u y + u (-y)) * (2 : Fp5Model)⁻¹ →
        u₁ (y ^ 2) = (u y - u (-y)) * (2 : Fp5Model)⁻¹ * y⁻¹ →
        u y = P.eval y ∧ u (-y) = P.eval (-y) := by
  obtain ⟨v₀, v₁, hv₀, hv₁, hvAg⟩ := hex
  let P : Fp5Model[X] := polyUnfold d v₀ v₁
  have hPdeg : P.degree < (2 * d : ℕ) := degree_polyUnfold_lt d v₀ v₁
  have hPfold : polyFold d α P = Q := by
    have hfoldEq : polyFold d α P = Polynomial.C (1 - α) * v₀ + Polynomial.C α * v₁ := by
      unfold polyFold
      rw [polyEven_polyUnfold d hv₀, polyOdd_polyUnfold d hv₁]
    rw [hfoldEq]
    refine poly_eq_of_agree_gt_deg
      ((degree_add_le _ _).trans_lt (max_lt (degree_C_mul_lt hv₀) (degree_C_mul_lt hv₁)))
      hQ (hdA.trans hBA) fun z hz => ?_
    rw [eval_add, eval_mul, eval_C, eval_mul, eval_C, ← (hvAg z hz).1, ← (hvAg z hz).2]
    exact hagree z hz
  refine ⟨P, hPdeg, hPfold, ?_⟩
  intro y hy hyB hu0 hu1
  have h2 : (2 : Fp5Model) ≠ 0 := Fp5Model.two_ne_zero
  have hv0y : v₀.eval (y ^ 2) = (u y + u (-y)) * (2 : Fp5Model)⁻¹ := (hvAg (y ^ 2) hyB).1.symm.trans hu0
  have hv1y : v₁.eval (y ^ 2) = (u y - u (-y)) * (2 : Fp5Model)⁻¹ * y⁻¹ := (hvAg (y ^ 2) hyB).2.symm.trans hu1
  have hPy : P.eval y = v₀.eval (y ^ 2) + y * v₁.eval (y ^ 2) := eval_polyUnfold d hv₀ hv₁ y
  have hPny : P.eval (-y) = v₀.eval (y ^ 2) - y * v₁.eval (y ^ 2) := by
    have h := eval_polyUnfold d hv₀ hv₁ (-y)
    rw [neg_sq] at h
    rw [h]; ring
  have hmul : y * ((u y - u (-y)) * (2 : Fp5Model)⁻¹ * y⁻¹) = (u y - u (-y)) * (2 : Fp5Model)⁻¹ := by
    rw [mul_comm y, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  constructor
  · rw [hPy, hv0y, hv1y, hmul]
    have hcancel : (u y + u (-y)) * (2 : Fp5Model)⁻¹ + (u y - u (-y)) * (2 : Fp5Model)⁻¹ =
        u y * (2 * (2 : Fp5Model)⁻¹) := by ring
    rw [hcancel, mul_inv_cancel₀ h2, mul_one]
  · rw [hPny, hv0y, hv1y, hmul]
    have hcancel : (u y + u (-y)) * (2 : Fp5Model)⁻¹ - (u y - u (-y)) * (2 : Fp5Model)⁻¹ =
        u (-y) * (2 * (2 : Fp5Model)⁻¹) := by ring
    rw [hcancel, mul_inv_cancel₀ h2, mul_one]

/-! ## 9. Executable Verifier Extraction & `combRand`/`shiftRand` Peeling (`P0-1.B`) -/

/-- Exact extraction of `k` odd-characteristic degree-2 sumcheck rounds from
`runSumcheckRoundsWith H cur ch claim k = some (cur', ch', claim', alphas)`. -/
theorem runSumcheckRoundsWith_extract {H : WhirHashOracle} {cur cur' : TwoCursor}
    {ch ch' : V7Challenger} {claim claim' : GoldilocksExt5} {k : Nat}
    {alphas : Array GoldilocksExt5}
    (h : Cryptix.CertiWHIR.runSumcheckRoundsWith H cur ch claim k = some (cur', ch', claim', alphas)) :
    ∃ (hsz : alphas.size = k) (curs : Fin (k + 1) → TwoCursor)
      (chs : Fin (k + 1) → V7Challenger) (sigmas : Fin (k + 1) → GoldilocksExt5)
      (c0s c2s : Fin k → GoldilocksExt5),
      curs 0 = cur ∧ curs (Fin.last k) = cur' ∧
      chs 0 = ch ∧ chs (Fin.last k) = ch' ∧
      sigmas 0 = claim ∧ sigmas (Fin.last k) = claim' ∧
      ∀ j : Fin k,
        ∃ (cMid : TwoCursor),
          (curs j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
          cMid.readFrontExt5 = some (curs j.succ, c2s j) ∧
          let c1 := sumcheckRecoverC1 (sigmas j.castSucc) (c0s j) (c2s j)
          let t1 := observeTaggedWith H (chs j.castSucc) .whirSumcheck
            (encodeSumcheckRound (c0s j) (c2s j))
          sampleChallengeExt5With H t1 = some (chs j.succ, alphas[j.val]'(by omega)) ∧
          sigmas j.succ = sumcheckEvalDeg2 (c0s j) c1 (c2s j) (alphas[j.val]'(by omega)) := by
  unfold Cryptix.CertiWHIR.runSumcheckRoundsWith at h
  have hstepFn :
      ∀ (n start : Nat) (cur0 cur1 : TwoCursor) (ch0 ch1 : V7Challenger)
        (cl0 cl1 : GoldilocksExt5) (al0 al1 : Array GoldilocksExt5),
        forIn (m := Option) (List.range' start n) (cur0, ch0, cl0, al0) (fun _ s => do
          let (c1, c0) ← s.1.readFrontExt5
          let (c2, c2Coeff) ← c1.readFrontExt5
          let c1Coeff := sumcheckRecoverC1 s.2.2.1 c0 c2Coeff
          if !(sumcheckCheckDeg2 s.2.2.1 c0 c1Coeff c2Coeff) then failure
          let t1 := observeTaggedWith H s.2.1 .whirSumcheck (encodeSumcheckRound c0 c2Coeff)
          let (t2, α) ← sampleChallengeExt5With H t1
          pure (ForInStep.yield (c2, t2, sumcheckEvalDeg2 c0 c1Coeff c2Coeff α, s.2.2.2.push α))) =
          some (cur1, ch1, cl1, al1) →
        ∃ (hsz : al1.size = al0.size + n)
          (hpref : ∀ i (hi : i < al0.size), al1[i]'(by omega) = al0[i]'hi)
          (curs : Fin (n + 1) → TwoCursor) (chs : Fin (n + 1) → V7Challenger)
          (sigmas : Fin (n + 1) → GoldilocksExt5) (c0s c2s : Fin n → GoldilocksExt5),
          curs 0 = cur0 ∧ curs (Fin.last n) = cur1 ∧
          chs 0 = ch0 ∧ chs (Fin.last n) = ch1 ∧
          sigmas 0 = cl0 ∧ sigmas (Fin.last n) = cl1 ∧
          ∀ j : Fin n,
            ∃ cMid : TwoCursor,
              (curs j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
              cMid.readFrontExt5 = some (curs j.succ, c2s j) ∧
              let c1 := sumcheckRecoverC1 (sigmas j.castSucc) (c0s j) (c2s j)
              let t1 := observeTaggedWith H (chs j.castSucc) .whirSumcheck
                (encodeSumcheckRound (c0s j) (c2s j))
              sampleChallengeExt5With H t1 = some (chs j.succ, al1[al0.size + j.val]'(by omega)) ∧
              sigmas j.succ = sumcheckEvalDeg2 (c0s j) c1 (c2s j) (al1[al0.size + j.val]'(by omega)) := by
    intro n
    induction n with
    | zero =>
      intro start cur0 cur1 ch0 ch1 cl0 cl1 al0 al1 hrun
      simp only [List.range'_zero, List.forIn_nil, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hrun
      exact ⟨by simp, fun _ _ => rfl, fun _ => cur0, fun _ => ch0, fun _ => cl0,
        Fin.elim0, Fin.elim0, rfl, rfl, rfl, rfl, rfl, rfl, fun j => Fin.elim0 j⟩
    | succ n ih =>
      intro start cur0 cur1 ch0 ch1 cl0 cl1 al0 al1 hrun
      rw [List.range'_succ, List.forIn_cons] at hrun
      rcases Option.bind_eq_some_iff.mp hrun with ⟨step, hstep, htail⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨cMid, c0v⟩, hrc0, hstep⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c2v, c2val⟩, hrc2, hstep⟩
      cases hchk : sumcheckCheckDeg2 cl0 c0v (sumcheckRecoverC1 cl0 c0v c2val) c2val with
      | false =>
        simp only [hchk, Bool.not_false, ↓reduceIte, failure] at hstep
        cases hstep
      | true =>
        simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t2v, αv⟩, hsamp, hstep⟩
        simp only [Option.pure_def, Option.some.injEq] at hstep
        subst hstep
        dsimp only at htail
        obtain ⟨hsz1, hpref1, curs1, chs1, sigmas1, c0s1, c2s1, hc0, hc1, ht0, ht1, hs0, hs1, hsteps1⟩ :=
          ih (start + 1) c2v cur1 t2v ch1
            (sumcheckEvalDeg2 c0v (sumcheckRecoverC1 cl0 c0v c2val) c2val αv) cl1
            (al0.push αv) al1 htail
        have hsz : al1.size = al0.size + (n + 1) := by simp at hsz1; omega
        refine ⟨hsz, ?_, Fin.cons cur0 curs1, Fin.cons ch0 chs1, Fin.cons cl0 sigmas1,
          Fin.cons c0v c0s1, Fin.cons c2val c2s1, rfl, ?_, rfl, ?_, rfl, ?_, ?_⟩
        · intro i hi
          have h1 := hpref1 i (by simp; omega)
          rw [Array.getElem_push_lt hi] at h1
          exact h1
        · exact hc1
        · exact ht1
        · exact hs1
        · intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · have hget : al1[al0.size]'(by omega) = αv := by
              have h1 := hpref1 al0.size (by simp)
              rw [Array.getElem_push_eq] at h1
              exact h1
            refine ⟨cMid, hrc0, ?_, ?_, ?_⟩
            · simp only [Fin.cons_succ, hc0]; exact hrc2
            · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ht0, Fin.val_zero,
                add_zero]
              rw [hget]
              exact hsamp
            · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hs0, Fin.val_zero,
                add_zero]
              rw [hget]
          · obtain ⟨cm', hm1, hm2, hm3, hm4⟩ := hsteps1 j'
            have hidx : al0.size + (j'.val + 1) = (al0.push αv).size + j'.val := by simp; omega
            have hget : al1[al0.size + (j'.val + 1)]'(by omega) =
                al1[(al0.push αv).size + j'.val]'(by omega) :=
              array_getElem_congr al1 _ _ hidx
            refine ⟨cm', hm1, hm2, ?_, ?_⟩
            · simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.val_succ, hget]
              exact hm3
            · simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.val_succ, hget]
              exact hm4
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cF, tF, clF, alF⟩, hfor, hret⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hret
  rw [range_zero_forIn_eq_list, List.range_eq_range'] at hfor
  obtain ⟨hsz, _, curs, chs, sigmas, c0s, c2s, hc0, hcF, ht0, htF, hs0, hsF, hsteps⟩ :=
    hstepFn k 0 cur cF ch tF claim clF (Array.mkEmpty k) alF hfor
  simp only [Array.mkEmpty_eq, Array.size_empty, zero_add] at hsz hsteps
  exact ⟨hsz, curs, chs, sigmas, c0s, c2s, hc0, hcF, ht0, htF, hs0, hsF, hsteps⟩

/-- Exact extraction of `count` OOD samples from
`readOodSamplesWith H cur ch count = some (cur', ch', samples)`. -/
theorem readOodSamplesWith_extract {H : WhirHashOracle} {cur cur' : TwoCursor}
    {ch ch' : V7Challenger} {count : Nat} {samples : Array (GoldilocksExt5 × GoldilocksExt5)}
    (h : Cryptix.CertiWHIR.readOodSamplesWith H cur ch count = some (cur', ch', samples)) :
    ∃ (hsz : samples.size = count)
      (chs1 : Fin (count + 1) → V7Challenger)
      (curs : Fin (count + 1) → TwoCursor)
      (chs2 : Fin (count + 1) → V7Challenger),
      chs1 0 = ch ∧ chs2 0 = chs1 (Fin.last count) ∧ chs2 (Fin.last count) = ch' ∧
      curs 0 = cur ∧ curs (Fin.last count) = cur' ∧
      (∀ j : Fin count,
        sampleChallengeExt5With H (chs1 j.castSucc) = some (chs1 j.succ, (samples[j.val]'(by omega)).1)) ∧
      (∀ j : Fin count,
        (curs j.castSucc).readFrontExt5 = some (curs j.succ, (samples[j.val]'(by omega)).2) ∧
        chs2 j.succ = observeTaggedWith H (chs2 j.castSucc) .whirOod
          (GoldilocksExt5.pushBytes ByteArray.empty (samples[j.val]'(by omega)).2)) := by
  unfold Cryptix.CertiWHIR.readOodSamplesWith at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨tMid, pts⟩, hloop1, hrest⟩
  rcases Option.bind_eq_some_iff.mp hrest with ⟨⟨cFin, tFin, smps⟩, hloop2, hret⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hret
  obtain ⟨rfl, rfl, rfl⟩ := hret
  rw [range_zero_forIn_eq_list, List.range_eq_range'] at hloop1 hloop2
  have hL1 : ∀ (n start : Nat) (t0 t1 : V7Challenger) (p0 p1 : Array GoldilocksExt5),
      forIn (m := Option) (List.range' start n) (t0, p0) (fun _ s => do
        let (t', oodPt) ← sampleChallengeExt5With H s.1
        pure (ForInStep.yield (t', s.2.push oodPt))) = some (t1, p1) →
      ∃ (hsz : p1.size = p0.size + n)
        (hpref : ∀ i (hi : i < p0.size), p1[i]'(by omega) = p0[i]'hi)
        (chs1 : Fin (n + 1) → V7Challenger),
        chs1 0 = t0 ∧ chs1 (Fin.last n) = t1 ∧
        ∀ j : Fin n,
          sampleChallengeExt5With H (chs1 j.castSucc) =
            some (chs1 j.succ, p1[p0.size + j.val]'(by omega)) := by
    intro n
    induction n with
    | zero =>
      intro start t0 t1 p0 p1 hf
      simp only [List.range'_zero, List.forIn_nil, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨by simp, fun _ _ => rfl, fun _ => t0, rfl, rfl, fun j => Fin.elim0 j⟩
    | succ n ih =>
      intro start t0 t1 p0 p1 hf
      rw [List.range'_succ, List.forIn_cons] at hf
      rcases Option.bind_eq_some_iff.mp hf with ⟨step, hstep, htail⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t', pt⟩, hsamp, hstep⟩
      simp only [Option.pure_def, Option.some.injEq] at hstep
      subst hstep
      dsimp only at htail
      obtain ⟨hsz1, hpref1, chs1, ht0, ht1, hst⟩ := ih (start + 1) t' t1 (p0.push pt) p1 htail
      have hsz : p1.size = p0.size + (n + 1) := by simp at hsz1; omega
      refine ⟨hsz, ?_, Fin.cons t0 chs1, rfl, ht1, ?_⟩
      · intro i hi
        have h1 := hpref1 i (by simp; omega)
        rw [Array.getElem_push_lt hi] at h1
        exact h1
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · have hget : p1[p0.size]'(by omega) = pt := by
            have h1 := hpref1 p0.size (by simp)
            rw [Array.getElem_push_eq] at h1
            exact h1
          simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ht0,
            Fin.val_zero, add_zero]
          rw [hget]
          exact hsamp
        · have hidx : p0.size + (j'.val + 1) = (p0.push pt).size + j'.val := by simp; omega
          have hget : p1[p0.size + (j'.val + 1)]'(by omega) = p1[(p0.push pt).size + j'.val]'(by omega) :=
            array_getElem_congr p1 _ _ hidx
          simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.val_succ, hget]
          exact hst j'
  have hL2 : ∀ (n start : Nat) (c0 c1 : TwoCursor) (t0 t1 : V7Challenger)
      (s0 s1 : Array (GoldilocksExt5 × GoldilocksExt5)),
      forIn (m := Option) (List.range' start n) (c0, t0, s0) (fun i s => do
        let (c', oodVal) ← s.1.readFrontExt5
        let t' := observeTaggedWith H s.2.1 .whirOod (GoldilocksExt5.pushBytes ByteArray.empty oodVal)
        pure (ForInStep.yield (c', t', s.2.2.push (pts[i]!, oodVal)))) = some (c1, t1, s1) →
      ∃ (hsz : s1.size = s0.size + n)
        (hpref : ∀ i (hi : i < s0.size), s1[i]'(by omega) = s0[i]'hi)
        (curs : Fin (n + 1) → TwoCursor) (chs2 : Fin (n + 1) → V7Challenger),
        curs 0 = c0 ∧ curs (Fin.last n) = c1 ∧
        chs2 0 = t0 ∧ chs2 (Fin.last n) = t1 ∧
        ∀ j : Fin n,
          (s1[s0.size + j.val]'(by omega)).1 = pts[start + j.val]! ∧
          (curs j.castSucc).readFrontExt5 = some (curs j.succ, (s1[s0.size + j.val]'(by omega)).2) ∧
          chs2 j.succ = observeTaggedWith H (chs2 j.castSucc) .whirOod
            (GoldilocksExt5.pushBytes ByteArray.empty (s1[s0.size + j.val]'(by omega)).2) := by
    intro n
    induction n with
    | zero =>
      intro start c0 c1 t0 t1 s0 s1 hf
      simp only [List.range'_zero, List.forIn_nil, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      exact ⟨by simp, fun _ _ => rfl, fun _ => c0, fun _ => t0, rfl, rfl, rfl, rfl, fun j => Fin.elim0 j⟩
    | succ n ih =>
      intro start c0 c1 t0 t1 s0 s1 hf
      rw [List.range'_succ, List.forIn_cons] at hf
      rcases Option.bind_eq_some_iff.mp hf with ⟨step, hstep, htail⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c', ov⟩, hread, hstep⟩
      simp only [Option.pure_def, Option.some.injEq] at hstep
      subst hstep
      dsimp only at htail
      let t' := observeTaggedWith H t0 .whirOod (GoldilocksExt5.pushBytes ByteArray.empty ov)
      obtain ⟨hsz1, hpref1, curs1, chs1, hc0, hc1, ht0, ht1, hst⟩ :=
        ih (start + 1) c' c1 t' t1 (s0.push (pts[start]!, ov)) s1 htail
      have hsz : s1.size = s0.size + (n + 1) := by simp at hsz1; omega
      refine ⟨hsz, ?_, Fin.cons c0 curs1, Fin.cons t0 chs1, rfl, hc1, rfl, ht1, ?_⟩
      · intro i hi
        have h1 := hpref1 i (by simp; omega)
        rw [Array.getElem_push_lt hi] at h1
        exact h1
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · have hget : s1[s0.size]'(by omega) = (pts[start]!, ov) := by
            have h1 := hpref1 s0.size (by simp)
            rw [Array.getElem_push_eq] at h1
            exact h1
          simp only [Fin.val_zero, add_zero, Fin.castSucc_zero, Fin.cons_zero,
            Fin.cons_succ, hc0, ht0]
          rw [hget]
          exact ⟨rfl, hread, rfl⟩
        · have hidx : s0.size + (j'.val + 1) = (s0.push (pts[start]!, ov)).size + j'.val := by
            simp; omega
          have hget : s1[s0.size + (j'.val + 1)]'(by omega) =
              s1[(s0.push (pts[start]!, ov)).size + j'.val]'(by omega) :=
            array_getElem_congr s1 _ _ hidx
          have hst' := hst j'
          rw [show start + 1 + j'.val = start + (j'.val + 1) by omega] at hst'
          simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.val_succ, hget]
          exact hst'
  obtain ⟨hptsSz, _, chs1, h10, h1L, h1st⟩ := hL1 count 0 ch tMid (Array.mkEmpty count) pts hloop1
  obtain ⟨hsmpSz, _, curs, chs2, hc0, hcL, h20, h2L, h2st⟩ :=
    hL2 count 0 cur cFin tMid tFin (Array.mkEmpty count) smps hloop2
  simp only [Array.mkEmpty_eq, Array.size_empty, zero_add] at hptsSz hsmpSz h1st h2st
  refine ⟨hsmpSz, chs1, curs, chs2, h10, h20.trans h1L.symm, h2L, hc0, hcL, ?_, ?_⟩
  · intro j
    have hptEq : (smps[j.val]'(by omega)).1 = pts[j.val]'(by omega) := by
      rw [(h2st j).1, getElem!_pos pts j.val (by omega)]
    rw [hptEq]
    exact h1st j
  · intro j
    exact ⟨(h2st j).2.1, (h2st j).2.2⟩

/-- Exact extraction of `count` query indices from `sampleQueryIndicesWith`. -/
theorem sampleQueryIndicesWith_extract {H : WhirHashOracle} {ch ch' : V7Challenger}
    {logLeaves count : Nat} {queries : Array Nat}
    (h : Cryptix.CertiWHIR.sampleQueryIndicesWith H ch logLeaves count = some (ch', queries)) :
    logLeaves < 64 ∧ ∃ (hsz : queries.size = count)
      (chs : Fin (count + 1) → V7Challenger) (ws : Fin count → UInt64),
      chs 0 = ch ∧ chs (Fin.last count) = ch' ∧
      ∀ j : Fin count,
        chSampleU64With H (chs j.castSucc) = (chs j.succ, ws j) ∧
        queries[j.val]'(by omega) =
          (ws j &&& (if logLeaves == 0 then (0 : UInt64) else ((1 : UInt64) <<< logLeaves.toUInt64) - 1)).toNat := by
  unfold Cryptix.CertiWHIR.sampleQueryIndicesWith at h
  by_cases hge : logLeaves >= 64
  · simp [hge] at h
  · simp only [hge, ↓reduceIte] at h
    have hlt64 : logLeaves < 64 := by omega
    let mask : UInt64 := if logLeaves == 0 then 0 else ((1 : UInt64) <<< logLeaves.toUInt64) - 1
    let step : (V7Challenger × Array Nat) → Nat → (V7Challenger × Array Nat) :=
      fun s _ => let (next, w) := chSampleU64With H s.1; (next, s.2.push (w &&& mask).toNat)
    have hrun : (List.range count).foldl step (ch, Array.mkEmpty count) = (ch', queries) := by
      have h1 : some ((forIn (m := Id) [0:count] (ch, Array.mkEmpty count)
          (fun _ s => pure (ForInStep.yield (step s 0)))).run) = some (ch', queries) := h
      rw [Option.some.injEq, range_zero_forIn_eq_list,
        list_forIn_id_yield_eq_foldl (List.range count) _ (fun _ s => step s 0)] at h1
      exact h1
    have hloop : ∀ (n : Nat) (t0 t1 : V7Challenger) (q0 q1 : Array Nat),
        (List.range n).foldl step (t0, q0) = (t1, q1) →
        ∃ (hsz : q1.size = q0.size + n)
          (hpref : ∀ i (hi : i < q0.size), q1[i]'(by omega) = q0[i]'hi)
          (chs : Fin (n + 1) → V7Challenger) (ws : Fin n → UInt64),
          chs 0 = t0 ∧ chs (Fin.last n) = t1 ∧
          ∀ j : Fin n,
            chSampleU64With H (chs j.castSucc) = (chs j.succ, ws j) ∧
            q1[q0.size + j.val]'(by omega) = (ws j &&& mask).toNat := by
      intro n
      induction n with
      | zero =>
        intro t0 t1 q0 q1 hf
        simp only [List.range_zero, List.foldl_nil, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact ⟨by simp, fun _ _ => rfl, fun _ => t0, Fin.elim0, rfl, rfl, fun j => Fin.elim0 j⟩
      | succ n ih =>
        intro t0 t1 q0 q1 hf
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hf
        cases hprev : (List.range n).foldl step (t0, q0) with
        | mk tPrev qPrev =>
          rw [hprev] at hf
          obtain ⟨hsz1, hpref1, chs1, ws1, ht0, ht1, hst1⟩ := ih t0 tPrev q0 qPrev hprev
          cases hsamp : chSampleU64With H tPrev with
          | mk tNext wLast =>
            simp only [step, hsamp, Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl⟩ := hf
            have hsz : (qPrev.push (wLast &&& mask).toNat).size = q0.size + (n + 1) := by
              simp [hsz1]; omega
            refine ⟨hsz, ?_, Fin.snoc chs1 tNext, Fin.snoc ws1 wLast,
              by simpa [Fin.snoc] using ht0, by simp [Fin.snoc], ?_⟩
            · intro i hi
              rw [Array.getElem_push_lt (by omega)]
              exact hpref1 i hi
            · intro j
              refine Fin.lastCases ?_ (fun j' => ?_) j
              · constructor
                · simpa [Fin.snoc, ht1] using hsamp
                · have hpos : q0.size + n = qPrev.size := hsz1.symm
                  simp [Fin.snoc, hpos]
              · obtain ⟨ha, hb⟩ := hst1 j'
                constructor
                · have h1 : (Fin.snoc (α := fun _ => V7Challenger) chs1 tNext) j'.castSucc.castSucc =
                      chs1 j'.castSucc :=
                    Fin.snoc_castSucc (α := fun _ => V7Challenger) tNext chs1 j'.castSucc
                  have h2 : (Fin.snoc (α := fun _ => V7Challenger) chs1 tNext) j'.castSucc.succ =
                      chs1 j'.succ := by
                    rw [← Fin.castSucc_succ]
                    exact Fin.snoc_castSucc (α := fun _ => V7Challenger) tNext chs1 j'.succ
                  have h3 : (Fin.snoc (α := fun _ => UInt64) ws1 wLast) j'.castSucc = ws1 j' :=
                    Fin.snoc_castSucc (α := fun _ => UInt64) wLast ws1 j'
                  rw [h1, h2, h3]
                  exact ha
                · have hlt' : q0.size + j'.castSucc.val < qPrev.size := by
                    rw [hsz1, Fin.val_castSucc]; omega
                  rw [Array.getElem_push_lt hlt']
                  have h3 : (Fin.snoc (α := fun _ => UInt64) ws1 wLast) j'.castSucc = ws1 j' :=
                    Fin.snoc_castSucc (α := fun _ => UInt64) wLast ws1 j'
                  rw [h3]
                  exact hb
    obtain ⟨hsz, _, chs, ws, ht0, htL, hst⟩ := hloop count ch ch' (Array.mkEmpty count) queries hrun
    simp only [Array.mkEmpty_eq, Array.size_empty, zero_add] at hsz hst
    exact ⟨hlt64, hsz, chs, ws, ht0, htL, hst⟩

/-- Exact extraction of `checkRoundPowWith` when `qpow > 0`. -/
theorem checkRoundPowWith_extract {H : WhirHashOracle} {cur cur' : TwoCursor}
    {ch ch' : V7Challenger} {qpow : Nat} (hq : qpow ≠ 0)
    (h : Cryptix.CertiWHIR.checkRoundPowWith H cur ch qpow = some (cur', ch')) :
    ∃ (nonce : Goldilocks) (t1 : V7Challenger) (d : Digest64),
      cur.readFrontBase = some (cur', nonce) ∧
      powDigestWith H ch nonce = (t1, d) ∧
      checkPowDigest qpow d = true ∧
      ch' = t1.observeDigest64 d := by
  unfold Cryptix.CertiWHIR.checkRoundPowWith at h
  have hbeq : (qpow == 0) = false := beq_false_of_ne hq
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c1, nonce⟩, hread, hrest⟩
  cases hpow : powDigestWith H ch nonce with
  | mk t1 d =>
    simp only [hpow] at hrest
    by_cases hchk : checkPowDigest qpow d = true
    · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      exact ⟨nonce, t1, d, hread, hpow, hchk, rfl⟩
    · have hf : checkPowDigest qpow d = false := Bool.eq_false_iff.mpr hchk
      simp [hf] at hrest

/-- Exact extraction of accepted `prunedMmcs` opening from `readAndVerifyPrunedOpeningWith`. -/
theorem readAndVerifyPrunedOpeningWith_extract {H : WhirHashOracle} {c c' : TwoCursor}
    {root : Digest64} {logLeaves payloadBytes saltBytes : Nat}
    {queries : Array Nat} {leafDom : Blake2bDomain} {payloads : Array ByteArray}
    (h : Cryptix.CertiWHIR.readAndVerifyPrunedOpeningWith H c root logLeaves queries
        payloadBytes saltBytes leafDom = some (c', payloads)) :
    ¬ queries.isEmpty ∧
    (∀ i (hi : i < queries.size), queries[i]'hi < 2 ^ logLeaves) ∧
    payloads.size = queries.size ∧
    ∃ (openedRows : Array (Array (Array ByteArray))) (siblings : Array Digest64),
      openedRows.size = queries.size ∧
      (∀ i (_hi : i < queries.size),
        ∃ (leafBytes salt : ByteArray),
          openedRows[i]? = some #[#[leafBytes]] ∧
          leafBytes = payloads[i]! ++ salt ∧
          payloads[i]!.size = payloadBytes ∧
          salt.size = saltBytes) ∧
      (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
        #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = true := by
  unfold Cryptix.CertiWHIR.readAndVerifyPrunedOpeningWith at h
  by_cases hemp : queries.isEmpty = true
  · simp [hemp] at h
  · have hempf : queries.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hall : queries.all (· < 2 ^ logLeaves) = true
    · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hltAll : ∀ i (hi : i < queries.size), queries[i]'hi < 2 ^ logLeaves := by
        intro i hi
        exact of_decide_eq_true (Array.all_eq_true.mp hall i hi)
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur1, leafEntries, payloadEntries⟩, hleafFor, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨⟨cur2, siblings⟩, hsibFor, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨⟨openedRows, qPayloads⟩, hqFor, hver⟩
      have hleafInv : ∀ (xs : List Nat) (st0 st1 : TwoCursor × List (Nat × ByteArray) × List (Nat × ByteArray)),
          (∀ idx lf, lookupBytes st0.2.1 idx = some lf →
            ∃ pl salt, lookupBytes st0.2.2 idx = some pl ∧ lf = pl ++ salt ∧
              pl.size = payloadBytes ∧ salt.size = saltBytes) →
          forIn (m := Option) xs st0 (fun idx s => do
            let (cur, lE, pE) := s
            let (cur', salt) ←
              if saltBytes > 0 then
                do let (c', s') ← cur.readBackBytes saltBytes; some (c', s')
              else some (cur, ByteArray.empty)
            let (cur'', payload) ← cur'.readBackBytes payloadBytes
            pure (ForInStep.yield (cur'', (idx, payload ++ salt) :: lE, (idx, payload) :: pE))) = some st1 →
          ∀ idx lf, lookupBytes st1.2.1 idx = some lf →
            ∃ pl salt, lookupBytes st1.2.2 idx = some pl ∧ lf = pl ++ salt ∧
              pl.size = payloadBytes ∧ salt.size = saltBytes := by
        intro xs
        induction xs with
        | nil =>
          intro st0 st1 h0 hf
          simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hf
          subst hf; exact h0
        | cons idx tl ih =>
          intro st0 st1 h0 hf
          simp only [List.forIn_cons] at hf
          rcases st0 with ⟨cur0, lE0, pE0⟩
          have hstep : ∃ (curS : TwoCursor) (salt : ByteArray) (curP : TwoCursor) (payload : ByteArray),
              salt.size = saltBytes ∧ payload.size = payloadBytes ∧
              forIn (m := Option) tl (curP, (idx, payload ++ salt) :: lE0, (idx, payload) :: pE0)
                (fun idx s => do
                  let (cur, lE, pE) := s
                  let (cur', salt) ←
                    if saltBytes > 0 then
                      do let (c', s') ← cur.readBackBytes saltBytes; some (c', s')
                    else some (cur, ByteArray.empty)
                  let (cur'', payload) ← cur'.readBackBytes payloadBytes
                  pure (ForInStep.yield (cur'', (idx, payload ++ salt) :: lE, (idx, payload) :: pE))) = some st1 := by
            rcases Option.bind_eq_some_iff.mp hf with ⟨step, hstepM, htail⟩
            by_cases hs : saltBytes > 0
            · simp only [hs, ↓reduceIte] at hstepM
              rcases Option.bind_eq_some_iff.mp hstepM with ⟨⟨curS, salt⟩, hrbS, hstepM⟩
              simp only [opt_bind_some] at hstepM
              rcases Option.bind_eq_some_iff.mp hstepM with ⟨⟨curP, payload⟩, hrbP, hstepM⟩
              simp only [Option.pure_def, Option.some.injEq] at hstepM
              subst hstepM
              dsimp only at htail
              have hsSz : salt.size = saltBytes := by
                obtain ⟨h1, h2, _, _, _, rfl⟩ := readBackBytes_cursor_eq hrbS
                simp [ByteArray.size_extract]; omega
              have hpSz : payload.size = payloadBytes := by
                obtain ⟨h1, h2, _, _, _, rfl⟩ := readBackBytes_cursor_eq hrbP
                simp [ByteArray.size_extract]; omega
              exact ⟨curS, salt, curP, payload, hsSz, hpSz, htail⟩
            · have hs0 : saltBytes = 0 := by omega
              simp only [hs, ↓reduceIte, opt_bind_some] at hstepM
              rcases Option.bind_eq_some_iff.mp hstepM with ⟨⟨curP, payload⟩, hrbP, hstepM⟩
              simp only [Option.pure_def, Option.some.injEq] at hstepM
              subst hstepM
              dsimp only at htail
              have hpSz : payload.size = payloadBytes := by
                obtain ⟨h1, h2, _, _, _, rfl⟩ := readBackBytes_cursor_eq hrbP
                simp [ByteArray.size_extract]; omega
              exact ⟨cur0, ByteArray.empty, curP, payload, by simp [hs0], hpSz, htail⟩
          obtain ⟨_, salt, curP, payload, hsSz, hpSz, hf'⟩ := hstep
          refine ih _ st1 ?_ hf'
          intro k lf hlk
          unfold lookupBytes at hlk
          by_cases hk : (idx == k) = true
          · simp only [hk, ↓reduceIte, Option.some.injEq] at hlk
            subst hlk
            exact ⟨payload, salt, by simp [lookupBytes, hk], rfl, hpSz, hsSz⟩
          · have hkf : (idx == k) = false := Bool.eq_false_iff.mpr hk
            simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hlk
            obtain ⟨pl, s', hpl, hlfEq, hpS, hsS⟩ := h0 k lf hlk
            exact ⟨pl, s', by simp [lookupBytes, hkf, hpl], hlfEq, hpS, hsS⟩
      by_cases hvm : (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
          #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = true
      · simp only [hvm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hver
        obtain ⟨rfl, rfl⟩ := hver
        have hqInv : ∀ (qs : List Nat) (or0 or1 : Array (Array (Array ByteArray)))
            (qp0 qp1 : Array ByteArray),
            or0.size = qp0.size →
            (∀ i (hi : i < or0.size), ∃ lf salt, or0[i]? = some #[#[lf]] ∧
              lf = qp0[i]! ++ salt ∧ qp0[i]!.size = payloadBytes ∧ salt.size = saltBytes) →
            forIn (m := Option) qs (or0, qp0) (fun q s => do
              let lf ← lookupBytes leafEntries q
              let pl ← lookupBytes payloadEntries q
              pure (ForInStep.yield (s.1.push #[#[lf]], s.2.push pl))) = some (or1, qp1) →
            or1.size = or0.size + qs.length ∧ qp1.size = qp0.size + qs.length ∧
            ∀ i (hi : i < or1.size), ∃ lf salt, or1[i]? = some #[#[lf]] ∧
              lf = qp1[i]! ++ salt ∧ qp1[i]!.size = payloadBytes ∧ salt.size = saltBytes := by
          intro qs
          induction qs with
          | nil =>
            intro or0 or1 qp0 qp1 hsz0 h0 hf
            simp only [List.forIn_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl⟩ := hf
            exact ⟨by simp, by simp, h0⟩
          | cons q tl ih =>
            intro or0 or1 qp0 qp1 hsz0 h0 hf
            simp only [List.forIn_cons] at hf
            rcases Option.bind_eq_some_iff.mp hf with ⟨step, hstepM, htail⟩
            rcases Option.bind_eq_some_iff.mp hstepM with ⟨lf, hlf, hstepM⟩
            rcases Option.bind_eq_some_iff.mp hstepM with ⟨pl, hpl, hstepM⟩
            simp only [Option.pure_def, Option.some.injEq] at hstepM
            subst hstepM
            dsimp only at htail
            have hmatch := hleafInv (uniqueSortedIndices queries) (c, [], [])
              (cur1, leafEntries, payloadEntries) (fun _ _ h => by simp [lookupBytes] at h) hleafFor q lf hlf
            obtain ⟨pl', salt, hpl', hlfEq, hpSz, hsSz⟩ := hmatch
            have hplEq : pl = pl' := Option.some.inj (hpl.symm.trans hpl')
            subst hplEq
            obtain ⟨hs1, hs2, hall1⟩ := ih (or0.push #[#[lf]]) or1 (qp0.push pl) qp1
              (by simp [hsz0]) (fun i hi => by
                by_cases hlt : i < or0.size
                · obtain ⟨lf', s', hor', heq', hp', hs'⟩ := h0 i hlt
                  have hget : (qp0.push pl)[i]! = qp0[i]! := by
                    rw [getElem!_pos (qp0.push pl) i (by simp; omega),
                      Array.getElem_push_lt (by omega), ← getElem!_pos qp0 i (by omega)]
                  have horPush : (or0.push #[#[lf]])[i]? = some #[#[lf']] := by
                    rw [Array.getElem?_push_lt hlt]
                    rw [Array.getElem?_eq_getElem hlt] at hor'
                    exact hor'
                  exact ⟨lf', s', horPush, by rw [hget]; exact heq', by rw [hget]; exact hp', hs'⟩
                · have hiEq : i = or0.size := by simp at hi; omega
                  subst hiEq
                  have hget : (qp0.push pl)[or0.size]! = pl := by
                    rw [getElem!_pos (qp0.push pl) or0.size (by simp; omega)]
                    have hidx : (qp0.push pl)[or0.size]'(by simp; omega) =
                        (qp0.push pl)[qp0.size]'(by simp) := by congr 1
                    rw [hidx, Array.getElem_push_eq]
                  exact ⟨lf, salt, by simp, by rw [hget]; exact hlfEq,
                    by rw [hget]; exact hpSz, hsSz⟩) htail
            exact ⟨by simp [hs1]; omega, by simp [hs2]; omega, hall1⟩
        rw [← Array.forIn_toList] at hqFor
        obtain ⟨horSz, hqpSz, hrowProps⟩ := hqInv queries.toList
          (Array.mkEmpty queries.size) openedRows (Array.mkEmpty queries.size) qPayloads
          (by simp) (fun i hi => by simp at hi) hqFor
        simp only [Array.mkEmpty_eq, Array.size_empty, zero_add, Array.length_toList] at horSz hqpSz
        exact ⟨by simp [hempf], hltAll, hqpSz, openedRows, siblings, horSz,
          fun i hi => hrowProps i (by omega), hvm⟩
      · have hvmf := Bool.eq_false_iff.mpr hvm
        simp [hvmf] at hver
    · have hallf := Bool.eq_false_iff.mpr hall
      simp [hallf] at h

/-- **Tightened Transparent Multi-Column Acceptance Guard (`verifyTransparentMultiWith_guards_full`):**
In addition to header framing, `p.mode = .transparent`, `p.shapeValid = true`, and exact
`evalPoint`/`targets` lengths, ALSO returns the exact `batchedTarget` and `claim0` equalities
in `Fp5Model` directly from `verifyTransparentMultiWith H = true`! -/
theorem verifyTransparentMultiWith_guards_full {H : WhirHashOracle} {p : WhirParams}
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
      GoldilocksExt5.toModel claim0 =
        (∑ c : Fin targets.size,
          GoldilocksExt5.toModel targets[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        (∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2) ∧
      Cryptix.CertiWHIR.verifyWhirCoreWith H p cur2 ch4 evalPoint claim0 root0 batchGamma baseOods
        combRand none = true := by
  unfold Cryptix.CertiWHIR.verifyTransparentMultiWith at hacc
  rw [Option.isSome_iff_exists] at hacc
  obtain ⟨_, hrun⟩ := hacc
  by_cases hg : (p.mode != .transparent || !p.shapeValid ||
      evalPoint.size != p.logNumRows || targets.size != p.numCols) = true
  · simp [hg] at hrun
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hrun
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
      Decidable.not_not] at hg
    obtain ⟨⟨⟨hmode, hshape⟩, heval⟩, htarg⟩ := hg
    rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨mode, cur0⟩, hinit, hrun⟩
    by_cases hmt : (mode != .transparent) = true
    · simp [hmt] at hrun
    · have hmtf := Bool.eq_false_iff.mpr hmt
      have hmeq : mode = .transparent := bne_eq_false_iff_eq.mp hmtf
      subst hmeq
      simp only [hmtf, Bool.false_eq_true, ↓reduceIte] at hrun
      have hhdr := (twoCursor_init_transparent_iff proof cur0).mp hinit
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur1, root0⟩, hroot0, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch2, batchGamma⟩, hgamma, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨batchedTarget, hbt, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur2, ch3, baseOods⟩, hoods, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch4, combRand⟩, hcomb, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨claim0, hcl0, hrun⟩
      rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hbt
      rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hcl0
      have hbtEq : GoldilocksExt5.toModel batchedTarget =
          ∑ c : Fin targets.size,
            GoldilocksExt5.toModel targets[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val := by
        rw [← hbt]
        exact batchedTarget_fold_refines batchGamma targets
      have hcl0Eq : GoldilocksExt5.toModel claim0 =
          GoldilocksExt5.toModel batchedTarget +
            ∑ i : Fin baseOods.size,
              (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
                GoldilocksExt5.toModel baseOods[i.val].2 := by
        rw [← hcl0]
        exact claim0_fold_refines batchedTarget combRand baseOods
      refine ⟨hmode, Bool.eq_true_of_not_eq_false hshape, heval, htarg, hhdr.1, hhdr.2.1,
        hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, cur0, cur1, cur2, ch2, ch3, ch4, claim0,
        root0, batchGamma, baseOods, combRand, hhdr.2.2.2.2.2, hroot0, hgamma, hoods, hcomb,
        by rw [hcl0Eq, hbtEq], ?_⟩
      by_contra hcore
      have hcf := Bool.eq_false_iff.mpr hcore
      simp [hcf] at hrun

/-- **Tightened ZK Multi-Column Acceptance Guard (`verifyZkMultiWith_guards_full`):**
Derives `P0-1.1` strict FS order (`maskTarget` observed before `zookRho` and `batchGamma`),
`P0-1.2` MSB blinding (`p.zkExtParams`, `evalPoint.push 0`), AND exact `claim0` equality
directly from `verifyZkMultiWith H = true`! -/
theorem verifyZkMultiWith_guards_full {H : WhirHashOracle} {p : WhirParams}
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
      GoldilocksExt5.toModel claim0 =
        ((∑ c : Fin targets.size,
          GoldilocksExt5.toModel targets[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
          GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho) +
        (∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2) ∧
      Cryptix.CertiWHIR.verifyWhirCoreWith H p.zkExtParams cur3 ch6
        (evalPoint.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
        (some zookRho) = true := by
  unfold Cryptix.CertiWHIR.verifyZkMultiWith at hacc
  rw [Option.isSome_iff_exists] at hacc
  obtain ⟨_, hrun⟩ := hacc
  by_cases hg : (p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      evalPoint.size != p.logNumRows || targets.size != p.numCols) = true
  · simp [hg] at hrun
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hrun
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
      Decidable.not_not] at hg
    obtain ⟨⟨⟨⟨hmode, hsalt⟩, hshape⟩, heval⟩, htarg⟩ := hg
    rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨mode, cur0⟩, hinit, hrun⟩
    by_cases hmz : (mode != .zk) = true
    · simp [hmz] at hrun
    · have hmzf := Bool.eq_false_iff.mpr hmz
      have hmeq : mode = .zk := bne_eq_false_iff_eq.mp hmzf
      subst hmeq
      simp only [hmzf, Bool.false_eq_true, ↓reduceIte] at hrun
      have hhdr := (twoCursor_init_zk_iff proof cur0).mp hinit
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur1, root0⟩, hroot0, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur2, maskTarget⟩, hmask, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch3, zookRho⟩, hrho, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch4, batchGamma⟩, hgamma, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨batchedTarget, hbt, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur3, ch5, baseOods⟩, hoods, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch6, combRand⟩, hcomb, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨claim0, hcl0, hrun⟩
      rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hbt
      rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hcl0
      have hbtEq : GoldilocksExt5.toModel batchedTarget =
          ∑ c : Fin targets.size,
            GoldilocksExt5.toModel targets[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val := by
        rw [← hbt]
        exact batchedTarget_fold_refines batchGamma targets
      have hcl0Eq : GoldilocksExt5.toModel claim0 =
          GoldilocksExt5.toModel (batchedTarget.add (zookRho.mul maskTarget)) +
            ∑ i : Fin baseOods.size,
              (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
                GoldilocksExt5.toModel baseOods[i.val].2 := by
        rw [← hcl0]
        exact claim0_fold_refines (batchedTarget.add (zookRho.mul maskTarget)) combRand baseOods
      have hblEq : GoldilocksExt5.toModel (batchedTarget.add (zookRho.mul maskTarget)) =
          (∑ c : Fin targets.size,
            GoldilocksExt5.toModel targets[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
          GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho := by
        change GoldilocksExt5.toModel (batchedTarget + zookRho * maskTarget) = _
        rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, hbtEq, mul_comm]
      refine ⟨hmode, hsalt, Bool.eq_true_of_not_eq_false hshape, heval, htarg, hhdr.1, hhdr.2.1,
        hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6,
        claim0, root0, maskTarget, zookRho, batchGamma, baseOods, combRand,
        hhdr.2.2.2.2.2, hroot0, hmask, hrho, hgamma, hoods, hcomb,
        by rw [hcl0Eq, hblEq], ?_⟩
      by_contra hcore
      have hcf := Bool.eq_false_iff.mpr hcore
      simp [hcf] at hrun

/-- Number of Round-0 base-field columns committed in `root0` (`numCols + 5` in ZK mode,
`numCols` in transparent mode). -/
def whirRound0Cols (numCols : Nat) (zookRhoOpt : Option GoldilocksExt5) : Nat :=
  match zookRhoOpt with | some _ => numCols + 5 | none => numCols

/-- Combined Round-0 leaf values in `GoldilocksExt5` (`baseComb + zookRho * mask` in ZK mode,
`baseComb` in transparent mode). -/
def whirRound0CombinedVals (p : WhirParams) (cols : Array (Array Goldilocks))
    (baseComb : Array GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5) : Array GoldilocksExt5 :=
  match zookRhoOpt with
  | some zookRho =>
    (List.range (2 ^ p.foldingFactor)).foldl (fun (out : Array GoldilocksExt5) u =>
      let maskVal : GoldilocksExt5 :=
        ⟨(cols[p.numCols]!)[u]!, (cols[p.numCols + 1]!)[u]!, (cols[p.numCols + 2]!)[u]!,
         (cols[p.numCols + 3]!)[u]!, (cols[p.numCols + 4]!)[u]!⟩
      out.push (baseComb[u]!.add (zookRho.mul maskVal))) (Array.mkEmpty (2 ^ p.foldingFactor))
  | none => baseComb

/-- Exact Round-0 extraction from `verifyWhirCoreWith = true` when `2 ≤ p.numRounds`:
extracts Round-0 sumcheck rounds, `nextRoot` (`root1`), `nextOod` (`oods1`), Round-0 PoW,
query indices, accepted pruned Merkle opening, folded coset queries, `shiftRand0`, and the
exact `claimAfter0` entering Round 1! -/
theorem verifyWhirCoreWith_round0_extract {H : WhirHashOracle} {p : WhirParams}
    {curInit : TwoCursor} {chInit : V7Challenger} {evalPoint : Array GoldilocksExt5}
    {claimInit : GoldilocksExt5} {root0 : Digest64} {batchGamma : GoldilocksExt5}
    {baseOodSamples : Array (GoldilocksExt5 × GoldilocksExt5)} {combRand : GoldilocksExt5}
    {zookRhoOpt : Option GoldilocksExt5}
    (hrounds : 2 ≤ p.numRounds) {q0Count : Nat} (hq0 : p.queries[0]? = some q0Count)
    (hacc : Cryptix.CertiWHIR.verifyWhirCoreWith H p curInit chInit evalPoint claimInit root0
      batchGamma baseOodSamples combRand zookRhoOpt = true) :
    ∃ (c1 c2 c3 c4 c5 : TwoCursor) (t1 t3 t4 t5 t6 : V7Challenger)
      (claim1 claimAfter0 : GoldilocksExt5) (roundAlphas : Array GoldilocksExt5)
      (root1 : Digest64) (oods1 : Array (GoldilocksExt5 × GoldilocksExt5))
      (queries0 : Array Nat) (payloads0 : Array ByteArray)
      (foldedQueries0 : Array (GoldilocksExt5 × GoldilocksExt5)) (shiftRand0 : GoldilocksExt5),
      runSumcheckRoundsWith H curInit chInit claimInit p.foldingFactor =
        some (c1, t1, claim1, roundAlphas) ∧
      c1.readFrontDigest64 = some (c2, root1) ∧
      readOodSamplesWith H c2 (t1.observeDigest64 root1) p.oodSamples = some (c3, t3, oods1) ∧
      checkRoundPowWith H c3 t3 p.queryPowBits = some (c4, t4) ∧
      sampleQueryIndicesWith H t4 (p.roundLeaves 0) q0Count = some (t5, queries0) ∧
      readAndVerifyPrunedOpeningWith H c4 root0 (p.roundLeaves 0) queries0
        (whirRound0Cols p.numCols zookRhoOpt * (2 ^ p.foldingFactor) * 8) p.zkSaltBytes
        p.mode.leafDomain = some (c5, payloads0) ∧
      ∃ (hfqSz : foldedQueries0.size = queries0.size),
      (∀ i (hi : i < queries0.size),
        ∃ (cols : Array (Array Goldilocks)) (baseComb : Array GoldilocksExt5)
          (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
          let r0Cols := whirRound0Cols p.numCols zookRhoOpt
          let leafLen := 2 ^ p.foldingFactor
          decodeBaseColsLeaf payloads0[i]! r0Cols leafLen = some cols ∧
          combineBaseColsLeaf (cols.extract 0 p.numCols) batchGamma leafLen = some baseComb ∧
          cosetLeafPoint (p.roundDomain 0) (p.roundLeaves 0) queries0[i]! = some xLeaf ∧
          foldCosetLeaf (whirRound0CombinedVals p cols baseComb zookRhoOpt) xLeaf roundAlphas =
            some (foldedVal, foldedPtBase) ∧
          foldedQueries0[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal)) ∧
      sampleChallengeExt5With H t5 = some (t6, shiftRand0) ∧
      GoldilocksExt5.toModel claimAfter0 =
        GoldilocksExt5.toModel claim1 +
        (∑ i : Fin oods1.size,
          (GoldilocksExt5.toModel shiftRand0) ^ (1 + i.val) *
            GoldilocksExt5.toModel oods1[i.val].2) +
        (∑ j : Fin foldedQueries0.size,
          (GoldilocksExt5.toModel shiftRand0) ^ (1 + oods1.size + j.val) *
            GoldilocksExt5.toModel foldedQueries0[j.val].2) := by
  unfold Cryptix.CertiWHIR.verifyWhirCoreWith at hacc
  rw [Option.isSome_iff_exists] at hacc
  obtain ⟨_, hrun⟩ := hacc
  rcases Option.bind_eq_some_iff.mp hrun with ⟨stateAfterRounds, hforRounds, _⟩
  rw [range_zero_forIn_eq_list, List.range_eq_range'] at hforRounds
  have hnr : p.numRounds = (p.numRounds - 1) + 1 := by omega
  conv at hforRounds => lhs; arg 1; arg 2; rw [hnr]
  rw [List.range'_succ, List.forIn_cons] at hforRounds
  rcases Option.bind_eq_some_iff.mp hforRounds with ⟨step0, hround0, _⟩
  have hnotFin : (0 + 1 == p.numRounds) = false := beq_false_of_ne (by omega)
  simp only [hq0, opt_bind_some, hnotFin, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true] at hround0
  rcases Option.bind_eq_some_iff.mp hround0 with ⟨⟨c1, t1, claim1, roundAlphas⟩, hsc, hround0⟩
  rcases Option.bind_eq_some_iff.mp hround0 with ⟨⟨c2, root1⟩, hr1, hround0⟩
  rcases Option.bind_eq_some_iff.mp hround0 with ⟨⟨c3, t3, oods1⟩, hoods1, hround0⟩
  rcases Option.bind_eq_some_iff.mp hround0 with ⟨⟨c4, t4⟩, hpow, hround0⟩
  rcases Option.bind_eq_some_iff.mp hround0 with ⟨⟨t5, queries0⟩, hqs, hround0⟩
  rcases Option.bind_eq_some_iff.mp hround0 with ⟨⟨c5, payloads0⟩, hopen, hround0⟩
  rcases Option.bind_eq_some_iff.mp hround0 with ⟨foldedQueries0, hfoldLoop, hround0⟩
  rcases Option.bind_eq_some_iff.mp hround0 with ⟨⟨t6, shiftRand0⟩, hshift, hround0⟩
  rcases Option.bind_eq_some_iff.mp hround0 with ⟨⟨claimMid, gluedMid⟩, hgl1, hround0⟩
  rcases Option.bind_eq_some_iff.mp hround0 with ⟨⟨claimAfter0, gluedAfter0⟩, hgl2, _⟩
  -- Unpack `hfoldLoop` via `option_forIn_range_inv` (zero `whnf` blowup!)
  have hfoldProps : ∃ (hfqSz : foldedQueries0.size = queries0.size),
      ∀ i (hi : i < queries0.size),
        ∃ (cols : Array (Array Goldilocks)) (baseComb : Array GoldilocksExt5)
          (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
          decodeBaseColsLeaf payloads0[i]! (whirRound0Cols p.numCols zookRhoOpt) (2 ^ p.foldingFactor) = some cols ∧
          combineBaseColsLeaf (cols.extract 0 p.numCols) batchGamma (2 ^ p.foldingFactor) = some baseComb ∧
          cosetLeafPoint (p.roundDomain 0) (p.roundLeaves 0) queries0[i]! = some xLeaf ∧
          foldCosetLeaf (whirRound0CombinedVals p cols baseComb zookRhoOpt) xLeaf roundAlphas =
            some (foldedVal, foldedPtBase) ∧
          foldedQueries0[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal) := by
    let P : (k : Nat) → k ≤ queries0.size → Array (GoldilocksExt5 × GoldilocksExt5) → Prop :=
      fun k _ acc =>
        ∃ hsz : acc.size = k,
          ∀ i (hi : i < k),
            ∃ (cols : Array (Array Goldilocks)) (baseComb : Array GoldilocksExt5)
              (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
              decodeBaseColsLeaf payloads0[i]! (whirRound0Cols p.numCols zookRhoOpt) (2 ^ p.foldingFactor) = some cols ∧
              combineBaseColsLeaf (cols.extract 0 p.numCols) batchGamma (2 ^ p.foldingFactor) = some baseComb ∧
              cosetLeafPoint (p.roundDomain 0) (p.roundLeaves 0) queries0[i]! = some xLeaf ∧
              foldCosetLeaf (whirRound0CombinedVals p cols baseComb zookRhoOpt) xLeaf roundAlphas =
                some (foldedVal, foldedPtBase) ∧
              acc[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal)
    refine option_forIn_range_inv queries0.size _ (Array.mkEmpty queries0.size) foldedQueries0 P
      ⟨by simp, fun _ hi => by omega⟩ ?_ hfoldLoop
    intro i hi acc s ⟨hsz, hall⟩ hstep
    rcases Option.bind_eq_some_iff.mp hstep with ⟨cols, hdec, hstep⟩
    rcases Option.bind_eq_some_iff.mp hstep with ⟨baseComb, hbc, hstep⟩
    have hstep' : (do
        let xLeaf ← cosetLeafPoint (p.roundDomain 0) (p.roundLeaves 0) queries0[i]!
        let (foldedVal, foldedPtBase) ←
          foldCosetLeaf (whirRound0CombinedVals p cols baseComb zookRhoOpt) xLeaf roundAlphas
        pure (ForInStep.yield (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal)))) = some s := by
      cases zookRhoOpt with
      | none =>
        exact hstep
      | some zookRho =>
        rcases Option.bind_eq_some_iff.mp hstep with ⟨out, hout, hstep⟩
        rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hout
        rw [← hout] at hstep
        exact hstep
    rcases Option.bind_eq_some_iff.mp hstep' with ⟨xLeaf, hxLeaf, hstep'⟩
    rcases Option.bind_eq_some_iff.mp hstep' with ⟨⟨foldedVal, foldedPtBase⟩, hfold, hstep'⟩
    simp only [Option.pure_def, Option.some.injEq] at hstep'
    refine ⟨acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal), hstep'.symm, ?_⟩
    refine ⟨by simp [hsz], ?_⟩
    intro j hj
    by_cases hlt : j < i
    · obtain ⟨c, bc, xl, fp, fv, h1, h2, h3, h4, h5⟩ := hall j hlt
      refine ⟨c, bc, xl, fp, fv, h1, h2, h3, h4, ?_⟩
      rw [Array.getElem_push_lt (by omega)]
      exact h5
    · have hji : j = i := by omega
      subst hji
      refine ⟨cols, baseComb, xLeaf, foldedPtBase, foldedVal, hdec, hbc, hxLeaf, hfold, ?_⟩
      have hidx : (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal))[j]'(by simp [hsz]) =
          (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal))[acc.size]'(by simp) :=
        array_getElem_congr _ _ _ hsz.symm
      rw [hidx, Array.getElem_push_eq]
  obtain ⟨hfqSz, hfqProps⟩ := hfoldProps
  -- Unpack `claimMid` and `claimAfter0` via `option_forIn_range_inv`
  let shiftPows := powersExt5 shiftRand0 (oods1.size + foldedQueries0.size + 1)
  have hsp := powersExt5_refines shiftRand0 (oods1.size + foldedQueries0.size + 1)
  have hclMid : GoldilocksExt5.toModel claimMid =
      GoldilocksExt5.toModel claim1 +
        ∑ i : Fin oods1.size,
          (GoldilocksExt5.toModel shiftRand0) ^ (1 + i.val) *
            GoldilocksExt5.toModel oods1[i.val].2 := by
    refine option_forIn_range_inv oods1.size _ (claim1, (#[] : Array GluedClaim)) (claimMid, gluedMid)
      (fun k hk s => GoldilocksExt5.toModel s.1 =
        GoldilocksExt5.toModel claim1 +
          ∑ i : Fin k,
            (GoldilocksExt5.toModel shiftRand0) ^ (1 + i.val) *
              GoldilocksExt5.toModel (oods1[i.val]'(by omega)).2)
      (by simp) ?_ hgl1
    intro i hi s step hPs hstep
    simp only [Option.pure_def, Option.some.injEq] at hstep
    refine ⟨_, hstep.symm, ?_⟩
    change GoldilocksExt5.toModel (s.1 + shiftPows[1 + i]! * oods1[i]!.2) = _
    have hltp : 1 + i < shiftPows.size := by rw [hsp.1]; omega
    rw [GoldilocksExt5.toModel_add, hPs, GoldilocksExt5.toModel_mul,
      getElem!_pos shiftPows (1 + i) hltp, getElem!_pos oods1 i hi,
      hsp.2 (1 + i) hltp, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_assoc]
  have hclAfter : GoldilocksExt5.toModel claimAfter0 =
      GoldilocksExt5.toModel claimMid +
        ∑ j : Fin foldedQueries0.size,
          (GoldilocksExt5.toModel shiftRand0) ^ (1 + oods1.size + j.val) *
            GoldilocksExt5.toModel foldedQueries0[j.val].2 := by
    refine option_forIn_range_inv foldedQueries0.size _ (claimMid, gluedMid) (claimAfter0, gluedAfter0)
      (fun k hk s => GoldilocksExt5.toModel s.1 =
        GoldilocksExt5.toModel claimMid +
          ∑ j : Fin k,
            (GoldilocksExt5.toModel shiftRand0) ^ (1 + oods1.size + j.val) *
              GoldilocksExt5.toModel (foldedQueries0[j.val]'(by omega)).2)
      (by simp) ?_ hgl2
    intro j hj s step hPs hstep
    simp only [Option.pure_def, Option.some.injEq] at hstep
    refine ⟨_, hstep.symm, ?_⟩
    change GoldilocksExt5.toModel (s.1 + shiftPows[1 + oods1.size + j]! * foldedQueries0[j]!.2) = _
    have hltp : 1 + oods1.size + j < shiftPows.size := by rw [hsp.1]; omega
    rw [GoldilocksExt5.toModel_add, hPs, GoldilocksExt5.toModel_mul,
      getElem!_pos shiftPows (1 + oods1.size + j) hltp, getElem!_pos foldedQueries0 j hj,
      hsp.2 (1 + oods1.size + j) hltp, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_assoc]
  exact ⟨c1, c2, c3, c4, c5, t1, t3, t4, t5, t6, claim1, claimAfter0, roundAlphas, root1, oods1,
    queries0, payloads0, foldedQueries0, shiftRand0, hsc, hr1, hoods1, hpow, hqs, hopen,
    hfqSz, hfqProps, hshift, by rw [hclAfter, hclMid]⟩

theorem goldilocksExt5_toModel_embed (a : Goldilocks) :
    GoldilocksExt5.toModel (GoldilocksExt5.embed a) = Fp5Model.embedHom (Goldilocks.toZMod a) :=
  goldilocksExt5_fieldModel.embed a

theorem goldilocks_toZMod_mul_eq (a b : Goldilocks) :
    Goldilocks.toZMod (a.mul b) = Goldilocks.toZMod a * Goldilocks.toZMod b :=
  Goldilocks.toZMod_mul a b

theorem goldilocks_toZMod_inv_eq (a : Goldilocks) :
    Goldilocks.toZMod a.inv = (Goldilocks.toZMod a)⁻¹ :=
  Goldilocks.toZMod_inv a

/-- Exact model value of `invTwoExt5`: `(2 : Fp5Model)⁻¹`. -/
theorem invTwoExt5_refines : GoldilocksExt5.toModel invTwoExt5 = (2 : Fp5Model)⁻¹ := by
  unfold invTwoExt5 invTwoBase
  rw [goldilocksExt5_toModel_embed, goldilocks_toZMod_inv_eq]
  have h2 : Goldilocks.toZMod (Goldilocks.ofNat 2) = (2 : GoldilocksField) := by
    unfold Goldilocks.ofNat
    rw [Goldilocks.toZMod_ofUInt64]
    rfl
  rw [h2, map_inv₀, map_ofNat]

/-- Injectivity of `GoldilocksExt5.toModel`. -/
theorem goldilocksExt5_toModel_injective : Function.Injective GoldilocksExt5.toModel := fun a b h => by
  have hb := (GoldilocksExt5.beq_iff_toModel a b).mpr h
  exact eq_of_beq hb

/-- Injectivity of `Goldilocks.toZMod`. -/
theorem goldilocks_toZMod_injective : Function.Injective Goldilocks.toZMod := fun a b h => by
  have hb := (Goldilocks.beq_iff_toZMod a b).mpr h
  exact eq_of_beq hb

/-- Single-element odd-char coset fold formula at `(v0, v1, p, α)`. -/
def cosetFoldElem (α v0 v1 : GoldilocksExt5) (p : Goldilocks) : GoldilocksExt5 :=
  let oneMinusAlpha := GoldilocksExt5.one.sub α
  let f0 := (v0.add v1).mul invTwoExt5
  let f1 := ((v0.sub v1).mul invTwoExt5).mul (GoldilocksExt5.embed p.inv)
  (oneMinusAlpha.mul f0).add (α.mul f1)

theorem cosetFoldElem_refines (α v0 v1 : GoldilocksExt5) (p : Goldilocks) :
    GoldilocksExt5.toModel (cosetFoldElem α v0 v1 p) =
      (1 - GoldilocksExt5.toModel α) *
          ((GoldilocksExt5.toModel v0 + GoldilocksExt5.toModel v1) * (2 : Fp5Model)⁻¹) +
        GoldilocksExt5.toModel α *
          (((GoldilocksExt5.toModel v0 - GoldilocksExt5.toModel v1) * (2 : Fp5Model)⁻¹) *
            (Fp5Model.embedHom (Goldilocks.toZMod p))⁻¹) := by
  unfold cosetFoldElem
  change GoldilocksExt5.toModel
    (((1 - α) * ((v0 + v1) * invTwoExt5)) +
      (α * (((v0 - v1) * invTwoExt5) * GoldilocksExt5.embed p.inv))) = _
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_mul,
    GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_one, GoldilocksExt5.toModel_mul,
    GoldilocksExt5.toModel_add, invTwoExt5_refines, GoldilocksExt5.toModel_mul,
    GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub, invTwoExt5_refines,
    goldilocksExt5_toModel_embed, goldilocks_toZMod_inv_eq, map_inv₀]

theorem cosetFoldElem_const_zero (v : GoldilocksExt5) (p : Goldilocks) :
    cosetFoldElem GoldilocksExt5.zero v v p = v := by
  apply goldilocksExt5_toModel_injective
  rw [cosetFoldElem_refines, show GoldilocksExt5.toModel GoldilocksExt5.zero = 0 from GoldilocksExt5.toModel_zero]
  have h2 : (2 : Fp5Model) ≠ 0 := Fp5Model.two_ne_zero
  field_simp [h2]
  ring

private theorem id_bind_eq {α β : Type} (a : Id α) (f : α → Id β) : (a >>= f) = f a := rfl
private theorem id_pure_eq {α : Type} (a : α) : (pure a : Id α) = a := rfl
private theorem id_run_eq {α : Type} (a : Id α) : Id.run a = a := rfl

private theorem array_push_1 {α : Type*} (a : α) :
    (#[] : Array α).push a = #[a] := rfl
private theorem array_push_2 {α : Type*} (a b : α) :
    ((#[] : Array α).push a).push b = #[a, b] := rfl
private theorem array_push_4 {α : Type*} (a b c d : α) :
    ((((#[] : Array α).push a).push b).push c).push d = #[a, b, c, d] := rfl
private theorem cosetFoldElem_def_eq (α v0 v1 : GoldilocksExt5) (p : Goldilocks) :
    ((GoldilocksExt5.one.sub α).mul ((v0.add v1).mul invTwoExt5)).add
      (α.mul (((v0.sub v1).mul invTwoExt5).mul (GoldilocksExt5.embed p.inv))) =
    cosetFoldElem α v0 v1 p := rfl

/-- Exact 1-pair characterization of `cosetFoldStep`. -/
theorem cosetFoldStep_eq_some_1 {vals : Array GoldilocksExt5} {pts : Array Goldilocks}
    {α : GoldilocksExt5} (hvals : vals.size = 2) (hpts : pts.size = 2)
    {ov : Array GoldilocksExt5} {op : Array Goldilocks} :
    cosetFoldStep vals pts α = some (ov, op) ↔
      pts[0]! ≠ Goldilocks.zero ∧
      ov = #[cosetFoldElem α vals[0]! vals[1]! pts[0]!] ∧
      op = #[pts[0]!.mul pts[0]!] := by
  unfold cosetFoldStep
  simp only [hvals, hpts, show (2 == 0 || 2 % 2 != 0 || 2 != 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, show 2 / 2 = 1 from rfl, range_zero_forIn_eq_list,
    show List.range 1 = [0] from rfl]
  by_cases h0 : pts[0]! = Goldilocks.zero
  · have hb0 : (pts[0]! == Goldilocks.zero) = true := beq_iff_eq.mpr h0
    simp only [List.forIn_cons, List.forIn_nil, id_bind_eq, id_pure_eq, id_run_eq,
      Nat.mul_zero, hb0, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨hne, _, _⟩; exact absurd h0 hne
  · have hb0 : (pts[0]! == Goldilocks.zero) = false := beq_false_of_ne h0
    simp only [List.forIn_cons, List.forIn_nil, id_bind_eq, id_pure_eq, id_run_eq,
      Nat.mul_zero, Nat.zero_add, hb0, Bool.false_eq_true, ↓reduceIte, Array.mkEmpty_eq,
      cosetFoldElem_def_eq, array_push_1, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h0, h1.symm, h2.symm⟩, fun ⟨_, h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

/-- Exact 2-pair characterization of `cosetFoldStep`. -/
theorem cosetFoldStep_eq_some_2 {vals : Array GoldilocksExt5} {pts : Array Goldilocks}
    {α : GoldilocksExt5} (hvals : vals.size = 4) (hpts : pts.size = 4)
    {ov : Array GoldilocksExt5} {op : Array Goldilocks} :
    cosetFoldStep vals pts α = some (ov, op) ↔
      pts[0]! ≠ Goldilocks.zero ∧ pts[2]! ≠ Goldilocks.zero ∧
      ov = #[cosetFoldElem α vals[0]! vals[1]! pts[0]!,
             cosetFoldElem α vals[2]! vals[3]! pts[2]!] ∧
      op = #[pts[0]!.mul pts[0]!, pts[2]!.mul pts[2]!] := by
  unfold cosetFoldStep
  simp only [hvals, hpts, show (4 == 0 || 4 % 2 != 0 || 4 != 4) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, show 4 / 2 = 2 from rfl, range_zero_forIn_eq_list,
    show List.range 2 = [0, 1] from rfl]
  by_cases h0 : pts[0]! = Goldilocks.zero
  · have hb0 : (pts[0]! == Goldilocks.zero) = true := beq_iff_eq.mpr h0
    simp only [List.forIn_cons, List.forIn_nil, id_bind_eq, id_pure_eq, id_run_eq,
      Nat.mul_zero, hb0, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨hne, _, _, _⟩; exact absurd h0 hne
  · have hb0 : (pts[0]! == Goldilocks.zero) = false := beq_false_of_ne h0
    by_cases h1 : pts[2]! = Goldilocks.zero
    · have hb1 : (pts[2]! == Goldilocks.zero) = true := beq_iff_eq.mpr h1
      simp only [List.forIn_cons, List.forIn_nil, id_bind_eq, id_pure_eq, id_run_eq,
        Nat.mul_zero, Nat.mul_one, hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨_, hne, _, _⟩; exact absurd h1 hne
    · have hb1 : (pts[2]! == Goldilocks.zero) = false := beq_false_of_ne h1
      simp only [List.forIn_cons, List.forIn_nil, id_bind_eq, id_pure_eq, id_run_eq,
        Nat.mul_zero, Nat.mul_one, Nat.zero_add, show 2 + 1 = 3 from rfl,
        hb0, hb1, Bool.false_eq_true, ↓reduceIte, Array.mkEmpty_eq,
        cosetFoldElem_def_eq, array_push_2, Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨ha, hb⟩ => ⟨h0, h1, ha.symm, hb.symm⟩, fun ⟨_, _, ha, hb⟩ => ⟨ha.symm, hb.symm⟩⟩

/-- Exact 4-pair characterization of `cosetFoldStep`. -/
theorem cosetFoldStep_eq_some_4 {vals : Array GoldilocksExt5} {pts : Array Goldilocks}
    {α : GoldilocksExt5} (hvals : vals.size = 8) (hpts : pts.size = 8)
    {ov : Array GoldilocksExt5} {op : Array Goldilocks} :
    cosetFoldStep vals pts α = some (ov, op) ↔
      pts[0]! ≠ Goldilocks.zero ∧ pts[2]! ≠ Goldilocks.zero ∧
      pts[4]! ≠ Goldilocks.zero ∧ pts[6]! ≠ Goldilocks.zero ∧
      ov = #[cosetFoldElem α vals[0]! vals[1]! pts[0]!,
             cosetFoldElem α vals[2]! vals[3]! pts[2]!,
             cosetFoldElem α vals[4]! vals[5]! pts[4]!,
             cosetFoldElem α vals[6]! vals[7]! pts[6]!] ∧
      op = #[pts[0]!.mul pts[0]!, pts[2]!.mul pts[2]!,
             pts[4]!.mul pts[4]!, pts[6]!.mul pts[6]!] := by
  unfold cosetFoldStep
  simp only [hvals, hpts, show (8 == 0 || 8 % 2 != 0 || 8 != 8) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, show 8 / 2 = 4 from rfl, range_zero_forIn_eq_list,
    show List.range 4 = [0, 1, 2, 3] from rfl]
  by_cases h0 : pts[0]! = Goldilocks.zero
  · have hb0 : (pts[0]! == Goldilocks.zero) = true := beq_iff_eq.mpr h0
    simp only [List.forIn_cons, List.forIn_nil, id_bind_eq, id_pure_eq, id_run_eq,
      Nat.mul_zero, hb0, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨hne, _, _, _, _, _⟩; exact absurd h0 hne
  · have hb0 : (pts[0]! == Goldilocks.zero) = false := beq_false_of_ne h0
    by_cases h1 : pts[2]! = Goldilocks.zero
    · have hb1 : (pts[2]! == Goldilocks.zero) = true := beq_iff_eq.mpr h1
      simp only [List.forIn_cons, List.forIn_nil, id_bind_eq, id_pure_eq, id_run_eq,
        Nat.mul_zero, Nat.mul_one, hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨_, hne, _, _, _, _⟩; exact absurd h1 hne
    · have hb1 : (pts[2]! == Goldilocks.zero) = false := beq_false_of_ne h1
      by_cases h2 : pts[4]! = Goldilocks.zero
      · have hb2 : (pts[4]! == Goldilocks.zero) = true := beq_iff_eq.mpr h2
        simp only [List.forIn_cons, List.forIn_nil, id_bind_eq, id_pure_eq, id_run_eq,
          Nat.mul_zero, Nat.mul_one, show 2 * 2 = 4 from rfl,
          hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨_, _, hne, _, _, _⟩; exact absurd h2 hne
      · have hb2 : (pts[4]! == Goldilocks.zero) = false := beq_false_of_ne h2
        by_cases h3 : pts[6]! = Goldilocks.zero
        · have hb3 : (pts[6]! == Goldilocks.zero) = true := beq_iff_eq.mpr h3
          simp only [List.forIn_cons, List.forIn_nil, id_bind_eq, id_pure_eq, id_run_eq,
            Nat.mul_zero, Nat.mul_one, show 2 * 2 = 4 from rfl, show 2 * 3 = 6 from rfl,
            hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h; cases h
          · rintro ⟨_, _, _, hne, _, _⟩; exact absurd h3 hne
        · have hb3 : (pts[6]! == Goldilocks.zero) = false := beq_false_of_ne h3
          simp only [List.forIn_cons, List.forIn_nil, id_bind_eq, id_pure_eq, id_run_eq,
            Nat.mul_zero, Nat.mul_one, Nat.zero_add,
            show 2 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 4 + 1 = 5 from rfl,
            show 2 * 3 = 6 from rfl, show 6 + 1 = 7 from rfl,
            hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte, Array.mkEmpty_eq,
            cosetFoldElem_def_eq, array_push_4, Option.some.injEq, Prod.mk.injEq]
          exact ⟨fun ⟨ha, hb⟩ => ⟨h0, h1, h2, h3, ha.symm, hb.symm⟩,
                 fun ⟨_, _, _, _, ha, hb⟩ => ⟨ha.symm, hb.symm⟩⟩

private theorem powBase_toZMod_zero (x : Goldilocks) :
    Goldilocks.toZMod (powBase x 0) = 1 := by
  unfold powBase fieldPow
  rw [show Nat.log2 0 + 1 = 1 from rfl]
  unfold fieldPowBits fieldPowBits
  simp only [Nat.zero_mod, ↓reduceIte]
  rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, mul_one]

private theorem powBase_toZMod_one (x : Goldilocks) :
    Goldilocks.toZMod (powBase x 1) = Goldilocks.toZMod x := by
  unfold powBase fieldPow
  rw [show Nat.log2 1 + 1 = 1 from rfl]
  unfold fieldPowBits fieldPowBits
  simp only [show (1 : Nat) % 2 ≠ 0 from by decide, ↓reduceIte]
  rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, mul_one, one_mul]

private theorem powBase_toZMod_two (x : Goldilocks) :
    Goldilocks.toZMod (powBase x 2) = Goldilocks.toZMod x * Goldilocks.toZMod x := by
  unfold powBase fieldPow
  rw [show Nat.log2 2 + 1 = 2 from rfl]
  unfold fieldPowBits fieldPowBits fieldPowBits
  simp only [show (2 : Nat) % 2 = 0 from rfl, show (2 : Nat) / 2 = 1 from rfl,
    show (1 : Nat) % 2 ≠ 0 from by decide, ↓reduceIte]
  rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
    Goldilocks.toZMod_one, mul_one, one_mul]

private theorem powBase_toZMod_three (x : Goldilocks) :
    Goldilocks.toZMod (powBase x 3) =
      (Goldilocks.toZMod x * Goldilocks.toZMod x) * Goldilocks.toZMod x := by
  unfold powBase fieldPow
  rw [show Nat.log2 3 + 1 = 2 from rfl]
  unfold fieldPowBits fieldPowBits fieldPowBits
  simp only [show (3 : Nat) % 2 ≠ 0 from by decide, show (3 : Nat) / 2 = 1 from rfl, ↓reduceIte]
  rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
    Goldilocks.toZMod_one, mul_one, one_mul]

private theorem array_push_8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ((((((((#[] : Array α).push a0).push a1).push a2).push a3).push a4).push a5).push a6).push a7 =
      #[a0, a1, a2, a3, a4, a5, a6, a7] := rfl

private theorem array_getElem!_of_mk {α : Type*} [Inhabited α] (l : List α) (i : Nat)
    (hi : i < l.length) :
    (Array.mk l)[i]! = l[i]'hi := by
  rw [getElem!_pos (Array.mk l) i hi]
  rfl

/-- Exact points of `cosetLeafPoints xLeaf 3` (`k = 3`, 8-element bit-reversed coset leaf). -/
theorem cosetLeafPoints_three (xLeaf : Goldilocks) :
    let ω3 := Goldilocks.twoAdicGenerator 3
    cosetLeafPoints xLeaf 3 =
      #[xLeaf, xLeaf.mul (powBase ω3 4), xLeaf.mul (powBase ω3 2), xLeaf.mul (powBase ω3 6),
        xLeaf.mul (powBase ω3 1), xLeaf.mul (powBase ω3 5), xLeaf.mul (powBase ω3 3),
        xLeaf.mul (powBase ω3 7)] := by
  intro ω3
  unfold cosetLeafPoints
  have hrun : (Id.run do
      let mut pts := Array.mkEmpty (2 ^ 3)
      for u in [0:2 ^ 3] do
        pts := pts.push (xLeaf.mul (powBase ω3 (bitRev u 3)))
      return pts) =
    (List.range 8).foldl (fun (pts : Array Goldilocks) u =>
      pts.push (xLeaf.mul (powBase ω3 (bitRev u 3)))) (Array.mkEmpty 8) := by
    change (forIn (m := Id) [0:8] (Array.mkEmpty 8) (fun u pts =>
      pure (ForInStep.yield (pts.push (xLeaf.mul (powBase ω3 (bitRev u 3))))))).run = _
    rw [range_zero_forIn_eq_list]
    exact list_forIn_id_yield_eq_foldl _ _ _
  rw [hrun]
  have h0 : xLeaf.mul (powBase ω3 0) = xLeaf := by
    apply goldilocks_toZMod_injective
    rw [goldilocks_toZMod_mul_eq, powBase_toZMod_zero, mul_one]
  have hb0 : bitRev 0 3 = 0 := rfl
  have hb1 : bitRev 1 3 = 4 := rfl
  have hb2 : bitRev 2 3 = 2 := rfl
  have hb3 : bitRev 3 3 = 6 := rfl
  have hb4 : bitRev 4 3 = 1 := rfl
  have hb5 : bitRev 5 3 = 5 := rfl
  have hb6 : bitRev 6 3 = 3 := rfl
  have hb7 : bitRev 7 3 = 7 := rfl
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Array.mkEmpty_eq,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, h0, array_push_8]

private theorem option_forIn_cons_yield {α β : Type} (a : α) (tl : List α) (b b' : β)
    (f : α → β → Option (ForInStep β))
    (hf : f a b = some (ForInStep.yield b')) :
    forIn (m := Option) (a :: tl) b f = forIn (m := Option) tl b' f := by
  rw [List.forIn_cons, hf]
  rfl

/-- Abstract 3-step evaluation of `foldCosetLeaf` without unfolding `cosetFoldStep`. -/
theorem foldCosetLeaf_of_steps3 {vals vals1 vals2 vals3 : Array GoldilocksExt5}
    {pts1 pts2 pts3 : Array Goldilocks} {xLeaf : Goldilocks} {a0 a1 a2 : GoldilocksExt5}
    (hv8 : vals.size = 8)
    (h1 : cosetFoldStep vals (cosetLeafPoints xLeaf 3) a0 = some (vals1, pts1))
    (h2 : cosetFoldStep vals1 pts1 a1 = some (vals2, pts2))
    (h3 : cosetFoldStep vals2 pts2 a2 = some (vals3, pts3))
    (hv3 : vals3.size = 1) (hp3 : pts3.size = 1) :
    foldCosetLeaf vals xLeaf #[a0, a1, a2] = some (vals3[0]!, pts3[0]!) := by
  unfold foldCosetLeaf
  simp only [List.size_toArray, List.length_cons, List.length_nil, hv8,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.forIn_toList]
  have htl : (#[a0, a1, a2]).toList = [a0, a1, a2] := rfl
  rw [htl]
  have hfor :
      forIn (m := Option) [a0, a1, a2] (vals, cosetLeafPoints xLeaf 3)
        (fun α s =>
          match cosetFoldStep s.1 s.2 α with
          | some (nv, np) => pure (ForInStep.yield (nv, np))
          | none => do
            failure
            pure (ForInStep.yield (s.1, s.2))) =
      some (vals3, pts3) := by
    rw [option_forIn_cons_yield _ _ _ (vals1, pts1) _ (by dsimp only; rw [h1]; rfl)]
    rw [option_forIn_cons_yield _ _ _ (vals2, pts2) _ (by dsimp only; rw [h2]; rfl)]
    rw [option_forIn_cons_yield _ _ _ (vals3, pts3) _ (by dsimp only; rw [h3]; rfl)]
    rw [List.forIn_nil]
    rfl
  exact Option.bind_eq_some_iff.mpr ⟨(vals3, pts3), hfor, by
    simp only [hv3, hp3, beq_self_eq_true, Bool.and_self, ↓reduceIte]⟩

/-- Constant-leaf identity for `foldCosetLeaf` at `alphas = #[0, 0, 0]`:
holds universally for ANY `v : GoldilocksExt5` (even an opaque `evalUnivariateHorner` value!). -/
theorem foldCosetLeaf_const_zero_alphas (v : GoldilocksExt5) (xLeaf : Goldilocks)
    (hx0 : xLeaf ≠ Goldilocks.zero) :
    let p0 := xLeaf
    let p2 := p0.mul p0
    let p4 := p2.mul p2
    let p8 := p4.mul p4
    foldCosetLeaf (Array.replicate 8 v) xLeaf
      #[GoldilocksExt5.zero, GoldilocksExt5.zero, GoldilocksExt5.zero] =
      some (v, p8) := by
  intro p0 p2 p4 p8
  let ω3 := Goldilocks.twoAdicGenerator 3
  have hxZ : Goldilocks.toZMod xLeaf ≠ 0 := fun h =>
    hx0 (goldilocks_toZMod_injective (h.trans Goldilocks.toZMod_zero.symm))
  have hmul_nz : ∀ a b : Goldilocks, Goldilocks.toZMod a ≠ 0 → Goldilocks.toZMod b ≠ 0 →
      a.mul b ≠ Goldilocks.zero := fun a b ha hb h => by
    have hz : Goldilocks.toZMod (a.mul b) = 0 := by rw [h]; exact Goldilocks.toZMod_zero
    rw [goldilocks_toZMod_mul_eq] at hz
    exact mul_ne_zero ha hb hz
  have hwZ : Goldilocks.toZMod ω3 ≠ 0 :=
    (goldilocks_twoAdicGenerator_isPrimitiveRoot 3 (by decide)).ne_zero (by decide)
  have hw1 : Goldilocks.toZMod (powBase ω3 1) ≠ 0 := by
    rw [powBase_toZMod_one]; exact hwZ
  have hw2 : Goldilocks.toZMod (powBase ω3 2) ≠ 0 := by
    rw [powBase_toZMod_two]; exact mul_ne_zero hwZ hwZ
  have hw3 : Goldilocks.toZMod (powBase ω3 3) ≠ 0 := by
    rw [powBase_toZMod_three]; exact mul_ne_zero (mul_ne_zero hwZ hwZ) hwZ
  have hq0 : Goldilocks.toZMod p2 ≠ 0 := by
    dsimp only [p2, p0]; rw [goldilocks_toZMod_mul_eq]; exact mul_ne_zero hxZ hxZ
  have hq4 : Goldilocks.toZMod ((xLeaf.mul (powBase ω3 1)).mul (xLeaf.mul (powBase ω3 1))) ≠ 0 := by
    rw [goldilocks_toZMod_mul_eq, goldilocks_toZMod_mul_eq]
    exact mul_ne_zero (mul_ne_zero hxZ hw1) (mul_ne_zero hxZ hw1)
  have hr0 : Goldilocks.toZMod p4 ≠ 0 := by
    dsimp only [p4]; rw [goldilocks_toZMod_mul_eq]; exact mul_ne_zero hq0 hq0
  have hrep : ∀ i < 8, (Array.replicate 8 v)[i]! = v := fun i hi => by
    rw [getElem!_pos (Array.replicate 8 v) i (by simp [hi]), Array.getElem_replicate]
  let pts0 : Array Goldilocks :=
    #[xLeaf, xLeaf.mul (powBase ω3 4), xLeaf.mul (powBase ω3 2), xLeaf.mul (powBase ω3 6),
      xLeaf.mul (powBase ω3 1), xLeaf.mul (powBase ω3 5), xLeaf.mul (powBase ω3 3),
      xLeaf.mul (powBase ω3 7)]
  have hp0_0 : pts0[0]! = xLeaf := array_getElem!_of_mk _ 0 (by simp)
  have hp0_2 : pts0[2]! = xLeaf.mul (powBase ω3 2) := array_getElem!_of_mk _ 2 (by simp)
  have hp0_4 : pts0[4]! = xLeaf.mul (powBase ω3 1) := array_getElem!_of_mk _ 4 (by simp)
  have hp0_6 : pts0[6]! = xLeaf.mul (powBase ω3 3) := array_getElem!_of_mk _ 6 (by simp)
  let pts1 : Array Goldilocks :=
    #[p2,
      (xLeaf.mul (powBase ω3 2)).mul (xLeaf.mul (powBase ω3 2)),
      (xLeaf.mul (powBase ω3 1)).mul (xLeaf.mul (powBase ω3 1)),
      (xLeaf.mul (powBase ω3 3)).mul (xLeaf.mul (powBase ω3 3))]
  have hp1_0 : pts1[0]! = p2 := array_getElem!_of_mk _ 0 (by simp)
  have hp1_2 : pts1[2]! = (xLeaf.mul (powBase ω3 1)).mul (xLeaf.mul (powBase ω3 1)) :=
    array_getElem!_of_mk _ 2 (by simp)
  let pts2 : Array Goldilocks :=
    #[p4,
      ((xLeaf.mul (powBase ω3 1)).mul (xLeaf.mul (powBase ω3 1))).mul
        ((xLeaf.mul (powBase ω3 1)).mul (xLeaf.mul (powBase ω3 1)))]
  have hp2_0 : pts2[0]! = p4 := array_getElem!_of_mk _ 0 (by simp)
  have hstep1 : cosetFoldStep (Array.replicate 8 v) (cosetLeafPoints xLeaf 3) GoldilocksExt5.zero =
      some (#[v, v, v, v], pts1) := by
    have hc : cosetLeafPoints xLeaf 3 = pts0 := cosetLeafPoints_three xLeaf
    rw [hc, cosetFoldStep_eq_some_4 (by simp) rfl]
    rw [hp0_0, hp0_2, hp0_4, hp0_6]
    refine ⟨hx0, hmul_nz _ _ hxZ hw2, hmul_nz _ _ hxZ hw1, hmul_nz _ _ hxZ hw3, ?_, rfl⟩
    rw [hrep 0 (by omega), hrep 1 (by omega), hrep 2 (by omega), hrep 3 (by omega),
      hrep 4 (by omega), hrep 5 (by omega), hrep 6 (by omega), hrep 7 (by omega),
      cosetFoldElem_const_zero, cosetFoldElem_const_zero,
      cosetFoldElem_const_zero, cosetFoldElem_const_zero]
  have hstep2 : cosetFoldStep #[v, v, v, v] pts1 GoldilocksExt5.zero = some (#[v, v], pts2) := by
    rw [cosetFoldStep_eq_some_2 rfl rfl]
    rw [hp1_0, hp1_2]
    refine ⟨fun h => hq0 ((congrArg Goldilocks.toZMod h).trans Goldilocks.toZMod_zero),
      fun h => hq4 ((congrArg Goldilocks.toZMod h).trans Goldilocks.toZMod_zero), ?_, rfl⟩
    rw [array_getElem!_of_mk [v, v, v, v] 0 (by simp),
      array_getElem!_of_mk [v, v, v, v] 1 (by simp),
      array_getElem!_of_mk [v, v, v, v] 2 (by simp),
      array_getElem!_of_mk [v, v, v, v] 3 (by simp)]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, cosetFoldElem_const_zero]
  have hstep3 : cosetFoldStep #[v, v] pts2 GoldilocksExt5.zero = some (#[v], #[p8]) := by
    rw [cosetFoldStep_eq_some_1 rfl rfl]
    rw [hp2_0]
    refine ⟨fun h => hr0 ((congrArg Goldilocks.toZMod h).trans Goldilocks.toZMod_zero), ?_, rfl⟩
    rw [array_getElem!_of_mk [v, v] 0 (by simp), array_getElem!_of_mk [v, v] 1 (by simp)]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, cosetFoldElem_const_zero]
  rw [foldCosetLeaf_of_steps3 (by simp) hstep1 hstep2 hstep3 rfl rfl,
    array_getElem!_of_mk [v] 0 (by simp), array_getElem!_of_mk [p8] 0 (by simp)]
  rfl

/-- Exact 3-step algebraic refinement of `foldCosetLeaf` when `alphas.size = 3`. -/
theorem foldCosetLeaf_three_steps_refines {vals : Array GoldilocksExt5} {xLeaf : Goldilocks}
    {alphas : Array GoldilocksExt5} {foldedVal : GoldilocksExt5} {foldedPt : Goldilocks}
    (hal : alphas.size = 3)
    (h : foldCosetLeaf vals xLeaf alphas = some (foldedVal, foldedPt)) :
    vals.size = 8 ∧
    let pts0 := cosetLeafPoints xLeaf 3
    let a0 := alphas[0]'(by omega)
    let a1 := alphas[1]'(by omega)
    let a2 := alphas[2]'(by omega)
    let v1 := fun i : Fin 4 =>
      cosetFoldElem a0 vals[2 * i.val]! vals[2 * i.val + 1]! pts0[2 * i.val]!
    let p1 := fun i : Fin 4 => pts0[2 * i.val]!.mul pts0[2 * i.val]!
    let v2 := fun i : Fin 2 =>
      cosetFoldElem a1 (v1 ⟨2 * i.val, by omega⟩) (v1 ⟨2 * i.val + 1, by omega⟩) (p1 ⟨2 * i.val, by omega⟩)
    let p2 := fun i : Fin 2 => (p1 ⟨2 * i.val, by omega⟩).mul (p1 ⟨2 * i.val, by omega⟩)
    (∀ i : Fin 4, pts0[2 * i.val]! ≠ Goldilocks.zero) ∧
    (∀ i : Fin 2, p1 ⟨2 * i.val, by omega⟩ ≠ Goldilocks.zero) ∧
    p2 ⟨0, by omega⟩ ≠ Goldilocks.zero ∧
    foldedVal = cosetFoldElem a2 (v2 ⟨0, by omega⟩) (v2 ⟨1, by omega⟩) (p2 ⟨0, by omega⟩) ∧
    foldedPt = (p2 ⟨0, by omega⟩).mul (p2 ⟨0, by omega⟩) ∧
    Fp5Model.embedHom (Goldilocks.toZMod foldedPt) =
      (Fp5Model.embedHom (Goldilocks.toZMod xLeaf)) ^ 8 := by
  unfold foldCosetLeaf at h
  rw [hal] at h
  by_cases hv : (vals.size != 2 ^ 3) = true
  · simp only [hv, ↓reduceIte] at h; cases h
  · have hvf := Bool.eq_false_iff.mpr hv
    have hv8 : vals.size = 8 := by simpa using bne_eq_false_iff_eq.mp hvf
    simp only [hvf, Bool.false_eq_true, ↓reduceIte] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨finV, finP⟩, hfor, hfin⟩
    rw [← Array.forIn_toList] at hfor
    have hlist : alphas.toList = [alphas[0]'(by omega), alphas[1]'(by omega), alphas[2]'(by omega)] := by
      cases alphas with
      | mk l =>
        rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hal ⊢
    rw [hlist] at hfor
    simp only [List.forIn_cons, List.forIn_nil] at hfor
    cases hs1 : cosetFoldStep vals (cosetLeafPoints xLeaf 3) (alphas[0]'(by omega)) with
    | none => simp [hs1, failure] at hfor
    | some vp1 =>
      rcases vp1 with ⟨vals1, pts1⟩
      simp only [hs1, Option.pure_def, opt_bind_some] at hfor
      cases hs2 : cosetFoldStep vals1 pts1 (alphas[1]'(by omega)) with
      | none => simp [hs2, failure] at hfor
      | some vp2 =>
        rcases vp2 with ⟨vals2, pts2⟩
        simp only [hs2, opt_bind_some] at hfor
        cases hs3 : cosetFoldStep vals2 pts2 (alphas[2]'(by omega)) with
        | none => simp [hs3, failure] at hfor
        | some vp3 =>
          rcases vp3 with ⟨vals3, pts3⟩
          simp only [hs3, opt_bind_some, Option.some.injEq, Prod.mk.injEq] at hfor
          obtain ⟨rfl, rfl⟩ := hfor
          have hpts0Sz : (cosetLeafPoints xLeaf 3).size = 8 := by
            rw [cosetLeafPoints_three]; rfl
          obtain ⟨hnz0, hnz1, hnz2, hnz3, hv1Eq, hp1Eq⟩ :=
            (cosetFoldStep_eq_some_4 hv8 hpts0Sz).mp hs1
          have hv1Sz : vals1.size = 4 := by rw [hv1Eq]; rfl
          have hp1Sz : pts1.size = 4 := by rw [hp1Eq]; rfl
          obtain ⟨hp1nz0, hp1nz2, hv2Eq, hp2Eq⟩ :=
            (cosetFoldStep_eq_some_2 hv1Sz hp1Sz).mp hs2
          have hv2Sz : vals2.size = 2 := by rw [hv2Eq]; rfl
          have hp2Sz : pts2.size = 2 := by rw [hp2Eq]; rfl
          obtain ⟨hp2nz0, hv3Eq, hp3Eq⟩ :=
            (cosetFoldStep_eq_some_1 hv2Sz hp2Sz).mp hs3
          have hv3Sz : vals3.size = 1 := by rw [hv3Eq]; rfl
          have hp3Sz : pts3.size = 1 := by rw [hp3Eq]; rfl
          simp only [hv3Sz, hp3Sz, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, rfl⟩ := hfin
          have hv1_0 : vals1[0]! = cosetFoldElem (alphas[0]'(by omega)) vals[0]! vals[1]! (cosetLeafPoints xLeaf 3)[0]! := by
            rw [hv1Eq]; exact array_getElem!_of_mk _ 0 (by simp)
          have hv1_1 : vals1[1]! = cosetFoldElem (alphas[0]'(by omega)) vals[2]! vals[3]! (cosetLeafPoints xLeaf 3)[2]! := by
            rw [hv1Eq]; exact array_getElem!_of_mk _ 1 (by simp)
          have hv1_2 : vals1[2]! = cosetFoldElem (alphas[0]'(by omega)) vals[4]! vals[5]! (cosetLeafPoints xLeaf 3)[4]! := by
            rw [hv1Eq]; exact array_getElem!_of_mk _ 2 (by simp)
          have hv1_3 : vals1[3]! = cosetFoldElem (alphas[0]'(by omega)) vals[6]! vals[7]! (cosetLeafPoints xLeaf 3)[6]! := by
            rw [hv1Eq]; exact array_getElem!_of_mk _ 3 (by simp)
          have hp1_0 : pts1[0]! = (cosetLeafPoints xLeaf 3)[0]!.mul (cosetLeafPoints xLeaf 3)[0]! := by
            rw [hp1Eq]; exact array_getElem!_of_mk _ 0 (by simp)
          have hp1_2 : pts1[2]! = (cosetLeafPoints xLeaf 3)[4]!.mul (cosetLeafPoints xLeaf 3)[4]! := by
            rw [hp1Eq]; exact array_getElem!_of_mk _ 2 (by simp)
          have hv2_0 : vals2[0]! = cosetFoldElem (alphas[1]'(by omega)) vals1[0]! vals1[1]! pts1[0]! := by
            rw [hv2Eq]; exact array_getElem!_of_mk _ 0 (by simp)
          have hv2_1 : vals2[1]! = cosetFoldElem (alphas[1]'(by omega)) vals1[2]! vals1[3]! pts1[2]! := by
            rw [hv2Eq]; exact array_getElem!_of_mk _ 1 (by simp)
          have hp2_0 : pts2[0]! = pts1[0]!.mul pts1[0]! := by
            rw [hp2Eq]; exact array_getElem!_of_mk _ 0 (by simp)
          have hv3_0 : vals3[0]! = cosetFoldElem (alphas[2]'(by omega)) vals2[0]! vals2[1]! pts2[0]! := by
            rw [hv3Eq]; exact array_getElem!_of_mk _ 0 (by simp)
          have hp3_0 : pts3[0]! = pts2[0]!.mul pts2[0]! := by
            rw [hp3Eq]; exact array_getElem!_of_mk _ 0 (by simp)
          have hp0_0 : (cosetLeafPoints xLeaf 3)[0]! = xLeaf := by
            rw [cosetLeafPoints_three]; exact array_getElem!_of_mk _ 0 (by simp)
          refine ⟨hv8, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i; fin_cases i
            · exact hnz0
            · exact hnz1
            · exact hnz2
            · exact hnz3
          · intro i; fin_cases i
            · simpa [hp1_0] using hp1nz0
            · simpa [hp1_2] using hp1nz2
          · simpa [hp2_0, hp1_0] using hp2nz0
          · rw [hv3_0, hv2_0, hv2_1, hv1_0, hv1_1, hv1_2, hv1_3, hp2_0, hp1_0, hp1_2]
            rfl
          · rw [hp3_0, hp2_0, hp1_0]
            rfl
          · rw [hp3_0, hp2_0, hp1_0, hp0_0]
            rw [goldilocks_toZMod_mul_eq, goldilocks_toZMod_mul_eq, goldilocks_toZMod_mul_eq,
              map_mul, map_mul, map_mul]
            ring

/-- **`combRand` / `shiftRand` Discrepancy Peeling (`whir_batch_peel_const`):**
If `d0 + ∑_{j < n} r^(j+1) * ds j = 0` (`n + 1 ≤ 200`),
and either `d0 ≠ 0` or some `ds j ≠ 0`, then `stepBad (.batch 200)` fires at `r`! -/
theorem whir_batch_peel_const {n : ℕ} (hn : n + 1 ≤ 200)
    (d0 : Fp5Model) (ds : Fin n → Fp5Model) (r : Fp5Model)
    (hsum : d0 + ∑ j : Fin n, r ^ (1 + j.val) * ds j = 0)
    (hfalse : d0 ≠ 0 ∨ ∃ j : Fin n, ds j ≠ 0) :
    stepBad (.batch 200) (.batch (d0 :: List.ofFn ds)) r := by
  dsimp only [stepBad]
  refine ⟨by simp [hn], ?_, ?_⟩
  · rcases hfalse with h0 | ⟨j, hj⟩
    · exact ⟨d0, List.mem_cons_self, h0⟩
    · exact ⟨ds j, List.mem_cons_of_mem d0 (List.mem_ofFn.mpr ⟨j, rfl⟩), hj⟩
  · have hlen : (d0 :: List.ofFn ds).length = n + 1 := by simp
    calc ∑ i : Fin (d0 :: List.ofFn ds).length, (d0 :: List.ofFn ds)[i.val] * r ^ i.val
        = ∑ i : Fin (n + 1), (d0 :: List.ofFn ds)[i.val]'(by omega) * r ^ i.val := by
            refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
            simp only [finCongr_apply, Fin.val_cast]
      _ = d0 * r ^ 0 + ∑ j : Fin n, ds j * r ^ (j.val + 1) := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
              List.getElem_ofFn]
      _ = d0 + ∑ j : Fin n, r ^ (1 + j.val) * ds j := by
            rw [pow_zero, mul_one]
            exact congrArg (d0 + ·) (Finset.sum_congr rfl fun j _ => by
              rw [Nat.add_comm 1 j.val, mul_comm])
      _ = 0 := hsum

/-! ## 7. Terminal Polynomial, Weight Evaluation & Full 4-Round Core Extraction (`P0-1`) -/

theorem polyOfArrayExt5_eval (arr : Array GoldilocksExt5) (z : Fp5Model) :
    (polyOfArrayExt5 arr).eval z =
      ∑ i : Fin arr.size, GoldilocksExt5.toModel arr[i.val] * z ^ i.val := by
  unfold polyOfArrayExt5
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => by simp

/-- Exact refinement of total structural `evalUnivariateHorner` to `(polyOfArrayExt5 coeffs).eval`. -/
theorem evalUnivariateHorner_refines (coeffs : Array GoldilocksExt5) (x : GoldilocksExt5) :
    GoldilocksExt5.toModel (evalUnivariateHorner coeffs x) =
      (polyOfArrayExt5 coeffs).eval (GoldilocksExt5.toModel x) := by
  unfold evalUnivariateHorner
  have hgo : ∀ (n : ℕ) (hn : n ≤ coeffs.size) (acc : GoldilocksExt5),
      GoldilocksExt5.toModel (evalUnivariateHorner.go coeffs x n acc) =
        GoldilocksExt5.toModel acc * (GoldilocksExt5.toModel x) ^ n +
        ∑ i : Fin n, GoldilocksExt5.toModel (coeffs[i.val]'(by omega)) *
          (GoldilocksExt5.toModel x) ^ i.val := by
    intro n
    induction n with
    | zero =>
      intro _ acc
      simp [evalUnivariateHorner.go]
    | succ n ih =>
      intro hn acc
      unfold evalUnivariateHorner.go
      rw [ih (by omega)]
      change (GoldilocksExt5.toModel (acc * x + coeffs[n]!)) *
          (GoldilocksExt5.toModel x) ^ n + _ = _
      rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul,
        getElem!_pos coeffs n (by omega), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      ring
  rw [hgo coeffs.size le_rfl GoldilocksExt5.zero, polyOfArrayExt5_eval,
    show GoldilocksExt5.toModel GoldilocksExt5.zero = 0 from GoldilocksExt5.toModel_zero,
    zero_mul, zero_add]

/-- Exact refinement of executable `eqEval` to `Multilinear.eqPoly`. -/
theorem eqEval_refines {x y : Array GoldilocksExt5} {v : GoldilocksExt5}
    (h : Cryptix.CertiWHIR.eqEval x y = some v) :
    ∃ hsz : x.size = y.size,
      GoldilocksExt5.toModel v =
        eqPoly (fun i : Fin x.size => GoldilocksExt5.toModel x[i.val])
          (fun i : Fin x.size => GoldilocksExt5.toModel (y[i.val]'(by omega))) := by
  unfold Cryptix.CertiWHIR.eqEval at h
  by_cases hne : (x.size != y.size) = true
  · simp [hne] at h
  · have hsz : x.size = y.size := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne)
    simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    refine ⟨hsz, ?_⟩
    let step : GoldilocksExt5 → ℕ → GoldilocksExt5 := fun acc i =>
      acc.mul (((GoldilocksExt5.one.sub x[i]!).mul (GoldilocksExt5.one.sub y[i]!)).add (x[i]!.mul y[i]!))
    have hrun : (List.range x.size).foldl step GoldilocksExt5.one = v := by
      have h1 : (forIn (m := Id) [0:x.size] GoldilocksExt5.one
          (fun i acc => pure (ForInStep.yield (step acc i)))).run = v := h
      rw [range_zero_forIn_eq_list,
        list_forIn_id_yield_eq_foldl (List.range x.size) GoldilocksExt5.one (fun i acc => step acc i)] at h1
      exact h1
    have hloop : ∀ (k : ℕ) (hk : k ≤ x.size),
        GoldilocksExt5.toModel ((List.range k).foldl step GoldilocksExt5.one) =
          ∏ i : Fin k,
            ((1 - GoldilocksExt5.toModel (x[i.val]'(by omega))) *
              (1 - GoldilocksExt5.toModel (y[i.val]'(by omega))) +
              GoldilocksExt5.toModel (x[i.val]'(by omega)) *
              GoldilocksExt5.toModel (y[i.val]'(by omega))) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [List.range_zero, List.foldl_nil, Finset.univ_eq_empty, Finset.prod_empty]
        exact GoldilocksExt5.toModel_one
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Fin.prod_univ_castSucc]
        dsimp only [step]
        change GoldilocksExt5.toModel (_ * _) = _
        rw [GoldilocksExt5.toModel_mul, ih (by omega), eqFactor_refines,
          getElem!_pos x k (by omega), getElem!_pos y k (by omega)]
        simp only [Fin.val_castSucc, Fin.val_last]
    rw [← hrun, hloop x.size le_rfl]
    unfold eqPoly
    refine Finset.prod_congr rfl fun i _ => by ring

/-- Exact refinement of executable `univariateWeightEval` (`#431` `powEval`). -/
theorem univariateWeightEval_refines (z : GoldilocksExt5) (suffix : Array GoldilocksExt5) :
    GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval z suffix) =
      ∏ j : Fin suffix.size,
        ((1 - GoldilocksExt5.toModel suffix[j.val]) +
          GoldilocksExt5.toModel suffix[j.val] * (GoldilocksExt5.toModel z) ^ (2 ^ j.val)) := by
  unfold Cryptix.CertiWHIR.univariateWeightEval
  let step : (GoldilocksExt5 × GoldilocksExt5) → GoldilocksExt5 → (GoldilocksExt5 × GoldilocksExt5) :=
    fun s sj => (s.1.mul ((GoldilocksExt5.one.sub sj).add (sj.mul s.2)), s.2.mul s.2)
  have hrun : ((forIn (m := Id) suffix (GoldilocksExt5.one, z)
      (fun sj s => pure (ForInStep.yield (step s sj)))).run).1 =
      (suffix.toList.foldl step (GoldilocksExt5.one, z)).1 := by
    rw [← Array.forIn_toList,
      list_forIn_id_yield_eq_foldl suffix.toList (GoldilocksExt5.one, z) (fun sj s => step s sj)]
  have hloop : ∀ (l : List GoldilocksExt5) (acc zp : GoldilocksExt5),
      GoldilocksExt5.toModel (l.foldl step (acc, zp)).1 =
        GoldilocksExt5.toModel acc *
          ∏ j : Fin l.length,
            ((1 - GoldilocksExt5.toModel l[j.val]) +
              GoldilocksExt5.toModel l[j.val] * (GoldilocksExt5.toModel zp) ^ (2 ^ j.val)) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons a tl ih =>
      intro acc zp
      rw [List.foldl_cons, ih]
      dsimp only [step]
      change GoldilocksExt5.toModel (acc * ((1 - a) + a * zp)) * _ = _
      rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub,
        GoldilocksExt5.toModel_one, GoldilocksExt5.toModel_mul,
        show GoldilocksExt5.toModel (zp.mul zp) = (GoldilocksExt5.toModel zp) ^ 2 by
          change GoldilocksExt5.toModel (zp * zp) = _; rw [GoldilocksExt5.toModel_mul, sq]]
      simp only [List.length_cons, Fin.prod_univ_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, pow_one, pow_succ', pow_mul]
      ring
  change GoldilocksExt5.toModel (((forIn (m := Id) suffix (GoldilocksExt5.one, z)
      (fun sj s => pure (ForInStep.yield (step s sj)))).run).1) = _
  rw [hrun, hloop suffix.toList GoldilocksExt5.one z,
    show GoldilocksExt5.toModel GoldilocksExt5.one = 1 from GoldilocksExt5.toModel_one, one_mul]
  refine Fintype.prod_equiv (finCongr (Array.length_toList (xs := suffix))) _ _ fun j => by
    simp

/-- Exact refinement of executable `evalGluedWeight`. -/
theorem evalGluedWeight_refines {fullPoint : Array GoldilocksExt5} {glued : Array GluedClaim}
    {baseW termW : GoldilocksExt5}
    (h : Cryptix.CertiWHIR.evalGluedWeight fullPoint glued baseW = some termW) :
    (∀ i : Fin glued.size, glued[i.val].foldStart ≤ fullPoint.size) ∧
    GoldilocksExt5.toModel termW =
      GoldilocksExt5.toModel baseW +
        ∑ i : Fin glued.size,
          GoldilocksExt5.toModel glued[i.val].scalar *
            GoldilocksExt5.toModel
              (Cryptix.CertiWHIR.univariateWeightEval glued[i.val].point
                (fullPoint.extract glued[i.val].foldStart fullPoint.size)) := by
  unfold Cryptix.CertiWHIR.evalGluedWeight at h
  dsimp only at h
  rw [← Array.forIn_toList] at h
  have hloop : ∀ (l : List GluedClaim) (acc fin : GoldilocksExt5),
      forIn (m := Option) l acc (fun g acc => do
        if g.foldStart > fullPoint.size then failure
        let suffix := fullPoint.extract g.foldStart fullPoint.size
        let wv := univariateWeightEval g.point suffix
        pure (ForInStep.yield (acc.add (g.scalar.mul wv)))) = some fin →
      (∀ i : Fin l.length, l[i.val].foldStart ≤ fullPoint.size) ∧
      GoldilocksExt5.toModel fin =
        GoldilocksExt5.toModel acc +
          ∑ i : Fin l.length,
            GoldilocksExt5.toModel l[i.val].scalar *
              GoldilocksExt5.toModel
                (univariateWeightEval l[i.val].point
                  (fullPoint.extract l[i.val].foldStart fullPoint.size)) := by
    intro l
    induction l with
    | nil =>
      intro acc fin hf
      simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hf
      subst hf
      exact ⟨fun i => Fin.elim0 i, by simp⟩
    | cons g tl ih =>
      intro acc fin hf
      simp only [List.forIn_cons] at hf
      by_cases hgt : g.foldStart > fullPoint.size
      · simp [hgt, failure] at hf
      · simp only [hgt, ↓reduceIte] at hf
        obtain ⟨hfs, hsum⟩ := ih _ fin hf
        refine ⟨fun i => ?_, ?_⟩
        · refine Fin.cases (by simp; omega) (fun j => hfs j) i
        · rw [hsum]
          simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
            List.getElem_cons_zero, List.getElem_cons_succ]
          change GoldilocksExt5.toModel (acc + g.scalar * _) + _ = _
          rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, add_assoc]
  rcases Option.bind_eq_some_iff.mp h with ⟨fin', hfor, hret⟩
  injection hret with hEq; subst hEq
  obtain ⟨hfs, hsum⟩ := hloop glued.toList baseW fin' hfor
  refine ⟨fun i => hfs ⟨i.val, by simp⟩, ?_⟩
  rw [hsum]
  refine congrArg (GoldilocksExt5.toModel baseW + ·) ?_
  refine Fintype.sum_equiv (finCongr (Array.length_toList (xs := glued))) _ _ fun i => by
    simp

/-- Exact refinement of one `foldEvalStep` on a length-`2^(m+1)` array. -/
private theorem foldEvalStep_refines {m : ℕ} {evals next : Array GoldilocksExt5} {α : GoldilocksExt5}
    (hsz : evals.size = 2 ^ (m + 1)) (h : Cryptix.CertiWHIR.foldEvalStep evals α = some next) :
    ∃ hnextSz : next.size = 2 ^ m,
      ∀ b : Fin m → Bool,
        GoldilocksExt5.toModel (next[natOfBits b]'(by rw [hnextSz]; exact natOfBits_lt b)) =
          foldFirst (GoldilocksExt5.toModel α)
            (fun x : Fin (m + 1) → Bool =>
              GoldilocksExt5.toModel (evals[natOfBits x]'(by rw [hsz]; exact natOfBits_lt x))) b := by
  unfold Cryptix.CertiWHIR.foldEvalStep at h
  have h2m : 0 < 2 ^ m := Nat.two_pow_pos m
  have hne0 : (evals.size == 0) = false := beq_false_of_ne (by rw [hsz, pow_succ]; omega)
  have hev : (evals.size % 2 != 0) = false := by
    rw [bne_eq_false_iff_eq, hsz, pow_succ]; exact Nat.mul_mod_left (2 ^ m) 2
  have hhalf : evals.size / 2 = 2 ^ m := by
    rw [hsz, pow_succ]; exact Nat.mul_div_cancel _ two_pos
  simp only [hne0, hev, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hhalf, Option.some.injEq] at h
  let step : Array GoldilocksExt5 → ℕ → Array GoldilocksExt5 :=
    fun out i => out.push (foldPair α evals[2 * i]! evals[2 * i + 1]!)
  have hrun : (List.range (2 ^ m)).foldl step (Array.mkEmpty (2 ^ m)) = next := by
    have h1 : (forIn (m := Id) [0:2 ^ m] (Array.mkEmpty (2 ^ m))
        (fun i out => pure (ForInStep.yield (step out i)))).run = next := h
    rw [range_zero_forIn_eq_list,
      list_forIn_id_yield_eq_foldl (List.range (2 ^ m)) _ (fun i out => step out i)] at h1
    exact h1
  have hloop : ∀ k : ℕ,
      ∃ hks : ((List.range k).foldl step (Array.mkEmpty (2 ^ m))).size = k,
        ∀ i (hi : i < k),
          ((List.range k).foldl step (Array.mkEmpty (2 ^ m)))[i]'(by rw [hks]; exact hi) =
            foldPair α evals[2 * i]! evals[2 * i + 1]! := by
    intro k
    induction k with
    | zero => exact ⟨by simp, fun _ hi => by omega⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hks, hget⟩ := ih
      dsimp only [step]
      refine ⟨by rw [Array.size_push, hks], fun i hi => ?_⟩
      by_cases hlt : i < k
      · rw [Array.getElem_push_lt (by rw [hks]; exact hlt)]
        exact hget i hlt
      · have heq : i = k := by omega
        subst heq
        set arr := (List.range i).foldl step (Array.mkEmpty (2 ^ m))
        have hidx : (arr.push (foldPair α evals[2 * i]! evals[2 * i + 1]!))[i]'(by rw [Array.size_push, hks]; omega) =
            (arr.push (foldPair α evals[2 * i]! evals[2 * i + 1]!))[arr.size]'(by simp) :=
          array_getElem_congr _ _ _ hks.symm
        rw [hidx, Array.getElem_push_eq]
  obtain ⟨hks, hget⟩ := hloop (2 ^ m)
  rw [hrun] at hks
  refine ⟨hks, fun b => ?_⟩
  have hlt := natOfBits_lt b
  have hgb := hget (natOfBits b) hlt
  have hgb' : next[natOfBits b]'(by rw [hks]; exact hlt) =
      foldPair α evals[2 * natOfBits b]! evals[2 * natOfBits b + 1]! := by
    subst hrun; exact hgb
  rw [hgb', foldPair_refines,
    getElem!_pos evals (2 * natOfBits b) (by rw [hsz, pow_succ]; omega),
    getElem!_pos evals (2 * natOfBits b + 1) (by rw [hsz, pow_succ]; omega)]
  unfold foldFirst
  have h0 : natOfBits (Fin.cons false b) = 2 * natOfBits b := by rw [natOfBits_cons]; simp
  have h1 : natOfBits (Fin.cons true b) = 2 * natOfBits b + 1 := by rw [natOfBits_cons]; simp; omega
  congr 2
  · exact congrArg GoldilocksExt5.toModel (array_getElem_congr evals _ _ h0.symm)
  · exact congrArg GoldilocksExt5.toModel (array_getElem_congr evals _ _ h1.symm)

/-- Exact refinement of executable `mleEval` to `Multilinear.mleEval (polyTable m (polyOfArrayExt5 evals))`. -/
theorem mleEval_refines {evals point : Array GoldilocksExt5} {v : GoldilocksExt5}
    (h : Cryptix.CertiWHIR.mleEval evals point = some v) :
    ∃ _hsz : evals.size = 2 ^ point.size,
      GoldilocksExt5.toModel v =
        Multilinear.mleEval (polyTable point.size (polyOfArrayExt5 evals))
          (fun i : Fin point.size => GoldilocksExt5.toModel point[i.val]) := by
  unfold Cryptix.CertiWHIR.mleEval Cryptix.CertiWHIR.foldEvals at h
  by_cases hne : (evals.size != 2 ^ point.size) = true
  · simp [hne] at h
  · have hsz : evals.size = 2 ^ point.size := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne)
    simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨finArr, hfor, hfin⟩
    rw [← Array.forIn_toList] at hfor
    have hloop : ∀ (l : List GoldilocksExt5) (cur fin : Array GoldilocksExt5)
        (hcs : cur.size = 2 ^ l.length),
        forIn (m := Option) l cur (fun α c =>
          match foldEvalStep c α with
          | some next => pure (ForInStep.yield next)
          | none => do failure; pure (ForInStep.yield c)) = some fin →
        ∃ hfin1 : fin.size = 1,
          GoldilocksExt5.toModel (fin[0]'(by omega)) =
            Multilinear.mleEval
              (fun b : Fin l.length → Bool =>
                GoldilocksExt5.toModel (cur[natOfBits b]'(by rw [hcs]; exact natOfBits_lt b)))
              (fun i : Fin l.length => GoldilocksExt5.toModel l[i.val]) := by
      intro l
      induction l with
      | nil =>
        intro cur fin hcs hf
        simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hf
        subst hf
        refine ⟨by simpa using hcs, ?_⟩
        unfold Multilinear.mleEval eqPoly
        simp only [List.length_nil]
        rw [Fintype.sum_unique]
        simp [natOfBits_zero]
      | cons a tl ih =>
        intro cur fin hcs hf
        simp only [List.forIn_cons] at hf
        cases hs : foldEvalStep cur a with
        | none => simp [hs, failure] at hf
        | some next =>
          simp only [hs, Option.pure_def, opt_bind_some] at hf
          obtain ⟨hnextSz, hnextRef⟩ := foldEvalStep_refines (m := tl.length) (by simpa using hcs) hs
          obtain ⟨hfin1, hfinEq⟩ := ih next fin hnextSz hf
          refine ⟨hfin1, ?_⟩
          rw [hfinEq]
          have hfEq : (fun b : Fin tl.length → Bool =>
                GoldilocksExt5.toModel (next[natOfBits b]'(by rw [hnextSz]; exact natOfBits_lt b))) =
              foldFirst (GoldilocksExt5.toModel a)
                (fun x : Fin (tl.length + 1) → Bool =>
                  GoldilocksExt5.toModel (cur[natOfBits x]'(by rw [hcs]; exact natOfBits_lt x))) := by
            funext b; exact hnextRef b
          rw [hfEq, mleEval_foldFirst]
          congr 1
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
    obtain ⟨hfin1, hfinEq⟩ := hloop point.toList evals finArr (by simpa using hsz) hfor
    simp only [hfin1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfin
    rw [← hfin, getElem!_pos finArr 0 (by omega), hfinEq]
    refine ⟨hsz, ?_⟩
    have hptEq : ∀ (n m : ℕ) (heq : n = m)
        (f : (Fin n → Bool) → Fp5Model) (g : (Fin m → Bool) → Fp5Model)
        (z : Fin n → Fp5Model) (w : Fin m → Fp5Model),
        (∀ b : Fin n → Bool, f b = g (b ∘ (finCongr heq).symm)) →
        (∀ i : Fin n, z i = w (finCongr heq i)) →
        Multilinear.mleEval f z = Multilinear.mleEval g w := by
      intro n m heq; subst heq; intro f g z w hfg hzw
      congr 1
      · funext b; exact hfg b
      · funext i; exact hzw i
    refine hptEq point.toList.length point.size (Array.length_toList (xs := point)) _ _ _ _ ?_ ?_
    · intro b
      unfold polyTable
      rw [coeff_polyOfArrayExt5, dite_eq_left (by rw [hsz]; exact natOfBits_lt _)]
      exact congrArg GoldilocksExt5.toModel (array_getElem_congr evals _ _ (by
        unfold natOfBits
        exact Fintype.sum_equiv (finCongr (Array.length_toList (xs := point))) _ _ fun i => by simp))
    · intro i; simp

/-- Intermediate-round (`r ∈ {0, 1, 2}`) execution witness extracted from `verifyWhirCoreWith`. -/
structure WhirInterRoundData (H : WhirHashOracle) (p : WhirParams) (r : ℕ)
    (curIn : TwoCursor) (chIn : V7Challenger) (claimIn : GoldilocksExt5)
    (rootIn : Digest64) (batchGamma : GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5)
    (qCount foldStart : ℕ) where
  c1 : TwoCursor
  c2 : TwoCursor
  c3 : TwoCursor
  c4 : TwoCursor
  c5 : TwoCursor
  t1 : V7Challenger
  t3 : V7Challenger
  t4 : V7Challenger
  t5 : V7Challenger
  t6 : V7Challenger
  claim1 : GoldilocksExt5
  claimOut : GoldilocksExt5
  roundAlphas : Array GoldilocksExt5
  nextRoot : Digest64
  nextOod : Array (GoldilocksExt5 × GoldilocksExt5)
  queries : Array ℕ
  payloads : Array ByteArray
  foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5)
  shiftRand : GoldilocksExt5
  gluedAdded : Array GluedClaim
  hsc : runSumcheckRoundsWith H curIn chIn claimIn p.foldingFactor = some (c1, t1, claim1, roundAlphas)
  hroot : c1.readFrontDigest64 = some (c2, nextRoot)
  hoods : readOodSamplesWith H c2 (t1.observeDigest64 nextRoot) p.oodSamples = some (c3, t3, nextOod)
  hpow : checkRoundPowWith H c3 t3 p.queryPowBits = some (c4, t4)
  hqs : sampleQueryIndicesWith H t4 (p.roundLeaves r) qCount = some (t5, queries)
  hopen : readAndVerifyPrunedOpeningWith H c4 rootIn (p.roundLeaves r) queries
    (if r == 0 then whirRound0Cols p.numCols zookRhoOpt * (2 ^ p.foldingFactor) * 8
     else (2 ^ p.foldingFactor) * 40) p.zkSaltBytes p.mode.leafDomain = some (c5, payloads)
  hfqSz : foldedQueries.size = queries.size
  hfqProps : ∀ i (hi : i < queries.size),
    ∃ (combinedVals : Array GoldilocksExt5) (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
      (if r == 0 then
        ∃ cols baseComb,
          decodeBaseColsLeaf payloads[i]! (whirRound0Cols p.numCols zookRhoOpt) (2 ^ p.foldingFactor) = some cols ∧
          combineBaseColsLeaf (cols.extract 0 p.numCols) batchGamma (2 ^ p.foldingFactor) = some baseComb ∧
          combinedVals = whirRound0CombinedVals p cols baseComb zookRhoOpt
       else
        decodeExt5Leaf payloads[i]! (2 ^ p.foldingFactor) = some combinedVals) ∧
      cosetLeafPoint (p.roundDomain r) (p.roundLeaves r) queries[i]! = some xLeaf ∧
      foldCosetLeaf combinedVals xLeaf roundAlphas = some (foldedVal, foldedPtBase) ∧
      foldedQueries[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal)
  hshift : sampleChallengeExt5With H t5 = some (t6, shiftRand)
  hclOut : GoldilocksExt5.toModel claimOut =
    GoldilocksExt5.toModel claim1 +
    (∑ i : Fin nextOod.size, (GoldilocksExt5.toModel shiftRand) ^ (1 + i.val) *
      GoldilocksExt5.toModel nextOod[i.val].2) +
    (∑ j : Fin foldedQueries.size, (GoldilocksExt5.toModel shiftRand) ^ (1 + nextOod.size + j.val) *
      GoldilocksExt5.toModel foldedQueries[j.val].2)
  hglSz : gluedAdded.size = nextOod.size + foldedQueries.size
  hglOod : ∀ i (hi : i < nextOod.size),
    let sc := (powersExt5 shiftRand (nextOod.size + foldedQueries.size + 1))[1 + i]!
    gluedAdded[i]'(by omega) = { foldStart := foldStart, scalar := sc, point := (nextOod[i]'hi).1 }
  hglQ : ∀ j (hj : j < foldedQueries.size),
    let sc := (powersExt5 shiftRand (nextOod.size + foldedQueries.size + 1))[1 + nextOod.size + j]!
    gluedAdded[nextOod.size + j]'(by omega) =
      { foldStart := foldStart, scalar := sc, point := (foldedQueries[j]'hj).1 }

/-- Final-round (`r = 3`) execution witness extracted from `verifyWhirCoreWith`. -/
structure WhirFinalRoundData (H : WhirHashOracle) (p : WhirParams) (r : ℕ)
    (curIn : TwoCursor) (chIn : V7Challenger) (claimIn : GoldilocksExt5)
    (rootIn : Digest64) (qCount : ℕ) where
  c1 : TwoCursor
  c2 : TwoCursor
  c4 : TwoCursor
  c5 : TwoCursor
  t1 : V7Challenger
  t4 : V7Challenger
  t5 : V7Challenger
  claimOut : GoldilocksExt5
  roundAlphas : Array GoldilocksExt5
  residual : Array GoldilocksExt5
  resBytes : ByteArray
  queries : Array ℕ
  payloads : Array ByteArray
  foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5)
  hsc : runSumcheckRoundsWith H curIn chIn claimIn p.foldingFactor = some (c1, t1, claimOut, roundAlphas)
  hresSz : residual.size = 2 ^ p.logFinalPolyLen
  hresRead : ∃ curs : Fin (2 ^ p.logFinalPolyLen + 1) → TwoCursor,
    curs 0 = c1 ∧ curs (Fin.last _) = c2 ∧
    ∀ i : Fin (2 ^ p.logFinalPolyLen),
      (curs i.castSucc).readFrontExt5 = some (curs i.succ, residual[i.val]'(by omega))
  hresBytes : resBytes = residual.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty
  hpow : checkRoundPowWith H c2 (observeTaggedWith H t1 .whirSumcheck resBytes) p.queryPowBits =
    some (c4, t4)
  hqs : sampleQueryIndicesWith H t4 (p.roundLeaves r) qCount = some (t5, queries)
  hopen : readAndVerifyPrunedOpeningWith H c4 rootIn (p.roundLeaves r) queries
    ((2 ^ p.foldingFactor) * 40) p.zkSaltBytes p.mode.leafDomain = some (c5, payloads)
  hfqSz : foldedQueries.size = queries.size
  hfqProps : ∀ i (hi : i < queries.size),
    ∃ (vals : Array GoldilocksExt5) (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
      decodeExt5Leaf payloads[i]! (2 ^ p.foldingFactor) = some vals ∧
      cosetLeafPoint (p.roundDomain r) (p.roundLeaves r) queries[i]! = some xLeaf ∧
      foldCosetLeaf vals xLeaf roundAlphas = some (foldedVal, foldedPtBase) ∧
      foldedQueries[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal) ∧
      foldedVal = evalUnivariateHorner residual (GoldilocksExt5.embed foldedPtBase)

/-- Terminal sumcheck & evaluation check extracted from `verifyWhirCoreWith`. -/
structure WhirTermData (H : WhirHashOracle) (p : WhirParams)
    (curIn : TwoCursor) (chIn : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimIn : GoldilocksExt5) (baseOodSamples : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5) (allFolds : Array GoldilocksExt5)
    (glued : Array GluedClaim) (residual : Array GoldilocksExt5) where
  cFin : TwoCursor
  tFin : V7Challenger
  claimFin : GoldilocksExt5
  tail : Array GoldilocksExt5
  baseW0 : GoldilocksExt5
  baseW : GoldilocksExt5
  termW : GoldilocksExt5
  resEval : GoldilocksExt5
  hsc : runSumcheckRoundsWith H curIn chIn claimIn p.logFinalPolyLen = some (cFin, tFin, claimFin, tail)
  hfin : cFin.finish = true
  hfullSz : (allFolds ++ tail).size = evalPoint.size
  heq : Cryptix.CertiWHIR.eqEval evalPoint (allFolds ++ tail) = some baseW0
  hbaseW : GoldilocksExt5.toModel baseW =
    GoldilocksExt5.toModel baseW0 +
      ∑ i : Fin baseOodSamples.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
          GoldilocksExt5.toModel
            (Cryptix.CertiWHIR.univariateWeightEval baseOodSamples[i.val].1 (allFolds ++ tail))
  htermW : Cryptix.CertiWHIR.evalGluedWeight (allFolds ++ tail) glued baseW = some termW
  hresEval : Cryptix.CertiWHIR.mleEval residual tail = some resEval
  hcheck : claimFin = termW.mul resEval

private theorem baseW_fold_refines (baseW0 combRand : GoldilocksExt5)
    (baseOodSamples : Array (GoldilocksExt5 × GoldilocksExt5))
    (fullPoint : Array GoldilocksExt5) :
    let combPows := powersExt5 combRand (baseOodSamples.size + 1)
    GoldilocksExt5.toModel
      ((List.range baseOodSamples.size).foldl (fun acc i =>
        acc.add (combPows[1 + i]!.mul
          (univariateWeightEval baseOodSamples[i]!.1 fullPoint))) baseW0) =
    GoldilocksExt5.toModel baseW0 +
      ∑ i : Fin baseOodSamples.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
          GoldilocksExt5.toModel
            (univariateWeightEval baseOodSamples[i.val].1 fullPoint) := by
  intro combPows
  have hcp := powersExt5_refines combRand (baseOodSamples.size + 1)
  have hloop : ∀ (k : ℕ) (hk : k ≤ baseOodSamples.size),
      GoldilocksExt5.toModel
        ((List.range k).foldl (fun acc i =>
          acc.add (combPows[1 + i]!.mul
            (univariateWeightEval baseOodSamples[i]!.1 fullPoint))) baseW0) =
      GoldilocksExt5.toModel baseW0 +
        ∑ i : Fin k,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel
              (univariateWeightEval (baseOodSamples[i.val]'(by omega)).1 fullPoint) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.sum_univ_castSucc]
      change GoldilocksExt5.toModel (_ + combPows[1 + k]! * _) = _
      have hlt : 1 + k < combPows.size := by rw [hcp.1]; omega
      rw [GoldilocksExt5.toModel_add, ih (by omega), GoldilocksExt5.toModel_mul,
        getElem!_pos combPows (1 + k) hlt, hcp.2 (1 + k) hlt,
        getElem!_pos baseOodSamples k (by omega)]
      simp only [Fin.val_castSucc, Fin.val_last, add_assoc]
  exact hloop baseOodSamples.size le_rfl

/-- Extract one intermediate round (`r + 1 ≠ p.numRounds`) from the body of `verifyWhirCoreWith`. -/
private theorem whirCore_interRound_step_extract {H : WhirHashOracle} {p : WhirParams}
    {r qCount : ℕ} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    (hnotFin : (r + 1 == p.numRounds) = false) (hqr : p.queries[r]? = some qCount)
    {cur : TwoCursor} {ch : V7Challenger} {claim : GoldilocksExt5} {curRoot : Digest64}
    {allFolds : Array GoldilocksExt5} {glued : Array GluedClaim} {residual : Array GoldilocksExt5}
    {stepOut : ForInStep (TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
      Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5)}
    (hstep : (do
        let qCount' ← p.queries[r]?
        let logDom := p.roundDomain r
        let logLeaves := p.roundLeaves r
        let (c1, t1, claim1, roundAlphas) ← runSumcheckRoundsWith H cur ch claim p.foldingFactor
        let allFolds1 := allFolds ++ roundAlphas
        let isFinal := r + 1 == p.numRounds
        let (cur2, ch2, nextRoot, nextOod, residual1) ←
          if isFinal then do
            let mut cur' := c1
            let mut resVals := Array.mkEmpty (2 ^ p.logFinalPolyLen)
            let mut resBytes := ByteArray.empty
            for _ in [0:2 ^ p.logFinalPolyLen] do
              let (c2, coeff) ← cur'.readFrontExt5
              cur' := c2
              resVals := resVals.push coeff
              resBytes := GoldilocksExt5.pushBytes resBytes coeff
            pure (cur', observeTaggedWith H t1 .whirSumcheck resBytes, curRoot, #[], resVals)
          else do
            let (c2, nr) ← c1.readFrontDigest64
            let (c3, t3, oods) ← readOodSamplesWith H c2 (t1.observeDigest64 nr) p.oodSamples
            pure (c3, t3, nr, oods, residual)
        let (c4, t4) ← checkRoundPowWith H cur2 ch2 p.queryPowBits
        let (t5, queries) ← sampleQueryIndicesWith H t4 logLeaves qCount'
        let r0Cols := match zookRhoOpt with | some _ => p.numCols + 5 | none => p.numCols
        let payloadBytes := if r == 0 then r0Cols * (2 ^ p.foldingFactor) * 8 else (2 ^ p.foldingFactor) * 40
        let (c5, payloads) ← readAndVerifyPrunedOpeningWith H c4 curRoot logLeaves queries
          payloadBytes p.zkSaltBytes p.mode.leafDomain
        let mut foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5) := Array.mkEmpty queries.size
        for i in [0:queries.size] do
          let qIdx := queries[i]!
          let payload := payloads[i]!
          let combinedVals ←
            if r == 0 then
              let cols ← decodeBaseColsLeaf payload r0Cols (2 ^ p.foldingFactor)
              let witnessCols := cols.extract 0 p.numCols
              let baseComb ← combineBaseColsLeaf witnessCols batchGamma (2 ^ p.foldingFactor)
              match zookRhoOpt with
              | some zookRho =>
                let mut out := Array.mkEmpty (2 ^ p.foldingFactor)
                for u in [0:2 ^ p.foldingFactor] do
                  let maskVal : GoldilocksExt5 :=
                    ⟨(cols[p.numCols]!)[u]!, (cols[p.numCols + 1]!)[u]!, (cols[p.numCols + 2]!)[u]!,
                     (cols[p.numCols + 3]!)[u]!, (cols[p.numCols + 4]!)[u]!⟩
                  out := out.push (baseComb[u]!.add (zookRho.mul maskVal))
                some out
              | none => some baseComb
            else
              decodeExt5Leaf payload (2 ^ p.foldingFactor)
          let xLeaf ← cosetLeafPoint logDom logLeaves qIdx
          let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf roundAlphas
          foldedQueries := foldedQueries.push (GoldilocksExt5.embed foldedPtBase, foldedVal)
        if isFinal then do
          for (foldedPt, foldedVal) in foldedQueries do
            if foldedVal != evalUnivariateHorner residual1 foldedPt then failure
          pure (ForInStep.yield (c5, t5, claim1, curRoot, allFolds1, glued, residual1))
        else do
          let (t6, shiftRand) ← sampleChallengeExt5With H t5
          let totalClaims := nextOod.size + foldedQueries.size
          let shiftPows := powersExt5 shiftRand (totalClaims + 1)
          let foldStart := allFolds1.size
          let mut claim' := claim1
          let mut glued' := glued
          for i in [0:nextOod.size] do
            let (oodPt, oodVal) := nextOod[i]!
            let sc := shiftPows[1 + i]!
            claim' := claim'.add (sc.mul oodVal)
            glued' := glued'.push { foldStart := foldStart, scalar := sc, point := oodPt }
          for j in [0:foldedQueries.size] do
            let (pt, fv) := foldedQueries[j]!
            let sc := shiftPows[1 + nextOod.size + j]!
            claim' := claim'.add (sc.mul fv)
            glued' := glued'.push { foldStart := foldStart, scalar := sc, point := pt }
          pure (ForInStep.yield (c5, t6, claim', nextRoot, allFolds1, glued', residual1))) =
      some stepOut) :
    ∃ (rd : WhirInterRoundData H p r cur ch claim curRoot batchGamma zookRhoOpt qCount
        (allFolds.size + p.foldingFactor)),
      stepOut = ForInStep.yield (rd.c5, rd.t6, rd.claimOut, rd.nextRoot, allFolds ++ rd.roundAlphas,
        glued ++ rd.gluedAdded, residual) := by
  simp only [hqr, opt_bind_some, hnotFin, Bool.false_eq_true, ↓reduceIte] at hstep
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c1, t1, claim1, roundAlphas⟩, hsc, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c2, nr⟩, hr1, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c3, t3, oods⟩, hoods, hstep⟩
  simp only [Option.pure_def, opt_bind_some] at hstep
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c4, t4⟩, hpow, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t5, queries⟩, hqs, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c5, payloads⟩, hopen, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨foldedQueries, hfoldLoop, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t6, shiftRand⟩, hshift, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨claimMid, gluedMid⟩, hgl1, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨claimOut, gluedOut⟩, hgl2, hfin⟩
  simp only [Option.some.injEq] at hfin
  have halSz : roundAlphas.size = p.foldingFactor := (runSumcheckRoundsWith_extract hsc).1
  have hfsEq : (allFolds ++ roundAlphas).size = allFolds.size + p.foldingFactor := by
    rw [Array.size_append, halSz]
  -- Extract foldedQueries via `option_forIn_range_inv`
  have hfoldProps : ∃ (hfqSz : foldedQueries.size = queries.size),
      ∀ i (hi : i < queries.size),
        ∃ (combinedVals : Array GoldilocksExt5) (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
          (if r == 0 then
            ∃ cols baseComb,
              decodeBaseColsLeaf payloads[i]! (whirRound0Cols p.numCols zookRhoOpt) (2 ^ p.foldingFactor) = some cols ∧
              combineBaseColsLeaf (cols.extract 0 p.numCols) batchGamma (2 ^ p.foldingFactor) = some baseComb ∧
              combinedVals = whirRound0CombinedVals p cols baseComb zookRhoOpt
           else
            decodeExt5Leaf payloads[i]! (2 ^ p.foldingFactor) = some combinedVals) ∧
          cosetLeafPoint (p.roundDomain r) (p.roundLeaves r) queries[i]! = some xLeaf ∧
          foldCosetLeaf combinedVals xLeaf roundAlphas = some (foldedVal, foldedPtBase) ∧
          foldedQueries[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal) := by
    let P : (k : Nat) → k ≤ queries.size → Array (GoldilocksExt5 × GoldilocksExt5) → Prop :=
      fun k _ acc =>
        ∃ hsz : acc.size = k,
          ∀ i (hi : i < k),
            ∃ (combinedVals : Array GoldilocksExt5) (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
              (if r == 0 then
                ∃ cols baseComb,
                  decodeBaseColsLeaf payloads[i]! (whirRound0Cols p.numCols zookRhoOpt) (2 ^ p.foldingFactor) = some cols ∧
                  combineBaseColsLeaf (cols.extract 0 p.numCols) batchGamma (2 ^ p.foldingFactor) = some baseComb ∧
                  combinedVals = whirRound0CombinedVals p cols baseComb zookRhoOpt
               else
                decodeExt5Leaf payloads[i]! (2 ^ p.foldingFactor) = some combinedVals) ∧
              cosetLeafPoint (p.roundDomain r) (p.roundLeaves r) queries[i]! = some xLeaf ∧
              foldCosetLeaf combinedVals xLeaf roundAlphas = some (foldedVal, foldedPtBase) ∧
              acc[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal)
    refine option_forIn_range_inv queries.size _ (Array.mkEmpty queries.size) foldedQueries P
      ⟨by simp, fun _ hi => by omega⟩ ?_ hfoldLoop
    intro i hi acc s ⟨hsz, hall⟩ hst
    have hcv : ∃ (combinedVals : Array GoldilocksExt5),
        (if r == 0 then
          ∃ cols baseComb,
            decodeBaseColsLeaf payloads[i]! (whirRound0Cols p.numCols zookRhoOpt) (2 ^ p.foldingFactor) = some cols ∧
            combineBaseColsLeaf (cols.extract 0 p.numCols) batchGamma (2 ^ p.foldingFactor) = some baseComb ∧
            combinedVals = whirRound0CombinedVals p cols baseComb zookRhoOpt
         else
          decodeExt5Leaf payloads[i]! (2 ^ p.foldingFactor) = some combinedVals) ∧
        (do
          let xLeaf ← cosetLeafPoint (p.roundDomain r) (p.roundLeaves r) queries[i]!
          let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf roundAlphas
          pure (ForInStep.yield (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal)))) = some s := by
      by_cases hr0 : (r == 0) = true
      · simp only [hr0, ↓reduceIte] at hst ⊢
        rcases Option.bind_eq_some_iff.mp hst with ⟨cols, hdec, hst⟩
        rcases Option.bind_eq_some_iff.mp hst with ⟨baseComb, hbc, hst⟩
        cases zookRhoOpt with
        | none => exact ⟨baseComb, ⟨cols, baseComb, hdec, hbc, rfl⟩, hst⟩
        | some zookRho =>
          rcases Option.bind_eq_some_iff.mp hst with ⟨out, hout, hst⟩
          have hout' : forIn (m := Option) [0:2 ^ p.foldingFactor]
              (Array.mkEmpty (2 ^ p.foldingFactor))
              (fun u acc => pure (ForInStep.yield (acc.push (baseComb[u]!.add (zookRho.mul
                ⟨(cols[p.numCols]!)[u]!, (cols[p.numCols + 1]!)[u]!,
                 (cols[p.numCols + 2]!)[u]!, (cols[p.numCols + 3]!)[u]!,
                 (cols[p.numCols + 4]!)[u]!⟩))))) = some out := hout
          rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hout'
          exact ⟨out, ⟨cols, baseComb, hdec, hbc, hout'.symm⟩, hst⟩
      · have hr0f := Bool.eq_false_iff.mpr hr0
        simp only [hr0f, Bool.false_eq_true, ↓reduceIte] at hst ⊢
        rcases Option.bind_eq_some_iff.mp hst with ⟨vals, hdec, hst⟩
        exact ⟨vals, hdec, hst⟩
    obtain ⟨combinedVals, hcvP, hst'⟩ := hcv
    rcases Option.bind_eq_some_iff.mp hst' with ⟨xLeaf, hxLeaf, hst'⟩
    rcases Option.bind_eq_some_iff.mp hst' with ⟨⟨foldedVal, foldedPtBase⟩, hfold, hst'⟩
    simp only [Option.pure_def, Option.some.injEq] at hst'
    refine ⟨acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal), hst'.symm, by simp [hsz], ?_⟩
    intro j hj
    by_cases hlt : j < i
    · obtain ⟨cv, xl, fp, fv, h1, h2, h3, h4⟩ := hall j hlt
      exact ⟨cv, xl, fp, fv, h1, h2, h3, by rw [Array.getElem_push_lt (by omega)]; exact h4⟩
    · have hji : j = i := by omega
      subst hji
      refine ⟨combinedVals, xLeaf, foldedPtBase, foldedVal, hcvP, hxLeaf, hfold, ?_⟩
      have hidx : (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal))[j]'(by simp [hsz]) =
          (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal))[acc.size]'(by simp) :=
        array_getElem_congr _ _ _ hsz.symm
      rw [hidx, Array.getElem_push_eq]
  obtain ⟨hfqSz, hfqProps⟩ := hfoldProps
  -- Extract `claimOut` and `gluedAdded`
  let shiftPows := powersExt5 shiftRand (oods.size + foldedQueries.size + 1)
  have hsp := powersExt5_refines shiftRand (oods.size + foldedQueries.size + 1)
  have hgl1P : ∃ (add1 : Array GluedClaim) (ha1Sz : add1.size = oods.size),
      gluedMid = glued ++ add1 ∧
      (∀ i (hi : i < oods.size),
        add1[i]'(by omega) =
          { foldStart := allFolds.size + p.foldingFactor, scalar := shiftPows[1 + i]!,
            point := (oods[i]'hi).1 }) ∧
      GoldilocksExt5.toModel claimMid =
        GoldilocksExt5.toModel claim1 +
          ∑ i : Fin oods.size,
            (GoldilocksExt5.toModel shiftRand) ^ (1 + i.val) *
              GoldilocksExt5.toModel oods[i.val].2 := by
    refine option_forIn_range_inv oods.size _ (claim1, glued) (claimMid, gluedMid)
      (fun k hk s => ∃ (add1 : Array GluedClaim) (haSz : add1.size = k),
        s.2 = glued ++ add1 ∧
        (∀ i (hi : i < k),
          add1[i]'(by omega) =
            { foldStart := allFolds.size + p.foldingFactor, scalar := shiftPows[1 + i]!,
              point := (oods[i]'(by omega)).1 }) ∧
        GoldilocksExt5.toModel s.1 =
          GoldilocksExt5.toModel claim1 +
            ∑ i : Fin k,
              (GoldilocksExt5.toModel shiftRand) ^ (1 + i.val) *
                GoldilocksExt5.toModel (oods[i.val]'(by omega)).2)
      ⟨#[], rfl, by simp, fun _ hi => by omega, by simp⟩ ?_ hgl1
    intro i hi s step ⟨add1, haSz, hglEq, haGet, hcl⟩ hst
    simp only [Option.some.injEq] at hst
    let gNew : GluedClaim :=
      { foldStart := allFolds.size + p.foldingFactor, scalar := shiftPows[1 + i]!,
        point := (oods[i]'hi).1 }
    refine ⟨_, hst.symm, add1.push gNew, by simp [haSz], ?_, ?_, ?_⟩
    · rw [hglEq, ← Array.append_push, hfsEq, getElem!_pos oods i hi]
    · intro j hj
      by_cases hlt : j < i
      · rw [Array.getElem_push_lt (by omega)]; exact haGet j hlt
      · have hji : j = i := by omega
        subst hji
        have hidx : (add1.push gNew)[j]'(by simp [haSz]) = (add1.push gNew)[add1.size]'(by simp) :=
          array_getElem_congr _ _ _ haSz.symm
        rw [hidx, Array.getElem_push_eq]
    · change GoldilocksExt5.toModel (s.1 + shiftPows[1 + i]! * oods[i]!.2) = _
      have hltp : 1 + i < shiftPows.size := by rw [hsp.1]; omega
      rw [GoldilocksExt5.toModel_add, hcl, GoldilocksExt5.toModel_mul,
        getElem!_pos shiftPows (1 + i) hltp, getElem!_pos oods i hi,
        hsp.2 (1 + i) hltp, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, add_assoc]
  obtain ⟨add1, ha1Sz, hglMidEq, ha1Get, hclMid⟩ := hgl1P
  have hgl2P : ∃ (add2 : Array GluedClaim) (ha2Sz : add2.size = foldedQueries.size),
      gluedOut = gluedMid ++ add2 ∧
      (∀ j (hj : j < foldedQueries.size),
        add2[j]'(by omega) =
          { foldStart := allFolds.size + p.foldingFactor, scalar := shiftPows[1 + oods.size + j]!,
            point := (foldedQueries[j]'hj).1 }) ∧
      GoldilocksExt5.toModel claimOut =
        GoldilocksExt5.toModel claimMid +
          ∑ j : Fin foldedQueries.size,
            (GoldilocksExt5.toModel shiftRand) ^ (1 + oods.size + j.val) *
              GoldilocksExt5.toModel foldedQueries[j.val].2 := by
    refine option_forIn_range_inv foldedQueries.size _ (claimMid, gluedMid) (claimOut, gluedOut)
      (fun k hk s => ∃ (add2 : Array GluedClaim) (haSz : add2.size = k),
        s.2 = gluedMid ++ add2 ∧
        (∀ j (hj : j < k),
          add2[j]'(by omega) =
            { foldStart := allFolds.size + p.foldingFactor, scalar := shiftPows[1 + oods.size + j]!,
              point := (foldedQueries[j]'(by omega)).1 }) ∧
        GoldilocksExt5.toModel s.1 =
          GoldilocksExt5.toModel claimMid +
            ∑ j : Fin k,
              (GoldilocksExt5.toModel shiftRand) ^ (1 + oods.size + j.val) *
                GoldilocksExt5.toModel (foldedQueries[j.val]'(by omega)).2)
      ⟨#[], rfl, by simp, fun _ hj => by omega, by simp⟩ ?_ hgl2
    intro j hj s step ⟨add2, haSz, hglEq, haGet, hcl⟩ hst
    simp only [Option.some.injEq] at hst
    let gNew : GluedClaim :=
      { foldStart := allFolds.size + p.foldingFactor, scalar := shiftPows[1 + oods.size + j]!,
        point := (foldedQueries[j]'hj).1 }
    refine ⟨_, hst.symm, add2.push gNew, by simp [haSz], ?_, ?_, ?_⟩
    · rw [hglEq, ← Array.append_push, hfsEq, getElem!_pos foldedQueries j hj]
    · intro l hl
      by_cases hlt : l < j
      · rw [Array.getElem_push_lt (by omega)]; exact haGet l hlt
      · have hlj : l = j := by omega
        subst hlj
        have hidx : (add2.push gNew)[l]'(by simp [haSz]) = (add2.push gNew)[add2.size]'(by simp) :=
          array_getElem_congr _ _ _ haSz.symm
        rw [hidx, Array.getElem_push_eq]
    · change GoldilocksExt5.toModel (s.1 + shiftPows[1 + oods.size + j]! * foldedQueries[j]!.2) = _
      have hltp : 1 + oods.size + j < shiftPows.size := by rw [hsp.1]; omega
      rw [GoldilocksExt5.toModel_add, hcl, GoldilocksExt5.toModel_mul,
        getElem!_pos shiftPows (1 + oods.size + j) hltp, getElem!_pos foldedQueries j hj,
        hsp.2 (1 + oods.size + j) hltp, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, add_assoc]
  obtain ⟨add2, ha2Sz, hglOutEq, ha2Get, hclOut⟩ := hgl2P
  refine ⟨{
    c1 := c1, c2 := c2, c3 := c3, c4 := c4, c5 := c5,
    t1 := t1, t3 := t3, t4 := t4, t5 := t5, t6 := t6,
    claim1 := claim1, claimOut := claimOut, roundAlphas := roundAlphas,
    nextRoot := nr, nextOod := oods, queries := queries, payloads := payloads,
    foldedQueries := foldedQueries, shiftRand := shiftRand,
    gluedAdded := add1 ++ add2,
    hsc := hsc, hroot := hr1, hoods := hoods, hpow := hpow, hqs := hqs, hopen := hopen,
    hfqSz := hfqSz, hfqProps := hfqProps, hshift := hshift,
    hclOut := by rw [hclOut, hclMid],
    hglSz := by rw [Array.size_append, ha1Sz, ha2Sz],
    hglOod := fun i hi => by
      rw [Array.getElem_append_left (by omega)]
      exact ha1Get i hi,
    hglQ := fun j hj => by
      rw [Array.getElem_append_right (by omega)]
      have hsub : oods.size + j - add1.size = j := by omega
      exact (array_getElem_congr add2 _ _ hsub).trans (ha2Get j hj) }, ?_⟩
  rw [← hfin, hglOutEq, hglMidEq, Array.append_assoc]

/-- Extract the final round (`r + 1 = p.numRounds`, `r ≠ 0`) from the body of `verifyWhirCoreWith`. -/
private theorem whirCore_finalRound_step_extract {H : WhirHashOracle} {p : WhirParams}
    {r qCount : ℕ} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    (hrNe0 : (r == 0) = false) (hFin : (r + 1 == p.numRounds) = true) (hqr : p.queries[r]? = some qCount)
    {cur : TwoCursor} {ch : V7Challenger} {claim : GoldilocksExt5} {curRoot : Digest64}
    {allFolds : Array GoldilocksExt5} {glued : Array GluedClaim} {residual : Array GoldilocksExt5}
    {stepOut : ForInStep (TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
      Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5)}
    (hstep : (do
        let qCount' ← p.queries[r]?
        let logDom := p.roundDomain r
        let logLeaves := p.roundLeaves r
        let (c1, t1, claim1, roundAlphas) ← runSumcheckRoundsWith H cur ch claim p.foldingFactor
        let allFolds1 := allFolds ++ roundAlphas
        let isFinal := r + 1 == p.numRounds
        let (cur2, ch2, nextRoot, nextOod, residual1) ←
          if isFinal then do
            let mut cur' := c1
            let mut resVals := Array.mkEmpty (2 ^ p.logFinalPolyLen)
            let mut resBytes := ByteArray.empty
            for _ in [0:2 ^ p.logFinalPolyLen] do
              let (c2, coeff) ← cur'.readFrontExt5
              cur' := c2
              resVals := resVals.push coeff
              resBytes := GoldilocksExt5.pushBytes resBytes coeff
            pure (cur', observeTaggedWith H t1 .whirSumcheck resBytes, curRoot, #[], resVals)
          else do
            let (c2, nr) ← c1.readFrontDigest64
            let (c3, t3, oods) ← readOodSamplesWith H c2 (t1.observeDigest64 nr) p.oodSamples
            pure (c3, t3, nr, oods, residual)
        let (c4, t4) ← checkRoundPowWith H cur2 ch2 p.queryPowBits
        let (t5, queries) ← sampleQueryIndicesWith H t4 logLeaves qCount'
        let r0Cols := match zookRhoOpt with | some _ => p.numCols + 5 | none => p.numCols
        let payloadBytes := if r == 0 then r0Cols * (2 ^ p.foldingFactor) * 8 else (2 ^ p.foldingFactor) * 40
        let (c5, payloads) ← readAndVerifyPrunedOpeningWith H c4 curRoot logLeaves queries
          payloadBytes p.zkSaltBytes p.mode.leafDomain
        let mut foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5) := Array.mkEmpty queries.size
        for i in [0:queries.size] do
          let qIdx := queries[i]!
          let payload := payloads[i]!
          let combinedVals ←
            if r == 0 then
              let cols ← decodeBaseColsLeaf payload r0Cols (2 ^ p.foldingFactor)
              let witnessCols := cols.extract 0 p.numCols
              let baseComb ← combineBaseColsLeaf witnessCols batchGamma (2 ^ p.foldingFactor)
              match zookRhoOpt with
              | some zookRho =>
                let mut out := Array.mkEmpty (2 ^ p.foldingFactor)
                for u in [0:2 ^ p.foldingFactor] do
                  let maskVal : GoldilocksExt5 :=
                    ⟨(cols[p.numCols]!)[u]!, (cols[p.numCols + 1]!)[u]!, (cols[p.numCols + 2]!)[u]!,
                     (cols[p.numCols + 3]!)[u]!, (cols[p.numCols + 4]!)[u]!⟩
                  out := out.push (baseComb[u]!.add (zookRho.mul maskVal))
                some out
              | none => some baseComb
            else
              decodeExt5Leaf payload (2 ^ p.foldingFactor)
          let xLeaf ← cosetLeafPoint logDom logLeaves qIdx
          let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf roundAlphas
          foldedQueries := foldedQueries.push (GoldilocksExt5.embed foldedPtBase, foldedVal)
        if isFinal then do
          for (foldedPt, foldedVal) in foldedQueries do
            if foldedVal != evalUnivariateHorner residual1 foldedPt then failure
          pure (ForInStep.yield (c5, t5, claim1, curRoot, allFolds1, glued, residual1))
        else do
          let (t6, shiftRand) ← sampleChallengeExt5With H t5
          let totalClaims := nextOod.size + foldedQueries.size
          let shiftPows := powersExt5 shiftRand (totalClaims + 1)
          let foldStart := allFolds1.size
          let mut claim' := claim1
          let mut glued' := glued
          for i in [0:nextOod.size] do
            let (oodPt, oodVal) := nextOod[i]!
            let sc := shiftPows[1 + i]!
            claim' := claim'.add (sc.mul oodVal)
            glued' := glued'.push { foldStart := foldStart, scalar := sc, point := oodPt }
          for j in [0:foldedQueries.size] do
            let (pt, fv) := foldedQueries[j]!
            let sc := shiftPows[1 + nextOod.size + j]!
            claim' := claim'.add (sc.mul fv)
            glued' := glued'.push { foldStart := foldStart, scalar := sc, point := pt }
          pure (ForInStep.yield (c5, t6, claim', nextRoot, allFolds1, glued', residual1))) =
      some stepOut) :
    ∃ (rd : WhirFinalRoundData H p r cur ch claim curRoot qCount),
      stepOut = ForInStep.yield (rd.c5, rd.t5, rd.claimOut, curRoot, allFolds ++ rd.roundAlphas, glued, rd.residual) := by
  simp only [hqr, opt_bind_some, hFin, ↓reduceIte, hrNe0, Bool.false_eq_true] at hstep
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c1, t1, claim1, roundAlphas⟩, hsc, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c2, resVals, resBytes⟩, hresLoop, hstep⟩
  simp only [Option.pure_def, opt_bind_some] at hstep
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c4, t4⟩, hpow, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t5, queries⟩, hqs, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c5, payloads⟩, hopen, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨foldedQueries, hfoldLoop, hstep⟩
  rcases Option.bind_eq_some_iff.mp hstep with ⟨_, hcheckLoop, hfin⟩
  simp only [Option.some.injEq] at hfin
  -- Extract residual read loop
  have hresP : ∃ (hsz : resVals.size = 2 ^ p.logFinalPolyLen),
      resBytes = resVals.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty ∧
      ∃ curs : Fin (2 ^ p.logFinalPolyLen + 1) → TwoCursor,
        curs 0 = c1 ∧ curs (Fin.last _) = c2 ∧
        ∀ i : Fin (2 ^ p.logFinalPolyLen),
          (curs i.castSucc).readFrontExt5 = some (curs i.succ, resVals[i.val]'(by omega)) := by
    let P : (k : ℕ) → k ≤ 2 ^ p.logFinalPolyLen → TwoCursor × Array GoldilocksExt5 × ByteArray → Prop :=
      fun k _ s => ∃ hsz : s.2.1.size = k,
        s.2.2 = s.2.1.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty ∧
        ∃ curs : Fin (k + 1) → TwoCursor,
          curs 0 = c1 ∧ curs (Fin.last k) = s.1 ∧
          ∀ i : Fin k,
            (curs i.castSucc).readFrontExt5 = some (curs i.succ, s.2.1[i.val]'(by omega))
    refine option_forIn_range_inv (2 ^ p.logFinalPolyLen) _
      (c1, Array.mkEmpty (2 ^ p.logFinalPolyLen), ByteArray.empty) (c2, resVals, resBytes) P
      ⟨by simp, by simp, fun _ => c1, rfl, rfl, fun i => Fin.elim0 i⟩ ?_ hresLoop
    intro i hi s step ⟨hsz, hbs, curs, hc0, hcL, hst⟩ hm
    rcases Option.bind_eq_some_iff.mp hm with ⟨⟨cNext, coeff⟩, hread, hret⟩
    simp only [Option.pure_def, Option.some.injEq] at hret
    refine ⟨(cNext, s.2.1.push coeff, GoldilocksExt5.pushBytes s.2.2 coeff), hret.symm,
      by simp [hsz], ?_, Fin.snoc curs cNext, by simpa [Fin.snoc] using hc0, by simp [Fin.snoc], ?_⟩
    · rw [Array.foldl_push, hbs]
    · intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have h1 : (Fin.snoc (α := fun _ => TwoCursor) curs cNext) (Fin.last i).castSucc =
            curs (Fin.last i) := Fin.snoc_castSucc (α := fun _ => TwoCursor) cNext curs (Fin.last i)
        have h2 : (Fin.snoc (α := fun _ => TwoCursor) curs cNext) (Fin.last i).succ = cNext :=
          Fin.snoc_last (α := fun _ => TwoCursor) cNext curs
        have hidx : (s.2.1.push coeff)[i]'(by simp [hsz]) = (s.2.1.push coeff)[s.2.1.size]'(by simp) :=
          array_getElem_congr _ _ _ hsz.symm
        simp only [Fin.val_last]
        rw [h1, h2, hcL, hidx, Array.getElem_push_eq]
        exact hread
      · have h1 : (Fin.snoc (α := fun _ => TwoCursor) curs cNext) j'.castSucc.castSucc =
            curs j'.castSucc := Fin.snoc_castSucc (α := fun _ => TwoCursor) cNext curs j'.castSucc
        have h2 : (Fin.snoc (α := fun _ => TwoCursor) curs cNext) j'.castSucc.succ = curs j'.succ := by
          rw [← Fin.castSucc_succ]; exact Fin.snoc_castSucc (α := fun _ => TwoCursor) cNext curs j'.succ
        simp only [Fin.val_castSucc]
        rw [h1, h2, Array.getElem_push_lt (by rw [hsz]; exact j'.isLt)]
        exact hst j'
  obtain ⟨hresSz, hresBs, hresRead⟩ := hresP
  -- Extract foldedQueries check loop
  have hchkAll : ∀ p ∈ foldedQueries.toList, p.2 = evalUnivariateHorner resVals p.1 := by
    rw [← Array.forIn_toList] at hcheckLoop
    have hinv : ∀ (l : List (GoldilocksExt5 × GoldilocksExt5)),
        forIn (m := Option) l () (fun p _ => do
          if p.2 != evalUnivariateHorner resVals p.1 then failure
          pure (ForInStep.yield ())) = some () →
        ∀ p ∈ l, p.2 = evalUnivariateHorner resVals p.1 := by
      intro l
      induction l with
      | nil => intro _ _ hp; cases hp
      | cons a tl ih =>
        intro hf p hp
        simp only [List.forIn_cons] at hf
        by_cases hne : (a.2 != evalUnivariateHorner resVals a.1) = true
        · simp [hne, failure] at hf
        · have heq : a.2 = evalUnivariateHorner resVals a.1 :=
            bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne)
          simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte,
            Option.pure_def, opt_bind_some] at hf
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact heq
          · exact ih hf p hmem
    exact hinv foldedQueries.toList hcheckLoop
  -- Extract foldedQueries values
  have hfoldProps : ∃ (hfqSz : foldedQueries.size = queries.size),
      ∀ i (hi : i < queries.size),
        ∃ (vals : Array GoldilocksExt5) (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
          decodeExt5Leaf payloads[i]! (2 ^ p.foldingFactor) = some vals ∧
          cosetLeafPoint (p.roundDomain r) (p.roundLeaves r) queries[i]! = some xLeaf ∧
          foldCosetLeaf vals xLeaf roundAlphas = some (foldedVal, foldedPtBase) ∧
          foldedQueries[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal) ∧
          foldedVal = evalUnivariateHorner resVals (GoldilocksExt5.embed foldedPtBase) := by
    let P : (k : Nat) → k ≤ queries.size → Array (GoldilocksExt5 × GoldilocksExt5) → Prop :=
      fun k _ acc =>
        ∃ hsz : acc.size = k,
          ∀ i (hi : i < k),
            ∃ (vals : Array GoldilocksExt5) (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
              decodeExt5Leaf payloads[i]! (2 ^ p.foldingFactor) = some vals ∧
              cosetLeafPoint (p.roundDomain r) (p.roundLeaves r) queries[i]! = some xLeaf ∧
              foldCosetLeaf vals xLeaf roundAlphas = some (foldedVal, foldedPtBase) ∧
              acc[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal)
    have hcore := option_forIn_range_inv queries.size _ (Array.mkEmpty queries.size) foldedQueries P
      ⟨by simp, fun _ hi => by omega⟩ (fun i hi acc s ⟨hsz, hall⟩ hst => by
        rcases Option.bind_eq_some_iff.mp hst with ⟨vals, hdec, hst⟩
        rcases Option.bind_eq_some_iff.mp hst with ⟨xLeaf, hxLeaf, hst⟩
        rcases Option.bind_eq_some_iff.mp hst with ⟨⟨foldedVal, foldedPtBase⟩, hfold, hst⟩
        simp only [Option.some.injEq] at hst
        refine ⟨acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal), hst.symm, by simp [hsz], ?_⟩
        intro j hj
        by_cases hlt : j < i
        · obtain ⟨vs, xl, fp, fv, h1, h2, h3, h4⟩ := hall j hlt
          exact ⟨vs, xl, fp, fv, h1, h2, h3, by rw [Array.getElem_push_lt (by omega)]; exact h4⟩
        · have hji : j = i := by omega
          subst hji
          refine ⟨vals, xLeaf, foldedPtBase, foldedVal, hdec, hxLeaf, hfold, ?_⟩
          have hidx : (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal))[j]'(by simp [hsz]) =
              (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal))[acc.size]'(by simp) :=
            array_getElem_congr _ _ _ hsz.symm
          rw [hidx, Array.getElem_push_eq]) hfoldLoop
    obtain ⟨hfqSz, hall⟩ := hcore
    refine ⟨hfqSz, fun i hi => ?_⟩
    obtain ⟨vals, xLeaf, fp, fv, h1, h2, h3, h4⟩ := hall i hi
    have hmem : (GoldilocksExt5.embed fp, fv) ∈ foldedQueries.toList := by
      rw [← h4]; exact Array.getElem_mem_toList (by omega)
    exact ⟨vals, xLeaf, fp, fv, h1, h2, h3, h4, hchkAll _ hmem⟩
  obtain ⟨hfqSz, hfqProps⟩ := hfoldProps
  exact ⟨{
    c1 := c1, c2 := c2, c4 := c4, c5 := c5, t1 := t1, t4 := t4, t5 := t5,
    claimOut := claim1, roundAlphas := roundAlphas, residual := resVals, resBytes := resBytes,
    queries := queries, payloads := payloads, foldedQueries := foldedQueries,
    hsc := hsc, hresSz := hresSz, hresRead := hresRead, hresBytes := hresBs,
    hpow := hpow, hqs := hqs, hopen := hopen, hfqSz := hfqSz, hfqProps := hfqProps }, hfin.symm⟩

/-- **Full 4-Round + Terminal Sumcheck Extraction (`verifyWhirCoreWith_full4_extract` — `P0-1`):**
Unpacks ALL 4 WHIR rounds `r = 0, 1, 2, 3`, the residual polynomial, ALL glued weight claims,
the terminal `p.logFinalPolyLen` sumcheck rounds, `cFin.finish = true`, `termW`, `resEval`,
and `claimFin = termW.mul resEval` directly from `verifyWhirCoreWith = true` when `p.numRounds = 4`! -/
theorem verifyWhirCoreWith_full4_extract {H : WhirHashOracle} {p : WhirParams}
    {curInit : TwoCursor} {chInit : V7Challenger} {evalPoint : Array GoldilocksExt5}
    {claimInit : GoldilocksExt5} {root0 : Digest64} {batchGamma : GoldilocksExt5}
    {baseOodSamples : Array (GoldilocksExt5 × GoldilocksExt5)} {combRand : GoldilocksExt5}
    {zookRhoOpt : Option GoldilocksExt5}
    (hrounds : p.numRounds = 4) {q0 q1 q2 q3 : ℕ}
    (hq0 : p.queries[0]? = some q0) (hq1 : p.queries[1]? = some q1)
    (hq2 : p.queries[2]? = some q2) (hq3 : p.queries[3]? = some q3)
    (hacc : Cryptix.CertiWHIR.verifyWhirCoreWith H p curInit chInit evalPoint claimInit root0
      batchGamma baseOodSamples combRand zookRhoOpt = true) :
    ∃ (rd0 : WhirInterRoundData H p 0 curInit chInit claimInit root0 batchGamma zookRhoOpt q0
          p.foldingFactor)
      (rd1 : WhirInterRoundData H p 1 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot batchGamma zookRhoOpt q1
          (p.foldingFactor + p.foldingFactor))
      (rd2 : WhirInterRoundData H p 2 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot batchGamma zookRhoOpt q2
          (p.foldingFactor + p.foldingFactor + p.foldingFactor))
      (rd3 : WhirFinalRoundData H p 3 rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot q3)
      (_td : WhirTermData H p rd3.c5 rd3.t5 evalPoint rd3.claimOut baseOodSamples combRand
          (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
          ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual),
      True := by
  unfold Cryptix.CertiWHIR.verifyWhirCoreWith at hacc
  rw [Option.isSome_iff_exists] at hacc
  obtain ⟨_, hrun⟩ := hacc
  rcases Option.bind_eq_some_iff.mp hrun with ⟨stAfter, hforRounds, hterm⟩
  rw [range_zero_forIn_eq_list, show List.range p.numRounds = [0, 1, 2, 3] by rw [hrounds]; rfl] at hforRounds
  simp only [List.forIn_cons, List.forIn_nil] at hforRounds
  rcases Option.bind_eq_some_iff.mp hforRounds with ⟨step0, hstep0, hforRounds⟩
  obtain ⟨rd0, rfl⟩ := whirCore_interRound_step_extract
    (beq_false_of_ne (by omega : 0 + 1 ≠ p.numRounds)) hq0 hstep0
  simp only [Array.empty_append] at hforRounds ⊢
  rcases Option.bind_eq_some_iff.mp hforRounds with ⟨step1, hstep1, hforRounds⟩
  obtain ⟨rd1', rfl⟩ := whirCore_interRound_step_extract
    (beq_false_of_ne (by omega : 1 + 1 ≠ p.numRounds)) hq1 hstep1
  have hal0Sz : rd0.roundAlphas.size = p.foldingFactor := (runSumcheckRoundsWith_extract rd0.hsc).1
  have hal1Sz : rd1'.roundAlphas.size = p.foldingFactor := (runSumcheckRoundsWith_extract rd1'.hsc).1
  rcases Option.bind_eq_some_iff.mp hforRounds with ⟨step2, hstep2, hforRounds⟩
  obtain ⟨rd2', rfl⟩ := whirCore_interRound_step_extract
    (beq_false_of_ne (by omega : 2 + 1 ≠ p.numRounds)) hq2 hstep2
  have hsz01 : (rd0.roundAlphas ++ rd1'.roundAlphas).size = p.foldingFactor + p.foldingFactor := by
    rw [Array.size_append]; omega
  rcases Option.bind_eq_some_iff.mp hforRounds with ⟨step3, hstep3, hforRounds⟩
  obtain ⟨rd3, rfl⟩ := whirCore_finalRound_step_extract rfl (beq_iff_eq.mpr (by omega)) hq3 hstep3
  simp only [Option.pure_def, Option.some.injEq] at hforRounds
  subst hforRounds
  -- Peel Terminal Sumcheck & Final Evaluation Check
  rcases Option.bind_eq_some_iff.mp hterm with ⟨⟨cFin, tFin, claimFin, tail⟩, hscFin, hterm⟩
  by_cases hfinB : (!cFin.finish) = true
  · simp [hfinB, failure] at hterm
  · have hfinT : cFin.finish = true := by
      have hf := Bool.eq_false_iff.mpr hfinB; simp at hf; exact hf
    simp only [hfinT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hterm
    by_cases hszB : (((((rd0.roundAlphas ++ rd1'.roundAlphas) ++ rd2'.roundAlphas) ++ rd3.roundAlphas) ++ tail).size !=
        evalPoint.size) = true
    · rw [ite_eq_left hszB] at hterm; cases hterm
    · have hfullSz : ((((rd0.roundAlphas ++ rd1'.roundAlphas) ++ rd2'.roundAlphas) ++ rd3.roundAlphas) ++ tail).size =
          evalPoint.size := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hszB)
      rw [ite_eq_right hszB] at hterm
      rcases Option.bind_eq_some_iff.mp hterm with ⟨baseW0, heqW, hterm⟩
      rcases Option.bind_eq_some_iff.mp hterm with ⟨baseW, hbaseLoop, hterm⟩
      rcases Option.bind_eq_some_iff.mp hterm with ⟨termW, htermW, hterm⟩
      rcases Option.bind_eq_some_iff.mp hterm with ⟨resEval, hresEval, hterm⟩
      by_cases hchkB : (claimFin != termW.mul resEval) = true
      · rw [ite_eq_left hchkB] at hterm; cases hterm
      · have hchkEq : claimFin = termW.mul resEval :=
          bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hchkB)
        rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hbaseLoop
        have hbaseRef : GoldilocksExt5.toModel baseW =
            GoldilocksExt5.toModel baseW0 +
              ∑ i : Fin baseOodSamples.size,
                (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
                  GoldilocksExt5.toModel
                    (univariateWeightEval baseOodSamples[i.val].1
                      ((((rd0.roundAlphas ++ rd1'.roundAlphas) ++ rd2'.roundAlphas) ++ rd3.roundAlphas) ++ tail)) := by
          rw [← hbaseLoop]
          exact baseW_fold_refines baseW0 combRand baseOodSamples _
        -- Cast `rd0`, `rd1'`, `rd2'` to the exact arithmetic `foldStart` indices (`k`, `k + k`, `k + k + k`)
        have hcast : ∀ {n0 n1 n2 : ℕ} (h0 : (#[] : Array GoldilocksExt5).size + p.foldingFactor = n0)
            (h1 : rd0.roundAlphas.size = n1)
            (h2 : (rd0.roundAlphas ++ rd1'.roundAlphas).size = n2),
            ∃ (r0 : WhirInterRoundData H p 0 curInit chInit claimInit root0 batchGamma zookRhoOpt q0 n0)
              (r1 : WhirInterRoundData H p 1 r0.c5 r0.t6 r0.claimOut r0.nextRoot batchGamma zookRhoOpt q1
                (n1 + p.foldingFactor))
              (r2 : WhirInterRoundData H p 2 r1.c5 r1.t6 r1.claimOut r1.nextRoot batchGamma zookRhoOpt q2
                (n2 + p.foldingFactor))
              (r3 : WhirFinalRoundData H p 3 r2.c5 r2.t6 r2.claimOut r2.nextRoot q3)
              (td : WhirTermData H p r3.c5 r3.t5 evalPoint r3.claimOut baseOodSamples combRand
                  (((r0.roundAlphas ++ r1.roundAlphas) ++ r2.roundAlphas) ++ r3.roundAlphas)
                  ((r0.gluedAdded ++ r1.gluedAdded) ++ r2.gluedAdded) r3.residual),
              True := by
          intro n0 n1 n2 h0 h1 h2
          subst h0 h1 h2
          exact ⟨rd0, rd1', rd2', rd3, {
            cFin := cFin, tFin := tFin, claimFin := claimFin, tail := tail,
            baseW0 := baseW0, baseW := baseW, termW := termW, resEval := resEval,
            hsc := hscFin, hfin := hfinT, hfullSz := hfullSz, heq := heqW,
            hbaseW := hbaseRef, htermW := htermW, hresEval := hresEval, hcheck := hchkEq }, trivial⟩
        obtain ⟨r0, r1, r2, r3, td, _⟩ := hcast (Nat.zero_add p.foldingFactor) hal0Sz hsz01
        exact ⟨r0, r1, r2, r3, td, trivial⟩

/-! ## 8. Generalized `R`-Round Extraction (`R ≥ 2`) & Option D2 Cert-Match Lemmas -/

/-- Named inductive chain of `rem` consecutive intermediate WHIR rounds starting at round index `r`,
avoiding giant nested tuple chains for `R ∈ {4, 5, 6}`! -/
inductive WhirInterChain (H : WhirHashOracle) (p : WhirParams)
    (batchGamma : GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5)
    (qAt : ℕ → ℕ) :
    (r rem : ℕ) → TwoCursor → V7Challenger → GoldilocksExt5 → Digest64 →
    Array GoldilocksExt5 → Array GluedClaim →
    TwoCursor → V7Challenger → GoldilocksExt5 → Digest64 →
    Array GoldilocksExt5 → Array GluedClaim → Type where
  | nil {r cur ch claim root allFolds glued} :
      WhirInterChain H p batchGamma zookRhoOpt qAt r 0
        cur ch claim root allFolds glued cur ch claim root allFolds glued
  | cons {r rem cur ch claim root allFolds glued curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd}
      (rd : WhirInterRoundData H p r cur ch claim root batchGamma zookRhoOpt (qAt r)
        (allFolds.size + p.foldingFactor))
      (rest : WhirInterChain H p batchGamma zookRhoOpt qAt (r + 1) rem
        rd.c5 rd.t6 rd.claimOut rd.nextRoot (allFolds ++ rd.roundAlphas) (glued ++ rd.gluedAdded)
        curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd) :
      WhirInterChain H p batchGamma zookRhoOpt qAt r (rem + 1)
        cur ch claim root allFolds glued curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd

/-- Named full-core execution witness for ANY `R = p.numRounds ≥ 2` WHIR rounds + terminal sumcheck. -/
structure WhirCoreExtractGen (H : WhirHashOracle) (p : WhirParams)
    (curInit : TwoCursor) (chInit : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimInit : GoldilocksExt5) (root0 : Digest64) (batchGamma : GoldilocksExt5)
    (baseOodSamples : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
    (zookRhoOpt : Option GoldilocksExt5) (qAt : ℕ → ℕ) where
  curMid : TwoCursor
  chMid : V7Challenger
  claimMid : GoldilocksExt5
  rootMid : Digest64
  foldsMid : Array GoldilocksExt5
  gluedMid : Array GluedClaim
  inter : WhirInterChain H p batchGamma zookRhoOpt qAt 0 (p.numRounds - 1)
    curInit chInit claimInit root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid
  rdFin : WhirFinalRoundData H p (p.numRounds - 1) curMid chMid claimMid rootMid (qAt (p.numRounds - 1))
  td : WhirTermData H p rdFin.c5 rdFin.t5 evalPoint rdFin.claimOut baseOodSamples combRand
    (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual

private theorem list_range_eq_range'_append {n : ℕ} (hn : 1 ≤ n) :
    List.range n = List.range' 0 (n - 1) ++ [n - 1] := by
  have h1 : n = (n - 1) + 1 := by omega
  conv_lhs => rw [h1, List.range_succ]
  congr 1
  exact List.range_eq_range'

private theorem whirCore_forIn_peel {H : WhirHashOracle} {p : WhirParams}
    {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5} {qAt : ℕ → ℕ}
    {body : ℕ → TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
      Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5 →
      Option (ForInStep (TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
        Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5))}
    (hStepInter : ∀ r cur ch claim root allFolds glued res stepOut,
      r + 1 ≠ p.numRounds → r < p.numRounds →
      body r (cur, ch, claim, root, allFolds, glued, res) = some stepOut →
      ∃ rd : WhirInterRoundData H p r cur ch claim root batchGamma zookRhoOpt (qAt r)
          (allFolds.size + p.foldingFactor),
        stepOut = .yield (rd.c5, rd.t6, rd.claimOut, rd.nextRoot,
          allFolds ++ rd.roundAlphas, glued ++ rd.gluedAdded, res))
    (hStepFin : ∀ cur ch claim root allFolds glued res stepOut,
      body (p.numRounds - 1) (cur, ch, claim, root, allFolds, glued, res) = some stepOut →
      ∃ rdFin : WhirFinalRoundData H p (p.numRounds - 1) cur ch claim root (qAt (p.numRounds - 1)),
        stepOut = .yield (rdFin.c5, rdFin.t5, rdFin.claimOut, root,
          allFolds ++ rdFin.roundAlphas, glued, rdFin.residual))
    {stAfter : TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
      Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5} :
    ∀ (rem r : ℕ) (cur : TwoCursor) (ch : V7Challenger) (claim : GoldilocksExt5)
      (root : Digest64) (allFolds : Array GoldilocksExt5) (glued : Array GluedClaim)
      (res : Array GoldilocksExt5),
      r + rem = p.numRounds - 1 →
      forIn (m := Option) (List.range' r rem ++ [p.numRounds - 1])
        (cur, ch, claim, root, allFolds, glued, res) body = some stAfter →
      ∃ (curMid : TwoCursor) (chMid : V7Challenger) (claimMid : GoldilocksExt5) (rootMid : Digest64)
        (foldsMid : Array GoldilocksExt5) (gluedMid : Array GluedClaim),
        Nonempty (WhirInterChain H p batchGamma zookRhoOpt qAt r rem
          cur ch claim root allFolds glued curMid chMid claimMid rootMid foldsMid gluedMid) ∧
        ∃ (rdFin : WhirFinalRoundData H p (p.numRounds - 1) curMid chMid claimMid rootMid
            (qAt (p.numRounds - 1))),
          stAfter = (rdFin.c5, rdFin.t5, rdFin.claimOut, rootMid,
            foldsMid ++ rdFin.roundAlphas, gluedMid, rdFin.residual) := by
  intro rem
  induction rem with
  | zero =>
    intro r cur ch claim root allFolds glued res _ hfor
    simp only [List.range'_zero, List.nil_append, List.forIn_cons, List.forIn_nil] at hfor
    rcases Option.bind_eq_some_iff.mp hfor with ⟨stepOut, hstep, hret⟩
    obtain ⟨rdFin, rfl⟩ := hStepFin cur ch claim root allFolds glued res stepOut hstep
    simp only [Option.pure_def, Option.some.injEq] at hret
    exact ⟨cur, ch, claim, root, allFolds, glued, ⟨.nil⟩, rdFin, hret.symm⟩
  | succ rem ih =>
    intro r cur ch claim root allFolds glued res hsum hfor
    simp only [List.range'_succ, List.cons_append, List.forIn_cons] at hfor
    rcases Option.bind_eq_some_iff.mp hfor with ⟨stepOut, hstep, hrest⟩
    obtain ⟨rd, rfl⟩ := hStepInter r cur ch claim root allFolds glued res stepOut
      (by omega) (by omega) hstep
    obtain ⟨curMid, chMid, claimMid, rootMid, foldsMid, gluedMid, ⟨chain⟩, rdFin, hst⟩ :=
      ih (r + 1) rd.c5 rd.t6 rd.claimOut rd.nextRoot (allFolds ++ rd.roundAlphas)
        (glued ++ rd.gluedAdded) res (by omega) hrest
    exact ⟨curMid, chMid, claimMid, rootMid, foldsMid, gluedMid, ⟨.cons rd chain⟩, rdFin, hst⟩

/-- **Generalized `R`-Round + Terminal Sumcheck Extraction (`verifyWhirCoreWith_fullR_extract`):**
Works uniformly for ANY `p.numRounds ≥ 2` (in particular `R ∈ {4, 5, 6}`) with ZERO tuple blowup! -/
theorem verifyWhirCoreWith_fullR_extract {H : WhirHashOracle} {p : WhirParams}
    {curInit : TwoCursor} {chInit : V7Challenger} {evalPoint : Array GoldilocksExt5}
    {claimInit : GoldilocksExt5} {root0 : Digest64} {batchGamma : GoldilocksExt5}
    {baseOodSamples : Array (GoldilocksExt5 × GoldilocksExt5)} {combRand : GoldilocksExt5}
    {zookRhoOpt : Option GoldilocksExt5} {qAt : ℕ → ℕ}
    (hge2 : 2 ≤ p.numRounds)
    (hq : ∀ r < p.numRounds, p.queries[r]? = some (qAt r))
    (hacc : Cryptix.CertiWHIR.verifyWhirCoreWith H p curInit chInit evalPoint claimInit root0
      batchGamma baseOodSamples combRand zookRhoOpt = true) :
    Nonempty (WhirCoreExtractGen H p curInit chInit evalPoint claimInit root0 batchGamma
      baseOodSamples combRand zookRhoOpt qAt) := by
  unfold Cryptix.CertiWHIR.verifyWhirCoreWith at hacc
  rw [Option.isSome_iff_exists] at hacc
  obtain ⟨_, hrun⟩ := hacc
  rcases Option.bind_eq_some_iff.mp hrun with ⟨stAfter, hforRounds, hterm⟩
  rw [range_zero_forIn_eq_list, list_range_eq_range'_append (by omega)] at hforRounds
  obtain ⟨curMid, chMid, claimMid, rootMid, foldsMid, gluedMid, ⟨inter⟩, rdFin, hstAfter⟩ :=
    whirCore_forIn_peel
      (fun r _ _ _ _ _ _ _ _ hne hlt hstep =>
        whirCore_interRound_step_extract (beq_false_of_ne hne) (hq r hlt) hstep)
      (fun _ _ _ _ _ _ _ _ hstep =>
        whirCore_finalRound_step_extract
          (beq_false_of_ne (by omega : p.numRounds - 1 ≠ 0))
          (beq_iff_eq.mpr (by omega))
          (hq (p.numRounds - 1) (by omega)) hstep)
      (p.numRounds - 1) 0 curInit chInit claimInit root0 #[] #[] #[] (by omega) hforRounds
  subst hstAfter
  -- Peel Terminal Sumcheck & Final Evaluation Check
  rcases Option.bind_eq_some_iff.mp hterm with ⟨⟨cFin, tFin, claimFin, tail⟩, hscFin, hterm⟩
  by_cases hfinB : (!cFin.finish) = true
  · simp [hfinB, failure] at hterm
  · have hfinT : cFin.finish = true := by
      have hf := Bool.eq_false_iff.mpr hfinB; simp at hf; exact hf
    simp only [hfinT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hterm
    by_cases hszB : (((foldsMid ++ rdFin.roundAlphas) ++ tail).size != evalPoint.size) = true
    · rw [ite_eq_left hszB] at hterm; cases hterm
    · have hfullSz : ((foldsMid ++ rdFin.roundAlphas) ++ tail).size = evalPoint.size :=
        bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hszB)
      rw [ite_eq_right hszB] at hterm
      rcases Option.bind_eq_some_iff.mp hterm with ⟨baseW0, heqW, hterm⟩
      rcases Option.bind_eq_some_iff.mp hterm with ⟨baseW, hbaseLoop, hterm⟩
      rcases Option.bind_eq_some_iff.mp hterm with ⟨termW, htermW, hterm⟩
      rcases Option.bind_eq_some_iff.mp hterm with ⟨resEval, hresEval, hterm⟩
      by_cases hchkB : (claimFin != termW.mul resEval) = true
      · rw [ite_eq_left hchkB] at hterm; cases hterm
      · have hchkEq : claimFin = termW.mul resEval :=
          bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hchkB)
        rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hbaseLoop
        have hbaseRef : GoldilocksExt5.toModel baseW =
            GoldilocksExt5.toModel baseW0 +
              ∑ i : Fin baseOodSamples.size,
                (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
                  GoldilocksExt5.toModel
                    (univariateWeightEval baseOodSamples[i.val].1
                      ((foldsMid ++ rdFin.roundAlphas) ++ tail)) := by
          rw [← hbaseLoop]
          exact baseW_fold_refines baseW0 combRand baseOodSamples _
        exact ⟨{
          curMid := curMid, chMid := chMid, claimMid := claimMid, rootMid := rootMid,
          foldsMid := foldsMid, gluedMid := gluedMid, inter := inter, rdFin := rdFin,
          td := {
            cFin := cFin, tFin := tFin, claimFin := claimFin, tail := tail,
            baseW0 := baseW0, baseW := baseW, termW := termW, resEval := resEval,
            hsc := hscFin, hfin := hfinT, hfullSz := hfullSz, heq := heqW,
            hbaseW := hbaseRef, htermW := htermW, hresEval := hresEval, hcheck := hchkEq } }⟩

/-- Option D2 executable cert-to-MCA exact match lemmas (`checkOK = true ∧ FullQrom259OK`). -/
theorem hop4V7JCert_exec_matches (mode : WhirMode) :
    let exec := Cryptix.CertiWHIR.hop4V7JCert mode
    let mca := match mode with
      | .zk => hop4V7JZkWhirLadder
      | .transparent => hop4V7JTransWhirLadder
    toMcaLadderCert exec = mca ∧ exec.checkOK = true ∧ mca.FullQrom259OK := by
  cases mode with
  | zk => exact ⟨rfl, Cryptix.CertiWHIR.hop4V7JCert_zk_ok, hop4V7JZkWhirLadder_fullQrom259_ok⟩
  | transparent =>
    exact ⟨rfl, Cryptix.CertiWHIR.hop4V7JCert_transparent_ok, hop4V7JTransWhirLadder_fullQrom259_ok⟩

theorem hop4Cdhz25Cert_exec_matches (mode : WhirMode) :
    let exec := Cryptix.CertiWHIR.hop4Cdhz25Cert mode
    let mca := match mode with
      | .zk => hop4Cdhz25ZkWhirLadder
      | .transparent => hop4Cdhz25TransWhirLadder
    toMcaLadderCert exec = mca ∧ exec.checkOK = true ∧ mca.FullQrom259OK := by
  cases mode with
  | zk => exact ⟨rfl, Cryptix.CertiWHIR.hop4Cdhz25Cert_zk_ok, hop4Cdhz25ZkWhirLadder_fullQrom259_ok⟩
  | transparent =>
    exact ⟨rfl, Cryptix.CertiWHIR.hop4Cdhz25Cert_transparent_ok, hop4Cdhz25TransWhirLadder_fullQrom259_ok⟩

theorem hop3V7J1ShCert_exec_matches :
    toMcaLadderCert Cryptix.CertiWHIR.hop3V7J1ShCert = hop3V7J1ShWhirLadder ∧
    Cryptix.CertiWHIR.hop3V7J1ShCert.checkOK = true ∧ hop3V7J1ShWhirLadder.FullQrom259OK :=
  ⟨rfl, Cryptix.CertiWHIR.hop3V7J1ShCert_ok, hop3V7J1ShWhirLadder_fullQrom259_ok⟩

theorem hop3V7J5ShCert_exec_matches :
    toMcaLadderCert Cryptix.CertiWHIR.hop3V7J5ShCert = hop3V7J5ShWhirLadder ∧
    Cryptix.CertiWHIR.hop3V7J5ShCert.checkOK = true ∧ hop3V7J5ShWhirLadder.FullQrom259OK :=
  ⟨rfl, Cryptix.CertiWHIR.hop3V7J5ShCert_ok, hop3V7J5ShWhirLadder_fullQrom259_ok⟩

theorem hop3V7J5ShB4Cert_exec_matches :
    toMcaLadderCert Cryptix.CertiWHIR.hop3V7J5ShB4Cert = hop3V7J5ShB4WhirLadder ∧
    Cryptix.CertiWHIR.hop3V7J5ShB4Cert.checkOK = true ∧ hop3V7J5ShB4WhirLadder.FullQrom259OK :=
  ⟨rfl, Cryptix.CertiWHIR.hop3V7J5ShB4Cert_ok, hop3V7J5ShB4WhirLadder_fullQrom259_ok⟩

theorem hop3V7J8ShCert_exec_matches :
    toMcaLadderCert Cryptix.CertiWHIR.hop3V7J8ShCert = hop3V7J8ShWhirLadder ∧
    Cryptix.CertiWHIR.hop3V7J8ShCert.checkOK = true ∧ hop3V7J8ShWhirLadder.FullQrom259OK :=
  ⟨rfl, Cryptix.CertiWHIR.hop3V7J8ShCert_ok, hop3V7J8ShWhirLadder_fullQrom259_ok⟩

theorem hop3V7J8ShB4Cert_exec_matches :
    toMcaLadderCert Cryptix.CertiWHIR.hop3V7J8ShB4Cert = hop3V7J8ShB4WhirLadder ∧
    Cryptix.CertiWHIR.hop3V7J8ShB4Cert.checkOK = true ∧ hop3V7J8ShB4WhirLadder.FullQrom259OK :=
  ⟨rfl, Cryptix.CertiWHIR.hop3V7J8ShB4Cert_ok, hop3V7J8ShB4WhirLadder_fullQrom259_ok⟩

theorem hop4V7JM23ZkCert_exec_matches :
    toMcaLadderCert Cryptix.CertiWHIR.hop4V7JM23ZkCert = hop4V7JM23ZkWhirLadder ∧
    Cryptix.CertiWHIR.hop4V7JM23ZkCert.checkOK = true ∧
    hop4V7JM23ZkWhirLadder.FullQromWeight259OK :=
  ⟨rfl, Cryptix.CertiWHIR.hop4V7JM23ZkCert_ok, hop4V7JM23ZkWhirLadder_fullQromWeight259_ok⟩

theorem hop4Cdhz25M23ZkCert_exec_matches :
    toMcaLadderCert Cryptix.CertiWHIR.hop4Cdhz25M23ZkCert = hop4Cdhz25M23ZkWhirLadder ∧
    Cryptix.CertiWHIR.hop4Cdhz25M23ZkCert.checkOK = true ∧
    hop4Cdhz25M23ZkWhirLadder.FullQromWeight259OK :=
  ⟨rfl, Cryptix.CertiWHIR.hop4Cdhz25M23ZkCert_ok, hop4Cdhz25M23ZkWhirLadder_fullQromWeight259_ok⟩

theorem hop4V7JM23TransCert_exec_matches :
    toMcaLadderCert Cryptix.CertiWHIR.hop4V7JM23TransCert = hop4V7JM23TransWhirLadder ∧
    Cryptix.CertiWHIR.hop4V7JM23TransCert.checkOK = true ∧
    hop4V7JM23TransWhirLadder.FullQrom259OK :=
  ⟨rfl, Cryptix.CertiWHIR.hop4V7JM23TransCert_ok, hop4V7JM23TransWhirLadder_fullQrom259_ok⟩

theorem hop4Cdhz25M23TransCert_exec_matches :
    toMcaLadderCert Cryptix.CertiWHIR.hop4Cdhz25M23TransCert = hop4Cdhz25M23TransWhirLadder ∧
    Cryptix.CertiWHIR.hop4Cdhz25M23TransCert.checkOK = true ∧
    hop4Cdhz25M23TransWhirLadder.FullQrom259OK :=
  ⟨rfl, Cryptix.CertiWHIR.hop4Cdhz25M23TransCert_ok, hop4Cdhz25M23TransWhirLadder_fullQrom259_ok⟩

/-! ## 9. Full `R`-Round Extraction for `verifyWhirZkWithWeightWith ... (some em)` (`F9 05`) -/

/-- Terminal sumcheck & extra-mask weight evaluation check extracted from
`verifyWhirZkWithWeightWith ... (some em)`. -/
structure WhirTermWeightData (H : WhirHashOracle) (p : WhirParams)
    (em : ExtraMaskOpening) (betaMask : GoldilocksExt5)
    (curIn : TwoCursor) (chIn : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimIn : GoldilocksExt5) (baseOodSamples : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5) (allFolds : Array GoldilocksExt5)
    (glued : Array GluedClaim) (residual : Array GoldilocksExt5) where
  cFin : TwoCursor
  tFin : V7Challenger
  claimFin : GoldilocksExt5
  tail : Array GoldilocksExt5
  baseW0 : GoldilocksExt5
  sparseW : GoldilocksExt5
  baseW : GoldilocksExt5
  termW : GoldilocksExt5
  resEval : GoldilocksExt5
  hsc : runSumcheckRoundsWith H curIn chIn claimIn p.logFinalPolyLen = some (cFin, tFin, claimFin, tail)
  hfin : cFin.finish = true
  hfullSz : (allFolds ++ tail).size = evalPoint.size
  heq : Cryptix.CertiWHIR.eqEval evalPoint (allFolds ++ tail) = some baseW0
  hsparse : Cryptix.CertiWHIR.evalMsbSparseWeight em.msbWeights (allFolds ++ tail) = some sparseW
  hbaseW : GoldilocksExt5.toModel baseW =
    GoldilocksExt5.toModel baseW0 +
      GoldilocksExt5.toModel betaMask * GoldilocksExt5.toModel sparseW +
      ∑ i : Fin baseOodSamples.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
          GoldilocksExt5.toModel
            (Cryptix.CertiWHIR.univariateWeightEval baseOodSamples[i.val].1 (allFolds ++ tail))
  htermW : Cryptix.CertiWHIR.evalGluedWeight (allFolds ++ tail) glued baseW = some termW
  hresEval : Cryptix.CertiWHIR.mleEval residual tail = some resEval
  hcheck : claimFin = termW.mul resEval

/-- Full execution witness for `verifyWhirZkWithWeightWith H p evalPoint targets (some em) proof`
across ANY `R = p.zkExtParams.numRounds ≥ 2` WHIR rounds + terminal sumcheck. -/
structure WhirZkWithWeightExtractGen (H : WhirHashOracle) (p : WhirParams)
    (evalPoint targets : Array GoldilocksExt5) (em : ExtraMaskOpening)
    (proof : ByteArray) (root0 : Digest64) (maskTarget : GoldilocksExt5)
    (qAt : ℕ → ℕ) where
  hmode : p.mode = .zk
  hsalt : p.zkSaltBytes = 64
  hshape : p.shapeValid = true
  heval : evalPoint.size = p.logNumRows
  htarg : targets.size = p.numCols
  hrdots : em.rDots.size = p.numCols
  hmsbSz : em.msbWeights.size ≤ 2 ^ p.logNumRows
  cur0 : TwoCursor
  cur1 : TwoCursor
  cur2 : TwoCursor
  cur3 : TwoCursor
  ch3 : V7Challenger
  ch4 : V7Challenger
  ch5 : V7Challenger
  ch6 : V7Challenger
  ch7 : V7Challenger
  zookRho : GoldilocksExt5
  batchGamma : GoldilocksExt5
  betaMask : GoldilocksExt5
  combRand : GoldilocksExt5
  claim0 : GoldilocksExt5
  baseOods : Array (GoldilocksExt5 × GoldilocksExt5)
  hinit : TwoCursor.init proof = some (.zk, cur0)
  hroot0 : cur0.readFrontDigest64 = some (cur1, root0)
  hmask : cur1.readFrontExt5 = some (cur2, maskTarget)
  hrho :
    let ch0 := initWhirChallengerMultiWith H p evalPoint targets
    let ch1 := ch0.observeDigest64 root0
    let chMt := observeTaggedWith H ch1 .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
    let chEm0 := observeTaggedWith H chMt .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
    let chEm1 := observeTaggedWith H chEm0 .whirSumcheck
      (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
    let chEm2 := observeTaggedWith H chEm1 .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
    sampleChallengeExt5With H chEm2 = some (ch3, zookRho)
  hgamma : sampleChallengeExt5With H ch3 = some (ch4, batchGamma)
  hbeta : sampleChallengeExt5With H ch4 = some (ch5, betaMask)
  hoods : readOodSamplesWith H cur2 ch5 p.zkExtParams.oodSamples = some (cur3, ch6, baseOods)
  hcomb : sampleChallengeExt5With H ch6 = some (ch7, combRand)
  hclaim0 : GoldilocksExt5.toModel claim0 =
    ((∑ c : Fin targets.size,
        (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel targets[c.val]) +
      GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel maskTarget) +
    GoldilocksExt5.toModel betaMask *
      ((∑ c : Fin em.rDots.size,
          (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel em.rDots[c.val]) +
        GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel em.maskEval) +
    ∑ i : Fin baseOods.size,
      (GoldilocksExt5.toModel combRand) ^ (1 + i.val) * GoldilocksExt5.toModel baseOods[i.val].2
  curMid : TwoCursor
  chMid : V7Challenger
  claimMid : GoldilocksExt5
  rootMid : Digest64
  foldsMid : Array GoldilocksExt5
  gluedMid : Array GluedClaim
  inter : WhirInterChain H p.zkExtParams batchGamma (some zookRho) qAt 0 (p.zkExtParams.numRounds - 1)
    cur3 ch7 claim0 root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid
  rdFin : WhirFinalRoundData H p.zkExtParams (p.zkExtParams.numRounds - 1)
    curMid chMid claimMid rootMid (qAt (p.zkExtParams.numRounds - 1))
  td : WhirTermWeightData H p.zkExtParams em betaMask rdFin.c5 rdFin.t5
    (evalPoint.push em.msbCoord) rdFin.claimOut baseOods combRand
    (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual

private theorem targets_fold_refines_init (init batchGamma : GoldilocksExt5)
    (arr : Array GoldilocksExt5) {gLen : ℕ} (hle : arr.size ≤ gLen) :
    let gammas := powersExt5 batchGamma gLen
    GoldilocksExt5.toModel
      ((List.range arr.size).foldl (fun acc c => acc.add (gammas[c]!.mul arr[c]!)) init) =
    GoldilocksExt5.toModel init +
      ∑ c : Fin arr.size,
        (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel arr[c.val] := by
  intro gammas
  have hgam := powersExt5_refines batchGamma gLen
  have hstep : ∀ (n : ℕ) (hn : n ≤ arr.size),
      GoldilocksExt5.toModel
        ((List.range n).foldl (fun acc c => acc.add (gammas[c]!.mul arr[c]!)) init) =
      GoldilocksExt5.toModel init +
        ∑ c : Fin n,
          (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel (arr[c.val]'(by omega)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
      have hlt : n < arr.size := by omega
      have hltg : n < gammas.size := by rw [hgam.1]; omega
      change GoldilocksExt5.toModel (_ + gammas[n]! * arr[n]!) = _
      rw [GoldilocksExt5.toModel_add, ih (by omega), GoldilocksExt5.toModel_mul,
        getElem!_pos gammas n hltg, getElem!_pos arr n hlt, hgam.2 n hltg]
      simp only [Fin.val_castSucc, Fin.val_last, add_assoc]
  exact hstep arr.size le_rfl

private theorem whirZkWithWeight_forIn_peel {H : WhirHashOracle} {p : WhirParams}
    {batchGamma : GoldilocksExt5} {zookRho : GoldilocksExt5} {qAt : ℕ → ℕ}
    {body : ℕ → GoldilocksExt5 × TwoCursor × V7Challenger × Digest64 ×
      Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5 →
      Option (ForInStep (GoldilocksExt5 × TwoCursor × V7Challenger × Digest64 ×
        Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5))}
    (hStepInter : ∀ r claim cur ch root allFolds glued res stepOut,
      r + 1 ≠ p.numRounds → r < p.numRounds →
      body r (claim, cur, ch, root, allFolds, glued, res) = some stepOut →
      ∃ rd : WhirInterRoundData H p r cur ch claim root batchGamma (some zookRho) (qAt r)
          (allFolds.size + p.foldingFactor),
        stepOut = .yield (rd.claimOut, rd.c5, rd.t6, rd.nextRoot,
          allFolds ++ rd.roundAlphas, glued ++ rd.gluedAdded, res))
    (hStepFin : ∀ claim cur ch root allFolds glued res stepOut,
      body (p.numRounds - 1) (claim, cur, ch, root, allFolds, glued, res) = some stepOut →
      ∃ rdFin : WhirFinalRoundData H p (p.numRounds - 1) cur ch claim root (qAt (p.numRounds - 1)),
        stepOut = .yield (rdFin.claimOut, rdFin.c5, rdFin.t5, root,
          allFolds ++ rdFin.roundAlphas, glued, rdFin.residual))
    {stAfter : GoldilocksExt5 × TwoCursor × V7Challenger × Digest64 ×
      Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5} :
    ∀ (rem r : ℕ) (claim : GoldilocksExt5) (cur : TwoCursor) (ch : V7Challenger)
      (root : Digest64) (allFolds : Array GoldilocksExt5) (glued : Array GluedClaim)
      (res : Array GoldilocksExt5),
      r + rem = p.numRounds - 1 →
      forIn (m := Option) (List.range' r rem ++ [p.numRounds - 1])
        (claim, cur, ch, root, allFolds, glued, res) body = some stAfter →
      ∃ (curMid : TwoCursor) (chMid : V7Challenger) (claimMid : GoldilocksExt5) (rootMid : Digest64)
        (foldsMid : Array GoldilocksExt5) (gluedMid : Array GluedClaim),
        Nonempty (WhirInterChain H p batchGamma (some zookRho) qAt r rem
          cur ch claim root allFolds glued curMid chMid claimMid rootMid foldsMid gluedMid) ∧
        ∃ (rdFin : WhirFinalRoundData H p (p.numRounds - 1) curMid chMid claimMid rootMid
            (qAt (p.numRounds - 1))),
          stAfter = (rdFin.claimOut, rdFin.c5, rdFin.t5, rootMid,
            foldsMid ++ rdFin.roundAlphas, gluedMid, rdFin.residual) := by
  intro rem
  induction rem with
  | zero =>
    intro r claim cur ch root allFolds glued res _ hfor
    simp only [List.range'_zero, List.nil_append, List.forIn_cons, List.forIn_nil] at hfor
    rcases Option.bind_eq_some_iff.mp hfor with ⟨stepOut, hstep, hret⟩
    obtain ⟨rdFin, rfl⟩ := hStepFin claim cur ch root allFolds glued res stepOut hstep
    simp only [Option.pure_def, Option.some.injEq] at hret
    exact ⟨cur, ch, claim, root, allFolds, glued, ⟨.nil⟩, rdFin, hret.symm⟩
  | succ rem ih =>
    intro r claim cur ch root allFolds glued res hsum hfor
    simp only [List.range'_succ, List.cons_append, List.forIn_cons] at hfor
    rcases Option.bind_eq_some_iff.mp hfor with ⟨stepOut, hstep, hrest⟩
    obtain ⟨rd, rfl⟩ := hStepInter r claim cur ch root allFolds glued res stepOut
      (by omega) (by omega) hstep
    obtain ⟨curMid, chMid, claimMid, rootMid, foldsMid, gluedMid, ⟨chain⟩, rdFin, hst⟩ :=
      ih (r + 1) rd.claimOut rd.c5 rd.t6 rd.nextRoot (allFolds ++ rd.roundAlphas)
        (glued ++ rd.gluedAdded) res (by omega) hrest
    exact ⟨curMid, chMid, claimMid, rootMid, foldsMid, gluedMid, ⟨.cons rd chain⟩, rdFin, hst⟩

set_option maxHeartbeats 400000 in
/-- **Full `R`-Round + Terminal Extraction for `verifyWhirZkWithWeightWith ... (some em)` (`F9 05`):**
Unpacks ALL setup guards, 5-digest absorption, `(zookRho, batchGamma, betaMask, baseOods, combRand)`,
exact `claim0` formula, ALL `R ≥ 2` WHIR rounds (`WhirInterChain` + `WhirFinalRoundData`), and
terminal extra-mask evaluation check (`WhirTermWeightData`), reusing `whirCore_forIn_peel` verbatim! -/
theorem verifyWhirZkWithWeightWith_fullR_extract {H : WhirHashOracle} {p : WhirParams}
    {evalPoint targets : Array GoldilocksExt5} {em : ExtraMaskOpening} {proof : ByteArray}
    {root0 : Digest64} {maskTarget : GoldilocksExt5} {qAt : ℕ → ℕ}
    (hge2 : 2 ≤ p.zkExtParams.numRounds)
    (hq : ∀ r < p.zkExtParams.numRounds, p.zkExtParams.queries[r]? = some (qAt r))
    (hacc : Cryptix.CertiWHIR.verifyWhirZkWithWeightWith H p evalPoint targets (some em) proof =
      some (root0, maskTarget)) :
    Nonempty (WhirZkWithWeightExtractGen H p evalPoint targets em proof root0 maskTarget qAt) := by
  unfold Cryptix.CertiWHIR.verifyWhirZkWithWeightWith at hacc
  by_cases hg : (p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      evalPoint.size != p.logNumRows || targets.size != p.numCols) = true
  · rw [ite_eq_left hg] at hacc; cases hacc
  rw [ite_eq_right hg] at hacc; dsimp only at hacc
  have hg' : p.mode = .zk ∧ p.zkSaltBytes = 64 ∧ p.shapeValid = true ∧
      evalPoint.size = p.logNumRows ∧ targets.size = p.numCols := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
      Decidable.not_not] at hg
    exact ⟨hg.1.1.1.1, hg.1.1.1.2, Bool.eq_true_of_not_eq_false hg.1.1.2, hg.1.2, hg.2⟩
  rcases Option.bind_eq_some_iff.mp hacc with ⟨⟨mode, cur0⟩, hinit, hacc⟩
  by_cases hm : (mode != .zk) = true
  · rw [ite_eq_left hm] at hacc; cases hacc
  have hmodeEq : mode = .zk := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hm)
  subst hmodeEq
  rw [ite_eq_right hm] at hacc; dsimp only at hacc
  rcases Option.bind_eq_some_iff.mp hacc with ⟨⟨cur1, r0⟩, hroot0, hacc⟩
  rcases Option.bind_eq_some_iff.mp hacc with ⟨⟨cur2, mt⟩, hmask, hacc⟩
  dsimp only at hacc
  by_cases hem : (em.rDots.size != p.numCols || decide (em.msbWeights.size > 2 ^ p.logNumRows)) = true
  · rw [ite_eq_left hem] at hacc; cases hacc
  have hem' : em.rDots.size = p.numCols ∧ em.msbWeights.size ≤ 2 ^ p.logNumRows := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
      Decidable.not_not, not_lt] at hem
    exact hem
  rw [ite_eq_right hem] at hacc
  rcases Option.bind_eq_some_iff.mp hacc with ⟨msbC, hmsbC, hacc⟩
  injection hmsbC with hmsbEq; subst hmsbEq
  rcases Option.bind_eq_some_iff.mp hacc with ⟨⟨ch3, zookRho⟩, hrho, hacc⟩
  rcases Option.bind_eq_some_iff.mp hacc with ⟨⟨ch4, batchGamma⟩, hgamma, hacc⟩
  rcases Option.bind_eq_some_iff.mp hacc with ⟨⟨ch5, betaMask⟩, hbeta, hacc⟩
  rcases Option.bind_eq_some_iff.mp hacc with ⟨claimBase, hclaimBase, hacc⟩
  rcases Option.bind_eq_some_iff.mp hacc with ⟨extraClaim, hextraClaim, hacc⟩
  rcases Option.bind_eq_some_iff.mp hacc with ⟨⟨cur3, ch6, baseOods⟩, hoods, hacc⟩
  rcases Option.bind_eq_some_iff.mp hacc with ⟨⟨ch7, combRand⟩, hcomb, hacc⟩
  rcases Option.bind_eq_some_iff.mp hacc with ⟨claim0, hclaim0Loop, hacc⟩
  rcases Option.bind_eq_some_iff.mp hacc with ⟨stAfter, hforRounds, hterm⟩
  -- Peel terminal sumcheck & final check first to learn `r0 = root0`, `mt = maskTarget`
  rcases Option.bind_eq_some_iff.mp hterm with ⟨⟨cFin, tFin, claimFin, tail⟩, hscFin, hterm⟩
  by_cases hfinB : (!cFin.finish) = true
  · simp [hfinB, failure] at hterm
  have hfinT : cFin.finish = true := by
    have hf := Bool.eq_false_iff.mpr hfinB; simp at hf; exact hf
  simp only [hfinT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hterm
  by_cases hszB : ((stAfter.2.2.2.2.1 ++ tail).size != (evalPoint.push em.msbCoord).size) = true
  · rw [ite_eq_left hszB] at hterm; cases hterm
  have hfullSz : (stAfter.2.2.2.2.1 ++ tail).size = (evalPoint.push em.msbCoord).size :=
    bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hszB)
  rw [ite_eq_right hszB] at hterm
  rcases Option.bind_eq_some_iff.mp hterm with ⟨baseW0, heqW, hterm⟩
  rcases Option.bind_eq_some_iff.mp hterm with ⟨sparseW, hsparseW, hterm⟩
  rcases Option.bind_eq_some_iff.mp hterm with ⟨baseW, hbaseLoop, hterm⟩
  rcases Option.bind_eq_some_iff.mp hterm with ⟨termW, htermW, hterm⟩
  rcases Option.bind_eq_some_iff.mp hterm with ⟨resEval, hresEval, hterm⟩
  by_cases hchkB : (claimFin != termW.mul resEval) = true
  · rw [ite_eq_left hchkB] at hterm; cases hterm
  have hchkEq : claimFin = termW.mul resEval :=
    bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hchkB)
  rw [ite_eq_right hchkB] at hterm
  simp only [Option.some.injEq, Prod.mk.injEq] at hterm
  obtain ⟨hr0Eq, hmtEq⟩ := hterm
  subst r0; subst mt
  -- Refine `claim0` from the 3 setup loops
  rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hclaimBase
  rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hextraClaim
  rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hclaim0Loop
  have hclBaseRef : GoldilocksExt5.toModel claimBase =
      (∑ c : Fin targets.size,
        (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel targets[c.val]) +
      GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel maskTarget := by
    rw [← hclaimBase, targets_fold_refines_init _ batchGamma targets le_rfl]
    change GoldilocksExt5.toModel (zookRho * maskTarget) + _ = _
    rw [GoldilocksExt5.toModel_mul]; ring
  have hextraRef : GoldilocksExt5.toModel extraClaim =
      (∑ c : Fin em.rDots.size,
        (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel em.rDots[c.val]) +
      GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel em.maskEval := by
    rw [← hextraClaim, targets_fold_refines_init _ batchGamma em.rDots (by omega)]
    change GoldilocksExt5.toModel (zookRho * em.maskEval) + _ = _
    rw [GoldilocksExt5.toModel_mul]; ring
  have hcl0Ref : GoldilocksExt5.toModel claim0 =
      ((∑ c : Fin targets.size,
          (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel targets[c.val]) +
        GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel maskTarget) +
      GoldilocksExt5.toModel betaMask *
        ((∑ c : Fin em.rDots.size,
            (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel em.rDots[c.val]) +
          GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel em.maskEval) +
      ∑ i : Fin baseOods.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) * GoldilocksExt5.toModel baseOods[i.val].2 := by
    rw [← hclaim0Loop, claim0_fold_refines]
    change GoldilocksExt5.toModel (claimBase + betaMask * extraClaim) + _ = _
    rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, hclBaseRef, hextraRef]
  -- Refine `baseW`
  rw [option_forIn_range_yield_eq_foldl, Option.some.injEq] at hbaseLoop
  have hbaseRef : GoldilocksExt5.toModel baseW =
      GoldilocksExt5.toModel baseW0 +
        GoldilocksExt5.toModel betaMask * GoldilocksExt5.toModel sparseW +
        ∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel (univariateWeightEval baseOods[i.val].1 (stAfter.2.2.2.2.1 ++ tail)) := by
    rw [← hbaseLoop, baseW_fold_refines]
    change GoldilocksExt5.toModel (baseW0 + betaMask * sparseW) + _ = _
    rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul]
  -- Peel the `for r in [0:p.zkExtParams.numRounds]` loop directly via `whirZkWithWeight_forIn_peel`
  -- delegating each single step to `whirCore_interRound_step_extract` / `whirCore_finalRound_step_extract`!
  rw [range_zero_forIn_eq_list, list_range_eq_range'_append (by omega)] at hforRounds
  obtain ⟨curMid, chMid, claimMid, rootMid, foldsMid, gluedMid, ⟨inter⟩, rdFin, hstAfter⟩ :=
    whirZkWithWeight_forIn_peel (batchGamma := batchGamma) (zookRho := zookRho) (qAt := qAt)
      (fun r cl cu ch rt af gl res stepOut hne hlt hstep => by
        have hqr := hq r hlt
        have hnotFin : (r + 1 == p.zkExtParams.numRounds) = false := beq_false_of_ne hne
        dsimp only at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨qCount, hq', hstep⟩
        have hqEq : qCount = qAt r := Option.some.inj (hq'.symm.trans hqr); subst hqEq
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c1, t1, claim1, roundAlphas⟩, hsc, hstep⟩
        simp only [hnotFin, Bool.false_eq_true, ↓reduceIte] at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c2, nr⟩, hnr, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c3, t3, oods⟩, hoods', hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c4, t4⟩, hpow, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t5, queries⟩, hqIdx, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c5, payloads⟩, hopen, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨foldedQueries, hfq, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t6, shiftRand⟩, hshift, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨cl1, gl1⟩, hforOod, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨cl2, gl2⟩, hforQ, hstep⟩
        simp only [Option.pure_def, Option.some.injEq] at hstep
        simp only [opt_bind_some] at hfq
        have hCore :
            (do
              let qCount' ← p.zkExtParams.queries[r]?
              let logDom := p.zkExtParams.roundDomain r
              let logLeaves := p.zkExtParams.roundLeaves r
              let (c1, t1, claim1, roundAlphas) ← runSumcheckRoundsWith H cu ch cl p.zkExtParams.foldingFactor
              let allFolds1 := af ++ roundAlphas
              let isFinal := r + 1 == p.zkExtParams.numRounds
              let (cur2, ch2, nextRoot, nextOod, residual1) ←
                if isFinal then do
                  let mut cur' := c1
                  let mut resVals := Array.mkEmpty (2 ^ p.zkExtParams.logFinalPolyLen)
                  let mut resBytes := ByteArray.empty
                  for _ in [0:2 ^ p.zkExtParams.logFinalPolyLen] do
                    let (c2, coeff) ← cur'.readFrontExt5
                    cur' := c2
                    resVals := resVals.push coeff
                    resBytes := GoldilocksExt5.pushBytes resBytes coeff
                  pure (cur', observeTaggedWith H t1 .whirSumcheck resBytes, rt, #[], resVals)
                else do
                  let (c2, nr) ← c1.readFrontDigest64
                  let (c3, t3, oods) ← readOodSamplesWith H c2 (t1.observeDigest64 nr) p.zkExtParams.oodSamples
                  pure (c3, t3, nr, oods, res)
              let (c4, t4) ← checkRoundPowWith H cur2 ch2 p.zkExtParams.queryPowBits
              let (t5, queries) ← sampleQueryIndicesWith H t4 logLeaves qCount'
              let r0Cols := match (some zookRho : Option GoldilocksExt5) with
                | some _ => p.zkExtParams.numCols + 5 | none => p.zkExtParams.numCols
              let payloadBytes := if r == 0 then r0Cols * (2 ^ p.zkExtParams.foldingFactor) * 8
                else (2 ^ p.zkExtParams.foldingFactor) * 40
              let (c5, payloads) ← readAndVerifyPrunedOpeningWith H c4 rt logLeaves queries
                payloadBytes p.zkExtParams.zkSaltBytes p.zkExtParams.mode.leafDomain
              let mut foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5) := Array.mkEmpty queries.size
              for i in [0:queries.size] do
                let qIdx := queries[i]!
                let payload := payloads[i]!
                let combinedVals ←
                  if r == 0 then
                    let cols ← decodeBaseColsLeaf payload r0Cols (2 ^ p.zkExtParams.foldingFactor)
                    let witnessCols := cols.extract 0 p.zkExtParams.numCols
                    let baseComb ← combineBaseColsLeaf witnessCols batchGamma (2 ^ p.zkExtParams.foldingFactor)
                    match (some zookRho : Option GoldilocksExt5) with
                    | some zookRho =>
                      let mut out := Array.mkEmpty (2 ^ p.zkExtParams.foldingFactor)
                      for u in [0:2 ^ p.zkExtParams.foldingFactor] do
                        let maskVal : GoldilocksExt5 :=
                          ⟨(cols[p.zkExtParams.numCols]!)[u]!, (cols[p.zkExtParams.numCols + 1]!)[u]!,
                           (cols[p.zkExtParams.numCols + 2]!)[u]!, (cols[p.zkExtParams.numCols + 3]!)[u]!,
                           (cols[p.zkExtParams.numCols + 4]!)[u]!⟩
                        out := out.push (baseComb[u]!.add (zookRho.mul maskVal))
                      some out
                    | none => some baseComb
                  else
                    decodeExt5Leaf payload (2 ^ p.zkExtParams.foldingFactor)
                let xLeaf ← cosetLeafPoint logDom logLeaves qIdx
                let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf roundAlphas
                foldedQueries := foldedQueries.push (GoldilocksExt5.embed foldedPtBase, foldedVal)
              if isFinal then
                for (foldedPt, foldedVal) in foldedQueries do
                  if foldedVal != evalUnivariateHorner residual1 foldedPt then
                    failure
                pure (ForInStep.yield (c5, t5, claim1, rt, allFolds1, gl, residual1))
              else
                let (t6, shiftRand) ← sampleChallengeExt5With H t5
                let totalClaims := nextOod.size + foldedQueries.size
                let shiftPows := powersExt5 shiftRand (totalClaims + 1)
                let foldStart := allFolds1.size
                let mut claim' := claim1
                let mut glued' := gl
                for i in [0:nextOod.size] do
                  let (oodPt, oodVal) := nextOod[i]!
                  let sc := shiftPows[1 + i]!
                  claim' := claim'.add (sc.mul oodVal)
                  glued' := glued'.push { foldStart := foldStart, scalar := sc, point := oodPt }
                for j in [0:foldedQueries.size] do
                  let (pt, fv) := foldedQueries[j]!
                  let sc := shiftPows[1 + nextOod.size + j]!
                  claim' := claim'.add (sc.mul fv)
                  glued' := glued'.push { foldStart := foldStart, scalar := sc, point := pt }
                pure (ForInStep.yield (c5, t6, claim', nextRoot, allFolds1, glued', residual1))) =
            some (ForInStep.yield (c5, t6, cl2, nr, af ++ roundAlphas, gl2, res)) := by
          simp only [hqr, hsc, hnotFin, Bool.false_eq_true, ↓reduceIte, hnr, hoods', pure_bind,
            opt_bind_some, hpow, hqIdx, hopen, hfq, hshift, hforOod, hforQ]; rfl
        obtain ⟨rd, hrd⟩ := whirCore_interRound_step_extract (zookRhoOpt := some zookRho) hnotFin hqr hCore
        simp only [ForInStep.yield.injEq, Prod.mk.injEq] at hrd
        obtain ⟨hc5, ht6, hcl2, hnr', haf', hgl2, _⟩ := hrd
        refine ⟨rd, ?_⟩
        rw [← hstep, hc5, ht6, hcl2, hnr', haf', hgl2])
      (fun cl cu ch rt af gl res stepOut hstep => by
        set r := p.zkExtParams.numRounds - 1
        have hqr := hq r (by omega)
        have hFin : (r + 1 == p.zkExtParams.numRounds) = true := beq_iff_eq.mpr (by omega)
        have hrNe0 : (r == 0) = false := beq_false_of_ne (by omega)
        dsimp only at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨qCount, hq', hstep⟩
        have hqEq : qCount = qAt r := Option.some.inj (hq'.symm.trans hqr); subst hqEq
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c1, t1, claim1, roundAlphas⟩, hsc, hstep⟩
        simp only [hFin, ↓reduceIte] at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c2, resVals, resBytes⟩, hforRes, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c4, t4⟩, hpow, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t5, queries⟩, hqIdx, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c5, payloads⟩, hopen, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨foldedQueries, hfq, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨_, hforChk, hstep⟩
        simp only [Option.pure_def, Option.some.injEq] at hstep
        simp only [opt_bind_some] at hfq
        have hCore :
            (do
              let qCount' ← p.zkExtParams.queries[r]?
              let logDom := p.zkExtParams.roundDomain r
              let logLeaves := p.zkExtParams.roundLeaves r
              let (c1, t1, claim1, roundAlphas) ← runSumcheckRoundsWith H cu ch cl p.zkExtParams.foldingFactor
              let allFolds1 := af ++ roundAlphas
              let isFinal := r + 1 == p.zkExtParams.numRounds
              let (cur2, ch2, nextRoot, nextOod, residual1) ←
                if isFinal then do
                  let mut cur' := c1
                  let mut resVals := Array.mkEmpty (2 ^ p.zkExtParams.logFinalPolyLen)
                  let mut resBytes := ByteArray.empty
                  for _ in [0:2 ^ p.zkExtParams.logFinalPolyLen] do
                    let (c2, coeff) ← cur'.readFrontExt5
                    cur' := c2
                    resVals := resVals.push coeff
                    resBytes := GoldilocksExt5.pushBytes resBytes coeff
                  pure (cur', observeTaggedWith H t1 .whirSumcheck resBytes, rt, #[], resVals)
                else do
                  let (c2, nr) ← c1.readFrontDigest64
                  let (c3, t3, oods) ← readOodSamplesWith H c2 (t1.observeDigest64 nr) p.zkExtParams.oodSamples
                  pure (c3, t3, nr, oods, res)
              let (c4, t4) ← checkRoundPowWith H cur2 ch2 p.zkExtParams.queryPowBits
              let (t5, queries) ← sampleQueryIndicesWith H t4 logLeaves qCount'
              let r0Cols := match (some zookRho : Option GoldilocksExt5) with
                | some _ => p.zkExtParams.numCols + 5 | none => p.zkExtParams.numCols
              let payloadBytes := if r == 0 then r0Cols * (2 ^ p.zkExtParams.foldingFactor) * 8
                else (2 ^ p.zkExtParams.foldingFactor) * 40
              let (c5, payloads) ← readAndVerifyPrunedOpeningWith H c4 rt logLeaves queries
                payloadBytes p.zkExtParams.zkSaltBytes p.zkExtParams.mode.leafDomain
              let mut foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5) := Array.mkEmpty queries.size
              for i in [0:queries.size] do
                let qIdx := queries[i]!
                let payload := payloads[i]!
                let combinedVals ←
                  if r == 0 then
                    let cols ← decodeBaseColsLeaf payload r0Cols (2 ^ p.zkExtParams.foldingFactor)
                    let witnessCols := cols.extract 0 p.zkExtParams.numCols
                    let baseComb ← combineBaseColsLeaf witnessCols batchGamma (2 ^ p.zkExtParams.foldingFactor)
                    match (some zookRho : Option GoldilocksExt5) with
                    | some zookRho =>
                      let mut out := Array.mkEmpty (2 ^ p.zkExtParams.foldingFactor)
                      for u in [0:2 ^ p.zkExtParams.foldingFactor] do
                        let maskVal : GoldilocksExt5 :=
                          ⟨(cols[p.zkExtParams.numCols]!)[u]!, (cols[p.zkExtParams.numCols + 1]!)[u]!,
                           (cols[p.zkExtParams.numCols + 2]!)[u]!, (cols[p.zkExtParams.numCols + 3]!)[u]!,
                           (cols[p.zkExtParams.numCols + 4]!)[u]!⟩
                        out := out.push (baseComb[u]!.add (zookRho.mul maskVal))
                      some out
                    | none => some baseComb
                  else
                    decodeExt5Leaf payload (2 ^ p.zkExtParams.foldingFactor)
                let xLeaf ← cosetLeafPoint logDom logLeaves qIdx
                let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf roundAlphas
                foldedQueries := foldedQueries.push (GoldilocksExt5.embed foldedPtBase, foldedVal)
              if isFinal then
                for (foldedPt, foldedVal) in foldedQueries do
                  if foldedVal != evalUnivariateHorner residual1 foldedPt then
                    failure
                pure (ForInStep.yield (c5, t5, claim1, rt, allFolds1, gl, residual1))
              else
                let (t6, shiftRand) ← sampleChallengeExt5With H t5
                let totalClaims := nextOod.size + foldedQueries.size
                let shiftPows := powersExt5 shiftRand (totalClaims + 1)
                let foldStart := allFolds1.size
                let mut claim' := claim1
                let mut glued' := gl
                for i in [0:nextOod.size] do
                  let (oodPt, oodVal) := nextOod[i]!
                  let sc := shiftPows[1 + i]!
                  claim' := claim'.add (sc.mul oodVal)
                  glued' := glued'.push { foldStart := foldStart, scalar := sc, point := oodPt }
                for j in [0:foldedQueries.size] do
                  let (pt, fv) := foldedQueries[j]!
                  let sc := shiftPows[1 + nextOod.size + j]!
                  claim' := claim'.add (sc.mul fv)
                  glued' := glued'.push { foldStart := foldStart, scalar := sc, point := pt }
                pure (ForInStep.yield (c5, t6, claim', nextRoot, allFolds1, glued', residual1))) =
            some (ForInStep.yield (c5, t5, claim1, rt, af ++ roundAlphas, gl, resVals)) := by
          simp only [hqr, hsc, hFin, ↓reduceIte, hforRes, pure_bind, opt_bind_some, hpow, hqIdx,
            hopen, hfq, hforChk]; rfl
        obtain ⟨rdFin, hrdFin⟩ := whirCore_finalRound_step_extract (zookRhoOpt := some zookRho) hrNe0 hFin hqr hCore
        simp only [ForInStep.yield.injEq, Prod.mk.injEq] at hrdFin
        obtain ⟨hc5, ht5, hcl1, _, haf', _, hres'⟩ := hrdFin
        refine ⟨rdFin, ?_⟩
        rw [← hstep, hc5, ht5, hcl1, haf', hres'])
      (p.zkExtParams.numRounds - 1) 0 claim0 cur3 ch7 root0 #[] #[] #[] (by omega) hforRounds
  subst hstAfter
  exact ⟨{
    hmode := hg'.1, hsalt := hg'.2.1, hshape := hg'.2.2.1, heval := hg'.2.2.2.1,
    htarg := hg'.2.2.2.2, hrdots := hem'.1, hmsbSz := hem'.2,
    cur0 := cur0, cur1 := cur1, cur2 := cur2, cur3 := cur3,
    ch3 := ch3, ch4 := ch4, ch5 := ch5, ch6 := ch6, ch7 := ch7,
    zookRho := zookRho, batchGamma := batchGamma, betaMask := betaMask, combRand := combRand,
    claim0 := claim0, baseOods := baseOods,
    hinit := hinit, hroot0 := hroot0, hmask := hmask, hrho := hrho, hgamma := hgamma,
    hbeta := hbeta, hoods := hoods, hcomb := hcomb, hclaim0 := hcl0Ref,
    curMid := curMid, chMid := chMid, claimMid := claimMid, rootMid := rootMid,
    foldsMid := foldsMid, gluedMid := gluedMid, inter := inter, rdFin := rdFin,
    td := {
      cFin := cFin, tFin := tFin, claimFin := claimFin, tail := tail,
      baseW0 := baseW0, sparseW := sparseW, baseW := baseW, termW := termW, resEval := resEval,
      hsc := hscFin, hfin := hfinT, hfullSz := hfullSz, heq := heqW, hsparse := hsparseW,
      hbaseW := hbaseRef, htermW := htermW, hresEval := hresEval, hcheck := hchkEq } }⟩

end Cryptix.CertiWHIR.Exec.Refines

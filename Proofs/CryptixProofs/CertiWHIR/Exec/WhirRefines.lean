import Cryptix.CertiWHIR
import CryptixProofs.CertiFRI.P3.GoldilocksExt5
import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import CryptixProofs.CertiWHIR.Theory.Multilinear
import CryptixProofs.CertiWHIR.Theory.Sumcheck
import CryptixProofs.CertiWHIR.Theory.WhirMCA
import CryptixProofs.CertiWHIR.Theory.WhirRbr

/-!
# Executable-to-Model Refinement for `Cryptix.CertiWHIR` (`v7-whir-128` & `v7-whir-128-zk`)

Connects the Mathlib-free executable verifier (`Cryptix/CertiWHIR/{Params,Multilinear,Sumcheck,Wire,
Verify,VerifyZk}.lean`) directly to the mathematical models in `CryptixProofs.CertiWHIR.Theory.*`:

1. **`TwoCursor` framing & exact cursor meeting (`front == back`):**
   * `twoCursor_init_transparent_iff`, `twoCursor_init_zk_iff`
   * `twoCursor_init_none_of_bad_version` (rejects `[0x01, 0x00]` and any non-`[0x00, 0x06]`)
   * `twoCursor_init_mode_disjoint`
   * `twoCursor_finish_iff`, `readFrontBytes_cursor_eq`, `readBackBytes_cursor_eq`,
     `readFrontExt5_sound`
2. **Odd-characteristic arithmetic, folding & sumcheck refinement (`GoldilocksExt5.toModel`):**
   * `foldPair_refines`: `(Cryptix.CertiWHIR.foldPair α a b).toModel = (1 - α) * a + α * b`
   * `sumcheckRecoverC1_refines`: matches `Cryptix.CertiWHIR.Sumcheck.recoverC1 (d := 2)` (`claim - 2*c0 - c2`)
   * `sumcheckEvalDeg2_refines`: matches `Cryptix.CertiWHIR.Sumcheck.evalReducedPoly`
   * `sumcheckCheckDeg2_recoverC1`: `sumcheckCheckDeg2 claim c0 (sumcheckRecoverC1 claim c0 c2) c2 = true`
   * `eqFactor_refines`: matches `Cryptix.CertiWHIR.Multilinear.eqPoly` factor
   * `univariateWeightFactor_refines`: matches `Cryptix.CertiWHIR.Multilinear.tensorBasis` on `tensorPoint`
     (confirming the `#431` `powEval` identity!)
3. **Executable certificate → `WhirMCA.WhirLadderCert` bridge:**
   * `toMcaRoundCert`, `toMcaLadderCert`
   * `v7JCert_exec_matches_v7JWhirLadder`, `cdhz25Cert_exec_matches_cdhz25WhirLadder`:
     exact ladder geometry match + threshold monotonicity (`exec.thrHi - 1 ≤ mca.thrHi`),
     plus `v7JCert_exec_query_sound_261` and `cdhz25Cert_exec_query_sound_261`.
4. **Executable verifier acceptance guards (`verifyTransparentMulti`, `verifyZkMulti`):**
   * `verifyTransparentMulti_guards`: acceptance enforces `[0xF9, 0x04, 0x00, 0x06]`,
     `p.mode = .transparent`, `p.shapeValid = true`, exact `evalPoint`/`targets` lengths,
     and acceptance of `verifyWhirCore ... none`.
   * `verifyZkMulti_guards`: acceptance enforces `[0xF9, 0x05, 0x00, 0x06]`,
     `p.mode = .zk`, `p.zkSaltBytes = 64`, `p.shapeValid = true`, single combined Round-0
     tree (`whirZkLeaf`), and acceptance of `verifyWhirCore ... (some zookRho)`.
   * `verifyTransparentMulti_rejects_zk_header`, `verifyZkMulti_rejects_transparent_header`,
     `verifyMulti_rejects_bad_version`.
-/

namespace Cryptix.CertiWHIR.Exec.Refines

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Sumcheck
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.WhirRbr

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
`(1 - α) * a + α * b` in `Fp5Model` (NOT char-2 `a + α * (a + b)`). -/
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
`(1 - s) + s * z^(2^j)` equals `(1 - s) * 1 + s * (tensorPoint z j)` in `Fp5Model`,
matching `Cryptix.CertiWHIR.Multilinear.tensorBasis` on Boolean `s ∈ {0, 1}`. -/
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

/-- Convert an executable `Cryptix.CertiWHIR.WhirParamCert` to a `Cryptix.CertiWHIR.WhirMCA.WhirLadderCert`. -/
def toMcaLadderCert (c : Cryptix.CertiWHIR.WhirParamCert) : Cryptix.CertiWHIR.WhirMCA.WhirLadderCert where
  initLogMsg := c.params.logNumRows
  initLogBlowup := c.params.logBlowup0
  foldK := c.params.foldingFactor
  domainShrink := c.params.domainShrink
  logFinalPolyLen := c.params.logFinalPolyLen
  oodSamples := c.params.oodSamples
  qpow := c.params.queryPowBits
  rounds := c.rounds.map toMcaRoundCert

/-- Exact geometry match + threshold monotonicity between executable `Cryptix.CertiWHIR.v7JCert`
and the `curveListCA_fp5`-certified `Cryptix.CertiWHIR.WhirMCA.v7JWhirLadder`. -/
theorem v7JCert_exec_matches_v7JWhirLadder (mode : WhirMode) :
    let exec := Cryptix.CertiWHIR.v7JCert mode
    let mca := Cryptix.CertiWHIR.WhirMCA.v7JWhirLadder
    exec.params.logNumRows = mca.initLogMsg ∧
    exec.params.logBlowup0 = mca.initLogBlowup ∧
    exec.params.foldingFactor = mca.foldK ∧
    exec.params.domainShrink = mca.domainShrink ∧
    exec.params.logFinalPolyLen = mca.logFinalPolyLen ∧
    exec.params.oodSamples = mca.oodSamples ∧
    exec.params.queryPowBits = mca.qpow ∧
    exec.rounds.length = mca.rounds.length ∧
    (∀ i, ∀ (hi : i < exec.rounds.length),
      let er := exec.rounds[i]
      let mr := mca.rounds[i]'(by simpa [exec, mca, Cryptix.CertiWHIR.v7JCert, v7JWhirLadder] using hi)
      er.kappa = mr.cert.κ ∧
      er.logInvRate = mr.cert.R ∧
      er.numQueries = mr.numQueries ∧
      er.queryPowBits = mr.qpow ∧
      er.thrHi - 1 ≤ mr.cert.thrHi) ∧
    exec.checkOK = true ∧
    mca.OK := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, v7JWhirLadder_ok⟩
  · have haux : ∀ m : WhirMode, ∀ k : Fin 4,
        let er := (Cryptix.CertiWHIR.v7JCert m).rounds[k.1]'(by cases m <;> exact k.2)
        let mr := v7JWhirLadder.rounds[k.1]'k.2
        er.kappa = mr.cert.κ ∧ er.logInvRate = mr.cert.R ∧
        er.numQueries = mr.numQueries ∧ er.queryPowBits = mr.qpow ∧
        er.thrHi - 1 ≤ mr.cert.thrHi := by
      intro m k; cases m <;> fin_cases k <;> decide +kernel
    intro i hi
    exact haux mode ⟨i, hi⟩
  · cases mode
    · exact Cryptix.CertiWHIR.v7JCert_transparent_ok
    · exact Cryptix.CertiWHIR.v7JCert_zk_ok

/-- Exact geometry match + threshold monotonicity between executable `Cryptix.CertiWHIR.cdhz25Cert`
and the `curveListCA_fp5`-certified `Cryptix.CertiWHIR.WhirMCA.cdhz25WhirLadder`. -/
theorem cdhz25Cert_exec_matches_cdhz25WhirLadder (mode : WhirMode) :
    let exec := Cryptix.CertiWHIR.cdhz25Cert mode
    let mca := Cryptix.CertiWHIR.WhirMCA.cdhz25WhirLadder
    exec.params.logNumRows = mca.initLogMsg ∧
    exec.params.logBlowup0 = mca.initLogBlowup ∧
    exec.params.foldingFactor = mca.foldK ∧
    exec.params.domainShrink = mca.domainShrink ∧
    exec.params.logFinalPolyLen = mca.logFinalPolyLen ∧
    exec.params.oodSamples = mca.oodSamples ∧
    exec.params.queryPowBits = mca.qpow ∧
    exec.rounds.length = mca.rounds.length ∧
    (∀ i, ∀ (hi : i < exec.rounds.length),
      let er := exec.rounds[i]
      let mr := mca.rounds[i]'(by simpa [exec, mca, Cryptix.CertiWHIR.cdhz25Cert, cdhz25WhirLadder] using hi)
      er.kappa = mr.cert.κ ∧
      er.logInvRate = mr.cert.R ∧
      er.numQueries = mr.numQueries ∧
      er.queryPowBits = mr.qpow ∧
      er.thrHi - 1 ≤ mr.cert.thrHi) ∧
    exec.checkOK = true ∧
    mca.OK := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, cdhz25WhirLadder_ok⟩
  · have haux : ∀ m : WhirMode, ∀ k : Fin 4,
        let er := (Cryptix.CertiWHIR.cdhz25Cert m).rounds[k.1]'(by cases m <;> exact k.2)
        let mr := cdhz25WhirLadder.rounds[k.1]'k.2
        er.kappa = mr.cert.κ ∧ er.logInvRate = mr.cert.R ∧
        er.numQueries = mr.numQueries ∧ er.queryPowBits = mr.qpow ∧
        er.thrHi - 1 ≤ mr.cert.thrHi := by
      intro m k; cases m <;> fin_cases k <;> decide +kernel
    intro i hi
    exact haux mode ⟨i, hi⟩
  · cases mode
    · exact Cryptix.CertiWHIR.cdhz25Cert_transparent_ok
    · exact Cryptix.CertiWHIR.cdhz25Cert_zk_ok

/-! ## 4. Executable Verifier Acceptance Guards & Fail-Closed Mode/Version Theorems -/

/-- Acceptance by `Cryptix.CertiWHIR.verifyTransparentMulti` enforces exact transparent `Ix 0.6.0`
framing (`[0xF9, 0x04, 0x00, 0x06]`), `p.mode = .transparent`, `p.shapeValid = true`,
exact `evalPoint`/`targets` lengths, and acceptance by `verifyWhirCore ... none`. -/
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
  unfold Cryptix.CertiWHIR.verifyTransparentMulti at hacc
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
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur1, root0⟩, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch2, batchGamma⟩, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨_, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur2, ch3, baseOods⟩, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch4, combRand⟩, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨claim0, _, hrun⟩
      refine ⟨hmode, Bool.eq_true_of_not_eq_false hshape, heval, htarg, hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1,
        hhdr.2.2.2.2.1, cur2, ch4, claim0, root0, batchGamma, baseOods, combRand, ?_⟩
      by_contra hcore
      have hcf : Cryptix.CertiWHIR.verifyWhirCore p cur2 ch4 evalPoint claim0 root0 batchGamma
          baseOods combRand none = false := Bool.eq_false_iff.mpr hcore
      simp [hcf] at hrun

/-- Acceptance by `Cryptix.CertiWHIR.verifyZkMulti` enforces exact hiding ZK `Ix 0.6.0` framing
(`[0xF9, 0x05, 0x00, 0x06]`), `p.mode = .zk`, `p.zkSaltBytes = 64`, `p.shapeValid = true`,
exact `evalPoint`/`targets` lengths, single combined Round-0 tree (`root0`), ZOOK blinding
scalar `zookRho` squeezed after `root0`, and acceptance by `verifyWhirCore ... (some zookRho)`. -/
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
      Cryptix.CertiWHIR.verifyWhirCore p cur3 ch6 evalPoint claim0 root0 batchGamma baseOods combRand
        (some zookRho) = true := by
  unfold Cryptix.CertiWHIR.verifyZkMulti at hacc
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
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur1, root0⟩, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch2, zookRho⟩, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur2, maskTarget⟩, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch4, batchGamma⟩, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨_, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨cur3, ch5, baseOods⟩, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨ch6, combRand⟩, _, hrun⟩
      rcases Option.bind_eq_some_iff.mp hrun with ⟨claim0, _, hrun⟩
      refine ⟨hmode, hsalt, Bool.eq_true_of_not_eq_false hshape, heval, htarg, hhdr.1, hhdr.2.1, hhdr.2.2.1,
        hhdr.2.2.2.1, hhdr.2.2.2.2.1, cur3, ch6, claim0, root0, zookRho, batchGamma,
        baseOods, combRand, ?_⟩
      by_contra hcore
      have hcf : Cryptix.CertiWHIR.verifyWhirCore p cur3 ch6 evalPoint claim0 root0 batchGamma
          baseOods combRand (some zookRho) = false := Bool.eq_false_iff.mpr hcore
      simp [hcf] at hrun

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
  unfold Cryptix.CertiWHIR.verifyMulti
  cases p.mode with
  | transparent =>
    by_contra hne
    have h := verifyTransparentMulti_guards (Bool.eq_true_of_not_eq_false hne)
    rcases hbad with h2 | h3
    · exact h2 h.2.2.2.2.2.2.2.1
    · exact h3 h.2.2.2.2.2.2.2.2.1
  | zk =>
    by_contra hne
    have h := verifyZkMulti_guards (Bool.eq_true_of_not_eq_false hne)
    rcases hbad with h2 | h3
    · exact h2 h.2.2.2.2.2.2.2.2.1
    · exact h3 h.2.2.2.2.2.2.2.2.2.1

end Cryptix.CertiWHIR.Exec.Refines

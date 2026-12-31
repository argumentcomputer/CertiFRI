import CryptixProofs.CertiWHIR.Exec.DagAuthSound

/-! # Checking the shift target in the authenticated WHIR table

The shift target is a dot product over four column groups. The compiler
fuses products with additions, reorders the first two terms of some groups,
and inserts copies for input registers with fan-out. The checker follows
the output backwards through those gates. Only the four weight inputs are
left to the shift-weight calculation.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Cryptix.CertiWHIR.Exec.TraceExtract.DagAir

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.WhirVerTables
  Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.WhirVerSchedule hiding DagGateSat DagEntrySat DagSatisfied
open scoped BigOperators

/-- Actual gate inputs in the final four multiply-add instructions. -/
structure WeightRegs where
  a : Nat
  b : Nat
  s : Nat
  c : Nat

private def gateAt (dag : Array DagEntry) (r : Nat) : Option DagGate :=
  let i := dag.findIdx fun
    | .ops g h => g.to_ == r || h.to_ == r
    | .const .. => false
  match dag[i]? with
  | some (.ops g h) =>
    if g.to_ = r ∧ g.td ≠ dagInvSentinel then some g
    else if h.to_ = r ∧ h.td ≠ dagInvSentinel then some h
    else none
  | _ => none

/-- Proposal only. The checker verifies each output gate and its input registers. -/
def weightRegs (dag : Array DagEntry) : WeightRegs :=
  let c := (gateAt dag DagReg.outShiftRhs).getD default
  let s := (gateAt dag c.td).getD default
  let a := (gateAt dag s.td).getD default
  let b := (gateAt dag a.td).getD default
  ⟨a.ta, b.ta, s.ta, c.ta⟩

private inductive Expr where
  | read (r : Nat)
  | zero
  | one
  | fma (a b d : Expr)

private def Expr.check (dag : Array DagEntry) : Expr → Nat → Bool
  | .read src, r => decide (r = src)
  | .zero, r => decide (DagEntry.const r Goldilocks.zero ∈ dag)
  | .one, r => decide (DagEntry.const r Goldilocks.one ∈ dag)
  | .fma a b d, r =>
    match gateAt dag r with
    | none => false
    | some g => a.check dag g.ta && b.check dag g.tb && d.check dag g.td

private def copied (src : Nat) : Expr := .fma .one (.read src) .zero

private def positivePower : Nat → Expr
  | 0 => copied DagReg.gammaSh
  | n+1 => .fma (copied DagReg.gammaSh) (positivePower n) .zero

private def term (i : Nat) (tail : Expr) : Expr :=
  .fma (positivePower (i-1)) (copied (DagReg.targets + i)) tail

/-- A column group beginning at `start`, with two initial terms plus
`extra` later terms. Column zero has coefficient one. -/
private def group (start : Nat) : Nat → Expr
  | 0 => if start = 0 then term 1 (copied DagReg.targets)
         else term start (term (start+1) .zero)
  | n+1 => term (start + (n+2)) (group start n)

private def shiftExpr (w : WeightRegs) : Expr :=
  .fma (.read w.c) (group 18 0)
    (.fma (.read w.s) (group 16 0)
      (.fma (.read w.a) (group 0 6)
        (.fma (.read w.b) (group 8 6) .zero)))

/-- Check output 355 up to the four input weights. -/
def checkShift (dag : Array DagEntry) : Bool :=
  (shiftExpr (weightRegs dag)).check dag DagReg.outShiftRhs

private noncomputable def Expr.eval (R : Nat → Fp5Model) : Expr → Fp5Model
  | .read r => R r
  | .zero => 0
  | .one => 1
  | .fma a b d => a.eval R * b.eval R + d.eval R

section

variable {dag : Array DagEntry} {regs : Nat → GoldilocksExt5}

private theorem gate_sound (hs : DagSatisfied dag regs) {r : Nat} {g : DagGate}
    (h : gateAt dag r = some g) :
    (regs r).toModel = (regs g.ta).toModel * (regs g.tb).toModel + (regs g.td).toModel := by
  unfold gateAt at h
  dsimp only at h
  split at h
  · rename_i a b he
    obtain ⟨hi, heq⟩ := Array.getElem?_eq_some_iff.mp he
    have hab := hs _ hi
    rw [heq] at hab
    have fma (u : DagGate) (hu : u.to_ = r ∧ u.td ≠ dagInvSentinel) (sat : DagGateSat regs u) :
        (regs r).toModel = (regs u.ta).toModel * (regs u.tb).toModel + (regs u.td).toModel := by
      have e : regs u.to_ = ((regs u.ta).mul (regs u.tb)).add (regs u.td) := (ite_eq_right hu.2).mp sat
      rw [← hu.1, e, ext5_toModel_add, ext5_toModel_mul]
    split at h
    · rename_i ha
      cases h
      exact fma _ ha hab.1
    · split at h
      · rename_i hb
        cases h
        exact fma _ hb hab.2
      · contradiction
  · contradiction

private theorem lit_sound (hs : DagSatisfied dag regs) {r : Nat} {v : Goldilocks}
    (h : DagEntry.const r v ∈ dag) : regs r = GoldilocksExt5.embed v := by
  obtain ⟨i, hi, he⟩ := Array.getElem_of_mem h
  have e := hs i hi
  rw [he] at e
  exact e

private theorem expr_sound (hs : DagSatisfied dag regs) {r : Nat} {e : Expr}
    (checked : e.check dag r = true) :
    (regs r).toModel = e.eval (fun i => (regs i).toModel) := by
  induction e generalizing r with
  | read src =>
    rw [Expr.check, decide_eq_true_eq] at checked
    rw [checked, Expr.eval]
  | zero =>
    rw [Expr.check, decide_eq_true_eq] at checked
    rw [lit_sound hs checked, Expr.eval]
    exact ext5_toModel_zero
  | one =>
    rw [Expr.check, decide_eq_true_eq] at checked
    rw [lit_sound hs checked, Expr.eval]
    exact ext5_toModel_one
  | fma a b d iha ihb ihd =>
    rw [Expr.check] at checked
    split at checked
    · contradiction
    · rename_i g hg
      simp only [Bool.and_eq_true] at checked
      rw [gate_sound hs hg, iha checked.1.1, ihb checked.1.2, ihd checked.2, Expr.eval]

end

private theorem copied_eval (R : Nat → Fp5Model) (i : Nat) : (copied i).eval R = R i := by
  simp [copied, Expr.eval]

private theorem power_eval (R : Nat → Fp5Model) (n : Nat) :
    (positivePower n).eval R = R DagReg.gammaSh ^ (n + 1) := by
  induction n with
  | zero => simp [positivePower, copied_eval]
  | succ n ih =>
    rw [positivePower, Expr.eval, copied_eval, ih, Expr.eval, add_zero]
    exact (pow_succ' _ _).symm

private theorem term_eval (R : Nat → Fp5Model) (i : Nat) (tail : Expr) (hi : 0 < i) :
    (term i tail).eval R =
      R DagReg.gammaSh ^ i * R (DagReg.targets + i) + tail.eval R := by
  rw [term, Expr.eval, power_eval, copied_eval, Nat.sub_add_cancel hi]

private theorem group_eval (R : Nat → Fp5Model) (start n : Nat) :
    (group start n).eval R = ∑ i : Fin (n+2),
      R DagReg.gammaSh ^ (start+i.val) * R (DagReg.targets + (start+i.val)) := by
  induction n with
  | zero =>
    rw [group, Fin.sum_univ_two]
    split
    · subst start
      rw [term_eval _ _ _ (by decide), copied_eval]
      simp [add_comm]
    · rename_i hs
      rw [term_eval _ _ _ (by omega), term_eval _ _ _ (by omega), Expr.eval, add_zero]
      simp
  | succ n ih =>
    rw [group, term_eval _ _ _ (by omega), Fin.sum_univ_castSucc, ih]
    rw [add_comm]
    rfl

private theorem shift_eval (R : Nat → Fp5Model) (w : WeightRegs) :
    (shiftExpr w).eval R =
      shiftBatchTargetM (R w.a) (R w.b) (R w.s) (R w.c) (R DagReg.gammaSh)
        (fun i => R (DagReg.targets + i.val)) := by
  simp only [shiftExpr, Expr.eval, group_eval, shiftBatchTargetM, Nat.zero_add, add_zero]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
  rw [add_comm (R w.c * _), add_comm (R w.s * _)]
  rfl

private theorem shift_some (a b s c g : GoldilocksExt5) (xs : Array GoldilocksExt5)
    (h : xs.size = 20) : ∃ v, evalShiftBatchTarget a b s c g xs = some v := by
  unfold evalShiftBatchTarget
  simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  exact ⟨_, rfl⟩

private theorem read_targets (n : Nat) (regs : Nat → GoldilocksExt5) :
    Qrom.arrayToFinExt5 n (Array.ofFn (n := n) fun i => regs (DagReg.targets + i.val)) =
      fun i => (regs (DagReg.targets + i.val)).toModel := by
  funext i
  unfold Qrom.arrayToFinExt5
  rw [getElem!_pos (Array.ofFn (n := n) (fun j => regs (DagReg.targets + j.val))) i.val
    (by simp), Array.getElem_ofFn]

/-- The checked multiplication and accumulation gates evaluate exactly
`evalShiftBatchTarget` for the four weights read at the actual input registers. -/
theorem checkShift_sound {dag : Array DagEntry} {regs : Nat → GoldilocksExt5}
    (checked : checkShift dag = true) (hs : DagSatisfied dag regs) :
    let w := weightRegs dag
    evalShiftBatchTarget (regs w.a) (regs w.b) (regs w.s) (regs w.c) (regs DagReg.gammaSh)
      (Array.ofFn (n := 20) fun i => regs (DagReg.targets + i.val)) =
      some (regs DagReg.outShiftRhs) := by
  intro w
  obtain ⟨v, hv⟩ := shift_some (regs w.a) (regs w.b) (regs w.s) (regs w.c)
    (regs DagReg.gammaSh) (Array.ofFn (n := 20) fun i => regs (DagReg.targets + i.val)) (by simp)
  rw [hv]
  apply congrArg some
  apply toModel_injective
  rw [(evalShiftBatchTarget_refines hv).2, read_targets]
  have e := expr_sound hs (e := shiftExpr w) (r := DagReg.outShiftRhs) checked
  rw [shift_eval] at e
  exact e.symm

/-- Authenticate the table and check the startup constants, WHIR accumulator
and shift target on those same bytes. -/
def checkDag (bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset) (dag : Array DagEntry) : Bool :=
  DagAuth.checkScheduleDag bridge tier preset dag && checkShift dag

/-- The remaining compiler obligations. In the shift target the only remaining
calculation concerns the four weight registers read from this particular DAG.
It does not assert the evaluation of the target or the value of output 355. -/
structure RemainingOutputs (dag : Array DagEntry)
    (innerParams : WhirParams)
    (innerPubEntries : Array SignedPubEntry)
    (evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5)
    (evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5))
    (innerVk claim : Digest64) (hop3Vk? : Option Digest64)
    (dagRegs : Nat → GoldilocksExt5) : Prop where
  hPubRat :
    DagHasDigestLimbs dagRegs DagReg.pubInnerVk innerVk →
    DagHasDigestLimbs dagRegs DagReg.pubClaimDig claim →
    (match hop3Vk? with | none => True | some h3 => DagHasDigestLimbs dagRegs DagReg.pubHop3Vk h3) →
    computeSignedPubRat (dagRegs DagReg.alphaLu) (dagRegs DagReg.betaBus) innerPubEntries =
      some (dagRegs DagReg.outPubRat)
  hAirRhs :
    let mHi := innerParams.logNumRows - 2
    let w120 := Array.ofFn (n := 120) fun i => dagRegs (DagReg.flat120 + i.val)
    let zHi := Array.ofFn (n := mHi) fun i => dagRegs (DagReg.zHi + i.val)
    let rSlot := Array.ofFn (n := 4) fun i => dagRegs (DagReg.rSlot + i.val)
    let tauHi := Array.ofFn (n := mHi) fun i => dagRegs (DagReg.tauHi + i.val)
    let rHiLu := Array.ofFn (n := mHi) fun i => dagRegs (DagReg.rHiLu + i.val)
    ∃ (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5)
      (eqTauZ eqRluZ luNum luDen : GoldilocksExt5),
      macroRowOfArray (w120.extract 0 80) = some wCur ∧
      shiftInOfArray (w120.extract 80 120) = some wShift ∧
      eqEval tauHi zHi = some eqTauZ ∧
      eqEval rHiLu zHi = some eqRluZ ∧
      evalLeaves (dagRegs DagReg.alphaLu) (dagRegs DagReg.betaBus) zHi rSlot wCur wShift =
        some (luNum, luDen) ∧
      dagRegs DagReg.outAirRhs =
        (eqTauZ.mul (evalAir zHi wCur wShift (dagRegs DagReg.zeta))).add
          (eqRluZ.mul (((dagRegs DagReg.lamNum).mul luNum).add ((dagRegs DagReg.lamDen).mul luDen)))
  hShiftClaim :
    let w120 := Array.ofFn (n := 120) fun i => dagRegs (DagReg.flat120 + i.val)
    ∀ (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5),
      macroRowOfArray (w120.extract 0 80) = some wCur →
      shiftInOfArray (w120.extract 80 120) = some wShift →
      dagRegs DagReg.outShiftClaim =
        shiftBatchInitialClaim wCur wShift
          (dagRegs DagReg.z0) (dagRegs DagReg.z1)
          (dagRegs DagReg.muA) (dagRegs DagReg.muB)
          (dagRegs DagReg.muC) (dagRegs DagReg.muD)
          (dagRegs DagReg.gammaSh)
  hWeights :
    let m := innerParams.logNumRows
    let w := weightRegs dag
    evalShiftBatchWeights
      (dagRegs DagReg.z0) (dagRegs DagReg.z1)
      (dagRegs DagReg.muA) (dagRegs DagReg.muB)
      (dagRegs DagReg.muC) (dagRegs DagReg.muD)
      (Array.ofFn (n := m - 2) fun i => dagRegs (DagReg.zHi + i.val))
      (Array.ofFn (n := m) fun i => dagRegs (DagReg.zWhir + i.val)) =
      some (dagRegs w.a, dagRegs w.b, dagRegs w.s, dagRegs w.c)

abbrev DirectRemaining (dag : Array DagEntry) (hop3Cfg : CoreProgramConfig) (hop3Params : WhirParams)
    (innerVk claim : Digest64) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  RemainingOutputs dag hop3Params
    (hop3SignedPubEntries hop3Cfg innerVk claim)
    evalCoreBankedAirResidual evalCore16LogupLeaves
    innerVk claim none dagRegs

/-- Bridged `Hop 4b` `WhirVerDag` specification (inner `Hop 4a` `WhirVerAir`). -/
abbrev BridgedRemaining (dag : Array DagEntry) (cfg4a : WhirVerConfig) (hop4aParams : WhirParams)
    (innerVk claim hop3Vk : Digest64) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  RemainingOutputs dag hop4aParams
    (hop4WhirVerSignedPubEntries cfg4a innerVk claim hop3Vk)
    evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg4a.phaseTable)
    innerVk claim (some hop3Vk) dagRegs

private theorem air_outputs {dag : Array DagEntry} {p : WhirParams} {entries : Array SignedPubEntry}
    {evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5}
    {evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5)}
    {vk claim : Digest64} {h3 : Option Digest64} {regs : Nat → GoldilocksExt5}
    (checked : checkShift dag = true) (hs : DagSatisfied dag regs)
    (h : RemainingOutputs dag p entries evalAir evalLeaves vk claim h3 regs) :
    DagAuth.AirOutputs p entries evalAir evalLeaves vk claim h3 regs :=
  ⟨h.hPubRat, h.hAirRhs, h.hShiftClaim, _, _, _, _, h.hWeights, checkShift_sound checked hs⟩

theorem direct_spec {tier : Hop3Tier} {preset : Hop4Preset} {dag : Array DagEntry}
    {regs : Nat → GoldilocksExt5} {cfg : CoreProgramConfig} {vk claim : Digest64}
    (checked : checkDag false tier preset dag = true)
    (hs : DagSatisfied dag regs)
    (air : DirectRemaining dag cfg (hop3TierParams tier) vk claim regs) :
    DirectHop3DagSpec cfg (hop3TierParams tier) vk claim regs := by
  obtain ⟨base, shift⟩ := Bool.and_eq_true_iff.mp checked
  exact DagAuth.direct_spec base hs (air_outputs shift hs air)

theorem bridged_spec {tier : Hop3Tier} {preset : Hop4Preset} {dag : Array DagEntry}
    {regs : Nat → GoldilocksExt5} {vk claim h3 : Digest64}
    (checked : checkDag true tier preset dag = true)
    (hs : DagSatisfied dag regs)
    (air : BridgedRemaining dag (prodWhirVerConfigFor false tier preset) (hop4M24TransParams preset)
      vk claim h3 regs) :
    BridgedHop4aDagSpec (prodWhirVerConfigFor false tier preset) (hop4M24TransParams preset)
      vk claim h3 regs := by
  obtain ⟨base, shift⟩ := Bool.and_eq_true_iff.mp checked
  exact DagAuth.bridged_spec base hs (air_outputs shift hs air)

open Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Hop4AirSound
  Cryptix.CertiWHIR.Exec.Hop3AirSound Cryptix.CertiWHIR.Exec.WhirVerScheduleSound

private theorem direct_trace {tier : Hop3Tier} {preset : Hop4Preset}
    {hop3Cfg : CoreProgramConfig} {innerVk claim hop3Vk : Digest64}
    {dag : Array DagEntry}
    (hStatic : checkDag false tier preset dag = true)
    (hcfgValid : hop3Cfg.isValid = true)
    (hSem : ∀ tape maxSteps, DagSatisfied dag tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ WhirVerSchedule.ChStuckOnTape tape ∧
      DirectRemaining dag hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs)
    (trace : ChronWhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk)
      (prodWhirVerConfigFor false tier preset) dag) :
    (hop3VkDigest64With blake2bWhirOracle (hop3TierParams tier) innerVk = hop3Vk ∧
      ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg (hop3TierParams tier) innerVk claim hop3Env = true ∧
        unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
        verifyAirSectionTransparentWith blake2bWhirOracle (hop3TierParams tier)
          (hop3PubIoBytes innerVk claim)
          (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
        extractWhirRoot0 whirBody = some outer.root0 ∧
        Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle (hop3TierParams tier) outer.zWhir outer.targets whirBody = true) := by
  refine chron_hop4_air_implies_verifyBoundHop3Transparent trace ?_
  intro tape n hs run
  obtain ⟨progress, air⟩ := hSem tape n hs run
  exact prodDirect_hScheduleSound tier preset progress hcfgValid (direct_spec hStatic hs air) run

/-- Transparent production schedule with the weight computation separated
from the verified shift target and the complete Hop 3 envelope retained. -/
theorem direct_qrom
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig}
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {innerVk claim hop3Vk : Digest64} {env : ByteArray}
    (dag : Array DagEntry)
    (hStatic : checkDag false tier preset dag = true)
    (hAccept : verifyBoundHop4TransparentForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) (prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env none = true)
    (hcfgValid : hop3Cfg.isValid = true)
    (hSem : ∀ tape maxSteps, DagSatisfied dag tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ WhirVerSchedule.ChStuckOnTape tape ∧
      DirectRemaining dag hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs) :
    (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
      WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
        (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness (whirOracleOfDbFor ctx.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves (prodWhirVerConfigFor false tier preset).phaseTable) ctx.p
        (hop4PubIoBytesOpt innerVk claim hop3Vk none)
        (hop4WhirVerSignedPubEntriesOpt (prodWhirVerConfigFor false tier preset) innerVk claim hop3Vk none) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
    (hop3VkDigest64With blake2bWhirOracle (hop3TierParams tier) innerVk = hop3Vk ∧
      ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg (hop3TierParams tier) innerVk claim hop3Env = true ∧
        unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
        verifyAirSectionTransparentWith blake2bWhirOracle (hop3TierParams tier)
          (hop3PubIoBytes innerVk claim)
          (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
        extractWhirRoot0 whirBody = some outer.root0 ∧
        Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle (hop3TierParams tier) outer.zWhir outer.targets whirBody = true) := by
  have base := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hStatic).1).1
  rcases CheckedDag.prod_hop4_transparent_qrom_end_to_end_soundness false tier preset hctx hmLe
      dag base hAccept with opening | air | htrace
  · exact .inl opening
  · exact .inr (.inl air)
  · obtain ⟨trace⟩ := htrace
    exact .inr (.inr (direct_trace hStatic hcfgValid hSem trace))

/-- Direct hiding schedule. The opening event still uses the outer
transcript's actual evaluation point, targets and extra mask. -/
theorem direct_zk_qrom
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig}
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {innerVk claim hop3Vk : Digest64} {env : ByteArray}
    (dag : Array DagEntry)
    (hStatic : checkDag false tier preset dag = true)
    (hAccept : verifyBoundHop4ZkForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) (prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env none = true)
    (hcfgValid : hop3Cfg.isValid = true)
    (hSem : ∀ tape maxSteps, DagSatisfied dag tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ WhirVerSchedule.ChStuckOnTape tape ∧
      DirectRemaining dag hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs) :
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
      WhirForgeZkWithWeightGen
        { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
        outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirZkResult)
      (WExt : Fin (2 ^ (ctx.p.logNumRows - 1)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model)
      (wit : AirSectionZkWitness (whirOracleOfDbFor ctx.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves (prodWhirVerConfigFor false tier preset).phaseTable) ctx.p
        (Hop4ZkMaskLayout.build ctx.p.logNumRows)
        (hop4PubIoBytesOpt innerVk claim hop3Vk none)
        (hop4WhirVerSignedPubEntriesOpt (prodWhirVerConfigFor false tier preset) innerVk claim hop3Vk none) outer)
      (y0 vDen0 : GoldilocksExt5)
      (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList wit.gkrRecords.toList
        #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
      BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain) ∨
    (hop3VkDigest64With blake2bWhirOracle (hop3TierParams tier) innerVk = hop3Vk ∧
      ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg (hop3TierParams tier) innerVk claim hop3Env = true ∧
        unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
        verifyAirSectionTransparentWith blake2bWhirOracle (hop3TierParams tier)
          (hop3PubIoBytes innerVk claim)
          (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
        extractWhirRoot0 whirBody = some outer.root0 ∧
        Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle (hop3TierParams tier) outer.zWhir outer.targets whirBody = true) := by
  have base := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hStatic).1).1
  rcases CheckedDag.prod_hop4_zk_qrom_end_to_end_soundness false tier preset hctx hmLe
      dag base hAccept with opening | air | htrace
  · exact .inl opening
  · exact .inr (.inl air)
  · obtain ⟨trace⟩ := htrace
    exact .inr (.inr (direct_trace hStatic hcfgValid hSem trace))

/-- Both gate tables are checked on the bridged path. Recovering a
chronological trace from the accepted Hop 4a bytes remains explicit.
The conclusion preserves both bound envelopes and the Hop 3 root check. -/
theorem bridged_qrom
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig}
    {ctx4b : WhirQromGenCtx} (hctx4b : ctx4b.OK) (hmLe : ctx4b.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {dag4b dag4a : Array DagEntry}
    {innerVk claim hop3Vk hop4aVk : Digest64} {env4b : ByteArray}
    (hStatic4b : checkDag true tier preset dag4b = true)
    (hStatic4a : checkDag false tier preset dag4a = true)
    (hAccept : verifyBoundHop4ZkForWhirVerWith
      (whirOracleOfDbFor ctx4b.numRounds D) (prodWhirVerConfigFor true tier preset) ctx4b.p innerVk claim hop3Vk env4b (some hop4aVk) = true)
    (hcfgValid : hop3Cfg.isValid = true)
    (hExtract4a : ∀ hop4aEnv : ByteArray,
      verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle (prodWhirVerConfigFor false tier preset)
        (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true →
      Nonempty (ChronWhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) (prodWhirVerConfigFor false tier preset) dag4a))
    (hSem4b : ∀ tape maxSteps, DagSatisfied dag4b tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor true tier preset).phaseTable (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk))
        (prodWhirVerConfigFor true tier preset).memSize maxSteps tape = some true →
      ¬ WhirVerSchedule.ChStuckOnTape tape ∧
      BridgedRemaining dag4b (prodWhirVerConfigFor false tier preset) (hop4M24TransParams preset)
        innerVk claim hop3Vk tape.dagRegs)
    (hSem4a : ∀ tape maxSteps, DagSatisfied dag4a tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ WhirVerSchedule.ChStuckOnTape tape ∧
      DirectRemaining dag4a hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs) :
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
      WhirForgeZkWithWeightGen
        { ctx4b with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
        outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirZkResult)
      (WExt : Fin (2 ^ (ctx4b.p.logNumRows - 1)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model)
      (wit : AirSectionZkWitness (whirOracleOfDbFor ctx4b.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves (prodWhirVerConfigFor true tier preset).phaseTable) ctx4b.p
        (Hop4ZkMaskLayout.build ctx4b.p.logNumRows)
        (hop4PubIoBytesOpt innerVk claim hop3Vk (some hop4aVk))
        (hop4WhirVerSignedPubEntriesOpt (prodWhirVerConfigFor true tier preset) innerVk claim hop3Vk (some hop4aVk)) outer)
      (y0 vDen0 : GoldilocksExt5)
      (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx4b.p.logNumRows + 2)).toList wit.gkrRecords.toList
        #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
      BadWhirVerAirZkTranscript dag4b WExt gMask wit y0 vDen0 chain) ∨
    (hop3VkDigest64 (hop3TierParams tier) innerVk = hop3Vk ∧
      hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
      (∃ hop4aEnv : ByteArray,
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle (prodWhirVerConfigFor false tier preset)
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) ∧
      ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg (hop3TierParams tier) innerVk claim hop3Env = true ∧
        unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
        verifyAirSectionTransparentWith blake2bWhirOracle (hop3TierParams tier)
          (hop3PubIoBytes innerVk claim)
          (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
        extractWhirRoot0 whirBody = some outer.root0 ∧
        Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle (hop3TierParams tier) outer.zWhir outer.targets whirBody = true) := by
  have base := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hStatic4b).1).1
  rcases CheckedDag.prod_hop4_zk_qrom_end_to_end_soundness true tier preset hctx4b hmLe
      dag4b base hAccept with opening | air | htrace
  · exact .inl opening
  · exact .inr (.inl air)
  obtain ⟨trace⟩ := htrace
  obtain ⟨tape, steps, sat, run⟩ := chron_whirVerAir_sound trace
  obtain ⟨progress, air⟩ := hSem4b tape (steps + 1) sat run
  obtain ⟨vk4a, env4a, accepted⟩ := prodBridged_h4bSound tier preset progress
    (bridged_spec hStatic4b sat air) run
  obtain ⟨trace4a⟩ := hExtract4a env4a accepted
  obtain ⟨vk3, hop3⟩ := direct_trace hStatic4a hcfgValid hSem4a trace4a
  exact .inr (.inr ⟨vk3, vk4a, ⟨env4a, accepted⟩, hop3⟩)

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkShift_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkShift_sound

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms direct_spec

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridged_spec

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms direct_qrom

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_zk_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms direct_zk_qrom

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridged_qrom

end Cryptix.CertiWHIR.Exec.TraceExtract.DagAir

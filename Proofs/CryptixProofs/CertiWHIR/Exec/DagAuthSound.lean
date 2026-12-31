import CryptixProofs.CertiWHIR.Exec.ProductionTrace

/-! # Authenticating schedule inputs from the compiled WHIR DAG

The static checker reads the same gate table that the trace authenticates.
Register lookups are proposals only. Each use checks the defining instruction
and its destination against the original array. The conclusions hold for
every assignment satisfying those gates.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Cryptix.CertiWHIR.Exec.TraceExtract.DagAuth

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.WhirVerTables
  Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.WhirVerSchedule hiding DagGateSat DagEntrySat DagSatisfied

private structure Index where
  dag : Array DagEntry
  owners : Array Nat

private def index (dag : Array DagEntry) : Index := Id.run do
  let mut owners := Array.replicate 32768 dag.size
  for h : i in [:dag.size] do
    match dag[i] with
    | .const r _ => owners := owners.setIfInBounds r i
    | .ops a b =>
      owners := owners.setIfInBounds a.to_ i
      owners := owners.setIfInBounds b.to_ i
  return ⟨dag, owners⟩

private def Index.entry (t : Index) (r : Nat) : Option DagEntry :=
  t.dag[t.owners.getD r t.dag.size]?

private def Index.literal (t : Index) (r : Nat) (v : Goldilocks) : Bool :=
  decide (t.entry r = some (.const r v))

private def Index.fma (t : Index) (r : Nat) : Option DagGate :=
  match t.entry r with
  | some (.ops a b) =>
    if a.to_ = r ∧ a.td ≠ dagInvSentinel then some a
    else if b.to_ = r ∧ b.td ≠ dagInvSentinel then some b
    else none
  | _ => none

/-- The compiler normalizes fan-out with gates of the form `1 * input + 0`. -/
private def Index.copySource (t : Index) (r : Nat) : Option Nat :=
  match t.fma r with
  | some g =>
    if t.literal g.ta Goldilocks.one && t.literal g.td Goldilocks.zero then some g.tb
    else none
  | none => none

private def Index.reads (t : Index) (r src : Nat) : Bool :=
  decide (r = src) || decide (t.copySource r = some src)

private def Index.checkConsts (t : Index) (p : WhirParams) (bridge : Bool) : Bool :=
  (Array.range H4MemLayout.nStartupConsts).all fun k =>
    match t.copySource (DagReg.constBase + k) with
    | none => false
    | some src => t.literal src (startupConstAt p bridge (H4MemLayout.initConstBase + k))

/-- Check the register carrying the positive power `batchGamma ^ (n+1)`. -/
private def Index.checkPower (t : Index) : Nat → Nat → Bool
  | 0, r => t.reads r DagReg.batchGamma
  | n + 1, r =>
    match t.fma r with
    | none => false
    | some g => t.reads g.ta DagReg.batchGamma && t.literal g.td Goldilocks.zero &&
      t.checkPower n g.tb

private def Index.checkSum (t : Index) : Nat → Nat → Bool
  | 0, r => t.reads r DagReg.targets
  | n + 1, r =>
    match t.fma r with
    | none => false
    | some g => t.reads g.ta (DagReg.targets + (n + 1)) && t.checkPower n g.tb &&
      t.checkSum n g.td

/-- The two authenticated slices: the 360 startup registers and the
initial batched claim over all twenty target registers. -/
def checkSlices (p : WhirParams) (bridge : Bool) (dag : Array DagEntry) : Bool :=
  let t := index dag
  t.checkConsts p bridge && t.checkSum 19 DagReg.outWhirInitClaim

section Lookup

variable {t : Index} {regs : Nat → GoldilocksExt5} {r : Nat}

private theorem entry_sat (hs : DagSatisfied t.dag regs) {e : DagEntry}
    (h : t.entry r = some e) : DagEntrySat regs e := by
  obtain ⟨hi, eq⟩ := Array.getElem?_eq_some_iff.mp h
  rw [← eq]
  exact hs _ hi

private theorem literal_sat (hs : DagSatisfied t.dag regs) {v : Goldilocks}
    (h : t.literal r v = true) : regs r = GoldilocksExt5.embed v := by
  exact entry_sat hs (r := r) (e := .const r v) (of_decide_eq_true h)

private theorem fma_sat (hs : DagSatisfied t.dag regs) {g : DagGate}
    (h : t.fma r = some g) :
    regs r = ((regs g.ta).mul (regs g.tb)).add (regs g.td) := by
  unfold Index.fma at h
  split at h
  · rename_i a b he
    have hab : DagGateSat regs a ∧ DagGateSat regs b := entry_sat hs he
    split at h
    · rename_i ha
      cases h
      rw [← ha.1]
      exact (ite_eq_right ha.2).mp hab.1
    · split at h
      · rename_i hb
        cases h
        rw [← hb.1]
        exact (ite_eq_right hb.2).mp hab.2
      · contradiction
  · contradiction

private theorem ext_one_mul (x : GoldilocksExt5) : GoldilocksExt5.one.mul x = x := by
  apply toModel_injective
  simp only [ext5_toModel_mul, ext5_toModel_one, one_mul]

private theorem copy_sat (hs : DagSatisfied t.dag regs) {src : Nat}
    (h : t.copySource r = some src) : regs r = regs src := by
  unfold Index.copySource at h
  split at h
  · rename_i g hg
    split at h
    · rename_i hc
      cases h
      obtain ⟨h1, h0⟩ := Bool.and_eq_true_iff.mp hc
      rw [fma_sat hs hg, literal_sat hs h1, literal_sat hs h0]
      change (GoldilocksExt5.one.mul _).add GoldilocksExt5.zero = _
      rw [ext5_add_zero, ext_one_mul]
    · contradiction
  · contradiction

private theorem reads_sat (hs : DagSatisfied t.dag regs) {src : Nat}
    (h : t.reads r src = true) : regs r = regs src := by
  simp only [Index.reads, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.elim (congrArg regs) (copy_sat hs)

private theorem consts_sat (hs : DagSatisfied t.dag regs) {p : WhirParams} {bridge : Bool}
    (h : t.checkConsts p bridge = true) :
    ∀ k < H4MemLayout.nStartupConsts, regs (DagReg.constBase + k) =
      GoldilocksExt5.embed (startupConstAt p bridge (H4MemLayout.initConstBase + k)) := by
  intro k hk
  unfold Index.checkConsts at h
  have hc := Array.all_eq_true.mp h k (by simpa using hk)
  simp only [Array.getElem_range] at hc
  split at hc
  · contradiction
  · rename_i src he
    exact (copy_sat hs he).trans (literal_sat hs hc)

private theorem power_sat (hs : DagSatisfied t.dag regs) {n : Nat}
    (h : t.checkPower n r = true) :
    regs r = WhirVerSchedule.powExt5 (regs DagReg.batchGamma) (n + 1) := by
  induction n generalizing r with
  | zero =>
    rw [reads_sat hs (show t.reads r DagReg.batchGamma = true from h)]
    rw [WhirVerSchedule.powExt5, WhirVerSchedule.powExt5, ext_one_mul]
  | succ n ih =>
    rw [Index.checkPower] at h
    split at h
    · contradiction
    · rename_i g hg
      obtain ⟨hab, hp⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hd⟩ := Bool.and_eq_true_iff.mp hab
      rw [fma_sat hs hg, reads_sat hs ha, literal_sat hs hd, ih hp]
      rw [show GoldilocksExt5.embed Goldilocks.zero = GoldilocksExt5.zero from rfl,
        ext5_add_zero, powExt5_succ_comm]

end Lookup

private def targetsOf (regs : Nat → GoldilocksExt5) :=
  Array.ofFn (n := 20) fun i => regs (DagReg.targets + i.val)

private def sumTo (regs : Nat → GoldilocksExt5) (n : Nat) :=
  (List.range n).foldl (fun acc i => acc.add
    (((powersExt5 (regs DagReg.batchGamma) 20)[i]!).mul (targetsOf regs)[i]!))
    GoldilocksExt5.zero

private theorem read_power (g : GoldilocksExt5) (n i : Nat) (hi : i < n) :
    (powersExt5 g n)[i]! = WhirVerSchedule.powExt5 g i := by
  have hp := powersExt5_spec g n
  have hi' : i < (powersExt5 g n).size := by rw [hp.1]; exact hi
  rw [getElem!_pos (powersExt5 g n) i hi', hp.2 i hi hi']

private theorem read_target (regs : Nat → GoldilocksExt5) (m n : Nat) (hn : n < m) :
    (Array.ofFn (n := m) (fun i => regs (DagReg.targets + i.val)))[n]! =
      regs (DagReg.targets + n) := by
  rw [getElem!_pos (Array.ofFn (n := m) (fun i => regs (DagReg.targets + i.val))) n
    (by simpa using hn), Array.getElem_ofFn]

private theorem sumTo_succ (regs : Nat → GoldilocksExt5) (n : Nat) (hn : n < 20) :
    sumTo regs (n+1) = (sumTo regs n).add
      ((WhirVerSchedule.powExt5 (regs DagReg.batchGamma) n).mul (regs (DagReg.targets + n))) := by
  unfold sumTo targetsOf
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    read_power _ _ _ hn, read_target _ _ _ hn]

private theorem sum_sat {t : Index} {regs : Nat → GoldilocksExt5} {r n : Nat}
    (hs : DagSatisfied t.dag regs) (h : t.checkSum n r = true) (hn : n < 20) :
    regs r = sumTo regs (n + 1) := by
  induction n generalizing r with
  | zero =>
    rw [reads_sat hs (show t.reads r DagReg.targets = true from h), sumTo_succ regs 0 hn,
      show sumTo regs 0 = GoldilocksExt5.zero from rfl, WhirVerSchedule.powExt5, ext_one_mul]
    apply toModel_injective
    simp only [ext5_toModel_add, ext5_toModel_zero, zero_add, Nat.add_zero]
  | succ n ih =>
    rw [Index.checkSum] at h
    split at h
    · contradiction
    · rename_i g hg
      obtain ⟨hab, hd⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      rw [fma_sat hs hg, reads_sat hs ha, power_sat hs hb, ih hd (by omega),
        sumTo_succ regs (n+1) hn]
      apply toModel_injective
      simp only [ext5_toModel_add, ext5_toModel_mul]
      ring

private theorem sumTo_eq (regs : Nat → GoldilocksExt5) :
    sumTo regs 20 = whirBatchedTarget (regs DagReg.batchGamma) (targetsOf regs) := by
  have hsize : (targetsOf regs).size = 20 := by simp [targetsOf]
  unfold whirBatchedTarget
  dsimp only
  rw [hsize, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  simp [sumTo, Std.Legacy.Range.size, List.range_eq_range']

/-- Both results are equalities on the registers extracted from the trace.
Every source, multiplier, addend and destination was checked in the DAG. -/
theorem checkSlices_sound {p : WhirParams} {bridge : Bool} {dag : Array DagEntry}
    {regs : Nat → GoldilocksExt5}
    (checked : checkSlices p bridge dag = true) (hs : DagSatisfied dag regs) :
    (∀ k < H4MemLayout.nStartupConsts, regs (DagReg.constBase + k) =
      GoldilocksExt5.embed (startupConstAt p bridge (H4MemLayout.initConstBase + k))) ∧
    (regs DagReg.outWhirInitClaim = whirBatchedTarget (regs DagReg.batchGamma)
      (Array.ofFn (n := 20) fun c => regs (DagReg.targets + c.val))) := by
  have h : DagSatisfied (index dag).dag regs := hs
  obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨consts_sat h hc, (sum_sat h ht (by decide)).trans (sumTo_eq regs)⟩

/-- The four remaining algebraic outputs of `WhirVerDagSpec`. These are
still obligations on the actual register assignment. In particular the
signed public fraction uses the selected inner program and public inputs. -/
structure AirOutputs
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
  hShiftRhs :
    let mIn := innerParams.logNumRows
    let mHi := mIn - 2
    let zHi := Array.ofFn (n := mHi) fun i => dagRegs (DagReg.zHi + i.val)
    let zWhir := Array.ofFn (n := mIn) fun i => dagRegs (DagReg.zWhir + i.val)
    let targets := Array.ofFn (n := 20) fun c => dagRegs (DagReg.targets + c.val)
    ∃ (wA wB wS wC : GoldilocksExt5),
      evalShiftBatchWeights
        (dagRegs DagReg.z0) (dagRegs DagReg.z1)
        (dagRegs DagReg.muA) (dagRegs DagReg.muB)
        (dagRegs DagReg.muC) (dagRegs DagReg.muD)
        zHi zWhir = some (wA, wB, wS, wC) ∧
      evalShiftBatchTarget wA wB wS wC (dagRegs DagReg.gammaSh) targets =
        some (dagRegs DagReg.outShiftRhs)

abbrev DirectAirOutputs (hop3Cfg : CoreProgramConfig) (hop3Params : WhirParams)
    (innerVk claim : Digest64) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  AirOutputs hop3Params
    (hop3SignedPubEntries hop3Cfg innerVk claim)
    evalCoreBankedAirResidual evalCore16LogupLeaves
    innerVk claim none dagRegs

/-- Bridged `Hop 4b` `WhirVerDag` specification (inner `Hop 4a` `WhirVerAir`). -/
abbrev BridgedAirOutputs (cfg4a : WhirVerConfig) (hop4aParams : WhirParams)
    (innerVk claim hop3Vk : Digest64) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  AirOutputs hop4aParams
    (hop4WhirVerSignedPubEntries cfg4a innerVk claim hop3Vk)
    evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg4a.phaseTable)
    innerVk claim (some hop3Vk) dagRegs

/-- Check the authenticated table and its two schedule-dependent slices.
Unused preset values in a direct schedule still select the production table. -/
def checkScheduleDag (bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset)
    (dag : Array DagEntry) : Bool :=
  checkProductionDag (prodWhirVerConfigFor bridge tier preset) dag &&
  checkSlices (if bridge then hop4M24TransParams preset else hop3TierParams tier) bridge dag

theorem direct_spec {tier : Hop3Tier} {preset : Hop4Preset} {dag : Array DagEntry}
    {regs : Nat → GoldilocksExt5} {cfg : CoreProgramConfig} {vk claim : Digest64}
    (checked : checkScheduleDag false tier preset dag = true)
    (hs : DagSatisfied dag regs)
    (air : DirectAirOutputs cfg (hop3TierParams tier) vk claim regs) :
    DirectHop3DagSpec cfg (hop3TierParams tier) vk claim regs := by
  obtain ⟨hc, ht⟩ := checkSlices_sound (Bool.and_eq_true_iff.mp checked).2 hs
  exact ⟨hc, air.hPubRat, air.hAirRhs, air.hShiftClaim, air.hShiftRhs, ht⟩

theorem bridged_spec {tier : Hop3Tier} {preset : Hop4Preset} {dag : Array DagEntry}
    {regs : Nat → GoldilocksExt5} {vk claim h3 : Digest64}
    (checked : checkScheduleDag true tier preset dag = true)
    (hs : DagSatisfied dag regs)
    (air : BridgedAirOutputs (prodWhirVerConfigFor false tier preset) (hop4M24TransParams preset)
      vk claim h3 regs) :
    BridgedHop4aDagSpec (prodWhirVerConfigFor false tier preset) (hop4M24TransParams preset)
      vk claim h3 regs := by
  obtain ⟨hc, ht⟩ := checkSlices_sound (Bool.and_eq_true_iff.mp checked).2 hs
  exact ⟨hc, air.hPubRat, air.hAirRhs, air.hShiftClaim, air.hShiftRhs, ht⟩

open Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3AirSound

/-- Direct transparent extraction retains both exceptional cases. The
accepted tape supplies the remaining four outputs and the challenger
progress obligation. The static checker supplies the other two fields. -/
theorem direct_qrom
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig}
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {innerVk claim hop3Vk : Digest64} {env : ByteArray}
    (dag : Array DagEntry)
    (hStatic : checkScheduleDag false tier preset dag = true)
    (hAccept : verifyBoundHop4TransparentForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) (prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env none = true)
    (hcfgValid : hop3Cfg.isValid = true)
    (hSem : ∀ tape maxSteps, DagSatisfied dag tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ WhirVerSchedule.ChStuckOnTape tape ∧
      DirectAirOutputs hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs) :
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
  refine CheckedDag.prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent
    tier preset hctx hmLe dag (Bool.and_eq_true_iff.mp hStatic).1 hAccept hcfgValid ?_
  intro tape n hs run
  obtain ⟨progress, air⟩ := hSem tape n hs run
  exact ⟨progress, direct_spec hStatic hs air⟩

/-- The bridged route checks both gate tables. The inner transparent
trace must still be extracted for the accepted Hop 4a bytes. -/
theorem bridged_qrom
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig}
    {ctx4b : WhirQromGenCtx} (hctx4b : ctx4b.OK) (hmLe : ctx4b.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {dag4b dag4a : Array DagEntry}
    {innerVk claim hop3Vk hop4aVk : Digest64} {env4b : ByteArray}
    (hStatic4b : checkScheduleDag true tier preset dag4b = true)
    (hStatic4a : checkScheduleDag false tier preset dag4a = true)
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
      BridgedAirOutputs (prodWhirVerConfigFor false tier preset) (hop4M24TransParams preset)
        innerVk claim hop3Vk tape.dagRegs)
    (hSem4a : ∀ tape maxSteps, DagSatisfied dag4a tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ WhirVerSchedule.ChStuckOnTape tape ∧
      DirectAirOutputs hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs) :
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
      ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
        Cryptix.CertiWHIR.verifyTransparentMulti (hop3TierParams tier) zWhir targets hop3Body = true) := by
  refine CheckedDag.prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti
    tier preset hctx4b hmLe (Bool.and_eq_true_iff.mp hStatic4b).1 hAccept hcfgValid
    hExtract4a ?_ ?_
  · intro tape n hs run
    obtain ⟨progress, air⟩ := hSem4b tape n hs run
    exact ⟨progress, bridged_spec hStatic4b hs air⟩
  · intro tape n hs run
    obtain ⟨progress, air⟩ := hSem4a tape n hs run
    exact ⟨progress, direct_spec hStatic4a hs air⟩

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAuth.checkSlices_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkSlices_sound

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAuth.direct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms direct_spec

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAuth.bridged_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridged_spec

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAuth.direct_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms direct_qrom

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.DagAuth.bridged_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridged_qrom

end Cryptix.CertiWHIR.Exec.TraceExtract.DagAuth

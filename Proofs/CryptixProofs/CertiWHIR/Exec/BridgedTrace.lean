import CryptixProofs.CertiWHIR.Exec.DagAirOutputs
import CryptixProofs.CertiWHIR.P3.WhirExt5Sound

/-! # Checking the recovered Hop 4a envelope on the same oracle database

The bridged schedule yields concrete verification of an inner transparent
envelope. Apply the database verifier to exactly those bytes. A rejection
retains the concrete check and the differing AIR or WHIR result. Acceptance
allows the existing transparent extraction theorem to supply the next step.
This decomposition assigns no probability to the oracle disagreement.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.WhirVerTables Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.WhirVerScheduleSound
  Cryptix.CertiWHIR.P3.WhirExt5Sound
open DagAir (checkDag DirectRemaining BridgedRemaining bridged_spec)

/-- Only the preset fixes the transparent ladder. Each opening event
instantiates its evaluation point and targets with the transcript outputs. -/
def transparentCtx (preset : Hop4Preset) : WhirQromGenCtx :=
  match preset with
  | .v7J => hop4V7JM24TransCtx #[] #[]
  | .cdhz25 => hop4Cdhz25M24TransCtx #[] #[]

/-- The production hiding and transparent contexts both make five rounds.
The same database oracle is used in the two verifier calls. -/
theorem production_contexts (preset : Hop4Preset) :
    let b := prodHop4M23ZkCtx preset #[] #[]
    let a := transparentCtx preset
    b.OK ∧ b.p = hop4ProdParams preset .zk ∧ b.p.logNumRows = 23 ∧ b.numRounds = 5 ∧
    a.OK ∧ a.p = hop4M24TransParams preset ∧ a.p.logNumRows = 24 ∧ a.numRounds = 5 := by
  refine ⟨prodHop4M23ZkCtx_ok preset _ _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases preset <;> rfl
  · cases preset <;> rfl
  · cases preset
    · exact hop4V7JM24TransCtx_ok _ _
    · exact hop4Cdhz25M24TransCtx_ok _ _
  · cases preset <;> rfl
  · cases preset <;> rfl
  · cases preset <;> rfl

/-- The two oracle calls on one unpacked envelope. If the database AIR
returns the identical record, the verifier must disagree on the WHIR body. -/
def OracleDisagreement (D : WhirQromX → Option WhirQromY) (cfg : WhirVerConfig)
    (p : WhirParams) (innerVk claim hop3Vk : Digest64) (env : ByteArray) : Prop :=
  let pub := hop4PubIoBytesOpt innerVk claim hop3Vk none
  let signed := hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk none
  let db := whirOracleOfDbFor 5 D
  ∃ (air body : ByteArray) (outer : OuterAirTransparentResult),
    unpackAirEnvelope env .transparent = some (air, body) ∧
    verifyWhirVerAirSectionTransparentWith blake2bWhirOracle cfg.phaseTable p pub signed air =
      some outer ∧
    extractWhirRoot0 body = some outer.root0 ∧
    verifyTransparentMultiWith blake2bWhirOracle p outer.zWhir outer.targets body = true ∧
    (verifyWhirVerAirSectionTransparentWith db cfg.phaseTable p pub signed air ≠ some outer ∨
      verifyTransparentMultiWith db p outer.zWhir outer.targets body = false)

theorem disagreement_of_rejection {D : WhirQromX → Option WhirQromY} {cfg : WhirVerConfig}
    {p : WhirParams} {innerVk claim hop3Vk : Digest64} {env : ByteArray}
    (concrete : verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg p
      innerVk claim hop3Vk env none = true)
    (rejected : verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor 5 D) cfg p
      innerVk claim hop3Vk env none = false) :
    OracleDisagreement D cfg p innerVk claim hop3Vk env := by
  obtain ⟨mode, shape, cols, valid, air, body, outer, unpack, sectionOk, root, whir⟩ :=
    verifyBoundHop4TransparentForWhirVerWith_binds_root0_and_whir blake2bWhirOracle
      cfg p innerVk claim hop3Vk env none concrete
  refine ⟨air, body, outer, unpack, sectionOk, root, whir, ?_⟩
  apply or_iff_not_imp_left.mpr
  intro same
  have agree := not_not.mp same
  cases h : verifyTransparentMultiWith (whirOracleOfDbFor 5 D) p outer.zWhir outer.targets body
  · rfl
  · simp [verifyBoundHop4TransparentForWhirVerWith, mode, shape, cols, valid, unpack, agree,
      root, h] at rejected

/-- Production Hop 4b to Hop 3 composition. The accepted outer run
determines the concrete Hop 4a envelope. Rejection on the same database
is separate from both layers' opening and AIR events. The successful
branch provides the entire verified Hop 3 envelope and its public inputs.
The remaining schedule obligations still apply to the accepted tapes. -/
theorem bridged_qrom
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig}
    {D : WhirQromX → Option WhirQromY}
    {dag4b dag4a : Array DagEntry}
    {innerVk claim hop3Vk hop4aVk : Digest64} {env4b : ByteArray}
    (hStatic4b : checkDag true tier preset dag4b = true)
    (hStatic4a : checkDag false tier preset dag4a = true)
    (hAccept : verifyBoundHop4ZkForWhirVerWith
      (whirOracleOfDbFor 5 D) (prodWhirVerConfigFor true tier preset) (hop4ProdParams preset .zk)
      innerVk claim hop3Vk env4b (some hop4aVk) = true)
    (hcfgValid : hop3Cfg.isValid = true)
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
    let ctx4b := prodHop4M23ZkCtx preset #[] #[]
    let ctx4a := transparentCtx preset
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
    (hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
      ∃ env4a : ByteArray,
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
          (prodWhirVerConfigFor false tier preset) (hop4M24TransParams preset)
          innerVk claim hop3Vk env4a none = true ∧
        (let dbCheck := verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor 5 D)
           (prodWhirVerConfigFor false tier preset) (hop4M24TransParams preset)
           innerVk claim hop3Vk env4a none
         (dbCheck = false ∧ OracleDisagreement D (prodWhirVerConfigFor false tier preset)
           (hop4M24TransParams preset) innerVk claim hop3Vk env4a) ∨
         (dbCheck = true ∧
          ((∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
            WhirForgeTransparentGen { ctx4a with evalPointArr := outer.zWhir, targetsArr := outer.targets }
              (fun _ : Unit => whirBody) ((), D)) ∨
          (∃ (outer : OuterAirTransparentResult)
            (W : Fin (2 ^ (ctx4a.p.logNumRows - 2)) → MacroRow Goldilocks)
            (wit : AirSectionTransWitness (whirOracleOfDbFor ctx4a.numRounds D)
              evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves (prodWhirVerConfigFor false tier preset).phaseTable) ctx4a.p
              (hop4PubIoBytesOpt innerVk claim hop3Vk none)
              (hop4WhirVerSignedPubEntriesOpt (prodWhirVerConfigFor false tier preset) innerVk claim hop3Vk none) outer)
            (den0 : GoldilocksExt5)
            (chain : GkrTransChain 0 (gkrLayerSchedule (ctx4a.p.logNumRows + 2)).toList
              #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
            BadWhirVerAirTransTranscript dag4a W wit den0 chain) ∨
          (hop3VkDigest64With blake2bWhirOracle (hop3TierParams tier) innerVk = hop3Vk ∧
            ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
              verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg (hop3TierParams tier)
                innerVk claim hop3Env = true ∧
              unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
              verifyAirSectionTransparentWith blake2bWhirOracle (hop3TierParams tier)
                (hop3PubIoBytes innerVk claim)
                (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
              extractWhirRoot0 whirBody = some outer.root0 ∧
              Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle (hop3TierParams tier)
                outer.zWhir outer.targets whirBody = true))))) := by
  obtain ⟨okB, paramsB, rowsB, roundsB, okA, paramsA, rowsA, roundsA⟩ :=
    production_contexts preset
  have boundB : (prodHop4M23ZkCtx preset #[] #[]).p.logNumRows ≤ 27 := by rw [rowsB]; decide
  have boundA : (transparentCtx preset).p.logNumRows ≤ 27 := by rw [rowsA]; decide
  have base := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hStatic4b).1).1
  rw [← roundsB, ← paramsB] at hAccept
  rcases CheckedDag.prod_hop4_zk_qrom_end_to_end_soundness true tier preset okB boundB
      dag4b base hAccept with opening | air | htrace
  · exact .inl opening
  · exact .inr (.inl air)
  obtain ⟨trace⟩ := htrace
  obtain ⟨tape, steps, sat, run⟩ := chron_whirVerAir_sound trace
  obtain ⟨progress, air⟩ := hSem4b tape (steps + 1) sat run
  obtain ⟨vk4a, env4a, accepted⟩ := prodBridged_h4bSound tier preset progress
    (bridged_spec hStatic4b sat air) run
  refine .inr (.inr ⟨vk4a, env4a, accepted, ?_⟩)
  cases db : verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor 5 D)
      (prodWhirVerConfigFor false tier preset) (hop4M24TransParams preset)
      innerVk claim hop3Vk env4a none with
  | false => exact .inl ⟨rfl, disagreement_of_rejection accepted db⟩
  | true =>
    refine .inr ⟨rfl, ?_⟩
    rw [← roundsA, ← paramsA] at db
    exact DagAir.direct_qrom tier preset okA boundA dag4a hStatic4a db hcfgValid hSem4a

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.production_contexts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms production_contexts

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.disagreement_of_rejection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disagreement_of_rejection

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.bridged_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridged_qrom

end Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace

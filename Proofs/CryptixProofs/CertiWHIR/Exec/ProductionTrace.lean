import CryptixProofs.CertiWHIR.Exec.TraceExtract
import CryptixProofs.CertiWHIR.Exec.TraceExtract.ProductionDag
import CryptixProofs.CertiWHIR.Exec.WhirVerScheduleSound

/-!
# Trace extraction on the production WHIR phase tables

The static DAG comes from the program build. The checker authenticates its
canonical bytes and validates its outputs. The phase table certificates are
proved for all production configurations. The trace theorems retain exactly
the opening, weighted hiding and AIR alternatives from the generic extraction theorems.

The schedule corollaries state the remaining semantic obligations explicitly.
Gate satisfaction alone does not prove the compiled DAG computes its specified
functions. The bridge also needs an inner trace for the accepted Hop 4a bytes.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract.CheckedDag

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
  Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.Merkle.Blake2b8Way
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3AirSound
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.WhirVerTables
  Cryptix.CertiWHIR.Exec.WhirVerScheduleSound
open scoped BigOperators

theorem prod_hop4_transparent_qrom_end_to_end_soundness
    (bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry)
    (hStatic : checkProductionDag (prodWhirVerConfigFor bridge tier preset) dag = true)
    (hAccept : verifyBoundHop4TransparentForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) (prodWhirVerConfigFor bridge tier preset) ctx.p innerVk claim hop3Vk env hop4aVk? = true) :
    (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
      WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
        (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness (whirOracleOfDbFor ctx.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves (prodWhirVerConfigFor bridge tier preset).phaseTable) ctx.p
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt (prodWhirVerConfigFor bridge tier preset) innerVk claim hop3Vk hop4aVk?) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
    Nonempty (ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) (prodWhirVerConfigFor bridge tier preset) dag) := by
  obtain ⟨cert, hsafe⟩ := prodWhirVerConfigFor_dagPushSafe bridge tier preset
  have hwf := checkPhaseTableWellFormed_sound
    (prodWhirVerConfigFor_checkPhaseTableWellFormed bridge tier preset)
  obtain ⟨hlen, hdig, hssa, hout⟩ := checkProductionDag_sound hStatic
  exact hop4_transparent_qrom_end_to_end_soundness hctx hmLe dag (cert := cert) hwf hsafe hssa hout hlen hdig hAccept

theorem prod_hop4_zk_qrom_end_to_end_soundness
    (bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry)
    (hStatic : checkProductionDag (prodWhirVerConfigFor bridge tier preset) dag = true)
    (hAccept : verifyBoundHop4ZkForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) (prodWhirVerConfigFor bridge tier preset) ctx.p innerVk claim hop3Vk env hop4aVk? = true) :
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
      WhirForgeZkWithWeightGen
        { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
        outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirZkResult)
      (WExt : Fin (2 ^ (ctx.p.logNumRows - 1)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model)
      (wit : AirSectionZkWitness (whirOracleOfDbFor ctx.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves (prodWhirVerConfigFor bridge tier preset).phaseTable) ctx.p
        (Hop4ZkMaskLayout.build ctx.p.logNumRows)
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt (prodWhirVerConfigFor bridge tier preset) innerVk claim hop3Vk hop4aVk?) outer)
      (y0 vDen0 : GoldilocksExt5)
      (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList wit.gkrRecords.toList
        #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
      BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain) ∨
    Nonempty (ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) (prodWhirVerConfigFor bridge tier preset) dag) := by
  obtain ⟨cert, hsafe⟩ := prodWhirVerConfigFor_dagPushSafe bridge tier preset
  have hwf := checkPhaseTableWellFormed_sound
    (prodWhirVerConfigFor_checkPhaseTableWellFormed bridge tier preset)
  obtain ⟨hlen, hdig, hssa, hout⟩ := checkProductionDag_sound hStatic
  exact hop4_zk_qrom_end_to_end_soundness hctx hmLe dag (cert := cert) hwf hsafe hssa hout hlen hdig hAccept

/-- Direct Hop 4 composition with the compiled schedule. The semantic obligations
are restricted to tapes that both satisfy this DAG and accept. -/
theorem prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig}
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {innerVk claim hop3Vk : Digest64} {env : ByteArray}
    (dag : Array DagEntry)
    (hStatic : checkProductionDag (prodWhirVerConfigFor false tier preset) dag = true)
    (hAccept : verifyBoundHop4TransparentForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) (prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env none = true)
    (hcfgValid : hop3Cfg.isValid = true)
    (hSem : ∀ tape maxSteps, DagSatisfied dag tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ WhirVerSchedule.ChStuckOnTape tape ∧
      WhirVerSchedule.DirectHop3DagSpec hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs) :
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
  rcases prod_hop4_transparent_qrom_end_to_end_soundness false tier preset hctx hmLe
      dag hStatic hAccept with opening | air | htrace
  · exact Or.inl opening
  · exact Or.inr (Or.inl air)
  · obtain ⟨trace⟩ := htrace
    refine Or.inr (Or.inr (chron_hop4_air_implies_verifyBoundHop3Transparent trace ?_))
    intro tape n hsat hrun
    obtain ⟨hno, hspec⟩ := hSem tape n hsat hrun
    exact prodDirect_hScheduleSound tier preset hno hcfgValid hspec hrun

/-- Bridge from Hop 4b through the authenticated Hop 4a input. -/
theorem prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig}
    {ctx4b : WhirQromGenCtx} (hctx4b : ctx4b.OK) (hmLe : ctx4b.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {dag4b dag4a : Array DagEntry}
    {innerVk claim hop3Vk hop4aVk : Digest64} {env4b : ByteArray}
    (hStatic : checkProductionDag (prodWhirVerConfigFor true tier preset) dag4b = true)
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
      WhirVerSchedule.BridgedHop4aDagSpec (prodWhirVerConfigFor false tier preset) (hop4M24TransParams preset)
        innerVk claim hop3Vk tape.dagRegs)
    (hSem4a : ∀ tape maxSteps, DagSatisfied dag4a tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ WhirVerSchedule.ChStuckOnTape tape ∧
      WhirVerSchedule.DirectHop3DagSpec hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs) :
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
  rcases prod_hop4_zk_qrom_end_to_end_soundness true tier preset hctx4b hmLe
      dag4b hStatic hAccept with opening | air | htrace
  · exact Or.inl opening
  · exact Or.inr (Or.inl air)
  · obtain ⟨trace⟩ := htrace
    have direct : ∀ tape maxSteps, DagSatisfied dag4a tape.dagRegs →
        runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
          (hop4PubIoMap innerVk claim hop3Vk)
          (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
        hop3VkDigest64 (hop3TierParams tier) innerVk = hop3Vk ∧
        ∃ env : ByteArray, verifyBoundHop3TransparentForProgWith blake2bWhirOracle
          hop3Cfg (hop3TierParams tier) innerVk claim env = true := by
      intro tape n hsat hrun
      obtain ⟨hno, hspec⟩ := hSem4a tape n hsat hrun
      exact prodDirect_hScheduleSound tier preset hno hcfgValid hspec hrun
    refine Or.inr (Or.inr (chron_hop4_bridge_zk_implies_verifyTransparentMulti
      (preset := preset) trace ?_ direct))
    intro tape n hsat hrun
    obtain ⟨hno, hspec⟩ := hSem4b tape n hsat hrun
    obtain ⟨hvk, env, ok⟩ := prodBridged_h4bSound tier preset hno hspec hrun
    obtain ⟨t⟩ := hExtract4a env ok
    have h3 := (chron_hop4_air_implies_verifyTransparentMulti t direct).1
    exact ⟨h3, hvk, env, t, ok⟩

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.CheckedDag.prod_hop4_transparent_qrom_end_to_end_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prod_hop4_transparent_qrom_end_to_end_soundness

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.CheckedDag.prod_hop4_zk_qrom_end_to_end_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prod_hop4_zk_qrom_end_to_end_soundness

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.CheckedDag.prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.CheckedDag.prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti

end Cryptix.CertiWHIR.Exec.TraceExtract.CheckedDag

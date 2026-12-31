/-
  Proofs/CryptixProofs/CertiWHIR/Exec/TraceExtract/DagPushCerts.lean
  ------------------------------------------------------------------
  Unified production PCC safety & well-formedness theorems covering all 9
  `prodWhirVerConfigFor` configurations (`direct_{s1,s5,s8}` and
  `bridged_{s1,s5,s8}_{v7J,cdhz25}`), purely kernel-decided (`decide +kernel`,
  strictly `⊆ [propext, Classical.choice, Quot.sound]`, ZERO `native_decide`).
-/

import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushCertS1
import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushCertS5
import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushCertS8
import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushCertBridged

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.WhirVerTables

/-- Every production `prodWhirVerConfigFor` (all 9 `(viaM24Bridge, tier, preset)` configs!)
satisfies `checkDagPushSafe`. -/
theorem prodWhirVerConfigFor_dagPushSafe (viaM24Bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset) :
    ∃ cert, checkDagPushSafe (prodWhirVerConfigFor viaM24Bridge tier preset).phaseTable
      (prodWhirVerConfigFor viaM24Bridge tier preset).memSize cert = true := by
  match viaM24Bridge, tier, preset with
  | false, .s1, _ => exact ⟨certDirectS1, whirVerPhaseTable_direct_s1_dagPushSafe⟩
  | false, .s5, _ => exact ⟨certDirectS5, whirVerPhaseTable_direct_s5_dagPushSafe⟩
  | false, .s8, _ => exact ⟨certDirectS8, whirVerPhaseTable_direct_s8_dagPushSafe⟩
  | true, .s1, .v7J    => exact ⟨certBridged, whirVerPhaseTable_bridged_s1_v7J_dagPushSafe⟩
  | true, .s1, .cdhz25 => exact ⟨certBridged, whirVerPhaseTable_bridged_s1_v7J_dagPushSafe⟩
  | true, .s5, .v7J    => exact ⟨certBridged, whirVerPhaseTable_bridged_s1_v7J_dagPushSafe⟩
  | true, .s5, .cdhz25 => exact ⟨certBridged, whirVerPhaseTable_bridged_s1_v7J_dagPushSafe⟩
  | true, .s8, .v7J    => exact ⟨certBridged, whirVerPhaseTable_bridged_s1_v7J_dagPushSafe⟩
  | true, .s8, .cdhz25 => exact ⟨certBridged, whirVerPhaseTable_bridged_s1_v7J_dagPushSafe⟩

/-- Every production `prodWhirVerConfigFor` satisfies `checkPhaseTableWellFormed`. -/
theorem prodWhirVerConfigFor_checkPhaseTableWellFormed
    (viaM24Bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset) :
    checkPhaseTableWellFormed (prodWhirVerConfigFor viaM24Bridge tier preset).phaseTable = true := by
  match viaM24Bridge, tier, preset with
  | false, .s1, _ => exact whirVerPhaseTable_direct_s1_wf
  | false, .s5, _ => exact whirVerPhaseTable_direct_s5_wf
  | false, .s8, _ => exact whirVerPhaseTable_direct_s8_wf
  | true, .s1, .v7J    => exact whirVerPhaseTable_bridged_s1_v7J_wf
  | true, .s1, .cdhz25 => exact whirVerPhaseTable_bridged_s1_v7J_wf
  | true, .s5, .v7J    => exact whirVerPhaseTable_bridged_s1_v7J_wf
  | true, .s5, .cdhz25 => exact whirVerPhaseTable_bridged_s1_v7J_wf
  | true, .s8, .v7J    => exact whirVerPhaseTable_bridged_s1_v7J_wf
  | true, .s8, .cdhz25 => exact whirVerPhaseTable_bridged_s1_v7J_wf

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.prodWhirVerConfigFor_dagPushSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prodWhirVerConfigFor_dagPushSafe

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.prodWhirVerConfigFor_checkPhaseTableWellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prodWhirVerConfigFor_checkPhaseTableWellFormed

end Cryptix.CertiWHIR.Exec.TraceExtract

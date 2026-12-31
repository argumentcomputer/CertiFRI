/-
  Proofs/CryptixProofs/CertiWHIR/Exec/TraceExtract/DagPushCertBridged.lean
  ------------------------------------------------------------------------
  Kernel-decided PCC safety & well-formedness certificates for `whirVerPhaseTable_bridged_s1_v7J`.
-/

import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushCertBase

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Cryptix.CertiWHIR.WhirVerTables

set_option maxRecDepth 2000 in
theorem whirVerPhaseTable_bridged_s1_v7J_dagPushSafe :
    checkDagPushSafe whirVerPhaseTable_bridged_s1_v7J 7564 certBridged = true := by
  unfold checkDagPushSafe
  rw [whirVerPhaseTable_bridged_s1_v7J_size]
  unfold whirVerPhaseTable_bridged_s1_v7J
  simp only [Array.toList_append, checkOnePassList_append, List.length_append, Array.length_toList]
  decide +kernel

theorem whirVerPhaseTable_bridged_s1_v7J_wf :
    checkPhaseTableWellFormed whirVerPhaseTable_bridged_s1_v7J = true := by
  unfold checkPhaseTableWellFormed
  rw [whirVerPhaseTable_bridged_s1_v7J_size]
  unfold whirVerPhaseTable_bridged_s1_v7J
  simp only [Array.toList_append, List.all_append]
  decide +kernel

end Cryptix.CertiWHIR.Exec.TraceExtract

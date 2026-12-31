/-
  Proofs/CryptixProofs/CertiWHIR/Exec/TraceExtract/DagPushCertS5.lean
  -------------------------------------------------------------------
  Kernel-decided PCC safety & well-formedness certificates for `whirVerPhaseTable_direct_s5`.
-/

import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushCertBase

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Cryptix.CertiWHIR.WhirVerTables

set_option maxRecDepth 2000 in
theorem whirVerPhaseTable_direct_s5_dagPushSafe :
    checkDagPushSafe whirVerPhaseTable_direct_s5 9100 certDirectS5 = true := by
  unfold checkDagPushSafe
  rw [whirVerPhaseTable_direct_s5_size]
  unfold whirVerPhaseTable_direct_s5
  simp only [Array.toList_append, checkOnePassList_append, List.length_append, Array.length_toList]
  decide +kernel

theorem whirVerPhaseTable_direct_s5_wf :
    checkPhaseTableWellFormed whirVerPhaseTable_direct_s5 = true := by
  unfold checkPhaseTableWellFormed
  rw [whirVerPhaseTable_direct_s5_size]
  unfold whirVerPhaseTable_direct_s5
  simp only [Array.toList_append, List.all_append]
  decide +kernel

end Cryptix.CertiWHIR.Exec.TraceExtract

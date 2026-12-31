import CryptixProofs.CertiWHIR
import Lean

/- Run from the Cryptix Proofs package after building its WHIR root. This
checks the import closure before inspecting the eight trace declarations. -/
open Lean Cryptix.CertiWHIR.Exec.TraceExtract

run_meta do
  let env ← getEnv
  let kenv := env.checked.get
  -- A module omitted from the umbrella would evade a check of imported
  -- declarations alone. Include every tracked WHIR module in this audit.
  let tracked ← IO.Process.run { cmd := "git", args := #["ls-files", "--error-unmatch", "--",
    "CryptixProofs/CertiWHIR.lean", "CryptixProofs/CertiWHIR/*.lean"] }
  let files := (tracked.splitOn "\n").filter (·.endsWith ".lean")
  unless files.contains "CryptixProofs/CertiWHIR.lean" && files.length > 1 do
    throwError "No tracked WHIR proof tree found"
  for file in files do
    let moduleName := ((file.dropEnd 5).toString.replace "/" ".").toName
    unless env.header.moduleNames.contains moduleName do
      throwError "Missing WHIR import {moduleName}"
  IO.println s!"OK {files.length} tracked WHIR modules covered by CryptixProofs.CertiWHIR"
  let generic := #[``hop4_transparent_qrom_end_to_end_soundness,
    ``hop4_transparent_qrom_implies_verifyBoundHop3Transparent,
    ``hop4_zk_qrom_end_to_end_soundness,
    ``hop4_bridge_zk_qrom_implies_verifyTransparentMulti]
  let prod := #[``CheckedDag.prod_hop4_transparent_qrom_end_to_end_soundness,
    ``CheckedDag.prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent,
    ``CheckedDag.prod_hop4_zk_qrom_end_to_end_soundness,
    ``CheckedDag.prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in generic ++ prod do
    let some (.thmInfo t) := kenv.constants.find? root
      | throwError "Missing theorem {root}"
    let names := t.type.getUsedConstants
    if names.contains ``WhirVerDagPushOk then
      throwError "Unexpected trace assumption or alternative in {root}"
    let expected := if prod.contains root then #[``checkProductionDag] else
      #[``checkDagPushSafe, ``DagOutputsOutside]
    for marker in expected do
      unless names.contains marker do
        throwError "Missing checked precondition {marker} in {root}"
    let axs ← collectAxioms root
    unless axs.all (allowed.contains ·) do
      throwError "Unexpected axioms in {root} {axs}"
    let mut seen : NameSet := {}
    let mut queue := #[root]
    while h : queue.size > 0 do
      let n := queue.back
      queue := queue.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := kenv.constants.find? n | continue
      let some body := c.value? (allowOpaque := true) | continue
      for name in body.getUsedConstants do
        if (`Cryptix.CertiWHIR.Exec.TraceExtract).isPrefixOf name then
          queue := queue.push name
    let static := if prod.contains root then
      #[``checkProductionDag_sound, ``prodWhirVerConfigFor_dagPushSafe,
        ``prodWhirVerConfigFor_checkPhaseTableWellFormed] else #[]
    for required in static ++ #[``checkDagPushSafe_sound, ``whirVer_dagPushOk_of_checkDagPushSafe] do
      unless seen.contains required do
        throwError "No proof dependency from {root} to {required}"
    IO.println s!"OK {root} checked DAG premises, safety-proof dependency, axioms {axs}"

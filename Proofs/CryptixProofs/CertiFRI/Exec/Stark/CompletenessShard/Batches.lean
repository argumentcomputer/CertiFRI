import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Committed

/-!
# The batches of the honest prover

The pinned shape of a shard whose witness and key pass their checks has a matrix in every batch,
every matrix is opened at some point, and the matrices of each batch, with the rows of the
committed data of the honest prover (`HonestProver.inputMatrices`), are those the prover commits
to: `stage1Mats`, `stage2Mats`, `quotientMats` and `fixedMatsF`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

omit [FieldOps EF] [ExtensionOps F EF] [Field K] [DecidableEq K] in
/-- The shapes of the trace batches are not empty when some circuit is active. -/
theorem traceShapes_ne_nil {act : List ℕ} (hne : act ≠ []) (logDegrees : Array ℕ)
    (width : ℕ → ℕ) (np : ℕ) : traceShapes act logDegrees width np ≠ [] := by
  simpa [traceShapes] using hne

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] in
/-- **Every batch of the pinned shape has a matrix.** -/
theorem ne_nil_of_mem_starkShapePinned
    (hcommit : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    {w : ShardWitness F} (hw : shardWitnessOk sys w = true) (d : ℕ) :
    ∀ mats ∈ starkShapePinned sys d w.active w.logDegrees, mats ≠ [] := by
  have hne := (shardWitnessOk_spec sys hw).2.1
  intro mats hmats
  simp only [starkShapePinned, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmats
  rcases hmats with (rfl | rfl | rfl) | hmats
  · exact traceShapes_ne_nil hne _ _ _
  · exact traceShapes_ne_nil hne _ _ _
  · exact traceShapes_ne_nil hne _ _ _
  · cases hpc : sys.preprocessedCommit with
    | none => rw [hpc] at hmats; cases hmats
    | some c =>
      rw [hpc, List.mem_singleton] at hmats
      subst hmats
      intro h
      have hlen := length_fixedShapesPinned (sys := sys) (activeIndices w.active) w.logDegrees
      rw [h, List.length_nil] at hlen
      have hnil : fixedCircuits sys = [] := List.eq_nil_of_length_eq_zero hlen.symm
      have := hcommit.mpr hnil
      rw [hpc] at this
      cases this

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] in
/-- **Every matrix of the pinned shape is opened at some point.** -/
theorem numPoints_ne_of_mem_starkShapePinned (active : Array Bool) (logDegrees : Array ℕ)
    (d : ℕ) : ∀ ms ∈ (starkShapePinned sys d active logDegrees).flatten, ms.numPoints ≠ 0 := by
  intro ms hms
  obtain ⟨mats, hmats, hms⟩ := List.mem_flatten.mp hms
  have htr : ∀ (width : ℕ → ℕ) (np : ℕ), np ≠ 0 →
      ms ∈ traceShapes (activeIndices active) logDegrees width np → ms.numPoints ≠ 0 := by
    intro width np hnp h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    exact hnp
  simp only [starkShapePinned, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmats
  rcases hmats with (rfl | rfl | rfl) | hmats
  · exact htr _ 3 (by omega) hms
  · exact htr _ 2 (by omega) hms
  · exact htr _ 1 (by omega) hms
  · cases hpc : sys.preprocessedCommit with
    | none => rw [hpc] at hmats; cases hmats
    | some c =>
      rw [hpc, List.mem_singleton] at hmats
      subst hmats
      obtain ⟨ci, -, hg⟩ := List.mem_filterMap.mp hms
      split at hg
      · cases hg
      · split at hg <;> (rw [Option.some.injEq] at hg; subst hg; simp)

/-! ## The matrices of the batches -/

variable (commitIn : List (Merkle.Matrix F) → D)

omit [DecidableEq K] in
/-- The matrices of a trace batch of the pinned shape, with the rows of the low-degree
extensions, are the low-degree extensions. -/
theorem inputMatrices_traces (lb : ℕ) (act : List ℕ) (logDegrees : Array ℕ) (width : ℕ → ℕ)
    (np : ℕ) (cols : ℕ → ℕ → K[X]) (row : ℕ → ℕ → Array F)
    (hrow : ∀ p ∈ act.zipIdx,
      row p.2 = (ldeMatrix M lb (logDegrees.getD p.2 0) (width p.1) (cols p.2)).row) :
    (traceShapes act logDegrees width np).zipIdx.map (fun x =>
        ({ logHeight := x.1.logDegree + lb, width := x.1.width, row := row x.2 } :
          Merkle.Matrix F)) =
      act.zipIdx.map fun p => ldeMatrix M lb (logDegrees.getD p.2 0) (width p.1) (cols p.2) := by
  refine List.ext_getElem? fun i => ?_
  simp only [traceShapes, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
  cases ha : act[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.some.injEq]
    rw [hrow (a, i) (List.mem_zipIdx_iff_getElem?.mpr ha)]
    rfl

omit [DecidableEq K] in
/-- **The matrices of the fixed batch** of the pinned shape, with the rows of the committed data
of the honest prover, are `fixedMatsF`. -/
theorem inputMatrices_fixed (hT : fixedTraceOk sys T = true) (w : ShardWitness F)
    (P : ShardPolys K) (hw : shardWitnessOk sys w = true) (βK γK acc αK : K) :
    (fixedShapesPinned sys (activeIndices w.active) w.logDegrees).zipIdx.map (fun x =>
        ({ logHeight := x.1.logDegree + sys.fri.logBlowup, width := x.1.width,
           row := (shardCommitted M sys T w P βK γK acc αK).row 3 x.2 } : Merkle.Matrix F)) =
      fixedMatsF M sys T := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
  cases hs : (fixedShapesPinned sys (activeIndices w.active) w.logDegrees)[i]? with
  | some ms =>
    obtain ⟨ci, hci, hlog, hwidth⟩ := getElem?_fixedShapesPinned hT hw hs
    rw [getElem?_fixedMatsF M sys T hci]
    simp only [Option.map_some, Option.some.injEq]
    have hrow : (shardCommitted M sys T w P βK γK acc αK).row 3 i =
        (matrixMap (baseOf M) (fixedMatrix M sys.fri.logBlowup T ci
          (sys.circuits.getD ci default).preprocessedWidth)).row := by
      simp only [shardCommitted]
      rw [List.getD_eq_getElem?_getD, getElem?_fixedMatsF M sys T hci, Option.getD_some]
    rw [hrow, hlog, hwidth]
    rfl
  | none =>
    have hlen := length_fixedShapesPinned (sys := sys) (activeIndices w.active) w.logDegrees
    have hge : (fixedShapesPinned sys (activeIndices w.active) w.logDegrees).length ≤ i :=
      List.getElem?_eq_none_iff.mp hs
    have hlenF : (fixedMatsF M sys T).length = (fixedCircuits sys).length := by
      rw [fixedMatsF, List.length_map, fixedMats]
      refine length_filterMap_eq _ (fun c => (sys.preprocessedIndices.getD c none).isSome)
        (fun c => ?_) _
      cases sys.preprocessedIndices.getD c none <;> rfl
    rw [List.getElem?_eq_none_iff.mpr (by omega)]
    rfl

end Cryptix.CertiFRI.Exec.Stark

import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Opening
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Batches

/-!
# The opening check accepts the honest opening proof

The opening prover is complete (`PcsProver`): on the pinned opening claims of the honest proof,
whose hypotheses are established in `Opening.lean` and `Batches.lean`, the opening check accepts
its proof (`pcsCheck_honest`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (commitIn : List (Merkle.Matrix F) → D)

omit [DecidableEq K] in
/-- The commitment to the fixed traces is present exactly when some circuit has one. -/
theorem isNone_iff_of_commit
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T))) :
    sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [] := by
  rw [hcommit]
  by_cases h : fixedCircuits sys = [] <;> simp [h]

/-- **The opening check accepts the opening proof of the honest prover** on the pinned opening
claims of the honest proof, from any challenger state `st`. -/
theorem pcsCheck_honest [Inhabited D] {IP CP : Type}
    (check : σ → FriParams → Array (CommitmentOpening EF D) → FriProof F EF D IP CP → Bool)
    (prover : PcsProver M commitIn check)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (w : ShardWitness F) (P : ShardPolys K) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOk sys (ExtensionOps.degree (F := F) (EF := EF)) w = true)
    (βK γK acc αK : K) (ζ z0 : EF) (st : σ)
    (hP : P.Honest M sys T w βK γK acc)
    (hgood : ShardPointsGood M sys w (M.ext.toModel ζ) (M.ext.toModel z0))
    (hpre : prover.pre st sys.fri (shardCommitted M sys T w P βK γK acc αK)
      (openingClaimsPinned sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ)
          (commitIn (stage2Mats M sys w P βK γK acc))
          (commitIn (quotientMats M sys w P βK γK acc αK)) emptyFriProof) ζ z0
        (honestPins M sys T w P (M.ext.toModel z0)))) :
    check st sys.fri
      (openingClaimsPinned sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ)
          (commitIn (stage2Mats M sys w P βK γK acc))
          (commitIn (quotientMats M sys w P βK γK acc αK)) emptyFriProof) ζ z0
        (honestPins M sys T w P (M.ext.toModel z0)))
      (prover.prove st sys.fri (shardCommitted M sys T w P βK γK acc αK)
        (openingClaimsPinned sys
          (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ)
            (commitIn (stage2Mats M sys w P βK γK acc))
            (commitIn (quotientMats M sys w P βK γK acc αK)) emptyFriProof) ζ z0
          (honestPins M sys T w P (M.ext.toModel z0)))) = true := by
  have hiff := isNone_iff_of_commit M sys T commitIn hcommit
  set stage2 := commitIn (stage2Mats M sys w P βK γK acc)
  set quot := commitIn (quotientMats M sys w P βK γK acc αK)
  set claims := openingClaimsPinned sys
    (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot
      (emptyFriProof (F := F) (EF := EF) (D := D))) ζ z0 (honestPins M sys T w P (M.ext.toModel z0))
    with hclaims
  have hS := claimShape_skeleton M sys T commitIn hfixed hrank hT hiff w P hw βK γK acc αK ζ z0
    stage2 quot (emptyFriProof (F := F) (EF := EF) (D := D))
  have huni := widthsUniform_skeleton M sys T commitIn hfixed hrank hT hiff w P hw βK γK acc αK ζ
    z0 stage2 quot (emptyFriProof (F := F) (EF := EF) (D := D))
  rw [← hclaims] at hS huni
  simp only [pcsShapeOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    decide_eq_true_eq] at hpcs
  obtain ⟨⟨⟨⟨hq, ha⟩, hfin⟩, hle⟩, -⟩ := hpcs
  have hlog : logMaxHeight sys.fri.logBlowup (claimShape claims) ≤
      TwoAdicOps.twoAdicity (F := F) := by rw [hS]; exact hle
  have hne := ne_nil_of_mem_starkShapePinned sys hiff hw (ExtensionOps.degree (F := F) (EF := EF))
  refine prover.complete st sys.fri _ claims hlog
    (honestStatement_skeleton M sys T commitIn hfixed hrank hT hiff w P hw βK γK acc αK ζ z0
      stage2 quot _ hP hgood hlog) ?_ ?_ ?_ huni ?_ hpre
  · refine ⟨hq, ha, ?_, ?_, ?_, hlog, size_claimPoints _ _,
      size_claimValues_of_uniform _ _ huni⟩
    · rw [hS]
      intro h
      have hmem : traceShapes (activeIndices w.active) w.logDegrees
          (fun ci => (sys.circuits.getD ci default).mainWidth) 3 ∈
          starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees := by
        simp [starkShapePinned]
      exact hne _ hmem (List.flatten_eq_nil_iff.mp h _ hmem)
    · rw [hS]
      exact numPoints_ne_of_mem_starkShapePinned sys _ _ _
    · rw [hS]
      exact hfin
  · rw [hS]
    exact hne
  · intro b mi mats ms hb hm i _
    rw [hS] at hb
    exact ((shardCommitted_ok M sys T hT w P hw βK γK acc αK hP hb hm).2 i).1
  · rw [hS]
    have htr : ∀ (width : ℕ → ℕ) (np : ℕ) (cols : ℕ → ℕ → K[X]) (b : ℕ),
        (∀ p ∈ (activeIndices w.active).zipIdx,
          (shardCommitted M sys T w P βK γK acc αK).row b p.2 =
            (ldeMatrix M sys.fri.logBlowup (w.logDegrees.getD p.2 0) (width p.1) (cols p.2)).row) →
        (traceShapes (activeIndices w.active) w.logDegrees width np).zipIdx.map (fun x =>
          ({ logHeight := x.1.logDegree + sys.fri.logBlowup, width := x.1.width,
             row := (shardCommitted M sys T w P βK γK acc αK).row b x.2 } : Merkle.Matrix F)) =
          (activeIndices w.active).zipIdx.map fun p =>
            ldeMatrix M sys.fri.logBlowup (w.logDegrees.getD p.2 0) (width p.1) (cols p.2) :=
      fun width np cols b h => inputMatrices_traces M sys.fri.logBlowup _ _ width np cols _ h
    have hrow : ∀ (l : List (Merkle.Matrix F)) (f : ℕ × ℕ → Merkle.Matrix F),
        l = (activeIndices w.active).zipIdx.map f →
        ∀ p ∈ (activeIndices w.active).zipIdx,
          (l.getD p.2 ⟨0, 0, fun _ => #[]⟩).row = (f p).row := by
      rintro l f rfl ⟨ci, pos⟩ hp
      rw [getD_map_zipIdx f hp]
    have h0 : HonestProver.inputMatrices sys.fri
        (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees)
        (shardCommitted M sys T w P βK γK acc αK) 0 = stage1Mats M sys w P :=
      htr (fun ci => (sys.circuits.getD ci default).mainWidth) 3 P.main 0 (hrow _ _ rfl)
    have h1 : HonestProver.inputMatrices sys.fri
        (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees)
        (shardCommitted M sys T w P βK γK acc αK) 1 = stage2Mats M sys w P βK γK acc :=
      htr (fun ci => (sys.circuits.getD ci default).stage2Width) 2 (P.stage2 βK γK acc) 1 (hrow _ _ rfl)
    have h2 : HonestProver.inputMatrices sys.fri
        (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees)
        (shardCommitted M sys T w P βK γK acc αK) 2 = quotientMats M sys w P βK γK acc αK :=
      htr (fun ci => (sys.circuits.getD ci default).quotientDegree *
        ExtensionOps.degree (F := F) (EF := EF)) 1 (P.quotient βK γK acc αK) 2 (hrow _ _ rfl)
    cases hpc : sys.preprocessedCommit with
    | none =>
      have hlen : (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active
          w.logDegrees).length = 3 := by simp [starkShapePinned, hpc]
      rw [← Array.toList_inj, Array.toList_ofFn, hlen]
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, h0, h1,
        h2]
      simp [claims, openingClaimsPinned, hpc, shardSkeleton, stage2, quot]
    | some c =>
      have hc : c = commitIn (fixedMatsF M sys T) := by
        rw [hcommit] at hpc
        split at hpc
        · cases hpc
        · exact (Option.some.inj hpc).symm
      have h3 : HonestProver.inputMatrices sys.fri
          (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees)
          (shardCommitted M sys T w P βK γK acc αK) 3 = fixedMatsF M sys T := by
        rw [← inputMatrices_fixed M sys T hT w P hw βK γK acc αK]
        simp [HonestProver.inputMatrices, starkShapePinned, hpc]
      have hlen : (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active
          w.logDegrees).length = 4 := by simp [starkShapePinned, hpc]
      rw [← Array.toList_inj, Array.toList_ofFn, hlen]
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, h0, h1,
        h2]
      simp [claims, openingClaimsPinned, hpc, shardSkeleton, stage2, quot, hc, h3]

end Cryptix.CertiFRI.Exec.Stark

import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Basic
import CryptixProofs.CertiFRI.Exec.Stark.Arith

/-!
# The constraint checks accept the honest proof

The proof of the honest prover opens, for every active circuit, the values of its honest columns
at `ζ` and at the successor of `ζ`, the lookup sums leaving the circuits, and the coordinate columns
of its quotient at `ζ`. When `ζ` lies outside every trace domain, the verifier's check of every
active circuit (`circuitOk`) is the quotient identity of `ShardPolys.Honest` evaluated at `ζ`
(`circuitOk_iff`, `circuitCheck_iff_eval`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (commitIn : List (Merkle.Matrix F) → D)

/-- **The constraint checks accept the honest proof**, for the lookup challenges `β`, `γ`, the
lookup sum `acc` of the claims, the constraint challenge `α` and the out-of-domain point `ζ`
outside every trace domain, whatever its commitments to the lookup traces and the quotients and
its opening proof. -/
theorem constraintsOk_skeleton {IP CP : Type} (hfixed : sys.FixedOk) (hrank : rankOk sys = true)
    (w : ShardWitness F) (P : ShardPolys K) (hw : shardWitnessOk sys w = true)
    (β γ acc α ζ : EF) (stage2 quot : D) (op : FriProof F EF D IP CP)
    (hP : P.Honest M sys T w (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc))
    (htwo : ∀ pos < (activeIndices w.active).length,
      w.logDegrees.getD pos 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (hζ : ∀ pos < (activeIndices w.active).length,
      M.ext.toModel ζ ^ 2 ^ w.logDegrees.getD pos 0 ≠ 1) :
    constraintsOk sys
      (shardSkeleton M sys T commitIn w P (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
        (M.ext.toModel α) (M.ext.toModel ζ) stage2 quot op) β γ acc α ζ = true := by
  set βK := M.ext.toModel β
  set γK := M.ext.toModel γ
  set accK := M.ext.toModel acc
  set αK := M.ext.toModel α
  set ζK := M.ext.toModel ζ
  set prf := shardSkeleton M sys T commitIn w P βK γK accK αK ζK stage2 quot op
  simp only [constraintsOk, List.all_eq_true]
  rintro ⟨ci, pos⟩ hp
  change (ci, pos) ∈ (activeIndices w.active).zipIdx at hp
  have hpos := lt_length_of_mem_zipIdx hp
  have hci := lt_size_of_shardWitnessOk sys hw (mem_of_mem_zipIdx' hp)
  have hprim := M.generator _ (htwo pos hpos)
  have hg : M.gen (w.logDegrees.getD pos 0) ^ 2 ^ w.logDegrees.getD pos 0 = 1 :=
    hprim.pow_eq_one
  have hg0 : M.gen (w.logDegrees.getD pos 0) ≠ 0 := hprim.ne_zero (by positivity)
  have hpair : ∀ a b : Array EF,
      ((#[a, b] : Array (Array EF)).map fun row => row.map M.ext.toModel).getD 0 #[] =
          a.map M.ext.toModel ∧
        ((#[a, b] : Array (Array EF)).map fun row => row.map M.ext.toModel).getD 1 #[] =
          b.map M.ext.toModel := fun a b => by simp
  have hacc : M.ext.toModel (if pos = 0 then acc else prf.intermediateAccumulators.getD (pos - 1) 0)
      = P.accIn βK γK accK pos := by
    by_cases h0 : pos = 0
    · simp [h0, ShardPolys.accIn, accK]
    · obtain ⟨a, ha⟩ := exists_mem_zipIdx (l := activeIndices w.active) (i := pos - 1)
        (by omega)
      simp only [ShardPolys.accIn, h0, ↓reduceIte]
      simp only [prf, shardSkeleton]
      rw [getD_map_zipIdx_toArray _ ha]
      exact Function.surjInv_eq M.surj _
  have hnext : M.ext.toModel (prf.intermediateAccumulators.getD pos 0) =
      P.accOut βK γK accK pos := by
    simp only [prf, shardSkeleton]
    rw [getD_map_zipIdx_toArray _ hp]
    exact Function.surjInv_eq M.surj _
  have hs1 : prf.stage1Opened.getD pos #[] =
      #[openRow M (sys.circuits.getD ci default).mainWidth (P.main pos) ζK,
        openRow M (sys.circuits.getD ci default).mainWidth (P.main pos)
          (ζK * M.gen (w.logDegrees.getD pos 0))] :=
    getD_map_zipIdx_toArray _ hp _
  have hs2 : prf.stage2Opened.getD pos #[] =
      #[openRow M (sys.circuits.getD ci default).stage2Width (P.stage2 βK γK accK pos) ζK,
        openRow M (sys.circuits.getD ci default).stage2Width (P.stage2 βK γK accK pos)
          (ζK * M.gen (w.logDegrees.getD pos 0))] :=
    getD_map_zipIdx_toArray _ hp _
  have hq : (prf.quotientOpened.getD pos #[]).getD 0 #[] =
      openRow M ((sys.circuits.getD ci default).quotientDegree *
        ExtensionOps.degree (F := F) (EF := EF)) (P.quotient βK γK accK αK pos) ζK := by
    rw [show prf.quotientOpened.getD pos #[] = _ from getD_map_zipIdx_toArray _ hp _]
    rfl
  have hpre : ((preprocessedRows sys prf ci).map fun row => row.map M.ext.toModel).getD 0 #[] =
        Array.ofFn (n := (sys.circuits.getD ci default).preprocessedWidth)
          (fun j => (fixedCol M sys T ci j.val).eval ζK) ∧
      ((preprocessedRows sys prf ci).map fun row => row.map M.ext.toModel).getD 1 #[] =
        Array.ofFn (n := (sys.circuits.getD ci default).preprocessedWidth)
          (fun j => (fixedCol M sys T ci j.val).eval (ζK * M.gen (w.logDegrees.getD pos 0))) := by
    cases hfix : (sys.preprocessedIndices.getD ci none).isSome
    · have hnone : sys.preprocessedIndices.getD ci none = none := by
        revert hfix; cases sys.preprocessedIndices.getD ci none <;> simp
      have hw0 := hfixed ci (by rw [hnone]; rfl)
      rw [preprocessedRows_of_none sys hnone, hw0]
      simp
    · rw [preprocessedRows_skeleton_active M sys T commitIn w P βK γK accK αK ζK stage2 quot op
        hrank hci hfix hp, (hpair _ _).1, (hpair _ _).2, map_openRow, map_openRow]
      exact ⟨rfl, rfl⟩
  rw [circuitOk_iff M]
  refine (circuitCheck_iff_eval M.base.toModel M.extData (sys.circuits.getD ci default) hg hg0
    _ _ _ _ _ (hζ pos hpos) (P.colsAt M sys T βK γK accK αK ci pos) hpre.1 hpre.2
    ?_ ?_ ?_ ?_ ?_).mpr ?_
  · show ((prf.stage1Opened.getD pos #[]).map _).getD 0 #[] = _
    rw [hs1, (hpair _ _).1, map_openRow]
    rfl
  · show ((prf.stage1Opened.getD pos #[]).map _).getD 1 #[] = _
    rw [hs1, (hpair _ _).2, map_openRow]
    rfl
  · show ((prf.stage2Opened.getD pos #[]).map _).getD 0 #[] = _
    rw [hs2, (hpair _ _).1, map_openRow]
    rfl
  · show ((prf.stage2Opened.getD pos #[]).map _).getD 1 #[] = _
    rw [hs2, (hpair _ _).2, map_openRow]
    rfl
  · intro i hi
    rw [hq, toModel_getD_array_map, toModel_getD_openRow M _ _ _ (by rw [← M.degree_eq]; exact hi)]
    rfl
  · rw [hacc, hnext]
    have h := congrArg (Polynomial.eval ζK) (hP.identity αK (ci, pos) hp)
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h
    exact h

end Cryptix.CertiFRI.Exec.Stark

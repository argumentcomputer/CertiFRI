import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Values
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Shape
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Nested

/-!
# The opening claims of the honest proof are honest

The pinned opening claims of the proof of the honest prover, with the committed data
`shardCommitted`, satisfy every hypothesis of the completeness of the opening prover
(`PcsProver.complete`): the statement is honest (`honestStatement_skeleton`), it has the shape
the opening proof requires, every batch has a matrix, the committed rows have the widths of their
matrices, the widths of the claims are uniform, and the commitments of the claims are the
commitments of the input scheme to the committed matrices.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

/-! ## Cosets -/

section Coset

variable {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K)

omit [DecidableEq K] in
/-- The point of index `i` of the level of log-height `h` of a first domain of log-size `n` is the
point of index `i` of the coset of `2 ^ h` points. -/
theorem shift_pointOfIndex {n h : ℕ} (hn : n ≤ TwoAdicOps.twoAdicity (F := F)) (hh : h ≤ n)
    (i : ℕ) : M.shift * pointOfIndex (M.gen n) n h i = M.cosetPoint h i := by
  rw [pointOfIndex, StarkModel.cosetPoint,
    Domain.generator_eq_pow (g := M.gen) (fun h' hh' => M.generator_sq h' (by omega)) hh]

/-- The point of an index of a coset lies on the coset. -/
theorem cosetPoint_mem_coset (h i : ℕ) : M.cosetPoint h i ∈ M.coset h :=
  Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Domain.reverseBitsLen_lt i h), rfl⟩

end Coset

/-! ## The claims -/

section Claims

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (commitIn : List (Merkle.Matrix F) → D)

/-- The matrices of a claim are, by their shapes, matrices of the shape of the claims. -/
theorem mem_flatten_claimShape {EF' : Type} {claims : Array (CommitmentOpening EF' D)}
    {c : CommitmentOpening EF' D} (hc : c ∈ claims) {m : MatrixOpening EF'} (hm : m ∈ c.matrices) :
    (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape) ∈ (claimShape claims).flatten :=
  List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (Array.mem_toList_iff.mpr hc),
    List.mem_map_of_mem (f := fun m : MatrixOpening EF' =>
      (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape)) (Array.mem_toList_iff.mpr hm)⟩

variable {IP CP : Type} (hfixed : sys.FixedOk) (hrank : rankOk sys = true)
  (hT : fixedTraceOk sys T = true)
  (hcommit : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
  (w : ShardWitness F) (P : ShardPolys K) (hw : shardWitnessOk sys w = true)
  (βK γK acc αK : K) (ζ z0 : EF) (stage2 quot : D) (op : FriProof F EF D IP CP)

omit [DecidableEq K] in
include hfixed hrank hT hcommit hw in
/-- The pinned opening claims of the honest proof have the pinned shape. -/
theorem claimShape_skeleton :
    claimShape (openingClaimsPinned sys
      (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ z0
      (honestPins M sys T w P (M.ext.toModel z0))) =
      starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees :=
  claimShape_openingClaimsPinned sys _
    (shapeOk_skeleton M sys T commitIn hrank hT hcommit w P hw _ _ _ _ _ _ _ _) hfixed ζ z0 _
    (shardPinsOk_pinsOf M sys T w P _)

omit [DecidableEq K] in
include hfixed hrank hT hcommit hw in
/-- The pinned opening claims of the honest proof have uniform widths. -/
theorem widthsUniform_skeleton :
    widthsUniform (openingClaimsPinned sys
      (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ z0
      (honestPins M sys T w P (M.ext.toModel z0))) = true :=
  widthsUniform_openingClaimsPinned sys _
    (shapeOk_skeleton M sys T commitIn hrank hT hcommit w P hw _ _ _ _ _ _ _ _) hfixed ζ z0 _
    (shardPinsOk_pinsOf M sys T w P _)

include hfixed hrank hT hcommit hw in
/-- **The pinned opening claims of the honest proof are honest** for the committed data of the
honest prover, when its polynomials are honest and the opening points are good. -/
theorem honestStatement_skeleton (hP : P.Honest M sys T w βK γK acc)
    (hgood : ShardPointsGood M sys w (M.ext.toModel ζ) (M.ext.toModel z0))
    (hlog : logMaxHeight sys.fri.logBlowup (claimShape (openingClaimsPinned sys
      (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ z0
      (honestPins M sys T w P (M.ext.toModel z0)))) ≤ TwoAdicOps.twoAdicity (F := F)) :
    HonestStatement M.toFieldModel sys.fri (claimShape (openingClaimsPinned sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ z0
        (honestPins M sys T w P (M.ext.toModel z0))))
      (M.wellFormed sys.fri _ hlog) (shardCommitted M sys T w P βK γK acc αK)
      (claimPoints (openingClaimsPinned sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ z0
        (honestPins M sys T w P (M.ext.toModel z0))))
      (claimValues (openingClaimsPinned sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ z0
        (honestPins M sys T w P (M.ext.toModel z0)))) := by
  set claims := openingClaimsPinned sys
    (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ z0
    (honestPins M sys T w P (M.ext.toModel z0)) with hclaims
  have hS := claimShape_skeleton M sys T commitIn hfixed hrank hT hcommit w P hw βK γK acc αK ζ
    z0 stage2 quot op
  have huni := widthsUniform_skeleton M sys T commitIn hfixed hrank hT hcommit w P hw βK γK acc
    αK ζ z0 stage2 quot op
  rw [← hclaims] at hS huni
  set lb := sys.fri.logBlowup
  -- The matrix of a claim of the shape.
  have hmat : ∀ {c : ClaimRef}, c ∈ claimRefs lb (claimShape claims) →
      ∃ mats ms, (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active
          w.logDegrees)[c.batch]? = some mats ∧ mats[c.matrix]? = some ms ∧
        c.logHeight = ms.logDegree + lb ∧ c.col < ms.width ∧
        ms ∈ (claimShape claims).flatten := by
    intro c hc
    obtain ⟨p, hp, hb, hmi, hh, hcol⟩ := mem_claimRefs hc
    obtain ⟨mats, ms, hmats, hms, hph, hpw⟩ := mem_pointRefs (List.mem_of_getElem? hp)
    refine ⟨mats, ms, by rw [← hS, hb]; exact hmats, by rw [hmi]; exact hms, by rw [hh, hph],
      by rw [← hpw]; exact hcol, ?_⟩
    exact List.mem_flatten.mpr ⟨mats, List.mem_of_getElem? hmats, List.mem_of_getElem? hms⟩
  refine ⟨fun c hc => ?_, fun c hc i _ => ?_, fun c hc => ?_, fun p pointIdx hp i => ?_⟩
  · obtain ⟨mats, ms, hmats, hms, hh, hcol, -⟩ := hmat hc
    rw [hh, Nat.add_sub_cancel]
    exact (shardCommitted_ok M sys T hT w P hw βK γK acc αK hP hmats hms).1 _ hcol
  · obtain ⟨mats, ms, hmats, hms, hh, hcol, hmem⟩ := hmat hc
    have hle : c.logHeight ≤ logMaxHeight lb (claimShape claims) := by
      rw [hh]; exact le_logMaxHeight hmem
    change M.base.toModel _ = Polynomial.eval
      (M.shift * pointOfIndex (M.gen (logMaxHeight lb (claimShape claims)))
        (logMaxHeight lb (claimShape claims)) c.logHeight i) _
    rw [shift_pointOfIndex M hlog hle, hh]
    exact ((shardCommitted_ok M sys T hT w P hw βK γK acc αK hP hmats hms).2 i).2 _ hcol
  · obtain ⟨c', m, po, hb, hm, hpo, -, hcol, hpt, hval⟩ :=
      exists_opening_of_mem_claimRefs lb claims huni hc 0
    rw [hval, hpt]
    exact value_openingClaimsPinned_skeleton M sys T commitIn hrank w P βK γK acc αK ζ z0
      stage2 quot op hb hm hpo hcol
  · obtain ⟨c', m, po, hb, hm, hpo, hlh, hpt⟩ :=
      exists_opening_of_getElem?_pointRefs lb claims hp 0
    obtain ⟨mats, ms, hmats, hms, hph, -⟩ := mem_pointRefs (List.mem_of_getElem? hp)
    have hle : p.logHeight ≤ logMaxHeight lb (claimShape claims) := by
      rw [hph]
      exact le_logMaxHeight
        (List.mem_flatten.mpr ⟨mats, List.mem_of_getElem? hmats, List.mem_of_getElem? hms⟩)
    change M.ext.toModel _ ≠ M.shift * pointOfIndex (M.gen (logMaxHeight lb (claimShape claims)))
      (logMaxHeight lb (claimShape claims)) p.logHeight i
    rw [shift_pointOfIndex M hlog hle, hpt]
    have hcm := mem_flatten_claimShape (Array.mem_of_getElem? hb) (Array.mem_of_getElem? hm)
    rw [hS, ← M.degree_eq] at hcm
    obtain ⟨hζ, hnext, hz0⟩ := hgood.2.2.2 _ hcm
    intro heq
    have hin : M.ext.toModel po.point ∈ M.coset (m.logDegree + lb) := by
      rw [heq, ← hlh]; exact cosetPoint_mem_coset M _ _
    rcases point_of_mem_openingClaimsPinned sys _ ζ z0 _ (Array.mem_of_getElem? hb)
        (Array.mem_of_getElem? hm) hpo with h | h | ⟨h, -⟩
    · rw [h] at hin; exact hζ hin
    · rw [h, toModel_nextPoint] at hin; exact hnext hin
    · rw [h] at hin; exact hz0 hin

end Claims

end Cryptix.CertiFRI.Exec.Stark

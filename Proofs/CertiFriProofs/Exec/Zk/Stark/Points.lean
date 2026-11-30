import CertiFriProofs.Exec.Zk.Stark.Claims

/-!
# The opening points and commitments of a `v6-zk` proof

* `shapePointsZk`: the opening points of a `v6-zk` shape at `ζ`: a matrix is
  opened at `ζ` and, for a second point, at the successor of `ζ` on the trace
  domain, whose log-size is one less than the matrix's (doubled) log-degree.
* `claimPoints_openingClaimsZk`: for a proof with one active circuit that passes
  the shape check, the opening points are those of its shape.
* `commitments_openingClaimsZk`: the commitments of the claims are those of
  `v6`.
-/

namespace CertiFri.Exec.Stark

open CertiFri.Stark CertiFri.Fri

variable {F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  {InputProof CommitProof : Type}

/-- The opening points of a `v6-zk` shape at `ζ`. -/
def shapePointsZk (shape : ClaimShape) (ζ : EF) : Array EF :=
  (shape.flatMap fun mats => mats.flatMap fun m =>
    (List.range m.numPoints).map fun p =>
      if p = 0 then ζ else nextPoint (F := F) (m.logDegree - 1) ζ).toArray

/-- Claims whose matrices are opened at `ζ` and then at the successor of `ζ`
have the opening points of their shape. -/
theorem claimPoints_eq_shapePointsZk (X : Array (CommitmentOpening EF D)) (ζ : EF)
    (h : ∀ c ∈ X, ∀ m ∈ c.matrices, m.points.toList.map (·.point) =
      (List.range m.points.size).map fun p =>
        if p = 0 then ζ else nextPoint (F := F) (m.logDegree - 1) ζ) :
    claimPoints X = shapePointsZk (F := F) (claimShape X) ζ := by
  rw [claimPoints, shapePointsZk, claimShape, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun c hc => ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun m hm => ?_
  exact h c (Array.mem_toList_iff.mp hc) m (Array.mem_toList_iff.mp hm)

/-- The points of the claims about a matrix opened at `ζ` and maybe its
successor. -/
theorem points_matrixOpeningGen (k : ℕ) (ζ : EF) (rows : Array (Array EF)) {pts : List EF}
    (hpts : pts = [ζ, nextPoint (F := F) k ζ] ∨ pts = [ζ]) :
    (matrixOpening k pts rows).points.toList.map (·.point) =
      (List.range (matrixOpening k pts rows).points.size).map fun p =>
        if p = 0 then ζ else nextPoint (F := F) k ζ := by
  obtain ⟨rs⟩ := rows
  rcases hpts with rfl | rfl
  · rcases rs with _ | ⟨r₀, _ | ⟨r₁, rs⟩⟩
    · simp [matrixOpening]
    · simp [matrixOpening, List.range_succ]
    · simp [matrixOpening, List.range_succ]
  · rcases rs with _ | ⟨r₀, rs⟩
    · simp [matrixOpening]
    · simp [matrixOpening, List.range_succ]

/-- Every matrix of the `v6` claims is opened at `ζ`, and maybe at the
successor of `ζ` on its trace domain. -/
theorem matrix_of_mem_openingClaims (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) {c : CommitmentOpening EF D}
    (hc : c ∈ openingClaims sys proof ζ) {m : MatrixOpening EF} (hm : m ∈ c.matrices) :
    ∃ k pts rows, m = matrixOpening k pts rows ∧
      (pts = [ζ, nextPoint (F := F) k ζ] ∨ pts = [ζ]) := by
  simp only [openingClaims, Array.mem_append, List.mem_toArray, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with (rfl | rfl | rfl) | hc
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, -, rfl⟩ := hm
    exact ⟨_, _, _, rfl, .inl rfl⟩
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, -, rfl⟩ := hm
    exact ⟨_, _, _, rfl, .inl rfl⟩
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, -, rfl⟩ := hm
    exact ⟨_, _, _, rfl, .inr rfl⟩
  · split at hc
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_toArray, List.mem_filterMap, List.mem_range] at hm
      obtain ⟨ci, -, hm⟩ := hm
      by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
      · rw [ite_eq_left hn] at hm
        cases hm
      · rw [ite_eq_right hn] at hm
        cases hidx : (activeIndices proof.active).idxOf? ci with
        | some pos =>
          rw [hidx, Option.some.injEq] at hm
          subst hm
          exact ⟨_, _, _, rfl, .inl rfl⟩
        | none =>
          rw [hidx, Option.some.injEq] at hm
          subst hm
          exact ⟨_, _, _, rfl, .inr rfl⟩
    · exact absurd hc (Array.not_mem_empty c)

/-- **The opening points of a `v6-zk` proof** with one active circuit that
passes the shape check are those of its shape. -/
theorem claimPoints_openingClaimsZk {zp : ZkParams} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (h : shapeOkZk zp sys proof = true)
    (hm : masked proof = false) (ζ : EF) :
    claimPoints (openingClaimsZk sys proof ζ) =
      shapePointsZk (F := F) (starkShapeZk sys (ExtensionOps.degree (F := F) (EF := EF))
        zp.randomizerWidth proof.active proof.logDegrees) ζ := by
  rw [← claimShape_openingClaimsZk sys proof h hm ζ]
  refine claimPoints_eq_shapePointsZk _ ζ fun c hc m hmem => ?_
  rw [CertiFri.Exec.Zk.openingClaimsZk_unmasked sys proof ζ hm] at hc
  obtain ⟨i, hi⟩ := Array.getElem?_of_mem hc
  rw [doubleDomains_getElem?, Array.getElem?_modify] at hi
  obtain ⟨c', hc', rfl⟩ : ∃ c', (c' ∈ openingClaims sys proof ζ ∨
      ∃ c'' ∈ openingClaims sys proof ζ, c' = { c'' with
        matrices := c''.matrices.push (matrixOpening (maxLogDegreeOf proof) [ζ]
          (proof.quotientOpened.getD (activeIndices proof.active).length #[])) }) ∧
      c = doubleClaim c' := by
    split at hi
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ⟨_, .inr ⟨y, Array.mem_of_getElem? hy, rfl⟩, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨x, .inl (Array.mem_of_getElem? hx), rfl⟩
  simp only [doubleClaim, Array.mem_map] at hmem
  obtain ⟨m', hm', rfl⟩ := hmem
  simp only [Nat.add_sub_cancel]
  have key : ∀ m'' ∈ c'.matrices, ∃ k pts rows, m'' = matrixOpening k pts rows ∧
      (pts = [ζ, nextPoint (F := F) k ζ] ∨ pts = [ζ]) := by
    intro m'' hm''
    rcases hc' with hc' | ⟨c'', hc'', rfl⟩
    · exact matrix_of_mem_openingClaims sys proof ζ hc' hm''
    · rcases Array.mem_push.mp hm'' with hm'' | rfl
      · exact matrix_of_mem_openingClaims sys proof ζ hc'' hm''
      · exact ⟨_, _, _, rfl, .inr rfl⟩
  obtain ⟨k, pts, rows, rfl, hpts⟩ := key m' hm'
  exact points_matrixOpeningGen k ζ rows hpts

/-- The commitments of the `v6-zk` claims of a proof with one active circuit
are those of the `v6` claims. -/
theorem commitments_openingClaimsZk (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) (hm : masked proof = false) :
    (openingClaimsZk sys proof ζ).map (·.commitment) =
      (openingClaims sys proof ζ).map (·.commitment) := by
  rw [CertiFri.Exec.Zk.openingClaimsZk_unmasked sys proof ζ hm,
    CertiFri.Exec.Zk.commitments_doubleDomains]
  refine Array.ext (by simp) fun i h₁ h₂ => ?_
  simp only [Array.getElem_map, Array.getElem_modify]
  split_ifs <;> rfl

end CertiFri.Exec.Stark

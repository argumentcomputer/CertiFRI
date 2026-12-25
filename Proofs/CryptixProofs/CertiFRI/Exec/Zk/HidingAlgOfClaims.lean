import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshPhases

/-!
# What the opening claims fix

The claims `openingClaimsZk` of a hiding proof have log degrees fixed by the activation bitmap
and the log trace heights, and a shape fixed by these and the sizes of the opened values; the
commitments, the opened values themselves and the point `ζ` do not enter.

* `claimLogDegrees_openingClaimsZk`: the log degrees, batch by batch;
* `logMaxHeight_claimShape`, `distinctLogHeights_claimShape`: the first domain and the heights
  the folding schedule is read from depend on the claims only through their log degrees;
* `claimShape_openingClaimsZk`: the whole shape, for opened values of the same sizes.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri

section LogDegrees

variable {EF D : Type}

/-- The log degrees of nested claims, batch by batch. -/
def claimLogDegrees (claims : Array (CommitmentOpening EF D)) : List (List ℕ) :=
  claims.toList.map fun c => c.matrices.toList.map (·.logDegree)

theorem logMaxHeight_claimShape (lb : ℕ) (claims : Array (CommitmentOpening EF D)) :
    logMaxHeight lb (claimShape claims) =
      ((claimLogDegrees claims).flatten.map (· + lb)).foldr max 0 := by
  simp [logMaxHeight, claimShape, claimLogDegrees, List.map_flatten, Function.comp_def]

theorem distinctLogHeights_claimShape (lb : ℕ) (claims : Array (CommitmentOpening EF D)) :
    distinctLogHeights lb (claimShape claims) =
      ((claimLogDegrees claims).flatten.map (· + lb)).foldr insertDesc [] := by
  simp [distinctLogHeights, claimShape, claimLogDegrees, List.map_flatten, Function.comp_def]

/-- The shape of a matrix opened at `npts` points with rows of the sizes `sz`. -/
def openedShape (k npts : ℕ) (sz : Array ℕ) : MatrixShape :=
  ⟨k, if npts = 0 then 0 else sz.getD 0 0, min npts sz.size⟩

/-- **The shape of an opened matrix depends on its rows only through their sizes.** -/
theorem shape_matrixOpening (k : ℕ) (pts : List EF) (rows : Array (Array EF)) :
    MatrixShape.mk (matrixOpening k pts rows).logDegree (claimedWidth (matrixOpening k pts rows))
      (matrixOpening k pts rows).points.size =
      openedShape k pts.length (rows.map Array.size) := by
  rcases rows with ⟨rl⟩
  cases pts <;> cases rl <;> simp [matrixOpening, claimedWidth, openedShape]

theorem map_size_getD (o : Array (Array (Array EF))) (i : ℕ) :
    (o.getD i #[]).map Array.size = (o.map (·.map Array.size)).getD i #[] := by
  simp only [Array.getD, Array.size_map]
  split <;> simp [*]

end LogDegrees

section Claims

variable {F EF D InputProof CommitProof : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
  [ExtensionOps F EF]

/-- **The log degrees of the claims are fixed by the activation bitmap and the log trace
heights.** -/
theorem claimLogDegrees_openingClaimsZk (sys : System F D)
    (p p' : Proof F EF D InputProof CommitProof) (z z' : EF)
    (ha : p.active = p'.active) (hl : p.logDegrees = p'.logDegrees) :
    claimLogDegrees (openingClaimsZk sys p z) = claimLogDegrees (openingClaimsZk sys p' z') := by
  by_cases hm : usesAccMask (activeIndices p'.active).length <;>
  rcases hc : sys.preprocessedCommit with _ | c <;>
  simp [claimLogDegrees, openingClaimsZk, minLogTraceHeight, maxLogTraceHeight, matrixOpening,
    ha, hl, hm, hc, List.map_filterMap] <;>
  (congr 1
   funext x
   split_ifs <;> (try cases List.idxOf? x (activeIndices p'.active)) <;> rfl)

theorem claimShape_openingClaimsZk (sys : System F D)
    (p p' : Proof F EF D InputProof CommitProof) (z z' : EF)
    (ha : p.active = p'.active) (hl : p.logDegrees = p'.logDegrees)
    (h1 : p.stage1Opened.map (·.map Array.size) = p'.stage1Opened.map (·.map Array.size))
    (h2 : p.stage2Opened.map (·.map Array.size) = p'.stage2Opened.map (·.map Array.size))
    (h3 : p.quotientOpened.map (·.map Array.size) = p'.quotientOpened.map (·.map Array.size))
    (h4 : p.preprocessedOpened.map (·.map Array.size) =
      p'.preprocessedOpened.map (·.map Array.size)) :
    claimShape (openingClaimsZk sys p z) = claimShape (openingClaimsZk sys p' z') := by
  have hs1 : ∀ i, (p.stage1Opened.getD i #[]).map Array.size =
      (p'.stage1Opened.getD i #[]).map Array.size := fun i => by
    rw [map_size_getD, map_size_getD, h1]
  have hs2 : ∀ i, (p.stage2Opened.getD i #[]).map Array.size =
      (p'.stage2Opened.getD i #[]).map Array.size := fun i => by
    rw [map_size_getD, map_size_getD, h2]
  have hs3 : ∀ i, (p.quotientOpened.getD i #[]).map Array.size =
      (p'.quotientOpened.getD i #[]).map Array.size := fun i => by
    rw [map_size_getD, map_size_getD, h3]
  have hpre : ∀ ci, (preprocessedRows sys p ci).map Array.size =
      (preprocessedRows sys p' ci).map Array.size := by
    intro ci
    unfold preprocessedRows
    cases sys.preprocessedIndices.getD ci none with
    | none => rfl
    | some slot => rw [map_size_getD, map_size_getD, h4]
  by_cases hm : usesAccMask (activeIndices p'.active).length <;>
  rcases hc : sys.preprocessedCommit with _ | c <;>
  simp only [claimShape, openingClaimsZk, minLogTraceHeight, maxLogTraceHeight, ha, hl, hm, hc,
    ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_append, List.map_cons,
    List.map_nil, List.append_nil, List.map_map, Function.comp_def, shape_matrixOpening,
    hs1, hs2, hs3, List.length_cons, List.length_nil, List.map_filterMap] <;>
  (congr 1
   congr 1
   congr 1
   funext x
   split_ifs <;> (try cases List.idxOf? x (activeIndices p'.active)) <;>
     simp [shape_matrixOpening, hpre])

end Claims

end Cryptix.CertiFRI.Zk.WholeProof

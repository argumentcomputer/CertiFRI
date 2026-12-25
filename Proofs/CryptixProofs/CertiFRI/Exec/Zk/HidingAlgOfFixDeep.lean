import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfKeyOk3Key
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfObs

/-!
# The DEEP quotients of the fixed traces as a public addition

The part of the fixed batch in the level polynomial of round `j` is
`F_j = Σ C(w_{oIdx,col}) · deepQuot (fp_m[col]) z_o` over the fixed opening groups `o` (the
`oIdx`-th of the level, matrix `m`, point `z_o`) and their columns. Its groups and their points
are those of the claims of the reference opened values (`zeroRef`): the shape of the claims
depends only on the sizes of the opened values, and the opening points only on these sizes and
`ζ` (`claimPoints_of_sizes`). Its weights are the batching weights of the record when every
fixed group and column has a weight in the record (`FixCover`). So `F_j` is a function `fixDeep`
of the key and of the record: of `ζ` and the batching weights, not of the folding challenges or
query indices (`fixDeep_noFri`).

* `claimPoints_of_sizes`: the opening points depend on the opened values only through their
  sizes;
* `eOf_toModel`: `eOf` inverts `toModel`;
* `fixDeep`: **the public addition of the fixed traces**;
* `fixMatch`: **the hypothesis `hf` of `levelMatch3_of`** for `fixDeep`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

/-! ## The opening points depend only on the sizes and `ζ` -/

section Points

variable {EF D : Type}

/-- The opening points of nested claims, batch by batch, matrix by matrix. -/
def claimPtsL (claims : Array (CommitmentOpening EF D)) : List (List (List EF)) :=
  claims.toList.map fun c => c.matrices.toList.map fun m => m.points.toList.map (·.point)

theorem claimPoints_of_claimPtsL {c c' : Array (CommitmentOpening EF D)}
    (h : claimPtsL c = claimPtsL c') : claimPoints c = claimPoints c' := by
  have h' := congrArg (fun l => ((l.map fun m => m.flatten).flatten).toArray) h
  simpa [claimPtsL, claimPoints, List.flatMap, Function.comp_def] using h'

theorem map_zip_fst {α β γ : Type} (f : α → γ) :
    ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).map (fun p => f p.1) = (l₁.map f).take l₂.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: l₁, _ :: l₂ => by simp [map_zip_fst f l₁ l₂]

/-- The points of a matrix opened at the points `pts` with rows of the sizes `sz`. -/
def openedPts (pts : List EF) (sz : Array ℕ) : List EF := pts.take sz.size

theorem pts_matrixOpening (k : ℕ) (pts : List EF) (rows : Array (Array EF)) :
    (matrixOpening k pts rows).points.toList.map (·.point) =
      openedPts pts (rows.map Array.size) := by
  simp only [matrixOpening, List.toList_toArray, List.map_map, Function.comp_def, openedPts,
    Array.size_map]
  have := map_zip_fst id pts rows.toList
  simpa using this

end Points

section Claims

variable {F EF D InputProof CommitProof : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
  [ExtensionOps F EF]

/-- **The opening points of the claims are fixed by the activation bitmap, the log trace
heights, the sizes of the opened values and `ζ`.** -/
theorem claimPtsL_openingClaimsZk (sys : System F D)
    (p p' : Proof F EF D InputProof CommitProof) (z : EF)
    (ha : p.active = p'.active) (hl : p.logDegrees = p'.logDegrees)
    (h1 : p.stage1Opened.map (·.map Array.size) = p'.stage1Opened.map (·.map Array.size))
    (h2 : p.stage2Opened.map (·.map Array.size) = p'.stage2Opened.map (·.map Array.size))
    (h3 : p.quotientOpened.map (·.map Array.size) = p'.quotientOpened.map (·.map Array.size))
    (h4 : p.preprocessedOpened.map (·.map Array.size) =
      p'.preprocessedOpened.map (·.map Array.size)) :
    claimPtsL (openingClaimsZk sys p z) = claimPtsL (openingClaimsZk sys p' z) := by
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
  simp only [claimPtsL, openingClaimsZk, minLogTraceHeight, maxLogTraceHeight, ha, hl, hm,
    hc, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_append, List.map_cons,
    List.map_nil, List.append_nil, List.map_map, Function.comp_def, pts_matrixOpening,
    hs1, hs2, hs3, List.map_filterMap] <;>
  (congr 1
   congr 1
   congr 1
   funext x
   split_ifs <;> (try cases List.idxOf? x (activeIndices p'.active)) <;>
     simp [pts_matrixOpening, hpre])

end Claims

/-- **The opening points of the claims of a run depend on the opened values only through their
sizes**, and on the run only through `ζ`. -/
theorem claimPoints_of_sizes (pub : SinglePublic) {op op' : Opened}
    (h : openedSizes op = openedSizes op') {sr sr' : StarkRun} (hz : sr.ch.zeta = sr'.ch.zeta) :
    claimPoints (claimsOfRun pub sr op) = claimPoints (claimsOfRun pub sr' op') := by
  unfold claimsOfRun
  rw [hz]
  exact claimPoints_of_claimPtsL (claimPtsL_openingClaimsZk pub.sys _ _ _ rfl rfl
    (congrArg (·.2.2.1) h) (congrArg (·.2.2.2) h) (congrArg (·.1) h) (congrArg (·.2.1) h))

theorem eOf_toModel (z : Ext) : eOf (GoldilocksExt3.toModel z) = z :=
  PinnedWalk.goldilocksExt3_toModel_injective (toModel_eOf _)

/-! ## The public addition -/

/-- The reference run at the point `z`. -/
def srZ (z : Ext) : StarkRun := { refRun with ch := { refRun.ch with zeta := z } }

variable {n w S P R WR kOpen mw mo nR : ℕ}

section Def

variable (pk : ProvingKey) (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (fp : ℕ → List GoldilocksField[X])

/-- The claim shape of the reference opened values. -/
abbrev refShape : ClaimShape :=
  claimShape (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre))

/-- The opening groups of round `j` of the reference shape. -/
abbrev refOps (j : ℕ) : List OpeningRef :=
  levelOpenings pk.pub.sys.fri.logBlowup (refShape (S := S) (P := P) (WR := WR) pk cl pre)
    (pubLogMaxHeight pk.pub) (cumLogArity (pubSchedule pk.pub) j)

/-- The opening points of the reference opened values at `ζ = z`. -/
abbrev refPts (z : Ext) : Array Ext :=
  claimPoints (claimsOfRun pk.pub (srZ z) (zeroRef (S := S) (P := P) (WR := WR) cl pre))

/-- **The public addition of the fixed traces**: at round `j`, the sum over the fixed opening
groups of the reference shape and their columns of the batching weight of the record times the
DEEP quotient of the fixed polynomial at the opening point of `ζ`. -/
noncomputable def fixDeep (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries
    (pubLogMaxHeight pk.pub)) (j : ℕ) : Fp3Model[X] :=
  ((refOps (S := S) (P := P) (WR := WR) pk cl pre j).zipIdx.map fun oo =>
    if oo.1.batch = 3 then ∑ col ∈ Finset.range oo.1.width,
      C (x.weight oo.2 col) * deepQuot ((fp oo.1.matrix).getD col 0)
        (GoldilocksExt3.toModel
          ((refPts (S := S) (P := P) (WR := WR) pk cl pre (eOf x.zeta)).getD oo.1.pointIdx 0))
    else 0).sum

/-- **The public addition reads no folding challenge and no query index.** -/
theorem fixDeep_noFri (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries
    (pubLogMaxHeight pk.pub)) :
    fixDeep (S := S) (P := P) (WR := WR) pk cl pre fp (noFri x) =
      fixDeep (S := S) (P := P) (WR := WR) pk cl pre fp x :=
  rfl

/-- **Every fixed opening group and column of the reference shape has a weight in the record**:
the group index is below `mo` and the width at most `mw`. -/
def FixCover (mw mo : ℕ) : Prop :=
  ∀ j ≤ (pubSchedule pk.pub).length,
    ∀ oo ∈ (refOps (S := S) (P := P) (WR := WR) pk cl pre j).zipIdx, oo.1.batch = 3 →
      oo.2 < mo ∧ oo.1.width ≤ mw

/-- **No fixed opening group past round `R`.** -/
def FixWithin (R : ℕ) : Prop :=
  ∀ j ≤ (pubSchedule pk.pub).length, R < j →
    ∀ o ∈ refOps (S := S) (P := P) (WR := WR) pk cl pre j, o.batch ≠ 3

end Def

/-! ## The match of the fixed batch -/

section Match

theorem weight_toRec (cls : ByteZk.Claims) (c : RunChal) {q lg o col : ℕ} (ho : o < mo)
    (hc : col < mw) :
    (noFri (toRec kOpen mw mo nR q lg cls c)).weight o col =
      DecodeZk.decWeight (tcOf c.sched) o col := by
  simp only [Rec.weight, ho, hc, ↓reduceDIte, noFri, toRec, DecodeZk.decWeight, tcOf,
    GoldilocksExt3.toModel_mul]

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (fp : ℕ → List GoldilocksField[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

theorem claimShape_hcls_ref (hpre : PreFixed pre) :
    claimShape (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c) =
      refShape (S := S) (P := P) (WR := WR) pk cl pre :=
  claimShape_of_sizes pk ((openedSizes_honestOpened C₀ numAt cl pre _ wt r _).trans
    (openedSizes_zeroOpened cl pre hpre _)) _ _

theorem claimPoints_hcls_ref (hpre : PreFixed pre) :
    claimPoints (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c) =
      refPts (S := S) (P := P) (WR := WR) pk cl pre c.stark.zeta :=
  claimPoints_of_sizes pk.pub ((openedSizes_honestOpened C₀ numAt cl pre _ wt r _).trans
    (openedSizes_zeroOpened cl pre hpre _)) rfl

/-- **The fixed batch of the level polynomial is the public addition `fixDeep`** (zero past
`R`): the hypothesis `hf` of `levelMatch3_of`. -/
theorem fixMatch (hpre : PreFixed pre)
    (hcov : FixCover (S := S) (P := P) (WR := WR) pk cl pre mw mo)
    (hR : FixWithin (S := S) (P := P) (WR := WR) pk cl pre R) :
    ∀ j ≤ (pubSchedule pk.pub).length,
      lvlPolyIf (· = 3) (colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark) c.sched
          (claimPoints (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c))
          (hops pk C₀ numAt cl pre claimsOf wt r c j) =
        if j ≤ R then fixDeep (S := S) (P := P) (WR := WR) pk cl pre fp
          (noFri (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c))
          j else 0 := by
  intro j hj
  unfold hops lvlPolyIf
  rw [claimShape_hcls_ref pk C₀ numAt cl pre claimsOf wt r c hpre,
    claimPoints_hcls_ref pk C₀ numAt cl pre claimsOf wt r c hpre]
  split_ifs with hjR
  · unfold fixDeep
    refine congrArg List.sum ?_
    refine List.map_congr_left fun oo hoo => ?_
    by_cases hb : oo.1.batch = 3
    · rw [ite_eq_left hb, ite_eq_left hb]
      obtain ⟨ho, hw⟩ := hcov j hj oo hoo hb
      refine Finset.sum_congr rfl fun col hcol => ?_
      have hc : col < mw := lt_of_lt_of_le (Finset.mem_range.mp hcol) hw
      rw [weight_toRec _ _ ho hc, colPoly3, colPolys3, ite_eq_left hb]
      show _ = _ * deepQuot _ (GoldilocksExt3.toModel ((refPts (S := S) (P := P) (WR := WR) pk
        cl pre (eOf (GoldilocksExt3.toModel c.stark.zeta))).getD oo.1.pointIdx 0))
      rw [eOf_toModel]
    · rw [ite_eq_right hb, ite_eq_right hb]
  · refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨oo, hoo, rfl⟩ := List.mem_map.mp hy
    rw [ite_eq_right (hR j hj (by omega) oo.1 (List.fst_mem_of_mem_zipIdx hoo))]

end Match

end Cryptix.CertiFRI.Zk.WholeProof

import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLayout
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybrid

/-!
# The shape conditions of the memoized hybrid for algebraic parts on the layout

Two algebraic parts on the layout with the same widths commit matrices of the same dimensions,
whatever their content (`sameDimsK_algOf`), and open claims of the same shape when their opened
values have the same sizes (`claimShapeEq_algOf`). One algebraic part on the layout meets the
height and size conditions `DimsLe` and `MemoShape` (`dimsLe_algOf`, `memoShape_algOf`), the
first domain bounding every height.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

theorem dimsOf_layBatch {T : Type} (pub : SinglePublic) (b : ℕ) (w : ℕ → ℕ)
    (rows rows' : ℕ → ℕ → Array T) :
    dimsOf (layBatch pub b w rows) = dimsOf (layBatch pub b w rows') := by
  simp only [dimsOf, layBatch, List.map_map, Function.comp_def]

/-- **Equal dimensions on the layout**, whatever the algebraic content. -/
theorem sameDimsK_algOf (pk : ProvingKey) (W : AlgWidths) (V V' : AlgValues) :
    SameDimsK pk (algOf pk.pub W V) (algOf pk.pub W V') :=
  ⟨dimsOf_layBatch _ _ _ _ _, fun _ _ => dimsOf_layBatch _ _ _ _ _,
    fun _ _ _ => dimsOf_layBatch _ _ _ _ _, fun _ _ _ _ _ => rfl⟩

/-- **Claims of the same shape on the layout**, when the opened values have the same sizes. -/
theorem claimShapeEq_algOf (pk : ProvingKey) (W : AlgWidths) (V V' : AlgValues)
    (hop : ∀ ch, openedSizes (V.opened ch) = openedSizes (V'.opened ch)) :
    ClaimShapeEq pk (algOf pk.pub W V) (algOf pk.pub W V') := fun sr => by
  have h := hop sr.ch
  exact claimShape_openingClaimsZk pk.pub.sys _ _ _ _ rfl rfl (congrArg (·.2.2.1) h)
    (congrArg (·.2.2.2) h) (congrArg (·.1) h) (congrArg (·.2.1) h)

/-- **`DimsLe` on the layout**, the first domain bounding every height, when the fixed traces
fit it and the opened values have fixed sizes. -/
theorem dimsLe_algOf (pk : ProvingKey) (W : AlgWidths) (V : AlgValues)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (hop : ∀ ch ch', openedSizes (V.opened ch) = openedSizes (V.opened ch')) :
    DimsLe pk (algOf pk.pub W V) (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tensorSizeOf pk W V) where
  stage1 := maxLogHeight_layBatch_le _ _ _ _
  stage2 _ _ := maxLogHeight_layBatch_le _ _ _ _
  quotient _ _ _ := maxLogHeight_layBatch_le _ _ _ _
  fri _ _ _ i := by
    rw [maxLogHeight_singleton]
    exact Nat.sub_le _ _
  fixed := hfixed
  rounds sr := (hshape_algOf pk W V hop sr).1
  tensor sr := (hshape_algOf pk W V hop sr).2

/-- **`MemoShape` on the layout**, with the salt table of the first domain, when every input
batch has a matrix, the fixed traces fit the first domain, the opened values have fixed sizes, and
the tensor schedule draws at least two challenges for a non-empty list of claimed values. -/
theorem memoShape_algOf (pk : ProvingKey) (W : AlgWidths) (V : AlgValues)
    (h0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []) (h1 : (pubLogDegrees pk.pub).getD 1 [] ≠ [])
    (h2 : (pubLogDegrees pk.pub).getD 2 [] ≠ [])
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (hop : ∀ ch ch', openedSizes (V.opened ch) = openedSizes (V.opened ch'))
    (hsh : ∀ st : StarkRun,
      2 ≤ tensorNumChallenges (maxWidth (claimShape (friClaims pk (algOf pk.pub W V) st))) ∧
        (claimValues (friClaims pk (algOf pk.pub W V) st)).toList ≠ []) :
    MemoShape pk (algOf pk.pub W V) (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tensorSizeOf pk W V) where
  stark := starkTreesOk_algOf pk W V h0 h1 h2
  fri := friTreesOk_algOf pk W V
  shape := hshape_algOf pk W V hop
  sh := hsh
  inputs := inputHeightsOk_algOf pk W V hfixed
  rounds := roundHeightsOk_algOf pk W V

end Cryptix.CertiFRI.Zk.WholeProof

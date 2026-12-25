import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfReproduce

/-!
# The input rows of a batch on the layout

The input opening of a batch reads, at query `t`, the row of each matrix at the query index
shifted by the matrix's level below the first domain (`inputIdx`, `rowsAt`). On the layout the
matrices of a batch sit at the heights of their claims (`layBatch`), so the opened rows are those
of the row functions at `index >>> (logMax − height)` (`rowsAt_inputIdx_layBatch`), and two row
functions that agree there open the same rows (`inputRows_layBatch_congr`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-- The log height of matrix `j` of input batch `b` on the layout. -/
def hgtOf (pub : SinglePublic) (b j : ℕ) : ℕ :=
  ((pubLogDegrees pub).getD b []).getD j 0 + pub.sys.fri.logBlowup

/-- **The rows the input opening reads off a batch on the layout.** -/
theorem rowsAt_inputIdx_layBatch (pub : SinglePublic) (b : ℕ) (wd : ℕ → ℕ)
    (rows : ℕ → ℕ → Array Goldilocks) (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (hL : logMaxHeight params.logBlowup shape = pubLogMaxHeight pub) :
    (inputIdx params shape indices (layBatch pub b wd rows)).map
        (Merkle.rowsAt (layBatch pub b wd rows)) =
      Array.ofFn (n := params.numQueries) fun t =>
        ((List.range ((pubLogDegrees pub).getD b []).length).map fun j =>
          rows j (indices.getD t.val 0 >>> (pubLogMaxHeight pub - hgtOf pub b j))).toArray := by
  unfold inputIdx
  rw [Array.map_ofFn]
  congr 1
  funext t
  simp only [Function.comp_apply, Merkle.rowsAt]
  congr 1
  rw [layBatch, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hmem : (⟨hgtOf pub b j, wd j, rows j⟩ : Matrix Goldilocks) ∈ layBatch pub b wd rows :=
    List.mem_map.mpr ⟨j, hj, rfl⟩
  have h1 := Merkle.logHeight_le_maxLogHeight hmem
  have h2 := maxLogHeight_layBatch_le pub b wd rows
  show rows j (indices.getD t.val 0 >>> (logMaxHeight params.logBlowup shape -
      Merkle.maxLogHeight (dimsOf (layBatch pub b wd rows)).toList) >>>
      (Merkle.maxLogHeight (dimsOf (layBatch pub b wd rows)).toList - hgtOf pub b j)) = _
  rw [hL, shiftRight_rowsAt_inputIdx _ _ _ _ h1 h2]

/-- **Two row functions that agree at the read rows open the same rows.** -/
theorem inputRows_layBatch_congr (pub : SinglePublic) (b : ℕ) (wd : ℕ → ℕ)
    (rows rows' : ℕ → ℕ → Array Goldilocks) (params : FriParams) (shape : ClaimShape)
    (indices : Array ℕ) (hL : logMaxHeight params.logBlowup shape = pubLogMaxHeight pub)
    (h : ∀ j < ((pubLogDegrees pub).getD b []).length, ∀ t : Fin params.numQueries,
      rows j (indices.getD t.val 0 >>> (pubLogMaxHeight pub - hgtOf pub b j)) =
        rows' j (indices.getD t.val 0 >>> (pubLogMaxHeight pub - hgtOf pub b j))) :
    (inputIdx params shape indices (layBatch pub b wd rows)).map
        (Merkle.rowsAt (layBatch pub b wd rows)) =
      (inputIdx params shape indices (layBatch pub b wd rows')).map
        (Merkle.rowsAt (layBatch pub b wd rows')) := by
  rw [rowsAt_inputIdx_layBatch pub b wd rows params shape indices hL,
    rowsAt_inputIdx_layBatch pub b wd rows' params shape indices hL]
  congr 1
  funext t
  congr 1
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj) t

end Cryptix.CertiFRI.Zk.WholeProof

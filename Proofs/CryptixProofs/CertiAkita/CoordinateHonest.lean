import CryptixProofs.CertiAkita.CoordinateSpecial

/-!
# Exact recovery for honestly generated neighboring responses

No public reference, commitment pin or bounded digit hypothesis is
required for completeness. The packed generator and the executable
coordinate extractor agree on every input grid.
-/

namespace Cryptix.CertiAkita.Fp128.Coordinate

open QuadraticResponse (Challenges Response polys)
open OuterAir OuterAir.FirstFold

variable {a b : Challenges} {i : Fin 8}

theorem recover_honest (g : Grid) (ha : Sparse.Valid (a.get i)) (hb : Sparse.Valid (b.get i))
    (different : ∀ j : Fin 8, (a.get j ≠ b.get j) ↔ j = i) :
    recover (a.get i) (b.get i) (QuadraticResponse.response g a) (QuadraticResponse.response g b) =
      (original g).get i := by
  have cols (c : Challenges) :
      zCols (QuadraticResponse.response g c) = Fp128.response g (polys c) :=
    packedResponse_correct g (polys c)
  have eq : zCols (recover (a.get i) (b.get i)
      (QuadraticResponse.response g a) (QuadraticResponse.response g b)) =
      zCols ((original g).get i) := by
    rw [recovered_columns,cols,cols,original_at]
    funext j
    exact (divideWide ha hb different (fun l => sourceBlock g l j)).trans
      (by rw [sourceBlock,dite_eq_left i.isLt])
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro k hk
  exact congrFun (congrFun eq ⟨j,hj⟩) ⟨k,hk⟩

def transcripts (g : Grid) (bs : Vector Challenges 8) : Neighbors :=
  Vector.ofFn fun i => (bs.get i,QuadraticResponse.response g (bs.get i))

theorem honest (g : Grid) (bs : Vector Challenges 8)
    (ha : ∀ i, Sparse.Valid (a.get i)) (hb : ∀ i, Sparse.Valid ((bs.get i).get i))
    (vary : ∀ i j : Fin 8, a.get j ≠ (bs.get i).get j ↔ j = i) :
    opening? a (QuadraticResponse.response g a) (transcripts g bs) = some g := by
  have eq : restore a (QuadraticResponse.response g a) (transcripts g bs) = original g := by
    apply Vector.ext
    intro j hj
    let i : Fin 8 := ⟨j,hj⟩
    rw [restore,Vector.getElem_ofFn,transcripts,get_ofFn]
    exact recover_honest g (ha i) (hb i) (vary i)
  refine (opening_iff ..).mpr ⟨original g,(restore_iff ..).mpr ⟨?_,eq⟩,assemble_original _,?_⟩
  · intro i j
    rw [transcripts,get_ofFn]
    exact vary i j
  · rw [canonical,assemble_original,decide_eq_true_iff]

end Cryptix.CertiAkita.Fp128.Coordinate

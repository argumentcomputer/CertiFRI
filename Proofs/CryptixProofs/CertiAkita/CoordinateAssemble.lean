import Cryptix.CertiAkita.CoordinateGrid
import CryptixProofs.CertiAkita.CoordinateAccepted

/-!
# Recomposition of the grid and its public outputs

The recomposed values agree with the partials even when the digits
are noncanonical. The equality to the original commitment uses the
extra re-encoding check on the recovered family.
-/

namespace Cryptix.CertiAkita.Fp128.Coordinate

open QuadraticRoot (Point Side carrier)
open OuterAir OuterAir.FirstFold
open QuadraticResponse (Challenges Response)

theorem assembled_position (ys : Family) (i : Fin 8) (j : Fin 4) :
    position (sourceBlock (assemble ys) i.val) j.val = position (zCols (ys.get i)) j.val := by
  rw [position_source]
  funext k
  rw [Poly.packedBlock,Poly.read,dite_eq_left (by omega)]
  exact (congrArg (assemble ys).get (Fin.ext (by dsimp;omega))).trans (assembled_at ys i j k)

theorem assembled_projection (ys : Family) (i : Fin 8) (p : Point) (side : Side) :
    carrier side p (zCols (ys.get i)) =
      fun k => side.pick (QuadraticRoot.partialAt (assemble ys) p i.val k.val) := by
  rw [←QuadraticRoot.project_source]
  funext k
  unfold carrier Poly.project Poly.addRows
  apply Poly.sum_congr
  intro j hj
  dsimp only
  have pos := assembled_position ys i ⟨j,hj⟩
  dsimp only at pos
  rw [pos]

variable {s : Setup} {p : Point} {o : Opening} {ys : Family}

def AtAll (s : Setup) (p : Point) (o : Opening) (ys : Family) :=
  ∀ i, AtBlock s p o i (ys.get i)

theorem partials (ok : AtAll s p o ys) :
    o.partials = QuadraticRoot.partials (assemble ys) p := by
  apply Vector.ext
  intro j hj
  let i : Fin 8 := ⟨j/64,by omega⟩
  let k : Fin 64 := ⟨j%64,by omega⟩
  have pos : (⟨i.val*64+k.val,by omega⟩ : Fin 512) = ⟨j,hj⟩ := Fin.ext (by dsimp [i,k];omega)
  have same (side : Side) :
      side.pick o.partials[j] = side.pick (QuadraticRoot.partialAt (assemble ys) p i.val k.val) := by
    have eq := (ok i).2 side k
    rw [pos,assembled_projection] at eq
    exact eq.symm
  rw [QuadraticRoot.partials,Vector.getElem_ofFn]
  exact Ext.ext (same .real) (same .imag)

theorem inputs (ok : AtAll s p o ys) (checked : canonical ys = true) :
    o.inputs = CommitBinding.blocks s (assemble ys) := by
  have eq := of_decide_eq_true checked
  have valid (i : Fin 8) : zCols (ys.get i) = innerDigits (assemble ys) i :=
    (congrArg (fun v : Family => zCols (v.get i)) eq).trans (original_at ..)
  apply Vector.ext
  intro i hi
  let j : Fin 8 := ⟨i,hi⟩
  have e := (ok j).1
  rw [valid j,←inner_correct s _ (by intro l; simp [Poly.read])] at e
  rw [CommitBinding.blocks,Vector.getElem_ofFn]
  exact e.symm

theorem value {cm : Commitment} {r : Request} {a : Challenges}
    (first : checkRows s cm r p o a = true) (ok : AtAll s p o ys) :
    r.value = eval r.point (packed 9 (asTrace (assemble ys))) := by
  obtain ⟨_,point,_,_,val,_⟩ := (rows_iff ..).mp first
  rw [val,partials ok,point,QuadraticRoot.scalar_recomposed]

theorem commitment {cm : Commitment} {r : Request} {a : Challenges}
    (first : checkRows s cm r p o a = true) (ok : AtAll s p o ys)
    (checked : canonical ys = true) : commit s (assemble ys) = cm := by
  have accepted := first
  unfold checkRows at accepted
  have equal := (same_iff ..).mp (Bool.and_eq_true_iff.mp accepted).2
  rw [inputs ok checked,input_eq] at equal
  rw [CommitBinding.commit_eq]
  exact equal

end Cryptix.CertiAkita.Fp128.Coordinate

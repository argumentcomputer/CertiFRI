import Cryptix.CertiAkita.Coordinate

/-!
# Reconstruct a candidate grid from the eight coordinate responses

The neighbor at i is checked against the common challenge vector.
The grid is recomposed from all 13 digits at every position. A separate
test re-encodes the grid to compare each recovered digit against the
canonical representation used by the commitment.
-/

namespace Cryptix.CertiAkita.Fp128.Coordinate

open QuadraticResponse (Response Challenges)
open OuterAir.FirstFold (zCols)

abbrev Family := Vector Response 8
abbrev Neighbors := Vector (Challenges × Response) 8

def apart (a : Challenges) (xs : Neighbors) :=
  ∀ i j : Fin 8, (a.get j ≠ (xs.get i).1.get j) ↔ j = i

instance (a : Challenges) (xs : Neighbors) : Decidable (apart a xs) := by
  unfold apart
  infer_instance

def restore (a : Challenges) (z : Response) (xs : Neighbors) : Family :=
  Vector.ofFn fun i =>
    recover (a.get i) ((xs.get i).1.get i) z (xs.get i).2

def restore? (a : Challenges) (z : Response) (xs : Neighbors) : Option Family :=
  if apart a xs then some (restore a z xs) else none

def assemble (ys : Family) : OuterAir.Grid :=
  Vector.ofFn fun i =>
    position (zCols (ys.get ⟨i.val/2048,by omega⟩)) (i.val/512%4) ⟨i.val%512,by omega⟩

def original (g : OuterAir.Grid) : Family :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn (innerDigits g i j)

def canonical (ys : Family) := decide (ys = original (assemble ys))

def opening? (a : Challenges) (z : Response) (xs : Neighbors) : Option OuterAir.Grid :=
  (restore? a z xs).bind fun ys =>
    let g := assemble ys
    if ys = original g then some g else none

theorem restore_iff (a : Challenges) (z : Response) (xs : Neighbors) (ys : Family) :
    restore? a z xs = some ys ↔ apart a xs ∧ restore a z xs = ys := by
  unfold restore?
  split
  · next h => rw [Option.some.injEq,and_iff_right h]
  · next h => exact iff_of_false (by intro e;cases e) (fun e => h e.1)

theorem opening_iff (a : Challenges) (z : Response) (xs : Neighbors) (g : OuterAir.Grid) :
    opening? a z xs = some g ↔
      ∃ ys, restore? a z xs = some ys ∧ assemble ys = g ∧ canonical ys = true := by
  unfold opening?
  rw [Option.bind_eq_some_iff]
  simp only [canonical,decide_eq_true_eq]
  refine exists_congr fun ys => and_congr_right fun _ => ?_
  split
  · next h => rw [Option.some.injEq,and_iff_left h]
  · next h => exact iff_of_false (by intro e;cases e) (fun e => h e.2)

theorem assembled_at (ys : Family) (i : Fin 8) (j : Fin 4) (k : Fin 512) :
    (assemble ys).get ⟨(i.val*4+j.val)*512+k.val,by omega⟩ =
      position (zCols (ys.get i)) j.val k := by
  rw [assemble,get_ofFn]
  dsimp only
  have block : (⟨((i.val*4+j.val)*512+k.val)/2048,by omega⟩ : Fin 8) = i := Fin.ext (by dsimp;omega)
  have pos : ((i.val*4+j.val)*512+k.val)/512%4 = j.val := by omega
  have col : (⟨((i.val*4+j.val)*512+k.val)%512,by omega⟩ : Fin 512) = k := Fin.ext (by dsimp;omega)
  rw [block,pos,col]

theorem original_at (g : OuterAir.Grid) (i : Fin 8) :
    zCols ((original g).get i) = innerDigits g i := by
  funext j k
  simp only [original,zCols,get_ofFn]

theorem assemble_original (g : OuterAir.Grid) : assemble (original g) = g := by
  apply Vector.ext
  intro n hn
  let i : Fin 8 := ⟨n/2048,by omega⟩
  let j : Fin 4 := ⟨n/512%4,by omega⟩
  let k : Fin 512 := ⟨n%512,by omega⟩
  have eq := assembled_at (original g) i j k
  have index : (⟨(i.val*4+j.val)*512+k.val,by omega⟩ : Fin 16384) = ⟨n,hn⟩ :=
    Fin.ext (by dsimp [i,j,k];omega)
  have src : innerDigits g i = sourceBlock g i.val := by
    simp [sourceBlock]
  rw [original_at,src,position_source g i j,Poly.packedBlock,Poly.read,
    dite_eq_left (by omega)] at eq
  rw [index] at eq
  exact eq.trans (congrArg g.get (Fin.ext (by dsimp [i,j,k];omega)))

end Cryptix.CertiAkita.Fp128.Coordinate

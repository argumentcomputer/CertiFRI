import CryptixProofs.CertiAkita.QuadPartialPlanes
import CryptixProofs.CertiAkita.QuadMatrixCommitField

/-!
# Direct opening digits and their public D columns

Each scalar component contributes eight planes to the public row.
Recombining the digit powers and then the basis coordinates gives
the scalar opening. The same digit layout feeds the packed D product.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadRoot (Profile)
open QuadField (F K L scalar)
open QuadCube (basis)
open QuadMatrixCommit (row row_formula term)

def dWeight (a : Profile) (point : List L) (b : Fin a.width) (t : Fin 2)
    (i : Fin 8) (j : Fin 256) : L :=
  basis (point.drop (10+a.width.log2)) b.val * 65536 ^ i.val * beta t *
    basis ((point.drop 2).take 8) j.val

def dEval (a : Profile) (point : List L) (T : Partial a) : L :=
  ∑ b : Fin a.width, ∑ t : Fin 2, ∑ i : Fin 8, ∑ j : Fin 256,
    dWeight a point b t i j * algebraMap K L (scalar (dDigit a T b t i j))

private theorem rotate (f : Fin 2 → Fin 8 → Fin 256 → L) :
    (∑ t, ∑ i, ∑ j, f t i j) = ∑ j, ∑ t, ∑ i, f t i j := by
  calc
    _ = ∑ t, ∑ j, ∑ i, f t i j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem recombine (z w q : L) :
    (∑ t : Fin 2, ∑ i : Fin 8, w * 65536 ^ i.val * beta t * q *
      algebraMap K L (scalar (QuadMatrixCommit.digit (plane z t) i.val))) =
      w * q * z := by
  calc
    _ = ∑ t : Fin 2, w*q*(beta t * algebraMap K L (scalar (plane z t))) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← radix,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ac_rfl
    _ = _ := by rw [← Finset.mul_sum,coordinates]

attribute [local irreducible] basis beta plane QuadMatrixCommit.digit

theorem dEval_eq (a : Profile) (point : List L) (T : Partial a) :
    dEval a point T = recover a point T := by
  rw [dEval,recover]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [rotate]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dWeight,dDigit_at]
  exact recombine (T b j) _ _

theorem direct (a : Profile) (cells : Array F) (point : List L)
    (size : point.length = a.nv) :
    dEval a point (e a cells point) =
      QuadCube.evaluate a.nv (QuadDot.embedded (grid a cells)) point :=
  (dEval_eq ..).trans (recover_eq a cells point size)

def planeSlots (w : ℕ) : Fin w × Fin 2 ≃ Fin (2*w) where
  toFun x := planeSlot x.1 x.2
  invFun j := (⟨j.val/2,by omega⟩,⟨j.val%2,by omega⟩)
  left_inv x := Prod.ext (Fin.ext (by dsimp [planeSlot]; omega))
    (Fin.ext (by dsimp [planeSlot]; omega))
  right_inv j := Fin.ext (by dsimp [planeSlot]; omega)

def dColumns (w : ℕ) : (Fin w × Fin 2) × Fin 8 ≃ Fin (8*(2*w)) :=
  (Equiv.prodCongr (planeSlots w) (Equiv.refl _)).trans (QuadMatrixCommit.slots _)

theorem dColumns_eq {w : ℕ} (b : Fin w) (t : Fin 2) (i : Fin 8) :
    dColumns w ((b,t),i) = dColumn b t i := rfl

theorem dProduct (setup : Array F) (a : Profile) (T : Partial a) (k : Fin 256) :
    scalar (row setup (planes a T) 256 (2*a.width) 0)[k.val] =
      ∑ b : Fin a.width, ∑ t : Fin 2, ∑ i : Fin 8,
        term setup (2*b.val+t.val) i (fun j => plane (T b j) t) k := by
  rw [row_formula,← Equiv.sum_comp (planeSlots a.width),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  change term setup (2*b.val+t.val) i
    (fun j : Fin 256 => (planes a T).getD ((0+(2*b.val+t.val))*256+j.val) 0) k = _
  simp only [Nat.zero_add,planes_at]

end Cryptix.CertiAkita.QuadPartial

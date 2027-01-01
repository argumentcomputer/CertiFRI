import CryptixProofs.CertiAkita.QuadSuccessorFusionProduct

/-!
# Evaluating the public weight without a basis-vector pass per address

The real and imaginary components of the equality basis give two
public directions. Applying the original equations to them gives the
weight evaluation. The affine bias must be removed on both passes.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

open QuadCube (basis)
open QuadPartial (beta plane)

namespace Instance

def direction (t : Instance) (xs : List L) (j : Fin 2) :=
  Array.ofFn fun i : Fin t.Width => plane (basis xs i.val) j

theorem direction_size (t : Instance) (xs : List L) (j : Fin 2) :
    (t.direction xs j).size = t.Width := Array.size_ofFn

theorem direction_at (t : Instance) (xs : List L) (j : Fin 2) (i : Fin t.Width) :
    (t.direction xs j).getD i.val 0 = plane (basis xs i.val) j := by
  simp only [direction,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left i.isLt,
    Option.getD_some]

theorem affine_eval (t : Instance) (α : L) (u : Array F) (hu : u.size ≤ t.Width) :
    t.batch α u + t.target α = t.dot (t.weights α) u := by
  obtain ⟨c,w,h⟩ := t.form α
  have zero : t.batch α #[] = c := by rw [h _ (by simp),dot_empty,add_zero]
  have same : t.weights α = w := by
    funext i
    rw [weights,zero,h _ (by simp [basisVector]),dot_basis,add_sub_cancel_left]
  rw [same,target,zero,h u hu]
  abel

def publicEval (t : Instance) (α : L) (xs : List L) :=
  ∑ j, beta j * (t.batch α (t.direction xs j) + t.target α)

theorem public_eval (t : Instance) (α : L) (xs : List L) :
    t.publicEval α xs = eval (t.weights α) xs := by
  have eq (j : Fin 2) := t.affine_eval α (t.direction xs j) (t.direction_size xs j).le
  simp only [publicEval,eq,dot,direction_at,Finset.mul_sum,eval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have reorder (x y z : L) : x * (y*z) = x*z*y := by ac_rfl
  calc
    _ = (∑ j, beta j * algebraMap K L (scalar (plane (basis xs i.val) j))) * t.weights α i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => reorder _ _ _
    _ = _ := by rw [QuadPartial.coordinates]

theorem terminal (t : Instance) (u : Array F) (α : L) (c : QuadRound.Cursor)
    (y : L) (claim : model c.value = t.publicEval α c.point * y)
    (opening : eval (t.column u) c.point = y) :
    ¬QuadRound.Wrong (t.test u α) c 0 := by
  rw [public_eval,← opening] at claim
  exact not_not.mpr claim

end Instance
end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

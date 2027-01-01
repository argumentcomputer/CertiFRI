import Cryptix.CertiAkita.DirectForkBlock
import CryptixProofs.CertiAkita.DirectForkAlgebra

/-!
# Exact block recovery on two neighboring responses

The executable computes a full vector of packed products. This
argument identifies the vector with the unique solution of the
response difference equation. No smallness, commitment, or honest
production is presumed in that characterization.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)

variable {n m : ℕ}

theorem stride_model (c : Challenge) : lift (stride c) = raised c := by
  funext j
  simp only [lift,stride,raised,iota]
  split <;> rfl

theorem lift_inj {d : ℕ} {x y : Poly p d} (same : lift x = lift y) : x = y :=
  funext fun i => QuadField.scalar_injective (congrFun same i)

theorem divide_row_eq (k : Challenge) (z w : Poly p 1024) :
    divideRow k z w = multiply (stride k) (fun i => z i - w i) := by
  rw [divideRow]
  split
  · next same =>
    have eq : z = w := by
      funext i
      exact eq_of_beq (List.all_eq_true.mp same i (List.mem_finRange i))
    subst w
    rw [show (fun i => z i - z i) = (fun _ => 0) from funext (fun _ => Fin.sub_self)]
    apply Vector.ext
    intro i hi
    have zero := congrFun (QuadProduct.multiply_eq (stride k) (fun _ => 0)) ⟨i,hi⟩
    rw [Poly.zero_mul] at zero
    rw [Vector.getElem_replicate]
    exact zero.symm
  · rfl

theorem divide_at (k : Challenge) (z w : Columns 1024 m) (j : Fin m) :
    lift (divide k z w j) =
      convolution (raised k) (lift (z j) - lift (w j)) := by
  have slot : divide k z w j =
      (multiply (stride k) (fun i => z j i - w j i)).get := by
    have read : (divideBlock k z w).get j = divideRow k (z j) (w j) :=
      Vector.getElem_ofFn j.isLt
    exact congrArg Vector.get (read.trans (divide_row_eq k _ _))
  rw [slot,QuadProduct.model_multiply,stride_model]
  rfl

def Equation (i : Fin n) (x y : Sample n m) (z : Columns 1024 m) :=
  ∀ j, convolution (step (x.lanes i) (y.lanes i)) (lift (z j)) =
    lift (x.output j) - lift (y.output j)

theorem solve_equation {i : Fin n} {x y : Sample n m} {k : Challenge}
    (ok : inverse? (x.lanes i) (y.lanes i) = some k) (z : Columns 1024 m) :
    divide k x.output y.output = z ↔ Equation i x y z := by
  constructor
  · rintro rfl j
    rw [divide_at,apply_step ok]
  · intro solved
    funext j
    apply lift_inj
    rw [divide_at,← solved j,cancel_step ok]

theorem characterized {i : Fin n} {x y : Sample n m} {z : Columns 1024 m} :
    recover? i x y = some z ↔ Adjacent i x y ∧
      (inverse? (x.lanes i) (y.lanes i)).isSome ∧ Equation i x y z := by
  rw [recover_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,ok,eq⟩
    exact ⟨Option.isSome_iff_exists.mpr ⟨k,ok⟩,(solve_equation ok z).mp eq⟩
  · rintro ⟨yes,eq⟩
    obtain ⟨k,ok⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨k,ok,(solve_equation ok z).mpr eq⟩

theorem recover_unique {i : Fin n} {x y : Sample n m} {z t : Columns 1024 m}
    (ok : recover? i x y = some z) (solves : Equation i x y t) : z = t := by
  obtain ⟨neighbor,unit,_⟩ := characterized.mp ok
  exact Option.some.inj (ok.symm.trans (characterized.mpr ⟨neighbor,unit,solves⟩))

end Cryptix.CertiAkita.Direct.Fork

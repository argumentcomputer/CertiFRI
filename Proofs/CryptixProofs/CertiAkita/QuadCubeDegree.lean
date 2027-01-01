import CryptixProofs.CertiAkita.QuadCubeData

/-!
# Degree-two restrictions over the quadratic extension

Given the coordinates on both sides of the current variable, a
Boolean basis function contributes one affine factor. The product
has degree at most two. The same degree bound holds after summing
over all Boolean assignments to the remaining variables.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadCube

open Polynomial (C)

def basisPoly (xs ys : List L) (i : ℕ) : Polynomial L :=
  let j := i / 2^xs.length
  C (basis xs i) * ((if j.testBit 0 then Polynomial.X else 1-Polynomial.X) *
    C (basis ys (j/2)))

theorem basisPoly_eval (xs ys : List L) (i : ℕ) (r : L) :
    (basisPoly xs ys i).eval r = basis (xs ++ [r] ++ ys) i := by
  rw [List.append_assoc,basis_append,List.singleton_append,basis_cons]
  by_cases bit : (i / 2^xs.length).testBit 0 = true <;>
    simp only [basisPoly,bit,Bool.false_eq_true,↓reduceIte,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_one]

theorem basisPoly_degree (xs ys : List L) (i : ℕ) :
    (basisPoly xs ys i).natDegree ≤ 1 := by
  unfold basisPoly
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,add_zero]
  split
  · exact Polynomial.natDegree_X_le
  · exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) Polynomial.natDegree_X_le)

variable {n : ℕ}

def evaluatePoly (X : Matrix n) (xs ys : List L) : Polynomial L :=
  ∑ i, ∑ j, basisPoly xs ys (address n i j) * C (X i j)

theorem evaluatePoly_eval (X : Matrix n) (xs ys : List L) (r : L) :
    (evaluatePoly X xs ys).eval r = evaluate n X (xs ++ [r] ++ ys) := by
  simp only [evaluatePoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,basisPoly_eval,evaluate_flat]

theorem evaluatePoly_degree (X : Matrix n) (xs ys : List L) :
    (evaluatePoly X xs ys).natDegree ≤ 1 := by
  unfold evaluatePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,add_zero]
  exact basisPoly_degree ..

def honest (X Y : Matrix n) (xs : List L) : ℕ → List L → Polynomial L
  | 0, ys => evaluatePoly X xs ys * evaluatePoly Y xs ys
  | j+1, ys => honest X Y xs j (ys ++ [0]) + honest X Y xs j (ys ++ [1])

theorem honest_eval (X Y : Matrix n) (xs : List L) (j : ℕ) (ys : List L) (r : L) :
    (honest X Y xs j ys).eval r = cube (product n X Y) j (xs ++ [r] ++ ys) := by
  induction j generalizing ys with
  | zero => rw [honest,Polynomial.eval_mul,evaluatePoly_eval,evaluatePoly_eval,cube,product]
  | succ j ih =>
    rw [honest,Polynomial.eval_add,ih,ih,cube]
    simp only [List.append_assoc]

theorem honest_degree (X Y : Matrix n) (xs : List L) (j : ℕ) (ys : List L) :
    (honest X Y xs j ys).natDegree ≤ 2 := by
  induction j generalizing ys with
  | zero =>
    rw [honest]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (evaluatePoly_degree ..) (evaluatePoly_degree ..))
  | succ j ih =>
    rw [honest]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (ih _) (ih _))

theorem degree (n : ℕ) (_sel : n = 30 ∨ n = 32) (X Y : Matrix n) :
    LowDegree n (product n X Y) := by
  intro xs j _
  refine ⟨honest X Y xs j [],honest_degree ..,fun r => ?_⟩
  rw [honest_eval,List.append_nil]

end Cryptix.CertiAkita.QuadCube

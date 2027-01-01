import CryptixProofs.CertiAkita.LinkCubeShapeData

/-!
# Honest univariate restrictions of the link product

With any prefix and suffix fixed, each Boolean address contributes
one affine factor. Multiplying the two multilinear extensions gives
degree at most two. Summing over all suffixes preserves this bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCube

open BookSum (K)
open LinkCombined (Matrix)
open LinkWire (Transcript)
open Polynomial (C)

variable {t : Transcript}

def basisPoly (xs ys : List K) (i : ℕ) : Polynomial K :=
  let j := i / 2^xs.length
  C (basis xs i) * ((if j.testBit 0 then Polynomial.X else 1 - Polynomial.X) *
    C (basis ys (j/2)))

theorem basisPoly_eval (xs ys : List K) (i : ℕ) (r : K) :
    (basisPoly xs ys i).eval r = basis (xs ++ [r] ++ ys) i := by
  rw [List.append_assoc,basis_append,List.singleton_append,basis_cons]
  by_cases bit : (i / 2^xs.length).testBit 0 = true <;>
    simp only [basisPoly,bit,Bool.false_eq_true,↓reduceIte,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_one]

theorem basisPoly_degree (xs ys : List K) (i : ℕ) :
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

def evaluatePoly (X : Matrix t) (xs ys : List K) : Polynomial K :=
  ∑ i, ∑ j, basisPoly xs ys (address t i j) * C (X i j)

theorem evaluatePoly_eval (X : Matrix t) (xs ys : List K) (r : K) :
    (evaluatePoly X xs ys).eval r = evaluate X (xs ++ [r] ++ ys) := by
  simp only [evaluatePoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,basisPoly_eval,evaluate]

theorem evaluatePoly_degree (X : Matrix t) (xs ys : List K) :
    (evaluatePoly X xs ys).natDegree ≤ 1 := by
  unfold evaluatePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,add_zero]
  exact basisPoly_degree ..

def honest (X Y : Matrix t) (xs : List K) : ℕ → List K → Polynomial K
  | 0, ys => evaluatePoly X xs ys * evaluatePoly Y xs ys
  | j+1, ys => honest X Y xs j (ys ++ [0]) + honest X Y xs j (ys ++ [1])

theorem honest_eval (X Y : Matrix t) (xs : List K) (j : ℕ) (ys : List K) (r : K) :
    (honest X Y xs j ys).eval r = cube (product X Y) j (xs ++ [r] ++ ys) := by
  induction j generalizing ys with
  | zero => rw [honest,Polynomial.eval_mul,evaluatePoly_eval,evaluatePoly_eval,cube,product]
  | succ j ih =>
    rw [honest,Polynomial.eval_add,ih,ih,cube]
    simp only [List.append_assoc]

theorem honest_degree (X Y : Matrix t) (xs : List K) (j : ℕ) (ys : List K) :
    (honest X Y xs j ys).natDegree ≤ 2 := by
  induction j generalizing ys with
  | zero =>
    rw [honest]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (evaluatePoly_degree ..) (evaluatePoly_degree ..))
  | succ j ih =>
    rw [honest]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (ih _) (ih _))

variable {nv : ℕ} {ctx root air wire : ByteArray}

/-- The degree calculation is valid even on arbitrary prefixes. The
shape arguments keep this interface parallel to the endpoint theorem. -/
theorem degree_shape (t : Transcript) (_sel : t.nv = 30 ∨ t.nv = 32)
    (_size : t.point.size = t.nv) (X Y : Matrix t) :
    LowDegree t.nv (product X Y) := by
  intro xs j _
  refine ⟨honest X Y xs j [],honest_degree ..,fun r => ?_⟩
  rw [honest_eval,List.append_nil]

theorem low_degree (h : LinkWire.Receipt nv ctx root air wire t) (X Y : Matrix t) :
    LowDegree t.nv (product X Y) :=
  degree_shape t (selected h) (point_length h) X Y

end Cryptix.CertiAkita.LinkCube

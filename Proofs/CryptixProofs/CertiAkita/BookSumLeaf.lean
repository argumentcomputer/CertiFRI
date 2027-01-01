import Cryptix.CertiAkita.BookSumStage1
import CryptixProofs.CertiAkita.BookSumRange

/-!
# Stage 1 terminal polynomials

Each quartic covers four consecutive k(k+1) roots. The verifier
evaluates at the received image after the weighted polynomial
combination. This is equivalent to the executable's weighted sum
of evaluations. The ordinary L2 route also evaluates the multilinear
equality polynomial at the final point.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F q)
open Fp128.Ext (scalar)


open Polynomial (C X natDegree_add_le natDegree_mul_le natDegree_X_sub_C_le)

theorem scalar_nat (n : ℕ) : scalar (Fin.ofNat q n) = (n : K) := rfl

def rootFactor (k : ℕ) : Polynomial K := X - C ((k * (k+1) : ℕ) : K)

def quarticAt (i : ℕ) : Polynomial K :=
  rootFactor (4*i) * rootFactor (4*i+1) * rootFactor (4*i+2) * rootFactor (4*i+3)

def leafPolynomial : ℕ → List K → Polynomial K
  | _, [] => 0
  | i, w :: ws => C w * quarticAt i + leafPolynomial (i+1) ws

theorem quarticAt_degree (i : ℕ) : (quarticAt i).natDegree ≤ 4 := by
  have fac (k : ℕ) : (rootFactor k).natDegree ≤ 1 := natDegree_X_sub_C_le _
  unfold quarticAt
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (fac _) (fac _))) (fac _))) (fac _))

theorem leafPolynomial_degree (i : ℕ) (weights : List K) :
    (leafPolynomial i weights).natDegree ≤ 4 := by
  induction weights generalizing i with
  | nil => simp [leafPolynomial]
  | cons w ws ih =>
    rw [leafPolynomial]
    refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (ih _))
    rw [Polynomial.natDegree_C,zero_add]
    exact quarticAt_degree i

theorem limb_scalar (i : ℕ) (x : F) :
    scalar (limb i x) = (quarticAt i).eval (scalar x) := by
  simp only [limb,scalar_mul,scalar_sub,digitRoot,scalar_nat,quarticAt,rootFactor,
    Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

theorem leaf_scalar (x : F) (i : ℕ) (ws : List F) :
    scalar (leaf x i ws) = (leafPolynomial i (ws.map scalar)).eval (scalar x) := by
  induction ws generalizing i with
  | nil => simp [leaf,leafPolynomial,scalar_zero]
  | cons w ws ih =>
    rw [leaf,scalar_add,scalar_mul,limb_scalar,ih,List.map_cons,leafPolynomial,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]

theorem leaf_singleton (x : F) : leaf x 0 [1] = quartic x := by
  apply scalar_injective
  rw [leaf,leaf,scalar_add,scalar_zero,add_zero,scalar_mul,scalar_one,one_mul]
  rw [quartic_eq]
  simp only [limb,scalar_mul,scalar_sub]
  have h : scalar (digitRoot (4*0)) = 0 := rfl
  rw [h,sub_zero]
  rfl

def eqMle (xs ys : List K) : K :=
  (List.zipWith (fun x y => x*y + (1-x)*(1-y)) xs ys).prod

theorem equality_scalar (xs ys : List F) :
    scalar (equality xs ys) = eqMle (xs.map scalar) (ys.map scalar) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equality,eqMle,scalar_one]
  | cons x xs ih =>
    cases ys with
    | nil => simp [equality,eqMle,scalar_one]
    | cons y ys =>
      rw [equality,scalar_mul,scalar_add,scalar_mul,scalar_mul,scalar_sub,scalar_sub,
        scalar_one,ih]
      rfl

end Cryptix.CertiAkita.BookSum

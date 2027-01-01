import Cryptix.CertiAkita.BookSum
import CryptixProofs.CertiAkita.Fp128Ext
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Algebraic meaning of a compact Akita round

The transmitted coefficients and the incoming claim uniquely fix
the omitted coefficient. Standard and equality-factored messages
enforce different linear equations. All claims are in the verified
fp128 base field.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F q)
open Fp128.Ext (scalar)

open Polynomial (C X natDegree_add_le natDegree_mul_le)

abbrev K := ZMod q

theorem scalar_injective : Function.Injective scalar := fun _ _ h => h
theorem scalar_zero : scalar 0 = 0 := rfl
theorem scalar_one : scalar 1 = 1 := rfl
theorem scalar_add (x y : F) : scalar (x+y) = scalar x + scalar y := rfl
theorem scalar_sub (x y : F) : scalar (x-y) = scalar x - scalar y := rfl
theorem scalar_mul (x y : F) : scalar (x*y) = scalar x * scalar y := rfl

def polynomial : List F → Polynomial K
  | [] => 0
  | c :: cs => C (scalar c) + X * polynomial cs

theorem evaluate (x : F) (cs : List F) :
    scalar (eval x cs) = (polynomial cs).eval (scalar x) := by
  induction cs with
  | nil => simp [eval,polynomial,scalar_zero]
  | cons c cs ih =>
    rw [eval,scalar_add,scalar_mul,ih,polynomial,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X]

theorem degree_bound (cs : List F) :
    (polynomial cs).natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [polynomial]
  | cons c cs ih =>
    cases cs with
    | nil => simp [polynomial]
    | cons d ds =>
      rw [polynomial]
      refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      rw [Polynomial.natDegree_X]
      simp only [List.length_cons] at ih ⊢
      omega

theorem add_fold (xs : List F) (a : F) :
    scalar (xs.foldl (· + ·) a) = scalar a + (polynomial xs).eval 1 := by
  induction xs generalizing a with
  | nil => simp [polynomial]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,scalar_add,polynomial,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X,one_mul,add_assoc]

theorem sub_fold (xs : List F) (a : F) :
    scalar (xs.foldl (· - ·) a) = scalar a - (polynomial xs).eval 1 := by
  induction xs generalizing a with
  | nil => simp [polynomial]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,scalar_sub,polynomial,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X,one_mul]
    abel

/-- Standard rounds sum the endpoints. In the normalized tree the two
endpoints are combined at the current equality coordinate. -/
def endpoints (tau : Option F) (p : Polynomial K) : K :=
  match tau with
  | none => p.eval 0 + p.eval 1
  | some y => (1 - scalar y) * p.eval 0 + scalar y * p.eval 1

theorem linear_iff (claim a b : F) (xs : List F) :
    endpoints none (polynomial (a :: b :: xs)) = scalar claim ↔
      b = xs.foldl (· - ·) (claim - a - a) := by
  have eq : endpoints none (polynomial (a :: b :: xs)) =
      scalar claim + (scalar b - scalar (xs.foldl (· - ·) (claim - a - a))) := by
    rw [endpoints,sub_fold,scalar_sub,scalar_sub]
    simp only [polynomial,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
      Polynomial.eval_X,zero_mul,one_mul,add_zero]
    abel
  rw [eq,add_eq_left,sub_eq_zero,scalar_injective.eq_iff]

theorem constant_iff (claim tau a : F) (xs : List F) :
    endpoints (some tau) (polynomial (a :: xs)) = scalar claim ↔
      a = claim - tau * xs.foldl (· + ·) 0 := by
  have eq : endpoints (some tau) (polynomial (a :: xs)) =
      scalar claim + (scalar a - scalar (claim - tau * xs.foldl (· + ·) 0)) := by
    rw [endpoints,scalar_sub,scalar_mul,add_fold,scalar_zero]
    simp only [polynomial,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
      Polynomial.eval_X,zero_mul,one_mul,add_zero,zero_add]
    ring
  rw [eq,add_eq_left,sub_eq_zero,scalar_injective.eq_iff]

end Cryptix.CertiAkita.BookSum

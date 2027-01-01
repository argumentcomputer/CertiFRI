import CryptixProofs.CertiAkita.QuadSuccessorResidual

/-!
# Equality-weight tests for the five range residuals

A single point is shared by the five tests. An incorrect table has
a nonzero evaluation at a full-length point. If the nonzero
evaluation becomes impossible when a prefix grows by one draw, that
draw is a root of a fixed nonzero affine polynomial.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)

namespace Nibble

open QuadCube (basis cube basisPoly basisPoly_eval basisPoly_degree)
open Polynomial (C)

variable {n : ℕ}

def value (e : Table n) (j : Fin 5) (xs : List L) : L :=
  ∑ i, basis xs i.val * algebraMap K L (e i j)

def Live (e : Table n) (xs : List L) : Prop :=
  ∃ (j : Fin 5) (ys : List L), xs.length + ys.length = n ∧ value e j (xs ++ ys) ≠ 0

theorem projection (e : Table n) (i : Fin (2^n)) (j : Fin 5) :
    cube (fun xs => basis xs i.val * value e j xs) n [] = algebraMap K L (e i j) := by
  have term (k : Fin (2^n)) (xs : List L) :
      basis xs i.val * (basis xs k.val * algebraMap K L (e k j)) =
        algebraMap K L (e k j) * (basis xs i.val * basis xs k.val) := by ac_rfl
  have delta (k : Fin (2^n)) :
      cube (fun xs => basis xs i.val * basis xs k.val) n [] =
        if i = k then 1 else 0 := by
    simp only [QuadCube.orthogonal _ _ _ i.isLt k.isLt,Fin.val_inj]
  simp only [value,Finset.mul_sum,term,QuadCube.cube_sum,QuadCube.cube_scale,delta]
  simp

private theorem cube_zero (f : List L → L) (xs : List L) (n : ℕ)
    (h : ∀ ys, ys.length = xs.length+n → f ys = 0) :
    cube f n xs = 0 := by
  induction n generalizing xs with
  | zero => exact h xs (by simp)
  | succ n ih =>
    rw [cube,ih,ih,zero_add]
    all_goals intro ys len;apply h;simp at len;omega

theorem live_iff (e : Table n) : Live e [] ↔ ¬ Clear e := by
  constructor
  · rintro ⟨j,ys,_,ne⟩ ok
    exact ne (by simp [value,ok _ _])
  · intro bad
    by_contra none
    apply bad
    intro i j
    apply (algebraMap K L).injective
    rw [map_zero,← projection]
    apply cube_zero
    · intro ys len
      have eq : value e j ([] ++ ys) = 0 := by
        by_contra ne
        exact none ⟨j,ys,by simpa using len,ne⟩
      rw [List.nil_append] at eq
      rw [eq,mul_zero]

def affine (e : Table n) (j : Fin 5) (xs ys : List L) : Polynomial L :=
  ∑ i, basisPoly xs ys i.val * C (algebraMap K L (e i j))

theorem eval_affine (e : Table n) (j : Fin 5) (xs ys : List L) (r : L) :
    (affine e j xs ys).eval r = value e j (xs ++ [r] ++ ys) := by
  simp only [affine,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    basisPoly_eval,value]

theorem degree (e : Table n) (j : Fin 5) (xs ys : List L) :
    (affine e j xs ys).natDegree ≤ 1 := by
  unfold affine
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,add_zero]
  exact basisPoly_degree ..

theorem restriction (e : Table n) (xs : List L) (lt : xs.length < n) (h : Live e xs) :
    ∃ f : Polynomial L, f.natDegree ≤ 1 ∧ f ≠ 0 ∧
      ∀ r, ¬Live e (xs ++ [r]) → f.eval r = 0 := by
  obtain ⟨j,ys,len,ne⟩ := h
  cases ys with
  | nil => simp only [List.length_nil] at len;omega
  | cons r ys =>
    refine ⟨affine e j xs ys,degree ..,?_,?_⟩
    · intro zero
      apply ne
      rw [← List.singleton_append,← List.append_assoc,← eval_affine,zero,Polynomial.eval_zero]
    · intro x stop
      rw [eval_affine]
      by_contra nz
      exact stop ⟨j,ys,by simp at len ⊢;omega,nz⟩

end Nibble
end Cryptix.CertiAkita.QuadSuccessor

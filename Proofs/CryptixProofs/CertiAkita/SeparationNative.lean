import CryptixProofs.CertiAkita.SeparationDeterminant
import Cryptix.CertiAkita.Fp128Challenges
import Cryptix.CertiAkita.RingLaws
import Cryptix.CertiAkita.PolynomialMatrix

/-!
# Cancellation for the verifier's signed 64-coefficient challenges

The executable convolution computes exactly the signed shift matrix
over the prime field. Each challenge coefficient lifts to an integer in
the closed interval from −2 through 2. Their differences therefore fit
the determinant estimate.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation

open Matrix Fp128

def vec (x : Poly q 64) : Idx → K := fun i => Ext.scalar (x i)

theorem vec_injective : Function.Injective vec := by
  intro a b eq
  exact eq

private theorem scalar_sum (n : ℕ) (f : ℕ → F) :
    Ext.scalar (Poly.sum n f) = ∑ i : Fin n, Ext.scalar (f i.val) := by
  induction n with
  | zero => rw [Poly.sum,Finset.univ_eq_empty,Finset.sum_empty];rfl
  | succ n ih =>
    rw [Poly.sum,Fin.sum_univ_castSucc]
    change Ext.scalar (Poly.sum n f) + Ext.scalar (f n) = _
    rw [ih];rfl

theorem mul (x y : Poly q 64) :
    vec (Poly.mul x y) = shift (vec x) *ᵥ vec y := by
  rw [Poly.mul_comm]
  funext i
  change Ext.scalar (Poly.conv y x i.val) - Ext.scalar (Poly.conv y x (64+i.val)) =
    ∑ j, shift (vec x) i j * vec y j
  rw [Poly.conv,Poly.conv,scalar_sum,scalar_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := i.isLt
  have hj := j.isLt
  rw [shift,Matrix.of_apply]
  by_cases h : j.val ≤ i.val
  · simp only [h,ite_true,show j.val ≤ 64+i.val by omega,Poly.read,hj,show i.val-j.val < 64 by omega,
      show ¬64+i.val-j.val < 64 by omega,↓reduceDIte]
    change vec y j * vec x ⟨i.val-j.val,by omega⟩ - vec y j * 0 = _
    ring
  · simp only [h,ite_false,show j.val ≤ 64+i.val by omega,ite_true,Poly.read,
      hj,show 64+i.val-j.val < 64 by omega,↓reduceDIte]
    change (0:K) - vec y j * vec x ⟨64+i.val-j.val,by omega⟩ = _
    ring

def signed (a : F) : ℤ :=
  if a == 0 then 0 else if a == 1 then 1 else if a == -1 then -1 else
    if a == 2 then 2 else -2

theorem signed_ok {a : F} (h : Sparse.allowed a = true) :
    (signed a : K) = Ext.scalar a ∧ |signed a| ≤ 2 := by
  simp only [Sparse.allowed,Sparse.isUnit,Sparse.isDouble,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with ((rfl | rfl | rfl) | rfl | rfl) <;> decide +kernel

theorem at_valid {a : Vector F 64} (h : Sparse.Valid a) (i : Idx) :
    (signed (a.get i) : K) = vec a.get i ∧ |signed (a.get i)| ≤ 2 := by
  apply signed_ok
  exact List.all_eq_true.mp h.2.2 _ (by
    change a[i.val] ∈ a.toList
    rw [←Vector.getElem_toList (xs := a) (i := i.val) (by simp)]
    exact List.getElem_mem ..)

def diff (a b : Vector F 64) : Idx → ℤ := fun i => signed (a.get i) - signed (b.get i)

variable {a b : Vector F 64} (ha : Sparse.Valid a) (hb : Sparse.Valid b)
include ha hb

theorem small (i : Idx) : |diff a b i| ≤ 4 := by
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (at_valid ha i).2 (at_valid hb i).2).trans_eq (by decide)

theorem image : residue (diff a b) = vec a.get - vec b.get := by
  funext i
  rw [residue,diff,Int.cast_sub,(at_valid ha i).1,(at_valid hb i).1]
  rfl

theorem nonzero (ne : a ≠ b) : diff a b ≠ 0 := by
  intro zero
  have e := image ha hb
  rw [zero,show residue 0 = 0 from by funext i; simp [residue],eq_comm,sub_eq_zero] at e
  exact ne (Vector.ext (fun k hk => congrFun (vec_injective e) ⟨k,hk⟩))

omit ha hb in
theorem shift_sub (a b : Idx → K) : shift (a-b) = shift a - shift b := by
  ext i j
  rw [shift,shift,shift,Matrix.sub_apply,Matrix.of_apply,Matrix.of_apply,Matrix.of_apply]
  split
  · rfl
  · simp only [Pi.sub_apply]; ring

theorem unique {x : Poly q 64} (nz : x ≠ fun _ => 0)
    (eq : Poly.mul a.get x = Poly.mul b.get x) : a = b := by
  by_contra ne
  have e := congrArg vec eq
  rw [mul,mul] at e
  have z : shift (residue (diff a b)) *ᵥ vec x = 0 := by
    rw [image ha hb, shift_sub, Matrix.sub_mulVec,e,sub_self]
  have out := cancel (nonzero ha hb ne) (small ha hb) z
  exact nz out

end Cryptix.CertiAkita.Separation

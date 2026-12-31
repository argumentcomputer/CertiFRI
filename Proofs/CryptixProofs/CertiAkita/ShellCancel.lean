import CryptixProofs.CertiAkita.ShellRows
import CryptixProofs.CertiAkita.ShellDeterminant
import Cryptix.CertiAkita.RingLaws

/-!
# Dimension-independent cancellation for the four unit shells

The column-sum bound grows with the sixteenth power of the total
signed coefficient magnitude for each prime factor in the divisor.
Only the small input difference needs an integer lift. The vector
on the right of the multiplication may be arbitrary.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation.Shell

open Matrix Fp128
open Fp128.UnitShell (Profile)

theorem cap (p : Profile) : (128 : ℤ)^p.d < (q:ℤ)^factorSize p := by
  rw [dimension,pow_mul]
  exact pow_lt_pow_left₀ (by decide +kernel : (128:ℤ)^16 < q) (by positivity)
    (by unfold factorSize; positivity)

theorem lower (p : Profile) {a : Fin p.d → ℤ} {v : Fin p.d → K}
    (hv : v ≠ 0) (zero : shift (fun i => (a i : K)) *ᵥ v = 0) :
    (q:ℤ)^factorSize p ∣ (shift a).det := by
  obtain ⟨g,monic,dg,cols⟩ := factor p hv zero
  have lt : g.natDegree < p.d := by
    rw [dg,dimension]
    have h : 0 < factorSize p := by unfold factorSize; positivity
    omega
  rw [←dg]
  apply divides monic lt
  intro j
  have eq : (fun i => ((shift a i j : ℤ) : K)) = fun i => shift (fun k => (a k : K)) i j := by
    funext i
    rw [shift,shift,Matrix.of_apply,Matrix.of_apply]
    split <;> simp
  rw [eq]
  exact cols j

theorem cancel (p : Profile) {a : Fin p.d → ℤ} (ne : a ≠ 0)
    (small : (∑ i, |a i|) ≤ 128) {v : Fin p.d → K}
    (zero : shift (fun i => (a i : K)) *ᵥ v = 0) : v = 0 := by
  by_contra hv
  have h : |(shift a).det| < (q:ℤ)^factorSize p :=
    (column_bound a).trans_lt ((pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) small _).trans_lt (cap p))
  exact h.not_ge (Int.le_of_dvd (abs_pos.mpr (nonsingular p ne))
    ((dvd_abs ..).mpr (lower p hv zero)))

def vec {d : ℕ} (x : Poly q d) : Fin d → K := fun i => Ext.scalar (x i)

private theorem as_sum (n : ℕ) (f : ℕ → F) :
    Ext.scalar (Poly.sum n f) = ∑ i : Fin n, Ext.scalar (f i.val) := by
  induction n with
  | zero => rw [Poly.sum,Finset.univ_eq_empty,Finset.sum_empty];rfl
  | succ n ih =>
    rw [Poly.sum,Fin.sum_univ_castSucc]
    change Ext.scalar (Poly.sum n f) + Ext.scalar (f n) = _
    rw [ih];rfl

theorem mul {d : ℕ} (x y : Poly q d) :
    vec (Poly.mul x y) = shift (vec x) *ᵥ vec y := by
  rw [Poly.mul_comm]
  funext i
  change Ext.scalar (Poly.conv y x i.val) - Ext.scalar (Poly.conv y x (d+i.val)) =
    ∑ j, shift (vec x) i j * vec y j
  rw [Poly.conv,Poly.conv,as_sum,as_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shift,Matrix.of_apply]
  by_cases h : j.val ≤ i.val
  · simp only [h,ite_true,show j.val ≤ d+i.val by omega,Poly.read,j.isLt,
      show i.val-j.val < d by omega,show ¬d+i.val-j.val < d by omega,↓reduceDIte]
    change vec y j * vec x ⟨i.val-j.val,by omega⟩ - vec y j * 0 = _
    ring
  · simp only [h,ite_false,show j.val ≤ d+i.val by omega,ite_true,Poly.read,j.isLt,
      show d+i.val-j.val < d by omega,↓reduceDIte]
    change (0:K) - vec y j * vec x ⟨d+i.val-j.val,by omega⟩ = _
    ring

theorem shift_sub {d : ℕ} (a b : Fin d → K) : shift (a-b) = shift a - shift b := by
  ext i j
  rw [shift,shift,shift,Matrix.sub_apply,Matrix.of_apply,Matrix.of_apply,Matrix.of_apply]
  split
  · rfl
  · simp only [Pi.sub_apply];ring

theorem unique (p : Profile) {x y z : Poly q p.d} {a : Fin p.d → ℤ}
    (ne : a ≠ 0) (small : (∑ i, |a i|) ≤ 128)
    (residue : ∀ i, (a i : K) = Ext.scalar (x i) - Ext.scalar (y i))
    (eq : Poly.mul x z = Poly.mul y z) : z = fun _ => 0 := by
  have diff : (fun i => (a i : K)) = vec x - vec y := funext residue
  have h := congrArg vec eq
  rw [mul,mul] at h
  have zero : shift (fun i => (a i : K)) *ᵥ vec z = 0 := by
    rw [diff,shift_sub,Matrix.sub_mulVec,h,sub_self]
  exact cancel p ne small zero

end Cryptix.CertiAkita.Separation.Shell

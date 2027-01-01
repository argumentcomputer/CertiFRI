import CryptixProofs.CertiAkita.QuadShellCancelDet
import CryptixProofs.CertiAkita.QuadShellValid
import CryptixProofs.CertiAkita.QuadPartialFold
import CryptixProofs.CertiAkita.QuadProductRing

/-!
# Cancellation of two distinct p275 shell actions

The operator here is the same quadratic-field convolution used in
the first-fold partial equation. Distinct valid challenge vectors
cannot agree on any nonzero carrier vector.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadShell

open Matrix
open QuadField (K L scalar)
open QuadProduct (lift)
open QuadPartial (liftCarrier)
open QuadTrace (convolution convolutionTerm)
open Separation (shift)

namespace Cancel

def difference (u v : Challenge) (i : Fin 256) : ℤ :=
  (scalar (u.get i)).valMinAbs - (scalar (v.get i)).valMinAbs

theorem difference_cast (u v : Challenge) (i : Fin 256) :
    (difference u v i : K) = lift u.get i - lift v.get i := by
  rw [difference,Int.cast_sub,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs]
  rfl

theorem difference_ne {u v : Challenge} (ne : u ≠ v) : difference u v ≠ 0 := by
  intro zero
  apply ne
  apply Vector.ext
  intro i hi
  have eq := difference_cast u v ⟨i,hi⟩
  rw [zero,Pi.zero_apply,Int.cast_zero] at eq
  exact QuadField.scalar_injective (sub_eq_zero.mp eq.symm)

private theorem unit_bound {u : Challenge} (h : Valid u) (i : Fin 256) :
    |(scalar (u.get i)).valMinAbs| ≤ 1 := by
  rcases h.coeff i with eq | eq | eq <;> rw [eq] <;> decide +kernel

theorem difference_bound {u v : Challenge} (hu : Valid u) (hv : Valid v) :
    (∑ i, |difference u v i|) ≤ 512 := by
  calc
    _ ≤ ∑ _ : Fin 256, (1 + 1 : ℤ) := Finset.sum_le_sum fun i _ =>
      (abs_sub _ _).trans (add_le_add (unit_bound hu i) (unit_bound hv i))
    _ = _ := by simp

theorem shift_sub {d : ℕ} (a b : Fin d → L) : shift (a-b) = shift a - shift b := by
  apply Matrix.ext
  intro i j
  rw [shift,shift,shift,Matrix.sub_apply,Matrix.of_apply,Matrix.of_apply,Matrix.of_apply]
  split
  · rfl
  · simp only [Pi.sub_apply]
    ring

theorem shift_convolution {d : ℕ} (c x : Fin d → L) :
    shift c *ᵥ x = convolution c x := by
  funext i
  change (∑ j, shift c i j * x j) = ∑ j, convolutionTerm c x i j
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shift,Matrix.of_apply,convolutionTerm]
  split
  · rfl
  · exact neg_mul _ _

theorem injective {u v : Challenge} (hu : Valid u) (hv : Valid v) (ne : u ≠ v) :
    (shift (liftCarrier (lift u.get) - liftCarrier (lift v.get))).det ≠ 0 := by
  have cast : (fun i => algebraMap K L (difference u v i : K)) =
      liftCarrier (lift u.get) - liftCarrier (lift v.get) := by
    funext i
    rw [difference_cast,map_sub]
    rfl
  rw [← cast]
  exact lift_det (base_det (difference_ne ne) (difference_bound hu hv))

end Cancel

theorem cancel {u v : Challenge} (hu : Valid u) (hv : Valid v) (hne : u ≠ v)
    {x : Fin 256 → L}
    (eq : convolution (liftCarrier (lift u.get)) x = convolution (liftCarrier (lift v.get)) x) :
    x = 0 := by
  by_contra live
  apply Cancel.injective hu hv hne
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x,live,?_⟩
  rw [Cancel.shift_sub,Matrix.sub_mulVec,Cancel.shift_convolution,
    Cancel.shift_convolution,eq,sub_self]

end Cryptix.CertiAkita.QuadShell

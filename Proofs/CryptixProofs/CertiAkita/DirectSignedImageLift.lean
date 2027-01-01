import CryptixProofs.CertiAkita.DirectSignedCarrierGrid
import CryptixProofs.CertiAkita.QuadPartialCarrier

/-!
# The sparse challenge in the signed image equations

Combining the actual rotated grid against a coefficient probe gives
negacyclic multiplication by the stride-four challenge. This identity
holds for every challenge vector, independently of its source.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open QuadTrace (convolution)
open QuadPartial (iota coefficients coefficient iota_at)
open QuadSuccessor.Radix16.Fusion (transpose_dot)

def imageLift (v : QuadShell.Challenge) (j : Fin 1024) : L :=
  algebraMap K L (iota (QuadProduct.lift v.get) j)

def imageQuarter (low : Array E) (k : Fin 4) (j : Fin 1024) :=
  model (if j.val/256 = k.val then low[j.val%256]! else 0)

theorem imageLift_at (v : QuadShell.Challenge) (j : Fin 256) (t : Fin 4) :
    imageLift v (coefficient j t) =
      if t = 0 then model (QuadField.embed v[j.val]!) else 0 := by
  rw [imageLift,iota_at]
  have read : v[j.val]! = v.get j := by
    rw [getElem!_pos v j.val j.isLt]
    rfl
  by_cases h : t = 0
  · subst t
    rw [ite_eq_left (show (0 : Fin 4).val = 0 from rfl),ite_eq_left rfl,read]
    rfl
  · rw [ite_eq_right (show t.val ≠ 0 from fun e => h (Fin.ext e)),ite_eq_right h,map_zero]

theorem imageLift_sum (v : QuadShell.Challenge) (f : Fin 1024 → L) :
    (∑ i, f i * imageLift v i) =
    ∑ j : Fin 256, f (liftIndex (by decide : 4*256 ≤ 1024) j) * model (QuadField.embed v[j.val]!) := by
  rw [← Equiv.sum_comp coefficients,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem (0 : Fin 4) (Finset.mem_univ _)]
  · change f (coefficient j 0) * imageLift v (coefficient j 0) = _
    rw [imageLift_at,ite_eq_left rfl]
    rfl
  · intro t _ ne
    change f (coefficient j t) * imageLift v (coefficient j t) = _
    rw [imageLift_at,ite_eq_right ne,mul_zero]

theorem lifted_image (v : QuadShell.Challenge) (low : Array E) (k : Fin 4) (j : Fin 1024) :
    lifted (spike (609+j.val)) (by decide : 4*256 ≤ 1024) v low k =
      convolution (imageLift v) (imageQuarter low k) j := by
  let w := fun i : Fin 1024 => spike (609+j.val) (609+i.val)
  have eq := transpose_dot w (imageLift v) (imageQuarter low k)
  rw [transpose_swap,imageLift_sum] at eq
  have value (x : Fin 1024 → L) : (∑ i, w i * x i) = x j := by
    simp [w,spike,Fin.val_inj]
  rw [value] at eq
  exact eq.symm

end Cryptix.CertiAkita.Direct.Product.Fold

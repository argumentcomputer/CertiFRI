import CryptixProofs.CertiAkita.DirectTailPathValue
import CryptixProofs.CertiAkita.DirectSignedImageCanonical

/-!
# Recovering the two physical columns from their paths

The T digits reconstruct each degree-below-1024 source image
exactly. Equality of the H main paths already fixes all decoded
quadratic partials, even if the two successors differ elsewhere.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable Grid grid powers rowDot rotate scalar scale sum)
open Product (bank cell corner)
open Product.Fold (Row Pick selectRow unpack assembleT)
open QuadTrace (convolution)
open QuadPartial (liftCarrier)

open QuadMatrixCommit (native)
open Product (power_at)
open Product.Fold (component_agrees imageSlice imageWithin imageAddress assembleT_apply radix₁₆)
open QuadSuccessor.Radix16 (planes slot)

variable {a : Profile} {s v u u' : Array F}

private theorem plane_address (b : Fin (blocks a)) (j : Fin 1024) :
    (native b (imageSlice j)).val*256+(imageWithin j).val = b.val*1024+j.val := by
  dsimp only [native]
  rw [Nat.add_mul,Nat.add_assoc,imageAddress,Nat.mul_comm 4 b.val,Nat.mul_assoc]

def Canonical (a : Profile) (s v u : Array F) :=
  (pathF a u).main = planes (liveImages a s v) (blocks a)

theorem plane_digit (same : Canonical a s v u) (b : Fin (blocks a))
    (j : Fin 1024) (k : Fin 32) :
    cell u ((1024+16*blocks a+4*32*b.val+32*(imageSlice j).val+k.val)*256+
      (imageWithin j).val) =
    algebraMap K L (QuadField.scalar (Gadget.balanced 8 32
      (blockProduct s v b.val j) k.val)) := by
  let address := slot (native b (imageSlice j)) k
  have read := congrFun (congrFun same address) (imageWithin j)
  change u.getD ((1024+16*blocks a)*256+address.val*256+(imageWithin j).val) 0 =
    planes (liveImages a s v) (blocks a) (slot (native b (imageSlice j)) k) (imageWithin j) at read
  have eq : (1024+16*blocks a)*256+address.val*256+(imageWithin j).val =
      (1024+16*blocks a+4*32*b.val+32*(imageSlice j).val+k.val)*256+
      (imageWithin j).val := by
    dsimp only [address,slot,native]
    omega
  rw [eq,QuadSuccessor.Radix16.plane_at,plane_address,liveImages_at] at read
  rw [cell,read]

theorem decoded_image (same : Canonical a s v u) (b : Fin (blocks a)) (j : Fin 1024) :
    decodedT a u b.val j =
      algebraMap K L (QuadField.scalar (blockProduct s v b.val j)) := by
  rw [decodedT,assembleT_apply,← radix₁₆]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [power_at _ k.isLt,plane_digit same b j k,Reduction.Projection.scalar,
    QuadField.model_embed,QuadField.scalar_nat,Nat.cast_ofNat,map_ofNat]

theorem partial_digit (same : (pathH a u).main = (pathH a u').main)
    {i : ℕ} (lo : 1024 ≤ i) (hi : i < 1024+16*blocks a) (j : Fin 256) :
    cell u (i*256+j.val) = cell u' (i*256+j.val) := by
  let t : Fin (8*(2*blocks a)) := ⟨i-1024,by omega⟩
  have read := congrFun (congrFun same t) j
  change u.getD (1024*256+t.val*256+j.val) 0 =
    u'.getD (1024*256+t.val*256+j.val) 0 at read
  rw [show 1024*256+t.val*256+j.val = i*256+j.val by dsimp [t];omega] at read
  rw [cell,cell,read]

theorem decoded_partial (same : (pathH a u).main = (pathH a u').main)
    (b : Fin (blocks a)) : decodedE u b.val = decodedE u' b.val := by
  funext j
  unfold decodedE unpack
  dsimp only
  refine congrArg₂ (· + ·) ?_ ?_
  · apply component_agrees
    intro i lo hi
    exact partial_digit same (by omega) (by omega) j
  · apply congrArg (model QuadField.u * ·)
    apply component_agrees
    intro i lo hi
    exact partial_digit same (by omega) (by omega) j

end Cryptix.CertiAkita.Direct.Tail.Rows

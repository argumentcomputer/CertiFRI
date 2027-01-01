import CryptixProofs.CertiAkita.DirectTailScalarRadix

/-!
# The high radix planes are identically zero
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F K L model)
open TraceLine (Claim Selector)

open QuadField (p scalar)
open QuadSuccessor (Columns)
open QuadSuccessor.Radix16 (planes outer)
open DigitCheck (shape)
open Product.Fold (carrierCells carrierFold signedAction)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (iota)
open QuadProduct (lift)

private theorem plane_select {n m : ℕ} (small : n ≤ m) (x y : Array F)
    (same : ∀ i, x.getD i 0 = y.getD i 0) (j : Fin (8*(16*n))) (k : Fin 256) :
    planes x m (j.castLE (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 16 small))) k =
    planes y n j k := by
  simp only [planes,Fin.val_castLE,same]

private theorem beyond (n i k : ℕ) (after : 8*(16*n) ≤ i) :
    n*1024 ≤ i/32*256+k := by omega

private theorem plane_empty {n m : ℕ} (x : Array F) (zero : ∀ i, n*1024 ≤ i → x.getD i 0 = 0)
    (j : Fin (8*(16*m))) (after : 8*(16*n) ≤ j.val) (k : Fin 256) :
    planes x m j k = 0 := by
  unfold planes
  rw [zero _ (beyond _ _ _ after)]
  exact radix_zero ⟨j.val%32,Nat.mod_lt _ (by decide)⟩

theorem plane_room (a : Profile) :
    8*(16*blocks a) ≤ 8*(16*ExtractRegistry.blocks (shape .second a)) :=
  Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 16 (registry_room a))

theorem plane_at (a : Profile) (s v : Array F) (size : v.size = Second.active a)
    (j : Fin (8*(16*blocks a))) (k : Fin 256) :
    planes (ExtractRegistry.images (shape .second a) s v)
      (ExtractRegistry.blocks (shape .second a)) (j.castLE (plane_room a)) k =
    planes (liveImages a s v) (blocks a) j k :=
  plane_select (registry_room a) _ _ (images_get a s v size) j k

theorem plane_zero (a : Profile) (s v : Array F) (size : v.size = Second.active a)
    (j : Fin (8*(16*ExtractRegistry.blocks (shape .second a)))) (after : 8*(16*blocks a) ≤ j.val)
    (k : Fin 256) :
    planes (ExtractRegistry.images (shape .second a) s v)
      (ExtractRegistry.blocks (shape .second a)) j k = 0 :=
  plane_empty (n:=blocks a) _ (fun _ => image_zero a s v size) j after k

end Cryptix.CertiAkita.Direct.Tail

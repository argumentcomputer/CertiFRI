import CryptixProofs.CertiAkita.DirectSignedImageGrid

/-!
# Physical predecessor images in both reductions

The first fold reads eight radix-65536 digits per quarter from the
affinely recoded nibble panel. The second reads 32 radix-16 digits
per quarter directly from the stored array. Every read is inside
the main prefix of its own layout, before the binary suffix.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F L)
open Reduction.Projection (powers scalar)
open DigitCheck (Shape shape)

def decodedT₁ (a : Profile) (u : Array F) : Fin a.width → Fin 1024 → L :=
  fun b => assembleT 8 (112*a.width) (powers (scalar 65536) 8) b.val
    (fun r t => signed u (r*256+t.val))

def decodedT₂ (a : Profile) (u : Array F) : Fin (Second.blocks a) → Fin 1024 → L :=
  fun b => assembleT 32 (5*1024*4+64*Second.blocks a) (powers (scalar 16) 32) b.val
    (fun r t => cell u (r*256+t.val))

theorem imagePrefix₁ (a : Profile) (b : Fin a.width) (j : Fin 1024) {r : ℕ}
    (hr : r < 112*a.width+4*8*b.val+8*(imageSlice j).val+8) :
    r*256+(imageWithin j).val < (shape .first a).rows := by
  rw [(DigitCheck.first_shape a).2.2.2.1]
  omega

theorem imagePrefix₂ (a : Profile) (b : Fin (Second.blocks a)) (j : Fin 1024) {r : ℕ}
    (hr : r < 5*1024*4+64*Second.blocks a+4*32*b.val+32*(imageSlice j).val+32) :
    r*256+(imageWithin j).val < 4*(shape .second a).rows := by
  have count : 4*(shape .second a).rows = 5*1024*1024 + 32*1536*Second.blocks a := by
    cases a <;> decide +kernel
  rw [count]
  omega

theorem decodedT₁_exact (a : Profile) (u : Array F) (b : Fin a.width) :
    assembleT 8 (112*a.width) (powers (scalar 65536) 8) b.val
      (compactPanel (shape .first a) a u) = decodedT₁ a u b := by
  funext j
  rw [decodedT₁,assembleT_apply,assembleT_apply]
  apply component_agrees
  intro r _ h
  have bound := imagePrefix₁ a b j h
  have fit := (shape .first a).fits.1
  exact compact_at _ a u r (imageWithin j) (DigitCheck.first_shape a).1 (by omega)

theorem decodedT₂_exact (a : Profile) (u : Array F) (b : Fin (Second.blocks a)) :
    assembleT 32 (5*1024*4+64*Second.blocks a) (powers (scalar 16) 32) b.val
      (plainPanel (shape .second a) u) = decodedT₂ a u b := by
  funext j
  rw [decodedT₂,assembleT_apply,assembleT_apply]
  apply component_agrees
  intro r _ h
  have bound := imagePrefix₂ a b j h
  have fit := (shape .second a).fits.2.1
  unfold Shape.active at fit
  exact plain_at _ u r (imageWithin j) (by omega)

end Cryptix.CertiAkita.Direct.Product.Fold

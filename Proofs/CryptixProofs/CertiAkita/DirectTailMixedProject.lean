import CryptixProofs.CertiAkita.DirectTailMixedProbe

/-!
# Which radix contributes at each power

A selector outside the image interval cannot see an image digit.
In particular the scalar and carrier selectors see precisely the
radix-65536 partials. Within the image interval both partial terms
drop out and the response uses only the 32 radix-16 planes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (Grid grid eqTable powers scalar rotate sum scale)
open Product (bank slices sum_model)
open Product.Fold

variable {d e : ℕ} (fit : 4*e ≤ d) (count startT startE : ℕ)
    (direct byBlock baseE baseT : Array E) (ch : ℕ → QuadShell.Challenge)
    (low high : Array E)

theorem projected_outside {i : ℕ} (out : i < 609 ∨ 609+d ≤ i) :
    projected (spike i) fit count startT startE direct byBlock baseE baseT ch low high =
      foldedImage (spike i) fit count 8 startT startE direct byBlock baseE ch low high := by
  unfold projected foldedImage
  dsimp only
  refine Finset.sum_congr rfl fun b _ => ?_
  have off (k : Fin 4) := lifted_out fit (ch b.val) low k out
  simp only [off,zero_mul,Finset.sum_const_zero,sub_zero]

theorem projected_zero {i : ℕ} (out : i < 608) :
    projected (spike i) fit count startT startE direct byBlock baseE baseT ch low high = 0 := by
  rw [projected_outside _ _ _ _ _ _ _ _ _ _ _ (.inl (by omega))]
  exact foldedImage_zero _ _ _ _ _ _ _ _ _ _ _ out

theorem projected_direct :
    projected (spike 608) fit count startT startE direct byBlock baseE baseT ch low high =
      evaluationImage e count 8 startE direct byBlock baseE low high := by
  rw [projected_outside _ _ _ _ _ _ _ _ _ _ _ (.inl (by decide))]
  exact foldedImage_eval ..

theorem projected_image (dim : d ≤ 1024) (i : Fin d) :
    projected (spike (609+i.val)) fit count startT startE direct byBlock baseE baseT ch low high =
      -imageRows fit count 32 startT baseT ch low high i := by
  unfold projected imageRows
  dsimp only
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have skip : spike (609+i.val) 608 = 0 := ite_eq_right (by omega)
  have off := carried_out (i:=609+i.val) (e:=e) (ch b.val) low (.inl (by omega))
  simp only [skip,off,zero_mul,sub_zero,zero_sub,rowWeight,slotSum,sum_model,QuadField.model_mul]

theorem projected_carrier (dim : d ≤ 1024) (i : Fin e) :
    projected (spike (1633+i.val)) fit count startT startE direct byBlock baseE baseT ch low high =
      -carrierRows count 8 startE baseE ch low high i := by
  rw [projected_outside _ _ _ _ _ _ _ _ _ _ _ (.inr (by omega))]
  exact foldedImage_carrier _ dim _ _ _ _ _ _ _ _ _ _ i

end Cryptix.CertiAkita.Direct.Tail.Rows

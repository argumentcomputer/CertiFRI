import CryptixProofs.CertiAkita.DirectFoldImagesSelector

/-!
# Signed-shell right sides of the 1,024 image and 256 carrier equations

The verifier subtracts the two projections. These formulas keep
the right sides positive and put the subtraction in the selector
theorems. All digit weights are taken from the indicated grid.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F L model)
open Reduction (Claims Header)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate pathFold pathMain)

def imageRows {d e : ℕ} (fit : 4*e ≤ d) (count digits startT : ℕ)
    (radix : Array E) (ch : ℕ → QuadShell.Challenge) (low high : Array E) (i : Fin d) :=
  ∑ b : Fin count, ∑ k : Fin 4,
    lifted (spike (609+i.val)) fit (ch b.val) low k *
      slotSum radix high digits (startT+4*digits*b.val+digits*k.val)

def carrierRows {e : ℕ} (count digits startE : ℕ)
    (radix : Array E) (ch : ℕ → QuadShell.Challenge) (low high : Array E) (j : Fin e) :=
  ∑ b : Fin count,
    let k := startE + 2*digits*b.val
    carried (spike (1633+j.val)) e (ch b.val) low *
      (slotSum radix high digits k + model QuadField.u * slotSum radix high digits (k+digits))

theorem foldedImage_image {d e : ℕ} (fit : 4*e ≤ d) (dim : d ≤ 1024)
    (count digits startT startE : ℕ) (direct blocks radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (low high : Array E) (i : Fin d) :
    foldedImage (spike (609+i.val)) fit count digits startT startE direct blocks radix ch low high =
      -imageRows fit count digits startT radix ch low high i := by
  unfold foldedImage imageRows
  dsimp only
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have skip : spike (609+i.val) 608 = 0 := ite_eq_right (by omega)
  have c := carried_out (i:=609+i.val) (e:=e) (ch b.val) low (.inl (by omega))
  simp only [skip,c,zero_mul,sub_zero,zero_sub,rowWeight,slotSum,sum_model,QuadField.model_mul]

theorem foldedImage_carrier {d e : ℕ} (fit : 4*e ≤ d) (dim : d ≤ 1024)
    (count digits startT startE : ℕ) (direct blocks radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (low high : Array E) (j : Fin e) :
    foldedImage (spike (1633+j.val)) fit count digits startT startE direct blocks radix ch low high =
      -carrierRows count digits startE radix ch low high j := by
  unfold foldedImage carrierRows
  dsimp only
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have skip : spike (1633+j.val) 608 = 0 := ite_eq_right (by omega)
  have l (k : Fin 4) := lifted_out (i:=1633+j.val) fit (ch b.val) low k (.inr (by omega))
  simp only [skip,l,zero_mul,Finset.sum_const_zero,sub_zero,zero_sub,neg_mul,
    rowWeight,slotSum,sum_model,QuadField.model_mul,QuadField.model_add]

def imageRows₁ (h : Header) (g : Grid) (i : Fin 1024) :=
  let m := h.x.profile.width
  let rad := powers (Reduction.Projection.scalar 65536) 8
  let lanes := (Array.range m).map (readLane .first (seed h.x h.q h.opening))
  imageRows (by decide : 4*256 ≤ 1024) m 8 (112*m) rad (fun b => lanes[b]!) g.lo g.hi i

def imageRows₂ (h : Second.Header) (g : Grid) (i : Fin 1024) :=
  let b := Second.blocks h.a
  let rad := powers (Reduction.Projection.scalar 16) 32
  imageRows (by decide : 4*256 ≤ 1024) b 32 (5*1024*4+64*b) rad
    (readLane .second (Second.seed h)) g.lo g.hi i

def carrierRows₁ (h : Header) (g : Grid) (j : Fin 256) :=
  let m := h.x.profile.width
  let rad := powers (Reduction.Projection.scalar 65536) 8
  let lanes := (Array.range m).map (readLane .first (seed h.x h.q h.opening))
  carrierRows m 8 (96*m) rad (fun b => lanes[b]!) g.lo g.hi j

def carrierRows₂ (h : Second.Header) (g : Grid) (j : Fin 256) :=
  let b := Second.blocks h.a
  let rad := powers (Reduction.Projection.scalar 16) 32
  carrierRows b 32 (5*1024*4) rad (readLane .second (Second.seed h)) g.lo g.hi j

theorem foldImages₁_image (h : Header) (g : Grid) (i : Fin 1024) :
    foldImages₁ (spike (609+i.val)) h g = -imageRows₁ h g i := by
  unfold foldImages₁ imageRows₁
  exact foldedImage_image _ (le_refl 1024) _ _ _ _ _ _ _ _ _ _ i

theorem foldImages₂_image (h : Second.Header) (g : Grid) (i : Fin 1024) :
    foldImages₂ (spike (609+i.val)) h g = -imageRows₂ h g i := by
  unfold foldImages₂ imageRows₂
  exact foldedImage_image _ (le_refl 1024) _ _ _ _ _ _ _ _ _ _ i

theorem foldImages₁_carrier (h : Header) (g : Grid) (j : Fin 256) :
    foldImages₁ (spike (1633+j.val)) h g = -carrierRows₁ h g j := by
  unfold foldImages₁ carrierRows₁
  exact foldedImage_carrier _ (le_refl 1024) _ _ _ _ _ _ _ _ _ _ j

theorem foldImages₂_carrier (h : Second.Header) (g : Grid) (j : Fin 256) :
    foldImages₂ (spike (1633+j.val)) h g = -carrierRows₂ h g j := by
  unfold foldImages₂ carrierRows₂
  exact foldedImage_carrier _ (le_refl 1024) _ _ _ _ _ _ _ _ _ _ j

end Cryptix.CertiAkita.Direct.Product.Fold

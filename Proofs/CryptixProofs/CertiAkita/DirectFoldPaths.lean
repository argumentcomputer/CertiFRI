import CryptixProofs.CertiAkita.DirectFoldImagesMatrix
import CryptixProofs.CertiAkita.DirectFoldDigits
import CryptixProofs.CertiAkita.DirectFoldBinaryCells

/-!
# The main matrix in both compression paths

The two intervals have different starting rows and different
widths. Each reads the same prefix of the setup. This calculation
covers only the two image paths below exponent 608.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims)
open Reduction.Projection (scalar ones)
open DigitCheck (Shape shape)
open QuadSuccessor.Radix16.Fusion (PathIndex pathOrder)

def assembled₁ (h : Header) (s u : Array F) (k : ℕ) :=
  against (shape .first h.x.profile) u (fun xs =>
    model (nibble xs) * outerImages₁ (spike k) h s (grid (xs.drop 2))) +
    model (scalar 2184) * outerImages₁ (spike k) h s (ones h.x.profile)

def assembled₂ (h : Second.Header) (s u : Array F) (k : ℕ) :=
  against (shape .second h.a) u (fun xs => outerImages₂ (spike k) h s (grid xs))

def sourceAction (a : Profile) (s u : Array F) (start count : ℕ) (i : Fin 256) :=
  pathAction s start count i (compactPanel (shape .first a) a u)

def childAction (a : Profile) (s u : Array F) (start count : ℕ) (i : Fin 256) :=
  pathAction s start count i (plainPanel (shape .second a) u)

theorem main₁ (h : Header) (s u : Array F) (i : Fin 256) :
    assembled₁ h s u i.val = sourceAction h.x.profile s u
      (112*h.x.profile.width) (32*h.x.profile.width) i := by
  simp only [assembled₁,outerImages₁_first,imagePath₁,sourceAction,pathAction_compact]

theorem partialPath₁_eq (h : Header) (s u : Array F) (i : Fin 256) :
    assembled₁ h s u (304+i.val) = sourceAction h.x.profile s u
      (96*h.x.profile.width) (16*h.x.profile.width) i := by
  simp only [assembled₁,outerImages₁_second,partialPath₁,sourceAction,pathAction_compact]

theorem main₂ (h : Second.Header) (s u : Array F) (i : Fin 256) :
    assembled₂ h s u i.val = childAction h.a s u
      (5*1024*4+64*Second.blocks h.a) (128*Second.blocks h.a) i := by
  simp only [assembled₂,outerImages₂_first,imagePath₂,childAction,pathAction_plain]

theorem partialPath₂_eq (h : Second.Header) (s u : Array F) (i : Fin 256) :
    assembled₂ h s u (304+i.val) = childAction h.a s u
      (5*1024*4) (64*Second.blocks h.a) i := by
  simp only [assembled₂,outerImages₂_second,partialPath₂,childAction,pathAction_plain]

theorem assembled₁_zero (h : Header) (s u : Array F)
    {k : ℕ} (gap : 256 ≤ k) (out : k < 304 ∨ 560 ≤ k) : assembled₁ h s u k = 0 := by
  simp only [assembled₁,against,outerImages₁_outside _ _ _ gap out,mul_zero,zero_mul,
    Finset.sum_const_zero,zero_add]

theorem assembled₂_zero (h : Second.Header) (s u : Array F)
    {k : ℕ} (gap : 256 ≤ k) (out : k < 304 ∨ 560 ≤ k) : assembled₂ h s u k = 0 := by
  simp only [assembled₂,against,outerImages₂_outside _ _ _ gap out,zero_mul,Finset.sum_const_zero]

theorem path_read (f : ℕ → L) (offset : ℕ) (select : Fin 256 → L)
    (low : ∀ i, f (offset+i.val) = select i)
    (high : ∀ k, offset+256 ≤ k → k < offset+304 → f k = 0)
    (j : PathIndex) :
    f (offset+(pathOrder j).val) = Sum.elim select (fun _ => 0) j := by
  rcases j with i|i|i
  · exact low i
  · rw [compression_order]
    exact high _ (by omega) (by omega)
  · rw [payload_order]
    exact high _ (by omega) (by omega)

theorem at_first (f : ℕ → L) (action : Fin 256 → L)
    (low : ∀ i, f i.val = action i)
    (gap : ∀ {k}, 256 ≤ k → (k < 304 ∨ 560 ≤ k) → f k = 0)
    (j : PathIndex) : f (pathOrder j).val = Sum.elim action (fun _ => 0) j := by
  simpa only [Nat.zero_add] using path_read f 0 action
    (fun i => by rw [Nat.zero_add];exact low i)
    (fun k a b => gap (by omega) (by omega)) j

theorem at_second (f : ℕ → L) (action : Fin 256 → L)
    (low : ∀ i, f (304+i.val) = action i)
    (gap : ∀ {k}, 256 ≤ k → (k < 304 ∨ 560 ≤ k) → f k = 0)
    (j : PathIndex) : f (304+(pathOrder j).val) = Sum.elim action (fun _ => 0) j :=
  path_read f 304 action low (fun k a _ => gap (by omega) (by omega)) j

end Cryptix.CertiAkita.Direct.Product.Fold

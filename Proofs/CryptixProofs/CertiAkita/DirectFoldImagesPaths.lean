import CryptixProofs.CertiAkita.DirectFoldImagesBlocks

/-!
# Recover each physical B and D image row

The second family has exactly half as many input rows as the
first. Discard the unused upper interval before projecting either
matrix against the corresponding public input. Both paths start
at the same setup coefficient.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F L model)
open Reduction (Claims Header)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate pathFold pathMain)

def pathDot (s : Array F) (start count : ℕ) (g : Grid) (i : Fin 256) :=
  ∑ j : Fin count, model g.hi[start+j.val]! *
    dot (spike i.val) 0 256 s (256*j.val) (fun k => g.lo[k]!)

theorem dot_cancel (s : Array F) (o d start : ℕ) (x : ℕ → E) (i : ℕ) :
    dot (spike (o+i)) o d s start x = dot (spike i) 0 d s start x := by
  simp only [dot,twist,spike,Nat.add_left_cancel_iff,Nat.zero_add]

private theorem truncate {n m : ℕ} (le : n ≤ m) (f : ℕ → L) :
    (∑ i : Fin m, if i.val < n then f i.val else 0) = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then f i else 0),
    Fin.sum_univ_eq_sum_range f,← Finset.sum_filter]
  have sets : (Finset.range m).filter (fun i => i < n) = Finset.range n := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
    omega
  rw [sets]

theorem outerImage_first (s : Array F) (t e m n : ℕ) (g : Grid) (i : Fin 256) :
    outerImage (spike i.val) s 256 t e m n g.lo g.hi = pathDot s t m g i := by
  unfold outerImage pathDot
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dot_spike_out (o:=304) (d:=256) _ _ _ (.inl (by omega)),mul_zero,ite_self,add_zero]

theorem outerImage_second (s : Array F) (t e m n : ℕ) (le : n ≤ m) (g : Grid) (i : Fin 256) :
    outerImage (spike (304+i.val)) s 256 t e m n g.lo g.hi = pathDot s e n g i := by
  let f := fun j => model g.hi[e+j]! * dot (spike i.val) 0 256 s (256*j) (fun k => g.lo[k]!)
  refine Eq.trans ?_ (truncate le f)
  unfold outerImage
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dot_spike_out (o:=0) (d:=256) _ _ _ (.inr (by omega)),mul_zero,zero_add,dot_cancel]

def imagePath₁ (h : Header) (s : Array F) (g : Grid) (i : Fin 256) :=
  pathDot s (112*h.x.profile.width) (32*h.x.profile.width) g i

def partialPath₁ (h : Header) (s : Array F) (g : Grid) (i : Fin 256) :=
  pathDot s (96*h.x.profile.width) (16*h.x.profile.width) g i

def imagePath₂ (h : Second.Header) (s : Array F) (g : Grid) (i : Fin 256) :=
  pathDot s (5*1024*4+64*Second.blocks h.a) (128*Second.blocks h.a) g i

def partialPath₂ (h : Second.Header) (s : Array F) (g : Grid) (i : Fin 256) :=
  pathDot s (5*1024*4) (64*Second.blocks h.a) g i

theorem outerImages₁_first (h : Header) (s : Array F) (g : Grid) (i : Fin 256) :
    outerImages₁ (spike i.val) h s g = imagePath₁ h s g i :=
  outerImage_first s _ _ _ _ g i

theorem outerImages₂_first (h : Second.Header) (s : Array F) (g : Grid) (i : Fin 256) :
    outerImages₂ (spike i.val) h s g = imagePath₂ h s g i :=
  outerImage_first s _ _ _ _ g i

theorem outerImages₁_second (h : Header) (s : Array F) (g : Grid) (i : Fin 256) :
    outerImages₁ (spike (304+i.val)) h s g = partialPath₁ h s g i :=
  outerImage_second s _ _ (32*h.x.profile.width) (16*h.x.profile.width) (by omega) g i

theorem outerImages₂_second (h : Second.Header) (s : Array F) (g : Grid) (i : Fin 256) :
    outerImages₂ (spike (304+i.val)) h s g = partialPath₂ h s g i :=
  outerImage_second s _ _ (128*Second.blocks h.a) (64*Second.blocks h.a) (by omega) g i

theorem outerImages₁_outside (h : Header) (s : Array F) (g : Grid)
    {k : ℕ} (gap : 256 ≤ k) (gap' : k < 304 ∨ 560 ≤ k) :
    outerImages₁ (spike k) h s g = 0 :=
  outerImage_zero s _ _ _ _ _ _ gap gap'

theorem outerImages₂_outside (h : Second.Header) (s : Array F) (g : Grid)
    {k : ℕ} (gap : 256 ≤ k) (gap' : k < 304 ∨ 560 ≤ k) :
    outerImages₂ (spike k) h s g = 0 :=
  outerImage_zero s _ _ _ _ _ _ gap gap'

end Cryptix.CertiAkita.Direct.Product.Fold

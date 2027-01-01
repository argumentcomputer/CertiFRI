import CryptixProofs.CertiAkita.DirectFoldPaths
import CryptixProofs.CertiAkita.DirectFoldBinaryEquations

/-!
# All 608 compression equations per fold

For each of the two paths the 256 main coordinates decode the
first bit matrix, the 32 intermediate coordinates decode the
second, and the 16 output coordinates equal the public payload.
The first path uses the older commitment and the second uses the
partial image commitment from the same header.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims)
open Reduction.Projection (scalar ones)
open DigitCheck (Shape shape)
open QuadSuccessor.Radix16.Fusion (PathIndex pathOrder)

def tail (t : Instance) (u : Array F) (k : ℕ) :=
  binaryAt (spike k) (setup t) (fun j => cell u (4*t.layout.rows+j))

theorem side₁ (h : Header) (c : Claims) (s u : Array F) (k : ℕ) (small : k < 608) :
    side (spike k) (.source h c s) u =
      tail (.source h c s) u k - assembled₁ h s u k := by
  simp only [side,tail,assembled₁,mainPart,bias,Instance.layout,sourceWeight,translation,
    against,compact,response₁_zero _ _ _ _ k (by omega),foldImages₁_zero _ _ small,
    zero_add,zero_sub,mul_neg,neg_mul,Finset.sum_neg_distrib]
  rw [sub_eq_add_neg,neg_add,← add_assoc,add_comm (-_)]
  rfl

theorem side₂ (h : Second.Header) (c : Claims) (s u : Array F) (k : ℕ) (small : k < 608) :
    side (spike k) (.carried h c s) u =
      tail (.carried h c s) u k - assembled₂ h s u k := by
  simp only [side,tail,assembled₂,mainPart,bias,Instance.layout,carriedWeight,against,
    response₂_zero _ _ _ k (by omega),foldImages₂_zero _ _ small,
    zero_add,zero_sub,neg_mul,Finset.sum_neg_distrib,add_zero]
  rw [add_comm,sub_eq_add_neg]
  rfl

theorem read_paths (t : Instance) (u : Array F) (cm op : Image) (f : ℕ → L)
    (source partials : Fin 256 → L)
    (one : ∀ j : PathIndex, expected t (.inl j) = wantPath cm j)
    (two : ∀ j : PathIndex, expected t (.inr (.inl j)) = wantPath op j)
    (rows : ∀ k, k < 608 → side (spike k) t u = tail t u k - f k)
    (low : ∀ i, f i.val = source i) (hi : ∀ i, f (304+i.val) = partials i)
    (gap : ∀ {k}, 256 ≤ k → (k < 304 ∨ 560 ≤ k) → f k = 0)
    (ok : Equations t u) :
    BinaryEquations t.layout u (setup t) 0 65536 cm source ∧
    BinaryEquations t.layout u (setup t) 32768 69632 op partials := by
  constructor
  · apply (binaryCells_iff ..).mp
    intro j
    have h := ok (.inl j)
    have lt := (pathOrder j).isLt
    rw [selectRow,first_order,rows _ (by omega),one,sub_eq_iff_eq_add,tail,binaryAt_first,
      binaryPath_cells,at_first f source low gap] at h
    exact h
  · apply (binaryCells_iff ..).mp
    intro j
    have h := ok (.inr (.inl j))
    have lt := (pathOrder j).isLt
    rw [selectRow,second_order,rows _ (by omega),two,sub_eq_iff_eq_add,tail,binaryAt_second,
      binaryPath_cells,at_second f partials hi gap] at h
    exact h

def SourcePaths (h : Header) (s u : Array F) :=
  let a := h.x.profile
  BinaryEquations (shape .first a) u s 0 65536 h.cm
    (sourceAction a s u (112*a.width) (32*a.width)) ∧
  BinaryEquations (shape .first a) u s 32768 69632 h.opening
    (sourceAction a s u (96*a.width) (16*a.width))

def ChildPaths (h : Second.Header) (s u : Array F) :=
  let a := h.a
  BinaryEquations (shape .second a) u s 0 65536 h.previous.cm
    (childAction a s u (5*1024*4+64*Second.blocks a) (128*Second.blocks a)) ∧
  BinaryEquations (shape .second a) u s 32768 69632 h.opening
    (childAction a s u (5*1024*4) (64*Second.blocks a))

theorem source_paths (h : Header) (c : Claims) (s u : Array F)
    (ok : Equations (.source h c s) u) : SourcePaths h s u :=
  read_paths (.source h c s) u h.cm h.opening (assembled₁ h s u)
    (sourceAction h.x.profile s u (112*h.x.profile.width) (32*h.x.profile.width))
    (sourceAction h.x.profile s u (96*h.x.profile.width) (16*h.x.profile.width))
    (fun _ => rfl) (fun _ => rfl) (side₁ h c s u) (main₁ h s u) (partialPath₁_eq h s u)
    (assembled₁_zero h s u) ok

theorem child_paths (h : Second.Header) (c : Claims) (s u : Array F)
    (ok : Equations (.carried h c s) u) : ChildPaths h s u :=
  read_paths (.carried h c s) u h.previous.cm h.opening (assembled₂ h s u)
    (childAction h.a s u (5*1024*4+64*Second.blocks h.a) (128*Second.blocks h.a))
    (childAction h.a s u (5*1024*4) (64*Second.blocks h.a))
    (fun _ => rfl) (fun _ => rfl) (side₂ h c s u) (main₂ h s u) (partialPath₂_eq h s u)
    (assembled₂_zero h s u) ok

end Cryptix.CertiAkita.Direct.Product.Fold

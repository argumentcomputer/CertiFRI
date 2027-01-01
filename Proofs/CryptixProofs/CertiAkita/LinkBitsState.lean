import Cryptix.CertiAkita.LinkKernel
import CryptixProofs.CertiAkita.BookSumRound

/-!
# Projections of the public weight accumulator

The executable traversal updates three independent accumulators at
each index. These projections preserve the exact iteration order and
the complete histogram state for the separate sign calculation.
-/

namespace Cryptix.CertiAkita.LinkKernel

open Cryptix.CertiFRI.P3 (Digest64 GoldilocksExt5)
open Fp128 (F)

theorem range_fold {T : Type} (n : ℕ) (init : T) (f : ℕ → T → T) :
    forIn (m := Id) [:n] init (fun i x => pure (ForInStep.yield (f i x))) =
      pure ((List.range n).foldl (fun x i => f i x) init) := by
  have len : ([:n] : Std.Legacy.Range).size = n := by
    change (n - 0 + 1 - 1) / 1 = n
    omega
  rw [Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    List.range_eq_range',len]

def countStep (bytes : ByteArray) (v : F) (counts : Array ℕ) (j : ℕ) : Array ℕ :=
  counts.modify (256*j + (bytes[j]?.getD 0).toNat) (· + v.val)

def tally (seed : Digest64) (side : ℕ) (weights : Array F) (counts : Array ℕ) (i : ℕ) :=
  (List.range byteCount).foldl
    (countStep (LinkWire.signBytes seed side i) (weights.getD i 0)) counts

def histogram (seed : Digest64) (side : ℕ) (weights : Array F) (n : ℕ) :=
  (List.range n).foldl (tally seed side weights) (Array.replicate (256*byteCount) 0)

def total (weights : Array F) (n : ℕ) :=
  (List.range n).foldl (fun s i => s + weights.getD i 0) 0

def contribution (table weights : Array F) (axis : Array GoldilocksExt5) (i k : ℕ) : F :=
  let vec := (axis.getD i GoldilocksExt5.zero).toBasis
  weights.getD i 0 * bits table (vec.getD k .zero).toNat

def update (f : ℕ → F) (coeffs : Array F) (k : ℕ) :=
  coeffs.modify k (· + f k)

def addLimbs (table weights : Array F) (axis : Array GoldilocksExt5)
    (coeffs : Array F) (i : ℕ) :=
  (List.range 5).foldl (update (contribution table weights axis i)) coeffs

def coefficients (table weights : Array F) (axis : Array GoldilocksExt5) (n : ℕ) :=
  (List.range n).foldl (addLimbs table weights axis) (Array.replicate 5 0)

private theorem fold_three {A B C : Type} (xs : List ℕ) (f : A → ℕ → A) (g : B → ℕ → B)
    (h : C → ℕ → C) (a : A) (b : B) (c : C) :
    xs.foldl (fun x i => (f x.1 i,g x.2.1 i,h x.2.2 i)) (a,b,c) =
      (xs.foldl f a,xs.foldl g b,xs.foldl h c) := by
  induction xs generalizing a b c with
  | nil => rfl
  | cons i xs ih => exact ih _ _ _

attribute [local irreducible] readSigns bits LinkWire.signBytes

theorem marginal_eq (seed : Digest64) (side : ℕ) (table weights : Array F)
    (axis : Array GoldilocksExt5) :
    marginal seed side table weights axis =
      ⟨coefficients table weights axis axis.size,
       readSigns (histogram seed side weights axis.size) (total weights axis.size)⟩ := by
  simp only [marginal,range_fold,pure_bind,Id.run_pure]
  exact congrArg (fun p : Array ℕ × Array F × F => Partial.mk p.2.1 (readSigns p.1 p.2.2))
    (fold_three (List.range axis.size) (tally seed side weights) (addLimbs table weights axis)
      (fun z i => z + weights.getD i 0) (Array.replicate (256*byteCount) 0)
      (Array.replicate 5 0) 0)

theorem marginal_signs (seed : Digest64) (side : ℕ) (table weights : Array F)
    (axis : Array GoldilocksExt5) :
    (marginal seed side table weights axis).signs =
      readSigns (histogram seed side weights axis.size) (total weights axis.size) := by
  rw [marginal_eq]

end Cryptix.CertiAkita.LinkKernel

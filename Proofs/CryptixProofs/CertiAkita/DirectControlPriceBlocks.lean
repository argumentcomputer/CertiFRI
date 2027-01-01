import CryptixProofs.CertiAkita.DirectControlSerialLaw

/-!
# Physical gate counts at the serial boundary

An addressed gate on the first register is replicated at each
possible value of the second register. A right-hand gate belongs
to one controlled slice for each first basis label. The change
of layout is an explicit permutation at the shared boundary.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Serial

open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Cost bits)
open LinkDigest (Space)
open ExtractMeter (Reg Strategy)
open scoped Classical

private theorem boundary (f g h : ℕ → ℕ) (m n swaps : ℕ)
    (before : ∀ i, i < m → f i = g i)
    (atJoin : f m = g m + swaps + h 0)
    (after : ∀ i, i < n → f (m+i+1) = h (i+1)) :
    (∑ i ∈ Finset.range (m+n+1), f i) =
      (∑ i ∈ Finset.range (m+1), g i) + swaps + ∑ i ∈ Finset.range (n+1), h i := by
  have left : (∑ i ∈ Finset.range m, f i) = ∑ i ∈ Finset.range m, g i :=
    Finset.sum_congr rfl fun i hi => before i (Finset.mem_range.mp hi)
  have right : (∑ i ∈ Finset.range n, f (m+(i+1))) = ∑ i ∈ Finset.range n, h (i+1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Nat.add_assoc,after i (Finset.mem_range.mp hi)]
  rw [Nat.add_assoc m n 1,Finset.sum_range_add,left,
    Finset.sum_range_succ' (fun i => f (m+i)) n,Nat.add_zero,atJoin,right,
    Finset.sum_range_succ g,Finset.sum_range_succ' h]
  omega

variable {U V : Type} [Fintype U] [Fintype V] (A : Strategy U) (B : U → Strategy V) (q : ℕ)

omit [Fintype U] in
theorem begin_length (k : ℕ) :
    (beginBlock (V:=V) A k).length = Fintype.card (Reg V) * (A.block k).length := by
  rw [beginBlock,slices_length,Finset.sum_const,Finset.card_univ,smul_eq_mul]

omit [Fintype V] in
theorem end_length (k : ℕ) :
    (endBlock B k).length = ∑ i : Reg U, ((B i.2.2).block k).length :=
  slices_length _ _

def switchLength := (permutation (switch A B)).length

theorem switch_le :
    switchLength A B ≤ Fintype.card (Reg V) * Fintype.card (Reg U) := by
  refine (permutation_length (switch A B)).trans_eq ?_
  rw [Fintype.card_congr (first (U:=U) (V:=V)),Fintype.card_prod]

theorem before_length {k : ℕ} (lt : k < A.calls) :
    ((serial A B q).block k).length = Fintype.card (Reg V) * (A.block k).length := by
  rw [before_block A B q lt,begin_length]

theorem join_length :
    ((serial A B q).block A.calls).length =
      Fintype.card (Reg V) * (A.block A.calls).length + switchLength A B +
        ∑ i : Reg U, ((B i.2.2).block 0).length := by
  rw [join_block,List.length_append,List.length_append,begin_length,end_length,switchLength]

theorem after_length {k : ℕ} (lt : k < q) :
    ((serial A B q).block (A.calls+k+1)).length =
      ∑ i : Reg U, ((B i.2.2).block (k+1)).length := by
  rw [after_block A B q lt,end_length]

theorem block_total :
    (∑ k ∈ Finset.range (A.calls+q+1), ((serial A B q).block k).length) =
      (∑ k ∈ Finset.range (A.calls+1), Fintype.card (Reg V) * (A.block k).length) +
        switchLength A B +
        ∑ k ∈ Finset.range (q+1), ∑ i : Reg U, ((B i.2.2).block k).length :=
  boundary _ _ _ A.calls q (switchLength A B)
    (fun _ => before_length A B q) (join_length A B q) (fun _ => after_length A B q)

end Cryptix.CertiAkita.Direct.Control.Serial

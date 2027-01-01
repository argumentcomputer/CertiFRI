import CryptixProofs.CertiAkita.LinkHistogramSelect
import CryptixProofs.CertiAkita.LinkCombinedConcrete

/-!
# Refinement of all 704 public signs at one opening point

Each selected subtotal is counted twice and the total weight is
subtracted once. Thus the sign of each contribution agrees with the
challenge bit even when the integer subtotals exceed fp128.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Cryptix.CertiFRI.P3 (Digest64 GoldilocksExt5)
open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_add scalar_nat scalar_sub scalar_zero)

theorem total_eq (weights : Array F) (n : ℕ) :
    scalar (total weights n) = ∑ i ∈ Finset.range n, scalar (weights.getD i 0) := by
  unfold total
  induction n with
  | zero => simp [scalar_zero]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,scalar_add,
      ih,Finset.sum_range_succ]

theorem read_model (seed : Digest64) (side : ℕ) (weights : Array F) (n : ℕ) (k : Fin 704) :
    scalar ((readSigns (histogram seed side weights n) (total weights n)).getD k.val 0) =
      ∑ i : Fin n, scalar (weights.getD i.val 0) *
        LinkSign.sign ((countAt seed side i.val (k.val/8)).testBit (k.val%8)) := by
  rw [readSigns_eq]
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left k.isLt,Option.getD_some]
  simp only [← Array.getD_eq_getD_getElem?]
  rw [positive_sum _ _ _ _ k,scalar_sub,scalar_nat,total_eq,Nat.cast_add,Nat.cast_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : ((weights.getD i.val 0).val : K) = scalar (weights.getD i.val 0) := by
    rw [← scalar_nat]
    exact congrArg scalar (Fin.ext (Nat.mod_eq_of_lt (weights.getD i.val 0).isLt))
  simp only [positive,LinkSign.sign]
  split <;> simp only [eq,Nat.cast_zero] <;> ring

theorem signs_model {seed : Digest64} {side n : ℕ} {table weights : Array F}
    {axis : Array GoldilocksExt5} {z : Fin n → K} {draws : Fin 704 → Fin n → Bool}
    (dim : axis.size = n) (limit : n ≤ 2^32) (dir : side < 2)
    (e : ∀ i : Fin n, scalar (weights.getD i.val 0) = z i)
    (matchBits : ∀ k i, LinkWire.sign? seed side i.val k.val = some (draws k i)) :
    Signs (marginal seed side table weights axis) z draws := by
  unfold Signs
  rw [marginal_signs,dim]
  refine ⟨by rw [readSigns_eq,Array.size_ofFn],fun k => ?_⟩
  rw [read_model,LinkCombined.signAxis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have valid : side < 2 ∧ i.val < 2^32 := ⟨dir,i.isLt.trans_le limit⟩
  have bound : k.val/8 < (LinkWire.signBytes seed side i.val).size := by
    rw [LinkWire.signBytes_size seed valid]; omega
  have eq := Option.some.inj ((LinkWire.sign_at seed valid k.isLt).symm.trans (matchBits k i))
  rw [countAt,octet,getElem?_pos (LinkWire.signBytes seed side i.val) (k.val/8) bound]
  simp only [Option.getD_some,eq,e]

end Cryptix.CertiAkita.LinkKernel

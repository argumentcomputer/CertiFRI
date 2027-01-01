import CryptixProofs.CertiAkita.LinkLiftAxis

/-!
# The original LSB-first AIR point in the split table

The low index is the remainder modulo the first axis length. The high
index is the quotient. Both extractions retain the bit order used by
the executable equality tables.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkAxis

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Cryptix.CertiWHIR.Exec.Hop4AirSound (eqPointBitWeight eqBitModel)
open LinkWire (Transcript)

private theorem weight_range (p : Array GoldilocksExt5) (x : ℕ) :
    eqPointBitWeight p x = ∏ i ∈ Finset.range p.size,
      eqBitModel ((p.getD i GoldilocksExt5.zero).toModel) (x.testBit i) := by
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Array.getElem_eq_getD (h := i.isLt)]
  rfl

private theorem offset (p : Array GoldilocksExt5) (start stop i : ℕ)
    (hi : i < min stop p.size - start) :
    (p.extract start stop).getD i GoldilocksExt5.zero =
      p.getD (start+i) GoldilocksExt5.zero := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_extract,ite_eq_left hi]

theorem split_weight (p : Array GoldilocksExt5) (k : ℕ) (hk : k ≤ p.size) (x : ℕ) :
    eqPointBitWeight p x =
      eqPointBitWeight (p.extract 0 k) (x % 2^k) *
      eqPointBitWeight (p.extract k p.size) (x / 2^k) := by
  have parts (f : ℕ → Fp5Model) :
      (∏ i ∈ Finset.range p.size, f i) =
        (∏ i ∈ Finset.range k, f i) *
        (∏ i ∈ Finset.range (p.size-k), f (k+i)) := by
    rw [← Finset.prod_range_add,Nat.add_sub_of_le hk]
  rw [weight_range,weight_range,weight_range,parts,Array.size_extract,Array.size_extract,
    Nat.min_eq_left hk,Nat.min_self,Nat.sub_zero]
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    rw [offset _ _ _ _ (by omega),Nat.zero_add,Nat.testBit_mod_two_pow,
      decide_eq_true lt,Bool.true_and]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    rw [offset _ _ _ _ (by omega),Nat.testBit_div_two_pow,Nat.add_comm i k]

variable {t : Transcript} {o : OuterAirTransparentResult}

theorem Domain.rows (h : Domain t o) :
    span t o * 2^(t.nv/2) = 2^o.zWhir.size := by
  rw [span,← Nat.pow_add,Nat.sub_add_cancel h.dimensions.1]

abbrev HiIndex (t : Transcript) (o : OuterAirTransparentResult) := Fin (span t o)
abbrev Row (o : OuterAirTransparentResult) := Fin (2^o.zWhir.size)

def rowEquiv (h : Domain t o) : HiIndex t o × Index t ≃ Row o :=
  finProdFinEquiv.trans (finCongr h.rows)

theorem row_index (h : Domain t o) (u : HiIndex t o) (i : Index t) :
    (rowEquiv h (u,i)).val = i.val + 2^(t.nv/2) * u.val := rfl

theorem row_weight (h : Domain t o) (u : HiIndex t o) (i : Index t) :
    eqPointBitWeight o.zWhir (rowEquiv h (u,i)).val =
      low t o i * eqPointBitWeight (o.zWhir.extract (t.nv/2) o.zWhir.size) u.val := by
  rw [split_weight _ _ h.dimensions.1,row_index,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt i.isLt,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  rfl

def columnSlot (h : Domain t o) (c : Fin 20) (u : HiIndex t o) : Index t :=
  Fin.castLE h.dimensions.2.1 (finProdFinEquiv (c,u))

theorem column_index (h : Domain t o) (c : Fin 20) (u : HiIndex t o) :
    (columnSlot h c u).val = c.val * span t o + u.val := by
  change u.val + span t o * c.val = _
  rw [Nat.mul_comm,Nat.add_comm]

theorem column_weight (h : Domain t o) (c : Fin 20) (u : HiIndex t o) :
    high t o (columnSlot h c u) =
      eqPointBitWeight (o.zWhir.extract (t.nv/2) o.zWhir.size) u.val * mixer t ^ c.val := by
  have idx : columnSlot h c u = ⟨c.val * span t o + u.val,h.index_bound c u⟩ :=
    Fin.ext (column_index h c u)
  rw [idx,high_live h]

end Cryptix.CertiAkita.LinkAxis

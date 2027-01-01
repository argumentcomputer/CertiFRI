import CryptixProofs.CertiAkita.QuadWeightGather
import CryptixProofs.CertiAkita.QuadWeightTables

/-!
# The 704 sign marginals over the extension

A sign byte increments exactly one bucket for each axis entry.
This proof reads that byte through the same total accessor used by
the executable. No size or distribution assumption on the channel
is required. Selecting the set-bit buckets twice and subtracting
the total produces the signed sum.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadWeight

open Cryptix.CertiFRI.P3 (Digest64)
open QuadField (E L model model_zero model_add model_sub)
open QuadWire (Channel)
open QuadKernel (selected)

variable (H : Channel) (seed : Digest64) (side : ℕ) (ws : Array E) (n : ℕ)

theorem octet_lt (i j : ℕ) : octet H seed side i j < 256 := UInt8.toNat_lt _

theorem bucket (k : Fin 704) (b : Fin 256) :
    model ((histogram H seed side ws n).getD (256*(k.val/8)+b.val) 0) =
      ∑ i : Fin n, if octet H seed side i.val (k.val/8) = b.val then
        model (ws.getD i.val 0) else 0 := by
  have live : 256*(k.val/8)+b.val < 256*88 := by omega
  rw [histogram,(gather_spec (256*88) n 88 _ _).2 _ live]
  refine Finset.sum_congr rfl fun i _ => ?_
  let pos : Fin 88 := ⟨k.val/8,by omega⟩
  rw [Finset.sum_eq_single_of_mem pos (Finset.mem_univ _)]
  · simp only [pos,Nat.add_right_inj]
  · intro j _ other
    have byte := octet_lt H seed side i.val j.val
    have ne : 256*j.val + octet H seed side i.val j.val ≠ 256*(k.val/8)+b.val := by
      intro same
      exact other (Fin.ext (by dsimp only [pos]; omega))
    exact ite_eq_right ne

private theorem selected_sum (counts : Array E) (k : ℕ) :
    model (selected counts k) =
      ∑ b : Fin 256, if b.val.testBit (k%8) then
        model (counts.getD (256*(k/8)+b.val) 0) else 0 := by
  rw [selected]
  refine (fold_sum 256 _ (fun b => if b.testBit (k%8) then
    model (counts.getD (256*(k/8)+b) 0) else 0) 0 ?_).trans (by rw [model_zero,zero_add])
  intro acc i _
  split
  · exact model_add ..
  · rw [add_zero]

theorem selected_model (k : Fin 704) :
    model (selected (histogram H seed side ws n) k.val) =
      ∑ i : Fin n, if flag H seed side i.val k then model (ws.getD i.val 0) else 0 := by
  rw [selected_sum]
  calc
    _ = ∑ b : Fin 256, ∑ i : Fin n, if b.val.testBit (k.val%8) then
          if octet H seed side i.val (k.val/8) = b.val then model (ws.getD i.val 0) else 0
        else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [bucket H seed side ws n k b]
      split <;> simp_all only [Finset.sum_const_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      let byte : Fin 256 := ⟨octet H seed side i.val (k.val/8),octet_lt ..⟩
      rw [Finset.sum_eq_single_of_mem byte (Finset.mem_univ _)]
      · simp only [byte,ite_true,octet,flag]
        rfl
      · intro b _ ne
        have diff : octet H seed side i.val (k.val/8) ≠ b.val :=
          fun e => ne (Fin.ext e.symm)
        simp only [ite_eq_right diff,ite_self]

theorem total_model :
    model (total ws n) = ∑ i : Fin n, model (ws.getD i.val 0) := by
  rw [total]
  exact (fold_sum n (fun x i => x + ws.getD i 0) (fun i => model (ws.getD i 0)) 0
    (fun _ _ _ => model_add ..)).trans
    (by rw [model_zero,zero_add])

theorem read_sign (k : Fin 704) :
    model ((readSigns (histogram H seed side ws n) (total ws n)).getD k.val 0) =
      ∑ i : Fin n, model (ws.getD i.val 0) * sign (flag H seed side i.val k) := by
  have live : k.val < LinkWire.reportCount := k.isLt
  simp only [readSigns,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left live,Option.getD_some]
  simp only [← Array.getD_eq_getD_getElem?]
  rw [model_sub,model_add,selected_model H seed side ws n k,total_model,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold sign
  split <;> ring

end Cryptix.CertiAkita.QuadWeight

import CryptixProofs.CertiAkita.MeterMatrixFormat

/-!
# Measured packet words

Each measured slot has a presence bit and eight little-endian data
bits. The first absent slot terminates the packet. Arbitrary trailing
bits are allowed. Every byte string within capacity has a canonical
preimage, including the empty string at capacity zero.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Compile

open scoped Classical

def octet (f : Fin 8 → Bool) : UInt8 :=
  UInt8.ofBitVec ((BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn)

theorem octet_bit (f : Fin 8 → Bool) (j : Fin 8) :
    (octet f).toBitVec.getLsbD j.val = f j := by
  rw [octet,UInt8.toBitVec_ofBitVec,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem _ _ (j.isLt.trans_eq List.length_ofFn.symm),List.getElem_ofFn]

variable (cap : ℕ) (w : Word (cap*9))

def row (i : Fin cap) (j : Fin 9) : Bool := w (finProdFinEquiv (i,j))

def gap (n : ℕ) : Prop := ∀ h : n < cap, row cap w ⟨n,h⟩ 0 = false

theorem gap_exists : ∃ n, gap cap w n := ⟨cap,fun h => False.elim (lt_irrefl _ h)⟩

def extent : ℕ := Nat.find (gap_exists cap w)

theorem extent_le : extent cap w ≤ cap :=
  Nat.find_min' (gap_exists cap w) (fun h => False.elim (lt_irrefl _ h))

theorem live (i : Fin cap) :
    i.val < extent cap w ↔ i.val ≤ extent cap w ∧ row cap w i 0 = true := by
  constructor
  · intro hi
    refine ⟨hi.le,?_⟩
    by_contra no
    exact Nat.find_min (gap_exists cap w) hi fun _ => Bool.eq_false_iff.mpr no
  · rintro ⟨le,yes⟩
    refine lt_of_le_of_ne le fun eq => ?_
    have stop : gap cap w i.val := eq.symm ▸ Nat.find_spec (gap_exists cap w)
    exact Bool.noConfusion (yes.symm.trans (stop i.isLt))

def packet : ByteArray :=
  ⟨Array.ofFn fun i : Fin (extent cap w) =>
    octet fun j => row cap w ⟨i.val,i.isLt.trans_le (extent_le cap w)⟩ j.succ⟩

theorem packet_size : (packet cap w).size = extent cap w := Array.size_ofFn ..

theorem packet_bit (i : Fin cap) (j : Fin 9) :
    Packet.bit (packet cap w) (i,j) = (decide (i.val < extent cap w) && row cap w i j) := by
  unfold Packet.bit
  dsimp only
  by_cases h : i.val < extent cap w
  · have hi : i.val < (packet cap w).size := h.trans_eq (packet_size cap w).symm
    rw [dite_eq_left hi,decide_eq_true h,Bool.true_and]
    cases j using Fin.cases with
    | zero => exact ((live cap w i).mp h).2.symm
    | succ j =>
      rw [ite_eq_right (by simp),ByteArray.getElem_eq_getElem_data]
      simp only [packet,Array.getElem_ofFn,Fin.val_succ,Nat.add_sub_cancel,octet_bit]
  · have hi : ¬i.val < (packet cap w).size := by rwa [packet_size]
    rw [dite_eq_right hi,decide_eq_false h,Bool.false_and]

theorem row_slots (b : ByteArray) (i : Fin cap) (j : Fin 9) :
    row cap (Matrix.slots cap b) i j = Packet.bit b (i,j) := by
  simp only [row,Matrix.slots,Function.comp_apply,Equiv.symm_apply_apply]

theorem extent_slots {b : ByteArray} (fits : b.size ≤ cap) :
    extent cap (Matrix.slots cap b) = b.size := by
  apply (Nat.find_eq_iff _).mpr
  constructor
  · intro _
    rw [row_slots]
    simp [Packet.bit]
  · intro n hn stop
    have eq := stop (hn.trans_le fits)
    rw [row_slots] at eq
    simp [Packet.bit,hn] at eq

theorem packet_slots {b : ByteArray} (fits : b.size ≤ cap) :
    packet cap (Matrix.slots cap b) = b := by
  apply ByteArray.ext_getElem ((packet_size ..).trans (extent_slots cap fits))
  intro i hi hj
  apply UInt8.toBitVec_injective
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  have h := packet_bit cap (Matrix.slots cap b) ⟨i,hj.trans_le fits⟩ (Fin.succ ⟨j,bound⟩)
  rw [extent_slots cap fits,row_slots] at h
  simpa only [Packet.bit,hi,hj,decide_true,Bool.true_and,↓reduceDIte,
    Fin.val_succ,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] using h

theorem packet_empty (v : Word (0*9)) : packet 0 v = ByteArray.empty := by
  have h := (packet_size 0 v).trans (Nat.eq_zero_of_le_zero (extent_le 0 v))
  exact ByteArray.ext_getElem h fun i hi _ => False.elim (by omega)

end Cryptix.CertiAkita.Meter.Compile

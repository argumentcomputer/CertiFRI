import CryptixProofs.CertiAkita.MeterBits

/-!
# Splitting packet wires at a fixed byte offset

The two subviews reuse the original memory locations. No instruction is
needed to copy the slices. The equivalence requires a full left part
and permits a shorter right part with its own trailing zeros.
-/

namespace Cryptix.CertiAkita.Meter.Compile

variable {n l r : ℕ} (out : Packet.Wires n (l+r))

def left : Packet.Wires n l :=
  ((Fin.castAddEmb r).prodMap (Function.Embedding.refl _)).trans out

def right : Packet.Wires n r :=
  ((Fin.natAddEmb l).prodMap (Function.Embedding.refl _)).trans out

theorem left_bit {a : ByteArray} (b : ByteArray) (size : a.size = l)
    (i : Fin l) (j : Fin 9) :
    Packet.bit (a ++ b) (Fin.castAdd r i,j) = Packet.bit a (i,j) := by
  have h : i.val < a.size := i.isLt.trans_eq size.symm
  have h' : i.val < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [Packet.bit,Fin.val_castAdd,dite_eq_left h',dite_eq_left h,
    ByteArray.getElem_append_left h]

theorem right_bit {a : ByteArray} (b : ByteArray) (size : a.size = l)
    (i : Fin r) (j : Fin 9) :
    Packet.bit (a ++ b) (Fin.natAdd l i,j) = Packet.bit b (i,j) := by
  subst l
  by_cases h : i.val < b.size
  · have h' : a.size + i.val < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [Packet.bit,Fin.val_natAdd,dite_eq_left h',dite_eq_left h,
      ByteArray.getElem_append_right (Nat.le_add_right a.size i.val),Nat.add_sub_cancel_left]
  · have h' : ¬a.size + i.val < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [Packet.bit,Fin.val_natAdd,dite_eq_right h',dite_eq_right h]

theorem split_iff (s : Word n) {a : ByteArray} (size : a.size = l) (b : ByteArray) :
    Packet.Emits out s (a ++ b) ↔
      Packet.Emits (left out) s a ∧ Packet.Emits (right out) s b := by
  constructor
  · rintro ⟨fit,read⟩
    rw [ByteArray.size_append] at fit
    refine ⟨⟨size.le,?_⟩,⟨by omega,?_⟩⟩
    · rintro ⟨i,j⟩
      exact (read (Fin.castAdd r i,j)).trans (left_bit b size i j)
    · rintro ⟨i,j⟩
      exact (read (Fin.natAdd l i,j)).trans (right_bit b size i j)
  · rintro ⟨⟨_,lo⟩,⟨fit,hi⟩⟩
    refine ⟨by rw [ByteArray.size_append];omega,?_⟩
    rintro ⟨i,j⟩
    cases i using Fin.addCases with
    | left i => exact (lo (i,j)).trans (left_bit b size i j).symm
    | right i => exact (hi (i,j)).trans (right_bit b size i j).symm

end Cryptix.CertiAkita.Meter.Compile

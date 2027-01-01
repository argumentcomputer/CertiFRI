import Cryptix.CertiAkita.BookSparseFilter

/-!
# Little-endian bit locations

The 129-bit units and 131-bit selective candidates cross byte
boundaries. Every candidate bit is taken from the corresponding
global bit of the message, with the low bit of each byte first.
-/

namespace Cryptix.CertiAkita.BookSparse

open Fp128

def bitAt (bs : ByteArray) (j : Nat) : Bool :=
  (bs[j/8]?.getD 0).toNat.testBit (j%8)

theorem word_bit (bs : ByteArray) (start n j : Nat) (hj : j < 8*n) :
    (Sparse.word bs start n).testBit j = bitAt bs (8*start+j) := by
  induction n generalizing start j with
  | zero => omega
  | succ n ih =>
    have byte : (bs[start]?.getD 0).toNat < 2^8 := (bs[start]?.getD 0).toNat_lt
    rw [Sparse.word,Nat.add_comm (bs[start]?.getD 0).toNat,
      show (256 : Nat) = 2^8 by decide,Nat.testBit_two_pow_mul_add _ byte]
    split
    · next h =>
      rw [bitAt,show (8*start+j)/8 = start by omega,show (8*start+j)%8 = j by omega]
    · next h =>
      rw [ih (start+1) (j-8) (by omega),show 8*(start+1)+(j-8) = 8*start+j by omega]

theorem slot28_bit (bs : ByteArray) (i j : Nat) (hj : j < 128) :
    (slot28 bs i).testBit j = bitAt bs (128*i+j) := by
  rw [slot28,word_bit bs (16*i) 16 j hj,show 8*(16*i) = 128*i by omega]

theorem slot30_bit (bs : ByteArray) (i j : Nat) (hj : j < 129) :
    (slot30 bs i).val.testBit j = bitAt bs (129*i+j) := by
  simp only [slot30,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,
    Nat.shiftRight_eq_div_pow,Nat.testBit_div_two_pow]
  rw [word_bit bs (129*i/8) 17 (j+129*i%8) (by omega),
    show 8*(129*i/8)+(j+129*i%8) = 129*i+j by omega]

theorem slot131_bit (bs : ByteArray) (i j : Nat) (hj : j < 131) :
    (slot131 bs i).testBit j = bitAt bs (131*i+j) := by
  simp only [slot131,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,
    Nat.shiftRight_eq_div_pow,Nat.testBit_div_two_pow]
  rw [word_bit bs (131*i/8) ((131*i%8+138)/8) (j+131*i%8) (by omega),
    show 8*(131*i/8)+(j+131*i%8) = 131*i+j by omega]

theorem tape_ext {xs ys : ByteArray} (sz : xs.size = ys.size)
    (h : ∀ j, j < 8*xs.size → bitAt xs j = bitAt ys j) : xs = ys := by
  apply ByteArray.ext
  apply Array.ext sz
  intro i hi hj
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 8
  · have hx : i < xs.size := hi
    have hy : i < ys.size := hj
    have e := h (8*i+b) (by omega)
    rw [bitAt,bitAt,show (8*i+b)/8 = i by omega,show (8*i+b)%8 = b by omega] at e
    simpa [hx,hy,ByteArray.getElem_eq_getElem_data] using e
  · have hiBit (x : UInt8) : x.toNat.testBit b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show x.toNat < 2^8 from x.toNat_lt)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hiBit,hiBit]

end Cryptix.CertiAkita.BookSparse

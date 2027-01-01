import CryptixProofs.CertiAkita.LinkCoinSignsBits

/-!
# Sign bit agreement with the linked wire reader

The packed 88-byte request reads a whole block and the first 24
bytes of the second. The wire reads low bits first within each byte.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (toDigest)
open Fp128 (le)

private theorem data_byte (a : ByteArray) (i : ℕ) : a[i]? = a.data[i]? := rfl

private theorem joined_byte (a b : ByteArray) (ha : a.size = 64) (hb : b.size = 64)
    (i : ℕ) (hi : i < 88) :
    (a ++ b.extract 0 24)[i]? = if i < 64 then a[i]? else b[i-64]? := by
  have x : a.data.size = 64 := ha
  have y : b.data.size = 64 := hb
  simp only [data_byte,ByteArray.data_append,ByteArray.data_extract,
    Array.getElem?_append,Array.getElem?_extract,x,y,Nat.zero_add,
    ite_eq_left (show i-64 < min 24 64 - 0 by omega)]

attribute [local irreducible] Digest64.toBytes WideAir.hashParts

def signBuffer (d : Fin 2 → Digest64) :=
  (d 0).toBytes ++ (d 1).toBytes.extract 0 24

theorem selected_bit (d : Fin 2 → Digest64) (k : Fin 704) :
    unpackBits (d (block k)) (within k) =
      ((signBuffer d)[k.val/8]?.getD 0).toNat.testBit (k.val%8) := by
  rw [signBuffer,joined_byte _ _ (d 0).toBytes_size (d 1).toBytes_size (k.val/8) (by omega)]
  by_cases lo : k.val/8 < 64
  · have b : block k = 0 := Fin.ext (by change k.val/512 = 0; omega)
    simp only [b,unpackBits,within,ite_eq_left lo,Nat.mod_eq_of_lt lo]
  · have b : block k = 1 := Fin.ext (by change k.val/512 = 1; omega)
    have off : k.val/8%64 = k.val/8-64 := by omega
    simp only [b,unpackBits,within,ite_eq_right lo,off]

private theorem buffer_eq (d : Fin 2 → Digest64) (f : ℕ → P3.Digest64)
    (blocks : ∀ j, d j = toDigest (f j.val)) :
    (f 0).toBytes ++ (f 1).toBytes.extract 0 24 = signBuffer d := by
  have digest (j : Fin 2) : (d j).toBytes = (f j.val).toBytes :=
    (congrArg Digest64.toBytes (blocks j)).trans
      (Cryptix.CertiBlake2b.P3Bridge.toBytes_ofP3Digest _)
  have first : (d 0).toBytes = (f 0).toBytes := digest 0
  have second : (d 1).toBytes = (f 1).toBytes := digest 1
  rw [signBuffer,first,second]

attribute [local irreducible] LinkWire.sign? LinkWire.signBytes signBuffer

private theorem read_sign (seed : P3.Digest64) (s i : ℕ) (k : Fin 704)
    (good : s < 2 ∧ i < 2^32) :
    ((LinkWire.signBytes seed s i)[k.val/8]?.getD 0).toNat.testBit (k.val%8) =
      (LinkWire.sign? seed s i k.val).getD false := by
  have live : k.val/8 < (LinkWire.signBytes seed s i).size := by
    rw [LinkWire.signBytes_size seed good]
    omega
  simp only [LinkWire.sign_at seed good k.isLt,
    getElem?_pos (LinkWire.signBytes seed s i) (k.val/8) live,Option.getD_some]

theorem signAt_hash (seed : P3.Digest64) (v : SignRow) (side : Bool)
    (i : Fin 65536) (k : Fin 704)
    (blocks : ∀ j : Fin 2, v (signIndex side i j) =
      toDigest (WideAir.hashParts "IX.Akita.LSign01"
        [seed.toBytes,le 1 side.toNat,le 4 i.val,le 4 j.val])) :
    signAt v side i k = (LinkWire.sign? seed side.toNat i.val k.val).getD false := by
  have good : side.toNat < 2 ∧ i.val < 2^32 := ⟨Bool.toNat_lt side,by omega⟩
  let d := fun j => v (signIndex side i j)
  have bytes : LinkWire.signBytes seed side.toNat i.val = signBuffer d := by
    rw [LinkWire.signBytes,ite_eq_left good]
    exact buffer_eq d (fun j => WideAir.hashParts "IX.Akita.LSign01"
      [seed.toBytes,le 1 side.toNat,le 4 i.val,le 4 j]) blocks
  have h := read_sign seed side.toNat i.val k good
  rw [bytes] at h
  exact (selected_bit d k).trans h

end Cryptix.CertiAkita.LinkCoin

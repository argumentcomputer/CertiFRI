import Cryptix.CertiBlake2b

/-!
# Decoding a BLAKE2b-512 column challenge

Keep every bit of the digest until the checker decides which slots to
use and whether each is in the field.
-/

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiBlake2b

abbrev Word := Fin (2^128)
abbrev Words := Word × Word × Word × Word

/-- The first limb in the digest is the low limb. -/
def packWord (lo hi : UInt64) : Word :=
  ⟨lo.toNat + 2^64 * hi.toNat, by
    have hl : lo.toNat < 2^64 := lo.toNat_lt
    have hh : hi.toNat < 2^64 := hi.toNat_lt
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_right hl _)
    rw [Nat.add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left (2^64) hh⟩

/-- Split a 512-bit digest into four exact 128-bit slots. -/
def unpack (d : Digest64) : Words :=
  (packWord d.w0 d.w1, packWord d.w2 d.w3, packWord d.w4 d.w5, packWord d.w6 d.w7)

end Cryptix.CertiAkita.Qrom

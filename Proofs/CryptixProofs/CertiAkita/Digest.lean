import Cryptix.CertiAkita.ColumnWords
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Akita's 512-bit random-oracle answer register

The four 128-bit slots are consecutive pairs of little-endian words
of the executable BLAKE2b digest. Every bit string has one decoding,
before any field checks or rejection.
-/

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiBlake2b

private def limb : UInt64 ≃ Fin (2^64) :=
  ⟨UInt64.toFin, UInt64.ofFin, UInt64.ofFin_toFin, UInt64.toFin_ofFin⟩

private def pair : UInt64 × UInt64 ≃ Word :=
  (Equiv.prodComm _ _).trans ((Equiv.prodCongr limb limb).trans finProdFinEquiv)

private abbrev Pair := UInt64 × UInt64

private def pairs : Digest64 ≃ Pair × Pair × Pair × Pair where
  toFun d := ((d.w0, d.w1), (d.w2, d.w3), (d.w4, d.w5), (d.w6, d.w7))
  invFun
    | ((a,b), (c,d), (e,f), (g,h)) => ⟨a,b,c,d,e,f,g,h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A bijection including the inverse used for counting oracle answers. -/
def words : Digest64 ≃ Words :=
  pairs.trans (Equiv.prodCongr pair (Equiv.prodCongr pair (Equiv.prodCongr pair pair)))

theorem words_apply (d : Digest64) : words d = unpack d := rfl

noncomputable instance : Fintype Digest64 := Fintype.ofEquiv Words words.symm

theorem digest_card : Fintype.card Digest64 = 2^512 := by
  rw [Fintype.card_congr words]
  simp only [Words, Word, Fintype.card_prod, Fintype.card_fin]
  rw [← pow_add, ← pow_add, ← pow_add]

private def xorWords (u v : Digest64) : Digest64 :=
  ⟨u.w0 ^^^ v.w0, u.w1 ^^^ v.w1, u.w2 ^^^ v.w2, u.w3 ^^^ v.w3,
   u.w4 ^^^ v.w4, u.w5 ^^^ v.w5, u.w6 ^^^ v.w6, u.w7 ^^^ v.w7⟩

private theorem xorWords_involutive (u : Digest64) : Function.Involutive (xorWords u) := by
  intro v
  simp only [xorWords, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

/-- Reversible answer update on all eight 64-bit digest words. -/
def xor (u : Digest64) : Equiv.Perm Digest64 := (xorWords_involutive u).toPerm

theorem xor_blank (u : Digest64) : xor u Digest64.zero = u := by
  change xorWords u Digest64.zero = u
  simp only [xorWords, Digest64.zero, UInt64.xor_zero]

end Cryptix.CertiAkita.Qrom

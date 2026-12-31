import Cryptix.CertiAkita.PairedPublicBytes
import Cryptix.CertiAkita.PairedPublicCert

/-!
# Byte comparison for the checked APQ2 client

The certificate is closed and checked by the kernel. The executable
recomputes the shared setup pin and compares the canonical statement
prefix. Its result agrees with the full parser for every byte array.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes

open PublicFixture

def verify (bs : ByteArray) : Bool :=
  if bs.size ≥ 100000 then false else
    Example.pin?.any fun s => Public.verifyBytes expected s context bs

attribute [local irreducible] Example.pin? Public.verifyFor Public.parse?

theorem verify_eq (bs : ByteArray) : verify bs = checked bs := by
  apply Bool.eq_iff_iff.mpr
  rw [verify]
  split
  · next h => rw [oversize bs h]
  · simp only [Option.any_eq_true,Public.verifyBytes_eq,checked_pin]

theorem allowed (bs : ByteArray) (ok : verify bs = true) :
    bs.size < 100000 ∧ ∃ s, Example.pin? = some s ∧
      Public.verifyFor expected s context bs = true := by
  rw [verify_eq] at ok
  have small : bs.size < 100000 := by
    by_cases h : 100000 ≤ bs.size
    · rw [oversize _ h] at ok; cases ok
    · exact Nat.lt_of_not_ge h
  exact ⟨small,(checked_pin bs).mp ok⟩

end Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes

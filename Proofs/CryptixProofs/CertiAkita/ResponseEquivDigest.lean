import Cryptix.CertiBlake2b.P3Bridge
import Cryptix.CertiFRI.P3.V7Transcript
import CryptixProofs.CertiAkita.Digest
import CryptixProofs.CertiAkita.ResponseEquiv
import CryptixProofs.CertiFRI.P3.DigestCard

/-!
# The same 512-bit XOR query in Akita and CertiFRI

The equivalence retains every little-endian word and the exact byte
representation. Each side uses its existing finite digest instance.
-/

namespace Cryptix.CertiAkita.Qrom.ResponseEquiv

open Cryptix.CertiFRI Cryptix.CertiBlake2b.P3Bridge

def digest : CertiBlake2b.Digest64 ≃ P3.Digest64 where
  toFun := toP3Digest
  invFun := ofP3Digest
  left_inv := ofP3Digest_toP3Digest
  right_inv := toP3Digest_ofP3Digest

theorem digest_bytes (u : CertiBlake2b.Digest64) : (digest u).toBytes = u.toBytes :=
  toBytes_toP3Digest u

theorem digest_zero : digest CertiBlake2b.Digest64.zero = P3.V7.V7Challenger.zeroDigest := rfl

def p3Xor : P3.Digest64 → Equiv.Perm P3.Digest64 := operation digest Qrom.xor

theorem p3_apply (u v : P3.Digest64) :
    p3Xor u v = ⟨u.w0 ^^^ v.w0, u.w1 ^^^ v.w1, u.w2 ^^^ v.w2, u.w3 ^^^ v.w3,
      u.w4 ^^^ v.w4, u.w5 ^^^ v.w5, u.w6 ^^^ v.w6, u.w7 ^^^ v.w7⟩ := rfl

theorem p3_blank (u : P3.Digest64) : p3Xor u (digest CertiBlake2b.Digest64.zero) = u :=
  operation_blank digest Qrom.xor CertiBlake2b.Digest64.zero Qrom.xor_blank u

theorem v7_blank (u : P3.Digest64) : p3Xor u P3.V7.V7Challenger.zeroDigest = u :=
  p3_blank u

/-- Every event on the measured work register and the CertiFRI
digest table transfers at exactly the original number of calls. -/
theorem digest_eq {X W : Type} [Fintype X] [DecidableEq X] [Fintype W]
    (A : Prover X CertiBlake2b.Digest64 W) (Q : ℕ) (P : W → (X → P3.Digest64) → Prop) :
    probability A Qrom.xor Q (fun w H => P w (toP3Digest ∘ H)) =
      probability (simulator digest A) p3Xor Q P :=
  probability_eq digest A Qrom.xor Q P

end Cryptix.CertiAkita.Qrom.ResponseEquiv

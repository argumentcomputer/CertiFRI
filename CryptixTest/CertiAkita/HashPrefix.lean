import Cryptix.CertiAkita.HashPrefix

/-! # BLAKE2b-512 prefix reuse at block boundaries -/

namespace CryptixTest.CertiAkita.HashPrefix

open Cryptix.CertiBlake2b Cryptix.CertiAkita.HashPrefix

private def personal := "Ix-Akita-Q2-GK02".toUTF8

private def ramp (n : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => (13*i.val + 17).toUInt8⟩

private def nonce := pushWord32 .empty 0x12345678

-- Independent Python hashlib.blake2b vector with a two-block prefix.
#guard (resume (prepare personal (ramp 256)) nonce).toHex ==
  "f50eddae2ede8e79dfdaa1e1ebe39a10bb10e605f303e544ef57292f890822d5" ++
  "12aa11f71569f00747ec325f6155d8535ec94ebe6a7b2ccd8342d1502692ef4a"

private def checkPrefix (n : Nat) : Bool :=
  let pre := ramp n
  let p := prepare personal pre
  p.tail.size == n % 128 && p.lo.toNat == 128 * (n / 128) && p.hi == 0 &&
    [nonce, pushWord32 .empty 0, pushWord32 .empty 0xffffffff, nonce ++ ramp 129,
     ramp 1, ramp 127, ramp 128, ramp 129, ramp 256].all fun rest =>
      resume p rest == hashWithPersonal personal (pre ++ rest)

-- A nonce can land just before, exactly on, or across a block boundary.
#guard [0, 1, 123, 124, 125, 127, 128, 129, 251, 252, 253, 255, 256, 257, 511, 1024].all checkPrefix

end CryptixTest.CertiAkita.HashPrefix

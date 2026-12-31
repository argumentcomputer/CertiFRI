import Cryptix.CertiAkita.OuterGoldilocks

/-!
# Goldilocks multiplication fixtures and rejection tests

Include both endpoints of the biased carry, the canonicality boundary,
and a malformed limb that recomposes correctly modulo fp128.
-/

namespace CryptixTest.CertiAkita.OuterGoldilocks

open Cryptix.CertiAkita.OuterGoldilocks Cryptix.CertiFRI.P3

private def row (x y : Nat) := witness (Goldilocks.ofNat x) (Goldilocks.ofNat y)

private def cases : List Nat :=
  [0, 1, 2, chunk-1, chunk, radix-1, radix, radix+1, 0x1234567812345678, p-2, p-1]

#guard cases.all fun x => cases.all fun y =>
  let r := row x y
  r.check && r.x.value == x && r.y.value == y &&
    r.remainder.value == x * y % p && r.quotient.value == x * y / p

private def largest := row (p-1) (p-1)
private def crossed := row radix radix

#guard largest.x.overflow == 1
#guard largest.quotient.value == p-2 && largest.remainder.value == 1
#guard crossed.quotient.value == 1 && crossed.remainder.value == radix-1
#guard crossed.carry.value == 0
#guard (row (radix-1) (radix-1)).carry.value == radix-1
#guard !(Word.ofNat p).check
#guard !({ crossed with carry := Limb.ofNat 1 }).check
#guard !({ crossed with quotient := Word.ofNat 0 }).check
#guard !({ crossed with remainder := Word.ofNat 0 }).check
#guard !({ largest with x := { largest.x with overflow := 0 } }).check
#guard !({ crossed with y := { crossed.y with overflow := 2 } }).check
#guard !({ crossed with x := { crossed.x with next := Limb.ofNat 1 } }).check

-- Preserve the integer product by subtracting one quotient and adding
-- p to the remainder. The canonicality gates must still reject it.
private def noncanonical : Row :=
  { largest with quotient := Word.ofNat (p-3), remainder := Word.ofNat (p+1) }

#guard noncanonical.low == 0 && noncanonical.high == 0
#guard !noncanonical.check

-- These 16-bit cells recompose to one in fp128. Both are out of range.
private def forged : Row :=
  { crossed with x := { crossed.x with hi := ⟨fp (chunk+1), -1⟩ } }

#guard forged.gates.all (· == 0)
#guard !forged.check

end CryptixTest.CertiAkita.OuterGoldilocks

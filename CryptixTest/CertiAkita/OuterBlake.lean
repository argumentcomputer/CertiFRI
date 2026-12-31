import Cryptix.CertiAkita.OuterBlake

/-!
# BLAKE2b G row checks

Compare against the executable mix and independent 64-bit integer
vectors. Test both sides of the intermediate wiring and the final bits.
-/

namespace CryptixTest.CertiAkita.OuterBlake

open Cryptix.CertiAkita.OuterBlake

private def agrees (a b c d x y : UInt64) : Bool :=
  let row := witness a b c d x y
  row.check a b c d x y && row.result == Cryptix.CertiBlake2b.mix a b c d x y

private def max : UInt64 := 0xffffffffffffffff
private def a : UInt64 := 0x0123456789abcdef
private def b : UInt64 := 0xfedcba9876543210
private def c : UInt64 := 0x1122334455667788
private def d : UInt64 := 0x8877665544332211
private def x : UInt64 := 0xaaaaaaaaaaaaaaaa
private def y : UInt64 := 0x5555555555555555

private def sample := witness a b c d x y

#guard agrees 0 0 0 0 0 0
#guard agrees max max max max max max
#guard agrees max 1 0 0 0 0
#guard agrees 0 0 0 0 0 1
#guard agrees a b c d x y
#guard sample.first.result ==
  (0xaaaaaaaaaaaaaaa9, 0x107697016701640e, 0xffbbbbfc78444487, 0xee9988b822ddccff)
#guard sample.result ==
  (0x107697016701640c, 0x71b25bd5e1f9dcdb, 0xa8afbaeb97fd8a63, 0xa8f3feef1fb945dc)
#guard (witness 0 0 0 0 0 1).result == (1, 0x2000000000000, 0x1000000000000, 0x1000000000000)

-- The three possible carry values occur at the indicated boundaries.
#guard (addition 0 0 0).lo == 0 && (addition 0 0 0).hi == 0
#guard (addition max 1 0).lo == 1 && (addition max 1 0).hi == 0
#guard (addition max max max).lo == 0 && (addition max max max).hi == 1

private def flip (w : Word) (j : Nat) : Word := fun i => if i.val = j then 1 - w i else w i

#guard !sample.check a b c d y x
#guard !({ sample with first := { sample.first with d := flip sample.first.d 32 } }).check a b c d x y
#guard !({ sample with second := { sample.second with b := flip sample.second.b 63 } }).check a b c d x y

private def badCarry := { sample.first.a with hi := 1 - sample.first.a.hi }
#guard !({ sample with first := { sample.first with a := badCarry } }).check a b c d x y

-- The packed value is still zero. Booleanity must reject these cells.
private def nonbits : Word := fun i => if i.val = 0 then 2 else if i.val = 1 then -1 else 0
#guard pack nonbits == 0
#guard !((Addition.mk nonbits 0 0).gates (word 0) (word 0) (word 0)).all (· == 0)

end CryptixTest.CertiAkita.OuterBlake

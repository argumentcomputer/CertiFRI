import Cryptix.CertiAkita.AirDisclosure

/-!
# Little-endian public table fixtures

Exercise the first column boundary, both bytes of the final cell,
rejection of invalid frame sizes and the checked encoding boundary.
-/

namespace CryptixTest.CertiAkita.AirDisclosure

open Cryptix.CertiAkita.OuterAir.Disclosure
open Cryptix.CertiAkita.Fp128

private def t : Grid := Vector.ofFn fun i =>
  match i.val with
  | 0 => 0x1234
  | 511 => 0xffff
  | 512 => 0x0100
  | 16383 => 0xabcd
  | j => Fin.ofNat q j

private def b := encode t

#guard b.size == 32768
#guard b[0]! == 0x34 && b[1]! == 0x12
#guard b[1022]! == 0xff && b[1023]! == 0xff
#guard b[1024]! == 0 && b[1025]! == 1
#guard b[32766]! == 0xcd && b[32767]! == 0xab
#guard encode? t == some b && decode? b == some t
#guard (encode? (t.set 16383 65536)).isNone
#guard (decode? .empty).isNone
#guard (decode? (b.extract 0 32767)).isNone && (decode? (b.push 0)).isNone
#guard decode? (b.set! 32767 0xff) == some (t.set 16383 0xffcd)
#guard decode? (b.set! 0 0x88) == some (t.set 0 0x1288)

end CryptixTest.CertiAkita.AirDisclosure

import Cryptix.CertiAkita.Shallow

/-! Independent hashlib vectors at the largest 64-bit slot index. -/

namespace CryptixTest.CertiAkita.Shallow

open Cryptix.CertiAkita.Shallow Cryptix.CertiAkita.Fp128.UnitShell

private def a := Plan.one .d256 .d256
private def b := Plan.two .d512 .d256 .d1024
private def x : Key a := (⟨1, by decide⟩, ⟨2^64-1, by decide⟩, .zero)
private def y : Key b := (⟨1, by decide⟩, ⟨2^64-1, by decide⟩, .zero)

#guard (blake a x).toHex ==
  "b9bfd062ac12c57cb083c73e8d92164761c735a6c993aef55f2dfffb14a9f47e8d5a7d65730d2a9d0295aabd636e6e5faef8437173883f205593e7b121afe723"
#guard (blake b y).toHex ==
  "47ac3177b524786eea2102da9d17870db8d7eaed221fde518ceadc59ccef6f04ec61a0249544b6eddf020c35e10363cdb449ad5adbba2026b5ce90e74c2b9775"
#guard (challenge a x).toArray != (challenge b y).toArray
#guard profile a x == .d256 && profile b y == .d256
#guard profile b (⟨2,by decide⟩,0,.zero) == .d1024
#guard a.depth == 1 && b.depth == 2
#guard (input a x).size == 128 && personal.size == 16
#guard outerSubtotal 20 == 29680 && outerSubtotal 23 == 36336

end CryptixTest.CertiAkita.Shallow

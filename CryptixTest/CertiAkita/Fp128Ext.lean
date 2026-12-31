import Cryptix.CertiAkita.Fp128Ext

/-!
# Executable fp128² arithmetic checks

The full-width vectors use independent integer arithmetic modulo
`2^128 - 0x6a23801f` and the basis `u² = 7`.
-/

namespace CryptixTest.CertiAkita.Fp128Ext

open Cryptix.CertiAkita.Fp128

private def x : Ext :=
  ⟨0x23456789abcdef00000111128c4e2ac2, 0xfedcba9876543210123456789abcdef0⟩

private def y : Ext :=
  ⟨0xffffffffffffffffffffffff95dc7fe0, 0xccd12341234567801234567d8a44be52⟩

#guard Ext.u * Ext.u == Ext.embed 7
#guard x * Ext.u == ⟨7 * x.im, x.re⟩
#guard y.re + 1 == 0
#guard (x + y) - y == x
#guard x + (-x) == 0
#guard x * y == ⟨0xe2fc9d8f33c5bf5df728fca196ce4b12, 0x053714fd7d2670c1f70fba9ae32a7fde⟩
#guard x.norm == 0x42549b824164f7259ea10c4fcd8b49ea
#guard x * x.conj == Ext.embed x.norm
#guard x.inv? == some ⟨0xd90343b9f19086a1f4b2be1d39e21807, 0x6f1154a448115f99bd9674bc61262d17⟩
#guard x * x⁻¹ == 1
#guard x / y == ⟨0x64f0bf9ad67de04d32ea31c0ee8c3355, 0x3d8a5709c7e096c24be53f6ff770b04a⟩
#guard (0 : Ext).inv?.isNone
#guard (0 : Ext)⁻¹ == 0
#guard x / 0 == 0

end CryptixTest.CertiAkita.Fp128Ext

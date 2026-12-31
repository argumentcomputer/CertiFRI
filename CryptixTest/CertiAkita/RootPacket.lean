import Cryptix.CertiAkita.RootPacket

/-!
# Experimental AKR1 packet checks

Use the two-block reference shape with nine pairs per response vector.
The slot and coordinate determine distinct values in the byte-order
fixtures. The empty-width case exercises the codec alone.
-/

namespace CryptixTest.CertiAkita.RootPacket

open Cryptix.CertiAkita Cryptix.CertiAkita.RootPacket

private def p : Params 131071 :=
  ⟨fun i => if i = 0 then 1 else if i = 2 then 5 else 0, 1, 9, 17, 1⟩

private def emptyWidth : Params 131071 := { p with n := 0 }

-- The original opening codec uses just the nonce budget.
private def oracle : Oracle 131071 Unit where
  start _ _ _ _ := (fun _ => 0, ())
  bindImages _ _ := ((0,[],[]), ())
  range _ _ := (0, ())
  combine _ _ := ((0,0), ())
  fused _ _ := (0, ())
  finish _ _ _ _ := fun _ => 0
  valid _ := true
  tries := 1

private def opening (a : Params 131071) : Opening 131071 :=
  ⟨0, ⟨0, List.replicate (2^a.tail) 0, List.replicate (a.tail+2) ⟨0,0⟩, 0,
    List.replicate (a.tail+2) ⟨0,0,0⟩, 0, ⟨List.replicate (2^a.tail) 0, 0, 0⟩⟩⟩

private def responses (a : Params 131071) (k : Nat) (i : Fin k) (j : Fin a.width) :
    R 131071 :=
  ⟨Fin.ofNat 131071 (i.val*256+j.val), Fin.ofNat 131071 (131070-j.val)⟩

private def roundTrip (a : Params 131071) (k : Nat) : Option Nat := do
  let base ← Wire.encodeOpening a oracle (opening a)
  let bs ← encode? a 1 k (opening a, responses a k)
  guard (bs.extract 0 4 == ByteArray.mk #[0x41,0x4b,0x52,0x31])
  guard (bs.size == 4 + base.size + k*a.width*6)
  guard (bs.extract 4 (4+base.size) == base)
  guard (Cryptix.CertiAkita.RootPacket.prefix a 1 bs == base)
  guard (Wire.decodeOpening a oracle base == some (opening a))
  let packet ← decode? a 1 k bs
  guard (packet.1 == opening a)
  guard ((List.finRange k).all fun i => (List.finRange a.width).all fun j =>
    packet.2 i j == responses a k i j)
  guard (encode? a 1 k packet == some bs)
  return bs.size

#guard p.count == 2 && p.width == 18 && Wire.openingSize p oracle == 3247
#guard [0,1,2,273].map (roundTrip p) == [some 3251, some 3359, some 3467, some 32735]
#guard emptyWidth.width == 0 &&
  [0,1,273].map (roundTrip emptyWidth) == List.replicate 3 (some 917)

private def ordering : Bool := Id.run do
  let some bs := encode? p 1 273 (opening p, responses p 273) | return false
  let start := 4 + Wire.openingSize p oracle
  -- First adjacent coordinates, next slot's first pair, final slot's last element.
  return bs.extract start (start+12) == ByteArray.mk #[0,0,0,254,255,1, 1,0,0,253,255,1] &&
    bs.extract (start+108) (start+120) == ByteArray.mk #[0,1,0,254,255,1, 1,1,0,253,255,1] &&
    bs.extract (bs.size-6) bs.size == ByteArray.mk #[17,16,1,237,255,1]

#guard ordering

private def rejects : Bool := Id.run do
  let some bs := encode? p 1 2 (opening p, responses p 2) | return false
  let start := 4 + Wire.openingSize p oracle
  let bad := fun x => (decode? p 1 2 x).isNone
  -- Changing FE FF 01 to FF FF 01 replaces q−1 with the noncanonical q.
  return bad (bs.set! 0 0x42) && bad (bs.set! 3 0x30) && bad (bs.set! 4 1) &&
    bad (bs.extract 4 bs.size) && bad (bs.extract 0 (bs.size-1)) &&
    bad (bs.extract 0 (bs.size-108)) && bad (bs.push 0) && bad (bs.push 255) &&
    bad (bs.set! (start+3) 255) &&
    (decode? p 1 1 bs).isNone && (decode? p 1 3 bs).isNone &&
    (Wire.decodeOpening p oracle bs).isNone && (TerminalPacket.decode? p 1 (2*p.n) bs).isNone &&
    (encode? p 1 2 (⟨1,(opening p).proof⟩, responses p 2)).isNone

#guard rejects

end CryptixTest.CertiAkita.RootPacket

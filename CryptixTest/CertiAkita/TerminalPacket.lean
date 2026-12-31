import Cryptix.CertiAkita.TerminalPacket

/-!
# Canonical terminal packet tests

The zero opening has the cap-one reference dimensions. Extra pairs are
numbered so that reordering or truncation is visible. The permissive
check in the rejection tests isolates the parser from the algebra.
-/

namespace CryptixTest.CertiAkita.TerminalPacket

open Cryptix.CertiAkita Cryptix.CertiAkita.TerminalPacket

private def zeros {q : Nat} [NeZero q] (p : Params q) : Opening q :=
  ⟨0, ⟨0, List.replicate (2^p.tail) 0, List.replicate (p.tail+2) ⟨0,0⟩, 0,
    List.replicate (p.tail+2) ⟨0,0,0⟩, 0, ⟨List.replicate (2^p.tail) 0, 0, 0⟩⟩⟩

private def p : Params 131071 :=
  ⟨fun i => if i = 0 then 1 else if i = 2 then 5 else 0, 1, 9, 17, 1⟩

-- Only the nonce budget is read by the base codec.
private def oracle : Oracle 131071 Unit where
  start _ _ _ _ := (fun _ => 0, ())
  bindImages _ _ := ((0,[],[]), ())
  range _ _ := (0, ())
  combine _ _ := ((0,0), ())
  fused _ _ := (0, ())
  finish _ _ _ _ := fun _ => 0
  valid _ := true
  tries := 1

private def response {k : Nat} (i : Fin k) : TerminalExtract.Response 131071 :=
  (⟨Fin.ofNat 131071 i.val, Fin.ofNat 131071 (i.val+1)⟩, ⟨65536,131070⟩)

private def roundTripSize (k : Nat) : Option Nat := do
  let bs ← encode? p 1 k (zeros p, response)
  let a ← decode? p 1 k bs
  guard (a.1 == zeros p && (List.finRange k).all fun i => a.2 i == response i)
  guard (encode? p 1 k a == some bs)
  return bs.size

#guard [0,1,12,128,256,259,264,1024].map roundTripSize ==
  [some 3247, some 3259, some 3391, some 4783, some 6319, some 6355, some 6415, some 15535]

private def framing : Bool := Id.run do
  let some base := Wire.encodeOpening p oracle (zeros p) | return false
  let some bs := encode? p 1 264 (zeros p, response) | return false
  let n := base.size
  return n == Wire.openingSize p oracle && n == 3247 && Wire.scalarWidth 131071 == 3 &&
    encode? p 1 0 (zeros p, Fin.elim0) == some base &&
    bs.size == n + 264*12 && bs.size == 6415 &&
    bs.extract 0 n == base &&
    Wire.decodeOpening p oracle (bs.extract 0 n) == some (zeros p) &&
    (Wire.decodeOpening p oracle bs).isNone &&
    bs.extract n (n+12) == ByteArray.mk #[0,0,0, 1,0,0, 0,0,1, 254,255,1] &&
    bs.extract (bs.size-12) bs.size == ByteArray.mk #[7,1,0, 8,1,0, 0,0,1, 254,255,1]

#guard framing

-- q = 0x01ffff is one past the largest canonical three-byte scalar.
private def writeModulus (bs : ByteArray) (i : Nat) : ByteArray :=
  ((bs.set! i 255).set! (i+1) 255).set! (i+2) 1

private def rejects : Bool := Id.run do
  let some bs := encode? p 1 264 (zeros p, response) | return false
  let n := Wire.openingSize p oracle
  let reject := fun bad => !(verifyBytes p 1 264 (fun _ => true) bad)
  let wrong := { (zeros p).proof with range := [] }
  return verifyBytes p 1 264 (fun _ => true) bs &&
    (decode? p 1 263 bs).isNone && (decode? p 1 265 bs).isNone &&
    reject (bs.extract 0 n) && reject (bs.extract 0 (bs.size-12)) &&
    reject (bs.extract 0 (bs.size-1)) && reject (bs.push 0) && reject (bs.push 255) &&
    reject (bs.set! 0 1) && reject (writeModulus bs 1) &&
    reject (writeModulus bs n) && reject (writeModulus bs (bs.size-3)) &&
    (encode? p 0 264 (zeros p, response)).isNone &&
    (encode? p 1 264 (⟨1,(zeros p).proof⟩, response)).isNone &&
    (encode? p 1 264 (⟨0,wrong⟩, response)).isNone

#guard rejects

-- Check the transition to a two-byte field independently of the reference dimensions.
private def twoByte : Bool := Id.run do
  let p' : Params 257 := ⟨fun _ => 0, 1, 5, 9, 1⟩
  let zs : Fin 2 → TerminalExtract.Response 257 := fun i =>
    if i.val = 0 then (⟨1,256⟩, ⟨4,5⟩) else (⟨0,255⟩, ⟨8,256⟩)
  let some bs := encode? p' 1 2 (zeros p', zs) | return false
  let some (a, decoded) := decode? p' 1 2 bs | return false
  let n := prefixSize p' 1
  return a == zeros p' && decoded 0 == zs 0 && decoded 1 == zs 1 &&
    bs.extract n bs.size == ByteArray.mk #[1,0,0,1,4,0,5,0, 0,0,255,0,8,0,0,1] &&
    (decode? p' 1 2 ((bs.set! n 1).set! (n+1) 1)).isNone

#guard twoByte

end CryptixTest.CertiAkita.TerminalPacket

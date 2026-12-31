import Cryptix.CertiAkita.OuterV2Table

/-!
# Final public-table checks for the indexed GKR verifier

Two deterministic oracle fixtures select opposite Boolean corners.
Zero sum-check coefficients encode a zero claim at the first corner
and a linear polynomial with value one at the second. Neither fixture
requires a nonce search.
-/

namespace CryptixTest.CertiAkita.OuterV2Table

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterLogUp
open Cryptix.CertiAkita.OuterGkr
open Cryptix.CertiBlake2b (Digest64)

private def ctx : Context := ⟨.zero,Ext.embed 12,Ext.u,[]⟩
private def left : V2.Oracle := fun _ => .zero
private def right : V2.Oracle := fun _ => { Digest64.zero with w0 := 1 }

private def two : V2.Packet .two :=
  ⟨.empty, .two emptyLeaf emptyLeaf, V2.zeroNonce, V2.zeroNonce, V2.zeroNonce, rfl⟩

private def four (n : Nat) : V2.Packet .four :=
  ⟨⟨Array.replicate (n * OuterRound.Stage.gkr4.size) 0⟩,
    .four emptyLeaf emptyLeaf emptyLeaf emptyLeaf, V2.zeroNonce, V2.zeroNonce, V2.zeroNonce, rfl⟩

private def proof : Nat → ByteArray
  | 0 => Ext.encode 1
  | 1 => Ext.encode 1 ++ two.encode
  | d+2 => proof d ++ (four d).encode

private def groups (bits : Nat) : Array (List Entry) := Array.replicate (2^bits) []

private def accepts (H : V2.Oracle) (x : Ext) (n : Nat) : Bool := Id.run do
  let b := proof n
  let some out := V2.replayWith H ctx n b | return false
  return out.point == List.replicate n x && out.node == emptyLeaf &&
    V2.verifyTableWith H ctx n (groups n) b

#guard (List.range 7).all fun n => accepts left 0 n && accepts right 1 n

-- Both the numerator and denominator must agree at the returned point.
private def badNum : List Entry := [⟨1,11,[]⟩]
private def badDen : List Entry := [⟨0,9,[]⟩]

#guard !V2.verifyTableWith left ctx 3 ((groups 3).set! 0 badNum) (proof 3)
#guard !V2.verifyTableWith right ctx 3 ((groups 3).set! 7 badNum) (proof 3)
#guard !V2.verifyTableWith left ctx 3 ((groups 3).set! 0 badDen) (proof 3)
#guard !V2.verifyTableWith right ctx 3 ((groups 3).set! 7 badDen) (proof 3)

-- Neither default padding nor ignoring an excess slot is allowed.
#guard !V2.verifyTableWith left ctx 3 ((groups 3).pop) (proof 3)
#guard !V2.verifyTableWith left ctx 3 ((groups 3).push []) (proof 3)
#guard !V2.verifyTableWith left ctx 258 #[] .empty
#guard !V2.verifyTableWith left ctx 3 (groups 3) ((proof 3).push 0)

-- An out-of-field scalar in an oracle answer or the opening rejects.
private def noncanonical : V2.Oracle :=
  fun _ => { Digest64.zero with w0 := 0xffffffff95dc7fe1, w1 := 0xffffffffffffffff }

#guard !V2.verifyTableWith noncanonical ctx 1 (groups 1) (proof 1)
#guard V2.verifyTable ctx 0 (groups 0) (proof 0)
#guard !V2.verifyTable ctx 0 (groups 0) (Ext.encode 0)
#guard !V2.verifyTable ctx 0 (groups 0) (le 16 q ++ le 16 0)

end CryptixTest.CertiAkita.OuterV2Table

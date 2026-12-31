import Cryptix.CertiAkita.TerminalProver

/-!
# Nonzero end-to-end reference example

Use fixed public coins for a reproducible test. These functions are
test inputs and do not supply the random-oracle security assumption.
-/

namespace CryptixTest.CertiAkita.TerminalVerifier

open Cryptix.CertiAkita Cryptix.CertiAkita.TerminalBatch

private def p : Params 13 :=
  ⟨fun i => if i = 0 then 1 else if i = 2 then 5 else 0, 1, 2, 4, 6⟩

private def r : Point 13 := ⟨2,3,[4]⟩
private def f (i : Nat) : Fin 13 := Fin.ofNat 13 (i+1)

private def o : Oracle 13 Unit where
  start _ _ _ _ := (fun _ => ⟨1,0⟩, ())
  bindImages _ _ := ((5, List.replicate (p.tail+2) 2, [3,4,5,6]), ())
  range _ _ := (7, ())
  combine _ _ := ((8,9), ())
  fused _ _ := (1, ())
  finish _ _ _ _ := fun _ => ⟨1,0⟩
  valid _ := true
  tries := 2

private def G (x : Key p 2 × Fin 264) : Word :=
  let nonce := x.1.1.2.2.2.2.2.2.2.val
  (0,Fin.ofNat _ (x.2.val + 17 * nonce))

private def endToEnd : Bool := Id.run do
  let v := Params.value f r
  let cm := p.commit f
  let some original := Wire.openBytes? p o f r | return false
  let some result := extractBytes? p o cm r v original | return false
  let n := 2^(p.tail+2)
  let data := Vector.ofFn (n := n) fun i => p.witness f r (fun _ => ⟨1,0⟩) i.val
  let witness := fun i : Nat => data[i]?.getD 0
  unless (List.range n).all (fun i => result.2.table i == witness i) do return false
  unless (List.range n).any (fun i => witness i != 0) do return false
  let some packet := augment? p o cm r v 264 G original witness | return false
  let check := verifyPacket p o cm r v 264 G
  let mutate (i : Nat) := packet.set! i ((packet[i]! + 1) % 13)
  return verifySolved p o cm r v original && check packet &&
    TerminalPacket.prefix p o.tries packet == original &&
    packet.size == original.size + 264 * 4 &&
    !(Wire.verifyOpeningBytes p o cm r v packet) &&
    !(verifySolved p o cm r (v+1) original) &&
    !(check (mutate original.size)) && !(check (mutate (packet.size - 1))) &&
    !(check (packet.set! 0 1)) && !(check (packet.push 0)) &&
    !(verifyPacket p o cm r (v+1) 264 G packet) &&
    (augment? p o cm r v 264 G original (fun _ => 0)).isNone

#guard endToEnd

end CryptixTest.CertiAkita.TerminalVerifier

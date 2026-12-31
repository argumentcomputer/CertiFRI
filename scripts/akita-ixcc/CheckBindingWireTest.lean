import CheckBindingWire
import Lean

/-!
# Fixed-C controls for the APQ2 claim wire

Run check-binding-wire.sh with the selected Ix root. These controls
exercise the independent framing and range constraints even when
the bytes would already fail the policy comparison.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimWire

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake Cryptix.CertiBlake2b
open Fp128 (F q)
open ClaimTrace (zero)
open scoped Fin.CommRing

open OuterAir
open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)

private def set64 (b : ByteArray) (i : ℕ) (v : UInt64) :=
  pushWord64 (b.extract 0 (8*i)) v ++ b.extract (8*(i+1)) b.size

private def layoutPass (b : ByteArray) :=
  zero (layout b (bytes 20 b) (fun i => slack (read b i)))

private def acceptsOne (b : ByteArray) : Bool :=
  (decodeClaims b).any fun cs => cs.size == 1 && cs[0]!.size == 18

private def flip (b : ByteArray) (i : ℕ) := b.set! i (b[i]! ^^^ 1)

private def badBit (v : Word) := Function.update v 63 (2 : F)

private def controls (packet : ByteArray) : IO Unit := do
  let some pins := pins? .fixedC | throw (IO.userError "missing fixed-C pin")
  let some allowed := allowed? .fixedC pins | throw (IO.userError "missing fixed-C identity")
  let p : Policy := ⟨.transparent .fixedC,allowed,"APQ2 binding example".toUTF8,
    Example.commitment,fun d => { Example.context with anchor := d }⟩
  let b := p.claimsBytes
  let i : Issue := ⟨.empty,b,.empty,packet⟩
  let w := honest p i
  unless layoutPass b && acceptsOne b && (publicGates p i w.wires).length == 3209 &&
      (constraints p i w).length == 105865 && check p i w do
    throw (IO.userError "honest claim-wire constraints failed")
  if lengthGate 160 (160+q) == 0 || lengthGate 160 159 == 0 then
    throw (IO.userError "wrong physical length passed")
  for malformed in [b.push 0,b.extract 0 159,set64 b 0 0,set64 b 0 2,
      set64 b 1 17,set64 b 1 19] do
    if layoutPass malformed || acceptsOne malformed then
      throw (IO.userError "bad batch length or framing accepted")
  for k in [2:20] do
    let bound := set64 b k (Goldilocks.order-1).toUInt64
    unless layoutPass bound && acceptsOne bound do
      throw (IO.userError s!"canonical upper endpoint rejected at {k}")
    for word in [Goldilocks.order.toUInt64,0xffffffffffffffff] do
      let invalid := set64 b k word
      if layoutPass invalid || acceptsOne invalid then
        throw (IO.userError s!"out-of-range Goldilocks word accepted at {k}")
  -- In the first byte, -1 + 2*1 has the correct packed value.
  -- Reject the decomposition by the Boolean residual itself.
  let fake : Word := fun j => if j.val = 0 then -1 else if j.val = 1 then 1 else 0
  unless byteGate fake 0 1 == 0 && !(zero (bindWord b 0 fake)) do
    throw (IO.userError "non-Boolean encoding control failed")
  let v := w.wires
  for bad in [{v with batch := Function.update v.batch 0 fake},
      {v with gaps := Function.update v.gaps 0 (badBit (v.gaps 0))},
      {v with result := Function.update v.result 7 (badBit (v.result 7))}] do
    if check p i {w with wires := bad} then
      throw (IO.userError "unconstrained input, slack or digest cell")
  if check p {i with claims := flip b 16} w ||
      check p {i with packet := flip packet 67} w ||
      check p {i with packet := packet.extract 0 67} w ||
      check {p with allowed := p.allowed.push 0} i w then
    throw (IO.userError "changed external bytes or lengths accepted")
  -- Different, still canonical words require their own policy.
  let different := set64 b 2 2
  let other := {i with claims := different}
  unless layoutPass different && !(zero (publicGates p other (actual other))) do
    throw (IO.userError "wrong policy row accepted")
  IO.println "Checked 105865 residuals and all 18 Goldilocks boundaries."
  IO.println "Framing, byte-substitution, non-Boolean, slack and digest controls passed."

run_cmd do
  controls (← IO.FS.readBinFile "Tests/Fixtures/Akita/fixed-c-apq2.bin")

end Ix.Cert.Akita.Binding.QromBridge.ClaimWire

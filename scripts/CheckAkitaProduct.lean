import Cryptix.CertiAkita.QuadSuccessorProduct

/-!
# Differential product transcript check

The two evaluation inputs are public outputs of the CPU implementation.
This test checks the codecs, challenges and endpoint arithmetic for those
values. It does not establish that Rust computed the correct weights.
-/

set_option autoImplicit false

open Cryptix.CertiAkita
open QuadSuccessor.Radix16
open Cryptix.CertiBlake2b (Digest64)

private def flipByte (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

def main (args : List String) : IO Unit := do
  let [dir,publicInputs,goal] := args |
    throw (IO.userError "CheckAkitaProduct DIRECTORY TARGET_AND_WEIGHT_LE_HEX CLAIM_DIGEST")
  let read := fun name => IO.FS.readBinFile (System.FilePath.mk dir / name)
  let packet : QuadRoot.Packet := ⟨← read "context.bin",← read "commitment.bin",
    ← read "air.bin",← read "tail.bin"⟩
  let header ← read "range16.bin"
  let sc ← read "range16-sc.bin"
  let proof ← read "fusion16.bin"
  let some h := parse? packet header | throw (IO.userError "invalid header")
  let a := h.profile
  let total := packet.size+header.size+sc.size+proof.size
  unless sc.size == RangeSum.proofSize a && total < 100000 do
    throw (IO.userError "size mismatch")
  let some words := Digest64.ofHex? publicInputs | throw (IO.userError "expected 64 bytes")
  let b := words.toBytes
  let some target := QuadField.read? b 0 | throw (IO.userError "target")
  let some weight := QuadField.read? b 32 | throw (IO.userError "weight")
  let pre := ProductWire.context packet header sc a
  let check := fun raw value => do
    let body ← ProductWire.parse? a raw
    ProductWire.endpoint? pre (fun _ => target) (fun _ _ => value) body
  let some (pt,y) := check proof weight | throw (IO.userError "replay failed")
  let claim := coordinates pt ++ QuadField.encode y
  unless pt.length == QuadSuccessor.Radix16.variables a && (Cryptix.CertiBlake2b.hash claim).toHex == goal do
    throw (IO.userError "wrong product claim")
  IO.println s!"Product endpoint matched given public inputs, total={total} opening variables={pt.length}"
  (← IO.getStdout).flush
  unless (check (proof.push 0) weight).isNone && (check (proof.extract 0 (proof.size-1)) weight).isNone &&
      (check (flipByte proof 0) weight).isNone && (check (flipByte proof 4) weight).isNone &&
      (check (flipByte proof (proof.size-1)) weight).isNone && (check proof (weight+1)).isNone do
    throw (IO.userError "accepted an invalid transcript")
  IO.println "Rejected two length changes, nonce, coefficient, terminal scalar and public weight controls."

import Ix.Cert.Akita.Wide

/-!
# Check a public wide AIR request against pinned Ix keys

The independent input is the serialized aggregation statement. The
test extracts its output digest, reconstructs the entire statement
from the pinned keys, then derives the narrow key and claim before
reading either proof section. There is no v7 body in this check.
-/

set_option autoImplicit false

open Ix.Cert.Akita.Wide
open Cryptix.CertiAkita.WideAir (encode)
open Cryptix.CertiWHIR (blake2bWhirOracle)

private def flipAt (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

def main (args : List String) : IO Unit := do
  let [kind,keyFile,claimsFile,dir] := args |
    throw (IO.userError "CheckWideRoute A|C ROOT_VK ROOT_CLAIMS RESULT_DIR")
  let (m,other) ← match kind with
    | "A" => pure (Machine.fixedA, Machine.fixedC)
    | "C" => pure (Machine.fixedC, Machine.fixedA)
    | _ => throw (IO.userError "unknown program")
  let key ← IO.FS.readBinFile keyFile
  let original ← IO.FS.readBinFile claimsFile
  unless original.size == 160 do throw (IO.userError "expected one 18-word aggregation claim")
  let mut d := ByteArray.empty
  for i in [:8] do
    d := d ++ original.extract (96+8*i) (100+8*i)
  let some rebuilt := original? m key d | throw (IO.userError "invalid public key or claim")
  unless rebuilt == original do throw (IO.userError "aggregation identity does not match original claim")
  let some x := statement? m key d | throw (IO.userError "projection failed")
  IO.println s!"{kind} checked {original.size} original bytes and derived {x.claim.toBytes.size}-byte narrow claim digest"
  let load := fun (name : String) => IO.FS.readBinFile (dir ++ "/" ++ name ++ ".bin")
  let ctx ← load "context"
  let pcs ← load "pcs"
  let air ← load "air"
  unless checkOpeningRequest m key d ctx pcs air do
    throw (IO.userError "the certified request predicate returned false")
  let tic ← IO.monoMsNow
  let some o := requestWith blake2bWhirOracle m key d ctx pcs air |
    throw (IO.userError "wide AIR replay failed")
  let elapsed := (← IO.monoMsNow) - tic
  unless o.pcs.root.toBytes == (← load "root") && encode o.air == (← load "opening") do
    throw (IO.userError "derived openings disagree with Rust")
  let some point := o.pcs.point? | throw (IO.userError "challenge draw exhausted")
  let coords := point.foldl (fun b x => b ++ Cryptix.CertiAkita.Fp128.le 16 x.val) ByteArray.empty
  let expectedPcs := coords ++ o.pcs.session.toBytes ++ Cryptix.CertiAkita.Fp128.le 16 o.pcs.value.val
  unless expectedPcs == (← load "request") do
    throw (IO.userError "PCS point, opening session or value differs")
  IO.println s!"{point.size} fp128 coordinates, session and value match"
  IO.println s!"root and {o.air.zWhir.size} coordinates and {o.air.targets.size} targets match in {elapsed} ms"
  let req := requestWith blake2bWhirOracle m key
  if (req (flipAt d 0) ctx pcs air).isSome ||
     (req (flipAt d 31) ctx pcs air).isSome ||
     (req (d.push 0) ctx pcs air).isSome ||
     (requestWith blake2bWhirOracle other key d ctx pcs air).isSome ||
     (requestWith blake2bWhirOracle m (flipAt key 6) d ctx pcs air).isSome ||
     (req d (flipAt ctx 16) pcs air).isSome ||
     (req d (flipAt ctx 80) pcs air).isSome ||
     (req d ctx (flipAt pcs 300) air).isSome ||
     (req d ctx pcs (air.push 0)).isSome then
    throw (IO.userError "changed inputs accepted")
  IO.println s!"mutation checks passed, PCS={pcs.size}, AIR={air.size}, sections under 100,000 bytes={decide (pcs.size + air.size < 100000)}"
  IO.println "The PCS proof and the cross-field opening relation are outstanding in Lean."

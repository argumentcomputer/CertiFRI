import Cryptix.CertiAkita.BookVerify

/-!
Verify a standalone CPU-route PCS packet against independent public
inputs. The expected key authenticator and narrow v7 claim digest are
each 64 bytes. This test consumes no AIR section, column table, setup
cache, prover advice or original v7 envelope.
-/

set_option autoImplicit false
open Cryptix.CertiAkita Cryptix.CertiFRI.P3

private def readDigest (path : String) : IO Digest64 := do
  let bytes ← IO.FS.readBinFile path
  let some digest := Digest64.ofBytes? bytes | throw (IO.userError "invalid digest")
  return digest

private def flipAt (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

def main (args : List String) : IO Unit := do
  let [dir,key,claim] := args |
    throw (IO.userError "CheckAkitaBook RESULT EXPECTED_AUTH EXPECTED_CLAIM_DIGEST")
  let ctx ← IO.FS.readBinFile (dir ++ "/context.bin")
  let packet ← IO.FS.readBinFile (dir ++ "/pcs.bin")
  let x : WideAir.Public := ⟨← readDigest key,← readDigest claim⟩
  let t ← IO.monoMsNow
  unless Book.verifyOpening x ctx packet do throw (IO.userError "Akita opening rejected")
  let some s := WideAir.shape? x ctx | throw (IO.userError "shape failed")
  let some o := WideAir.readFrame? s ctx packet | throw (IO.userError "bad frame")
  let some p := BookWire.Profile.ofNv? o.nv | throw (IO.userError "bad profile")
  IO.println s!"opening accepted, nv={o.nv}, bytes={packet.size}, folds={(Book.formats p).size}, ms={(← IO.monoMsNow)-t}"
  (← IO.getStdout).flush
  let check := Book.verifyOpening x ctx
  if check (packet.push 0) || check (packet.extract 0 (packet.size-1)) then
    throw (IO.userError "non-exact end accepted")
  for offset in [8,17,49,85,300,556,576,packet.size/2,packet.size-1] do
    if check (flipAt packet offset) then
      throw (IO.userError s!"changed byte {offset} accepted")
  if Book.verifyOpening {x with key := {x.key with w0 := x.key.w0 ^^^ 1}} ctx packet ||
      Book.verifyOpening {x with claim := {x.claim with w7 := x.claim.w7 ^^^ 1}} ctx packet then
    throw (IO.userError "changed external statement accepted")
  IO.println "rejected mutated header, group, value, body, statement, trailing and truncated data"

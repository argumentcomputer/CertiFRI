import Ix.Cert.Akita.Book

/-!
Run the two executable checks on a public Ix statement. The input
directory contains only the context and two proof sections. No
earlier proof body, matrix, weights or post-verification claims
are arguments to the decision.
-/

set_option autoImplicit false

open Ix.Cert.Akita.Wide

private def changed (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

def main (args : List String) : IO Unit := do
  let [kind,keyFile,claimsFile,dir] := args |
    throw (IO.userError "CheckBookRoute A|C ROOT_VK ROOT_CLAIMS DIRECTORY")
  let m ← match kind with
    | "A" => pure Machine.fixedA
    | "C" => pure Machine.fixedC
    | _ => throw (IO.userError "unknown program")
  let key ← IO.FS.readBinFile keyFile
  let claims ← IO.FS.readBinFile claimsFile
  unless claims.size == 160 do throw (IO.userError "expected one 18-word claim")
  let mut digest := ByteArray.empty
  for i in [:8] do
    digest := digest ++ claims.extract (96+8*i) (100+8*i)
  unless original? m key digest == some claims do
    throw (IO.userError "invalid original claim or public key")
  let load := fun (name : String) => IO.FS.readBinFile (dir ++ "/" ++ name ++ ".bin")
  let ctx ← load "context"
  let pcs ← load "pcs"
  let air ← load "air"
  let start ← IO.monoMsNow
  unless checkOpeningAndAir m key digest ctx pcs air do
    throw (IO.userError "opening or AIR verification failed")
  IO.println s!"pinned={kind} accepted_air_and_pcs=true pcs={pcs.size} air={air.size} verify_ms={(← IO.monoMsNow)-start}"
  (← IO.getStdout).flush
  let check := checkOpeningAndAir m key digest ctx
  for off in [17,49,300,556,576,pcs.size/2,pcs.size-1] do
    if check (changed pcs off) air then throw (IO.userError s!"accepted changed PCS byte {off}")
  if check (pcs.push 0) air || check pcs (changed air 4) ||
      checkOpeningAndAir m key (changed digest 31) ctx pcs air then
    throw (IO.userError "changed wire data accepted")
  IO.println "rejected changed key profile, group, value, opening, AIR root, trailing bytes and output"
  IO.println "The cross-field evaluation relation remains open."

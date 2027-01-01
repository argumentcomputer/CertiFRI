import Ix.Cert.Akita.Linked

/-!
Verify the four public sections against the complete external key and
original public claim. No source proof, cached point or setup is read.
The test prints the total before framing, including the context.
-/

set_option autoImplicit false

open Ix.Cert.Akita.Wide

private def changed (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

def main (args : List String) : IO Unit := do
  let [kind,keyFile,claimsFile,dir] := args |
    throw (IO.userError "CheckLinkedRoute A|C ROOT_VK ROOT_CLAIMS DIRECTORY")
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
  let link ← load "link"
  let start ← IO.monoMsNow
  unless checkLinked m key digest ctx pcs air link do
    throw (IO.userError "rejected linked route")
  let total := ctx.size + pcs.size + air.size + link.size
  IO.println s!"linked public CPU replay passed in {(← IO.monoMsNow)-start} ms"
  IO.println s!"ctx={ctx.size} pcs={pcs.size} air={air.size} link={link.size} unframed={total}"
  (← IO.getStdout).flush
  let check := checkLinked m key digest
  if check (changed ctx 0) pcs air link ||
      check ctx (changed pcs 300) air link || check ctx pcs (changed air 4) link ||
      check ctx pcs air (changed link 4) || check ctx pcs air (changed link 7748) ||
      check ctx (pcs.push 0) air link || check ctx pcs air (link.push 0) ||
      checkLinked m key (changed digest 31) ctx pcs air link then
    throw (IO.userError "accepted mutation")
  IO.println "Rejected changed context, group, AIR root, probe, diagonal, lengths and expected digest."

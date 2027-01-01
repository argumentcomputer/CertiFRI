import Ix.Cert.Akita.MatrixRequest

/-!
# Cross-check a first-fold request using only its public sections

The expected comparison consists of the full 64-byte seed and
BLAKE2b-512 of the ordered signed challenge bytes. It is used only
by this diagnostic. No public PCS proof is inferred from equality.
-/

set_option autoImplicit false
open Ix.Cert.Akita.Wide
open Cryptix.CertiAkita
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest)

private def changed (bs : ByteArray) (i : Nat) := bs.set! i (bs[i]! ^^^ 1)

private def pinned (kind : String) (key claims : ByteArray) : IO (Machine × ByteArray) := do
  let m ← match kind with
    | "A" => pure Machine.fixedA
    | "C" => pure Machine.fixedC
    | _ => throw (IO.userError "unknown machine")
  unless claims.size == 160 do throw (IO.userError "one canonical root claim required")
  let mut d := ByteArray.empty
  for i in [:8] do d := d ++ claims.extract (96+8*i) (100+8*i)
  unless original? m key d == some claims do throw (IO.userError "wrong key or claim")
  return (m,d)


private def compare (out : QuadFold.Issue) (expected : String) : IO Unit := do
  let width := if out.checked.header.nv = 30 then 1024 else 2048
  let mut bank := ByteArray.emptyWithCapacity (width*256)
  for i in [:width] do
    let c := QuadFold.lane out.challenge (Fin.ofNat 2048 i)
    let mut terms := 0
    for x in c.toArray do
      let octet : UInt8 ← if x == 0 then pure 0 else if x == 1 then pure 1 else
        if x == -1 then pure 255 else throw (IO.userError "non-unit challenge")
      if octet != 0 then terms := terms + 1
      bank := bank.push octet
    unless terms == 64 do throw (IO.userError "wrong challenge weight")
  let hash := Cryptix.CertiBlake2b.hash bank
  let trace := (ofP3Digest out.challenge).toHex ++ hash.toHex
  unless trace == expected do throw (IO.userError "first-fold comparison mismatch")
  IO.println s!"lanes={width} signed_bytes={bank.size} seed_and_bank_matched=true"

def main (args : List String) : IO Unit := do
  let [kind,keyFile,claimsFile,dir,expected] := args |
    throw (IO.userError "CheckMatrixRoute A|C KEY CLAIMS DIR EXPECTED_TRACE")
  let key ← IO.FS.readBinFile keyFile
  let (m,d) ← pinned kind key (← IO.FS.readBinFile claimsFile)
  let read := fun name => IO.FS.readBinFile (System.FilePath.mk dir / name)
  let ctx ← read "context.bin"
  let cm ← read "commitment.bin"
  let air ← read "air.bin"
  let tail ← read "tail.bin"
  let packet : QuadRoot.Packet := ⟨ctx,cm,air,tail⟩
  let start ← IO.monoMsNow
  let some out := firstChallenge? m key d ctx cm air tail |
    throw (IO.userError "matrix request rejected")
  IO.println s!"nv={out.checked.header.nv} bytes={packet.size} request_ms={(← IO.monoMsNow)-start}"
  (← IO.getStdout).flush
  compare out expected
  let bad := fun c a t => (firstChallenge? m key d ctx c a t).isNone
  let truncated := tail.extract 0 (tail.size-1)
  let overflow := Fp128.le 16 QuadField.p ++ cm.extract 16 cm.size
  let malformed := tail.extract 0 (tail.size-16) ++ Fp128.le 16 QuadField.p
  unless bad (changed cm 121) air tail && bad overflow air tail && bad (cm.push 0) air tail &&
      bad cm (changed air 67) tail && bad cm air truncated && bad cm air malformed &&
      bad cm air (tail.push 0) do throw (IO.userError "accepted a malformed binding")
  let zero : QuadRoot.Row := Vector.replicate 16 0
  let other := if out.opening == zero then Vector.replicate 16 1 else zero
  unless QuadFold.seed {out.statement with opening := other} != out.challenge do
    throw (IO.userError "seed did not bind the H image")
  IO.println "Rejected invalid root, coefficient and length inputs. A different canonical H image changed the seed."
  IO.println "This request still needs a recursive proof authenticating the response."

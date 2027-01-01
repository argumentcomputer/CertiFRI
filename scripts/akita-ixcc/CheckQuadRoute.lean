import Ix.Cert.Akita.Quadratic

/-!
Compare the complete new opening request to the reference prover.
Only the last scalar is passed to the reducer. The AIR public root
remains the one in the existing benchmark. This does not check a
p275 PCS proof and must not be used for application acceptance.
-/

set_option autoImplicit false

open Ix.Cert.Akita.Wide
open Cryptix.CertiAkita
open Cryptix.CertiWHIR (blake2bWhirOracle)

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

def main (args : List String) : IO Unit := do
  let [kind,keyFile,claimFile,dir] := args |
    throw (IO.userError "CheckQuadRoute A|C ROOT_VK ROOT_CLAIMS DIRECTORY")
  let key ← IO.FS.readBinFile keyFile
  let claims ← IO.FS.readBinFile claimFile
  let (m,d) ← pinned kind key claims
  let load := fun (s : String) => IO.FS.readBinFile (dir ++ "/" ++ s ++ ".bin")
  let ctx ← load "context"
  let air ← load "air"
  let quad ← load "quad"
  let expected ← load "quad-request"
  unless expected.size == 1056 || expected.size == 1120 do
    throw (IO.userError "bad request length")
  let value := expected.extract (expected.size-32) expected.size
  let start ← IO.monoMsNow
  let some (o,checked) := quadWith blake2bWhirOracle QuadWire.concrete m key d ctx air quad value |
    throw (IO.userError "quadratic reduction failed")
  unless checked.request.bytes == expected && checked.request.session.toBytes.size == 64 &&
      o.root0.toBytes.size == 64 && d.size == 32 do
    throw (IO.userError "incorrect extension opening point, value or session")
  IO.println s!"nv={checked.header.nv} link={quad.size} request={expected.size} elapsed_ms={(← IO.monoMsNow)-start}"
  IO.println "Quadratic link replay matched. The new PCS opening remains pending."
  (← IO.getStdout).flush
  let reject := fun bytes =>
    (QuadKernel.reduce? QuadWire.concrete ctx air bytes o checked.request.value).isNone
  let off := QuadWire.first
  let overflow := quad.extract 0 off ++ Fp128.le 16 QuadField.p ++ quad.extract (off+16) quad.size
  for bytes in [changed quad 0,changed quad 4,changed quad LinkWire.momentsStart,
      changed quad (off-1),changed quad off,changed quad (off+32),changed quad (off+67),
      changed quad (quad.size-1),overflow,quad.push 0,quad.extract 0 (quad.size-1)] do
    unless reject bytes do throw (IO.userError "accepted mutation")
  unless (QuadCheck.value? (value.push 0)).isNone &&
      (QuadCheck.value? (Fp128.le 16 QuadField.p ++ Fp128.le 16 0)).isNone &&
      checked.endState.claim != (checked.request.value+1)*checked.factor do
    throw (IO.userError "value mutation failed")
  IO.println "Rejected report, nonce, coefficient, field boundary, length and value mutations."

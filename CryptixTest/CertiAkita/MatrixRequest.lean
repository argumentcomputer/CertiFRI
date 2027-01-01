import Cryptix.CertiAkita.QuadFold
import Lean

/-!
# CPU known answer for the two-stage p275 commitment

The four sections use a synthetic public statement. The Rust
full-source diagnostic checked both first-fold equations. The
public reducer tested here stops after issuing the challenges.
-/

set_option autoImplicit false
namespace CryptixTest.CertiAkita.MatrixRequest

open Cryptix.CertiAkita
open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (blake2bWhirOracle)
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest)

private def check (dir : System.FilePath) : IO Unit := do
  let read := fun name => IO.FS.readBinFile (dir / name)
  let ctx ← read "context.bin"
  let cm ← read "commitment.bin"
  let air ← read "air.bin"
  let tail ← read "tail.bin"
  let b : QuadRoot.Packet := ⟨ctx,cm,air,tail⟩
  unless b.size == 68164 do throw (IO.userError "invalid fixture size")
  let some key := Digest64.ofBytes? (ctx.extract 32 96) | throw (IO.userError "key")
  let some claim := Digest64.ofBytes? (ctx.extract 96 160) | throw (IO.userError "claim")
  let run := QuadFold.issueWith blake2bWhirOracle QuadRoot.hash QuadWire.concrete QuadFold.seed
    ⟨key,claim⟩
  let some out := run b | throw (IO.userError "request rejected")
  unless out.checked.header.nv == 30 && out.checked.request.bytes.size == 1056 &&
      (ofP3Digest out.challenge).toHex ==
        "2b0938da1833bd7d3ca24f68569e5bf98a79f416152a625a5e8109f59e53002c5e0f735451a79fe78469ef9ea1324b300b8c9fe612c4682a2a27d6829a0747b5" do
    throw (IO.userError "unexpected p275 first-fold seed")
  let mut bank := ByteArray.emptyWithCapacity 262144
  for i in [:1024] do
    let v := QuadFold.lane out.challenge (Fin.ofNat 2048 i)
    for x in v.toArray do
      bank := bank.push (if x == 0 then 0 else if x == 1 then 1 else 255)
  unless (Cryptix.CertiBlake2b.hash bank).toHex ==
      "324756e94b3590b5883afcd4082cfebcf39a5b9ec2fe9fd46c16d690b2f8644b46b19e5063d8630990151718dabde4b7dee755bf9c2298b99c7a6fed8932d3cb" do
    throw (IO.userError "wrong p275 challenge stream")
  let overflow := Fp128.le 16 QuadField.p
  let badRow := cm.extract 0 240 ++ overflow
  let badOpening := tail.extract 0 (tail.size-16) ++ overflow
  for bad in [{b with cm := badRow},{b with cm := cm.push 0},
      {b with cm := cm.set! 0 (cm[0]! ^^^ 1)},{b with tail := badOpening},
      {b with tail := tail.push 0},{b with air := air.set! 4 (air[4]! ^^^ 1)},
      {b with tail := tail.extract 0 (tail.size-256)},
      {b with tail := ByteArray.mk (Array.replicate (100000 + tail.size - b.size) 0)}] do
    unless (run bad).isNone do throw (IO.userError "accepted changed matrix request")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  check (dir / "vectors" / "p275_matrix_30")

end CryptixTest.CertiAkita.MatrixRequest

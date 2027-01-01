import Cryptix.CertiAkita.QuadSuccessorProduct
import Cryptix.CertiAkita.QuadSuccessorTransport
import Lean

/-!
# CPU known answer for the two-stage p275 commitment

The six sections use a synthetic public statement. The Rust prover
checked the original source and generated the range sum-checks.
The public reducer leaves five open evaluations.
-/

set_option autoImplicit false
namespace CryptixTest.CertiAkita.MatrixRequest

open Cryptix.CertiAkita
open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (blake2bWhirOracle)
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest)

-- Public target and weight from the synthetic CPU run. This checks
-- the product replay given these inputs, independently of the
-- outstanding proof that the fast Rust weight agrees with Lean.
private def checkProduct (b : QuadRoot.Packet) (header sc proof : ByteArray) : IO Unit := do
  let some inputs := Cryptix.CertiBlake2b.Digest64.ofHex?
      ("4485a84f7c50bc91a3d87824497df442a994b36d09b421237b949f353c399fd8" ++
       "0838acb6c6cb62839b8c2c67d7b5d22e8d68755cd21a0883a784014f10b5ead6") |
    throw (IO.userError "missing public product inputs")
  let some initial := QuadField.read? inputs.toBytes 0 | throw (IO.userError "bad target")
  let some weight := QuadField.read? inputs.toBytes 32 | throw (IO.userError "bad weight")
  let ctx := QuadSuccessor.Radix16.ProductWire.context b header sc .nv30
  let run := fun data => do
    let s ← QuadSuccessor.Radix16.ProductWire.parse? .nv30 data
    QuadSuccessor.Radix16.ProductWire.endpoint? ctx (fun _ => initial) (fun _ _ => weight) s
  let some (point,y) := run proof | throw (IO.userError "product reduction rejected")
  let result := QuadSuccessor.Radix16.coordinates point ++ QuadField.encode y
  unless point.length == 28 && (Cryptix.CertiBlake2b.hash result).toHex ==
      ("79cc2ebc52061a5d7c6a2ed9449b45a7f411d6e91d2cbe451b20cd4ceb646fc1" ++
       "6b78392139879b0fae665eab5979b4df22c392c5392a3d2090a319c5b813cb8d") &&
      (run (proof.push 0)).isNone && (run (proof.set! 0 (proof[0]! ^^^ 1))).isNone do
    throw (IO.userError "unexpected product endpoint or invalid proof accepted")

private def check (dir : System.FilePath) : IO Unit := do
  let read := fun name => IO.FS.readBinFile (dir / name)
  let ctx ← read "context.bin"
  let cm ← read "commitment.bin"
  let air ← read "air.bin"
  let tail ← read "tail.bin"
  let some short := QuadSuccessor.Transport.pack? tail |
    throw (IO.userError "signed prefix overflow")
  unless short.size == 16511 && QuadSuccessor.Transport.unpack? short == some tail &&
      (QuadSuccessor.Transport.unpack? (short.set! 14178 (short[14178]! ||| 128))).isNone do
    throw (IO.userError "noncanonical signed prefix transport")
  let b : QuadRoot.Packet := ⟨ctx,cm,air,tail⟩
  unless b.size == 68164 do throw (IO.userError "invalid fixture size")
  let some key := Digest64.ofBytes? (ctx.extract 32 96) | throw (IO.userError "key")
  let some claim := Digest64.ofBytes? (ctx.extract 96 160) | throw (IO.userError "claim")
  let run := QuadFold.issueWith blake2bWhirOracle QuadRoot.hash QuadWire.concrete QuadFold.seed
    ⟨key,claim⟩
  let some out := run b | throw (IO.userError "request rejected")
  let extension ← read "range16.bin"
  let sc ← read "range16-sc.bin"
  checkProduct b extension sc (← read "fusion16.bin")
  let some r := QuadSuccessor.Radix16.request? ⟨key,claim⟩ b extension |
    throw (IO.userError "radix-16 challenge failed")
  let reduce := QuadSuccessor.Radix16.RangeSum.reduce QuadSuccessor.Radix16.RangeSum.concrete r
  let some pending := reduce sc | throw (IO.userError "range sum-check rejected")
  unless b.size + extension.size + sc.size == 79052 && pending.point.length == 26 &&
      (Cryptix.CertiBlake2b.hash pending.bytes).toHex ==
      ("26bbfc91cfe427d904a5688e279b1ae8524b373e05e0a6fe810d218d716a1425" ++
       "16b4c3bcee61a1dc7479616d042854556a3f6d176eb7c6b3f6edd68f3598a185") do
    throw (IO.userError "wrong terminal range claims")
  unless (reduce (sc.push 0)).isNone && (reduce (sc.set! 4 (sc[4]! ^^^ 1))).isNone &&
      (reduce (sc.set! (sc.size-1) (sc[sc.size-1]! ^^^ 1))).isNone do
    throw (IO.userError "accepted modified range proof")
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

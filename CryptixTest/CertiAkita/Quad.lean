import Cryptix.CertiAkita.QuadCheck
import Lean

/-!
# Replay the p275 link against the public synthetic AIR

The Rust fixture contains an extension point, a session and a value.
The reducer only sees the value. A matching request still requires
a separate PCS verifier for the new field.
-/

set_option autoImplicit false
namespace CryptixTest.CertiAkita.Quad

open Cryptix.CertiAkita
open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (blake2bWhirOracle)

private def check (dir : System.FilePath) : IO Unit := do
  let read := fun name => IO.FS.readBinFile (dir / name)
  let ctx ← read "context.bin"
  let request ← read "quad-request.bin"
  let air ← read "air.bin"
  let quad ← read "quad.bin"
  unless (Cryptix.CertiBlake2b.hash ctx).toHex ==
      "370c9f237f65f6e9d2c3efd28b7df756da0ff0e0f5c8eb05696ae15e1420baaab316a25324ca6de877363d893b8e869afacf7ec3032f7f3db072b812de7aa629" do
    throw (IO.userError "unexpected fixture statement")
  let some key := Digest64.ofBytes? (ctx.extract 32 96) | throw (IO.userError "key")
  let some claim := Digest64.ofBytes? (ctx.extract 96 160) | throw (IO.userError "claim")
  unless quad.size == 19952 && request.size == 1056 &&
      (Cryptix.CertiBlake2b.hash request).toHex ==
        "1bd54abf3fa48c94b913328b197eef598967a1850ca216e5a3f35591323e586c5bf7cd172b614a46fcf50a9629ca5d308673828efc3a4686a2ecb3e8c6039d27" do
    throw (IO.userError "wrong quadratic fixture")
  let value := request.extract 1024 1056
  let packet : QuadCheck.Packet := ⟨ctx,air,quad,value⟩
  let some (o,c) := QuadCheck.reduceWith blake2bWhirOracle QuadWire.concrete ⟨key,claim⟩ packet |
    throw (IO.userError "quadratic reduction failed")
  unless c.header.nv == 30 && c.request.point.size == 30 && c.request.bytes == request do
    throw (IO.userError "inconsistent opening request")
  let change := fun i => quad.set! i (quad[i]! ^^^ 1)
  let off := QuadWire.first
  let overflow := fun j =>
    quad.extract 0 j ++ Fp128.le 16 QuadField.p ++ quad.extract (j+16) quad.size
  for bad in [quad.push 0,quad.extract 0 (quad.size-1),change 0,change 4,change (off-1),
      change off,change (off+32),change (off+67),overflow off,overflow (off+16)] do
    unless (QuadKernel.reduce? QuadWire.concrete ctx air bad o c.request.value).isNone do
      throw (IO.userError "accepted altered quadratic link")
  unless (QuadCheck.value? (value.extract 0 16)).isNone &&
      (QuadCheck.value? (value ++ value)).isNone &&
      (QuadCheck.value? (Fp128.le 16 0 ++ Fp128.le 16 QuadField.p)).isNone do
    throw (IO.userError "accepted malformed extension value")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  check (dir / "vectors" / "fp128_link_30")

#guard QuadWire.size 30 == 19952
#guard QuadWire.size 32 == 20088
#guard QuadField.u * QuadField.u == QuadField.embed 2

end CryptixTest.CertiAkita.Quad

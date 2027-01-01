import Cryptix.CertiAkita.QuadWire

/-!
Compare the active quadratic link samplers and both complete sign banks to the
independent Python transcript. This diagnostic takes a previously
verified packet. It does not substitute for verifying the statement.
-/

set_option autoImplicit false
open Cryptix.CertiAkita
open Cryptix.CertiFRI.P3 (Digest64)
open Fp128 (le)

private def bank (t : QuadWire.Header) (side : Nat) : ByteArray := Id.run do
  let n := 2^(t.nv / 2)
  let mut bytes := ByteArray.emptyWithCapacity (88*n)
  for i in [:n] do
    bytes := bytes ++ QuadWire.concrete.signs t.seed side i
  return (Cryptix.CertiBlake2b.hash bytes).toBytes

private def data (t : QuadWire.Header) (root : Digest64) (last : QuadWire.Progress) : ByteArray :=
  let gold := t.gold.foldl (fun bs x => bs ++ le 8 x.toNat) ByteArray.empty
  let coins := #[t.r,t.s,t.w,QuadWire.initial t] ++ last.point
  let scalars := coins.foldl (fun bs x => bs ++ QuadField.encode x) ByteArray.empty
  root.toBytes ++ t.seed.toBytes ++ gold ++ bank t 0 ++ bank t 1 ++
    t.state.toBytes ++ scalars ++ last.state.toBytes ++
    (QuadWire.concrete.session root last.state).toBytes ++ QuadField.encode last.claim

def main (args : List String) : IO Unit := do
  let [directory,trace] := args |
    throw (IO.userError "CheckQuadCalls DIRECTORY EXPECTED")
  let read := fun (file : String) => IO.FS.readBinFile (directory ++ "/" ++ file ++ ".bin")
  let ctx ← read "context"
  let air ← read "air"
  let wire ← read "quad"
  let n := (wire.size - QuadWire.first) / QuadWire.roundBytes
  let some root := Digest64.ofBytes? (air.extract 4 68) | throw (IO.userError "root")
  let some t := QuadWire.header? QuadWire.concrete n ctx root air wire |
    throw (IO.userError "quadratic header rejected")
  let some last := QuadWire.rounds? QuadWire.concrete t wire | throw (IO.userError "bad round")
  let expected ← IO.FS.readBinFile trace
  unless data t root last == expected do throw (IO.userError "transcript mismatch")
  IO.println s!"nv={t.nv} matched {expected.size} comparison bytes including both sign banks"

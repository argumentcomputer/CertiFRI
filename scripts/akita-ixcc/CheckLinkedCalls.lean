import Cryptix.CertiAkita.LinkKernel

/-!
Compare the active link samplers and both complete sign banks to the
independent Python transcript. This diagnostic takes a previously
verified packet. It does not substitute for verifying the statement.
-/

set_option autoImplicit false
open Cryptix.CertiAkita
open Cryptix.CertiFRI.P3 (Digest64)
open Fp128 (le)

private def bank (t : LinkWire.Transcript) (side : Nat) : ByteArray := Id.run do
  let n := 2^(t.nv / 2)
  let mut bytes := ByteArray.emptyWithCapacity (88*n)
  for i in [:n] do
    bytes := bytes ++ LinkWire.signBytes t.seed side i
  return (Cryptix.CertiBlake2b.hash bytes).toBytes

private def data (t : LinkWire.Transcript) (root : Digest64) (last : Fp128.F) : ByteArray :=
  let gold := t.gold.foldl (fun bs x => bs ++ le 8 x.toNat) ByteArray.empty
  let coins := #[t.r,t.s,t.w,LinkKernel.initial t] ++ t.point
  let scalars := coins.foldl (fun bs x => bs ++ le 16 x.val) ByteArray.empty
  root.toBytes ++ t.seed.toBytes ++ gold ++ bank t 0 ++ bank t 1 ++
    t.state0.toBytes ++ scalars ++ t.finalState.toBytes ++ t.session.toBytes ++ le 16 last.val

def main (args : List String) : IO Unit := do
  let [directory,trace] := args |
    throw (IO.userError "CheckLinkedCalls DIRECTORY EXPECTED")
  let read := fun (file : String) => IO.FS.readBinFile (directory ++ "/" ++ file ++ ".bin")
  let ctx ← read "context"
  let pcs ← read "pcs"
  let air ← read "air"
  let wire ← read "link"
  let some n := pcs[8]? | throw (IO.userError "missing domain")
  let root := WideAir.groupRoot ctx (pcs.extract 0 556)
  let some t := LinkWire.replay? n.toNat ctx root air wire |
    throw (IO.userError "link transcript rejected")
  let some last := LinkKernel.final? t | throw (IO.userError "bad sumcheck")
  let expected ← IO.FS.readBinFile trace
  unless data t root last == expected do throw (IO.userError "transcript mismatch")
  IO.println s!"nv={t.nv} matched {expected.size} comparison bytes including both sign banks"

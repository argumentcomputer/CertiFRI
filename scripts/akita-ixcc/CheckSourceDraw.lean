import Ix.Cert.Akita.Admission
import CryptixProofs.CertiAkita.V7PhysicalWindowBatch
import CryptixProofs.CertiAkita.V7PhysicalReceipt

/-!
# First v7 challenge under the source-derived dynamic key

A synthetic preamble activates every deployed circuit. The stage-one
commitment and output label are test data. Both the complete seeded
transcript and the oracle program are run here. The batch itself is
deliberately incomplete, so the stand-alone STARK verifier must refuse it.
-/

set_option autoImplicit false

open Ix.Cert.Akita.Binding
open Ix.Cert.MultiStark.V7PureVerifier
open Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiAkita
open Cryptix.CertiAkita.OracleReplay (trace)

private def bounds : BatchBounds := ⟨1,1,0,18,2^30,2^29⟩

private def header (k : DecodedV7Key) (claims : ByteArray) (stage : UInt8) := Id.run do
  let cs := k.sys.circuits
  let logs := cs.toList.map fun c =>
    (if c.preprocessedHeight == 0 then 9 else Nat.log2 c.preprocessedHeight).toUInt8
  let bytes := encU64 1 ++ encU64 cs.size ++ List.replicate cs.size 1 ++ encU64 1 ++
    List.replicate 64 stage ++ encU64 logs.length ++ logs ++ claims.data.toList ++ encU64 0
  return ByteArray.mk bytes.toArray

private def check (k : DecodedV7Key) (vk claims : ByteArray) (stage : UInt8) : IO Digest64 := do
  let raw := header k claims stage
  let sys := Profile.capped k.sys
  unless Prefix.check k.sys bounds raw do throw (IO.userError "preamble rejected")
  let some (fields,stop) := Prefix.read? k.sys bounds raw | throw (IO.userError "decode")
  unless stop == raw.size do throw (IO.userError "trailing bytes")
  if verifyProtocolV7Bytes vk claims raw then throw (IO.userError "absent proof accepted")
  let a : V7Duplex.Attempt := ⟨⟨⟨#[fields.1],fields.2⟩,#[]⟩,#[]⟩
  let program := Physical.firstProgram sys k.vkDigest64 a
  let (z,s) := program.run Physical.concrete
  let deployed := V7Duplex.zDraw v7BatchChallenger (V7Duplex.start sys k.vkDigest64) sys a
  unless s.ok && deployed.2.ok && z == deployed.1 && decide (s.inner = deployed.2.inner) do
    throw (IO.userError "first draw mismatch")
  let calls := trace Physical.concrete program
  unless calls.length == 3 do throw (IO.userError "unexpected number of hash calls")
  for (key,d) in calls do IO.println s!"{(Physical.payload key).size} {d.toHex}"
  IO.println s!"{z.c0.toNat} {z.c1.toNat} {z.c2.toNat} {z.c3.toNat} {z.c4.toNat}"
  let full : UInt64 := 18446744073709551615
  let bad : Digest64 := ⟨full,full,full,full,full,full,full,full⟩
  let forced : Physical.Hash := fun x => match x with
    | .squeeze .. => bad
    | _ => Physical.concrete x
  if (program.run forced).2.ok then throw (IO.userError "sampler exhaustion ignored")
  return s.inner.state

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "CheckSourceDraw aggregation-v7.vk")
  let vk ← IO.FS.readBinFile file
  let some k := decodeV7Key vk | throw (IO.userError "decodeV7Key")
  let some pins := pins? .dynamicC | throw (IO.userError "dynamic-C pins")
  unless checkKey .dynamicC pins vk do throw (IO.userError "wrong key")
  let some allowed := allowed? .dynamicC pins | throw (IO.userError "allowed identity")
  let claims := Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed 0 "CertiAkita v7 first draw".toUTF8
  let a ← check k vk claims 0
  let b ← check k vk claims 1
  if a == b then throw (IO.userError "unchanged absorption in the two test cases")

import Ix.Cert.Akita.Admission
import CryptixProofs.CertiAkita.V7RecoverPort
import CryptixProofs.CertiAkita.V7MainPrice

/-!
# Replay a public fixed-C root against the pinned Ix transparent verifier

Both the numeric eligibility gate and the original proof check are shown.
A failure of the dynamic profile on this input does not determine the
outcome for a narrower aggregation program. No APQ2 packet is synthesized.
-/

set_option autoImplicit false

open Ix.Cert.Akita.Binding
open Ix.Cert.MultiStark.V7PureVerifier
open Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark

private def report (k : DecodedV7Key) (raw : ByteArray) (name : String) (b : BatchBounds) :
    IO Unit := do
  let key := FixedKey.check (Profile.capped k.sys) b
  let ready := Profile.prepared k.sys b
  let covered := Prefix.check k.sys b raw
  let tally := MainPrice.tally k.sys b
  IO.println s!"{name} fixed={key} prepared={ready} prefix={covered} span={Recovery.cap k.sys b} numerator={tally}"
  if name == "fixed-c" then
    unless key && ready && covered && tally ≤ 2^50 && k.sys.fri.numQueries == 187 do
      throw (IO.userError "fixed-C comparison prerequisites failed")

def main (args : List String) : IO Unit := do
  let early := args.head? == some "--prefix-only"
  let [vkFile,claimsFile,proofFile] := (if early then args.drop 1 else args) |
    throw (IO.userError "CheckFixedC [--prefix-only] VK CLAIMS F900")
  let vk ← IO.FS.readBinFile vkFile
  let claims ← IO.FS.readBinFile claimsFile
  let envelope ← IO.FS.readBinFile proofFile
  let some pin := pins? .fixedC | throw (IO.userError "missing fixed-C pin")
  unless checkKey .fixedC pin vk do throw (IO.userError "wrong fixed-C key")
  let some k := decodeV7Key vk | throw (IO.userError "key decoding failed")
  let raw := envelope.extract 141 envelope.size
  IO.println s!"fixed-C key={vk.size} circuits={k.sys.circuits.size} queries={k.sys.fri.numQueries} claim={claims.size} proof={envelope.size}"
  report k raw "dynamic" Index.dynamicBounds
  report k raw "fixed-c" ⟨1,1,64,18,2^30,2^31⟩
  if early then
    IO.println "prefix checks only"
    return
  let t ← IO.monoMsNow
  IO.ofExcept (verifyV7EnvelopeBytes false vk claims envelope)
  let elapsed := (← IO.monoMsNow) - t
  IO.println s!"v7 accepted in {elapsed} ms"
  unless claims.size == 160 do throw (IO.userError "expected 18 claim words")
  let changed := claims.set! 16 (claims[16]! ^^^ 1)
  if (verifyV7EnvelopeBytes false vk changed envelope).toOption.isSome then
    throw (IO.userError "changed external claim accepted")
  IO.println "changed external claim rejected"

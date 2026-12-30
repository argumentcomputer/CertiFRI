import Cryptix.CertiAkita.Fp128Transcript
import Lean

/-!
# fp128_dense known answers from the pinned Rust quickstart

The source table and point are deterministic. The Rust verifier checks
the full opening before the exporter saves it. Lean independently
computes the commitment, the first opening payload and the first fold
draw. The digest of the complete proof is a fixture integrity check only.
-/

namespace CryptixTest.CertiAkita.RustQuickstart

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128

def point : RootPoint :=
  ⟨#v[2,3,4], #v[5,6,7,8,9,10], #v[11,12], #v[13,14,15]⟩

def source (i : Nat) := Fin.ofNat q (i+1)

/-- Independent boundary comparison with the logging-transcript build.
Hash every (offset,length,kind) triple in order, including the length
word and the final Rice payload. This does not depend on file paths. -/
private def boundaryDigest (decoded : Fp128.Wire.Framed) :=
  let record := fun (offset size kind : Nat) => le 4 offset ++ le 4 size ++ le 4 kind
  let bytes := decoded.messages.foldl (fun bs m =>
    bs ++ record m.offset (m.stop - m.offset) m.site.kind) ByteArray.empty
  Cryptix.Sha3.sha3_256 (bytes ++ record (decoded.responseOffset-4) 4 2 ++
    record decoded.responseOffset decoded.response.size 3)

private def checkLayout (proof : ByteArray) : IO Unit := do
  let some decoded := Fp128.Wire.parse proof | throw (IO.userError "malformed Rust fixture")
  unless decoded.messages.size == 615 && decoded.responseOffset == 47568 &&
      decoded.response.size == 21258 && boundaryDigest decoded ==
        le 32 0x19a54b71eac489c0c18e2321efa5913e64abe4bcd2c7a0990264ae295861e9e5 do
    throw (IO.userError "v8 message boundaries disagree")
  unless Rice.normSq decoded.coordinates == 1561687020 &&
      decoded.coordinates.extract 0 8 == #[-105,446,282,-84,627,-64,-254,8] do
    throw (IO.userError "terminal response mismatch")
  let noncanonical := le 16 q ++ proof.extract 16 proof.size
  let longNonce := proof.extract 0 256 ++ ⟨#[0x80, 0]⟩ ++ proof.extract 257 proof.size
  for bad in [proof.push 0, proof.extract 0 (proof.size-1), noncanonical, longNonce,
      proof.set! 47567 0xff, proof.set! (proof.size-1) 134] do
    unless (Fp128.Wire.parse bad).isNone do
      throw (IO.userError "accepted invalid v8 framing")

private def check (dir : System.FilePath) : IO Unit := do
  let read := fun name => IO.FS.readBinFile (dir / name)
  let row ← read "row.bin"
  unless row == rowDigest && descriptor == (← read "descriptor.bin") do
    throw (IO.userError "unexpected Akita schedule")
  let value := mle point.coords source
  unless value == 229377 && (← read "value.bin") == le 16 value.val do
    throw (IO.userError "root evaluation mismatch")
  unless (← read "seed.bin") == seed do throw (IO.userError "setup seed mismatch")
  let some s := setup? seed | throw (IO.userError "public matrix sampler exhausted")
  let samples := [0,1,2,3,4095,4096,4097,8191,26623,65535].foldl
    (fun bs i => bs ++ le 16 (s.toArray[i]?.getD 0).val) ByteArray.empty
  unless samples == (← read "setup-samples.bin") do throw (IO.userError "setup page mismatch")
  let f := Vector.ofFn (n := 16384) fun i => source i.val
  let cm := commit s f
  unless encode cm == (← read "payload.bin") do throw (IO.userError "commitment mismatch")
  unless groupBytes cm == (← read "group.bin") do throw (IO.userError "committed group mismatch")
  unless groupDigest cm == (← read "digest.bin") do throw (IO.userError "group digest mismatch")
  let proof ← read "proof.bin"
  checkLayout proof
  unless proof.size == 68826 && Cryptix.Sha3.sha3_256 proof ==
      le 32 0x38b36e671735bf0b3e7c4866ef52aa370f234aa04f6ddd1220dabb3c3091f353 do
    throw (IO.userError "upstream proof fixture changed")
  unless encode (opening s f point) == proof.extract 0 256 do
    throw (IO.userError "first opening message mismatch")
  let some draw := rootDraw? cm point value proof | throw (IO.userError "root work failed")
  let expected ← read "root-draw.bin"
  unless draw.nextOffset == 258 && draw.bytes == expected &&
      (challenges? expected).isSome && rootChallenges? cm point value proof == challenges? expected do
    throw (IO.userError "first fold challenge mismatch")
  let otherPoint := { point with pack := #v[1,3,4] }
  unless rootChallenges? (cm.set 0 (cm[0]+1)) point value proof != challenges? expected &&
      rootChallenges? cm otherPoint value proof != challenges? expected &&
      rootChallenges? cm point (value+1) proof != challenges? expected &&
      (rootDraw? cm point value (le 16 q ++ proof.extract 16 proof.size)).isNone &&
      (rootDraw? cm point value (proof.set! 257 0)).isNone &&
      (rootDraw? cm point value (proof.extract 0 257)).isNone do
    throw (IO.userError "unexpected first fold replay")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  check (dir / "vectors" / "fp128_dense_14")

#guard (readScalar? (le 16 q) 0).isNone
#guard (readScalar? (le 15 0) 0).isNone
#guard (setup? ByteArray.empty).isNone
#guard Fp128.Wire.readNonce ⟨#[0x80,1]⟩ 0 12 == some (128,2)
#guard Fp128.Wire.readNonce ⟨#[0x80,0]⟩ 0 12 == none
#guard Fp128.Wire.readNonce ⟨#[0x80,32]⟩ 0 12 == none
#guard (challenges? ⟨Array.replicate 127 0⟩).isNone
#guard (challenges? ⟨Array.replicate 129 0⟩).isNone

end CryptixTest.CertiAkita.RustQuickstart

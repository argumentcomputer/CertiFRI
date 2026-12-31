import Cryptix.CertiAkita.AirExample
import Cryptix.CertiAkita.AirWorkProver
import Cryptix.CertiAkita.AirWorkRoot

/-!
Regenerate the higher-work AIR prefix or verify a complete public frame
from a file. Verification uses the pinned statement independently of the
generator and local test vectors.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.Fp128
open Cryptix.CertiAkita.OuterAir.Example

def main (args : List String) : IO Unit := do
  if let ["--verify",path] := args then
    let frame ← IO.FS.readBinFile path
    unless WorkRoot.verify frame do throw (IO.userError "public AIR root rejected")
    IO.println "public AIR root accepted"
    return
  let dir := System.FilePath.mk "CryptixTest/CertiAkita/vectors"
  let ref ← IO.FS.readBinFile (dir / "air_public.bin")
  let first := Disclosure.prefixBytes ref
  let opening := Disclosure.openingBytes ref
  let some s := Example.pin? | throw (IO.userError "reference setup or commitment changed")
  let g := grid rows
  unless Disclosure.recover? ref == some g do
    throw (IO.userError "changed grid or commitment")
  let t₀ ← IO.monoMsNow
  let some (proof,req) := Work.prove? 9 524288 context commitment (asTrace g)
    | throw (IO.userError "proof generation failed")
  let t₁ ← IO.monoMsNow
  let packet := proof ++ opening
  unless first.size == proof.size && proof.size == byteSize 9 && packet.size == ref.size &&
      packet.size == Disclosure.frameSize && first.extract 0 8832 == proof.extract 0 8832 do
    throw (IO.userError "size or shared GKR and row transcript changed")
  unless Disclosure.verifyWith Work.challenge s context commitment packet &&
      (request? 9 context commitment first).isSome &&
      (request? 9 context commitment proof).isNone &&
      (Work.request? 9 context commitment first).isNone do
    throw (IO.userError "failed higher-work replay or accepted a cross-profile proof")
  let t₂ ← IO.monoMsNow
  IO.println s!"point={req.point.length} queries={queries 9} value={repr req.value}"
  IO.println s!"prefix={proof.size} frame={packet.size} link={repr req.link.toBytes.data}"
  IO.println s!"prove_ms={t₁-t₀} replay_and_controls_ms={t₂-t₁}"
  IO.println "higher_work=true original_as_higher=false higher_as_original=false"
  match args with
  | ["--export",path] => IO.FS.writeBinFile path proof
  | [] =>
    unless proof == (← IO.FS.readBinFile (dir / "air_work.bin")) do
      throw (IO.userError "changed higher-work fixture")
    let some point := QuadraticRoot.Point.ofCoords? req.point
      | throw (IO.userError "invalid root point")
    let linked := WorkRoot.pack s g proof point
    let old ← IO.FS.readBinFile (dir / "quadratic_root.bin")
    unless linked == (← IO.FS.readBinFile (dir / "air_work_root.bin")) &&
        WorkRoot.verify linked && !WorkRoot.verify (linked.push 0) &&
        !WorkRoot.verify (packet ++ old) &&
        !WorkRoot.verify (ref ++ WorkRoot.payload linked) do
      throw (IO.userError "linked root replay or substitution check failed")
    IO.println s!"exact_match=true root_bytes={(WorkRoot.payload linked).size} linked={linked.size}"
    IO.println "reference_pin=true linked_accept=true trailing=false old_root=false old_prefix=false"
  | _ => throw (IO.userError "expected no arguments, --export PREFIX_PATH or --verify FRAME_PATH")

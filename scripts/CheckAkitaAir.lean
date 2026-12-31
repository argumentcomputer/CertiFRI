import Cryptix.CertiAkita.AirExample
import Cryptix.CertiAkita.AirPublicProver

/-!
Exercise the full reference pipeline on a public table. Keep commitment
setup, proof generation and verification costs separate.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.Fp128
open Cryptix.CertiAkita.OuterAir.Example

def main (args : List String) : IO Unit := do
  let t₀ ← IO.monoMsNow
  let some s := Fp128.setup? seed | throw (IO.userError "setup exhausted")
  let g := grid rows
  unless rows.toArray.all OuterGoldilocks.Row.check && padded g do
    throw (IO.userError "invalid source trace")
  let some opening := Disclosure.encode? g | throw (IO.userError "cell too large")
  let t₁ ← IO.monoMsNow
  let cm := Fp128.commit s g
  let t₂ ← IO.monoMsNow
  unless cm == commitment do throw (IO.userError "unexpected trace commitment")
  IO.println s!"setup_and_trace_ms={t₁-t₀} commit_ms={t₂-t₁}"
  (← IO.getStdout).flush
  let some (proof,req) := OuterAir.prove? 9 131072 context cm (asTrace g)
    | throw (IO.userError "proof generation failed")
  let t₃ ← IO.monoMsNow
  let packet := proof ++ opening
  unless Disclosure.verify s context cm packet do throw (IO.userError "public opening rejected")
  let t₄ ← IO.monoMsNow
  IO.println s!"point={req.point.length} queries={queries 9} value={repr req.value}"
  IO.println s!"GKR={OuterGkr.V2.byteSize 14} prefix={proof.size} disclosure={opening.size} frame={packet.size}"
  IO.println s!"prove_ms={t₃-t₂} verify_ms={t₄-t₃}"
  match args with
  | ["--export",path] => IO.FS.writeBinFile path packet
  | [] =>
    let vector ← IO.FS.readBinFile "CryptixTest/CertiAkita/vectors/air_public.bin"
    unless packet == vector do throw (IO.userError "fixture changed")
    unless Example.verify vector do throw (IO.userError "pinned verifier failed")
    if Example.verify (vector.set! 11340 (vector[11340]! ^^^ 1)) then
      throw (IO.userError "changed trace passed")
    if Example.verify (vector.push 0) then throw (IO.userError "trailing byte passed")
    IO.println "exact_match=true pinned=true changed_trace=false trailing_byte=false"
  | _ => throw (IO.userError "expected no arguments or --export PATH")

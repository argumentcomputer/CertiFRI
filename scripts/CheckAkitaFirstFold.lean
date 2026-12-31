import Cryptix.CertiAkita.FirstFoldWire
import Cryptix.CertiAkita.PairedPinned
import Cryptix.CertiAkita.AirWorkProver

/-!
Reproduce the public multiplication example. The standalone verifier
needs only the proof file and the statement pinned in its code.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterAir

private def validate (paired compact : Bool) (bs : ByteArray) : IO Unit := do
  let start ← IO.monoMsNow
  let ok := if compact then Paired.Pinned.verify bs
            else if paired then Paired.verify bs else FirstFold.verify bs
  unless ok do
    throw (IO.userError "first fold rejected")
  IO.println s!"first fold accepted bytes={bs.size} verify_ms={(← IO.monoMsNow)-start}"

def main (args : List String) : IO Unit := do
  let compact := args.head? == some "--compact"
  let paired := compact || args.head? == some "--paired"
  let args := if paired then args.drop 1 else args
  if let ["--verify",path] := args then
    validate paired compact (← IO.FS.readBinFile path)
    return
  unless args.isEmpty || (args.length == 2 && args.head? == some "--prove") do
    throw (IO.userError "expected [--paired or --compact] [--prove PATH or --verify PATH]")
  let start ← IO.monoMsNow
  let some s := setup? seed | throw (IO.userError "setup failed")
  let g := grid Example.rows
  let cm := commit s g
  unless cm == Example.commitment do throw (IO.userError "unexpected commitment")
  let setupMs := (← IO.monoMsNow)-start
  IO.println s!"setup_commit_ms={setupMs}"
  (← IO.getStdout).flush
  let some (pre,r) := Work.prove? 9 524288 Example.context cm (asTrace g)
    | throw (IO.userError "AIR generation failed")
  let mid ← IO.monoMsNow
  IO.println s!"air_ms={mid-start-setupMs}"
  (← IO.getStdout).flush
  let some bs := (if paired then Paired.finish? s cm g pre r (2^22)
                  else FirstFold.finish? s cm g pre r)
    | throw (IO.userError "work search exhausted or proof over budget")
  IO.println s!"fold_ms={(← IO.monoMsNow)-mid}"
  (← IO.getStdout).flush
  let some o := (if paired then (Paired.decode? bs).map Paired.Proof.first
                 else FirstFold.decode? (FirstFold.opening bs))
    | throw (IO.userError "opening failed")
  let n := (o.z.toList.filter fun col => !QuadraticResponse.empty col).length
  IO.println s!"nonzero_columns={n} partial_bytes={(FirstFold.partialBytes o.partials).size}"
  (← IO.getStdout).flush
  validate paired compact bs
  if let ["--prove",path] := args then
    IO.FS.writeBinFile path bs
  else
    let file := if paired then "paired_fold.bin" else "first_fold.bin"
    let expected ← IO.FS.readBinFile (System.FilePath.mk "CryptixTest/CertiAkita/vectors" / file)
    unless bs == expected do throw (IO.userError "first fold fixture changed")
    IO.println "exact_match=true"

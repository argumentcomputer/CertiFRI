import Cryptix.CertiAkita.BookCheck
import Cryptix.CertiAkita.BookOracle
import Cryptix.CertiAkita.BookPacking

/-!
Print the independently recomputed contributions for comparison
with a public reference run. No Rust-supplied value is used to
compute a challenge or evaluate the Lean equations.
-/

set_option autoImplicit false
open Cryptix.CertiAkita

private def requireSome {α : Type} (label : String) (v : Option α) : IO α := do
  let some a := v | throw (IO.userError s!"failed {label}")
  return a

private def sparseBytes (b : ByteArray) (cs : Array BookSparse.Challenge) : ByteArray :=
  cs.foldl (fun bytes c => c.row.foldl (fun out x =>
    out.push (BookSparse.Challenge.signed x % 256).toNat.toUInt8) bytes) b

def main (args : List String) : IO Unit := do
  let [result,shell] := args | throw (IO.userError "CheckAkitaBookPieces RESULT RUST_SHELL")
  let ctx ← IO.FS.readBinFile (result ++ "/context.bin")
  let packet ← IO.FS.readBinFile (result ++ "/pcs.bin")
  let layout ← requireSome "layout" (WideAir.layout? ctx)
  let o ← requireSome "frame" (WideAir.readFrame? layout ctx packet)
  let done ← requireSome "terminal" (Book.checkpoint? o)
  let p := done.transcript.profile
  let mut out := ByteArray.empty
  for pending in done.pending do out := sparseBytes out pending.challenges
  out := sparseBytes out done.terminal
  if out != (← IO.FS.readBinFile shell) then throw (IO.userError "sparse rows differ")
  IO.println s!"all {out.size} signed sparse coefficients match"
  let setup ← requireSome "setup" (Fp128.setup? Fp128.seed)
  for pending in done.pending do
    let e := pending.equation
    let plan ← requireSome "plan" (BookOracle.plan? p e.index)
    unless BookOracle.matchesPlan p plan e do throw (IO.userError s!"bad geometry at {e.index}")
    let tick ← IO.monoMsNow
    let v := BookOracle.pieces plan e setup
    let packing ← if e.index < 2 then
        requireSome "packing" (BookPacking.weight? p e pending.challenges)
      else pure 0
    IO.println s!"TERM {e.index} {e.witness.val} {e.stage.mix.val} {v.virtualTerm.val} {packing.val} {v.compression.val} {v.traceTerm.val} {v.physicalTerm.val} {e.target.val} {(← IO.monoMsNow)-tick}"
    (← IO.getStdout).flush

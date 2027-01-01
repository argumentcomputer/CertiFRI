import Cryptix.CertiAkita.BookScan
import Cryptix.CertiAkita.BookCheck

/-!
Recompute each nonterminal equation with a matrix derived from the
public seed. The only inputs are the public benchmark files. Process
small levels first to report any mismatch promptly.
-/
set_option autoImplicit false
open Cryptix.CertiAkita

private def needSome {α : Type} (name : String) (x : Option α) : IO α := do
  let some a := x | throw (IO.userError s!"failed {name}")
  return a

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "CheckAkitaBookScan RESULT")
  let ctx ← IO.FS.readBinFile (dir ++ "/context.bin")
  let packet ← IO.FS.readBinFile (dir ++ "/pcs.bin")
  let layout ← needSome "layout" (WideAir.layout? ctx)
  let o ← needSome "frame" (WideAir.readFrame? layout ctx packet)
  let done ← needSome "terminal" (Book.checkpoint? o)
  let p := done.transcript.profile
  let t ← IO.monoMsNow
  let setup ← needSome "setup" (BookSetup.derive? p)
  let small ← needSome "matrix prefix" (BookSetup.small? setup)
  IO.println s!"nv={p.nv} setup={setup.size} setup_ms={(← IO.monoMsNow)-t}"
  (← IO.getStdout).flush
  let mut valid := true
  for r in done.pending.reverse do
    let e := r.equation
    let tick ← IO.monoMsNow
    let plan ← needSome "plan" (BookOracle.plan? p e.index)
    let v ← needSome "scan" (BookScan.scan? setup plan e)
    let u ← needSome "structured" (BookScan.structured? p e r.challenges)
    let pack := BookPacking.weight? p e r.challenges
    let weights := { relation := v.total + u, packing := pack : BookOracle.Weights }
    let target ← needSome "weights" (BookOracle.finish? plan e small weights)
    IO.println s!"SCAN {e.index} {v.a.val} {v.b.val} {v.d.val} {u.val} {weights.relation.val} {target == e.target} {(← IO.monoMsNow)-tick}"
    (← IO.getStdout).flush
    valid := valid && target == e.target
  unless valid do throw (IO.userError "nonterminal matrix mismatch")

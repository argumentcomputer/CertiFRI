import IxCC.Exe.Cert.CellsGrounded
import IxCC.Shape.Src.ProduceT
import IxCC.Recheck.NatCells

/-!
# Preflight the IxCC source checks for a matrix challenge request

This runs the counted-cells stdin front end, lowering, array-aware
source certificate and both grounding decisions on the exported input.
It does not read a theorem closure, object file, ELF or executable
certificate. Passing this partial check returns 5, as for closures only.
-/

set_option autoImplicit false
open IxCC IxCC.Recheck IxCC.Correct

private def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  let [bin] := args | return 2
  let bl := { Src.KernelFront.defaultLimits with
    maxRecords := 65536, maxBlobs := 65536, maxTotalBytes := 160 * 1024 * 1024 }
  if (← (System.FilePath.mk bin).metadata).byteSize.toNat > bl.maxTotalBytes then
    throw (IO.userError "binary envelope exceeds byte cap")
  let bc ← IO.FS.readBinFile bin
  let root := "Ix.Cert.Akita.Wide.MatrixStdin.verify"
  let input ← IO.ofExcept ((Recheck.ingressAuto bc [root] bl).mapError (·.message))
  let cfg := Config.forInput { names := [root] } input
  let (lib, prepared, front) ← IO.ofExcept ((RcReplay.cellsBytesFront cfg input).mapError (·.message))
  let src := front.src
  let some (target, c) := src.roots.head? | throw (IO.userError "no root")
  let some decl := src.decl? c | throw (IO.userError "no declaration")
  let [(_, dom)] := decl.type.pis.1 | throw (IO.userError "unexpected arity")
  let some ids := Exe.byteArrayIds? src dom | throw (IO.userError "unexpected input")
  let k := lib.input.kernel
  let entries := lib.entries.map fun e => (e.op, e.entry, e.thm)
  let sOk := budgetB src k.acc.env (keyMap k.rd) (closureOfStdin src c ids)
  let nOk := budgetB src k.acc.env (keyMap k.rd) (natEntryClosure src entries)
  progress s!"front accepted, stdin budget={sOk} nat budget={nOk}"
  unless sOk && nOk do return 3
  let pl ← IO.ofExcept ((RcReplay.produceCellsLowered prepared front lib.entries lib.nUser
    lib.diags {}).mapError (·.message))
  progress s!"accepted lowering, functions={pl.fir.size}"
  let view := RcReplay.treeViewOf front.anf.ctors (fun _ => Recheck.rootTy src pl.cfg.base c) 0
  let sc ← IO.lazyPure fun _ => SrcShape.Produce.produceAllT src (src.roots.map (·.2))
  progress s!"shape instances={sc.insts.length}, limit={Compile.maxShapeInsts}"
  let checked ← IO.ofExcept ((Exe.Cert.decodeCellsShape (Shape.Codec.encode sc)).mapError (·.message))
  let side := IxCC.Correct.arrayLtRecordFor lib.input.program
  let thm := IxCC.Correct.arrayLtThmFor lib.input.program
  let k' ← IO.ofExcept (trapFreeKernel lib.input.env lib.input.program side bl)
  progress "side record admitted"
  let a ← IO.lazyPure fun _ => groundShapeCheckStdinATB k k' src front.checked
    front.relevance view ids checked thm target
  let b ← IO.lazyPure fun _ => groundNatEntriesTB k k' src front.relevance entries thm
  progress (match a with | .ok _ => "stdin grounding passed" | .error msg => s!"stdin refused {msg}")
  progress (match b with | .ok _ => "Nat library grounding passed" | .error msg => s!"Nat library refused {msg}")
  unless a.isOk && b.isOk do return 3
  IO.println "Source checks only. No executable or theorem closure checked (exit 5)."
  return 5

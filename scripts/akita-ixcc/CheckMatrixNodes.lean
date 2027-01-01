import IxCC.Ground.Pipeline
import IxCC.Recheck.NatCells

/-!
# Measure the two grounding budgets before compiling the matrix request

Use the stdin source settings, the kernel reading and the same stored
terms as IxCC. The traversal below attributes work to declarations.
The authoritative budget decision still comes from `budgetB`. Validate
each reported total with `kWithin` at that total and one below it.

Zero means both node counts fit. This diagnostic does not run the rest
of grounding or check a machine executable.
-/

open IxCC IxCC.Recheck
set_option autoImplicit false

open IxCC.Correct IxCC.Grounding

private def countTerms : Nat → Nat → List KExpr → Nat
  | _, n, [] => n
  | 0, n, _ => n + 1
  | f + 1, n, e :: tail =>
    match e with
    | .app a b | .lam a b _ | .forallE a b _ => countTerms f (n + 1) (a :: b :: tail)
    | .letE a b c _ => countTerms f (n + 1) (a :: b :: c :: tail)
    | .fvar _ v | .proj _ _ v => countTerms f (n + 1) (v :: tail)
    | _ => countTerms f (n + 1) tail

private def report (label : String) (lib : NatLib.Prepared) (p : Src.Program)
    (names : Nat → String) (ids : List Nat) : IO Bool := do
  let k := lib.input.kernel
  let keys := keyMap k.rd
  let terms := storedTerms p k.acc.env keys
  let pass := budgetB p k.acc.env keys ids
  IO.println s!"{label} ids={ids.length} budget={kBudget} pass={pass}"
  (← IO.getStdout).flush
  let mut rows := #[]
  let mut total := 0
  -- Limit diagnostic work even if an input shares a very large term.
  let ceiling := 4 * kBudget
  for c in ids do
    let fuel := ceiling - total
    let count := countTerms fuel 0 (terms c)
    if count > fuel then
      IO.println s!"{label} exceeded the diagnostic ceiling {ceiling} at {names c}"
      return false
    total := total + count
    rows := rows.push (c, count)
  let sorted := rows.qsort fun x y => x.2 > y.2
  for (c, count) in sorted.toList.take 18 do
    let kind := match p.table.resolveOf c with
      | some (.eqn ..) => "eqn"
      | some _ => "other"
      | none => "direct"
    IO.println s!"{count} {c} {kind} {names c}"
  IO.println s!"{label} total={total}"
  (← IO.getStdout).flush
  let all := ids.flatMap terms
  unless kWithin total all && (total == 0 || !kWithin (total - 1) all) &&
      pass == decide (total ≤ kBudget) do
    throw (IO.userError "grounding count disagrees with IxCC")
  IO.println s!"{label} count checked"
  return pass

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
  let lib ← IO.ofExcept ((Recheck.NatLib.prepare input).mapError (·.message))
  let conf := Recheck.NatCells.cellsConfig cfg lib.input
  let setup := { conf with table := {conf.table with autoArrays := true, nativeArrays := false} }
  let front ← IO.ofExcept ((produceSource setup lib.input).mapError (·.message))
  let p := front.src
  let names ← IO.ofExcept (Src.AutoHints.extractNamedMap input.env)
  let sym := fun c =>
    ((names.toList.find? fun (x : String × IxCC.Ixon.Address) => x.2 == p.addr c).map Prod.fst).getD "?"
  let some (_, root) := p.roots.head? | throw (IO.userError "missing root")
  let some decl := p.decl? root | throw (IO.userError "no declaration")
  let [(_, dom)] := decl.type.pis.1 | throw (IO.userError "wrong parameter count")
  let some ids := Exe.byteArrayIds? p dom | throw (IO.userError "missing byte structure")
  let entries := lib.entries.map fun e => (e.op, e.entry, e.thm)
  IO.println s!"source={p.size} roots={p.roots.length} arrays={front.tableStats.arrayAccepted.size}"
  let stdinOk ← report "stdin" lib p sym (closureOfStdin p root ids)
  let natOk ← report "nat" lib p sym (natEntryClosure p entries)
  return if stdinOk && natOk then 0 else 3

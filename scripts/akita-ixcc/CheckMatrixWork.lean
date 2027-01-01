import IxCC.Recheck.NatCells

/-!
# Locate work refusals in the first-fold stdin export

This CPU diagnostic uses the real IxCC front end and measures the
programs before and after converting residual closures to first-order
functions. It reports the call graph shared with the Nat library
and checks the inferred array layout of the dictionary candidate.
An exit code of zero means the survey ran and makes no claim about
admission or code generation.
-/

open IxCC IxCC.Recheck
open IxCC.Anf
set_option autoImplicit false

private def origin : Key.GKey → Option Nat
  | .spec k _ | .worker k _ | .entry k _ | .lam k _ => origin k
  | .const c _ | .byName c _ | .recStar c _ => some c
  | _ => none

private def reportLayout (F : Fir.Program) (nUser : Nat) (name : Key.GKey → String) :
    IO Unit := do
  let lib := F.exports.drop nUser
  let userReach := Cfg.Rc.NatCells.reachFrom F (F.exports.take nUser)
  let libReach := Cfg.Rc.NatCells.reachFrom F lib
  let shared := F.funs.toList.filter fun (f, _) => userReach.contains f && libReach.contains f
  IO.println s!"fir functions={F.size} userRoots={nUser} libraryRoots={lib.length} shared={shared.length}"
  for (f, fd) in shared.take 12 do
    IO.println s!"  shared f{f} {name fd.key}"
  let (sc, ok) := Fir.ShapeInfer.runCells F
  let candidate := Cfg.Rc.Raw.demote F (Cfg.Rc.Raw.layoutOfCert F sc)
  let tbl := Fir.ShapeInfer.allBoxedTable sc
  let bad := F.funs.toList.countP fun (f, fd) => !Cfg.Rc.Raw.funCertOk F sc tbl f fd
  let layout := Cfg.Rc.Raw.arrLayoutOk F candidate
  IO.println s!"cells shapes={ok} layout={layout} rejectedFunctions={bad}"
  unless ok && layout do
    let chosen := Cfg.Rc.ArrayNative.verifiedArrLayoutCells F
    if Cfg.Rc.Raw.arrLayoutOk F chosen then IO.println "checked fallback layout"
    else IO.println (Cfg.Rc.Raw.arrLayoutRefusal F chosen)

private def summarize (label : String) (prog : Anf.Program) : IO Unit := do
  let mut tasks := #[]
  let mut dispatch := 0
  let mut total := 0
  let factor := prog.ctors.length+1
  for (i,gd) in prog.globalList do
    let n := gd.body.nodesUpTo Anf.maxGlobalNodes
    let cost := n*n+(n+Anf.Exp.caseWorkGo (n+1) [gd.body] 0)*factor
    let (kind, isDispatch) := match gd.key with
      | .dispatch k => (s!"dispatcher {k}", true)
      | .const c _ => (s!"def {c}", false)
      | .lam .. => ("lambda", false)
      | .spec .. => ("specialization", false)
      | _ => ("other", false)
    if isDispatch then dispatch := dispatch + cost
    total := total + cost
    tasks := tasks.push (cost,i,n,kind)
  unless total == Anf.backWork prog do throw (IO.userError "cost model disagreement")
  IO.println s!"{label} globals={prog.size} constructors={prog.ctors.length} work={total} dispatch={dispatch}"
  for (cost,i,n,s) in (tasks.qsort (fun x y => x.1 > y.1)).toList.take 5 do
    IO.println s!"  {i} {s} nodes={n} work={cost}"
  (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  let [bin] := args | return 2
  let bl := { Src.KernelFront.defaultLimits with
    maxRecords := 65536, maxBlobs := 65536, maxTotalBytes := 160 * 1024 * 1024 }
  if (← (System.FilePath.mk bin).metadata).byteSize.toNat > bl.maxTotalBytes then
    throw (IO.userError "binary envelope exceeds byte cap")
  let bc ← IO.FS.readBinFile bin
  let input ← IO.ofExcept ((Recheck.ingressAuto bc ["Ix.Cert.Akita.Wide.MatrixStdin.verify"] bl).mapError (·.message))
  let lib ← IO.ofExcept ((Recheck.NatLib.prepare input).mapError (·.message))
  let cfg := NatCells.cellsConfig {} lib.input
  let cfg := { cfg with table := {cfg.table with autoArrays := true, nativeArrays := true} }
  let ps ← IO.ofExcept ((produceSource cfg lib.input).mapError (·.message))
  let (lam,_) ← IO.ofExcept ((Lam.erase ps.src ps.checked).mapError (Err.ofErase · |>.message))
  let p ← IO.ofExcept (Anf.Pipeline.checkLamNodes lam >>= Anf.convert)
  let names ← IO.ofExcept (Src.AutoHints.extractNamedMap input.env)
  let name := fun key =>
    match origin key with
    | some c =>
      let addr := ps.src.addr c
      ((names.toList.find? fun (x : String × IxCC.Ixon.Address) => x.2 == addr).map Prod.fst).getD (toString addr)
    | none => "<other>"
  let mut total := 0
  let mut largest := 0
  IO.println "global name nodes depth (large functions)"
  for (i,gd) in p.globalList do
    let n := gd.body.nodesUpTo 2097152
    let d := gd.body.depthUpTo 1048576 2097152
    if n > 6000 || d > 2000 then
      IO.println s!"{i} {name gd.key} {n} {d}"
    total := total + n
    largest := max largest n
  IO.println s!"globals={p.size} total={total} max={largest} maxGlobalNodes={Anf.maxGlobalNodes} maxProgramNodes={Anf.maxProgramNodes}"
  (← IO.getStdout).flush
  match Anf.Pipeline.checkGlobalNodes p with
  | .error s => IO.println s
  | .ok _ => IO.println "P1 accepted"
  let work := Anf.backWork p
  let cap := cfg.maxBackWork
  let headroom := cap - cap / 8
  IO.println s!"p1work={work} standard={Anf.maxBackWork} cells={cap} reserved={headroom}"
  IO.println s!"prefer_dict={Anf.DictSpec.shouldPreferDictSpec lam}"
  (← IO.getStdout).flush
  let budget := Recheck.withAssertedNoInline lib.input.kernel.rd ps.src cfg.budgets
  let t := Anf.DictSpec.produce budget lam headroom (splitUserRoots? := some lib.nUser)
  match t with
  | .error e => IO.println s!"dict/refused {e}"
  | .ok tr =>
    IO.println "dict/steps passed"
    (← IO.getStdout).flush
    let trace := Anf.DictSpec.separateRootGroupsPost budget
      (Anf.DictSpec.separateRootGroups budget tr lib.nUser cap) lib.nUser cap
    let pre := ((trace.stages.getLast?).map Prod.snd).getD default
    summarize "pre" pre
    if let some decl := Recheck.declaredCounts ps.src then
      if let .ok entry := Anf.Entry.run decl pre then
        match Anf.defun entry cap with
        | .error err => IO.println err
        | .ok q => summarize "closures" q
    if let some post := trace.postOut then summarize "post" post
    match Recheck.produceClosures ps.src trace cap with
    | .ok (anf, _) =>
      IO.println "dict/closure ok"
      let raw ← IO.ofExcept ((Fir.lowerArr anf).mapError (·.render))
      let optimized := Own.Plain.FirOpt.runRaw cfg.copyGate raw
      let boxed := Cfg.Rc.NatCells.Box.run optimized
      reportLayout (Own.Plain.plainLowerFir boxed) lib.nUser name
    | .error e => IO.println s!"dict/closure {e.code} {e.message}"
  return 0

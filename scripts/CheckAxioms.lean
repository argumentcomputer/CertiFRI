import Cryptix
import CryptixProofs
import CryptixProofs.CertiFRI.Audit128.CompleteFinalFixtures
import Cryptix.CertiFRI.P3.GoldilocksExt6
import Cryptix.CertiFRI.P3.V7Params

/-!
# Axiom check

Run from `Proofs/`, after `lake build`, with `lake env lean ../scripts/CheckAxioms.lean`
(`scripts/ci.sh axioms` does this).

Every constant declared in a module of `Cryptix` or `CryptixProofs` must depend
on no axiom other than `propext`, `Classical.choice` and `Quot.sound`. Dependencies are followed
through types, values, proofs, constructors and recursor rules, across the whole environment
(Mathlib and the core library included). This excludes `sorry` (`sorryAx`), `native_decide`
(`Lean.ofReduceBool`), `Lean.trustCompiler` and any declared axiom. The dependencies are computed
here from the constants the kernel accepted. The check is independent of `Lean.collectAxioms`.

Every project declaration is a root. Each walk follows references in the entire
checked environment. Caching the names of already verified dependencies avoids
retaining reverse edges for unrelated declarations in imported libraries.

The canary below is an axiom of this file and a theorem that uses it. The check fails unless
the traversal finds that dependency, so it cannot pass by finding nothing.
-/

axiom CryptixAxiomCheck.canary : True

theorem CryptixAxiomCheck.canaryUse : True := CryptixAxiomCheck.canary

open Lean

namespace CryptixAxiomCheck

/-- The constants a constant refers to: its type, its value or proof, its constructors or its
inductive type, and its recursor rules. -/
def deps : ConstantInfo → Array Name
  | .axiomInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo v => v.type.getUsedConstants
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.type.getUsedConstants ++ v.rules.toArray.flatMap (·.rhs.getUsedConstants)
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray

/-- The axioms the checked libraries may use. -/
def allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The checked libraries, as module-name prefixes. -/
def libraries : Array Name := #[`Cryptix, `CryptixProofs]

/-- Follow one declaration through the checked environment. Only a successful
walk may extend `clean`: constructors and their inductive types can form cycles,
so a partially visited declaration cannot yet be shared with another root. -/
def scan (kenv : Kernel.Environment) (clean : Std.HashSet Name) (root : Name) :
    Except Name (Std.HashSet Name × Array Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut pending := #[root]
  let mut forbidden := #[]
  while h : pending.size > 0 do
    let n := pending.back
    pending := pending.pop
    if clean.contains n || seen.contains n then continue
    seen := seen.insert n
    let some c := kenv.constants.find? n | throw n
    if c matches .axiomInfo _ then
      unless allowed.contains n do forbidden := forbidden.push n
    for d in deps c do
      unless clean.contains d || seen.contains d do pending := pending.push d
  return (seen, forbidden)

end CryptixAxiomCheck

open CryptixAxiomCheck in
run_meta do
  let env ← getEnv
  -- A warm cache may contain modules outside either umbrella. Require every
  -- tracked library source here, independently of the available object files.
  let files ← IO.Process.run { cmd := "git", args := #["-C", "..", "ls-files",
    "--error-unmatch", "--", "Cryptix.lean", "Cryptix/*.lean",
    "Proofs/CryptixProofs.lean", "Proofs/CryptixProofs/*.lean"] }
  let mut tracked := 0
  for path in files.splitOn "\n" do
    unless path.endsWith ".lean" do continue
    let name := (((path.dropPrefix "Proofs/").dropEnd 5).toString.replace "/" ".").toName
    unless env.header.moduleNames.contains name do
      throwError "axiom check: missing tracked module {name}"
    tracked := tracked + 1
  IO.println s!"axiom check: all {tracked} tracked library modules imported"
  -- A dropped umbrella import would otherwise silently reduce audit coverage.
  for m in [`CryptixProofs.CertiFRI.Audit128.CompleteFinalFixtures,
            `CryptixProofs.CertiFRI.Audit128.CompactCheckedFixtures,
            `CryptixProofs.CertiFRI.Audit128.ZkCompactCheckedFixtures,
            `CryptixProofs.CertiWHIR.Exec.WhirVerScheduleSound,
            `CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushCerts,
            `CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushSound,
            `CryptixProofs.CertiWHIR.Exec.TraceExtract.ProductionDag,
            `CryptixProofs.CertiWHIR.Exec.TraceExtract,
            `CryptixProofs.CertiWHIR.Exec.ProductionTrace] do
    unless env.header.moduleNames.contains m do
      throwError "axiom check: missing required module {m}"
  let kenv := env.checked.get
  let .ok (_, canaryDeps) := scan kenv {} ``CryptixAxiomCheck.canaryUse
    | throwError "axiom check: canary traversal encountered a missing declaration"
  unless canaryDeps.contains ``CryptixAxiomCheck.canary do
    throwError "axiom check: the canary dependency was not found; the traversal is broken"
  let mut clean : Std.HashSet Name := {}
  let mut mods := 0
  let mut consts := 0
  let mut thms := 0
  let mut dirty : Array (Name × Name × Array Name) := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless libraries.any (·.isPrefixOf m) do continue
    mods := mods + 1
    for c in md.constants do
      consts := consts + 1
      if c matches .thmInfo _ then thms := thms + 1
      if clean.contains c.name then continue
      match scan kenv clean c.name with
      | .error n => throwError "axiom check: missing declaration {n} reachable from {c.name}"
      | .ok (seen, axs) =>
        -- Only a completely clean traversal may populate the shared cache.
        -- A later root reaching a dirty node must still report all its axioms.
        if axs.isEmpty then
          for n in seen do clean := clean.insert n
        else
          dirty := dirty.push (m, c.name, axs)
  IO.println s!"axiom check: {mods} modules, {consts} constants ({thms} theorems) of {libraries.toList}"
  IO.println s!"axiom check: {clean.size} declarations verified in the transitive closure, allowed axioms {allowed.toList}"
  for (m, n, axs) in dirty do
    IO.println s!"  {m}: {n} depends on {axs.toList}"
  if mods == 0 then
    throwError "axiom check: no module of {libraries.toList} is imported"
  unless dirty.isEmpty do
    throwError "axiom check: {dirty.size} constants depend on axioms outside {allowed.toList}"
  IO.println "axiom check: passed"

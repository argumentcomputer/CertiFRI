import CertiFriTest.Stark.ZkVector

/-!
# `certifri-zk-diff`: the `v6-zk` verifier against multi-stark

`lake exe certifri-zk-diff <vector.json> ...` runs `CertiFriTest.Stark.Zk.checks`
on each vector written by `CertiFriTest/vectors/stark_zk` (the honest proof is
accepted, the derived challenges and configuration are multi-stark's, and every
named tamper gets multi-stark's verdict), prints one line per check, the parts
of the verifier that reject each tampered proof, and the mean time of the
honest verification over five runs, and exits with status 1 if any check
fails.
-/

open CertiFri.P3 CertiFriTest.Stark.Zk

/-- The names of the parts of `diagnose` that fail. -/
def failing (v : ZkVector) : List String :=
  (diagnose v).filterMap fun (name, ok) => if ok then none else some name

def main (args : List String) : IO UInt32 := do
  let mut failures : Nat := 0
  for path in args do
    let text ← IO.FS.readFile path
    match parseZkVector text with
    | .error e =>
      IO.eprintln s!"{path}: parse error: {e}"
      failures := failures + 1
    | .ok v =>
      let t0 ← IO.monoNanosNow
      let mut ok := true
      for i in [0:5] do
        let r ← IO.lazyPure fun _ =>
          accepts v (if i == 5 then #[] else v.claims) v.proof
        ok := ok && r
      let t1 ← IO.monoNanosNow
      IO.println s!"{v.name}: honest proof accepted = {ok} (mean {(t1 - t0) / 5000} us over 5 runs)"
      let results := checks v
      for (name, b) in results do
        let why :=
          if name.startsWith "tamper:" then
            let (c, p) := tamper (name.drop 7).toString v.claims v.proof
            s!"  [rejected by: {failing { v with claims := c, proof := p }}]"
          else ""
        IO.println s!"  {if b then "ok  " else "FAIL"} {name}{why}"
        if !b then failures := failures + 1
      if !ok then
        for (name, b) in diagnose v do
          IO.println s!"    diagnose {name}: {b}"
      IO.println s!"  {results.length} checks, {(results.filter (!·.2)).length} failed"
  IO.println s!"total failures: {failures}"
  return if failures == 0 then 0 else 1

#!/usr/bin/env bash
# Writes an audit file of signature locks: for every constant named in NAMES (one fully qualified
# name per line), a `#guard_msgs in #check @name` of its statement, or for a predicate or an
# inductive type a `#guard_msgs in #print name` of its body. The expected messages are produced by
# running the same commands in the same scope (`namespace Cryptix.CertiFRI.Audit128`), so the file builds
# exactly when no locked statement has changed. Run from anywhere; needs the modules built.
# Statements print with deep terms shown (`pp.deepTerms`) and an unlimited step budget, so a lock
# fixes the whole statement; the only elisions left are proof terms (`pp.proofs` is off, so that a
# lock does not depend on how a proof is written), which scripts/check-locks.sh checks.
#
#   scripts/gen-locks.sh [--axioms] OUT.lean NAMES HEADER Module...
#
# With `--axioms`, every lock is followed by a pin of the constant's axioms (`#print axioms`).
# HEADER is a file holding the module docstring (with its `/-!` and `-/`); Module... are the
# imports of OUT.lean.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
axioms=false
if [ "${1:-}" = "--axioms" ]; then axioms=true; shift; fi
[ $# -ge 4 ] || { echo "usage: scripts/gen-locks.sh [--axioms] OUT.lean NAMES HEADER Module..." >&2; exit 2; }
out=$(realpath -m "$1"); names=$2; header=$3; shift 3
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
gen=$work/Gen.lean
{
  for m in "$@"; do echo "import $m"; done
  echo
  echo "namespace Cryptix.CertiFRI.Audit128"
  echo
  echo "set_option pp.deepTerms true"
  echo "set_option pp.maxSteps 10000000"
  echo
  echo "open Lean Elab Command in"
  echo "run_cmd do"
  echo "  let names : Array String := #["
  grep -v '^[[:space:]]*$' "$names" | sed 's/.*/    "&",/'
  echo "  ]"
  echo "  let withAxioms := $axioms"
  cat <<'EOF'
  let capture (s : String) (cmd : Syntax) : CommandElabM String := do
    modify fun st => { st with messages := {} }
    elabCommand cmd
    let msgs := (← get).messages.toList
    modify fun st => { st with messages := {} }
    let mut strs : List String := []
    for msg in msgs do
      let mut str ← msg.data.toString
      unless msg.caption == "" do str := msg.caption ++ ":\n" ++ str
      if !("\n".isPrefixOf str) then str := " " ++ str
      match msg.severity with
      | .information => str := "info:" ++ str
      | .warning => str := "warning:" ++ str
      | .error => throwError "{s}: {str}"
      if str.isEmpty || str.back != '\n' then str := str ++ "\n"
      strs := strs ++ [str]
    let res := ("---\n".intercalate strs).trimAscii.copy
    if (res.splitOn "-/").length > 1 then throwError "{s}: message contains a comment terminator"
    return res.replace "⏎\n" "⏎⏎\n" |>.replace "\t\n" "\t⏎\n" |>.replace " \n" " ⏎\n"
  let mut out := ""
  for s in names do
    let n := s.toName
    let some ci := (← getEnv).find? n | throwError "unknown constant {s}"
    let body ← match ci with
      | .defnInfo d => liftTermElabM <|
          Meta.forallTelescopeReducing d.type fun _ b => pure (b == .sort .zero)
      | .inductInfo _ => pure true
      | _ => pure false
    let id := mkIdent n
    let res ← capture s (← if body then `(command| #print $id) else `(command| #check @$id))
    let cmdStr := if body then s!"#print {s}" else s!"#check @{s}"
    out := out ++ s!"/--\n{res}\n-/\n#guard_msgs in\n{cmdStr}\n\n"
    if withAxioms then
      let ax ← capture s (← `(command| #print axioms $id))
      out := out ++ s!"/--\n{ax}\n-/\n#guard_msgs (whitespace := lax) in\n#print axioms {s}\n\n"
EOF
  echo "  IO.FS.writeFile \"$work/body\" out"
  echo
  echo "end Cryptix.CertiFRI.Audit128"
} > "$gen"
cd "$root/Proofs"
lake env lean "$gen"
{
  for m in "$@"; do echo "import $m"; done
  echo
  cat "$header"
  echo
  echo "namespace Cryptix.CertiFRI.Audit128"
  echo
  echo "set_option pp.deepTerms true"
  echo "set_option pp.maxSteps 10000000"
  echo
  cat "$work/body"
  echo "end Cryptix.CertiFRI.Audit128"
} > "$out"
echo "wrote $out ($(grep -c '^#guard_msgs' "$out") locks)"

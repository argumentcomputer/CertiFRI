#!/usr/bin/env bash
# Fails if a tracked `.lean` file of the verifier, the Plonky3 instantiation, the tests or the
# proofs uses, in code (comments, docstrings and string literals do not count), one of
# `maxHeartbeats`, `synthInstance.max…`, `native_decide`, `sorry` or `implemented_by`. Every proof
# elaborates within the default heartbeat and instance-search budgets, and every theorem is checked
# by the kernel against the code that runs. scripts/option-allow.txt may exempt a `path: token`
# pair, each with the reason on the line above it; it is empty when nothing is exempt.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
allow=$root/scripts/option-allow.txt
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$root"
git ls-files -z -- 'CertiFri*.lean' 'CertiFri/*.lean' 'CertiFriP3/*.lean' 'CertiFriTest/*.lean' \
    'Proofs/*.lean' |
  LC_ALL=C xargs -0 -r awk -f "$root/scripts/check-options.awk" > "$work/found"
{ [ -e "$allow" ] && sed -e 's/#.*//' -e 's/^[[:space:]]*//' -e 's/[[:space:]]*$//' "$allow" |
    grep -v '^$' || true; } | sort -u > "$work/allowed"
awk -F': ' -v allow="$work/allowed" '
  BEGIN { while ((getline l < allow) > 0) ok[l] = 1 }
  { split($1, loc, ":"); if (!((loc[1] ": " $2) in ok)) print }' "$work/found" > "$work/bad"
if [ -s "$work/bad" ]; then
  echo "forbidden options or escapes in Lean code (see scripts/check-options.sh):"
  cat "$work/bad"
  exit 1
fi
echo "no Lean source sets maxHeartbeats or synthInstance.max* or uses native_decide, sorry or" \
  "implemented_by ($(wc -l < "$work/allowed") allowed)"

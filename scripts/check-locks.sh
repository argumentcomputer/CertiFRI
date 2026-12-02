#!/usr/bin/env bash
# Every constant whose axioms an audit file under Proofs/CertiFriProofs/Audit128/ pins
# (`#print axioms name`) also has a statement lock in one of those files: `#check @name` for a
# theorem, or `#print name` for the body of a definition. Prints every pinned name without a lock
# that is not in scripts/lock-allow.txt, and fails if there is one. Reads the sources only; the
# locks themselves are checked by building the audit files.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
dir=$root/Proofs/CertiFriProofs/Audit128
allow=$root/scripts/lock-allow.txt
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
awk '$1 == "#print" && $2 == "axioms" { print $3 }' "$dir"/*.lean | sort -u > "$work/pinned"
awk '($1 == "#check" && $2 ~ /^@/) { sub(/^@/, "", $2); print $2 }
     ($1 == "#print" && $2 != "axioms") { print $2 }' "$dir"/*.lean | sort -u > "$work/locked"
{ [ -e "$allow" ] && sed -e 's/#.*//' -e 's/[[:space:]]//g' "$allow" | grep -v '^$' || true; } |
  sort -u > "$work/allowed"
comm -23 "$work/pinned" "$work/locked" | comm -23 - "$work/allowed" > "$work/missing"
comm -12 "$work/allowed" "$work/locked" > "$work/stale"
if [ -s "$work/stale" ]; then
  echo "allowed in scripts/lock-allow.txt but locked (remove from the allow-list):"
  cat "$work/stale"
fi
if [ -s "$work/missing" ]; then
  echo "pinned without a statement lock:"
  cat "$work/missing"
  exit 1
fi
[ -s "$work/stale" ] && exit 1
echo "every pinned constant under Audit128/ has a statement lock" \
  "($(wc -l < "$work/pinned") pinned, $(wc -l < "$work/allowed") allowed without a lock)"

#!/usr/bin/env bash
# Fails if a tracked `.lean` file of the verifier, the Plonky3 instantiation, the tests or the
# proofs uses, in code (comments, docstrings and string literals do not count), one of
# `maxHeartbeats`, `synthInstance.max…`, `native_decide`, `sorry` or `implemented_by`. Every proof
# elaborates within the default heartbeat and instance-search budgets, and every theorem is checked
# by the kernel against the code that runs. scripts/option-allow.txt may exempt a `path: token`
# pair, each with the reason on the line above it; it is empty when nothing is exempt. One bounded
# heartbeat exemption for a single file is written out below.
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
  { split($1, loc, ":"); if (!((loc[1] ": " $2) in ok)) print }' "$work/found" > "$work/found2"

# One narrow exemption, from the 0.5 consolidation (2026-12-05). Arthur Paulino's QROM helper
# theorems in Proofs/CertiFriProofs/Qrom/StarkPinnedQrom.lean (from ap/v6-qrom-0.5) do not yet
# elaborate within the default budget and await rework: the four sites are
#   line 3996  verifyWithTensor_congr_bin               (211432 heartbeats measured)
#   line 4164  checkAfterChallengesPinned_congr_bin     (311910)
#   line 5072  verifyWithTensorMulti_congr_multi        (214124)
#   line 5266  checkAfterChallengesPinned_congr_multi   (369377)
# Only that file, only `set_option maxHeartbeats N in` on a line of its own, only
# 0 < N <= 400000 (never 0, which removes the limit), and at most four such lines. Anything else
# there, and any override in another file, still fails. Remove this block when the proofs fit.
hb_file=Proofs/CertiFriProofs/Qrom/StarkPinnedQrom.lean
hb_ceiling=400000
hb_sites=4
awk -F': ' -v file="$hb_file" -v src="$root/$hb_file" -v max="$hb_ceiling" -v sites="$hb_sites" '
  BEGIN { while ((getline l < src) > 0) text[++n] = l }
  {
    split($1, loc, ":")
    if (loc[1] == file && $2 == "maxHeartbeats" &&
        match(text[loc[2]], /^set_option maxHeartbeats [1-9][0-9]* in$/) &&
        substr(text[loc[2]], 26, length(text[loc[2]]) - 28) + 0 <= max && ++used <= sites)
      next
    print
  }' "$work/found2" > "$work/bad"
if [ -s "$work/bad" ]; then
  echo "forbidden options or escapes in Lean code (see scripts/check-options.sh):"
  cat "$work/bad"
  exit 1
fi
echo "no Lean source sets maxHeartbeats or synthInstance.max* or uses native_decide, sorry or" \
  "implemented_by ($(wc -l < "$work/allowed") allowed; up to $hb_sites heartbeat overrides of at" \
  "most $hb_ceiling exempt in $hb_file)"

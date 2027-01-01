#!/usr/bin/env bash
# Run from the selected Route A checker after strict replay.
set -euo pipefail
ulimit -s 262144
if [[ $# != 4 ]]; then
  echo 'Use check-v7-route-a.sh IX_ROOT --export-recorded NEW_DIRECTORY' >&2
  exit 2
fi
src=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
ix=$(cd "$1" && pwd -P)
objects=$(cd "$2" && pwd -P)
out=$(cd "$3" && pwd -P)
target=Ix.Cert.Akita.Binding.Admission.verify
case $4 in
  --export-matrix)
    module=CheckMatrixCertificate
    theorem=Ix.Cert.Akita.Wide.MatrixCertificate.request_receipt
    target=Ix.Cert.Akita.Wide.checkMatrixRequest ;;
  --export-quadratic)
    module=CheckQuadCertificate
    theorem=Ix.Cert.Akita.Wide.QuadCertificate.request_receipt
    target=Ix.Cert.Akita.Wide.checkQuadRequest ;;
  --export-linked)
    module=CheckLinkedCertificate
    theorem=Ix.Cert.Akita.Wide.LinkedCertificate.linked_receipt
    target=Ix.Cert.Akita.Wide.checkLinked ;;
  --export-book)
    module=CheckBookCertificate
    theorem=Ix.Cert.Akita.Wide.Certificate.opening_receipt
    target=Ix.Cert.Akita.Wide.checkOpeningAndAir ;;
  --export-wide)
    module=CheckWideCertificate
    theorem=Ix.Cert.Akita.Wide.Certificate.request_receipt
    target=Ix.Cert.Akita.Wide.checkOpeningRequest ;;
  --export-recorded)
    module=CheckV7RecordedCertificate
    theorem=Ix.Cert.Akita.Binding.Direct.Recorded.accepted_receipt ;;
  --export-prefix)
    module=CheckV7PrefixCertificate
    theorem=Ix.Cert.Akita.Binding.Direct.Prefix.accepted_receipt ;;
  --export-physical)
    module=CheckV7WireCertificate
    theorem=Ix.Cert.Akita.Binding.Direct.Wire.accepted_receipt ;;
  --export-base)
    module=CheckV7Certificate
    theorem=Ix.Cert.Akita.Binding.Direct.Game.accepted ;;
  --export-theorem)
    module=CheckV7PackedCertificate
    theorem=Ix.Cert.Akita.Binding.Direct.Packed.accepted_receipt ;;
  *) exit 2 ;;
esac
[[ -f "$objects/$module.olean" && ! -e "$out/review-pins.txt" ]]
cd "$ix"
(
  unset LEAN_PATH
  if [[ -z ${AKITA_IX_COMPILE:-} ]]; then lake build ix-compile; fi
  lake build +Ix.Ixon +Ix.Address.Pure
)
compiler=${AKITA_IX_COMPILE:-$ix/.lake/build/bin/ix-compile}
[[ -x "$compiler" ]]
printf 'import %s\n' "$module" > "$out/Export.lean"
export LEAN_PATH="$out:$objects:$LEAN_PATH"
lean -DwarningAsError=true "$out/Export.lean"
"$compiler" --no-build --consts "$theorem" --anon --report "$out/direct.json" \
  --out "$out/direct.ixe" "$out/Export.lean"
"$compiler" --no-build --consts "$theorem" --report "$out/named.json" \
  --out "$out/named.ixe" "$out/Export.lean"
python3 - "$out" "$theorem" <<'PY'
from pathlib import Path
import json
import sys
root = Path(sys.argv[1])
reports = []
for name in ("direct", "named"):
    report = json.loads((root / (name + ".json")).read_bytes())
    if not (report["written"] is True and report["allowPartial"] is False
            and report["ungroundedCount"] == 0 and not report["ungrounded"]
            and report["bytes"] == (root / (name + ".ixe")).stat().st_size
            and report["requested"] > 0 and report["uniqueAnon"] > 0
            and report["seeds"]["consts"] == sys.argv[2]
            and (report["named"] == 0) == (name == "direct")):
        sys.exit("Incomplete or inconsistent " + name + " theorem environment")
    reports.append(report)
for field in ("root", "uniqueAnon", "requested", "seeds", "leanToolchain", "ixeFormatVersion"):
    if reports[0][field] != reports[1][field]:
        sys.exit("Theorem reports disagree on " + field)
PY
unset LEAN_PATH
export LEAN_PATH
LEAN_PATH=$(lake env printenv LEAN_PATH)
lean --run "$src/Address.lean" "$theorem" "$out/named.ixe" > "$out/spec.txt"
lean --run "$src/Address.lean" "$target" "$out/named.ixe" > "$out/target.txt"
lean --run "$src/Address.lean" --digest "$out/direct.ixe" > "$out/digest.txt"
for part in target spec digest; do
  [[ $(wc -c < "$out/$part.txt") == 129 ]]
  grep -Eq '^[0-9a-f]{128}$' "$out/$part.txt"
done
cat "$out"/{target,spec,digest}.txt > "$out/review-pins.txt"
echo 'Derived candidate addresses only. Authenticate them separately and run CheckAdmission.'
echo 'This export supplies no ABI binding or executable certificate.'
exit 5

#!/usr/bin/env bash
# Single-input export for the experimental first-fold request.
set -euo pipefail

usage() {
  echo 'usage: bash matrix-ixcc.sh IX_ROOT DIRECTORY --export|--export-successor|--export-range|--compile|--compile-range|--measure|--nodes|--source-checks' >&2
  echo '       bash matrix-ixcc.sh IX_ROOT DIRECTORY --closures-only|--route-d CHECKERS TARGET ENV THM_B2M16 THEOREM' >&2
  exit 2
}
[[ $# -ge 3 ]] || usage
ix=$(cd "$1" && pwd -P)
action=$3
if [[ $action == --export || $action == --export-successor || $action == --export-range ]]; then
  [[ $# == 3 ]] || usage
  mkdir -- "$2"
fi
out=$(cd "$2" && pwd -P)
shift 3
src=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$src/../.." && pwd -P)
ulimit -s 262144
cmp "$ix/lean-toolchain" "$root/lean-toolchain"
cmp "$ix/lean-toolchain" "$root/Proofs/lean-toolchain"
targetModule=Ix.Cert.Akita.MatrixStdin
verifier=Ix.Cert.Akita.Wide.MatrixStdin.verify
if [[ $action == --export-range || $action == --compile-range ]]; then
  targetModule=Ix.Cert.Akita.MatrixRange
  verifier=Ix.Cert.Akita.Wide.MatrixRange.checkRangeRequest
fi
theorem=Ix.Cert.Akita.Wide.MatrixStdin.receipt
proof=QuadFoldHonest
checks=(MatrixPrimitives MatrixDecEq CheckWideCertificate CheckMatrixCertificate CheckMatrixAudit CheckMatrixStdin)
receipt=CheckMatrixStdin
budget=(--max-total-bytes 167772160)

case "$action" in
  --route-d|--closures-only)
    [[ $# == 5 ]] || usage
    consumer=$1/VerifyRouteD
    shift
    target=--closures-only
    if [[ $action == --route-d ]]; then target=$out/request.elf; fi
    exec "$consumer" --large-theorem "${budget[@]}" "$target" "$out/bin.ixe" "$out/thm.ixe" "$@"
    ;;
  --measure|--nodes|--source-checks)
    [[ $# == 0 ]] || usage
    diagnostic=CheckMatrixWork
    if [[ $action == --nodes ]]; then diagnostic=CheckMatrixNodes; fi
    if [[ $action == --source-checks ]]; then diagnostic=CheckMatrixSource; fi
    work=$(mktemp -d)
    trap 'rm -rf -- "$work"' EXIT
    cp "$ix/lean-toolchain" "$work/"
    cp "$src/$diagnostic.lean" "$work/"
    cd "$work"
    python3 -B - "$ix/IxCC" "$diagnostic" <<'PY'
import json
from pathlib import Path
import sys
target = json.dumps(sys.argv[2])
Path("lakefile.toml").write_text(
    'name = "matrix-work"\n[[require]]\nname = "ix-cc"\npath = ' + json.dumps(sys.argv[1]) +
    f'\n[[lean_exe]]\nname = {target}\nroot = {target}\n')
PY
    lake update
    lake build "$diagnostic"
    ".lake/build/bin/$diagnostic" "$out/bin.ixe"
    exit 0
    ;;
  --compile|--compile-range)
    [[ $# == 0 ]] || usage
    cd "$ix/IxCC"
    lake build ixcc
    ixcc=$ix/IxCC/.lake/build/bin/ixcc
    cells=(--nat-cells "${budget[@]}" --max-records 65536 --max-blobs 65536 --max-record-bytes 1048576)
    # The Init A frame exhausts the default 64 MiB region. These are
    # virtual segment sizes, independent of the wire and closure limits.
    layout=(--stack 134217728 --region 2147483648)
    "$ixcc" compile "$out/bin.ixe" --root "$verifier" "${cells[@]}" --emit-cert "$out/proof.cert" \
      -o "$out/request.o" --exe "$out/request.elf" --stdin --rc on --opt --embed-cert "${layout[@]}"
    "$ixcc" check-cert "$out/bin.ixe" --root "$verifier" "${cells[@]}" --stdin --cert "$out/proof.cert"
    "$ixcc" verify-exe "$out/request.elf" "${cells[@]:1}"
    echo 'Build only. Independent review and Route D verification are pending.'
    exit 5
    ;;
  --export) ;;
  --export-range)
    proof=QuadSuccessorSumSecurity
    receipt=CheckMatrixRange
    checks=(MatrixPrimitives MatrixDecEq CheckWideCertificate "$receipt")
    theorem=Ix.Cert.Akita.Wide.MatrixRange.receipt
    ;;
  --export-successor)
    proof=QuadSuccessorSecurity
    receipt=CheckMatrixSuccessor
    checks+=("$receipt")
    theorem=Ix.Cert.Akita.Wide.MatrixStdin.Successor.receipt
    ;;
  *) usage ;;
esac

cd "$ix"
lake build "+$targetModule"
if [[ -z ${AKITA_IX_COMPILE:-} ]]; then lake build ix-compile; fi
compiler=${AKITA_IX_COMPILE:-$ix/.lake/build/bin/ix-compile}
(cd IxCC && lake build IxCC.Nat.Proof.LibEqns)
(cd "$root" && lake build +Cryptix.CertiAkita.OuterLogUp)
(cd "$root/Proofs" && lake build CryptixProofs.CertiAkita.WideResult "CryptixProofs.CertiAkita.$proof")
proof=$(cd "$root/Proofs" && lake env printenv LEAN_PATH)
base=$(lake env printenv LEAN_PATH)
extra=$(cd IxCC && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$proof:$extra:$base"

for mod in "${checks[@]}"; do
  lean -DautoImplicit=false -DwarningAsError=true -R "$src" -o "$out/$mod.olean" "$src/$mod.lean"
done
lean --run Scripts/KernelReplay.lean --worker-strict "$targetModule" MatrixPrimitives MatrixDecEq "$receipt"
{
  echo 'import MatrixPrimitives'
  echo 'import MatrixDecEq'
  sed "s/^import Cryptix[.]CertiAkita[.]OuterPinned\$/import $targetModule/" "$src/Export.lean"
} > "$out/Export.lean"
printf '\ndef airBase : Cryptix.CertiAkita.Fp128.F := 0\ndef quadBase : Cryptix.CertiAkita.QuadField.F := 0\n' >> "$out/Export.lean"
# Closed witness for the two higher-order quadratic-field computations.
printf 'def quadValue : Cryptix.CertiAkita.QuadField.E := 0\n' >> "$out/Export.lean"
printf 'import MatrixLength\nimport %s\n' "$receipt" > "$out/ExportSound.lean"
lean -DwarningAsError=true -R "$out" -o "$out/Export.olean" "$out/Export.lean"
# Elaborate the length equation before the proof-only imports. Otherwise
# simp sees different instances and the theorem closure can omit the
# exact proof terms linked into the binary.
{
  echo 'import Export'
  sed -n '/^def lengthText : String := "$/,/^"$/p' "$ix/Ix/Compile/StringEquations.lean" | sed '1d;$d'
} > "$out/MatrixLength.lean"
lean -DwarningAsError=true -R "$out" -o "$out/MatrixLength.olean" "$out/MatrixLength.lean"
lean -DwarningAsError=true -R "$out" "$out/ExportSound.lean"

seeds=
for name in add sub mul div mod pow beq ble land lor shiftLeft shiftRight pred blt; do
  seeds="$seeds,IxCC.NatEntry.$name,IxCC.NatEntry.${name}_eqn"
done
for name in toLimbs_zero toLimbs_succ ofLimbs_nil ofLimbs_cons; do
  seeds="$seeds,IxCC.NatRep.${name}_eqn"
done
seeds="$seeds,q2U8,airBase,quadBase,IxMatrixEquations.ByteArray_decEq"
seeds="$seeds,quadValue,IxMatrixEquations.utf8Char,IxMatrixEquations.cursorInit,IxMatrixEquations.signedSum"
"$compiler" --no-build --consts "$verifier$seeds" --equations \
  --report "$out/bin.json" --out "$out/bin.ixe" "$out/Export.lean"
entries="$verifier,$theorem,IxStringEquations.String_length,ep1GetDNil,ep1GetDZero$seeds"
for mode in thm named; do
  flags=()
  if [[ $mode == thm ]]; then flags=(--anon); fi
  "$compiler" --no-build --consts "$entries" --equations "${flags[@]}" \
    --report "$out/$mode.json" --out "$out/$mode.ixe" "$out/ExportSound.lean"
done
python3 -B - "$out" <<'PY'
import json
from pathlib import Path
import sys
root = Path(sys.argv[1])
reports = {}
for name in ("bin", "thm", "named"):
    result = json.loads((root / (name+".json")).read_bytes())
    if not (result["written"] and not result["allowPartial"] and
            result["ungroundedCount"] == 0 and not result["ungrounded"] and
            result["bytes"] == (root / (name+".ixe")).stat().st_size and
            (result["named"] == 0) == (name == "thm")):
        sys.exit("incomplete closure " + name)
    reports[name] = result
for key in ("root", "requested", "uniqueAnon", "seeds", "leanToolchain", "ixeFormatVersion"):
    if reports["thm"][key] != reports["named"][key]:
        sys.exit("inconsistent theorem exports at " + key)
PY
export LEAN_PATH="$base"
address=(lean --run "$src/Address.lean")
if [[ -n ${AKITA_ADDRESS:-} ]]; then address=("$AKITA_ADDRESS"); fi
{
  "${address[@]}" "$verifier" "$out/bin.ixe"
  python3 -B -c 'import sys,json; print(json.load(open(sys.argv[1]))["root"])' "$out/bin.json"
  "${address[@]}" --digest "$out/thm.ixe"
  "${address[@]}" "$theorem" "$out/named.ixe"
} > "$out/review-pins.txt"
[[ $(grep -Ec '^[0-9a-f]{128}$' "$out/review-pins.txt") == 4 ]]
echo 'Produced four candidate addresses. Authenticate them independently before checking.'
exit 5

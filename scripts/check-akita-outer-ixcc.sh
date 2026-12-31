#!/usr/bin/env bash
# Opt-in IxCC client for the public product sum. The four pins used in
# verification must come from an independently authenticated source.
set -euo pipefail
usage() {
  echo "usage: $0 IX_ROOT (--build | --derive-pins | (--closures-only | --route-d) TARGET ENV THM_B2M16 THEOREM)" >&2
  exit 2
}
[[ $# -ge 2 ]] || usage
ixroot=$(cd "$1" && pwd -P)
mode=$2
shift 2
case "$mode" in
  --build|--derive-pins) [[ $# == 0 ]] || usage ;;
  --closures-only|--route-d) [[ $# == 4 ]] || usage ;;
  *) usage ;;
esac
ulimit -s 262144
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
src=$root/scripts/akita-ixcc
work=$root/.lake/akita-outer-ixcc
mkdir -p "$work"
cmp "$root/lean-toolchain" "$ixroot/lean-toolchain"
budget=(--max-total-bytes "$((160 * 1024 * 1024))")
if [[ $mode == --route-d || $mode == --closures-only ]]; then
  elf=$work/verify
  if [[ $mode == --closures-only ]]; then elf=--closures-only; fi
  cd "$ixroot/IxCC"
  lake build +IxCCCorrect.Ep1Bridge.CellsShipped
  exec lake env lean --run tools/VerifyRouteD.lean "${budget[@]}" \
    "$elf" "$work/bin.ixe" "$work/thm.ixe" "$@"
fi
cd "$root"
lake build --wfail Cryptix.CertiAkita.OuterPinned CryptixTest.CertiAkita.OuterPinned
local_path=$(lake env printenv LEAN_PATH)
cd "$ixroot"
lake build ix-compile
lake -d IxCC build ixcc IxCC.Nat.Proof.LibEqns
ix=$ixroot/.lake/build/bin/ix-compile
ixcc=$ixroot/IxCC/.lake/build/bin/ixcc
base=$(lake env printenv LEAN_PATH)
extra=$(cd IxCC && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$local_path:$extra:$base"
verifier=Cryptix.CertiAkita.OuterPinned.verify
theorem=Cryptix.CertiAkita.OuterPinned.accepts
seeds=
for name in add sub mul div mod pow beq ble land lor shiftLeft shiftRight pred blt; do
  seeds="$seeds,IxCC.NatEntry.$name,IxCC.NatEntry.${name}_eqn"
done
for name in toLimbs_zero toLimbs_succ ofLimbs_nil ofLimbs_cons; do
  seeds="$seeds,IxCC.NatRep.${name}_eqn"
done
seeds="$seeds,q2U8"
lean -DwarningAsError=true -R "$src" -o "$work/Export.olean" "$src/Export.lean"
lean -DwarningAsError=true -R "$src" "$src/ExportSound.lean"
"$ix" --no-build --consts "$verifier$seeds" --equations \
  --report "$work/bin.json" --out "$work/bin.ixe" "$src/Export.lean"
entries="$verifier,$theorem,ep1GetDNil,ep1GetDZero$seeds"
"$ix" --no-build --consts "$entries" --equations --anon \
  --out "$work/thm.ixe" "$src/ExportSound.lean"
if [[ $mode == --derive-pins ]]; then
  "$ix" --no-build --consts "$entries" --equations --out "$work/named.ixe" "$src/ExportSound.lean"
  export LEAN_PATH="$base"
  {
    lean --run "$src/Address.lean" "$verifier" "$work/bin.ixe"
    python3 -c 'import sys,json; print(json.load(open(sys.argv[1]))["root"])' "$work/bin.json"
    lean --run "$src/Address.lean" --digest "$work/thm.ixe"
    lean --run "$src/Address.lean" "$theorem" "$work/named.ixe"
  } > "$work/review-pins.txt"
  echo "Candidate pins for independent review only"
  cat "$work/review-pins.txt"
  exit 5
fi
cd IxCC
cells=(--nat-cells "${budget[@]}" --max-records 65536 --max-blobs 65536 --max-record-bytes 1048576)
"$ixcc" compile "$work/bin.ixe" --root "$verifier" "${cells[@]}" --emit-cert "$work/proof.cert" \
  -o "$work/verify.o" --exe "$work/verify" --stdin --rc on --opt --embed-cert
"$ixcc" check-cert "$work/bin.ixe" --root "$verifier" "${cells[@]}" --stdin --cert "$work/proof.cert"
"$ixcc" verify-exe "$work/verify" "${cells[@]:1}"
echo "Build only. Use --route-d with independently reviewed pins." >&2
exit 5

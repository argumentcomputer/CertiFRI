#!/usr/bin/env bash
# Opt-in IxCC client for the public product, GKR, AIR and paired examples. The four pins used in
# verification must come from an independently authenticated source.
set -euo pipefail
usage() {
  echo "usage: $0 IX_ROOT [--gkr-v2|--air|--paired|--paired-public|--paired-checked] (--build | --derive-pins | (--closures-only | --route-d) TARGET ENV THM_B2M16 THEOREM)" >&2
  exit 2
}
[[ $# -ge 2 ]] || usage
ixroot=$(cd "$1" && pwd -P)
shift
profile=product
case "$1" in
  --gkr-v2) profile=gkr; shift ;;
  --air) profile=air; shift ;;
  --paired) profile=paired; shift ;;
  --paired-public) profile=paired-public; shift ;;
  --paired-checked) profile=paired-checked; shift ;;
esac
[[ $# -ge 1 ]] || usage
mode=$1
shift
case "$mode" in
  --build|--derive-pins) [[ $# == 0 ]] || usage ;;
  --closures-only|--route-d) [[ $# == 4 ]] || usage ;;
  *) usage ;;
esac
ulimit -s 262144
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
src=$root/scripts/akita-ixcc
if [[ $profile == paired-checked ]]; then
  work=$root/.lake/akita-ground-ixcc
  module=Cryptix.CertiAkita.PairedCheckedBytes
  test_module=CryptixTest.CertiAkita.PairedPublicCert
  target=Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes
elif [[ $profile == paired-public ]]; then
  work=$root/.lake/akita-public-ixcc
  module=Cryptix.CertiAkita.PairedPublicBytes
  test_module=CryptixTest.CertiAkita.PairedPublic
  target=Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.Bytes
elif [[ $profile == paired ]]; then
  work=$root/.lake/akita-paired-ixcc
  module=Cryptix.CertiAkita.PairedPinned
  test_module=CryptixTest.CertiAkita.PairedFold
  target=Cryptix.CertiAkita.OuterAir.Paired.Pinned
elif [[ $profile == air ]]; then
  work=$root/.lake/akita-air-ixcc
  module=Cryptix.CertiAkita.AirExample
  test_module=CryptixTest.CertiAkita.Air
  target=Cryptix.CertiAkita.OuterAir.Example
elif [[ $profile == gkr ]]; then
  work=$root/.lake/akita-gkr-ixcc
  module=Cryptix.CertiAkita.OuterV2Pinned
  test_module=CryptixTest.CertiAkita.OuterV2
  target=Cryptix.CertiAkita.OuterGkr.V2.Pinned
else
  work=$root/.lake/akita-outer-ixcc
  module=Cryptix.CertiAkita.OuterPinned
  test_module=CryptixTest.CertiAkita.OuterPinned
  target=$module
fi
mkdir -p "$work"
cmp "$root/lean-toolchain" "$ixroot/lean-toolchain"
budget=(--max-total-bytes "$((160 * 1024 * 1024))")
if [[ $mode == --route-d || $mode == --closures-only ]]; then
  elf=$work/verify
  if [[ $mode == --closures-only ]]; then elf=--closures-only; fi
  cd "$ixroot/IxCC"
  lake build +IxCCCorrect.Ep1Bridge.CellsShipped
  if [[ $profile == paired-checked ]]; then
    exec lake env lean --run "$src/CheckPublic.lean" \
      "$elf" "$work/bin.ixe" "$work/thm.ixe" "$@"
  fi
  exec lake env lean --run tools/VerifyRouteD.lean "${budget[@]}" \
    "$elf" "$work/bin.ixe" "$work/thm.ixe" "$@"
fi
cd "$root"
lake build --wfail "$module" "$test_module"
# Share the list equations and byte witness across all profiles.
sed "s/^import Cryptix\.CertiAkita\.OuterPinned$/import $module/" "$src/Export.lean" > "$work/Export.lean"
if [[ $profile == air || $profile == paired* ]]; then
  printf '\n-- Closed field witness for the public setup sampler.\ndef airBase : Cryptix.CertiAkita.Fp128.F := 0\n' >> "$work/Export.lean"
fi
if [[ $profile == paired-checked ]]; then
  # Mathlib stays on the theorem side. Export the entry point alone
  # before importing the file containing its conditional reduction.
  (cd Proofs && lake build CryptixProofs.CertiAkita.PairedCheckedEp1)
  printf 'import Export\nimport CryptixProofs.CertiAkita.PairedCheckedEp1\n' > "$work/ExportSound.lean"
  local_path=$(cd Proofs && lake env printenv LEAN_PATH)
else
  cp "$src/ExportSound.lean" "$work/ExportSound.lean"
  local_path=$(lake env printenv LEAN_PATH)
fi
cd "$ixroot"
lake build ix-compile
# Candidate addresses require the export equations. Only --build invokes ixcc.
compiler=()
if [[ $mode == --build ]]; then compiler=(ixcc); fi
lake -d IxCC build "${compiler[@]}" IxCC.Nat.Proof.LibEqns
ix=$ixroot/.lake/build/bin/ix-compile
ixcc=$ixroot/IxCC/.lake/build/bin/ixcc
base=$(lake env printenv LEAN_PATH)
extra=$(cd IxCC && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$local_path:$extra:$base"
verifier=$target.verify
theorem=$target.accepts
if [[ $profile == paired-checked ]]; then theorem=$target.sound_ep1; fi
seeds=
for name in add sub mul div mod pow beq ble land lor shiftLeft shiftRight pred blt; do
  seeds="$seeds,IxCC.NatEntry.$name,IxCC.NatEntry.${name}_eqn"
done
for name in toLimbs_zero toLimbs_succ ofLimbs_nil ofLimbs_cons; do
  seeds="$seeds,IxCC.NatRep.${name}_eqn"
done
seeds="$seeds,q2U8"
if [[ $profile == air || $profile == paired* ]]; then seeds="$seeds,airBase"; fi
lean -DwarningAsError=true -R "$work" -o "$work/Export.olean" "$work/Export.lean"
lean -DwarningAsError=true -R "$work" "$work/ExportSound.lean"
"$ix" --no-build --consts "$verifier$seeds" --equations \
  --report "$work/bin.json" --out "$work/bin.ixe" "$work/Export.lean"
entries="$verifier,$theorem,ep1GetDNil,ep1GetDZero$seeds"
"$ix" --no-build --consts "$entries" --equations --anon \
  --out "$work/thm.ixe" "$work/ExportSound.lean"
if [[ $mode == --derive-pins ]]; then
  "$ix" --no-build --consts "$entries" --equations --out "$work/named.ixe" "$work/ExportSound.lean"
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

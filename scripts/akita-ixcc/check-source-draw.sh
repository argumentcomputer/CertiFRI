#!/usr/bin/env bash
# Check two first draws and, when requested, the full prefix budget.
set -euo pipefail
ulimit -s 262144
if [[ $# != 2 && ! ( $# == 3 && $3 == --prefix ) ]]; then
  printf 'usage: %s IX_ROOT AGGREGATION_V7_KEY [--prefix]\n' "$0" >&2
  exit 2
fi
src=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$src/../.." && pwd -P)
ix=$(cd "$1" && pwd -P)
key=$(realpath "$2")
cmp "$root/lean-toolchain" "$ix/lean-toolchain"
cmp "$root/Proofs/lean-toolchain" "$ix/lean-toolchain"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
targets=(CryptixProofs.CertiAkita.V7PhysicalWindowBatch CryptixProofs.CertiAkita.V7PhysicalReceipt)
if [[ $# == 3 ]]; then
  targets+=(CryptixProofs.CertiAkita.V7MainPriceCheck CryptixProofs.CertiAkita.V7RecoverPort)
fi
(cd "$root/Proofs" && lake build "${targets[@]}") >&2
(cd "$ix" && lake build +Ix.Cert.Akita.Admission) >&2
proofs=$(cd "$root/Proofs" && lake env printenv LEAN_PATH)
host=$(cd "$ix" && lake env printenv LEAN_PATH)
cd "$ix"
export LEAN_PATH="$proofs:$host"
lean -DwarningAsError=true -DautoImplicit=false --run "$src/CheckSourceDraw.lean" "$key" >"$work/lean"
python3 -B "$src/check-source-draw.py" "$key" "$ix/tools/formal-aiur.keys" >"$work/python"
diff -u "$work/python" "$work/lean"
cat "$work/lean"
if [[ $# == 3 ]]; then
  lean -DwarningAsError=true -DautoImplicit=false --run "$src/CheckSourcePrefix.lean" "$key"
fi

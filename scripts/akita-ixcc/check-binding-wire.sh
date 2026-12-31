#!/usr/bin/env bash
# Validate the v7 claim bytes, ranges and connected hash constraints against the selected Ix tree.
# Usage: scripts/akita-ixcc/check-binding-wire.sh IX_ROOT
set -euo pipefail

if [[ $# != 1 ]]; then
  printf 'usage: %s IX_ROOT\n' "$0" >&2
  exit 2
fi
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
ix=$(cd "$1" && pwd -P)
for path in Ix/Cert/Akita/BindingBytes.lean Scripts/KernelReplay.lean \
    Tests/Fixtures/Akita/fixed-c-apq2.bin; do
  if [[ ! -f "$ix/$path" ]]; then
    printf 'Missing required Ix file %s\n' "$ix/$path" >&2
    exit 2
  fi
done
if ! cmp -s "$root/Proofs/lean-toolchain" "$ix/lean-toolchain"; then
  echo 'Ix and Cryptix proofs require the same Lean toolchain.' >&2
  exit 2
fi

(cd "$ix" && lake build +Ix.Cert.Akita.BindingBytes)
(cd "$root/Proofs" && lake build CryptixProofs.CertiAkita.PairedPublicMeter \
  CryptixProofs.CertiAkita.OuterHash CryptixProofs.CertiFRI.P3.WireRoundTrip \
  Cryptix.CertiBlake2b.P3Bridge)
proof_path=$(cd "$root/Proofs" && lake env printenv LEAN_PATH)
ix_path=$(cd "$ix" && lake env printenv LEAN_PATH)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$proof_path:$ix_path"

# The CPU controls read the fixed-C fixture relative to this root.
cd "$ix"
modules=(CheckBinding CheckBindingHash CheckBindingTraceBytes CheckBindingTraceRounds
         CheckBindingTraceFeed CheckBindingTraceConnect CheckBindingTrace
         CheckBindingWireBytes CheckBindingWireRange CheckBindingWireDecode CheckBindingWireCodec
         CheckBindingWireCells CheckBindingWire CheckBindingWireTest)
for mod in "${modules[@]}"; do
  lean -DwarningAsError=true -DautoImplicit=false -R "$here" \
    -o "$work/$mod.olean" "$here/$mod.lean"
done
lean --run Scripts/KernelReplay.lean --worker-strict "${modules[@]}"

#!/usr/bin/env bash
# Verify the proof-only consumer against the selected Ix source checkout.
# Usage: scripts/akita-ixcc/check-binding.sh IX_ROOT
set -euo pipefail

if [[ $# != 1 ]]; then
  printf 'usage: %s IX_ROOT\n' "$0" >&2
  exit 2
fi
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
ix=$(cd "$1" && pwd -P)
if [[ ! -f "$ix/Ix/Cert/Akita/BindingBytes.lean" || ! -f "$ix/Scripts/KernelReplay.lean" ]]; then
  echo 'Expected an Ix checkout with the Akita binding modules and kernel replay.' >&2
  exit 2
fi
if ! cmp -s "$root/Proofs/lean-toolchain" "$ix/lean-toolchain"; then
  echo 'Ix and Cryptix proofs require the same Lean toolchain.' >&2
  exit 2
fi

# Build each side in its own package. Only the temporary proof consumers
# import both the Mathlib proofs and the Ix verifier.
(cd "$ix" && lake build +Ix.Cert.Akita.BindingBytes)
(cd "$root/Proofs" && lake build CryptixProofs.CertiAkita.PairedPublicMeter \
  CryptixProofs.CertiAkita.OuterHash CryptixProofs.CertiFRI.P3.WireRoundTrip \
  Cryptix.CertiBlake2b.P3Bridge)
proof_path=$(cd "$root/Proofs" && lake env printenv LEAN_PATH)
ix_path=$(cd "$ix" && lake env printenv LEAN_PATH)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$proof_path:$ix_path"
cd "$root/Proofs"
lean -DwarningAsError=true -DautoImplicit=false -R "$here" \
  -o "$work/CheckBinding.olean" "$here/CheckBinding.lean"
lean -DwarningAsError=true -DautoImplicit=false -R "$here" \
  -o "$work/CheckBindingHash.olean" --run "$here/CheckBindingHash.lean" \
  "$ix/Tests/Fixtures/Akita/fixed-c-apq2.bin"
cd "$ix"
lean --run Scripts/KernelReplay.lean --worker-strict CheckBinding CheckBindingHash

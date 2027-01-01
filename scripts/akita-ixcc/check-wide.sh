#!/usr/bin/env bash
# Run from Cryptix on the build host with its matching isolated Ix worktree.
set -euo pipefail
if [[ $# != 1 && ! ( $# == 3 && $2 == --export-wide ) ]]; then
  echo 'usage: bash check-wide.sh IX_ROOT [--export-wide NEW_DIRECTORY]' >&2
  exit 2
fi
src=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$src/../.." && pwd -P)
ix=$(cd "$1" && pwd -P)
[[ -f "$ix/Ix/Cert/Akita/Wide.lean" && -f "$ix/Scripts/KernelReplay.lean" ]]
cmp "$root/lean-toolchain" "$ix/lean-toolchain"
cmp "$root/Proofs/lean-toolchain" "$ix/lean-toolchain"
if [[ $# == 3 ]]; then
  mkdir -- "$3"
  out=$(cd "$3" && pwd -P)
fi
(cd "$ix" && lake build +Ix.Cert.Akita.Wide)
(cd "$root" && lake build --wfail Cryptix.CertiAkita.WideFrame)
(cd "$root/Proofs" && lake build CryptixProofs.CertiAkita.Wide{AirPrefix,Balance,Frame,Limb,Memory,Slots,Supply}Audit)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
proof_path=$(cd "$root/Proofs" && lake env printenv LEAN_PATH)
ix_path=$(cd "$ix" && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$proof_path:$ix_path"
mods=(Ix.Cert.Akita.Wide)
for file in "$root"/Cryptix/CertiAkita/Wide*.lean; do
  mod=$(basename "$file" .lean)
  mods+=("Cryptix.CertiAkita.$mod")
done
for file in "$root"/Proofs/CryptixProofs/CertiAkita/Wide*.lean; do
  mod=$(basename "$file" .lean)
  mods+=("CryptixProofs.CertiAkita.$mod")
done
for mod in CheckWideCertificate CheckWideAudit; do
  lean -DwarningAsError=true -DautoImplicit=false -R "$src" \
    -o "$work/$mod.olean" "$src/$mod.lean"
  mods+=("$mod")
done
lean --run "$ix/Scripts/KernelReplay.lean" --worker-strict "${mods[@]}"
printf 'Checked %s modules. The cross-field opening and lattice proof remain open.\n' "${#mods[@]}"
if [[ $# == 3 ]]; then
  bash "$src/export-v7-theorem.sh" "$ix" "$work" "$out" --export-wide
fi

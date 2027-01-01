#!/usr/bin/env bash
# Run on a CPU build host with the paired Ix and Cryptix worktrees.
set -euo pipefail
if [[ $# != 1 && ! ( $# == 3 && $2 == --export-book ) ]]; then
  echo 'usage: bash check-book.sh IX_ROOT [--export-book NEW_DIRECTORY]' >&2
  exit 2
fi
src=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$src/../.." && pwd -P)
ix=$(cd "$1" && pwd -P)
[[ -f "$ix/Ix/Cert/Akita/Book.lean" && -f "$ix/Scripts/KernelReplay.lean" ]]
cmp "$root/lean-toolchain" "$ix/lean-toolchain"
cmp "$root/Proofs/lean-toolchain" "$ix/lean-toolchain"
if [[ $# == 3 ]]; then
  mkdir -- "$3"
  out=$(cd "$3" && pwd -P)
fi
(cd "$ix" && lake build +Ix.Cert.Akita.Book)
(cd "$root" && lake build --wfail Cryptix.CertiAkita.BookVerify)
(cd "$root/Proofs" && lake build CryptixProofs.CertiAkita.Book{Draw,Frame,Matrix,Scan,Sum,Weights}Audit \
  CryptixProofs.CertiAkita.WideResult)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
proof_path=$(cd "$root/Proofs" && lake env printenv LEAN_PATH)
ix_path=$(cd "$ix" && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$proof_path:$ix_path"
mods=(Ix.Cert.Akita.Wide Ix.Cert.Akita.Book)
for file in "$root"/Cryptix/CertiAkita/Book*.lean; do
  mods+=("Cryptix.CertiAkita.$(basename "$file" .lean)")
done
for file in "$root"/Proofs/CryptixProofs/CertiAkita/Book*.lean; do
  mods+=("CryptixProofs.CertiAkita.$(basename "$file" .lean)")
done
for mod in CheckWideCertificate CheckBookCertificate CheckBookAudit; do
  lean -DwarningAsError=true -DautoImplicit=false -R "$src" \
    -o "$work/$mod.olean" "$src/$mod.lean"
  mods+=("$mod")
done
lean --run "$ix/Scripts/KernelReplay.lean" --worker-strict "${mods[@]}"
printf 'Checked %s modules. Cross-field binding, extraction and Route D remain open.\n' "${#mods[@]}"
if [[ $# == 3 ]]; then
  bash "$src/export-v7-theorem.sh" "$ix" "$work" "$out" --export-book
fi

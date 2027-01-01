#!/usr/bin/env bash
# Run on a CPU build host with the paired Ix and Cryptix worktrees.
set -euo pipefail
mode=Book
flag=--export-book
runtime=BookVerify
checks=(CheckWideCertificate CheckBookCertificate CheckBookAudit)
audits=(CryptixProofs.CertiAkita.Book{Draw,Frame,Matrix,Scan,Sum,Weights}Audit)
if [[ ${1:-} == --linked || ${1:-} == --quadratic || ${1:-} == --matrix ]]; then
  route=$1
  shift
  mode=Linked
  flag=--export-linked
  runtime=LinkCheck
  checks=(CheckWideCertificate CheckLinkedSecurity CheckLinkedChannel CheckLinkedCertificate CheckLinkedAudit CheckLinkedWidths)
  audits+=(CryptixProofs.CertiAkita.Link{Frame,Kernel,Mix,Residue,Wire}Audit
    CryptixProofs.CertiAkita.Link{Cube,Domain,Game,Mask,Path}Audit
    CryptixProofs.CertiAkita.LinkCoin{Address,Calls,Column,Probe,Report,Security}Audit)
  if [[ $route == --quadratic || $route == --matrix ]]; then
    mode=Quadratic
    flag=--export-quadratic
    runtime=QuadCheck
    checks=(CheckWideCertificate CheckQuadCertificate CheckQuadAudit)
    audits+=(CryptixProofs.CertiAkita.Quad{Field,Product,Wire,Batch,Matrix,Column,Path,Security,Call}Audit)
  fi
  if [[ $route == --matrix ]]; then
    mode=MatrixRequest
    flag=--export-matrix
    runtime=QuadSuccessorProduct
    checks=(CheckWideCertificate CheckMatrixCertificate CheckMatrixAudit CheckMatrixStdin CheckMatrixSuccessor CheckMatrixRange)
    audits+=(CryptixProofs.CertiAkita.Quad{MatrixCommit,Setup,Shell,Root,Partial,Lane,Fold,Successor}Audit)
  fi
fi
if [[ $# != 1 && ! ( $# == 3 && $2 == "$flag" ) ]]; then
  echo 'usage: bash check-book.sh IX_ROOT [--export-book NEW_DIRECTORY]' >&2
  echo '       bash check-book.sh --linked IX_ROOT [--export-linked NEW_DIRECTORY]' >&2
  echo '       bash check-book.sh --quadratic IX_ROOT [--export-quadratic NEW_DIRECTORY]' >&2
  echo '       bash check-book.sh --matrix IX_ROOT [--export-matrix NEW_DIRECTORY]' >&2
  exit 2
fi
src=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$src/../.." && pwd -P)
ix=$(cd "$1" && pwd -P)
[[ -f "$ix/Ix/Cert/Akita/$mode.lean" && -f "$ix/Scripts/KernelReplay.lean" ]]
cmp "$root/lean-toolchain" "$ix/lean-toolchain"
cmp "$root/Proofs/lean-toolchain" "$ix/lean-toolchain"
if [[ $# == 3 ]]; then
  mkdir -- "$3"
  out=$(cd "$3" && pwd -P)
fi
targets=("Ix.Cert.Akita.$mode")
if [[ $mode == MatrixRequest ]]; then targets+=(Ix.Cert.Akita.MatrixStdin Ix.Cert.Akita.MatrixRange); fi
(cd "$ix" && lake build "${targets[@]/#/+}")
(cd "$root" && lake build --wfail "Cryptix.CertiAkita.$runtime")
(cd "$root/Proofs" && lake build "${audits[@]}" CryptixProofs.CertiAkita.WideResult)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
proof_path=$(cd "$root/Proofs" && lake env printenv LEAN_PATH)
ix_path=$(cd "$ix" && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$proof_path:$ix_path"
mods=(Ix.Cert.Akita.Wide "${targets[@]}")
for file in "$root"/Cryptix/CertiAkita/Book*.lean; do
  mods+=("Cryptix.CertiAkita.$(basename "$file" .lean)")
done
for file in "$root"/Proofs/CryptixProofs/CertiAkita/Book*.lean; do
  mods+=("CryptixProofs.CertiAkita.$(basename "$file" .lean)")
done
if [[ $mode != Book ]]; then
  for file in "$root"/Cryptix/CertiAkita/Link*.lean; do
    mods+=("Cryptix.CertiAkita.$(basename "$file" .lean)")
  done
  for file in "$root"/Proofs/CryptixProofs/CertiAkita/Link[A-Z]*.lean; do
    case ${file##*/} in LinkDatabase.lean|LinkProgress.lean) continue ;; esac
    mods+=("CryptixProofs.CertiAkita.$(basename "$file" .lean)")
  done
fi
if [[ $mode == Quadratic || $mode == MatrixRequest ]]; then
  for prefix in Cryptix Proofs/CryptixProofs; do
    for file in "$root"/"$prefix"/CertiAkita/Quad[A-Z]*.lean; do
      name=$(basename "$file" .lean)
      case $name in
        QuadCompress*|QuadFold*|QuadLane*|QuadMatrixCommit*|QuadPartial*|QuadRoot*|QuadSetup*|QuadShell*|QuadSuccessor*)
          if [[ $mode != MatrixRequest ]]; then continue; fi ;;
      esac
      mods+=("${prefix##*/}.CertiAkita.$name")
    done
  done
fi
for mod in "${checks[@]}"; do
  lean -DwarningAsError=true -DautoImplicit=false -R "$src" \
    -o "$work/$mod.olean" "$src/$mod.lean"
  mods+=("$mod")
done
lean --run "$ix/Scripts/KernelReplay.lean" --worker-strict "${mods[@]}"
printf 'Checked %s modules for %s. Full QROM soundness and Route D remain open.\n' "${#mods[@]}" "$mode"
if [[ $# == 3 ]]; then
  bash "$src/export-v7-theorem.sh" "$ix" "$work" "$out" "$flag"
fi

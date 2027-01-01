#!/usr/bin/env bash
# CPU-only cross-check of the experimental direct opening boundary.
set -euo pipefail
if [[ $# != 2 && $# != 3 ]] || [[ $# = 3 && $3 != --regenerate ]]; then
  echo 'usage: bash scripts/check-akita-direct.sh SESSION-A OUTPUT [--regenerate]' >&2
  exit 2
fi
source_dir=$(realpath "$1")
out=$(realpath -m "$2")
mkdir "$out"
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
vectors="$root/CryptixTest/CertiAkita/vectors/direct"
(cd "$source_dir" && sha256sum --strict --quiet -c SHA256SUMS)
(cd "$vectors" && sha256sum --strict --quiet -c SHA256SUMS)
export TMPDIR="${TMPDIR:-/var/tmp}" RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-10}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$out/target}"
cargo_args=(--manifest-path akita-gpu/direct/Cargo.toml --locked --release --offline)
cargo test "${cargo_args[@]}"
cargo build "${cargo_args[@]}" --bin direct-kat
lake build --wfail akita-direct-check
rust="$CARGO_TARGET_DIR/release/direct-kat"
lean=.lake/build/bin/akita-direct-check
"$rust" "$source_dir" "$out"
"$lean" "$source_dir" "$out"
for name in base-a base-c; do
  if [[ ${3:-} = --regenerate ]]; then
    "$rust" "$source_dir" "$out" --prefix-tail "$name"
  else
    cp "$vectors/$name"/{pending,reduction,pending2,fold2,line,trace,tail,pending3}.bin "$out/$name/"
    "$rust" "$source_dir" "$out" --replay "$name"
    "$rust" "$source_dir" "$out" --check-two "$name"
    "$rust" "$source_dir" "$out" --check-line "$name"
    "$rust" "$source_dir" "$out" --check-tail "$name"
  fi
  cmp "$vectors/$name/reduction.bin" "$out/$name/reduction.bin"
  cmp "$vectors/$name/pending.bin" "$out/$name/pending.bin"
  cmp "$vectors/$name/fold2.bin" "$out/$name/fold2.bin"
  cmp "$vectors/$name/pending2.bin" "$out/$name/pending2.bin"
  cmp "$vectors/$name/line.bin" "$out/$name/line.bin"
  cmp "$vectors/$name/trace.bin" "$out/$name/trace.bin"
  cmp "$vectors/$name/tail.bin" "$out/$name/tail.bin"
  cmp "$vectors/$name/pending3.bin" "$out/$name/pending3.bin"
  "$lean" "$source_dir" "$out" --tail "$name"
done
if [[ -f "$source_dir/v2-p275/SHA256SUMS" ]]; then
  native="$source_dir/v2-p275"
  (cd "$native" && sha256sum --strict --quiet -c SHA256SUMS)
  for request in "$native"/*/request; do
    name=$(basename "$(dirname "$request")")
    "$rust" "$source_dir" "$native" --handoff "$name"
    "$lean" "$source_dir" "$native" --handoff "$name"
  done
fi
if [[ -f "$source_dir/v3-p275-b2/SHA256SUMS" ]]; then
  native="$source_dir/v3-p275-b2"
  (cd "$native" && sha256sum --strict --quiet -c SHA256SUMS)
  for request in "$native"/*/request; do
    name=$(basename "$(dirname "$request")")
    "$rust" "$source_dir" "$native" --handoff-b2 "$name"
    "$lean" "$source_dir" "$native" --handoff-b2 "$name"
  done
fi
echo 'Public backend vectors agree. Terminal PCS authentication remains pending.'

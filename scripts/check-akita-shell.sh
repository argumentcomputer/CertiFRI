#!/usr/bin/env bash
# Native CPU smoke test. Add --full to extract a block at every dimension.
# A temporary Lake package keeps the test out of the ordinary library build.
set -euo pipefail

if [[ $# -gt 1 || ( $# -eq 1 && ${1:-} != --full ) ]]; then
  printf 'usage: %s [--full]\n' "$0" >&2
  exit 2
fi

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$root/lean-toolchain" "$root/scripts/akita-shell/Smoke.lean" "$work/"
ln -s "$root" "$work/cryptix"
cat > "$work/lakefile.toml" <<'EOF'
name = "akita-shell-smoke"

[leanOptions]
autoImplicit = false

[[require]]
name = "cryptix"
path = "cryptix"

[[lean_exe]]
name = "shell-smoke"
root = "Smoke"
EOF

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
(cd "$work" && lake build --wfail shell-smoke) >&2
client="$work/.lake/build/bin/shell-smoke"

# Use the running shell's glibc loader when /lib64 is a NixOS stub.
runner=()
if [[ -f /etc/NIXOS && -r /proc/self/maps ]]; then
  while read -r _ _ _ _ _ path; do
    if [[ $path == /nix/store/*/lib/ld-linux*.so.* && -x $path ]]; then
      runner=("$path")
      break
    fi
  done < /proc/self/maps
fi

extended=false
if [[ ${1:-} == --full ]]; then extended=true; fi
"${runner[@]}" "$client" "$@" | tee "$work/result"
diff -u - "$work/result" <<EOF
Signed digits, witness validation, inverse and stride controls passed.
d=256 k=267 weight=64 height=65536 products=3134 recovery=true
d=512 k=265 weight=46 height=47104 products=6172 recovery=$extended
d=1024 k=268 weight=38 height=38912 products=12342 recovery=$extended
d=2048 k=265 weight=32 height=32768 products=24671 recovery=$extended
EOF

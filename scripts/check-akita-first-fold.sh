#!/usr/bin/env bash
# Build the native reference client. Keep file arguments relative to the
# caller, and locate the tracked vectors from the repository in KAT mode.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [[ $# == 0 || ( $# == 1 && ( $1 == --paired || $1 == --compact ) ) ]]; then
  cd "$root"
fi
(cd "$root" && lake build --wfail akita-first-fold)
client="$root/.lake/build/bin/akita-first-fold"

# The generic Lean toolchain can link against /lib64 on NixOS even
# when that path is only a diagnostic stub. Use Bash's existing glibc
# loader without modifying the executable or hardcoding a store hash.
if [[ -f /etc/NIXOS && -r /proc/self/maps ]]; then
  while read -r _ _ _ _ _ path; do
    case "$path" in
      /nix/store/*/lib/ld-linux*.so.*)
        if [[ -x "$path" ]]; then exec "$path" "$client" "$@"; fi
        ;;
    esac
  done < /proc/self/maps
fi
exec "$client" "$@"

#!/usr/bin/env bash
# Replay the component theorems against the locked Lean imports.
# This check never assigns a security level to a PCS, proof or ELF.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
cmp lean-toolchain Proofs/lean-toolchain
lake build --wfail Cryptix.CertiAkita CryptixTest.CertiAkita

cd Proofs
# The linked CertiFRI library has existing warnings. Check every Akita
# proof separately with warnings fatal, including its theorem guards.
lake build CryptixProofs.CertiAkita
lake env bash -euc '
  for file in CryptixProofs/CertiAkita/*.lean CryptixProofs/CertiAkita.lean
  do
    lean -DwarningAsError=true "$file"
  done
  lean -DwarningAsError=true ../scripts/CheckAkitaWeighted.lean
  lean -DwarningAsError=true ../scripts/CheckAkitaPublic.lean
'
LEAN_NUM_THREADS="${LEANCHECKER_THREADS:-1}" lake env leanchecker --verbose \
  Cryptix.CertiAkita CryptixTest.CertiAkita CryptixProofs.CertiAkita
printf '%s\n' 'CertiAkita component proofs replayed. Full PCS QROM certification remains open.'

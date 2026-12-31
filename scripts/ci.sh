#!/usr/bin/env bash
# The checks CI runs (.github/workflows/ci.yml), one step per argument, from any directory:
#
#   scripts/ci.sh lean-build    that no Lean source sets maxHeartbeats or synthInstance.max* or
#                               uses native_decide, sorry or implemented_by; Cryptix and
#                               CryptixTest, then CryptixProofs (CertiFRI + CertiWHIR),
#                               with warnings as errors (a `sorry` fails the build),
#                               the fixture checks of the proofs (`CryptixProofsFixtures`), and
#                               that every axiom pin under Audit128/ has a statement lock
#   scripts/ci.sh production-dags   regenerate the Hop 3 ROM and nine WHIR DAGs, then check them
#                                   against the pinned configurations (needs lean-build and Cargo)
#   scripts/ci.sh leanchecker   replay every module of Cryptix and CryptixProofs
#                               in the kernel (needs lean-build)
#   scripts/ci.sh axioms        every constant of those libraries depends only on propext,
#                               Classical.choice and Quot.sound (needs lean-build)
#   scripts/ci.sh multi-stark   multi-stark's rustfmt, clippy, cargo-deny, tests and doc tests
#
# Lean comes from `lean-toolchain` (through elan, or a toolchain already on PATH); Rust from
# `multi-stark/rust-toolchain.toml`.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)

step() {
  case "$1" in
    lean-build)
      cd "$root"
      # The proofs must be built with the verifier's toolchain.
      cmp lean-toolchain Proofs/lean-toolchain
      "$root/scripts/check-options.sh"
      # Standalone field and parameter modules also need replay and an axiom
      # audit, independently of a previous build's object cache.
      lake build --wfail Cryptix CryptixTest \
        Cryptix.CertiFRI.P3.GoldilocksExt6 Cryptix.CertiFRI.P3.V7Params
      cd "$root/Proofs"
      lake exe cache get
      lake build --wfail CryptixProofs.CertiWHIR
      lake build --wfail CryptixProofs.CertiFRI
      lake build --wfail CryptixProofs CryptixProofsFixtures
      "$root/scripts/check-locks.sh"
      ;;
    production-dags)
      cd "$root"
      dags=$(mktemp -d)
      trap 'rm -rf -- "$dags"' EXIT
      cargo run --locked --manifest-path whir-prover/Cargo.toml --example export_prod_rom -- "$dags/hop3.bin"
      cargo run --locked --manifest-path whir-prover/Cargo.toml --example export_prod_dags -- "$dags"
      cd "$root/Proofs"
      lake env lean -DwarningAsError=true --run ../scripts/CheckProductionRom.lean "$dags/hop3.bin"
      lake env lean -DwarningAsError=true --run ../scripts/CheckProductionDags.lean "$dags"
      ;;
    leanchecker)
      # `leanchecker M` replays, in the kernel, every module whose name has `M` as a prefix,
      # against the environment of that module's imports. Mathlib is not replayed. Modules are
      # replayed in parallel, each with its own copy of its imports (Mathlib included): one
      # thread peaked at 7 GB, four at 30 GB. Hence one thread unless LEANCHECKER_THREADS is set.
      cd "$root/Proofs"
      LEAN_NUM_THREADS="${LEANCHECKER_THREADS:-1}" lake env leanchecker --verbose \
        Cryptix CryptixProofs
      ;;
    axioms)
      cd "$root/Proofs"
      lake env lean -DwarningAsError=true ../scripts/CheckTraceEvidence.lean
      lake env lean ../scripts/CheckAxioms.lean
      ;;
    multi-stark)
      cd "$root/multi-stark"
      cargo fmt --all --check
      cargo clippy --release --locked --all-targets --features parallel -- -D warnings
      cargo deny check
      cargo test --locked --profile dev-ci --features parallel
      ;;
    *)
      echo "unknown step: $1" >&2
      return 2
      ;;
  esac
}

[ $# -gt 0 ] || { echo "usage: scripts/ci.sh lean-build|production-dags|leanchecker|axioms|multi-stark ..." >&2; exit 2; }
for s in "$@"; do
  echo "== scripts/ci.sh $s"
  (step "$s")
done

# A quadratic opening request for the public Ix benchmark

The [Ix receipt](../scripts/akita-ixcc/CheckQuadCertificate.lean)
bounds the error contributed by the cross-field link on the public
Init A path. It checks the pinned machine and key, reconstructs the
Hop 2.5 statement and runs the wide AIR and the quadratic link.
The result is a **pending PCS opening**. The existing AIR root is a
fixture from the [base-field run](certiakita-linked-opening.md).
It cannot authenticate the new polynomial or its evaluation.

The [first-fold experiment](certiakita-matrix-fold.md) replaces this
fixture root with a two-stage p275 commitment, regenerates the AIR,
binds the partial evaluations and checks the honest first response
on the CPU. It keeps authentication of hidden responses explicit.

## What the theorem covers

Let X assign a matrix of base-field cells to each possible 64-byte
root before the experiment. Fix the public statement and AIR verifier.
The measured prover can choose the context, AIR bytes, quadratic
messages and scalar after Q queries to a single random function
covering the seven link domains. With N = Q + 36 and N ≤ 2⁶⁴, the
[Lean reduction](../Proofs/CryptixProofs/CertiAkita/QuadSecurity.lean)
gives

```text
Pr[request succeeds and the column conclusion fails]
  ≤ Pr[request succeeds and the supplied value disagrees with X]
    + ((N / 2^128)^2) / 32.
```

The added term is at most 2⁻¹³³. The opening term has no bound yet.
The [column conclusion](../Proofs/CryptixProofs/CertiAkita/QuadRunCases.lean)
requires all 20 AIR targets to agree with the column evaluations.
It also bounds the absolute centered representative of four times
each cell by 2⁸⁵. The [cell decoder](../Proofs/CryptixProofs/CertiAkita/QuadColumnData.lean)
takes this centered integer to Goldilocks and divides by four there.
The opening event uses the exact extension point and scalar returned
by the reducer. The [request receipt](../Proofs/CryptixProofs/CertiAkita/QuadRun.lean)
also identifies the session that the PCS must bind.

Substituting the concrete BLAKE2b function recovers the executable
request predicate. The probability theorem concerns the ideal
function. It does not assert a concrete security level for BLAKE2b.
The AIR oracle is fixed throughout this experiment.

### The four terms

Write P(Q,V,e) for the [chain bound](../Proofs/CryptixProofs/CertiAkita/LinkedPathBound.lean).
The [budget proof](../Proofs/CryptixProofs/CertiAkita/QuadDrawBudget.lean)
adds the following terms for the same prover and the same oracle.

| Event | Charge |
| --- | --- |
| [Incorrect signed reports or moments](../Proofs/CryptixProofs/CertiAkita/QuadPostFaultRate.lean) | P(Q,3,834 / 2²⁸⁰) |
| [Incorrect sum becomes correct at a round](../Proofs/CryptixProofs/CertiAkita/QuadRunPath.lean) | 32 × 128 × P(Q,35,2 / 2²⁸⁰) |
| [Unequal columns agree after mixing](../Proofs/CryptixProofs/CertiAkita/QuadColumnMixer.lean) | P(Q,2,19 / 2³⁰⁰) |
| [Large scaled cell passes the signed probes](../Proofs/CryptixProofs/CertiAkita/QuadSignBound.lean) | P(Q,2,1 / 2²⁹⁰) |

The post-report comparison uses 126 + 4 + 704 as the degree budget.
One work check applies to the first draw of that triple. A false
signed report can be charged [without a bound on the actual moments](../Proofs/CryptixProofs/CertiAkita/QuadBatchWide.lean).
Only after the signed probes agree and large cells are excluded does
the proof use the integer cap on the true moments. For the rounds,
the [history proof](../Proofs/CryptixProofs/CertiAkita/QuadPathHistory.lean)
charges the first incorrect-to-correct transition. The factor 128
pays for isolating a selected draw from earlier rows. The bound covers
arbitrary prover nonce choices and does not condition on finding work.

## Field and byte layout

The [existing linked profile](certiakita-link-channel.md) uses the
prime 2¹²⁸ − 1,780,711,455. Upstream Akita's k = 2 embedding uses
u = X^(D/4) − X^(3D/4), with u² = 2. At the old prime this quadratic
polynomial splits. The [earlier quadratic examples](certiakita-quadratic.md)
use a different basis with u² = 7. The candidate uses Jolt's registered
`Ext2<Prime128Offset275>` with p = 2¹²⁸ − 275. Lean checks the
[primality certificate and nonsquare condition](../Proofs/CryptixProofs/CertiAkita/QuadPrime.lean),
the [subgroup trace](../Proofs/CryptixProofs/CertiAkita/QuadTraceRaw.lean)
and the [complete ring fixture](../Proofs/CryptixProofs/CertiAkita/QuadProduct.lean).

The [CPU tool](../akita-gpu/route/src/bin/akita-quadratic.rs) checks
that the upstream catalog has no matching setup before producing
diagnostics. At Akita `3bb2915`, `SisModulusProfileId` in
`crates/akita-params/src/sis/ajtai_key/table.rs` lists three other
moduli. The candidate has no production tag or inherited SIS claim.

The [wire parser](../Cryptix/CertiAkita/QuadWire.lean) checks a
four-byte report nonce below 16, 704 eleven-byte signed reports,
635 sixteen-byte signed moments and a four-byte work nonce.
Each subsequent 68-byte round is c₀, c₂ and a four-byte work nonce.
Each extension element has two canonical 16-byte little-endian
coordinates, real first. The work test requires bytes 45 through 47
of the draw digest to vanish. A failed check or noncanonical
coordinate rejects the draw. The prover searches work nonces in
the bound message. The verifier makes one trial per quadratic draw.

The seed, mixer and signs keep the `IX.Akita.LSeed01`, `LGold01`
and `LSign01` domains. The four new suffixes are `QBody01`,
`QStep01`, `QDraw01` and `QOpen01`, with the same `IX.Akita.`
prefix. All use BLAKE2b-512. The [width proof](../Proofs/CryptixProofs/CertiAkita/QuadWidths.lean)
gives 32 bytes per field element and 64 bytes each for the root and
session. The [original Ix claim](certiakita-hash-widths.md) still
carries two 32-byte prefixes of B2M16 roots.

## CPU measurements

Single runs with 12 Rayon threads. The real run uses the public
Init A fixture after Hop 2.5. The smaller fixture exercises direct
verification with a synthetic key. The prover rebuilt the live
columns and checked the AIR targets, then independently evaluated
the source at the derived point. A second process repeated that
evaluation from the source. Timings exclude the missing PCS.

| Measurement | Synthetic | Init A |
| --- | ---: | ---: |
| Variables | 30 | 32 |
| Live cells | 335,544,320 | 2,684,354,560 |
| Link bytes | 19,952 | 20,088 |
| Derived request bytes | 1,056 | 1,120 |
| CPU link generation, including rebuild | 23.25 s | 55.16 s |
| Rebuild and target checks within that run | 3.48 s | 24.57 s |
| Work search within that run | 16.44 s | 17.63 s |
| Separate CPU source check | 3.46 s | 25.56 s |
| Link verifier BLAKE2b calls | 131,143 | 262,219 |
| Link verifier compression blocks | 131,687 | 262,837 |

The [support theorem](../Proofs/CryptixProofs/CertiAkita/QuadCalls.lean)
proves that agreement on a finite set of digest inputs preserves
the entire successful reduction. For n variables and B AIR bytes,
its list contains 86 + 4 × 2^(n/2) + 2n slots. It counts all 80
Goldilocks trials. Its compression cost is
floor((379+B)/128) + 227 + 4 × 2^(n/2) + 3n. For any accepted AIR
up to one MiB, at most 262,294 distinct inputs and 270,661 blocks
suffice. At n = 30 the respective bounds are 131,218 and 139,583.
These are bounds for replay of an accepted link. The 36 in the
query curve accounts for the selected recorded path. It does not
measure the runtime or full query cost of the verifier or extractor.

The [independent Python replay](../scripts/akita-ixcc/quad-call-trace.py)
and [Lean replay](../scripts/akita-ixcc/CheckQuadCalls.lean) matched
1,608 and 1,672 comparison bytes respectively for the two fixtures,
including digests of the complete ordered sign banks. Neither fixture
needed a second Goldilocks trial. Counts exclude the two diagnostic
bank hashes, prover work searches, AIR and PCS. The pinned Lean
request replay took 51.26 seconds and rejected mutations of the
reports, moments, nonces, coefficients, lengths and scalar.

For Init A, the 280-byte context, 56,708-byte AIR, 20,088-byte link
and 32-byte value total 77,108 bytes. The point and session are
derived. Holding those sizes fixed leaves **22,891 bytes** for all
additional data under the strict 100,000-byte cap. The size of a complete
compressed proof remains unknown. A new commitment changes the AIR
root and requires regenerating the whole transcript.

## Reproduce on the CPU server

Use the sibling Akita `3bb2915cf2d9064ce027b0d491f6df9517d7f5a6`,
Ix `bb926adf273151a4a79c0c2c76f664acba7a2d58` on the local
`jcb/ix-0.7-certiakita` branch, Lean 4.37.1 and Rust 1.99.1. Run
from the paired Cryptix checkout with absolute paths.

```bash
export RUSTUP_TOOLCHAIN=1.99.1 RAYON_NUM_THREADS=12
ulimit -s 262144
manifest=akita-gpu/route/Cargo.toml
cargo test --release --locked --manifest-path "$manifest" --features trace-pcs --lib --bin akita-quadratic
cargo build --release --locked --manifest-path "$manifest" --bin akita-quadratic
tool="${CARGO_TARGET_DIR:-$PWD/akita-gpu/route/target}/release/akita-quadratic"
lake build --wfail Cryptix.CertiAkita CryptixTest.CertiAkita
work=$(mktemp -d)
python3 -B scripts/akita-ixcc/quad-ring-fixtures.py "$tool" "$work/rings"
lake env lean --run scripts/akita-ixcc/CheckQuadRing.lean "$work/rings"
```

Use the first stage of the [linked benchmark](certiakita-linked-opening.md#reproduce-on-a-cpu-build-host)
to supply `context.bin`, `root.bin` and `air.bin` in `RESULT`.
Set `CASE` to the fresh directory below. To replay an existing case,
skip the first code block below and use its directory as `CASE`.

```bash
CASE="$work/case"
mkdir "$CASE"
cp "$RESULT"/{context,root,air}.bin "$CASE/"
args=(--hop25 "$ROOT_VK" "$CLAIMS" "$NARROW_VK" "$NARROW_PROOF" "$NARROW_CLAIMS")
"$tool" link "$CASE" "${args[@]}"
"$tool" check "$CASE" "${args[@]}"
```

```bash
python3 -B scripts/akita-ixcc/quad-call-trace.py "$CASE" > "$work/trace.bin"
lake env lean --run scripts/akita-ixcc/CheckQuadCalls.lean "$CASE" "$work/trace.bin"
bash scripts/akita-ixcc/check-book.sh --quadratic "$IX_ROOT"
runner="$PWD/scripts/akita-ixcc/CheckQuadRoute.lean"
(cd "$IX_ROOT" && lake env lean --run "$runner" A "$ROOT_VK" "$CLAIMS" "$CASE")
```

For a theorem export, use a fresh directory. The exporter returns 5
after producing the three candidate review addresses. The existing
`--linked` admission mode checks the seven-argument verifier premise.

```bash
rc=0
bash scripts/akita-ixcc/check-book.sh --quadratic "$IX_ROOT" --export-quadratic "$OUT" || rc=$?
test "$rc" = 5 || exit 1
python3 -B scripts/akita-ixcc/build-native-checkers.py "$IX_ROOT" "$CHECKERS"
mapfile -t pins < "$INDEPENDENTLY_REVIEWED_PINS"
"$CHECKERS/CheckAdmission" --linked "$OUT/direct.ixe" "${pins[@]}"
```

The exporter supplies candidate addresses for the request checker.
An independent review must authenticate those addresses. Production still needs a reviewed commitment
schedule for this field, proof generation, extraction with explicit
computational costs, the AIR and v7 reduction to the claimed Ix
execution, the joint error bound, and a Route D executable with four
reviewed pins. Route B privacy requires its own joint-view proof.

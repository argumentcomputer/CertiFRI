# Pinned public Hop 2.5 opening requests

The [linked CPU verifier](certiakita-linked-opening.md) supersedes the
two earlier public checks described here. It verifies four sections
against the original statement and uses no earlier proof body.

The [direct opening verifier](certiakita-direct-opening.md) now checks
the lattice proof in Lean. This page documents the earlier
`checkOpeningRequest` theorem and the CPU producer. The newer
`checkOpeningAndAir` entry has a separate IxCK artifact and still
requires a cross-field column argument.

The public Route A benchmark now produces a transparent AIR section
and an Akita PCS packet from a real pinned IxVM-A Init proof after
Hop 2.5. The CPU run contains **zero WHIR proof hops**. It reuses
CertiWHIR's GKR, sum-check, lookup, shift and transcript code. The
recipient of a complete proof would have to authenticate all the
resulting column evaluations with the same commitment.

**The current result is a replay benchmark and a conditional theorem.**
The capped, standalone proof and the production Route D ELF are open.
The entry in this document is `Ix.Cert.Akita.Wide.checkOpeningRequest`.
A true result says that Lean has reconstructed the opening requests.
It cannot be used as an Ix proof verdict.

## Measured result

The input is the 3,755,292-byte, 142-query transparent Init A proof.
It is the pinned narrow row in the [WHIR comparison](certiakita-ix-0.6-handoff.md).
The run uses the 24-bit address and 32-bit clock variant of the core
chip, 20 columns and 2²⁷ base rows. The [worker](../akita-gpu/route/src/bin/akita-wide-air.rs)
streams the witness once to commit and again to materialize the columns
for GKR. It omits only the verified zero gap between the 22,293,264
compute macro-rows and 4,096 final lookup macro-rows. The two passes
must agree word for word.

| Component | Pinned Init A | One-circuit test |
| --- | ---: | ---: |
| Packed fp128 entries | 891,894,400 | 111,988,280 |
| Akita variables | 30 | 28 |
| AIR, GKR and shift section | 56,708 B | 47,388 B |
| PCS packet including public group and value | 77,147 B | 76,143 B |
| Two sections alone | **133,855 B** | 123,531 B |
| Minimum reduction to reach 99,999 B | 33,856 B | 23,532 B |

The two-section total excludes the 264-byte public context and any
outer framing. The 64-byte commitment digest and the two opening exports
are reproducibility files. Both are reconstructed by Lean. The
standalone size goal is strictly below 100,000 decimal bytes, including
all proof-specific data.

The pinned run used 12 Rayon threads on the shared CPU host with Rust
1.99.1 in release mode. The wall time was 1,257.24 s and peak RSS was
105,092,276 KiB. The [first fold](../whir-prover/src/hop4_air.rs)
reads the original base columns and builds only half-height extension
columns. Regression tests compare the first-round equation and all
120 folded columns against the original materialized calculation.

| Pinned Init A stage | Wall time |
| --- | ---: |
| Decode, verify v7 and count | 0.305 s |
| Replay and pack | 9.861 s |
| Akita setup through opening | 23.153 s |
| Rebuild and compare the columns | 26.170 s |
| AIR prover and self-check | 1,195.131 s |
| Independent process with full v7 replay, recommitment and 20 target checks | 49.109 s |

The first five rows exclude some self-checks, control tests and file
I/O. The last row is a separate verifier process. Neither timing
includes the cost of producing the input v7 or Hop 2.5 proof. This is
a single CPU run on the stock `fp128_dense` k = 1 catalog. It supplies
no GPU timing or 128-bit QROM guarantee for that catalog.

## What the theorem checks

The isolated Ix worktree is `jcb/ix-0.7-certiakita`, commit
`b75eed4356074fa6afb617920110a2ac86feae5c`. Its wire version is still
0.6.0. The local module is `Ix/Cert/Akita/Wide.lean`. It does not
register an envelope tag. The [cross-package receipt](../scripts/akita-ixcc/CheckWideCertificate.lean)
has this exact function application as its premise.

```lean
checkOpeningRequest m key i.outputDigest i.bytes.ctx i.bytes.pcs i.bytes.air = true
```

1. Ix independently selects A or C, validates the aggregation key,
   builds the 144-byte identity from both pinned keys and their entry
   numbers, and reconstructs the 160-byte one-row claim. The original
   statement carries a 32-byte output digest. The separate
   `requestClaim` entry computes it from output bytes using B2M16.
   The fixture starts at the output digest. It does not supply a
   CheckEnv execution trace or an output preimage.
2. The original claim determines the 176-byte narrow statement under
   bus code one. The public input to the [wide verifier](../Cryptix/CertiAkita/WideOpening.lean)
   includes the matching VK authenticator and the full 64-byte v7 claim
   digest. The geometry fixes the ROM, memory boundary, packing and
   schedule height.
3. The [frame decoder](../Cryptix/CertiAkita/WideFrame.lean) checks
   the [canonical schedule header](../Cryptix/CertiAkita/WideCatalog.lean),
   group coefficients, scalar value and exact opening length, then
   hashes the context and commitment prefix. The AIR section has to
   return this root. The structural check deliberately leaves the
   schedule-specific PCS proof body as an obligation.
4. The [AIR receipt](../Proofs/CryptixProofs/CertiAkita/WideAirPrefixComplete.lean)
   follows the real cursors from the first digest through the GKR
   layers, degree-five sum-check, 120 witness evaluations, degree-two
   shift reduction, all 20 targets and exact EOF. The returned point
   and targets agree with Rust byte for byte in both runs. For Init,
   Lean also reproduces the 30 fp128 coordinates, session digest and
   scalar value in the separate Rust request. The
   [slot proof](../Proofs/CryptixProofs/CertiAkita/WideSlotsMleArray.lean)
   identifies the two multilinear table corrections at arbitrary
   extension-field points.

### Exact scope of the quantum bound

[WideBalance.memory_bound](../Proofs/CryptixProofs/CertiAkita/WideResult.lean)
uses a quantum prover with Q calls and three final recorder queries
in CertiWHIR's block-oracle model. The measured output may select the
context and proof bytes. For **one fixed interpretation of the signed
bus per commitment**, with at most 2³² entries of at most 128 fields
each, the two field tests each cost at most 2⁻²⁷⁹. The sequential
[scan](../Proofs/CryptixProofs/CertiAkita/WideChallenge.lean) charges
exhaustion in the first 192 words. It keeps the first draw's actual
stopping position. With N = Q + 3 ≤ 2⁶⁴ the [recording and collision
calculation](../Proofs/CryptixProofs/CertiAkita/WidePrice.lean) gives

```text
Pr[wide memory implication fails] ≤ (1 / 65,536) · (N / 2^128)².
```

The conclusion is conditional on the interaction layout, event count,
trace height and agreement of the raw signed rational sum with the
public sum at the recorded draws. Under these conditions Lean proves
[RAM address coverage, strict timestamps and latest-write semantics](../Proofs/CryptixProofs/CertiAkita/WideMemorySound.lean).
The [three recorded addresses](../Proofs/CryptixProofs/CertiAkita/WideRecord.lean)
cover transcript initialization and absorption of the commitment.
They exclude later GKR queries, commitment hashing and Akita openings.
The deterministic BLAKE2b executable receipt and the random-oracle
game have separate conclusions.

### Remaining release conditions

* Establish the committed interpretation, layout and sampled sum from
  the GKR and AIR checks, and prove the verifier ROM implements the
  pinned v7 and Ix statement. The 142-query Hop 2.5 system needs its own
  physical v7 price. The previous 187-query theorem cannot be reused
  unchanged.
* Enforce the bridge from the packed fp128 polynomial to the 20
  Goldilocks quintic evaluations.
  The current Rust checker replays and compares the entire witness.
  An isolated fp128 evaluation does not establish this relation.
* Charge the common physical oracle, hidden-fold extraction, setup
  and matrix advantage at the actual extractor cost for the final
  schedule. The curve above covers a component of this total.
* Prove and enforce the complete packet cap. Ground the complete
  verifier ELF and both Ixon environments against four reviewed
  Route D pins. Route B's joint privacy proof is independent.

## Artifact checks

Strict kernel replay passed for 58 modules. The anonymous theorem
environment is 90,870,984 bytes and its SHA-256 is
`bfac645d9e078b3444d3cae5f58bc3cdf3951839889bb52dc38152ba0e63df8c`.
The named and anonymous exports agree on the root and the closure
of 52,387 constants. Both reports show zero ungrounded entries.
The native checker accepted the generated candidate pins, then
rejected a changed digest, an absent target, a theorem in place of
a definition and a different real definition in the same environment.
These controls do not constitute independent review of the pins.

## Reproduction on the CPU host

Use sibling `Cryptix`, `ix` and `akita` checkouts. Use Akita
`3bb2915cf2d9064ce027b0d491f6df9517d7f5a6` and the Ix revision above.
Use the public pinned Init directory as `FIXTURE` and a fresh directory
as `RESULT`. The original aggregation VK and claim are independent
inputs to the checker. Use absolute paths. Start in Cryptix.

```sh
export RUSTUP_TOOLCHAIN=1.99.1 RAYON_NUM_THREADS=12 AKITA_BENCH_CONTROLS=1
export CARGO_TARGET_DIR="$PWD/target/akita-wide"
echo 'b365a9e684e5516b3a5d3ced1fc8a80b021402a4ad445d775614e36bf7d2ac80  ../akita/artifacts/schedules/fp128_dense.aks' | sha256sum -c -
cargo build --release --locked --manifest-path akita-gpu/route/Cargo.toml --bin akita-wide-air
worker="$CARGO_TARGET_DIR/release/akita-wide-air"
args=(--hop25 "$FIXTURE/aggr.vk.bin" "$FIXTURE/root_claims.bin"
  "$FIXTURE/hop25.vk.bin" "$FIXTURE/hop25_v7_envelope.bin" "$FIXTURE/hop25_claims.bin")
"$worker" profiles
"$worker" prove "$RESULT" "${args[@]}"
"$worker" verify "$RESULT" "${args[@]}"
"$worker" request-bytes "$RESULT" > "$RESULT/request.bin"
```

The `profiles` command regenerates the original four headers and the
linked 32-variable header from the catalog using a zero group. The `prove-pcs` and `resume-air`
commands can separate the runs at the PCS boundary. The latter
recomputes the context and commitment before accepting the checkpoint.

```sh
bash scripts/akita-ixcc/check-wide.sh "$IX_ROOT"
export LEAN_PATH="$(cd Proofs && lake env printenv LEAN_PATH):$(cd "$IX_ROOT" && lake env printenv LEAN_PATH)"
lean --run scripts/akita-ixcc/CheckWideRoute.lean A \
  "$FIXTURE/aggr.vk.bin" "$FIXTURE/root_claims.bin" "$RESULT"
cargo run --release --locked --manifest-path whir-prover/Cargo.toml --bin akita-wide-eval -- \
  "$NEW_CASE_FILE" "${args[@]}"
lean --run scripts/CheckAkitaWide.lean "$NEW_CASE_FILE"
```

To export use `bash scripts/akita-ixcc/check-wide.sh "$IX_ROOT" --export-wide "$NEW_DIRECTORY"`.
Exit 5 identifies a successful export awaiting pin review. Authenticate
the three candidate addresses independently before relying on the
[IxCK consumer](../scripts/akita-ixcc/CheckAdmission.lean). The checker
verifies the theorem environment, digest and six-argument premise.

```sh
python3 -B scripts/akita-ixcc/build-native-checkers.py "$IX_ROOT" "$CHECKERS"
ulimit -s 262144
mapfile -t pins < "$INDEPENDENTLY_REVIEWED_PINS"
"$CHECKERS/CheckAdmission" "$NEW_DIRECTORY/direct.ixe" "${pins[@]}"
```

# A single Akita opening for the 20 public AIR columns

The pinned IxVM-A Init benchmark after Hop 2.5 now passes both the
Rust and pure Lean verifiers. Each receives the original public claim,
the aggregation verification key and four public sections. Neither
receives the earlier v7 proof, prover trace, a saved opening request or
the setup matrix. The prover used no WHIR proof hops.

**This is a public CPU experiment.** Its 153,328 bytes exceed the
strict 100,000-byte limit. It uses the single-field fp128_dense row,
the catalog's sample setup and seven nonterminal levels. It has no
production tag, 128-bit QROM soundness theorem, zero-knowledge claim
or certified verifier ELF.

## Measured result

| Section | Pinned Init A after Hop 2.5 | Synthetic direct fixture |
| --- | ---: | ---: |
| Context | 280 B | 280 B |
| Transparent AIR including GKR and shift checks | 56,708 B | 47,388 B |
| Cross-field argument and quadratic sumcheck | 18,932 B | 18,868 B |
| Akita commitment, value and proof | 77,408 B | 77,190 B |
| **Total before framing** | **153,328 B** | **143,726 B** |
| AIR row bits / PCS variables | 27 / 32 | 24 / 30 |
| Live cells | 2,684,354,560 | 335,544,320 |

The input v7 envelope for the pinned run was 3,755,292 bytes. The four
sections are 24.5 times smaller. At least 53,329 more bytes must be
removed to reach 99,999 bytes before framing. The original key and
statement are external inputs in both measurements. The synthetic
fixture has no endorsed Ix application key.

The [previous experiment](certiakita-direct-opening.md) used different
packing, a 264-byte context and separate evaluations. The new benchmark
adds 19,209 bytes in total. The AIR and PCS together already exceed
the limit even if the entire new argument could be removed.

### Time on the shared CPU server

The prover ran with 12 Rayon threads. Times are individual measurements
and exclude generating Hop 2.5, compilation, idle time between stages
and mutations. The two commands ran for 1,156.64 s and 87.66 s,
respectively, or **20 min 44.30 s** combined. Peak resident memory was
104,963,840 KiB in the first process and 63,329,620 KiB in the second.

| Instrumented step, pinned Init A | Seconds |
| --- | ---: |
| Materialize the 20 columns | 14.210 |
| First commitment | 41.009 |
| Prove AIR, replay and check targets | 1,099.516 |
| Reload the columns | 23.042 |
| Integer projections, nonce 0 | 7.797 |
| Linked sumcheck | 1.708 |
| Recommit and open, including 17.174 s for opening | 54.530 |
| Rust public verification, first run | 0.299 |
| Lean public verification with fresh setup | 415.157 |

A repeat of the negative controls exposed a Rayon stack overflow.
The verifier now keeps the 709-element partial accumulators on the
heap. With the fix, six runs at one, four and twelve threads each
rejected all 20 mutations. Verification of the valid packet took
318–335 ms across the four twelve-thread reruns.

The Lean run recomputes 22,544,384 public fp128 matrix entries.
The small fixture took 215.217 s through the final matrix checks.
The time to generate the AIR dominates the measured outer prover cost.
This measurement says nothing about the fixed-C break-even time
without a matching pair of inputs.

## What changed in the protocol

1. The prover centers each canonical Goldilocks word and puts one
   integer per fp128 entry. The live address is
   `column * 2^m + row` with all 20 columns in order. The honest
   prover pads the remaining domain with zeros. The header binds
   the catalog row, live count, setup and canonical group. The
   commitment root includes the new 16-byte `IX.Akita.Link.v1`
   prefix. The AIR transcript uses the original 264-byte suffix.
2. After the AIR fixes a row point and 20 targets, the link transcript
   binds the full context, commitment, AIR bytes and a bounded public
   nonce. A quintic challenge mixes the columns by powers 0 through 19.
   Split the table at half the PCS variables. Low and high factors are
   Boolean equality weights of the row point. High factors also include
   the column power and vanish outside the live column blocks.
3. For each of 704 probes the prover reports a signed rank-one sum
   with magnitude at most 2⁸³. Flipping the two signs at a given row
   and column gives a four-corner difference of four times the cell.
   This controls the centered residue of **four times** each cell.
   For an arbitrary committed field element, its Goldilocks meaning is
   the centered representative of `4*cell` divided by four in the target
   field. [The encoding proof](../Proofs/CryptixProofs/CertiAkita/LinkLiftCell.lean)
   establishes the round trip for honest inputs.
4. Five groups of 127 signed integer diagonals collect all bit products
   of the public factors, including reduction by θ⁵ = 3. The bound
   2⁸⁵ × 2³² × 13 × 64 is below half the fp128 modulus. The verifier
   evaluates the diagonals at two in Goldilocks and checks the result
   against four times the mixed target. It draws three fp128 challenges
   after the reports to batch the diagonals and the sign sums.
5. Each quadratic round sends the constant and quadratic coefficients.
   The verifier reconstructs the linear term and samples the next
   coordinate only after absorbing both transmitted coefficients. The
   final claim must equal the PCS value times the public weight. The
   same point and final transcript determine the Akita opening and
   session. The prover uses separable projections and a second pass
   over the columns. The verifier evaluates only the two public axes.

The [Rust wire implementation](../akita-gpu/route/src/link_wire.rs)
and [Lean parser](../Cryptix/CertiAkita/LinkWire.lean) use length-framed
BLAKE2b-512. The wire uses a four-byte little-endian nonce below 16,
704 eleven-byte reports offset by 2⁸³, 635 signed 128-bit little-endian
diagonals and two canonical 16-byte fp128 coefficients per round.
Rejection sampling allows 16 trials per coordinate. A nonce is public
and may be retried. No retry cost is hidden inside the security claim.

## What the theorem says

See the [hash-width audit](certiakita-hash-widths.md) for the 64-byte
outer and 32-byte inner bindings, and the [linked QROM result](certiakita-link-channel.md)
for the joint sampler and sumcheck query model.

The [Ix receipt](../scripts/akita-ixcc/CheckLinkedCertificate.lean)
has the exact premise `Ix.Cert.Akita.Wide.checkLinked … = true`.
It fixes the machine, original output digest, key identities and
narrow claim. The [execution proof](../Proofs/CryptixProofs/CertiAkita/LinkResult.lean)
connects that statement to the canonical frame, public AIR equations,
ordered draws, signed reports, exact public weight, quadratic history,
all fold commitments, shared matrix checks and terminal recovery.

For each candidate committed polynomial and matching reporting strategy,
[the column reduction](../Proofs/CryptixProofs/CertiAkita/LinkOutcome.lean)
isolates three possible failures before concluding that all 20 targets
agree with the decoded columns.

* The opened value differs from the evaluation of the candidate matrix.
* A false product sum reaches a correct endpoint through the quadratic rounds.
* The algebraic sample misses a discrepancy.

The third event is priced by `LinkCombined.fault_rate`. With a
fixed matrix and independent uniform draws, its upper bound is
`19/|Fp5| + 2^(-290) + 834/q`, with q the fp128 prime. The last
numerator is 130 for the diagonals and 704 for the sign reports.
This interactive bound cannot certify 128-bit QROM security.

The [seven-family QROM reduction](certiakita-link-channel.md)
now prices the second and third events together. For a fixed
root-indexed candidate matrix and N = Q+36 ≤ 2⁶⁴, the bound is
the probability of the first event plus at most N²/2¹⁰⁷. The
single-field estimate exceeds one at the top of that range.
The [sumcheck-only result](certiakita-link-qrom.md) remains available
for its smaller set of idealized queries.

The [separate prefix theorem](../Proofs/CryptixProofs/CertiAkita/LinkAir.lean)
charges three WHIR block-oracle queries for the two LogUp challenges.
It gives the conditional memory implication with the existing
`1/65536 × ((Q+3)/2^128)^2` budget for `Q+3 ≤ 2^64`. Its policy,
trace layout and rational equality obligations still matter.

The full target requires a production schedule and challenge budget,
hidden multi-fold extraction with computational assumptions at the
extractor's cost, a stronger sumcheck budget, GKR soundness and a joint physical
BLAKE2b QROM argument including retries. It also requires the original
Ix execution correspondence and the final Route D binary and four
reviewed pins. Route B requires its own hiding and joint-view proof.

## Reproduce on a CPU build host

Use Lean 4.37.1, Rust 1.99.1, Ix branch `jcb/ix-0.7-certiakita`
at `1bf999775d0867af0b734183ae83080549ac3854`, and the paired
Cryptix checkout. The sibling Akita checkout is
`3bb2915cf2d9064ce027b0d491f6df9517d7f5a6`. The Ix branch retains
wire version 0.6.0. Use absolute paths for the variables below.

From the Cryptix root, run the producer in two steps. The directory
must be fresh. The second process replays the first stage and verifies
the recomputed commitment before opening.

```bash
export RUSTUP_TOOLCHAIN=1.99.1 RAYON_NUM_THREADS=12
cargo build --release --locked --manifest-path akita-gpu/route/Cargo.toml --bin akita-link
tool="${CARGO_TARGET_DIR:-$PWD/akita-gpu/route/target}/release/akita-link"
args=(--hop25 "$ROOT_VK" "$CLAIMS" "$NARROW_VK" "$NARROW_PROOF" "$NARROW_CLAIMS")
"$tool" begin "$RESULT" "${args[@]}"
"$tool" finish "$RESULT" "${args[@]}"
```

For verification copy only `context.bin`, `air.bin`, `link.bin` and
`pcs.bin` into `PUBLIC`. Supply the expected key and 160-byte public
claim independently. The verifier checks the original encoding and
derives the 32-byte output digest. The output preimage is external.

```bash
"$tool" controls "$PUBLIC" a "$ROOT_VK" "$CLAIMS"
lake build --wfail Cryptix.CertiAkita CryptixTest.CertiAkita
bash scripts/akita-ixcc/check-book.sh --linked "$IX_ROOT"
runner="$PWD/scripts/akita-ixcc/CheckLinkedRoute.lean"
(cd "$IX_ROOT" && lake env lean --run "$runner" A "$ROOT_VK" "$CLAIMS" "$PUBLIC")
```

To export the proof use a new directory and the `--export-linked`
option. The exporter returns 5 when candidate pins have been produced.
Review them independently before trusting an artifact.

```bash
rc=0
bash scripts/akita-ixcc/check-book.sh --linked "$IX_ROOT" --export-linked "$OUT" || rc=$?
test "$rc" = 5 || exit 1
python3 -B scripts/akita-ixcc/build-native-checkers.py "$IX_ROOT" "$CHECKERS"
ulimit -s 262144
mapfile -t pins < "$INDEPENDENTLY_REVIEWED_PINS"
"$CHECKERS/CheckAdmission" --linked "$OUT/direct.ixe" "${pins[@]}"
```

The linked admission mode requires a seven-argument application in
the verifier premise. The older six-argument check remains separate.
The three addresses authenticate a candidate theorem environment,
verifier and theorem. They do not bind an ELF.

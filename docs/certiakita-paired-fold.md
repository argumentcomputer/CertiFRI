# Direct quadratic opening and paired QROM reduction

**The compact verifier checks a 97,215-byte public example without
reading the original 32,768-byte grid.** The
[client theorem](../Proofs/CryptixProofs/CertiAkita/PairedClaim.lean)
combines canonical acceptance with a quantified, conditional consistency
bound for those verifier inputs. The proof charges an explicit matrix
event. No numerical hardness guarantee for the matrices has been proved.

This experiment fixes the seed, commitment, bus and 512-row multiplication
statement from the [disclosed example](certiakita-committed-air.md).
Both formats reveal intermediate images, partial evaluations and folded
responses. They have no zero-knowledge guarantee. Neither is the Rust v8
protocol, a general succinct PCS or an Ix application envelope.

## Verifier and CPU checks

Run the following from the Cryptix root with the pinned Lean toolchain.

```sh
lake build --wfail Cryptix CryptixTest.CertiAkita akita-first-fold
scripts/check-akita-first-fold.sh --compact --verify CryptixTest/CertiAkita/vectors/paired_fold.bin
scripts/check-akita-first-fold.sh --compact
scripts/check-akita-first-fold.sh
python3 -B CryptixTest/CertiAkita/vectors/first_fold.py
python3 -B CryptixTest/CertiAkita/vectors/paired_fold.py
scripts/check-akita-qrom.sh
```

The [native client](../scripts/CheckAkitaFirstFold.lean) accepts
`--prove PATH` to generate a proof and `--verify PATH` to check a file.
The [launcher](../scripts/check-akita-first-fold.sh) also handles the
generic Lean toolchain's dynamic loader on NixOS. On a system with a
standard loader, `lake exe akita-first-fold` takes the same arguments.
Choose the verification policy before reading the proof. The default
is the single-response AFQ1 format. Use `--paired` for AFQ2 and
`--compact` for its compact-only specialization. File verification
runs without any other fixture files. Generating an honest proof
requires the original table.

| Median of three CPU runs | AFQ1 | Compact AFQ2 |
| --- | ---: | ---: |
| Setup and commitment | 3.550 s | 3.526 s |
| AIR proof | 6.550 s | 6.724 s |
| Opening generation | 4.180 s | 6.252 s |
| Native Lean verification | 2.548 s | 3.057 s |

The [cached B computation](../Cryptix/CertiAkita/FirstFold.lean) materializes
each of eight outer images once. An initial implementation recomputed
a 64-coefficient image for each coefficient. It took 89.890 and 95.326 s
on two direct verification runs. `input_eq` proves equivalence to that
matrix layout. These are CPU reference measurements on the periodic
table, including successful nonce search in the generation steps.

## What the verifier reads

Both variants begin with a four-byte ASCII identifier, followed by a
profile-specific layout. They use the
[selective-work AIR](certiakita-sequential-qrom.md#selective-work-and-the-m22-budget).
All integers and field limbs are little endian. The codec rejects
noncanonical residues, invalid column tags, omitted data, redundant
representations, trailing bytes and frames of 100,000 bytes or more.

| AFQ2 fixture field | Offset | Bytes |
| --- | ---: | ---: |
| `AFQ2` | 0 | 4 |
| Work nonce | 4 | 4 |
| AIR prefix | 8 | 11,340 |
| Length of second response | 11,348 | 2 |
| Second response | 11,350 | 9,780 |
| Quadratic D message | 21,130 | 512 |
| Eight inputs to B | 21,642 | 65,536 |
| D representation tag | 87,178 | 1 |
| Eight constant partials | 87,179 | 256 |
| First response | 87,435 | 9,780 |
| **Total** | | **97,215** |

The [AFQ1 frame](../CryptixTest/CertiAkita/vectors/first_fold.bin)
omits the work nonce, second length and second response. Its size is
87,429 bytes. The [AFQ2 frame](../CryptixTest/CertiAkita/vectors/paired_fold.bin)
has SHA-256
`1d03f26acb64e6babefc3f1f774bc33766d0214fdf6086fd5e03ee70e618d92c`.

The opening contains eight vectors of 512 base-field values. The
[image codec](../Cryptix/CertiAkita/FirstFoldCodec.lean) interleaves
blocks i and i+4 across the two limbs of the scalar codec. A D partial
block holds 64 quadratic field values. Tag 1 is mandatory exactly when
each of the eight blocks is internally constant. In that case one value
per block suffices. Tag 0 carries all 512 values in 16,384 bytes.

The [response](../Cryptix/CertiAkita/QuadraticResponse.lean) has 52
columns. Each column has a tag byte. Tag 0 omits a zero column and tag 1
requires 512 entries with at least one nonzero coefficient. The
coefficient bound is inclusive, from −208,896 to 208,896.
Add 208,896 and encode eight consecutive 19-bit integers in 19 bytes.
Unused codes are rejected. Each active column costs 1,216 bytes.

[response_bound](../Cryptix/CertiAkita/QuadraticResponseBounds.lean)
proves the cap from eight blocks, 31 signed units and ten signed
doubles per challenge, and the signed input digit bound of 512.
[active_small](../Cryptix/CertiAkita/QuadraticResponseSmall.lean)
proves that a grid of 16-bit cells uses at most two of the 13 digit
columns per position, hence at most eight of the 52 columns.

### Why this frame fits

The [exact AFQ2 formula](../Proofs/CryptixProofs/CertiAkita/PairedHonest.lean)
is 77,503 plus the D partial bytes plus 1,216 times the **sum** of both
active column counts. Compact partials allow at most 18 active columns,
dense partials at most five. Both responses in the fixture have eight.
An otherwise identical dense case would occupy **113,343 bytes** and
fail the cap. The compact result leaves 2,784 bytes for other data under
the 99,999-byte maximum. It establishes no size estimate for a real
aggregation-verifier trace.

For the fixed example, [reference_compact](../Proofs/CryptixProofs/CertiAkita/PairedCompact.lean)
proves the short representation works at every point because the rows
repeat every eight positions. Given successful AIR generation and nonce
search, the pinned profile fits and verifies. Neither success probability
nor the 97,215-byte bound has been established for arbitrary Ix inputs.

## What the equations prove

The [direct checker](../Cryptix/CertiAkita/FirstFold.lean) rebuilds
both the original commitment and the quadratic opening message, evaluates
the scalar from the same partials and checks the A equation and both
carrier projections. [rows_iff](../Proofs/CryptixProofs/CertiAkita/FirstFoldRows.lean)
establishes the complete row predicate on arbitrary decoded inputs. The
two responses share the statement and images. Their coefficient bounds,
A equations and real and imaginary projections are checked separately.

The [AFQ2 key](../Cryptix/CertiAkita/PairedKey.lean) binds the commitment,
last AIR link, 14 coordinates, scalar, D message, all 512 uncompressed
quadratic partials, lane index and nonce. Each input has 17,701 bytes.
The BLAKE2b personalization is `Ix-Akita-Q2-PF01`. Lanes 0–7 and
8–15 each supply eight fp128_dense sparse challenges, using the first
128-bit word of each digest. Lane 16 requires the high 18 bits of its
fourth word to vanish. The fixture uses nonce 26,331. The search uses
cached complete prefix blocks and tests up to 2²² candidates. A failed
search returns no proof.

## What remains conditional

The [standard experiment](../Proofs/CryptixProofs/CertiAkita/PairedStandard.lean)
fixes the statement and reference table before drawing a random function.
A quantum prover makes Q superposition queries over one tagged domain
and outputs the proof bytes. The [replay theorem](../Proofs/CryptixProofs/CertiAkita/PairedReplay.lean)
counts 83 AIR queries and 17 opening queries and specializes to the
concrete verifier using the actual BLAKE2b encodings. An ideal random
oracle is still an explicit modeling choice.

The failure event is acceptance without consistency with the reference
table. Consistency includes both responses, the B inputs, the exact
quadratic partials and message, the requested scalar, and the original
AIR gate and rational boundary checks. The public pin is recomputed
under the same setup. With N = Q + 101 the compact bound is

```text
Pr[failure] ≤ Pr[accepted matrix discrepancy] + (21/256) · (N / 2¹²⁸)².
```

For N ≤ 2⁶⁴ the additive information term is at most 21 / 2¹³⁶.
A 128-bit query curve for this consistency event follows **if** the
matrix event has probability at most (235/256) · (N / 2¹²⁸)² at the
adversary's stated resources. That is a premise. The finite oracle
query model alone imposes no limit on computation between queries.

1. [rows_binding](../Proofs/CryptixProofs/CertiAkita/FirstFoldBinding.lean)
   identifies the matrix event. Different B inputs under the same
   commitment imply a mismatch at B or one of the two compressions.
   For equal inputs, a different response implies two bounded A inputs
   with equal images. These events use the actual shared setup.
2. [PairedRate](../Proofs/CryptixProofs/CertiAkita/PairedRate.lean)
   uses a block on which multiplication by the difference separates
   the sampled words. The block is fixed before the lane answers.
   The [counting proof](../Proofs/CryptixProofs/CertiAkita/FoldPairCount.lean)
   charges one 128-bit word in each response and the 18 work bits, giving
   a fraction of at most 2⁻²⁷⁴ at a fixed ticket. This is a local rate.
   For unequal compact blocks the property follows from the negacyclic
   identity for multiplication of a constant vector by 1−X. The
   [general theorem](../Proofs/CryptixProofs/CertiAkita/PairedJoint.lean)
   retains a separate event for a nonseparating difference.
3. [JointSum](../Proofs/CryptixProofs/CertiAkita/JointSum.lean) simulates
   the tagged oracle with two calls per domain per adversary query.
   It proves equality of measurement probabilities including the final
   unitary. The two-domain estimate uses 6/256 and a different count
   of 2Q + 101 for Q rounds in that experiment. The 21/256 coefficient
   above accounts for the complete simulation at the original Q.

## Weighted M22 WHIR

The [weighted recorder](../Proofs/CryptixProofs/CertiAkita/WeightedRecorder.lean)
covers the extra mask and the first five challenge draws in the actual
body. It needs at most 32,010 queries within the 32,768 verifier reserve.
[recording_bound_64](../Proofs/CryptixProofs/CertiAkita/WeightedRecorderBound.lean)
bounds missed recording by 2⁻³¹⁵ when Q + Nv ≤ 2⁶⁴. This term is
included in the bound below.

The [third-step proof](../Proofs/CryptixProofs/CertiAkita/WeightedUpdateResult.lean)
uses the same root, mask, cursor, extra values, sampled challenges and
three sum-check messages. It charges changes to the database as the
adversary and verifier make queries. The
[weighted opening reduction](../Proofs/CryptixProofs/CertiAkita/WeightedContinuation.lean)
gives

```text
Pr[weighted forgery] ≤ Pr[stopped after three] + Pr[scope mismatch]
                      + (50/64) · ((Q + Nv) / 2¹²⁸)².
```

The scope term vanishes for fixed point, ordinary targets and high-half
weights. The residual concerns the absence of a polynomial of degree
below 8,388,608 that agrees on at least 36,318,558 positions and satisfies
the third folded claim. Discharging it requires the remaining WHIR rounds.
The conclusion then gives all 20 column openings and the mask polynomial,
including both ordinary and sparse functionals on one common set.

At a common query ceiling, [paired_and_weighted](../Proofs/CryptixProofs/CertiAkita/PairedBudget.lean)
charges 221/256 of the target curve for the two information terms.
The 35/256 remaining must cover matrix binding, scope mismatch, the
weighted continuation and any further reduction costs. This adds two
component probabilities. A production Ix theorem still needs to relate
a single false-claim event to these precise experiments, with the correct
query and time costs. The weighted joint privacy proof also remains open.

## IxCC and the scope of the artifact

The [IxCC client](../scripts/check-akita-outer-ixcc.sh) selects the
**compact-only** verifier with `--paired`. The native equivalent is
`--compact`. Use Lean 4.37.1 and Ix revision
`10574de6504530bc41b36917843c86ba17bcdab6`.

The [exported theorem](../Cryptix/CertiAkita/PairedPinned.lean) is
`Cryptix.CertiAkita.OuterAir.Paired.Pinned.accepts`. For a modeled
successful execution printing `#1`, it states exact size, canonical
re-encoding, compactness, setup, the AIR request and the two response
checks on the actual stdin. The separate
[accepts_and_bound theorem](../Proofs/CryptixProofs/CertiAkita/PairedClaim.lean)
uses the same executable predicate. Lean checks the matrix reduction,
oracle simulation and quantified bound separately from the ELF.

To keep the executable closure within the supported subset, the
[19-byte word reader](../Cryptix/CertiAkita/QuadraticResponse.lean)
checks bounds explicitly. The theorem `word_eq` proves equivalence
to the original sparse reader including truncated reads. No IxCC
or grounding checks were changed.

The environment limit is 160 MiB. It applies to the decoder, separately
from the per-proof cap. The build and candidate pin derivation return
5 on successful partial checks. For full validation, independently
authenticate the verifier address, environment root, B2M16 digest of
the anonymous theorem environment and theorem address. Use all four
pins with the full Route D checker and require exit 0.

| Component | Bytes |
| --- | ---: |
| Compact proof on stdin | 97,215 |
| Binary environment, 18,575 constants | 139,824,703 |
| Theorem environment, 19,390 constants | 81,757,489 |
| Detached replay certificate | 60,061,157 |
| Reusable x86-64 Linux verifier including certificate | 202,258,408 |

The compiler grounded the Mode `0x03` executable. Both the detached
certificate replay and `verify-exe` with the expected target and
environment passed. The independent Route D checker returned 0 on the
full artifact. The executable's SHA-256 is
`a0acf99222a8165e4065092e88feb35ff70b238c2d1004459cd1e28bba8b95a3`.
One local execution on an AMD Ryzen AI 9 HX 370 accepted the proof in
47.056 seconds with 24,596 KiB peak resident memory. This timing includes
process launch and setup, and excludes the separate certificate checks.
Both CPU hosts accepted the fixture and rejected all 17 modified inputs.
The negative cases include swapped responses and a frame of exactly
100,000 bytes.

The [four candidate pins](certiakita-paired-review-pins.txt) list the
target, environment, theorem digest and theorem address in that order.
The checker rejected a changed ELF and each pin substitution separately
with exit 3. Compare the pins against an independent export and review
the theorem from a trusted source checkout before relying on them.

```sh
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --paired --build
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --paired --derive-pins
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --paired --route-d "$target" "$envRoot" "$thmDigest" "$theorem"
python3 scripts/akita-ixcc/fixtures.py --paired .lake/akita-paired-ixcc/verify
```

# Signed consistency and private readouts in the third fold

[Check.pinned](../Proofs/CryptixProofs/CertiAkita/DirectTailCheckPinned.lean)
extends the [packed-tail reduction](certiakita-packed-tail.md) through
the third signed tape. It replaces a false packed evaluation in the
residual event with one failed readout test and explicit costs on
the same measured prover. The public packet and the 21- or
22-coordinate terminal obligation are unchanged.

The [constructive recovery extension](certiakita-fork-recovery.md)
replaces the independently supplied second carry with a decoded
column in a separate, conditional retry experiment. Its new controller
and loss terms must be included when using that result.

## What the theorem concerns

The original event is [Route.bad](../Proofs/CryptixProofs/CertiAkita/DirectTailReadout.lean).
At BLAKE2b-512 it requires a pinned native input, successful replay,
a continuation at the resulting pending evaluation and failure of
the [live-column relation](../Proofs/CryptixProofs/CertiAkita/DirectFoldBinding.lean).
The continuation is a parameter. The arithmetic checker must produce
the request from the packet and the commitment root. No readout
label participates in this public event.

[The equation theorem](../Proofs/CryptixProofs/CertiAkita/DirectTailEquations.lean)
relates the verifier's weighted linear check to 1,889 equations on
the same array. The energy coefficient at exponent 1,889 has already
been separated. No digit-range premise enters this equivalence.

| Exponents | Count | Constraint |
|---|---:|---|
| 0–303 | 304 | Previous commitment path F |
| 304–607 | 304 | Quadratic partial commitment path H |
| 608 | 1 | Reconstruction of the incoming trace value |
| 609–1,632 | 1,024 | Matrix image of the signed response |
| 1,633–1,888 | 256 | Contraction of the response against the incoming point |

[Witness.resolve](../Proofs/CryptixProofs/CertiAkita/DirectTailSignWitness.lean)
gives three alternatives when a committed previous vector has a
wrong evaluation. Its F path can disagree with the stored path, the
stored response can differ from the honest signed response, or the
stored partials and true partials can differ while agreeing under
the signed sum. The first two cases give bounded disagreements on
the shared setup. The last case leads to the oracle and paired
comparison costs below.

## The signed challenges

The [physical prefix](../Proofs/CryptixProofs/CertiAkita/DirectTailSignStable.lean)
ignores PLane03. Given the complementary table, a measured packet
determines its seed. A mathematical registry picks the most likely
eligible pair of partial tables per complementary table and 64-byte
seed. It receives no private execution identifier.

When the measured pair agrees with the registry, a nonzero difference
at a chosen coordinate permits at most one matching shell with all
other lanes fixed. [Relabeling](../Proofs/CryptixProofs/CertiAkita/DirectTailSignBound.lean)
transports the single-lane bound through an involution of all physical
addresses. It preserves every message, the query count and the
output probability. There is no multiplier for the 45 or 69 blocks.

For a disagreement at a common key, two copies refresh only PLane03.
Both prefix runs and both PFold03 answers agree with their evaluations
on the primary table. Distinct messages with equal seeds give a physical
digest collision. Identical messages fix the previous claim and H.
Different previous vectors then give a second-commitment disagreement.
Different stored partials with the same previous vector give a conflict
at H. [The comparison](../Proofs/CryptixProofs/CertiAkita/DirectTailSignPair.lean)
uses the actual measured labels and selected messages.

## Costs and assumptions

Q counts prover queries. The theorem bounds the public failure
probability by the following sum.

```
Pr[failed private readout on an issued packet]
+ earlier single and four paired comparison charges
+ sqrt(product overlap × third-commitment row limit)
+ signed single-run row limit
+ sqrt(signed overlap × (paired row limit + PFold03 digest limit))
+ (289/16384) ((Q+81)/2^128)^2
+ disturbance of the projected output law
```

The oracle coefficient includes 193/16384 for the two earlier folds
and trace, 32/16384 for the energy product and 64/16384 for the
signed projection. The PFold03 limit concerns physical answers on
the primary table. [Its specialization](../Proofs/CryptixProofs/CertiAkita/DirectTailSignScore.lean)
uses full inputs and BLAKE2b-512 digests. The assumptions have
no numerical instantiation here.

| Comparison | Query ceiling including prover | Internal evidence |
|---|---:|---|
| Third-commitment pair | 2Q | Both recovered arrays |
| Signed single | Q + 1,569 | First matching normalized row from four candidates |
| Signed pair | 2Q + 2,998 | Two distinct seed inputs or first matching normalized row from at most 134 candidates |

[Prefix replay](../Proofs/CryptixProofs/CertiAkita/DirectTailSignStream.lean)
uses at most 1,499 calls. The single run allows 70 more for the new
seed and live lanes. The paired CPU program uses two prefixes on
the primary port. [Billing](../Proofs/CryptixProofs/CertiAkita/DirectTailSignProgramsCost.lean)
includes the preparations, routing overhead, memory widths, CPU
execution and output reservation. Implementations of the billed
plans are hypotheses. The evidence stays off the public wire.

The [eleven row families](../Proofs/CryptixProofs/CertiAkita/DirectTailSignRowsShape.lean)
have profile-specific dimensions and bounds. The maximum centered
amplitude R obtained from the checked energy is 18,359,442 on
A26/A27 and 25,112,522 on C30. The F path uses R+8 for its main
row and R+1 for each binary row. H uses 2R. The response bound
is R plus the honest response height. The old digit comparison
keeps its original bounds. The weak bound in the product comparison
remains separate.

## The outstanding readout test

[Check.verify](../Proofs/CryptixProofs/CertiAkita/DirectTailCheckLoss.lean)
checks the setup size and four arrays in the private experiment.

1. The live cells must produce the initial public commitment.
2. The first and second carries must have exact active lengths,
   fit the recorded radius of at most eight and match the images
   read from their two range headers.
3. The third array must have the exact length, centered magnitudes
   at most 2^53−1, the replayed commitment and the replayed flat
   multilinear evaluation. The grid accounts for omitted zero cells.

An execution with any number of missing arrays pays this cost once.
[Check.audit?](../Proofs/CryptixProofs/CertiAkita/DirectTailCheckNative.lean)
derives the input from the public pins, replays the packet, derives
the setup and returns either no result or the pending claim and
the Boolean diagnostic. `Check.failed_blake` connects the false
case to the loss event. The release verifier must never request
these private arrays.

[Check.after_queries](../Proofs/CryptixProofs/CertiAkita/DirectTailCheckFinal.lean)
removes disturbance when both labels are copied after the last
prover query. That timing alone gives no guarantee that the arrays
remain available. Earlier copies retain the disturbance term.

## Reproduction and open work

Run these from the matching Proofs project on the CPU host.

```bash
lake build --wfail CryptixProofs.CertiAkita.DirectTailSignAudit
lake env lean --run ../scripts/CheckAkitaTailSigned.lean
lake env lean --run ../scripts/CheckAkitaTailReadout.lean --full
```

The controls cover three profiles, eleven row families, 24 oracle
addresses, malformed lengths, signed boundaries and two full-length
synthetic third arrays with a zero setup. The six native packages
still end at the line. The two public synthetic tail fixtures test
the byte reader separately.

The main extraction objective is to bound the failed-readout
probability for a realizable strategy. That requires the decoder,
observation timing, any collapsing or rewinding loss, and computational
costs on the shared setup. A terminal opening must authenticate the
remaining value without disclosure. The p275 parameter certificate,
native Aiur arithmetic and CheckEnv connection, total error bound and
grounded Route D verifier remain open. Route B privacy requires its
own joint-view proof.

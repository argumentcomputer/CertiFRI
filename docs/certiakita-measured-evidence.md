# Evidence and costs for the pinned direct verifier

The [packed tail extension](certiakita-packed-tail.md) reuses this
recorded state. It adds a metered comparison for the third commitment
and a separate row game for the new dimensions. The five comparisons
in this note concern the prefix through the line.

## What changed

[Pair.pinned_sound](../Proofs/CryptixProofs/CertiAkita/DirectPairSound.lean)
is a conditional reduction for the same full-width PCS failure event
as [Physical.byte_event](../Proofs/CryptixProofs/CertiAkita/DirectSignedPinned.lean).
The event requires continuation without a committed live vector that
opens at the arithmetic verifier's own request. The public byte reader
still stops at the packed opening. Neither the verifier's wire format
nor its acceptance boundary changed.

The [previous signed-fold proof](certiakita-signed-folds.md) charged
one disagreement mass and four comparison probabilities. All five
now have explicit oracle programs for producing evidence. The
[single-outcome program](../Proofs/CryptixProofs/CertiAkita/DirectPairFind.lean)
uses the first and second recorded labels and the selected packet.
A [paired run](../Proofs/CryptixProofs/CertiAkita/DirectPairRun.lean)
uses two independent preparations and retains just their two measured
work words.

### The exact observed inputs

The old admission test said some valid predecessor and partial path
could explain a label. That allowed a proof of a disagreement without
identifying its inputs with the measured arrays. The new
[attestation](../Proofs/CryptixProofs/CertiAkita/DirectSignedProblem.lean)
fixes the header selected in that execution and the exact arrays
returned by its decoder. [Pair.initial_hit and carried_hit](../Proofs/CryptixProofs/CertiAkita/DirectPairObserved.lean)
use those values in the comparisons. The original profile, width
flag and derived shared setup must agree.

For a pair with the same visible key, the first preparation queries
the primary oracle. The second switches to an independent oracle
on just the hidden addresses. The [joint distribution](../Proofs/CryptixProofs/CertiAkita/DirectPairOracleLaw.lean)
uses one oracle on the table-select bit and the physical address.
The extra control starts and ends clear. The reversible mask circuit
clears its [borrowed scratch](../Proofs/CryptixProofs/CertiAkita/DirectPairMaskTape.lean)
after each call.

The product mask now reserves every address with the product
personalization and the fold tag at message offsets [16,32).
This includes malformed messages with that prefix. The
[region proof](../Proofs/CryptixProofs/CertiAkita/DirectProductLabel.lean)
places every live product query in its own region and proves the
regions disjoint. Range and sum tests inspect offsets [8,24).
Trace and signed-lane tests use the personalization. The CPU
[byte selectors](../Proofs/CryptixProofs/CertiAkita/DirectPairMaskSelectors.lean)
agree with the charged bit programs on every physical address,
including truncated messages.

## What is returned

[Pair.pinned_scored](../Proofs/CryptixProofs/CertiAkita/DirectPairPinned.lean)
charges success of the actual candidate searches without requiring
a conjectured conversion from a bad event to an arbitrary game score.
Each search scans a [bounded list](../Proofs/CryptixProofs/CertiAkita/DirectPairReportCandidate.lean)
with [pickPinned](../Proofs/CryptixProofs/CertiAkita/DirectPairCheck.lean).
A setup receipt is required when reusing a previously verified setup.
Rechecking the setup gives the same result. Rejected inputs may produce
no evidence.

The [metered postprocessors](../Proofs/CryptixProofs/CertiAkita/DirectPairMachine.lean)
must emit the normalized result, including the work to obtain it.
There are two distinct success predicates.

* **Short vector.** For an actual pair of different columns with equal
  matrix image, emit the difference in the first vector slot and zero
  in the second. [Pair.kernel_of_row](../Proofs/CryptixProofs/CertiAkita/DirectPairKernel.lean)
  proves the result is nonzero, annihilated by the setup matrix and
  bounded coefficientwise by B. For n polynomials of degree below d,
  the sum of squares of centered coefficients is at most n × d × B².
  The matrix dimensions, setup, prefix reads and B must match a
  [supported shape](../Proofs/CryptixProofs/CertiAkita/DirectPairReportShape.lean).
* **Digest disagreement.** Emit two distinct complete inputs and their
  16-byte personalization with equal BLAKE2b-512 output. The allowed
  domains are the commitment root and two fold seeds. Only the signed
  comparisons can incur this charge.

The [fixed evidence port](../Proofs/CryptixProofs/CertiAkita/DirectPairWire.lean)
reserves 2,147,483,747 bits, about 256 MiB. This is a conservative
internal extraction cost for two full padded vectors, shape metadata
and a 48-bit bound. The [coverage proof](../Proofs/CryptixProofs/CertiAkita/DirectPairWireCoverage.lean)
includes invalid jobs and the absent-output case. The evidence
port contributes no bytes to a user's Akita packet.

## Resource reservations

Here Q is the query count of the recorded strategy, which must match
the original prover. Each pair makes 2Q calls before comparing the
outputs. One additional address bit selects a table without a second
query. The selectors use 2,028 ticks and 289 scratch bits per digit
selector invocation or 291 ticks and 145 scratch bits per lane
selector invocation. A routed oracle call invokes its selector twice.
The second preparation retains the first measured work word.

| Evidence program | Maximum candidates | Total query reservation |
|---|---:|---:|
| Single outcome | 14 | Q + 1,389 |
| First digit array | 259 | 2Q |
| Second digit array | 131 | 2Q |
| First signed lanes | 1,032 | 2Q |
| Second signed lanes | 263 | 2Q + 2,266 |

The [single scan](../Proofs/CryptixProofs/CertiAkita/DirectPairSingle.lean)
reuses the first bank of at most 1,024 digests. Rebuilding the child
header needs at most 109 additional range and product calls. Its own
bank needs at most 256. A comparison of two child headers can use
the primary oracle for both reconstructions because the first
endpoint is unchanged by replacing the second lane domain. Each
[reconstruction](../Proofs/CryptixProofs/CertiAkita/DirectPairReplay.lean)
costs at most 1,133 calls.

The verifier itself never runs these auxiliary experiments.
[Programs.reservations](../Proofs/CryptixProofs/CertiAkita/DirectPairBudget.lean)
keeps the five budgets separate. Each time and width bill also
includes the actual circuit and the reserved postprocessing program.
The query counts alone cannot establish computational security.

## Combining the bounds

For comparison j, let Rⱼ be the sum of the applicable game limits
evaluated at that comparison's resource reservation. Let U be
unfinished mass, D the readout disturbance, and R₀ the single
short-vector game limit. The theorem gives

```text
Pr[continued public PCS failure]
 ≤ U + R₀ + Σⱼ √(Sⱼ × Rⱼ) + (193/16384) × ((Q+81)/2¹²⁸)² + D.
```

For each outside oracle, sum the conditional disagreement probabilities
over its visible keys and then average over outside oracles. This
defines Sⱼ. [Overlap.cs](../Proofs/CryptixProofs/CertiAkita/DirectPairOverlap.lean)
proves the estimate by Cauchy–Schwarz, including keys of zero mass.
The factor can exceed one. It is at most the expected number of keys
supporting any disagreement. The alternative
`Pair.pinned_cutoff` retains four explicit rare-key terms instead.

## Boundaries of the result

The theorem requires two useful quantum readouts, a live decoder and
a matching recorded circuit. U includes missing weak openings, wrong
lengths, an incorrect packed evaluation and failure to recover a
matching initial commitment. No numerical bounds are provided for
U, D, Sⱼ or the rare-key masses.

The [game limits](../Proofs/CryptixProofs/CertiAkita/DirectPairGames.lean)
are explicit hypotheses on finite programs. Applying them requires
actual verified command lists for the five postprocessors, a justified
setup model, and concrete bounds at the resulting resource budgets.
The calculated row radii do not constitute a p275 parameter approval
or an MSIS hardness estimate. Fixed BLAKE2b calls outside the priced
oracle regions still require their own security argument.

The compact terminal, the native arithmetic and LogUp relation to
CheckEnv, the total budget and the final Route D objects under reviewed
pins remain open. Route B privacy is separate. See the [direct status](certiakita-direct-qrom.md)
for measured byte counts. The CPU regression command from the proof
project on a build host is `lake env lean --run ../scripts/CheckAkitaPair.lean`.

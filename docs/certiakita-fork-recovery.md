# Constructive recovery from signed responses

[The conditional theorem](../Proofs/CryptixProofs/CertiAkita/DirectForkRuntime.lean)
recovers the **second carry** from neighboring third-fold responses.
[The measured controller](certiakita-retry-controller.md) now
realizes its retry law and prices the two causes of disagreement.
The inputs are measured live cells, the first carry and the third
readout. Earlier proofs required the measured output to supply the
second carry as well. This reduction trades that requirement for
fresh preparations and explicit loss terms. It does not establish the production 128-bit bound.

This is a private extraction experiment. The public verifier still
uses [the same wire](certiakita-packed-tail.md) and produces the same
pending claim. The controller, array checks and response tables
are never transmitted.

## What is recovered

For one block b, hold the other lane answers fixed. Let c and d be
distinct signed challenges in the degree-256 ring. Let Z and Z′ be
the two recorded responses in the degree-1,024 ring. The candidate
column Y is determined by

```
ι(c − d) Y = Z − Z′            ι(f)(X) = f(X⁴)
```

[The executable inverse](../Cryptix/CertiAkita/DirectForkInverse.lean)
halves the dimension eight times. At each step the product of f(X)
and f(−X) has only even terms. Recurse on those coefficients and
lift the inverse back through the norm. The final product must equal
one. [Totality](../Proofs/CryptixProofs/CertiAkita/DirectForkInverse.lean)
uses the previously proved p275 cancellation result. Equal challenges
are rejected. Every distinct valid pair has an inverse.

[The block decoder](../Cryptix/CertiAkita/DirectForkBlock.lean) verifies
the changed coordinate and the off-coordinate agreement. It computes
one inverse per block and stores the quotient rows before subsequent
coefficient reads. Equal input rows have a proved zero shortcut.
[The exact characterization](../Proofs/CryptixProofs/CertiAkita/DirectForkBlock.lean)
identifies the unique solution without an honesty or range premise.

For the first fold, the decoder reconstructs three balanced words
from the stored nibbles before reading the signed response. It
reassembles the live cells from eight planes per position. For
the second fold, the decoder reads five radix-16 digits per
coefficient. [The first two physical instances](../Proofs/CryptixProofs/CertiAkita/DirectForkSourceSupport.lean)
prove exact reconstruction when the anchor and retained responses
agree with the same input. Establishing those equations against an
arbitrary prover remains open.

## Third-fold consistency

The [third-fold theorem](../Proofs/CryptixProofs/CertiAkita/DirectForkThird.lean)
does not require honest responses. The anchor and its neighboring
observations must pass the actual matrix and contraction equations,
with common incoming images and partials. Linearity isolates one
image and one contraction per changed coordinate. Cancellation
fixes the image and quadratic partials of the recovered block.

The [F path test](../Cryptix/CertiAkita/DirectForkPaths.lean) recomposes
and re-encodes the radix planes and both binary levels. The check
depends only on the third array. The decoder also checks radius
eight and every slot omitted by the stored length. Nonzero padding
cannot disappear when the candidate is flattened. On success, the
recovered array opens the preceding commitment and supplies the
correct packed trace evaluation.

The [physical packet proof](../Proofs/CryptixProofs/CertiAkita/DirectForkPaired.lean)
allows new tail commitments, energies, nonces and output points in
the other runs. Only one PLane03 answer changes. PFold03 remains
on the primary table. Distinct input frames at the same seed
give a digest disagreement. Identical frames fix the previous
claim and H. Disagreements on F or H give explicit shared-matrix
rows using the checked amplitude bounds. [Delivery](../Proofs/CryptixProofs/CertiAkita/DirectForkDelivery.lean)
keeps these events and decoder rejections separate. It assumes
neither an accepted prior opening nor the truth of the application.

[The private readout](../Proofs/CryptixProofs/CertiAkita/DirectForkReadout.lean)
supplies the second carry to the earlier four-array diagnostic. `complete_blake` identifies a passing diagnostic on the
same native packet and pending value.

## What the retry bound charges

[Admission](../Proofs/CryptixProofs/CertiAkita/DirectForkAdmission.lean)
runs the prefix and the tail and consults the supplied continuation.
Only a successful packet returns its seed. The relation being proved
never participates in choosing the other runs. The anchor may be
restricted to a false application in the [probability argument](../Proofs/CryptixProofs/CertiAkita/DirectForkMarginal.lean).

The controller starts a fresh prover on each attempt. It waits for
a different decoded challenge and acceptance at the same seed. It
keeps one successful work word and replacement digest per live lane.
A single retry cap R covers all lanes and all failures. Define m as
45 for A26/A27 and 69 for C30, Q as the original query count and L
as the continuation's query cap. The setup and arithmetic callback
are fixed as in the public theorem.

| Quantity | Bound |
|---|---:|
| Admission queries per preparation | 1,592 + L |
| Preparations including anchor | 1 + R |
| Original history bound N | (1 + R)(Q + 1,592 + L) + m |
| Constructed controller calls B with cached lane answers | (1 + R)(Q + 1,592 + L) |
| Correction scratch per reused tape | 9,440,749 bits |
| Additional ticks per corrected query | 18,882,520 |

[The history law](../Proofs/CryptixProofs/CertiAkita/DirectForkBudget.lean)
sums over the actual failed words and replacement digests. The
physical reprogramming circuit uses the cached old answers and
clears its scratch. Every supported history fits N. The
[separate controller construction](certiakita-retry-controller.md)
retains the original cache and charges actual addressed gates. The
scratch and tick entries above describe the history correction alone.

Let K be the sum of occupied lane fibers over the measured seed
partition. This is a property of the acceptance distribution.
[The admissible seed set](../Proofs/CryptixProofs/CertiAkita/DirectForkSeedPool.lean)
gives an upper bound of m times the mean number of distinct eligible
seeds. An adaptive prover can have many such seeds. The proof does
not set K equal to m or assume a fixed seed.

[The joint transfer](../Proofs/CryptixProofs/CertiAkita/DirectForkTransfer.lean)
covers a missing observation in the anchor or any retained reply.
It accounts for the bias of the waiting procedure. With Ω equal to
the per-preparation observation loss, the combined deficit for
retry exhaustion and missing observations is bounded by

```
(m + 1) Ω + (2⁻²⁶⁷ + 1/R) K
```

The repeated-draw term occurs once. Ω includes the probability
that the proposed third column fails its private check, the square
root of the measured overlap times the metered third-row limit,
and the energy product's oracle price. The basic all-lane collection
needs at least m attempts to have positive mass. A small deficit
can require many more.

## Meaning of the combined bound

The [pinned history theorem](../Proofs/CryptixProofs/CertiAkita/DirectForkRuntime.lean)
uses the original public failure event. It assumes the specified
row limits and CPU implementations, plus a strategy for the retry
controller. For each fixed oracle, the controller must put at least
the computed retained mass on every joint output label. That label
contains the original work word, neighboring digests and work words,
and the original lane digests. [The output decoder](../Proofs/CryptixProofs/CertiAkita/DirectForkOutput.lean)
uses these values without additional access to the oracle. This
controller premise is independent of application truth.
[Control.pinned_metered](../Proofs/CryptixProofs/CertiAkita/DirectControlMetered.lean)
constructs a finite controller with a projection from its full work
register. Its concrete runtime and game limits remain open.

The [two-query-count inequality](../Proofs/CryptixProofs/CertiAkita/DirectForkPrice.lean)
prices the earlier reductions at the controller's query count.
With both strategies bounded by N, the covered oracle term is at
most the following coefficient times `((N+81)/2^128)^2`.

| Profile | Coefficient | Measured third-column multiplier |
|---|---:|---:|
| A26, A27 | 1,665 / 16,384 | 46 |
| C30 | 2,433 / 16,384 | 70 |

The bound also charges missing live cells or first carry on the
anchor, the non-oracle parts of the trial and readout costs above, unresolved row and
digest events, noncanonical anchor data, out-of-range or nonzero
padded solutions, and the earlier computational games at their
billed costs. The explicit values of R, K and N matter. These
coefficients alone provide no end-to-end security level.
The [newer bound](certiakita-retry-controller.md) charges the
retained-family row event to a measured game and the PFold03 digest
event to the shared oracle.

## CPU controls and release status

Run these checks in the matching checkout on the CPU build host.

```bash
lake build --wfail Cryptix.CertiAkita.DirectForkRecover
lake env lean --run scripts/CheckAkitaFork.lean --full
cd Proofs
lake build --wfail CryptixProofs.CertiAkita.DirectForkAudit
```

[The test](../scripts/CheckAkitaFork.lean) constructs the signed
responses independently by adding sparse monomials with negacyclic
wrap. It checks unchanged or wrongly changed lanes, the inverse
identity, the signed layouts, canonicality of the image and binary
encodings, oversized lengths, radius violations and nonzero padding.
The full tests reconstruct and compare all 11,608,064 A26 or
17,899,520 C30 cells. Synthetic source data have only one live term
per block plus one term at the last live address. These tests
measure neither a dense prover nor an adversarial quantum strategy.

The direct wire still needs its terminal opening. Native field-2
fixture generation after the trace, production p275 parameter
approval, recovery through the two earlier folds against arbitrary
provers, efficient metered comparisons, the Aiur relation and aggregate
budget, and complete Route D certification are outstanding. Route B
privacy remains a separate goal. No F9 tag is enabled by this work.

# CertiAkita direct fold equations

The [signed-fold reduction](certiakita-signed-folds.md) extends this
fixed-tape result with the signed challenge probabilities, concrete
integer response bounds and four fresh-run comparisons.

## What the pinned theorem establishes

[Fold.pinned_reduction](../Proofs/CryptixProofs/CertiAkita/DirectFoldPinned.lean)
bounds a continuation for which no live array explains the pinned
arithmetic request. The prover selects a packet after Q quantum
queries. A continuation can depend on the entire oracle table, the
measured output and the resulting packed claim. The bound uses
unconditional mass on this joint distribution.

The public relation includes the canonical 197-byte strict claim,
its B2M16 root and full digest, the 160-byte leaf row, its framed
digest, the selected VK authentication digest, layout and context.
[Application](../Proofs/CryptixProofs/CertiAkita/DirectFoldBinding.lean)
requires one live array of exactly the public length. The derived
setup and that array must produce the public commitment. The same
commitment root enters the arithmetic callback, and the returned
value must equal the array's original multilinear evaluation at
the returned point.

At BLAKE2b-512, `byte_failure` identifies this event with the native
byte reader followed by the supplied continuation. `byte_count`
identifies the successful prefix length. The native result is still
a **pending packed claim**. The probability theorem is for the
specified random-oracle experiment. It does not establish a concrete
fixed-hash security level or an IxVM execution theorem.

## Interpreting the two batches

For each fold, the upper five coefficients give the signed digit
evaluations. The [probe](../Proofs/CryptixProofs/CertiAkita/DirectFoldProbe.lean)
uses injectivity of degree-1,888 evaluation over the actual p275² field.
The [coefficient theorem](../Proofs/CryptixProofs/CertiAkita/DirectFoldCoefficients.lean)
and [equations_iff](../Proofs/CryptixProofs/CertiAkita/DirectFoldEquations.lean)
prove both directions between the remaining identity at all batching
scalars and 1,889 individual rows. The indexing agrees with the
existing [Radix16 order](../Proofs/CryptixProofs/CertiAkita/DirectFoldOrder.lean).

| Powers | Rows | Recovered equation |
|---|---:|---|
| 0–255 | 256 | Main matrix on the predecessor images equals the first decoded bit planes |
| 256–287 | 32 | First compression equals the second decoded bit planes |
| 288–303 | 16 | Second compression equals the predecessor payload F |
| 304–559 | 256 | Main matrix on the partial evaluations equals the other first bit planes |
| 560–591 | 32 | First compression equals the other second bit planes |
| 592–607 | 16 | Second compression equals the partial payload H |
| 608 | 1 | Recovered partial evaluations give the incoming scalar |
| 609–1,632 | 1,024 | Response image equals the challenge-weighted predecessor images |
| 1,633–1,888 | 256 | Response contraction equals the challenge-weighted partial images |
| 1,889–1,893 | 5 | The four signed lanes and the binary lane match the range proof |

The first projection reads four adjacent nibbles per compact coordinate
and adds 2,184. The second reads each digit separately. The two
[physical path proofs](../Proofs/CryptixProofs/CertiAkita/DirectFoldBaseRows.lean)
use the same setup prefix. Their binary matrices read exactly the
73,728 suffix entries from each registered array. The
[response equations](../Proofs/CryptixProofs/CertiAkita/DirectFoldResponseEquations.lean)
use a shared quadratic-field tensor for both row groups in each fold.
The [base-field decoding](../Proofs/CryptixProofs/CertiAkita/DirectSignedResponse.lean)
and [centered bounds](../Proofs/CryptixProofs/CertiAkita/DirectSignedResponseBound.lean)
now identify the physical response entries.

## Why the first scalar is no longer an independent obligation

1. Start with two lengths and the packed opening. Recover the
   evaluation before the conjugate line, the child digits and the
   child equations using the price already charged for these draws.
2. [Decode the child image](../Proofs/CryptixProofs/CertiAkita/DirectFoldDigits.lean)
   in 32 base-16 planes per real or imaginary coordinate. If these
   partials agree with the first array, the
   [previous-vector equality](../Proofs/CryptixProofs/CertiAkita/DirectFoldPrevious.lean)
   gives the exact first successor scalar including zero padding.
3. Recover the parent digits and equations, then decode the parent
   in eight base-65,536 planes per component. Given the committed
   live cells and matching partials, the
   [evaluation theorem](../Proofs/CryptixProofs/CertiAkita/DirectFoldEvaluation.lean)
   gives the scalar requested by the arithmetic checker.

[The two reports](../Proofs/CryptixProofs/CertiAkita/DirectFoldReport.lean)
preserve the selected headers, root, shared setup, image paths and
all ten digit claims. There is no assumption of independence across
folds. Consistency of the recovered partials with each predecessor
remains a substantive extraction condition.

## Which failure terms remain

For any two-readout plan satisfying the radius condition and a decoder
from the two labels to candidate live cells, the bound is

```text
Pr[continued and the public PCS relation fails]
 ≤ measured failure mass
   + conditional disagreement on the first registry
   + conditional disagreement on the second registry
   + (65/16384) × ((Q+81)/2¹²⁸)²
   + disturbance of the original joint oracle and readout law.
```

[PhysicalMiss](../Proofs/CryptixProofs/CertiAkita/DirectFoldShared.lean)
charges missing weak openings, incorrect lengths, a wrong packed
evaluation, and consistency failures on the same continued execution.
The exact length and the measured first opening force the setup used
to compare the child F path. This comparison has no separate unknown
setup-equality premise.

[Canonical comparison](../Proofs/CryptixProofs/CertiAkita/DirectFoldComparison.lean)
distinguishes a missing original commitment from a wrong decoded
partial image. Equal H payloads and distinct decoded images give a
same-setup row disagreement. With a different H payload, either F
has a row disagreement or its entire recovered path agrees with
the canonical one. The [signed branch argument](../Proofs/CryptixProofs/CertiAkita/DirectSignedBranches.lean)
now reduces the latter case to a bounded response disagreement or a
charged prediction event. The coefficient difference radii for the main rows are
65,535 for the first fold and 15 for the child. Both bit stages have
radius 1. These are algebraic bounds with no hardness estimate.

The [prediction and transport versions](../Proofs/CryptixProofs/CertiAkita/DirectFoldNative.lean)
give alternative disturbance bounds. Separately, `pinned_metered`
bounds the same event by the joint oracle term plus an explicit
refreshed-experiment loss times an advantage evaluated at the
converted computation's bill. This requires a real conversion and a
resource-bounded game limit. These alternative bounds must not be
counted twice.

The plan, useful labels, live decoder, numerical failure bounds,
adversarial extraction and reviewed computational assumptions
are open. So are the arithmetic and remaining oracle costs, the
compact terminal, the production Route D objects and the separate
Route B privacy theorem. See [direct status](certiakita-direct-qrom.md)
for byte counts and the unchanged release gates.

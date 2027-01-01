# Signed challenges in the direct CertiAkita proof

The [measured evidence proof](certiakita-measured-evidence.md)
extends this result with a deterministic witness search, reversible
oracle selectors, and separate games for the hash and matrix outputs.

## Result at the public verifier

[Physical.pinned_fresh](../Proofs/CryptixProofs/CertiAkita/DirectSignedSound.lean)
bounds the probability that the pinned reader reaches a continuation
without a committed live column vector satisfying its arithmetic opening
request. It applies to a Q-query quantum prover and a two-label
measurement plan with coefficient radius at most eight. The continuation
may inspect the selected output, the resulting packed claim and the
entire oracle table.

[Physical.byte_event](../Proofs/CryptixProofs/CertiAkita/DirectSignedPinned.lean)
identifies that event at BLAKE2b-512 with the executable byte reader,
the pinned 197-byte statement, the 160-byte public row and the original
multilinear evaluation. The [underlying relation](certiakita-fold-equations.md)
requires the exact live length and the same 256-byte commitment that
seeded the front end.

The probability statement concerns a single random oracle at the
covered physical addresses. Its bound is

```text
Pr[continued without a live witness to the PCS relation]
 ≤ mass of missing readouts, terminal or initial opening failures
   + mass of single-outcome path and response disagreements
   + four fresh-run bounds
   + (193/16384) × ((Q+81)/2¹²⁸)²
   + disturbance of the joint oracle and projected output law.
```

All terms refer to the same public input. The joint oracle term is
only one part of the error. A decoder from two labels to live cells
is an argument to the theorem. A useful decoder for an arbitrary
adversarial prover remains to be constructed.

## Where the two new charges come from

The [conditioned product proof](../Proofs/CryptixProofs/CertiAkita/DirectSignedJoint.lean)
allows the products to depend on the signed responses. The signed
personalizations are disjoint from the product, range and trace regions.
The [carried seed](../Proofs/CryptixProofs/CertiAkita/DirectSignedStable.lean)
can depend on the whole first product execution. Hiding the second
lane domain leaves that execution and the second seed unchanged.

For each fold, equality of the predecessor path F with its canonical
encoding identifies the full image contribution. The
[response alternative](../Proofs/CryptixProofs/CertiAkita/DirectSignedResponses.lean)
then gives a bounded disagreement on the shared matrix or equality of
two signed convolutions. The proof uses the following representations.

| Fold | Source coefficients | Response limbs | Centered interval | Difference radius against the honest response |
|---|---|---|---|---|
| First | Eight balanced planes | Three in radix 65,536 | −32,768 through 32,767 per limb | 32,768 × (1 + 65,536 + 65,536²) + width × 64 × 32,768 |
| Second | The first array with its weak bound of eight | Five in radix 16 | −8 through 7 per limb | 8 × (1 + 16 + 16² + 16³ + 16⁴) + blocks × 64 × 8 |

In particular the proof of the child alternative does not assume
the first product's eventual signed range conclusion. The
[integer bounds](../Proofs/CryptixProofs/CertiAkita/DirectSignedResponseHonest.lean)
and [matrix alternatives](../Proofs/CryptixProofs/CertiAkita/DirectSignedResponseConflict.lean)
are deterministic statements. They supply no numerical hardness assumption.

If the saved and actual partials differ, select one differing block.
For fixed other lanes, the [signed cancellation argument](../Proofs/CryptixProofs/CertiAkita/DirectSignedMaskDifference.lean)
allows at most one decoded challenge at that block. The
[masked bound](../Proofs/CryptixProofs/CertiAkita/DirectSignedMaskProblem.lean)
permits the seed and selected block to depend on all oracle answers
outside the fold's signed domain. The target can additionally use the
remaining lanes. It costs `8 (Q+2)² / 2²⁶⁷ + 2 / 2⁵¹²` per fold, with
no width multiplier.

[Physical.signed_le](../Proofs/CryptixProofs/CertiAkita/DirectSignedBudget.lean)
uses the existing query shift to cover the two additive digest terms.
Each signed price contributes at most 64/16,384 times the squared
factor, on top of the 65/16,384 for both products, both range checks
and the trace line.

| Layout | Distinct signed addresses | Successful range, product and line calls | Sum |
|---|---:|---:|---:|
| A26, A27 | 640 | 199 | 839 |
| C30 | 1,280 | 207 | 1,487 |

[Physical.addresses and counts](../Proofs/CryptixProofs/CertiAkita/DirectSignedCounts.lean)
count the two signed vectors using their actual seeds and distinct
personalizations. These sums exclude recomputation, the setup, commitment
root, fold seeds, session hashes, arithmetic and terminal. The shift
81 in the bound comes from an individual oracle argument. It is
independent of these totals.

## Accounting for conflicting outcomes

[Selection.registry](../Proofs/CryptixProofs/CertiAkita/DirectSignedSelection.lean)
takes a conditional mode of admitted pairs of saved and actual partial
tables. A key contains the masked oracle and the seed. This is an
analysis construction. The mass charged for disagreement is bounded
by comparing two outcomes on the same key. The
[pair alternatives](../Proofs/CryptixProofs/CertiAkita/DirectSignedPairs.lean)
give a seed or commitment-root hash event, a predecessor disagreement,
or a conflict on the partial path H. Seed inputs are compared using
their [actual framed bytes](../Proofs/CryptixProofs/CertiAkita/DirectSignedSeeds.lean).

For each of the two earlier commitment comparisons and the two signed
comparisons, choose a positive threshold r. The
[fresh comparison](../Proofs/CryptixProofs/CertiAkita/DirectSignedResample.lean)
bounds its conditional charge by

```text
mass of admitted keys with conditional frequency below r
+ mass of a conflicting pair from two fresh runs / r.
```

Frequency is relative to the probability of the outside oracle view.
The second run keeps that view, replaces the hidden answers from an
independent table, and tests the output key again. A
[permutation proof](../Proofs/CryptixProofs/CertiAkita/DirectSignedRefresh.lean)
establishes the law without an efficient sampler for a fixed output key.
For the digit comparisons the hidden addresses are that fold's range
and product queries plus the trace line. For signed comparisons only
the current fold's signed lanes are replaced. [Refresh.paths](../Proofs/CryptixProofs/CertiAkita/DirectSignedFour.lean)
keeps all four thresholds separate.

## Remaining obligations

[Physical.pinned_charged](../Proofs/CryptixProofs/CertiAkita/DirectSignedSound.lean)
replaces the single-outcome disagreement mass by a computational
advantage at the converted circuit's bill, multiplied by the explicit
refresh loss. It requires a circuit realizing the measured prover, a
compatible reader, and a conversion and game limit for those outcomes.
It leaves the four pair terms and readout disturbance separate.

The newer [pair theorem](../Proofs/CryptixProofs/CertiAkita/DirectPairSound.lean)
provides explicit comparison programs and a bound that can replace
the rare-key charges. These still require verified classical program
implementations and numerical estimates for the measured outcomes.
The hash events on roots and fold seeds are explicit. Those hashes
remain fixed computations in this model. No numerical bound on these
events, readout loss or matrix terms has been supplied. The p275
parameters still require review. The compact terminal, front-end
CheckEnv proof, total error curve, production Route D verification
and separate Route B privacy result remain open. No packet format or
executable changed. See [direct status](certiakita-direct-qrom.md) for
the size measurements and release conditions.

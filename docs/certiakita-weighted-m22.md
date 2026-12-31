# Weighted M22 opening soundness and first-tree privacy

The Lean proof now follows the **entire weighted WHIR opening** from
the supplied bytes through the final eight sum-check steps. The opening
bound allows the point and ordinary targets to depend on the adversary.
The remaining input condition concerns the 982 sparse weights produced
by the AIR. A separate privacy theorem covers the first salted tree in
the independent-challenge algebraic experiment.

Both results are components of the [Ix 0.7 plan](certiakita-ix-0.7.md).
The [compact AFQ2 verifier](certiakita-paired-fold.md) still checks one
public statement. Its ELF and four review pins have not changed.

## What to verify first

All the names below are relative to `Cryptix.CertiAkita.BlindedHop`.

| Theorem | Checked conclusion | Boundary |
| --- | --- | --- |
| [`Weighted.Adaptive.opening_at_64`](../Proofs/CryptixProofs/CertiAkita/WeightedAdaptive.lean) | Weighted opening failure is at most (50/64) · 2⁻¹²⁸ | Q + Nv ≤ 2⁶⁴ and all selected weights follow the policy |
| [`Weighted.Adaptive.reduction`](../Proofs/CryptixProofs/CertiAkita/WeightedAdaptive.lean) | Same curve plus the probability of a weight mismatch on acceptance | No restriction on the adversary's choice of weights |
| [`Weighted.Adaptive.envelope_reduction`](../Proofs/CryptixProofs/CertiAkita/WeightedAirBound.lean) | Either accepted envelope verifier yields the opening, up to the same errors | The recorded input must equal the request parsed from that envelope |
| [`Weighted.Adaptive.paired_reduction`](../Proofs/CryptixProofs/CertiAkita/WeightedAirBound.lean) | The two information terms cost at most 221/256 of the common curve | Two experiments, with matrix binding and the weight mismatch still explicit |
| [`Joint.first_tree`](../Proofs/CryptixProofs/CertiAkita/BlindedJointTree.lean) | Quantum acceptance gap for the first tree is at most the keyed salt gap plus 2⁻¹⁷⁸, using `Joint.statistical` | Independent algebraic challenges, fixed openings, disclosed rows recoverable from the public view |

## The opening experiment

[The certificate](../Proofs/CryptixProofs/CertiAkita/BlindedHop.lean)
uses 20 columns, m = 22, initial log blowup 4, three folds per round,
28 work bits and two outside-domain points. The extra blinding variable
gives 23 active variables, an initial domain of 2²⁷ positions and 2²⁴
leaves. The five query counts are 123, 80, 60, 48 and 40. This profile
has its own initialization header. No production dispatch changed.

The adversary uses Q queries. Nv ≥ 32,768 reserves space for the
[weighted recorder](../Proofs/CryptixProofs/CertiAkita/WeightedRecorder.lean),
which takes at most 32,010 queries. In the
[compressed-oracle experiment](../Proofs/CryptixProofs/CertiAkita/WeightedRecorderGame.lean)
the saved adversary output determines the entire input. The
[forgery event](../Proofs/CryptixProofs/CertiAkita/WeightedContinuation.lean)
requires acceptance of that body by `verifyWhirZkWithWeightWith` with
`some em` and absence of a valid opening for the returned root and mask
in the same final database.

With N = Q + Nv ≤ 2¹²⁸ the proved inequality is

```text
Pr[weighted forgery] ≤ Pr[accepted and weights differ from policy(point, targets)]
                       + (50/64) · (N / 2¹²⁸)².
```

The policy is a function fixed before the experiment. The verifier
absorbs a [1,804-byte seed message](../Proofs/CryptixProofs/CertiAkita/WeightedAdaptiveSeed.lean)
encoding the point and targets. The proof uses the stored initialization
key and round-zero absorption to [recover both arrays](../Proofs/CryptixProofs/CertiAkita/WeightedAdaptiveSeedAligned.lean).
It proves the encoding injective at the accepted shape, with digest
collisions charged in the experiment. The sparse weights are absent
from that message. In particular, one cannot pick a policy after seeing
the oracle. `covered_bound` bounds the intersection of forgery with
weight agreement without conditioning on it.

The [opening relation](../Proofs/CryptixProofs/CertiAkita/WeightedAlgebraM22.lean)
requires 20 column polynomials and one mask polynomial, each of degree
below 8,388,608. They agree with their corresponding database words on
**one common set of at least 36,318,558 positions**. Each polynomial
satisfies both the ordinary evaluation and the weighted high-half
functional. This is an existence statement for a recorded opening.
It does not give an efficient extractor for the original Ix witness.

### Why the continuation term disappeared

1. [Execution recording](../Proofs/CryptixProofs/CertiAkita/WeightedExecutionRecorded.lean)
   indexes each stored key by the same cursor, challenger, root and
   verifier execution. The [first transition](../Proofs/CryptixProofs/CertiAkita/WeightedQueryPath.lean)
   uses all 123 positions and the shift from the same work answer.
2. [The subsequent transitions](../Proofs/CryptixProofs/CertiAkita/WeightedTransitionSuffix.lean)
   authenticate the remaining openings and the final 256 coefficients.
   The [weight identity](../Proofs/CryptixProofs/CertiAkita/WeightedQueryGlueTerminal.lean)
   includes the actual added claims. [Terminal peeling](../Proofs/CryptixProofs/CertiAkita/WeightedTerminalPeel.lean)
   pulls back all eight terminal checks. The
   [complete implication](../Proofs/CryptixProofs/CertiAkita/WeightedComplete.lean)
   supplies the successor opening that the earlier third-claim proof needed.
3. [The combined test](../Proofs/CryptixProofs/CertiAkita/WeightedCombined.lean)
   classifies absorption keys by round and work keys by their recorded
   predecessor. The groups are disjoint even for different candidate
   answers at one key. [Scope stability](../Proofs/CryptixProofs/CertiAkita/WeightedScope.lean)
   allows the decoder to use the current database. A single rate of
   (3/4) · 2⁻²⁵⁹ covers all groups. Database changes, digest collisions
   and recording are included in the
   [50/64 coefficient](../Proofs/CryptixProofs/CertiAkita/WeightedCompleteBound.lean).

### How it relates to Ix

[`AirEvent.Bad`](../Proofs/CryptixProofs/CertiAkita/WeightedAirEvent.lean)
quantifies over program and WHIR-verifier envelopes, including the
configuration, full digests and optional bridge. The accepted AIR
section and WHIR body must yield exactly the adversary-selected request.
[The deterministic bridge](../Proofs/CryptixProofs/CertiAkita/WeightedAcceptedAir.lean)
preserves that split, the shared root and the mask at byte offset 68.
Transferring an arbitrary Ix forgery to this experiment still requires
producing the request, accounting for outer queries and justifying the
AIR-derived weights. No theorem here asserts that a valid opening alone
implies a correct execution trace.

For the paired public example, let N bound both Q + Nv and the paired
query count plus 101. When N ≤ 2⁶⁴, `paired_conditional` bounds the sum
of the two component failure probabilities by (N / 2¹²⁸)² if the paired
matrix-binding and weight-mismatch probabilities together fit 35/256
of that curve. Any extra reduction losses need their own accounting.
This is a sum of two probabilities, with no independence assumption.

## Privacy in the independent-challenge game

The [algebraic experiment](../Proofs/CryptixProofs/CertiAkita/BlindedHopHvzk.lean)
requires honest targets and at most 985 fixed, distinct, nonzero sample
points. It exposes both uniform public challenges. The real and
simulated public views have total variation distance at most 2⁻³¹⁹.
The [observer](../Proofs/CryptixProofs/CertiAkita/BlindedObserverWrapped.lean)
can use auxiliary registers entangled with its query register. It can
select its circuit and measurement from the complete classical report.
The separate `reported_advantage` lemma allows two report generators
whose conditional joint laws agree, including aborts, metadata and
retry counts. `wrapped_auxiliary` charges differences in conditional
quantum preparation explicitly.

[`Joint.first_tree`](../Proofs/CryptixProofs/CertiAkita/BlindedJointTree.lean)
combines an algebraic public report with the 2²⁴-leaf tree. It uses
1,600-byte rows and 64-byte salts. The opened set is fixed. The real
unopened rows can depend on all real coins. The disclosed rows must
be computable from the public report. The simulator samples the shown
salts and hidden digests, then builds the layers using the same oracle
available to the quantum observer. The observer may make up to 2⁶⁴
queries **after disclosure**.

| Contribution | Upper bound |
| --- | ---: |
| Replacing independent hidden digests at the salted oracle locations | 2⁻¹⁷⁹ |
| A hidden salt repeats another hidden or disclosed salt | 2⁻⁴⁶⁴ |
| Replacing the independent-challenge algebraic view | 2⁻³¹⁹ |
| Replacing the keyed salt table by uniform independent salts | `Keyed.byteGap (Keyed.byteTest t)` |

The [actual leaf address](../Proofs/CryptixProofs/CertiAkita/BlindedLeaf.lean)
hashes payload followed by salt under `whirZkLeaf`. It has no row
index. The [freshness proof](../Proofs/CryptixProofs/CertiAkita/BlindedSaltFresh.lean)
therefore charges possible repetitions even when the row payloads
coincide. The [keyed experiment](../Proofs/CryptixProofs/CertiAkita/BlindedKeyedBytes.lean)
uses `Prover.deriveZkLeafSalt` with a uniform 32-byte key. The gap is
for the specified bounded test on a whole salt table. There is no
concrete PRF advantage estimate or efficiency theorem for that test.

[`Leaf.m22`](../Proofs/CryptixProofs/CertiAkita/BlindedLeafProfile.lean)
also covers each of the five trees separately with independent salts.
These bounds do not establish privacy for the correlated five-tree
transcript. The weighted AIR mask, adaptive Fiat–Shamir opening sets,
pre-disclosure queries, actual retry behavior and the joint simulator
for the complete proof and oracle still require proofs.

## Recheck

Use Lean 4.37.1 and the locked project dependencies. The
[umbrella](../Proofs/CryptixProofs/CertiAkita.lean) imports the statement
and axiom guards, including
[weighted openings](../Proofs/CryptixProofs/CertiAkita/WeightedCompleteAudit.lean),
[adaptive inputs](../Proofs/CryptixProofs/CertiAkita/WeightedAdaptiveAudit.lean)
and the [joint experiment](../Proofs/CryptixProofs/CertiAkita/BlindedJointAudit.lean).
The [client check](../scripts/CheckAkitaWeighted.lean) imports the umbrella
alone, applies the opening theorems with Nv = 32,768 and derives the
first-tree bound with the keyed byte test. Run it directly after the
build, or as part of the full replay.

```sh
scripts/check-options.sh
scripts/check-locks.sh
(cd Proofs && lake build CryptixProofs.CertiAkita && lake env lean -DwarningAsError=true ../scripts/CheckAkitaWeighted.lean)
scripts/check-akita-qrom.sh
(cd Proofs && lake build CryptixProofs && lake env lean ../scripts/CheckAxioms.lean)
```

A production `verifyIxAkitaPinned_sound_qrom_128_ep1` artifact remains
a separate goal. It needs a pinned production schedule and computation
budget, a quantitative noninteractive quantum extraction theorem for the
actual lattice folds, the outer Ix relation, and independent replay of
the resulting Route D verifier and theorem pins. The weighted WHIR
result closes one component of that [certification plan](certiakita-qrom.md).

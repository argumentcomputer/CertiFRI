# Shared stopping budgets across two direct folds

The one-edge [fresh-neighbor law](certiakita-extract-repeat.md) now
composes into a nested family. The entry module is
[DirectExtractTreeReach](../Proofs/CryptixProofs/CertiAkita/DirectExtractTreeReach.lean).
This is a QROM probability and preparation-count result. The registered
arrays and the remaining tail opening still require proof.

## Which branches survive

A successful measurement selects a pair (j,k) of parent and child
indices. Each index carries the prefix information that must remain
fixed on a fork. The first site depends on j. The second depends on
the pair (j,k). The verifier supplied as `Plan.pick` must implement
this selection, returning none for rejected packets. The theorem
allows it to inspect the measured work word and the complete oracle.

Each successfully collected tree has a fresh neighboring packet for each first
coordinate, with that coordinate changed to a distinct decoded
signed challenge. Requiring j to stay fixed leaves k free to change.
The root and each retained first neighbor have their own complete
second-level family. Every second-level neighbor must preserve the
pair selected at that branch. The entire process uses fresh
preparations. No measured state is duplicated.

The two lane domains use disjoint BLAKE2b personalizations, even for
equal seeds. The [support theorem](../Proofs/CryptixProofs/CertiAkita/DirectExtractTreeSupport.lean)
keeps every other oracle answer unchanged at a substitution. In
particular all second-level changes preserve the first-level window
on their branch, including the changed coordinate. No equality is
required between the second seeds of different first branches.

A child filter D can test a complete descendant family, including
the child anchor. The final predicate can compare all retained
branches for compatibility. Both filters are explicit. The algorithmic
interpretation requires implementable filters and repeatable
preparation. Their failure masses are charged below.

## Two cost and probability tradeoffs

Write δ = 2⁻²⁶⁷, S for the shared cap on first attempts and R for the
cap on second attempts **per expanded branch**. Let m and n bound the
numbers of first and second lanes respectively. Let K₂ be the total
active exposure of accepted child pairs. K₁ uses raw acceptance at a
first parent. K₁′ uses acceptance after successful child processing.
The exposure of a parent-coordinate pair is the fraction of oracle
tables where changing just that entry can yield positive acceptance.
Summing the eligible widths is a coarse bound on each charge.
The quantities need actual bounds for a production selection rule.

Let L be the original-measure loss from failing D after collecting
the second neighbors. Let I be the incompatible mass at the end,
separately computed under each variant. The bounds apply both to
the algorithm's deficit against acceptance and to the probability
of accepting a packet whose **own** measured anchor lacks a compatible
tree. The latter follows from [eventwise domination](../Proofs/CryptixProofs/CertiAkita/DirectExtractTreeAnchor.lean).
It does not require measuring or deciding the existence of a tree.

### Retry failed branches

Run the child routine on the original anchor and on each candidate
first neighbor. A failed child can be retried with another first draw.
[Tree.full](../Proofs/CryptixProofs/CertiAkita/DirectExtractTreeClient.lean)
and `Tree.missed_retry` give the following deficit and run allowances.

```
deficit ≤ I + L + (δ + 1/S) K₁′ + (δ + 1/R) K₂
prover preparations ≤ (1+S)(1+R)
```

### Expand retained positions only

Stop waiting at the first raw acceptance for the chosen parent on a
substituted table. If the slot is unchanged or its child fails, abort
the entire run. This requires at most one child expansion per retained
position. [Tree.retained](../Proofs/CryptixProofs/CertiAkita/DirectExtractTreeClient.lean)
and `Tree.missed` give

```
deficit ≤ I + (m+1) L + (δ + 1/S) K₁ + (m+1)(δ + 1/R) K₂
prover preparations ≤ 1 + S + (m+1) R
```

The second bound on preparations is linear in the inverse success
gap. If k ≥ K₁+(m+1)K₂ and the acceptance probability exceeds kδ
by at least 1/d, the choice S = R = 2dk suffices. Before subtracting
(m+1)L and I, at least half that excess is retained. The charge on
second-level failures increases by m+1. A verifier cannot use the
better probability bound from one variant with the cheaper cost of
the other. With both filters true, `Tree.transcripts` gives a pure
accepting-transcript existence bound without a compatibility premise.

The [waiting-time calculation](../Proofs/CryptixProofs/CertiAkita/DirectExtractTreeDelay.lean)
distinguishes raw stopping probability from usable success probability.
The [fiber swap](../Proofs/CryptixProofs/CertiAkita/DirectExtractTreeSwap.lean)
bounds the biased distribution of a retained first neighbor. It charges
the mean child deficit once per retained first position, with no
independence assumption about the two folds' acceptance events.

## Physical costs and remaining obligations

[Tree.branch_tape](../Proofs/CryptixProofs/CertiAkita/DirectExtractTreeCost.lean)
realizes both substitutions on the same oracle by composing two
reversible correction circuits. With the old answers cached, one
simulated call costs one physical XOR query and two correction passes.
Both scratch ladders are cleared. If each complete prover run and
its verifier use at most C scalar calls, then `Tree.history` gives a
bound of `runs × C + m + expansions × n` on an actual history satisfying
the attempt caps, with at most S+1 expansions for full retry or m+1
for retained-only. The cache count includes original digest fetches.
Full controller time, reversible gate costs of the filters, and
implementation of the application-specific acceptance predicate must
still be charged.

The family shape is useful for the descendant condition in Akita
§10.3. It does not itself prove the recovered digit equations,
construct the two hidden arrays, or establish an MSIS certificate.
The direct verifier must still supply a selection and certified child
and compatibility checks, and account for their losses on the
actual prover distribution.

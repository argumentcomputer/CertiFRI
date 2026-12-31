# CertiAkita through the first five physical draws

The [recorded-history theorem](certiakita-recorded.md) now bounds
three of the five terms below. This page describes the intermediate
five-draw result. The terminal proof uses a smaller agreement
threshold for blowup eight to pay for all possible depths.

[Prefix.accepted_receipt](../scripts/akita-ixcc/CheckV7PrefixCertificate.lean)
starts with the Ix 0.7 verifier's actual decision on the policy,
bounds, key, original claim bytes, v7 envelope and APQ2 packet.
For one shard it replaces the [earlier live-batch premise](certiakita-physical.md)
with the sum of five disjoint opening probabilities. It preserves
the prior key, route, setup, fixed-system and concrete-execution
conclusions.

**The production 128-bit theorem is open.** The verified statement
is the [two-body comparison](certiakita-v7-route-a.md). It requires
a pinned-batch polynomial witness and a public grid for the APQ2
relation. It does not imply that the grid verifies the v7 body or
that the original IxVM computation is correct. The 97,539-byte
APQ2 example and its Route D executable cover the public
multiplication fixture alone. The v7 body is an additional input.

## Probability statement

Fix the key, policy, route, bounds, setup and a completion of the
physical oracle outside its finite domain. In a fresh QROM experiment,
one final measurement selects the submitted bytes. The failure event
is acceptance under that oracle with the [required relation](../scripts/akita-ixcc/CheckV7Game.lean)
missing. The claim and key checks still use the pinned host functions.
The probability result makes no inference about the likelihood that
one observed deterministic execution was sound.

Let Q count the prover's calls. The [metered bound](../scripts/akita-ixcc/CheckV7PrefixPcs.lean)
is

```text
Pr[failure] ≤ εmatrix + (21/256) ((Q+101)/2^128)^2
              + MainPrice.total(sys,b,Q)
              + ∑ c, PcsPart.charge(c)
              + 2^-1402.
```

This bound requires an assigned public commitment, a processor
realizing the APQ2 extraction function, a cost ceiling and the
matrix limit at that ceiling. The [information bound](../scripts/akita-ixcc/CheckV7PrefixCost.lean)
keeps the probability of the actual signed matrix witness in place
of the matrix premise. Neither reduction assumes any of the five
opening estimates. The metered result selects one fixed auxiliary
APQ2 table before quantifying over the row interpretation. The
remaining experiment uses a v7-only prover at Q calls.

Set `S = (N/2^128)^2`, with `Q+101 ≤ N ≤ 2^64`. For
`Index.dynamicBounds` and a passing [MainPrice.check](../Proofs/CryptixProofs/CertiAkita/V7MainPriceCheck.lean)
the following allocations suffice.

| Term | Upper bound | Status |
| --- | ---: | --- |
| APQ2 information loss | 21 S / 256 | Proved |
| Exhaustion of any reachable sampler | S / 256 | Proved via the absolute bound above |
| Five field draws | 1,220,609 S / 2^40 | Proved |
| Five opening events together | 3 S / 4 | Open |
| Matrix witness | 41 S / 256 | Explicit computational assumption |

The [numerical implication](../scripts/akita-ixcc/CheckV7PrefixBounds.lean)
also exposes the additive bound `εmatrix + 215 S / 256` when the
chosen opening scores fit. With sufficient estimates for all five
cases and the indicated matrix allocation, the sum is at most S,
hence at most `2^-128`. A generic accepted key need not pass the
extra dynamic gate. The 101 calls in the outer allowance do not
measure the full physical verifier.

## What fixes the five predicates

The [interpretation](../Proofs/CryptixProofs/CertiAkita/V7PinLedger.lean)
can read the Merkle function and the decoded preamble. It returns
one function of root, dimensions, matrix and row index. It cannot
read later transcript challenges, proof suffixes or the prover's
measurement history. Its output is used consistently throughout.
Existence of an interpretation that agrees with authenticated
openings with high probability is a substantive remaining obligation.

The [chain argument](../Proofs/CryptixProofs/CertiAkita/LinkedReplay.lean)
records the inputs that lead to the target counter stream. It charges
digest collisions and insertion of a parent after a dependent key.
For each draw the [complement](../Proofs/CryptixProofs/CertiAkita/OracleComplement.lean)
fixes other responses without removing the original prover's access
to them. The field test reads 41 consecutive digests covering a
320-word rejection window. It bounds successful draws in a rare set
without conditioning on sampler success. The rates below are the
numerators over the cardinality of the quintic Goldilocks extension,
before quantum recording costs, on the source-generated key.

| Draw | Information fixed for this test | Numerator |
| --- | --- | ---: |
| z₀ | Preamble and stage-one roots | 48,318,382,080 |
| β | Pinned values and replayed z₀ | 1,073,741,826 |
| γ | Prior lookup data and β | 235,149,459,894 |
| α | γ, shard number, stage-two root and accumulators | 29,030 |
| ζ | Prior data, α and the quotient root | 2,275,258,925,056 |

The total numerator is 2,559,800,537,886. The [actual price](../Proofs/CryptixProofs/CertiAkita/V7MainPrice.lean)
sums one two-read bound and chain estimates with three through six
recording reads. [Through ζ](../Proofs/CryptixProofs/CertiAkita/V7MainResidual.lean)
the proof uses one sampled output and requires no independence
between accepted transitions.

## The opening events

[The PCS reduction](../Proofs/CryptixProofs/CertiAkita/V7PcsStep.lean)
relates the pinned claim failure to a variable-arity run at shard
zero. [Path restoration](../Proofs/CryptixProofs/CertiAkita/V7PcsStepRestore.lean)
recovers both authenticated paths, the proof-of-work success and
the final checks from the executed verifier. [The partition](../Proofs/CryptixProofs/CertiAkita/V7PcsPart.lean)
charges the first applicable case below. Each case uses the same
accepted, covered and live attempt with all earlier tests passed.

1. An authenticated input row differs from the interpreted row for a claimed opening.
2. A reconstructed FRI sibling row differs from the interpreted row.
3. The tensor challenges make all reduced words close despite failed claims.
4. Some folding challenge loses the distance invariant.
5. The invariant survives every fold and all queried points belong to a fixed accepting set of relative size strictly below θ.

[The probabilities add exactly](../Proofs/CryptixProofs/CertiAkita/V7PcsPartPrice.lean).
The last cardinality bound alone does not price adaptive index
selection. The remaining work must connect the same physical oracle
to row authentication, tensor and fold challenges, grinding and
all the indices. An argument for independently supplied challenge
banks cannot discharge those obligations by itself.

### Evidence for the final query case

The following Lean results build on the opening partition. They
are checked separately from the exported admission theorem.

* [Physical replay](../Proofs/CryptixProofs/CertiAkita/V7TailWordsProjection.lean)
  uses a single final absorption and 24 squeeze calls. The low 28
  bits of the first word check grinding. Each of 187 indices takes
  the low bits of a separate 64-bit word, even at zero height.
  Four words remain buffered. [The frame proof](../Proofs/CryptixProofs/CertiAkita/V7TailFrame.lean)
  identifies this stream on the executed commitment and tensor state.
* [Balanced projection](../Proofs/CryptixProofs/CertiAkita/V7TailBalancedCount.lean)
  gives exactly `2^(12288 − 28 − 187h)` preimages per result at
  height h at most 32. For a fixed accepting set of relative size
  below θ, [the counting argument](../Proofs/CryptixProofs/CertiAkita/V7TailSetWords.lean)
  gives at most `θ^187 / 2^28` for a uniform row of 24 digests.
  [The sampled event](../Proofs/CryptixProofs/CertiAkita/V7TailSampled.lean)
  hits this rare test on the actual row. The test ignores the
  restored proof paths and the measured indices.
* [The history bound](../Proofs/CryptixProofs/CertiAkita/V7TailPrice.lean)
  gives at most `49 S / 256` for the query term if one fixed terminal
  round and chain length suffice, with at most 100 recording reads.
  [History.covers](../Proofs/CryptixProofs/CertiAkita/V7TailReplay.lean)
  requires reconstruction of the terminal address and the entire
  predicate on **every** possible counter row. The decoder can use
  the recorded absorb inputs and the fixed complement. It cannot
  choose the predicate after reading the target row.

The single-history estimate alone cannot be deducted from the full
opening allowance. [The all-depth proof](../Proofs/CryptixProofs/CertiAkita/V7RecordQueries.lean)
separately reconstructs the values, tensor draws and commitment loop,
then sums the tighter budget across all possible lengths.

## Address sizes and the processor

With 62 circuits, width bound 1,264 and maximum log arity at most
four, the first absorption cap is 4,944 bytes. The 156,736 possible
pinned field elements require a worst-case cap of
`72 + 40 × 156736 = 6269512` bytes. The default 3,134,721-byte span
is insufficient. The [port theorem](../Proofs/CryptixProofs/CertiAkita/V7MainPort.lean)
proves that a span one byte short fails this criterion. An individual
proof can use fewer bytes. Larger domains are permitted, and later
absorptions need their own coverage argument.

At the chosen cap the tagged address is 50,156,632 bits. For a
processor B and prover A the exact logical charges are

```text
time   = A.tape.length + B.code.length + 2 B.width + 15,402,878,366
width  = 2 B.width + 5,183,113,024
calls  = A.calls + 100
```

These are reductions in a logical circuit model. They give neither
elapsed time nor the size of a transmitted proof.

## Reproduce the checks

```sh
bash scripts/akita-ixcc/check-source-draw.sh "$IX_ROOT" "$AGGREGATION_V7_KEY" --prefix
scripts/akita-ixcc/check-v7-route-a.sh "$IX_ROOT"
```

The CPU checks cover the pinned source-derived key, two synthetic
first draws, the dynamic price and negative controls. They do not
use a positive full aggregation proof. Use
[the independent checker procedure](certiakita-v7-route-a.md#checking-a-theorem-environment)
with `--export-prefix` for the theorem environment. Its three
candidate pins require independent authentication. The full
production verifier still needs a four-pin Route D executable
certificate. Route B's M22 joint-view privacy proof is separate.

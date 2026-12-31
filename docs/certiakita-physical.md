# CertiAkita on one BLAKE2b input space

For one shard with enough room for the pinned message, the
[five-draw result](certiakita-prefix.md) replaces the live witness
premise below with explicit probabilities for PCS failures.

The [physical certificate](../scripts/akita-ixcc/CheckV7WireCertificate.lean)
is `Ix.Cert.Akita.Binding.Direct.Wire.accepted_receipt`. It starts
from the actual six-argument Ix admission check. The extra conclusion
`Wire.Security` includes a bound for the complete physical experiment
**with the remaining v7 failure probability explicit**. Its numerical
128-bit implication needs a separate estimate of that probability on
live sampler executions. The existing independent-bank proof does
not discharge this estimate.

The verifier still checks both the original aggregation proof and
the APQ2 public opening. The [statement and shape checks](certiakita-v7-route-a.md)
are unchanged. The result proves neither a compressed Ix proof nor
the semantics of an IxVM execution. The only supplied executable
Route D certificate continues to cover the APQ2 multiplication example.

## What the oracle models

[WireHash.label](../Proofs/CryptixProofs/CertiAkita/V7WireHash.lean)
is the 512-bit initialized chaining state and the complete message.
Checking the initialized state accounts for personalization padding.
Lean proves that the labels of APQ2, Merkle leaves, Merkle internal
nodes, batch absorptions and squeezes are disjoint across roles.
The two Merkle backends deliberately share one leaf function. A
quintic row is flattened in basis order. Equal byte inputs in the
same role have one answer.

[Wire.verified](../scripts/akita-ixcc/CheckV7Wire.lean) is an equivalence
on all input arrays. With ordinary BLAKE2b at those labels it gives
exactly the Ix admission decision, including failure paths. The
[physical batch proof](../Proofs/CryptixProofs/CertiAkita/V7PhysicalBatch.lean)
covers the seed, complete pending byte messages, ordered absorption,
lookup challenges, main challenges, tensor schedule, variable-arity
FRI, grinding and indices. Key authorization and the claim hash are
fixed host computations. The random-oracle experiment changes the
specified proof queries only. It makes no statistical assertion about
one observed proof under the deterministic hash.

For a fixed decoded key the caller selects a message allowance `extra`.
The quantum table is uniform over every initialized state and every
message of length at most

```text
max(18037, 40 × pinnedSpongeRowMax + 1, extra).
```

An explicit function completes the oracle on larger messages. The
result quantifies over every such fixed completion. Claims about
fully randomizing later absorptions need a cap covering their sizes.
All squeeze inputs fit, including at counter wrap. Every required
Merkle label in the bounded game fits. For the 62-circuit key and
the declared [dynamic bounds](../Proofs/CryptixProofs/CertiAkita/V7PhysicalReceipt.lean),
the first absorption after seeding takes at most 4,944 bytes.
[First-draw independence](../Proofs/CryptixProofs/CertiAkita/V7WireDynamic.lean)
shows that no choice of completion affects that draw on an accepted
batch at this profile.

## Which probability terms are proved

One final measurement selects the key, claim bytes, v7 proof and APQ2
packet. Fix the policy and decoded key before the experiment. Failure
requires that the oracle verifier accepts but either the required
pinned-batch polynomial witness or the APQ2 grid relation is missing.
The supplied public grid must open the expected commitment.

The [physical inequality](../Proofs/CryptixProofs/CertiAkita/V7WireReduction.lean)
bounds this failure by the following three terms at Q adversary calls.

* Success of the explicit signed matrix witness script on the same
  prover and same table.
* The APQ2 information loss `(21/256) ((Q+101)/2^128)^2`.
* Acceptance of a covered physical v7 attempt without a pinned-batch
  witness. This term requires no successful outer packet.

The [partition proof](../Proofs/CryptixProofs/CertiAkita/V7WirePartition.lean)
separates the image of the APQ2 byte labels from their complement by
a bijection of the full oracle space. [Quantum isolation](../Proofs/CryptixProofs/CertiAkita/V7WireIsolate.lean)
gives a prover on just the complement attaining at least the last
term, at the original Q. This prover may have a fixed auxiliary table.
The proof uses its query cost only. The matrix premise continues to
charge the original circuit and the entire tagged processor.

### Simultaneous bound on sampler exhaustion

Each of five coordinates of one extension draw can use up to 64
words. The [cache invariant](../Proofs/CryptixProofs/CertiAkita/V7PhysicalWindowReach.lean)
turns **every reachable sampler failure** into a failed 320-word
window. This includes a starting position in a partly consumed block.
A failed proof-of-work check is a different event.

For a fixed starting position the next 41 counter addresses are
distinct even under UInt64 wrap. Projecting their independent uniform
digests to 320 words yields the uniform tape. The failure probability
is at most `5/2^2048`. The number of possible starts is at most

```text
2^64 rounds × 2^512 digest states × 2^64 counters × 8 offsets = 2^643.
```

The [union bound](../Proofs/CryptixProofs/CertiAkita/V7WireWindow.lean)
is at most `2^-1402`. It does not require different windows to be
independent. A [quantum measurement](../Proofs/CryptixProofs/CertiAkita/OracleWindow.lean)
cannot increase the chance that the table contains such a window,
even if the strategy selects its state adaptively. The resulting
[abort theorem](../Proofs/CryptixProofs/CertiAkita/V7WireAbort.lean)
has no upper limit on Q.

### The conditional numerical implication

Let `S = (N/2^128)^2` where `Q+101 ≤ N ≤ 2^64`. The
[accounting theorem](../Proofs/CryptixProofs/CertiAkita/V7WirePrice.lean)
adds the following allowances.

| Term | Fraction of S | Evidence |
| --- | ---: | --- |
| APQ2 information loss | 21/256 | Proved |
| Physical sampler exhaustion | 1/256 | Proved, using the stronger absolute bound above |
| Missing v7 witness with all reachable draws live | 193/256 | Open `WireHash.LiveLimit` premise |
| Signed matrix script | 41/256 | Explicit `Meter.Matrix.Limit` at the processor and prover cost |

Only with these premises, the public grid, a correct APQ2 byte
processor and a checked cost ceiling does the numerical result give
failure at most S and hence at most `2^-128`. N can include a verifier
allowance. No physical BLAKE2b work count follows from the logical
bank count. The [metered statement](../scripts/akita-ixcc/CheckV7WireMeter.lean)
also exposes the residual directly for an arbitrary matrix allowance.

## Smaller modeled query registers

In the [intermediate game](../scripts/akita-ixcc/CheckV7WireStage.lean)
the APQ2 calls and all Merkle labels share the whole byte table.
A separate typed register provides challenge responses. Exact agreement
at bounded Merkle inputs is sufficient for acceptance of a covered
attempt. The proof retains the independent-bank bound in this game.

For the typed comparison, [support through the whole batch](../Proofs/CryptixProofs/CertiAkita/V7Support.lean)
proves that a chunk can carry at most one digest. The multi-arity
Merkle verifier also uses only base-subfield rows. The
[smaller register](../Proofs/CryptixProofs/CertiAkita/V7SupportIndex.lean)
uses a 320-bit observation with separate space for one digest. The
[quantum embedding](../Proofs/CryptixProofs/CertiAkita/InputEmbed.lean)
has zero amplitude outside supported addresses. It preserves the query
count and measured output. The [matrix cost](../Proofs/CryptixProofs/CertiAkita/V7NarrowMeter.lean)
uses the original smaller register.

The table gives internal logical resource counts for the 62-circuit
shape. They exclude prover tape length, byte instruction count and
twice the processor width from time, and twice the processor width
from space. The physical row uses `extra = 0` and the explicit
completion convention. Increasing the message cap changes that row.

| Oracle interface | Inner address bits before tag | Fixed time ticks | Fixed width in bits |
| --- | ---: | ---: | ---: |
| Full typed address | 443,575,870 | 135,789,165,500 | 45,705,294,641 |
| Single-digest typed address | 276,156,904 | 84,558,961,904 | 28,461,141,143 |
| Physical byte complement | 25,078,302 | 7,728,909,692 | 2,600,045,137 |

The first two rows have different proved minimum widths of 441,849,856
and 275,292,853 bits. The savings concern the address representation.
The protocol still needs a single proof, a viable extractor budget
and a production executable with reviewed Route D pins.

## Replay

```sh
scripts/akita-ixcc/check-v7-route-a.sh "$IX_ROOT"
bash scripts/akita-ixcc/check-source-draw.sh "$IX_ROOT" "$AGGREGATION_V7_KEY"
```

The CPU test builds two synthetic single-shard preambles under the
source-derived key. The stage-one digest is 64 repetitions of the byte 0 or 1. Lean checks that the first extension and complete
resulting state match the original challenger. It also forces sampler
exhaustion and checks rejection of the incomplete STARK. Independent
[Python code](../scripts/akita-ixcc/check-source-draw.py) decodes the
key and reconstructs the seed, message, hashes and five output words.
This is a transcript test. No complete positive aggregation fixture
is included.

For the [independent IxCK procedure](certiakita-v7-route-a.md#checking-a-theorem-environment)
select `--export-physical`. The three candidate pins concern a theorem
environment. They cannot be substituted for the four independent pins
of a Route D executable.

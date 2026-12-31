# CertiAkita opening and M22 proof status

**The production 128-bit QROM theorem remains open.** The strongest
new result on concrete bytes is [WorkRoot.accepts_and_bound](../Proofs/CryptixProofs/CertiAkita/AirWorkClaim.lean).
It proves canonical byte acceptance and a **conditional** recovery bound
for a public 512-row multiplication table. The table is disclosed. The
quantitative result requires four explicit computational premises.

The [original 44,108-byte example](certiakita-committed-air.md) and its
Route D verifier are unchanged. The new example has a different
transcript and 512 more bytes. It has no certified ELF or Ix tag.

## The linked frame

A [subsequent paired fold](certiakita-paired-fold.md) checks transmitted
responses and intermediate values without reading this frame's grid.
Its separate compact verifier has a fixed-statement consistency theorem.
The size and probability results below apply to the disclosed frame.

| Region | Offset | Bytes |
| --- | ---: | ---: |
| Indexed GKR | 0 | 8,796 |
| Row nonces | 8,796 | 36 |
| Mixing nonce | 8,832 | 4 |
| AIR rounds | 8,836 | 1,476 |
| Column values | 10,312 | 1,024 |
| Column nonce | 11,336 | 4 |
| Disclosed 512 × 32 grid | 11,340 | 32,768 |
| Quadratic opening message | 44,108 | 512 |
| **Total** | | **44,620** |

The [verifier](../Cryptix/CertiAkita/AirWorkRoot.lean) derives the
14-coordinate point and scalar from the checked prefix. It recomputes
the original commitment and the first opening message from the disclosed
grid. The public seed, range bus, layout and expected commitment are
fixed separately. The SHA-256 of the [frame](../CryptixTest/CertiAkita/vectors/air_work_root.bin)
is `47d9cf4cb098c6141f782593ba48720f533bc1966c6795c9c13f3f314c8ac1bd`.

[QuadraticRoot](../Cryptix/CertiAkita/QuadraticRoot.lean) partitions the
point into 3 packing, 6 tail, 2 position and 3 block coordinates. It
contracts packing and position in fp128² before splitting components.
Both components go through the same setup's D, H₁ and H₂ maps. The
result contains 16 interleaved pairs of canonical 128-bit limbs.
The scalar also depends on tail and block coordinates. Checking only
the two D images would omit that dependence.

[accepted_rows](../Proofs/CryptixProofs/CertiAkita/AirWorkRoot.lean)
ties both carrier equations, the original commitment, the scalar and
the two opening images to the same reconstructed digits. For every
tuple of eight challenge polynomials the two carriers use the same
[packed response](../Proofs/CryptixProofs/CertiAkita/QuadraticRootFold.lean).
These are identities about a reconstructed response. A succinct verifier
still needs to check the prover's actual bounded response, successor
claims and terminal authentication. This experiment uses the existing
14-variable commitment geometry. Its dimension-64 carrier does not
implement a production shallow shell schedule.

## Accounting for a single transcript

[Sequence.program](../Proofs/CryptixProofs/CertiAkita/AirSequence.lean)
runs the opening verifier only after a successful AIR prefix. It passes
the original commitment, derived request including the final digest,
and the measured opening bytes. Both sides use one quantum query register
with disjoint key tags. The replay theorem includes all early rejections.

In [Sequence.reduction](../Proofs/CryptixProofs/CertiAkita/AirComposition.lean)
the measured prover can select the context, commitment and both byte
strings after querying the oracle. A recovery function may depend on
the measured output, the entire oracle and the derived request. An
assignment from each anchor to two bus challenges and a table is fixed
before sampling. The residual event charges an accepted opening with
no marked opening answer and no recovered table that simultaneously

- agrees with that assignment,
- satisfies the requested application relation,
- gives the scalar at the derived point.

A future backend must justify recovery, query costs, the application
relation and the mark rate for its actual transcript. An arbitrary
mathematical recovery function supplies no runtime guarantee. In
particular, a bound on oracle queries alone cannot bound computation
between queries.

Let V count the AIR and opening verifier queries together, Q be the
prover query count, and N = Q + 1 + V. The extra unit accounts for the
final prover unitary. Let b be the larger of the two per-key mark
numerators, both expressed over 2²⁶⁸. The information contribution is

```text
16 N² b / 2²⁶⁸ + 2 V / 2⁵¹².
```

[AirBudget](../Cryptix/CertiAkita/AirBudget.lean) uses exact integer units
of 2⁻⁵¹². The [checked inequality](../Proofs/CryptixProofs/CertiAkita/AirBudget.lean)
compares this contribution plus the proposed residual allowance with
(N / 2¹²⁸)² and requires N ≤ 2⁶⁴. Passing the arithmetic test only checks
whether the allowances fit. The probability premises must still be proven
for the admissible provers at their actual resources.

## Selective work and the M22 budget

The [opt-in profile](../Cryptix/CertiAkita/AirWork.lean) changes exactly
the mixing and column draws. Each uses `Ix-Akita-Q2-AI02`, keeps the
original 12 high zero bits in the third 128-bit word and requires three
more high zero bits in the fourth word. The 83 verifier queries and
11,340-byte prefix size remain the same. The fixture's first successful
nonces are 133,121 and 15,104. The new driver permits 524,288 attempts.
The original 131,072-attempt budget would exhaust on the mixing draw.

The [counting proof](../Proofs/CryptixProofs/CertiAkita/AirWorkRate.lean)
covers at most 31 × 2²⁴¹ raw digests on either stricter draw. All the
other draws already admit a numerator of at most 5. The resulting
[sequential bound](../Proofs/CryptixProofs/CertiAkita/AirWorkSecurity.lean)
uses b = max(5, opening numerator). It records the raw answers, including
the work failures. The prover has separate
[replay and honest-generation proofs](../Proofs/CryptixProofs/CertiAkita/AirWorkHonest.lean).

At equal query counts the old AIR estimate alone used 31/256 of the
target curve before its recording term. Adding 62/64 from ordinary
WHIR would give 279/256. With the new work checks and an opening mark
numerator at most 5 this becomes 253/256 before recording. For any common
ceiling N ≤ 2⁶⁴, the [reserve theorem](../Proofs/CryptixProofs/CertiAkita/BlindedBudget.lean)
leaves at least 1/128 of the curve after recording. At N = 2⁶⁴ this
is 2⁻¹³⁵. The [integer boundary test](../Cryptix/CertiAkita/BlindedBudget.lean)
also checks the last admissible unit and first rejected unit at that
ceiling for the 83-query disclosure.

`BlindedHop.component_sum` bounds the sum of two probabilities in
their respective experiments and leaves the opening residual explicit.
The verifier reserve for WHIR is at least 32,768. Both query counts
must fit the common ceiling. No theorem here identifies an Ix forgery
with that sum. A reduction must justify the mapping of adversaries,
oracle domains, work and additional losses.

## The four computational events

For distinct grids that give the same commitment,
[CommitBinding.select](../Cryptix/CertiAkita/CommitBinding.lean)
selects the first complete layer whose outputs agree.

| Map | Columns | Ring dimension | Signed digit interval |
| --- | ---: | ---: | --- |
| A | 52 | 512 | [−512, 511] |
| B | 344 | 64 | [−4, 3] |
| First compression | 2,048 | 32 | [−1, 0] |
| Last compression | 256 | 16 | [−1, 0] |

The [evidence checker](../Cryptix/CertiAkita/CommitBindingEvidence.lean)
validates distinct bounded operands and equal images using the actual
setup. [layer_partition](../Proofs/CryptixProofs/CertiAkita/AirStageBound.lean)
is an equality on the measured output. The four events are disjoint,
even with overlapping views of the same setup. The evidence functions
need no additional oracle queries.

The [original profile](../Proofs/CryptixProofs/CertiAkita/DisclosureBound.lean)
and [linked profile](../Proofs/CryptixProofs/CertiAkita/AirWorkRoot.lean)
both charge failure to recover the original grid, including acceptance
of an alternative grid with valid arithmetic. The checked bounds assume
that each evidence probability is at most its allocation and that the
reference pin checks. No numerical binding assumption has been established
for these public parameters. The ideal-oracle theorem concerns fresh
experiments. It gives no posterior probability for a particular frame.

## Interactive extraction

The [readout proof](../Proofs/CryptixProofs/CertiAkita/ReadoutBridge.lean)
reduces the cost of recording responses to one experiment that selects
a nonfinal position uniformly. It records the prefix, varies whether the
current accepted response is measured, and tests the suffix coherently.
The general theorem allows noncommuting tests. A common response basis
is sufficient for zero readout loss.

The [exact decomposition](../Proofs/CryptixProofs/CertiAkita/ReadoutBridgeIssues.lean)
charges six disjoint failure types covering inconsistent terminal or
fused prefixes, different leaf tables, noncanonical digits, exceeded
caps and different authenticated paths. The
[average theorem](../Proofs/CryptixProofs/CertiAkita/ReadoutBridgeAverage.lean)
uses one uniform sign vector and the specified correlated tape. In the
modulus-13 example the loss coefficients are 1,824,768 for one-shot
failure and 456,191 for readout advantage. Honest extraction has mass
one with zero losses. General bounds on these losses and the transfer
from interactive, reversible access to the real Fiat–Shamir prover
remain open.

## M22 WHIR and the private route

The [checked certificate](../Proofs/CryptixProofs/CertiAkita/BlindedHop.lean)
uses 22 source variables, 20 columns, initial log blowup 4, query work
28, and counts [123, 80, 60, 48, 40]. MSB blinding adds one variable.
The first domain has 2²⁷ positions and 2²⁴ leaves.

- [Ordinary opening security](../Proofs/CryptixProofs/CertiAkita/BlindedHopQrom.lean)
  instantiates the WHIR QROM-Q1 bound for fixed point and target arrays.
  The event is acceptance without a valid recorded opening.
- [Algebraic privacy](../Proofs/CryptixProofs/CertiAkita/BlindedHopHvzk.lean)
  covers at most 985 fixed distinct nonzero positions and honest targets.
  With independent uniform public coins its classical statistical distance
  is at most 2⁻³¹⁹, including randomized postprocessing. The separate
  salted-leaf ROM bound is 2⁻³⁶⁰ for at most 2¹²⁸ queries.
- [Weighted envelope acceptance](../Proofs/CryptixProofs/CertiAkita/BlindedHopWeightedAir.lean)
  ties both sections to the same root and reads the canonical mask target
  at offset 68 in the WHIR body. The extra mask has 982 weights. The
  [weighted transcript](../Proofs/CryptixProofs/CertiAkita/BlindedHopWeighted.lean)
  absorbs the extra values and samples β before the first weighted sum-check.
  The [weighted QROM reduction](certiakita-weighted-m22.md) covers
  the remaining rounds, including the terminal check. It charges
  disagreement with a fixed rule for the sparse weights. A separate
  quantum privacy theorem covers the first keyed tree in the
  independent-challenge algebraic game. Joint privacy of the weighted
  Fiat–Shamir transcript remains open.

## Reproduce

```sh
lake build --wfail Cryptix CryptixTest.CertiAkita akita-air-work-check
lake exe akita-air-work-check --verify CryptixTest/CertiAkita/vectors/air_work_root.bin
lake exe akita-air-work-check
python3 -B CryptixTest/CertiAkita/vectors/air_work.py
python3 -B CryptixTest/CertiAkita/vectors/quadratic_root.py
python3 -B CryptixTest/CertiAkita/vectors/air_work_root.py
scripts/check-akita-qrom.sh
(cd Proofs && lake build CryptixProofs && lake env lean ../scripts/CheckAxioms.lean)
```

The [composition audit](../Proofs/CryptixProofs/CertiAkita/AuditComposition.lean)
locks the event definitions, arithmetic, recovery, assumptions and
client theorem. The experiment uses no production Ix tag.

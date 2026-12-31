# Measured extraction at one signed-shell coordinate

[The APQ2 example](certiakita-apq2.md) still uses its original challenge
and public multiplication grid. This proof concerns the candidate
[shallow plans](../Cryptix/CertiAkita/Shallow.lean). It covers a selected
coordinate at any site. A production multi-fold opening must also bind
the sites and the polynomials they refer to, recover a compatible set of
blocks and prove the claimed evaluation.

The [public path proof](certiakita-shell-path.md) checks comparisons
at message-derived addresses across all levels. It uses actual balanced
repacking and one terminal comparison. The extraction experiments below
start with a selected coordinate. The [joint result](#joint-coordinates-and-the-repetition-budget)
combines the responses across a whole row at a fixed parent and also
allows a finite choice of parents.

## What the sampler guarantees

A site identifies a level and a 64-byte link. Every lane at that site
has a separate [128-byte input](../Cryptix/CertiAkita/Shallow.lean)
under `Ix-Akita-Q2-SH01`. The plan, level, lane and link are recoverable.
The [slot](../Cryptix/CertiAkita/ShellProfile.lean) retains low bits of
a uniform digest. Its decoder maps distinct slots to distinct signed
polynomials, with exactly the tabulated number of nonzero coefficients.

| Dimension | Weight | Slot bits |
| ---: | ---: | ---: |
| 256 | 64 | 267 |
| 512 | 46 | 265 |
| 1,024 | 38 | 268 |
| 2,048 | 32 | 265 |

At dimension 256 the weight-63 alphabet contains fewer than 2²⁶⁵
possibilities. The [minimal-weight proof](../Proofs/CryptixProofs/CertiAkita/ShellProfile.lean)
covers all four dimensions. The slot width and the quadratic field
extension degree are different parameters.

[Separation](../Proofs/CryptixProofs/CertiAkita/ShellCancel.lean) shows
that multiplication by a difference of distinct sampled challenges
is injective. The integer negacyclic determinant is nonzero. Its
absolute value is at most 128ᴰ by the row bound. A nonzero kernel
modulo q would require divisibility by q^(D/16), which exceeds that
bound. [Inversion](../Proofs/CryptixProofs/CertiAkita/ShellPowerInverse.lean)
uses checked exponentiation in the challenge ring. Embedding into the
carrier ring allows any positive stride.

The [packed extractor](../Cryptix/CertiAkita/ShellRecover.lean) checks
both matrix equations and checks that the sampled slots differ only
at the requested index. It divides the difference of the two responses
by the embedded challenge difference. Every returned block has exactly
the public image at that index. Honest responses give the exact source
block. A modular preimage can still be outside the digit alphabet.
[Balanced recoding](../Proofs/CryptixProofs/CertiAkita/ShellBindRecovered.lean)
retains a rejection case and checks a signed difference bounded by
2R−1 for two distinct digit vectors of radius R with the same image.

## From a quantum prover to two responses

Fix an oracle domain covering all lanes. The final packet chooses one
lane after Q scalar queries in superposition. The
[measured experiment](../Proofs/CryptixProofs/CertiAkita/ShellTicket.lean)
selects a query or the output, retains its Born weight and fixes the
other oracle answers. Its continuation must output a packet selecting
the same lane. The two fresh digests are independent. They act on the
same quantum state. The first readout records only the checked value at
the selected site. The second receives the disturbed state.

Write L = (2Q+1)² and δ = 2⁻²⁶⁵. For mean first-response acceptance t,
the [distinct-probe inequality](../Proofs/CryptixProofs/CertiAkita/DistinctProbe.lean)
gives t(t−δ)² for t ≥ δ as a lower bound on coherent acceptance on
different slots. It removes equal slots from the inner product before
squaring. A circuit may use every bit of a digest, including discarded
bits. The [transfer](../Proofs/CryptixProofs/CertiAkita/ShellProbe.lean)
uses one scale across all measured branches. It proves
Lδ ≤ (1/128) · ((Q+1)/2¹²⁸)².

For a fixed family of public images, let a be the probability that the
selected lane is live, its matrix check passes, and the additional
packet predicate holds. The [checked reduction](../Proofs/CryptixProofs/CertiAkita/ShellExtraction.lean)
proves

```text
max(0, a − Lδ)³ ≤ L³ · (Pr[returned block with the required image] + readout gap).
```

The gap is the mean absolute difference of two experiments, one
retaining just the verification bit and one recording the response.
The [single-challenge comparison](../Proofs/CryptixProofs/CertiAkita/ShellBindReadout.lean)
produces a signed witness when given two distinct bounded replies.
Obtaining these replies from a difference of quantum measurements is a
separate requirement. The proof does not infer a negligible readout gap
from classical uniqueness.

### Measuring an unknown response twice

The [second reduction](../Proofs/CryptixProofs/CertiAkita/ShellMatch.lean)
requires the verifier to enforce a height limit on the response.
It does not require a supplied table. At each branch the proof counts
the largest accepted component for each digest. The square of the
discarded mass is bounded by the probability that independent draws
produce different accepted values. Only the inequality uses that
largest component.

To obtain an actual signed witness, run the two preparations
independently on a common oracle, with the same time slot and challenge.
Keep equal addresses. If the outputs differ, the validator checks a
nonzero signed difference of height at most twice the public limit
on every row. A measured lane of probability w contributes w² to
this experiment. It contributes w to the original experiment.
For any threshold τ > 0, let E be the probability of a validated
witness and let F be the accepted mass on lanes with w < τ.
The [weight calculation](../Proofs/CryptixProofs/CertiAkita/ShellRepeat.lean)
keeps F explicit. For η,g ≥ 0, it proves

```text
τF + E ≤ τη²  and  Pr[returned block with the required image] ≤ g³
    imply  a ≤ L · (δ + g + η).
```

The [client](../scripts/CheckAkitaShell.lean) sets g = η = δ. It
proves that at least one of these statements holds.

1. Acceptance is at most (3/128) · ((Q+1)/2¹²⁸)².
2. The selected block is recovered with probability above 2⁻⁷⁹⁵.
3. The combined mass τF + E exceeds τ · 2⁻⁵³⁰.

This leaves an important limitation. A prover may spread its first
measurement across many addresses of very low probability. No uniform
upper bound on F is supplied. Even a recovered block with a correct
image may fail digit recoding.

### Bounded sets of eligible addresses

The [support client](../scripts/CheckAkitaSupport.lean) avoids a
threshold when the number of possible accepting addresses can be
bounded. For each sampled table H, suppose there are at most n
addresses x such that some fresh digest d and packet b pass when
reprogramming H at x with d, with b itself selecting x. The set may
depend on H. It must cover all such outcomes, including alternatives
to the final packet.

For each address the squared loss from counting only the largest
component is at most its conflicting-response probability. Multiplying
by the squared branch weight gives the actual mass of two matched
preparations. Cauchy–Schwarz over the eligible addresses followed by
averaging over the time slot and oracle bounds the square of the total
loss by nE. Consequently

```text
nE ≤ η²  and  Pr[returned block with the required image] ≤ g³
    imply  a ≤ L · (δ + g + η).
```

For a selector fixed to a single lane, n = 1 and no rare-address
premise is needed. A fixed level or block index alone does not suffice.
The address also includes the preceding message digest. For a general
adaptive prover the count can be large.

### Oracle costs

[The counted scripts](../Proofs/CryptixProofs/CertiAkita/ShellCost.lean)
implement the measured prefix, forward and reverse response, and
coherent verifier. Reprogramming uses a clean uniform ancillary digest
and [one physical call](../Proofs/CryptixProofs/CertiAkita/ShellCostPhysical.lean)
per simulated call. For prefix length i, padded verifier allowance Nv
and m lanes at the selected site, the costs are

| Experiment | Scalar queries |
| --- | ---: |
| Two probes with final reversal and block computation | i + 4(Q−i+Nv) + m |
| Two probes ending at the second projection and block computation | i + 3(Q−i+Nv) + m |
| Independent runs at the same time slot | 2(Q+Nv) |
| Original prover and the reference witness script below | Q+m |

The row check uses one digest per block in addition to any auxiliary
test. The output computation reads the original window once, then
substitutes the two fresh values locally. The model allows arbitrary
fixed unitaries. These counts cannot substitute for a bound on time,
circuit size, workspace or the computational advantage at those costs.

## When a reference table is available

[Supply](../Proofs/CryptixProofs/CertiAkita/ShellSupply.lean) fixes
digit blocks authenticated to the same public images before the oracle.
An m-block response has height at most H = m · weight · R. Include that
height check in a. Define w as the probability that a script on the
original measured packet obtains a validated matrix witness. The script
reads m lanes, recomputes the honest response, takes a signed difference
and checks its nonzero reduction, height ≤ 2H and every matrix row.
The [reference theorem](../Proofs/CryptixProofs/CertiAkita/ShellExact.lean)
then gives

```text
max(0, a − w − Lδ)³ ≤ L³ · Pr[the returned block equals the reference block].
```

For this inequality it suffices to count the two recorded outcomes
equal to the respective honest responses. The remaining parts of each
packet stay unmeasured. The extractor uses only the checked responses
and public images. The scoring rule and matrix script need the supplied
blocks. This argument does not justify supplying secret openings to a
reduction.

The [joint alternative](../Proofs/CryptixProofs/CertiAkita/ShellBudget.lean)
also covers a collision in any assigned row comparison along a verifier
trace of at most Nv calls on the same oracle. Each pair of rows must
be assigned before oracle sampling. With N = Q+Nv+1, for every t ≥ 0,
either the probability of the union is at most
w + (35/256) · (N/2¹²⁸)² + Lt or exact recovery has probability above t³.
The N ≤ 2⁶⁴ specialization gives w + (37/256) · 2⁻¹²⁸ or recovery above
2⁻⁷⁹⁵. This is an alternative. It gives no efficient high-probability
extractor, concrete hardness bound, joint multi-coordinate extraction
or total Ix soundness bound by itself.

## Joint coordinates and the repetition budget

The [joint checker](../Proofs/CryptixProofs/CertiAkita/ShellJoint.lean)
uses one common oracle window for the row. For each live coordinate it
checks two replies with distinct slots at that coordinate and identical
off-axis digests. The quotient vector opens all the supplied images.
Every table explaining all the replies must equal that vector.

There is no known source grid in this construction. Under the checked
digit layout the [postprocessor](../Proofs/CryptixProofs/CertiAkita/ShellJointScript.lean)
returns a compatible source, an index that fails canonical balanced
recoding, or a signed difference that passes the matrix witness check.
The [joint law](../Proofs/CryptixProofs/CertiAkita/ShellJointCover.lean)
conditions on one common table before multiplying the trial masses.
It uses fresh preparations of the measured experiment. The first
successful trial at each coordinate can be retained for up to R trials.

Let m be the number of live coordinates, `L = (2Q+1)^2` and
`δ = 2^-265`. For positive η, `0 ≤ g ≤ 1` and `2m ≤ R g³`,
[Machine.multiple](../Proofs/CryptixProofs/CertiAkita/ShellJointClient.lean)
gives

```text
acceptance ≤ m L (δ + g + η) + evidence / η²
             + 2 (sourceMass + badMass + witnessMass).
```

Evidence sums the measured conflict probabilities over the live
coordinates. The three final terms count the actual processor outputs.
For a packet-selected parent from a public eligible set of size t,
[Family.finite](../Proofs/CryptixProofs/CertiAkita/ShellJointSites.lean)
charges a factor t when guessing the parent. A restricted two-parent
verifier has a checked factor of two. With at most k coordinates the
call allowance per guess is `R k c (Q+Nv) + k` with c equal to 4 when
restoring and 3 otherwise.

**This repetition proof is too expensive for a concrete release.**
The [downstream client](../scripts/CheckAkitaJoint.lean) proves two
necessary sizes of R under the sufficient conditions of the bound.
Even assigning the entire error allowance to just `k L (δ + g + η)`
for `k ≥ 1` gives the following limits.

| Sampling allowance | Required R for this argument |
| --- | ---: |
| `(N/2^128)^2` with `N ≤ 2^64` | At least `2^385` |
| `((Q+1)/2^128)^2` | At least `2^769` |

The first row forces `g ≤ 2^-128`, and the second forces
`g ≤ 2^-256`. Substitute those into `2k ≤ R g³`. These limits apply
to the stated cutoff and amplification proof. They provide no lower
bound on other extraction methods or on the security of the PCS.
A production proof must also control the eligible-parent factor,
measured conflicts and invalid digits, and bind recovery through the
actual folds to the claimed evaluation. These results are separate
from the [physical v7 certificate](certiakita-physical.md).

### A bound calibrated to the success gap

[ShellAdvantage](../Proofs/CryptixProofs/CertiAkita/ShellAdvantageClient.lean)
uses one accepted transcript to fix a parent and an initial reply at
each coordinate. Additional trials start from fresh preparations.
Let `t` be the number of eligible sites fixed in advance, `k` a positive
upper bound on their coordinate counts, and `g` the acceptance
probability minus `t k` times the ticket rate. For positive `g`, one
fresh run per coordinate gives recovery mass at least `(g/t)^k g`
before deducting failed recoding and inconsistent signed differences.

With a known public lower bound `1/d ≤ g`, the
[calibrated estimate](../Proofs/CryptixProofs/CertiAkita/ShellAdvantageFresh.lean)
gives at least `g/4` before those same deductions, with at most
`R = 2 d t k (k+2)` repetitions per coordinate. The
[query account](../Proofs/CryptixProofs/CertiAkita/ShellAdvantageCost.lean)
is at most `(1 + R k)(Q + Nv) + k` scalar calls. This proof avoids the
earlier cubic dependence on an inverse cutoff. For a very small gap
the cost can still be prohibitive. Neither deduction has a general
small bound. The result requires repeatable preparation and gives
no circuit-time bound or extraction across a production fold schedule.

## Recheck the proof

```sh
lake build --wfail Cryptix.CertiAkita CryptixTest.CertiAkita
scripts/check-akita-shell.sh
cd Proofs
lake build CryptixProofs.CertiAkita
lake env lean -DwarningAsError=true CryptixProofs/CertiAkita/ShellBudgetAudit.lean
lake env lean -DwarningAsError=true ../scripts/CheckAkitaShell.lean
lake env lean -DwarningAsError=true ../scripts/CheckAkitaSupport.lean
lake env lean -DwarningAsError=true ../scripts/CheckAkitaJoint.lean
lake env leanchecker --verbose CryptixProofs.CertiAkita
```

The default native CPU test runs recovery at dimension 256 with
strides 1 and 2 and checks all sampler profiles. Use
`scripts/check-akita-shell.sh --full` for recovery at all four
dimensions. This can take several minutes.

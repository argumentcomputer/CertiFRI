# CertiAkita and the 128-bit QROM proof target

The [radix-16 implementation](certiakita-range16.md) now checks two
range sum-checks on the pinned Init A request. Its next typed
reduction and public CPU prover reach a single outstanding opening.
The remaining joint terms cover earlier reference extraction, the
registered successor and its opening, and bounded matrix disagreements.
Their computational costs are still open. The additional product
step and signed transport are outside the native range receipt.

The [linked public verifier](certiakita-linked-opening.md) checks all
20 AIR columns through one fp128 opening. The [joint link theorem](certiakita-link-channel.md)
reduces the risk of an accepted incorrect column conclusion to the
opening event for a fixed interpretation plus N²/2¹⁰⁷, where N = Q+36
and N ≤ 2⁶⁴. It covers all seven link hash families and includes
rejection sampling. This single-field bound misses the 128-bit target.
The [hash-width audit](certiakita-hash-widths.md) identifies the
remaining 32-byte bindings in the Ix claim and Akita layer.

The [p275 quadratic request](certiakita-quadratic-link.md) uses
the real public AIR fixture and gives a smaller conditional
contribution, `((Q+36)/2^128)^2/32` over the same query range.
Lean connects all seven link domains to the Ix request checker.
This candidate still needs a commitment and authenticated opening
over the new field. The old opening does not transfer.

The [first-fold matrix theorem](certiakita-matrix-fold.md) now
covers the linked request under a fresh p275 commitment. It adds
one adaptive signed-fold challenge test and bounds the two information
terms together by `(5/128) × ((Q+36)/2^128)^2`. Its unresolved event
includes missing authentication and concrete matrix disagreements.
The witness reader and computational costs still need justification.

See the [recorded-history theorem](certiakita-recorded.md) for the
full physical challenge path, row residual and address cost, and
the [five-draw comparison](certiakita-prefix.md) for its opening terms.
It refines the [byte-oracle reduction](certiakita-physical.md) with
its simultaneous sampler bound. The [fixed-key comparison](certiakita-v7-route-a.md)
details the independently addressed bank model. The
[joint shell client](certiakita-shell.md#joint-coordinates-and-the-repetition-budget)
identifies an explicit cost obstacle for coordinate-wise repetition.

**Production PCS certification remains open.** Lean proves a 128-bit
query curve for [weak source extraction from AKR1](certiakita-root.md),
a separate public certificate that discloses the source grid on
covered honest runs. Lean also reduces failure of
the [one-fold tagged verifier](#the-linked-successor-theorem) to explicit
terminal and algebraic events. A separate
[repeated terminal profile](#adaptive-terminal-extraction) meets the
128-bit curve for missing terminal openings. Lean also proves a
[128-bit curve for a separate column check](#the-fp128-column-check).
The column theorem leaves the probability of accepting a false PCS opening
explicit. The [interactive extraction bound](#the-one-fold-interactive-result)
still requires reversible access to the response operation.
Keep CertiWHIR available under its own hypotheses.
The [quadratic component track](certiakita-quadratic.md) now has an
adaptive theorem for one complete sum-check chain, with a pinned
public example that checks the final evaluation directly. It also has
a one-layer GKR reduction and verified signed challenge sampling.
The [indexed V2 theorem](certiakita-gkr-v2.md) covers the complete GKR
tree. It charges a single final-leaf error for an external opening check.
The public 32-group example verifies that leaf directly. The separate
[committed AIR reduction](certiakita-committed-air.md#security-statement-and-its-limits)
checks the GKR leaf and the multiplication gates with a single opening.
For the public 512-row verifier the information term is at most
2⁻¹³¹ when Q + 84 ≤ 2⁶⁴. The probability of accepting another disclosed
grid with the pinned commitment remains an explicit additional term.
The [sequential accounting](certiakita-sequential-qrom.md) now
partitions that event into four disjoint, executable evidence checks.
It also gives a conditional recovery theorem for a 44,620-byte frame
with stronger work checks and the quadratic first message.
The [paired verifier](certiakita-paired-fold.md#what-remains-conditional)
checks actual folded responses and uses a single tagged quantum oracle.
The compact specialization removes the algebraic separation premise for
the periodic public example. Its residual concerns bounded matrix
discrepancies at the first fold. This proves fixed-table consistency
subject to the displayed bound. Knowledge extraction remains open.
Keep the production schedule and the Tier C1 computational bridge
as separate release gates.

The [APQ2 proof](certiakita-apq2.md) extends the public statement to the
full claim digest and commitment, proves dense partial separation, and
identifies the signed matrix witness and its verification script. A
separate [shallow shell argument](certiakita-shell.md) reprograms one
scalar lane and obtains two checked replies on the same state. It
charges a readout gap for unknown blocks. With an authenticated table
it charges an explicit matrix script and proves recovery of the selected
block. The APQ2 executable still uses its earlier opening schedule.

The [multi-level public table comparison](certiakita-shell-path.md)
binds every fold to its full preceding message and proves one bound
for the whole path. The table resolver is fixed. Connecting it to
unknown PCS openings requires a separate extraction argument.

The route letters in the [Ix plan](certiakita-ix-0.7.md) describe what
is being proved. The tiers here describe the assurance for the PCS used
in that route. For example, blinding Route B does not imply Tier B security.

| Tier | Commitment to make | Condition for a stronger label |
| --- | --- | --- |
| A · 0.7 | Native fp128, degree one, explicit Module-SIS and classical random-oracle assumptions. Keep the 100,000-byte ceiling for Ix. | Instantiate the actual schedule, transcript and application theorem. Present the existing single-fold result as functional correctness. |
| B · after A | Prototype the alternative challenge field and schedule, measure size and runtime, and require a checked parameter record. Keep this opt-in and separately versioned. | A theorem with an explicit unproved quantum folding premise remains conditional. The reviewer's 105–135 KB estimate would miss the A/B route cap. Require a separate size decision. |
| C1 · research | Start with one restricted nonterminal and one terminal. Allow a second nonterminal only after bounding the first reduction. | Prove the computational bridge from named assumptions, with concrete costs, then the complete Fiat–Shamir and Ix composition. The 150–250 KB range is a planning estimate. |

No new conjectures is a useful goal. Even if attained, the result
still depends on explicitly named computational and oracle assumptions.
A category label, a challenge width and the output of `#print axioms`
cannot establish a numerical security level.

## The noninteractive reference verifier

The new proofs use the existing
[standard quantum random oracle model](../Proofs/CryptixProofs/CertiFRI/Qrom/StdEquiv.lean).
The [adversary](../Proofs/CryptixProofs/CertiAkita/MarkedQuery.lean)
starts in any normalized state over finite registers, makes Q superposition
queries, applies an arbitrary final unitary and measures its work register.
The event is averaged over all functions from keys to answers. The proof
adds one query that leaves the measured register unchanged so the final
unitary fits the existing recording theorem.

For each fixed query key x, let at most a fraction ε of the possible
answers be marked. The measured output can choose a classical verifier
input adaptively. If a verifier with budget V encounters a mark, then
`Qrom.trace_bound` bounds that event by

```text
16 (Q + 1 + V)² ε + 2 V / |Y|.
```

The proof bounds the first marked entry in a compressed oracle database,
then uses the actual execution trace of the classical verifier. It makes
no independence assumption between the verifier and the adversary.

### What is bound to bytes

[`OracleReplay.run_verify`](../Proofs/CryptixProofs/CertiAkita/OracleReplay.lean)
identifies the oracle program with `Wire.verifyOpeningBytes` on every
input, for every oracle and every plan of prefix encoders and decoders.
Malformed framing, bad nonce ranges and wrong message counts require no
queries. The eager program uses V = 2 × tail + 8 logical queries on an
admitted frame. They cover the root, images, both sum-check loops,
combined weights and the supplied terminal nonce. A logical query can
return a tuple of coins. Counting calls to a concrete hash expansion
requires a separate refinement.

[`Qrom.wire_recording`](../Proofs/CryptixProofs/CertiAkita/WireRecording.lean)
allows any fixed predicate on the measured output, including the claim
and proof bytes it selects. Its standard-QRO probability of acceptance
with that predicate is at most the compressed experiment's probability
of `allCompletions` plus `2 V / |Y|`. The latter event requires the same
predicate and acceptance of the same frame for **every** completion
of the recorded database. The proof uses canonical encoding and
[`verdict_of_recording`](../Proofs/CryptixProofs/CertiAkita/OracleReplayRecorded.lean).
Bounding the remaining compressed probability of a false opening is a
separate obligation.

### A finite instantiation and the sum-check reduction

The [tagged plan](../Proofs/CryptixProofs/CertiAkita/OracleReplayTagged.lean)
uses an ordinal, a 256-bit chaining value and a typed message as its key.
Each nonterminal answer supplies a new link and a separate 256-bit draw.
The terminal has no successor key. For more than 128 terminal blocks
it uses the other half of the word to extend the sign vector up to
256 blocks. The [full vector of indices](../Proofs/CryptixProofs/CertiAkita/TaggedImagesRate.lean)
is bijective with the answer word. `signs_short` preserves every shorter
draw up to 128 entries. An incomplete final interval in a base-q draw
rejects the frame. The
modulo-13 example has a checked honest acceptance witness with 18 distinct
queries. The plan models the reference schedule only. A large field can
make a multi-coordinate draw exceed the coin space entirely.

[`Tagged.disputed_bound`](../Proofs/CryptixProofs/CertiAkita/TaggedComparison.lean)
compares each accepted sum-check with a candidate table for which the
carried evaluation is true. If the initial sums differ, Lean
[locates the first agreeing update](../Proofs/CryptixProofs/CertiAkita/RoundTrace.lean).
Each comparison records both incoming claims and messages, and the
equality weight for a range round. The bound covers the event that
these data agree with a single comparison function of the key chosen
before sampling the oracle. The table itself may vary by outcome.
The quadratic and cubic updates have at most two and three agreeing
scalars respectively. Counting only [admissible draws](../Proofs/CryptixProofs/CertiAkita/TaggedRate.lean)
gives a joint bound of `16 (Q + 1 + V)² (3 / q) + 2 V / 2^512`.

This first bound can exceed one. It requires a prediction from the key
alone. The reduction below reconstructs the comparisons using the
earlier queries and accounts for the possibility of inconsistent links.

## The linked successor theorem

Fix the setup and nonce budget before sampling the oracle. The quantum
prover's measured output may select the commitment, point, claimed
value and proof bytes. For Q quantum queries, V = 2 × tail + 8 logical
verifier calls and N = Q + 1 + V, define

```text
E = 8 N² ((tail + 9) / q + 2 N / 2²⁵⁶) + 2 V / 2⁵¹².
```

For a prime field, [`successor_bound`](../Proofs/CryptixProofs/CertiAkita/BindingReduction.lean)
proves the following inequality for the finite tagged experiment.

```text
Pr[accepted bytes and no valid successor table]
  ≤ Pr[accepted bytes and (no weak terminal opening or ambiguous images)] + E.
```

A valid successor table opens the actual terminal images and partials
at the final point, satisfies the range and binary predicates, gives
both carried evaluations, and satisfies all nine rows at every scalar.
The events use the same oracle and the same adversary. These are joint
probabilities. They give no posterior confidence for a submitted proof.

### How the reduction works

1. [Read the trace](../Proofs/CryptixProofs/CertiAkita/TaggedLog.lean).
   Each key contains its ordinal, the previous link and the current
   message. [Trace identity](../Proofs/CryptixProofs/CertiAkita/TranscriptBinding.lean)
   fixes the public statement and all messages through the terminal
   query. With an invertible terminal determinant it also fixes the
   last two responses and the canonical bytes. This uses equality of
   the entire recorded trace.
2. [Recover earlier answers](../Proofs/CryptixProofs/CertiAkita/LinkDatabase.lean).
   Before a new reply, distinct outgoing links give at most one
   history for the current key. In the compressed oracle the adversary
   can query a later key first. The [fresh-entry estimate](../Proofs/CryptixProofs/CertiAkita/LinkProgress.lean)
   charges a new outgoing link matching either a previous outgoing link
   or a previous incoming link. The second case can complete an old
   key's missing history. Together they cost at most `2 N / 2^256`.
3. [Rebuild the comparison](../Proofs/CryptixProofs/CertiAkita/PrefixTests.lean).
   For each vector of images, fix a table function independently of the
   oracle. `mismatch_bound` holds for any such function. The analysis
   for `successor_bound` uses a noncomputable choice of a weakly certified
   table when there is one. This choice is a mathematical part of the
   proof. An efficient extractor remains to be constructed.
4. [Run the checks backwards](../Proofs/CryptixProofs/CertiAkita/PrefixSound.lean).
   The actual terminal evaluation forces the initial fused sum except
   at an agreeing cubic update. The affine mix separates the claimed
   mapped evaluation, the binary residual and the row relation.
   The range loop checks the quadratic update and the first loss of a
   nonzero binary residual on the remaining cube. The [image draw](../Proofs/CryptixProofs/CertiAkita/ImagesCheck.lean)
   costs at most `(tail + 2 + 3 + 4) / q` for the range table, scalar
   row test and four-coordinate row batching. This bounds every site.
5. [Bound the quantum event](../Proofs/CryptixProofs/CertiAkita/DatabaseProgress.lean).
   The [single-register estimate](../Proofs/CryptixProofs/CertiAkita/FiberBound.lean)
   counts the squared masses of the blank component before and after
   decompression together. This gives a factor of 8 in the probability
   bound. The final term pays for recording the classical verifier.

### What the original terminal estimate leaves open

If there is no weak opening at a fixed terminal statement, some coordinate
has no accepting pair differing by the prescribed sign flip. The
[pair assembly](../Proofs/CryptixProofs/CertiAkita/TerminalSupport.lean)
allows different base challenges at different coordinates. Consequently
[at most half of fresh answer words](../Proofs/CryptixProofs/CertiAkita/TerminalDraw.lean)
can have accepting terminal responses there.
[`adaptive_terminal_bound`](../Proofs/CryptixProofs/CertiAkita/AdaptiveTerminal.lean)
now handles a prover selecting the prefix and nonce adaptively. On
accepted frames missing a weak opening with compatible fraction at most
δ, it gives `8 N² (δ + 2 N / 2^256) + 2 V / 2^512`.
`terminal_half_vacuous` proves that using δ = 1/2 gives an upper bound
above one, even at Q = 0. The original format has no 128-bit terminal
guarantee from this argument.

If two certified tables differ, [`ambiguous_blocks`](../Proofs/CryptixProofs/CertiAkita/TerminalBinding.lean)
gives a live block with distinct pairs satisfying the scaled bounds and
the same public image. This is an existence statement. It does not
bound the probability of ambiguity by a computational assumption.

[`branch_bound`](../Proofs/CryptixProofs/CertiAkita/BranchReduction.lean)
recovers one native-ring branch for the actual root challenge. Its
residual also counts the absence of an authentic table with canonical
gadget paths and the chosen packing response cap. A full knowledge
proof must obtain compatible branches at different root challenges
with concrete costs. The production fp128 schedule and its BLAKE2b
transcript have no such theorem yet.

The [original root reduction](certiakita-root.md#original-single-root-verifier)
now charges the possibility of incompatible paths explicitly. Its
recording estimate at half support still exceeds one. AKR1 enforces
common paths directly through new response checks. That changes both
the acceptance predicate and the information available to the verifier.

### A numerical check of the reduction

The [restricted setup](../Proofs/CryptixProofs/CertiAkita/ReferenceSetup.lean)
uses q = 131,071, one source block bit, base-four depth 9, binary
depth 17 and terminal cap 1. The row maps two ring elements to
`x + 5 y`. Their doubled coefficients lie in the balanced interval
from −2 to 2, so this setup admits at most one certified table per
image vector. The [witness](../Proofs/CryptixProofs/CertiAkita/ReferenceWitness.lean)
is a 3,247-byte zero opening at the origin under the constant zero
oracle. Lean checks its 24 queries and its valid successor table.

For the uniform oracle experiment with one terminal attempt, Lean
[bounds the joint event](../Proofs/CryptixProofs/CertiAkita/ReferenceGuarantee.lean)
that bytes pass, a weak terminal opening exists and its table fails
an algebraic check. The bound is 0.702 for one adversary query and
0.998 for at most six. These small-query checks demonstrate a bound
below one. They do not meet the 128-bit target. The witness is a
separate non-vacuity check for a particular oracle.

## Adaptive terminal extraction

The original verifier remains available. Two opt-in checks address
different requirements of the full-disclosure reference terminal.

| Check | Extra bytes | Proved result |
| --- | ---: | --- |
| [Direct solve](../Cryptix/CertiAkita/TerminalVerifier.lean) | 0 | A returned table is a checked weak opening of the original disclosure. The solver is complete for a unit determinant over an odd prime field. |
| [Repeated packet](../Cryptix/CertiAkita/TerminalProver.lean) | `4 k × scalarWidth(q)` | For k ≥ 264, missing openings have a 128-bit QROM bound, including adaptive choice of the input, proof and nonce. On the unit branch this also bounds failure of the direct solver. |

### Direct solve on original bytes

`TerminalBatch.extractBytes?` checks the original opening and retains the
replayed point. The [solver](../Cryptix/CertiAkita/TerminalSolve.lean)
recovers each pair of ring elements from its public image and partial
using the two linear equations. It validates the determinant inverse,
the inverse of two, both equations, the scaled coefficient limits, and
the terminal evaluation. The
[automatic inverse](../Proofs/CryptixProofs/CertiAkita/TerminalInverse.lean)
uses conjugation and inversion of the scalar norm.

[`direct_iff`](../Proofs/CryptixProofs/CertiAkita/DirectExtraction.lean)
characterizes success on the unit branch. On a nonunit determinant a
failed solve does not exclude a weak opening. The stricter
`verifySolved` predicate rejects whenever no checked solution is returned.
`Tagged.direct_bound` charges the probability of wrong algebraic checks
on the **actual extracted table** to image ambiguity on solved frames
plus E. This does not extract the original source across root branches.

### One nonce and 264 additional responses

The [packet codec](../Cryptix/CertiAkita/TerminalPacket.lean) retains the
complete original opening as a canonical prefix. It appends k pairs
of ring elements, in index order, without another nonce or count field.
The verifier supplies k. A [terminal request](../Cryptix/CertiAkita/TerminalRequest.lean)
binds the original public input, the messages through the partials,
the nonce and the replayed terminal point. Neither the original final
response nor the new responses enter the key. All k slot indices must
pass at the same key. `augment?` returns failure if even one response
exceeds the cap. Its completeness theorem keeps this condition explicit.
An honest-prover abort rate for nonzero production inputs is still needed.

For a fixed key with no weak opening at most half of the words are
compatible. The fraction of k-tuples is at most 2⁻ᵏ. The
[quantum simulation](../Proofs/CryptixProofs/CertiAkita/VectorOracle.lean)
lets the adversary query individual slots in superposition. It uses
two vector queries per indexed query to load the vector, apply the
selected answer and erase the auxiliary register. The final unitary is
included in the probability identity. With reversible, involutive answer
updates, including XOR, the [resulting terminal error](../Proofs/CryptixProofs/CertiAkita/TerminalRepetition.lean)
is bounded by

```text
T(k,Q) = 16 (2Q+2)² / 2ᵏ + 2 / (2⁵¹²)ᵏ.
T(k,Q) ≤ ((Q+1)/2¹²⁸)² / 2    for k ≥ 264.
```

The [joint experiment](../Proofs/CryptixProofs/CertiAkita/JointOracle.lean)
samples two independent functions. In each of Q rounds the adversary
queries the tagged prefix domain and then the full terminal-key domain.
It can use arbitrary unitaries before, between and after these calls
on one state. It chooses the frame after the queries. The original
classical verifier uses V logical calls, followed by k terminal word
lookups. The proof conditions on each entire function separately,
without assuming independence of the adversary's output from either.

[`missing_at_64`](../Proofs/CryptixProofs/CertiAkita/RepeatedSuccessor.lean)
gives at most 2⁻¹²⁹ when Q+1 ≤ 2⁶⁴. The [byte-level theorem](../Proofs/CryptixProofs/CertiAkita/TerminalByteBound.lean)
includes malformed inputs, binds the same terminal statement to every
response and requires at most 256 terminal blocks. In the joint experiment
the successor theorem for k ≥ 264 gives

```text
Pr[packet passes and no valid successor]
  ≤ ((Q+1)/2¹²⁸)² / 2 + Pr[packet passes and ambiguous terminal images] + E.
```

The first term alone meets the target. E is the earlier algebraic
error, including 256-bit link costs. For the separating cap-one setup
the middle term vanishes. The
[example](../Proofs/CryptixProofs/CertiAkita/RepeatedExample.lean)
proves a combined upper bound of 0.703 at one query per domain and
0.999 at up to six. These include missing openings. The zero opening
extends to 6,415 bytes for every extra oracle, preserving all 3,247
original bytes. A [nonzero regression test](../CryptixTest/CertiAkita/TerminalVerifier.lean)
also checks extraction, augmentation, and rejection of altered answers.
Both formats are research fixtures. No Rust schedule, Ix wire tag,
production hash implementation or verifier ELF is certified by these tests.

Run the fixture checks from the proof package after the normal build.
Use a fresh directory for `--export`.

```sh
lake env lean --run ../scripts/CheckAkitaTerminal.lean --export terminal-fixtures
lake env lean --run ../scripts/CheckAkitaTerminal.lean --check terminal-fixtures
```

## The fp128 column check

The [baseline theorem](../Proofs/CryptixProofs/CertiAkita/ColumnUniform.lean)
uses six independent field coordinates. `ColumnBatch.uniform_qrom` lifts
the existing `6 / q` count to a uniform vector oracle. This leaves the
deployed single-point budget unresolved.

The experimental [executable check](../Cryptix/CertiAkita/ColumnCheck.lean)
uses one ideal 512-bit digest and three scalar opening requests. Read
four little-endian 128-bit words. Reject if any of the first three is
at least the pinned fp128 modulus. Each valid word r determines the
column coordinates `[r, r², r⁴, r⁸, r¹⁶, r³²]` in binding order.
The fourth word is unrestricted. Each query key must fix the table,
row point and all 20 targets with 44 zeros appended.

* Lean [certifies primality](../Proofs/CryptixProofs/CertiAkita/Fp128Prime.lean)
  and [proves the curve determines all 64 columns](../Proofs/CryptixProofs/CertiAkita/ColumnRoots.lean).
  A wrong vector agrees at most 63 times.
* The [digest bijection and reversible XOR](../Proofs/CryptixProofs/CertiAkita/Digest.lean)
  use the actual `CertiBlake2b.Digest64` type. The fresh error fraction
  is at most `63³ / 2^384`. For truthful replies and correct targets
  [exactly q³ × 2^128 digests pass](../Proofs/CryptixProofs/CertiAkita/ColumnCompleteness.lean).
* [`ColumnBatch.column_qrom_128`](../Proofs/CryptixProofs/CertiAkita/ColumnSecurity.lean)
  proves that the missed-error probability with exact scalar replies
  is at most `((Q+1) / 2^128)² / 2`. In particular it is at most
  `2^-129` for `Q+1 ≤ 2^64`. The +1 counts the verifier digest.
* `checkThree_reduction` allows a callback that depends on the measured
  proof and the same oracle. Its bound adds the probability that the
  callback accepts a false scalar at any of the three requested points.
  It assumes no independence between those checks.

The digest type specifies the answer format. The theorem is in the ideal
oracle model. It does not certify a concrete hash function or derive a
fixed table from an Akita commitment. The experimental check has no wire
tag. The [GPU sizes](../akita-gpu/README.md) measure a different,
single-point proof. A batched opening and its serialized size remain
to be evaluated before adopting this variant.

### Reproduce the component proofs

Run `scripts/check-akita-qrom.sh` from a checkout with the pinned Lean
toolchain and Mathlib cache. It builds the executable and tests, checks
each Akita proof with warnings as errors and independently replays the
three Akita module trees. The
[entry point](../Proofs/CryptixProofs/CertiAkita.lean) guards the axiom
dependencies of the main declarations. The
[column and recording locks](../Proofs/CryptixProofs/CertiAkita/AuditQrom.lean),
[binding locks](../Proofs/CryptixProofs/CertiAkita/AuditBinding.lean)
[terminal locks](../Proofs/CryptixProofs/CertiAkita/AuditTerminal.lean)
and [root locks](../Proofs/CryptixProofs/CertiAkita/AuditRoot.lean)
pin the events and theorem types, including the residual terms.
The shared FRI digest dependency
still emits warnings under Lean 4.37.1. The full-library axiom audit is
`scripts/ci.sh axioms` after building `Cryptix` and `CryptixProofs`.

## The one-fold interactive result

[`Transcript.wire_extraction`](../Proofs/CryptixProofs/CertiAkita/InteractiveBytes.lean)
concerns one packing fold and a full-disclosure terminal in dimension two.
It fixes the setup, commitment, opening payload, point, scalar and cap.
It requires `q > 2` and explicit halves and thirds in `Fin q`. Each
response is a `Wire.byteSize p`-byte packet. The test checks the fixed
opening payload and calls the existing [`Wire.verifyBytes`](../Cryptix/CertiAkita/Wire.lean).
Invalid decodings have no accepting mass.

The [strategy](../Proofs/CryptixProofs/CertiAkita/Measurement.lean) has
one normalized finite complex state, a unitary per public tape and a
classical readout of its output basis. A probe applies the unitary,
measures the label and acceptance, and applies the inverse to that branch.
The next probe uses the resulting unnormalized state. The proof allows
noncommuting tests and never copies the starting state. It assumes
reversible access to the response operation. A captured proof file cannot
provide that access.

### What the inequality says

For `L` probes let `pᵢ` be the probability of accepting the i-th tape
when run on the original state. Let `Dₖ` be the absolute difference in
all-accept probability between recording the first k and the first k+1
answers. Both [hybrids](../Proofs/CryptixProofs/CertiAkita/ReadoutLoss.lean)
measure every acceptance bit. Reading the last answer has zero cost.
Let `I` be the joint probability that all probes pass and the
[incompatibility event](../Proofs/CryptixProofs/CertiAkita/Assemble.lean)
occurs. The result is

```text
Pr[all accept and extractor returns a valid weak opening]
  ≥ 1 − 4 Σᵢ (1 − pᵢ) − Σₖ₌₀…L₋₂ Dₖ − I.
```

Incompatibility includes repeated terminal prefixes that disagree,
fused messages with no common prefix tree, unequal reconstructed tables
for one root response, noncanonical digit paths, exceeded fold bounds,
or different paths authenticating to the same statement. The definition
does not assume the extraction conclusion. A weak opening contains
the recovered source blocks with scaled coefficient bounds, authenticated
inner images and partials. Its decoded grid evaluates to the claimed value.
The source digits can differ from a fresh canonical decomposition.

`wire_count` also gives a bound using the complete packet alphabet.
With `K = 256^(Wire.byteSize p)`, it replaces the first two terms and
the recording loss by `(1 − 4 Σᵢ (1 − pᵢ)) / K^(L−1)`. The denominator
can make this bound impractical. At a terminal prefix with unit
determinant, [`Terminal.Prefix.unit_bound`](../Proofs/CryptixProofs/CertiAkita/Verifier.lean)
removes the recording penalty using proved uniqueness of the two response
elements. This local result gives no such uniqueness for the packing fold.

### Work and non-vacuity

The [explicit schedule](../Proofs/CryptixProofs/CertiAkita/Schedule.lean)
flips one root sign at a time. For each choice it uses nine row selectors,
the distinct points among `0,1,−1,2`, every Boolean fused leaf and a
terminal sign-flip chain. The range coins and both fused range weights
are zero on these probes. For `q ≥ 4`, `B = p.count` and `T = 2^p.tail`,
the count is `L = (B+1) × 9 × 4 × 4T × (T+1)`. The experiment uses up
to L forward calls, L inverse calls and L recorded packets.

The [modulo-13 witness](../Proofs/CryptixProofs/CertiAkita/NonVacuity.lean)
has two source blocks, 32 terminal blocks and 456,192 probes. The proof
uses a terminal cap of six and a fold cap of four. Lean proves that the
honest strategy recovers the source digits and succeeds with probability
one. [`honest_bound`](../Proofs/CryptixProofs/CertiAkita/HonestBound.lean)
also proves that every recording gap and the incompatibility probability
vanish for the honest strategy. This is a symbolic proof, independent of
running a quantum device or enumerating the response space.

### Remaining reduction

The [single-readout reduction](certiakita-sequential-qrom.md#interactive-extraction)
replaces the sum of individual recording losses by a single distinguishing
game and accounts for six disjoint failure types. It also averages over
the root sign vector. The other coordinates still use scheduled probes.

These are deliberately selected tapes. A prover's ordinary acceptance
rate alone gives no useful lower bound here. The next step is to relate
freshly sampled continuations to extractable families, with concrete
failure and resource bounds. In particular, bound the readout games and
the incompatibility terms for adversarial strategies. The paper's
[coordinate-wise extraction](https://opencryptology.org/2026/1983/text)
motivates the algebraic part. The reference sign schedule and its
quantitative bound do not instantiate the paper's full profile.
The full Fiat–Shamir lift, production oracle refinement, production
parameters and Ix composition are still open. The [IxCC examples](certiakita-ix-0.7.md#gate-2--ixcc-verifier)
each have their own deterministic acceptance statement. Lean checks
the probability bounds separately.

## The statement to prove

Start with a fixed schedule, one commitment and one evaluation. Pin the
setup expansion, field and ring representations, digit layout, challenge
supports, nonce limits, transcript framing and exact byte verifier.
For a stated class of time-bounded quantum provers, specify a uniform
extractor and the joint distribution relating its output to the accepted
statement. Bound acceptance without a valid extracted decommitment in
that game. Give the extractor's time, queries, memory, failure probability
and any expected-time truncation cost explicitly.

[Akita](https://opencryptology.org/2026/1983/text) Def. 10.21 and
(171–173) concern the decoded commitment grid. Application-level padding
and one-hot semantics require their own evidence. Preserve consistency
across repeated commitments. For the Ix wrapper, the extraction target
ultimately includes accepted inner proof bytes for the *same* expected
claim and pins. The opening theorem alone cannot establish that predicate.

For `N = Q + Nv`, the proposed target curve is `(N / 2^128)^2` over a
declared range of adversary and verifier queries. This curve is one at
the endpoint. Publish a strictly useful subrange and the actual advantage
there. If computational terms are left additive, display them and their
resources separately. Never abbreviate them away in a 128-bit label.

## What an Ix verifier artifact must establish

The release unit is a **verifier and its checked theorem**. A user can
validate that unit once and reuse it for many proofs. For each invocation
the user also checks that the public claim is the intended one. Count any
proof-specific evidence toward the 99,999-byte maximum. Report the
reusable ELF, executable closure and theorem closure sizes separately.

There are two precedents in the 0.7 sources.

- [`exec_qrom_soundness_hop4_v7J_zk_128`](../Proofs/CryptixProofs/CertiWHIR/P3/WhirExt5Sound.lean)
  relates a checked WHIR parameter record, a concrete verifier trace in
  the oracle experiment, and a probability bound. Its event, transcript
  and schedule are WHIR-specific. Changing the inner profile to M22 with
  lower blowup requires a new instantiation.
- In Ix, `Ix/Cert/MultiStark/OuterClaimPinnedSound.lean` exports
  `verifyEp1ClaimCompactPinned_sound_bits_124_ep1`. Its outer binders fit
  the Route D bridge. It reconstructs the statement from stdin and
  exposes any hypotheses inside its conclusion. This is the packaging
  precedent. It makes a different numerical claim.

### Two connected Lean theorems

First prove a security theorem for the fixed deployed profile, independent
of whether anyone presents a proof. Then export a theorem with exactly the
following outer binders. These names describe the proposed interface.

```lean
theorem verifyIxAkitaPinned_sound_qrom_128_ep1
    (bs : ByteArray) (h : verifyIxAkitaPinned bs = true) :
    ∃ claim proof, decodePinnedFrame bs = some (claim, proof) ∧
      encodePinnedFrame claim proof = bs ∧ proof.size < 100000 ∧
      pinnedCert.checkOK = true ∧
      acceptedTrace pinnedProfile (rebuildClaim pinnedPolicy claim) proof ∧
      Qrom128For pinnedProfile pinnedPolicy verifyIxAkitaPinned
```

`proof` includes the complete Ix proof envelope. The caller obtains
`claim` independently and checks equality with the decoded public claim.
`Qrom128For` must unfold to a quantified experiment and a proved inequality.
Never accept it as a hypothesis from the caller. Audit the expanded
conclusion, including computational assumptions, and prove a concrete
honest acceptance witness so that a verifier returning false everywhere
cannot satisfy the release tests. The quantified result applies to the
verifier over fresh experiments. It gives no posterior probability that
a particular accepted proof is true.

1. **Bind the actual execution.** Resolve the route and pinned schedule
   independently of prover input. Prove exact consumption, canonical
   encoding, VK and program checks, and equality of the rebuilt statement
   with the one verified by the reduction. Show that the verifier
   parameterized by the oracle specializes to the executable BLAKE2b-512
   code and that its oracle experiment uses identical framing and control
   flow. Make the random-oracle idealization explicit.
2. **Check the parameter certificate.** Prove that the pinned record
   passes, that each field matches the parameters actually read, and
   that success implies the finite inequalities used by the proof.
   Include setup, rings, distributions, rejection, work, query accounting
   and every reduction loss. Name the exact computational assumptions and
   their resource bounds. The checker can validate the arithmetic and
   parameter identities. The Module-SIS assumption stays explicit even
   when every Lean declaration passes the standard axiom audit.
3. **Prove the right event.** Quantify over allowed quantum strategies,
   initial states, auxiliary registers and adaptive statement choices.
   Prove that acceptance of a false Ix claim is covered by the bounded
   event. For knowledge soundness give the extractor, runtime, joint
   distribution and failure event. Compose the PCS with the
   [AIR and GKR reduction](certiakita-ix-0.7.md#native-air-gkr-and-akita)
   and inner verifier on the same public statement. Include the LogUp
   checks, shift and column batching, and the link between the extracted
   trace and accepted inner bytes. Route B also needs a separate joint-view
   privacy theorem for its exact WHIR hop.
4. **Close the total bound.** Include verifier queries in `Nv` and all
   adversary queries in `Q`. Prove a useful range and the total curve
   above, accounting for shared-oracle composition and every computational
   term at the resources of the reduction. At `Q + Nv = 2^64` the
   curve gives `2^-128`. At `2^128` it gives one. If the result carries
   an extra advantage term, print it with the result. A separate
   arithmetic check or a conditional bound with unspecified slack leaves
   the certification gate open.

### Independent validation

Publish the Mode `0x03` stdin ELF with embedded certificate, `bin.ixe`
and `thm.ixe`. Independently authenticate the expected target, environment
root, B2M16 digest of the anonymous theorem envelope and theorem address.
In Ix 0.7 each is 64 bytes. The `Address.blake3Pure` compatibility name
in the Route D theorem resolves to `Address.b2m16Pure` on this branch.
Review the statement at that address and its complete binder inventory.
Reject unreviewed pins supplied alongside the artifact. Check the Lean
kernel replay, standard axioms, and reachable primitives. Exercise both
success and rejection using the same stdin bytes in Lean and the ELF.

From the matching IxCC checkout, the final independent check is

```sh
lake env lean --run tools/VerifyRouteD.lean --max-total-bytes 167772160 \
  "$elf" "$bin" "$thm" \
  "$target" "$envRoot" "$thmDigest" "$theorem"
```

The explicit limit is for the checked binary environment, independent of
the 100,000-byte proof cap. Require exit zero. Route D connects a modeled
successful execution printing `#1` to the theorem's conclusion on those exact stdin
bytes. A closure-only run exits 5 on success. It omits the executable
and ABI checks. Include negative controls for each pin, altered executable
or closure bytes, wrong VK and claim, cross-profile replay and trailing
proof bytes. A theorem about canonical parsing alone cannot authorize a
security label.

## Best literature match

The closest starting point is Cini, Malavolta, Nguyen and Wee,
[Polynomial Commitments from Lattices, Appendix B, Theorem 5](https://opencryptology.org/2024/281/versions/20260428T172000Z.pdf#page=47).
It addresses the **interactive** problem with coordinate-wise challenges.
The theorem requires a recursive relation, coordinate-wise special
soundness and last-round collapsing at every truncation. It carries
inverse-polynomial slack, and extraction time depends on the accuracy
parameter. The appendix also treats correlated challenges and the
noninteractive transformation separately.

| Question | What to establish for Akita |
| --- | --- |
| Can each round be truncated? | Instantiate Definitions 7, 9 and 10 on the genuine transition and witness relation. Include the terminal. Map product challenges, heterogeneous coordinates, nonces and rejection to the required distribution. |
| Does coordinate-wise extraction apply? | Match Prop. 10.29, Def. 10.30 and Thm. 10.31. Each coordinate needs a pair differing only there, with valid descendants. A common anchor and its neighbors would suffice if the other conditions hold. Account for the computational alternative in the paper's conclusion. |
| What must collapse? | State the measurement game for the entire accepted response of each truncated protocol with adversarial side information. Include inner images, both compression paths, quotient digits and any setup prefixes read from the same seed. Prove the relevant joint-distribution reduction. A result about a single independently sampled matrix cannot simply be substituted. |
| Is the extractor concrete? | Carry the accuracy cost, per-level calls, state restoration, persistence and approximation errors through a finite instance. Appendix B.5 needs a simulation argument for correlated queries. The classical tree size is only one input. |
| How does Fiat–Shamir enter? | Count all sequential hash-dependent challenge stages, including sum-checks. Prove the actual verifier's oracle program has the required type and query bound. A special composition theorem is necessary to treat a whole segment as one round. |

[Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889.pdf) give
a related many-round interactive route. [Lombardi, Ma and Spooner](https://arxiv.org/abs/2111.12257)
study state-preserving extraction and simulation in a different setting.
Record the precise theorem and runtime model each time. The shared
abbreviation LMS22 is ambiguous.

For the noninteractive step, [Don, Fehr and Majenz](https://arxiv.org/abs/2003.05207)
give a multi-round measure-and-reprogram theorem with losses depending
on sequential challenge depth. Derive its exact hypotheses and bound
for the candidate transcript **before** implementing a large quantum
rewinding library. [Don et al., Theorem 4.2](https://arxiv.org/pdf/2202.13730#page=16)
concerns a hash-based commit-and-open interface. It does not directly
make arbitrary algebraic commitments extractable.

## Lean proof sequence

1. **Executable relation.** Refine the elected schedule's byte acceptance
   to the paper's branch checks. Prove the algebraic special-soundness
   statements and authenticated successor invariant. Keep the
   [current correctness theorem](../Cryptix/CertiAkita.lean) separate.
   Akita Theorem 10.40 is interactive and Theorem 10.46 is classical ROM.
2. **Hash and field stages.** Model exact domains, finite queries,
   recorded outputs, absorbed encodings, setup, grinding, failures and
   verification-only queries as `OracleComp`. Show that each challenge
   decoder preserves the required probability bound or pay an explicit
   discrepancy. For rejection, include failure in the experiment.
   [StdEquiv](../Proofs/CryptixProofs/CertiFRI/Qrom/StdEquiv.lean)
   provides `stdQro_classicalVerifier_recording_bound`. Its classical
   verifier model and finite input/output spaces must be instantiated.
3. **Algebraic truth before each draw.** Reuse
   [`rbrSound_sumcheck`](../Proofs/CryptixProofs/CertiWHIR/Theory/Sumcheck.lean)
   only after fixing the relevant truth table independently of that
   challenge. Refine the cubic message and the weighted endpoints of the
   equality-factored quadratic. A computationally bound witness needs a
   proof of that independence. Audit each application of
   [`compressed_oracle_bcs_lift_bound`](../Proofs/CryptixProofs/CertiFRI/Qrom/CompressedOracle.lean).
   It takes round-by-round soundness, oracle and observation laws, and
   an implication from the forgery event to a database transition or
   digest collision. The implication is substantive.
4. **Computational bridge.** State all outstanding assumptions as explicit
   theorem arguments. Develop the one-fold truncation and collapsing games,
   then the interactive knowledge theorem. The compressed-oracle query
   model alone does not meter the computation between queries. Include a
   circuit or time bound for each computational reduction. Do not assume
   that the proposed lossy setup is injective. Require a published lemma
   matching the exact domain and joint setup, or prove the needed property.
5. **Compose and audit.** Prove Fiat–Shamir soundness with the actual
   sequential stages. Reconcile the paper's indexed coordinate streams,
   upstream implementation tapes and Ix's proposed BLAKE2b transcript.
   Instantiate a non-vacuous schedule and byte fixture. Check all costs,
   reductions, assumptions and query ranges. Extend to two folds only
   after the resulting inequality remains useful. Link the application
   and Route D theorem to those same accepted bytes.

## What Lean has checked in this review

[`ColumnBatch.false_target_bound`](../Cryptix/CertiAkita/ColumnBatch.lean)
counts the uniform column challenges on which a fixed false target
vector could agree with the true opening. The bound is `n/q` for
`n` coordinates over a field of order `q`. The 20-column example pads
to 64 slots and gives `6/q`. This bound alone is too large for the
sufficient flip budget below at the initial fp128 profile. Account for
this term in the full transcript proof, including any strengthening
of the sampling profile. The lemma assumes a fixed table and fixed
targets. The commitment and quantum oracle arguments must justify
that use in the deployed protocol.

[`scripts/CheckAkitaQrom.lean`](../scripts/CheckAkitaQrom.lean) is a
standalone research check. After building the test and proof dependencies,
run it from the proof package.

```sh
lake build --wfail CryptixTest.CertiAkita.WhirCandidates
cd Proofs
lake build CryptixProofs.CertiWHIR.Theory.WhirMCA
lake env lean -DwarningAsError=true ../scripts/CheckAkitaQrom.lean
```

- **Error accounting.** `informationBudget128` proves that for
  `1 ≤ N ≤ 2^128`, `Nv ≤ N` and `ε ≤ (3/4)/2^261`, the sum
  `16 N² ε + 16 N³/2^512 + 2 Nv/2^512` is at most half the target curve.
  This reserves room for the other losses. The calculation only applies
  once a joint round-by-round proof and recording argument justify those
  terms. Independent events need their own accounting. Even a raw
  degree-two extension with fewer than 2²⁵⁶ elements cannot by cardinality
  alone justify that sufficient threshold. Prove the actual joint
  sampling and work-predicate bound.
- **Exact support.** `shell_thresholds` proves `5^64 < 2^256` and
  `2^264 ≤ choose(256,63) × 2^63 < 2^265`. The unfiltered signed shells
  (512,46), (1024,38) and (2048,32) meet the latter cutoff. The
  [unfiltered digest sampler](../Proofs/CryptixProofs/CertiAkita/ShellProfile.lean)
  now covers those choices and (256,64). Filtering or altering this
  distribution needs separate analysis.
- **Checkpoint count.** Two width-64 nonterminals already contribute
  `65² = 4,225 > 4,096`. Akita (197) makes the classical count
  `16,900 × 2^χroot × (1 + Bterm)`. This is neither the quantum runtime
  nor the number of Fiat–Shamir rounds.

## Independent privacy gate for the blinded route

The [initial grid](../CryptixTest/CertiAkita/WhirCandidates.lean) passes
the executable certificate check. All b0 = 3 variants exceed the 132-query
per-round bound in [WhirQromGenCtx.OK](../Proofs/CryptixProofs/CertiWHIR/Qrom/WhirBadEvents.lean).
The original M22 low-blowup slack vectors also miss
[FullQrom259OK](../Proofs/CryptixProofs/CertiWHIR/Theory/WhirMCA.lean).
The research check proves `revised_full` for six candidates, covering the
executable checker, both query ceilings and the full ladder inequalities.

| m | b0 | qpow | Revised counts |
| ---: | ---: | ---: | --- |
| 20 | 4 | 28 | 124, 81, 61, 49 |
| 20 | 5 | 28 | 100, 70, 54, 45 |
| 22 | 4 | 28 | 123, 80, 60, 48, 40 |
| 22 | 5 | 28 | 99, 69, 53, 44, 38 |
| 22 | 4 | 32 | 121, 78, 59, 47, 40 |
| 22 | 5 | 32 | 97, 67, 53, 43, 37 |

Benchmark the revised M22, b0 = 4, qpow = 28 candidate first if the
actual aggregation-verifier trace fits. The [M22 proofs](certiakita-sequential-qrom.md#m22-whir-and-the-private-route)
now instantiate the ordinary opening forgery bound and prove classical
data processing for algebraic views. The [weighted opening theorem](certiakita-weighted-m22.md)
now covers the full recorded traversal. Only the sparse weights need
a separate rule for the adaptive input bound. The
[first-tree theorem](certiakita-weighted-m22.md#privacy-in-the-independent-challenge-game)
allows a quantum observer to query the tree oracle after disclosure.
It keeps the keyed salt advantage explicit. The complete weighted
Fiat–Shamir distribution of proof bytes, metadata, failures, auxiliary
quantum registers and oracle remains open.

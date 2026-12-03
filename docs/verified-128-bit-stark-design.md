# Design: a formally verified 128-bit statement for the shipped STARKs

The implemented Johnson-bound theorems cover native byte verification in the classical
random-oracle model. Their error depends on the profile, shard count, fixed-key setup
and adversary's work. For example, under the binary pinned profile and setup bounds in
`TightBound.tightBound_bits_124`, one shard satisfies `min(1, ε) ≤ T / 2^124`,
where `T` counts byte-oracle queries and transcript hashing work. The original 128-bit
design target is stated below. A recursive Aiur circuit evaluates concrete BLAKE3 for
its child, so applying these bounds across that check requires a separate composition
argument. Whole-proof hiding has its own theorem and bounds in
[hiding-zero-knowledge.md](hiding-zero-knowledge.md).

The full statements and axioms are locked in `Proofs/CertiFriProofs/Audit128/`.
The early sections record the proposal for `remediation/t4-certifri` at `4f563b7`
(PR #8). Later sections give the implemented statements and remaining conditions.

## Problem

Downstream (Ix) wants to state: *if the byte-level verifier accepts a key, a
list of public claims and a proof, under the shipped parameters, then those
claims are sound with error at most `N / 2^128` in the classical
random-oracle model*, with every hypothesis discharged for the systems it
actually runs.

PR #8 proves most of the cryptographic core. Seven gaps separate it from that
statement.

| # | Gap | Where it shows up |
|---|---|---|
| G1 | No lookup-balance theorem in the Johnson regime | `rbrSound_sdoomedTensorJ` has round errors `0, 0` for `β, γ` |
| G2 | Numeric hypotheses are assumed: system size, and the batch bounds `B` | `hC`, `hZ`; `BoundsLE sys B N`; `roundErr` uses `itemBound sys B`, `lenBound sys B` |
| G3 | Accepted batches outside the size bounds are outside the theorem | the bounded event is `accepts ∧ BatchCoveredPruned B a ∧ bad` |
| G4 | Side conditions have no checker here; integer balance needs a weight bound | `Circuit.LookupsPlain`, `FixedOk`, `HeightOk`, `balanced_int_of_balanced` |
| G5 | The shipped zero-knowledge proof shape is not accepted by the Lean verifier | `shapeOk` requires one quotient matrix per active circuit |
| G6 | The theorems are about a verifier run with ideal primitives | `batchTensorPrunedSpongeAccepts` uses oracle-backed hashers and challenger |
| G7 | Downstream re-implements the Lean verifier | Ix's `verifyBatchBytes` refines `verifyBatchTensor` only conditionally |

The shipped 32-byte digest is *not* a gap for a bounded adversary; see
"The digest" below.

G1 needs new mathematics. G5 and G6 need new proofs about existing code. The
rest is checkers, restated theorems and plumbing.

### What each shipped profile gets today

| Profile | Parameters | Verifier | Constraints | Lookup balance |
|---|---|---|---|---|
| IxVM, recursion, aggregation | `(lb 2, q 128, pow 20)` | `verifyBatchTensor` | Johnson, `L = 5` | unique decoding only |
| Endpoint 1 balanced | `(lb 4, q 58, pow 28)`, 8-ary | `verifyBatchTensorMultiArity` | Johnson, `L = 8` | unique decoding only |
| Endpoint 1 compact, zk | `(lb 4, q 55, pow 30)`, 8-ary | `verifyBatchTensorMultiArity` | Johnson, `L = 10`, for the non-hiding shape; hiding shape: Johnson at the three 8-ary presets, single proofs and one-shard batches (G5, `docs/hiding-shape-soundness.md`) | unique decoding (non-hiding); Johnson for one hiding shard |

With stage-1 pinning (`verifyBatchPinned`, Design C below) all three get
Johnson-regime lookup balance jointly with the constraints, for any number of
circuits and shards: the first with the binary pinned verifier at `L = 5`,
the two Endpoint 1 profiles with the variable-arity pinned verifier at
`L = 8` and `L = 10` (non-hiding shape), each under its size hypotheses (G2,
including the pinning bound). The byte-level statement for the pinned
binary verifier is proved from one named obligation
(`verifyBytesPinned_soundness_v6_569`, "The pinned byte-level statement"
below). A proof of one shard of a multi-circuit system needs no pinning: the
unpinned verifier is 128-bit for one shard with any number of circuits at all
three parameter sets (`soundness_verifyBatchTensor{,MultiArity}PrunedSpongeJ1_*`,
`P3/GoldilocksExt3JohnsonLogup.lean`, `docs/multi-circuit-johnson-balance.md`
§9); a pinned batch of one shard (`prove_one_shard`, `Profile.oneShard`,
`soundness_oneShard*`) is covered as well.

Lookup balance matters most where the Johnson regime is most needed: IxVM's
memory and cross-circuit calls are LogUp messages, so constraint satisfaction
alone says nothing about a multi-circuit, multi-shard execution.

## Goals

1. One theorem per shipped profile bounding the probability that the
   byte-level verifier accepts `(key, claims, proof)` while no witness both
   satisfies every constraint and has integer-balanced lookup messages that
   include those claims.
2. Every hypothesis is a parameter equation, a bound on the adversary's
   queries, or a `Bool` check that evaluates to `true` on the pinned key.
3. No `covered` side condition on the adversary's output: the verifier
   enforces the size bounds.

## Non-goals

- Quantum adversaries. All theorems stay classical.
- Knowledge soundness with an efficient extractor.
- End-to-end completeness of the shipped hiding prover. The hiding single-proof
  completeness result has the conditions described in [Completeness](#completeness).
- Refinement of the Rust `multi-stark` binary to the Lean verifier.

## G1: lookup balance beyond unique decoding

### Why the direct approach fails

In unique decoding each committed column decodes to one polynomial, so the
lookup messages are a function of the transcript and each of the `β` and `γ`
rounds is one Schwartz–Zippel event.

In the Johnson regime each circuit of each shard has up to `L` candidate
tuples. Balance is a property of a *choice* of one tuple per circuit per
shard, because the verifier checks that the accumulated sums of all circuits
and shards add to zero. A union bound over choices costs
`L ^ (circuits · S)`. With `L = 5` and 20 circuits in one shard that is a loss
of 46 bits.

The loss across shards is real, not an artefact of the proof
(`docs/multi-circuit-johnson-balance.md`). Shards fork after `β, γ`, so an
adversary can commit each shard's stage-1 word at agreement `5/8` with two
constraint-satisfying codewords, choose per shard after `β, γ` (a subset-sum
over `K` with about 256 shards), and then grind each shard's FRI queries
separately at `2^20 · (8/5)^128 = 2^106.8` queries per shard. Total about
`2^114.8` queries for a batch in which no selection is balanced: cross-shard
balance for the multi-circuit profile sits between that and the
unique-decoding level `2^-106.8` per query, below the 128-bit target. Only the
subset-sum step is heuristic. Within one shard the shared query positions
bound the adversary's freedom by the shard's joint Johnson list (`L`), not
`L ^ circuits`; the proofs do not yet exploit that.

Three designs follow. A covers multi-circuit systems now, B covers the
single-circuit profiles, C is the route to Johnson-regime balance for
multi-circuit systems.

### Design A: unique-decoding parameters where lookups cross circuits

For IxVM, recursion and aggregation, use `(lb 2, q 160, pow 20)`.

What exists:

- `soundness_verifyBatchTensorPrunedSponge_lookups`
  (`P3/GoldilocksExt3Soundness.lean`), for any `δ` with
  `2 δ + (1/2)^lb < 1`, strictly.
- `goldilocksExt3_soundnessTensor_sponge_uniqueDecoding_128_blake3`, the
  160-query FRI instance, at `δ = 3/8`.

These do not compose as they stand: at `lb = 2`, `δ = 3/8` gives
`2 δ + 1/4 = 1`, which fails the strict inequality.

Fix: instantiate at `δ = 3071/8192`.

- `2 δ + 1/4 = 8190/8192 < 1`.
- `(1 − δ)^160 / 2^20 = (5121/8192)^160 / 2^20 ≈ 2^-128.45`, below
  `(3/4)/2^128 ≈ 2^-128.42`. The margin is thin, so prove it by `norm_num`
  on exact rationals.

To do: the query-phase lemma at this radius, then the remaining STARK round
bounds (`roundErr` at rounds 0–3 and the PCS rounds) at the same radius, then
the concrete instance pinned in `Audit128`.

Cost downstream: 160 queries in place of 128, about 25% more Merkle paths and
query hashing in every proof and in the recursive verifier. No protocol
change; new verifying keys.

This does not help Endpoint 1: at `lb 4` unique decoding needs roughly twice
the queries.

### Design B: Johnson balance for one circuit and one shard

For one circuit and one shard the union bound is over `L` tuples. This covers
the shrinker and Endpoint 1.

**Statement.** The bad event must name one witness for both properties:

```
accepts ∧ ¬ ∃ t ∈ ball, constraintsHold t ∧ balanced (items t)
```

Stating "some tuple satisfies the constraints" and "some tuple is balanced"
separately would let different tuples witness each.

**Lookup event.** Use `balPoly` (`Theory/Stark/Balance.lean`), not a test
that the lookup sum is zero. `balPoly items` is nonzero when the items are
unbalanced, and where it does not vanish no denominator is zero and the sum
is nonzero. A zero-sum test alone misses the poles `β + fp(γ) = 0`.

**Proof plan.**

1. **Fix the stage-1 ball before `β`.** After the stage-1 commitment the
   `pre ++ main` columns have at most `L` tuples in their Johnson ball
   (`exists_ballFinset` at that width).
2. **Two rounds over that ball.** For each tuple `s` of the stage-1 ball with
   unbalanced items, `balPoly (items s)` is a nonzero polynomial in `β` over
   polynomials in `γ`. Bound the `β` round and the `γ` round separately, as
   `roundErr` does at rounds 0 and 1, each multiplied by `L`:
   `L · 2 · itemBound / |K|` and `L · 2 · itemBound · lenBound / |K|`.
3. **Connect to the final witness.** `good_of_sdoomedTensorJL` gives a tuple
   over `pre ++ main ++ stage2` satisfying every constraint;
   `ConstraintFailJ` already quantifies at width `w12`, and `projTuple` drops
   only the quotient. A second projection, to `pre ++ main`, is new: define
   it, and prove it lands in the stage-1 ball with the same `θ` and degree
   bound.
4. **Generalise the sum identity.** `Exec/Stark/Lookups.lean` proves that the
   verifier's checks on the accumulators give the lookup-sum identity for
   `shardCols`. Generalise to any column assignment satisfying the
   constraints, then instantiate at `shardCols` (existing theorems, unchanged)
   and at `colsOfTuple`.
5. **Conclude.** The stage-2 constraints make the witness's accumulator the
   lookup sum of its stage-1 projection; the verifier's check makes the sums
   cancel; outside the bad `β`, `γ` events that forces balance for that same
   tuple.
6. **Instances.** `_lookups` variants of the two Endpoint 1 Johnson
   theorems. The zero-knowledge one also needs G5.

The one-shard restriction is a hypothesis `B.shards = 1` that the verifier
must enforce (G3).

Risk: step 4 touches a 600-line file that other theorems depend on. Land it
as a pure generalisation with `Audit128` unchanged before adding the Johnson
use.

### Design C: pin the stage-1 tuple with an early out-of-domain sample

To get Johnson-regime balance for multi-circuit, multi-shard systems, make
the candidate tuple unique before `β` is drawn. This is a protocol change.

Protocol sketch, as a new version. The batch transcript is shared across
shards (`CertiFri/Stark/Verifier.lean`, `verifyBatchTensor`), so the order
matters:

1. Absorb every shard's header and stage-1 commitment.
2. Draw one shared `z₀` from the extension field.
3. For every shard and circuit, absorb the claimed values at `z₀` of every
   preprocessed and main column.
4. Draw the shared `β`, then `γ`. Continue as now.
5. The PCS opens the stage-1 matrices at `z₀` as well and checks the claimed
   values.

Why it should work: two distinct tuples in a ball differ in some column, and
two distinct polynomials of degree at most `2^k` agree at a random point with
probability at most `2^k / |K|`. Except with probability
`C(L, 2) · 2^k / |K|` per circuit per shard, at most one tuple of the ball
matches the claimed values, and the union over circuits and shards is
additive. With `L = 10`, `2^k = 2^32` and `2^24` circuit-shard pairs this is
about `2^-130`.

Costs and unknowns:

- One more opening point on the stage-1 matrices uses part of the
  `kCol + kOpen ≤ 32` tensor cap.
- One extension element per stage-1 column per shard in the proof.
- New protocol version: Rust, the Lean verifier, downstream in-circuit
  verifiers and all keys.
- The interaction of the extra opening point with tensor batching is not
  worked out.

What is proved (`Exec/Stark/JohnsonPinning.lean`, pins in
`Audit128/JohnsonPinning.lean`):

- The pinning lemma `fractionLE_pinFails` (`C(L,2) · d / |K|` for a set of at
  most `L` tuples of degree at most `d`), its stage-1 ball form
  `fractionLE_pinFail1`, and the additive union over all pairs of a batch
  `fractionLE_pinFailBatch` (`C(L,2) · rows / |K|`, `rows` the row budget: the
  trace heights `2^k` of the pairs (shard, active circuit), read off the
  headers, sum to at most `rows`, `RowBudgetOk`).
- The three rounds of the variant as a state function, `PinnedDoomed`, with
  errors as above for `z₀` and the unique-decoding lookup errors for `β` and
  `γ` (`fractionLE_pinnedDoomed_{zero,one,two}`, `_bounds`), for every choice
  of the claimed values made after `z₀`.
- The joint-witness core across circuits and shards,
  `balanced_of_pinned_johnson`.

The executable variant exists (`CertiFri/Stark/Pinned.lean`,
`verifyBatchPinned`; see `docs/multi-circuit-johnson-balance.md` §8), and the
link from it to `SelPinned` is proved, as a statement about the round events
of its transcript (`Exec/Stark/PinnedLink.lean`,
`Exec/Stark/JohnsonPinnedBatch.lean`, pins in
`Audit128/JohnsonPinnedBatch.lean`):

- The Johnson constraint events restricted to the tuples satisfying a condition
  fixed beforehand (`ConstraintFailJW`, `AlphaFailJW`, `ZetaFailJW`), with the
  same `α` and `ζ` errors as the unrestricted ones (`fractionLE_alphaFailJW`,
  `fractionLE_zetaFailJW`; the unrestricted theorems are now their instances).
- The pinned link `claimsFail_of_zetaFailJPinned`: if a shard passes its pinned
  checks while every Johnson-ball tuple of some circuit that takes the pinned
  values at `z₀` fails the check at `ζ`, its pinned opening claims fail. The
  decoder of each height explains the opened values at `ζ`, `ζ·g` and `z₀`
  alike, so the ball member the constraint argument uses takes the pinned
  values. `z₀` off the cosets is checked by the verifier (`pinningPointOk`,
  `pinningPointOk_model`), so it costs nothing.
- `exists_balanced_of_verifyBatchPinned` (both arities, any challenger): if
  `verifyBatchPinned` accepts, the pinned lookup state survived `z₀`, `β`, `γ`,
  and in every shard the `α` and `ζ` events of the pinned constraint argument
  did not happen and the pinned opening claims do not fail, then one tuple per
  pair is in its Johnson ball, satisfies every constraint, takes the pinned
  values (`SelPinned`), and the messages of the whole batch are balanced.

The probability bound for the pinned verifier is proved for both arities, one
proof with the arity as a parameter (`Exec/Stark/StatePinned.lean`,
`Exec/Stark/ShardGoodPinned.lean`, `Exec/Stark/StatePinnedMulti.lean`,
`Exec/Stark/SoundnessPinnedSponge.lean`,
`Exec/Stark/SoundnessPinnedSpongeMulti.lean`,
`Exec/Stark/SoundnessPinnedBatch.lean`, `P3/GoldilocksExt3JohnsonPinned.lean`,
`P3/GoldilocksExt3JohnsonPinnedMulti.lean`; details in
`docs/multi-circuit-johnson-balance.md` §7):

- `soundness_verifyBatchPinnedPrunedSpongeJ multiArity`: for
  `verifyBatchPinned multiArity` (`verifyBatchTensorPinned`, binary;
  `verifyBatchTensorMultiArityPinned`, variable arity) with pruned paths over
  the incremental sponge, any number of circuits and shards, the probability
  of acceptance within the bounds and the row budgets (`BatchCoveredPinned`,
  which the pinned byte-level verifier checks on the decoded headers:
  `Profile.verifyBytesPinned_covered`) while no choice of one Johnson-ball tuple per
  pair, satisfying every constraint and taking at `z₀` the values the verifier
  absorbed, has balanced messages over the whole batch is at most
  `N'·εmax + 3N'²/(2|D|)`, for `εmax` above the round errors `roundErrP`
  (`z₀`: `C(L,2) · rows/|K|`; `β`, `γ`: the unique-decoding lookup errors
  `2 · rowItemBound/|K|`, `2 · rowItemBound · lenBound/|K|`, with
  `rowItemBound = shards · claims + lookupRows + messages`; `α`, `ζ`: as in the Johnson theorem; opening
  rounds: an `RbrSound` bound at `starkShapePinned`, binary, or multi-arity
  with the schedule `scheduleOfShape` of the pinned shape and
  `0 < maxLogArity`: `PinnedPcsRbr multiArity`). Per arity:
  `soundness_verifyBatchTensorPinnedPrunedSpongeJ`,
  `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ`.
- `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569` (binary) over
  `GoldilocksExt3` (`logBlowup = 2`, `128 ≤ numQueries`, `queryPowBits = 20`,
  `θ = 569/1024`, `L = 5`), per-query error `(3/4)/2^128`, under `hC`, `hZ`,
  the unique-decoding `hβ`, `hγ` under the row budget `lookupRows` and the
  pinning bound `4·2^128·(10·rows) ≤ 3p³`; its 32-byte-digest form
  `_digest32` (`≤ N'/2^128` for `6N' ≤ 2^128`) and the `Bool`-check forms
  `_checked`, `_digest32_checked` (`System.admissible`, `Admissible.pinningOk`,
  `Admissible.mainWidthOk`).
- `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced`
  (`θ = 77/256`, `L = 8`, pinning bound with `C(8,2) = 28`) and
  `_ultraCompact400KBZk` (`θ = 37/128`, `L = 10`, `C(10,2) = 45`), variable
  arity, over `GoldilocksExt3` at the Endpoint 1 FRI parameters
  (`sys.fri = FriParams.compact400KBBalanced` or `.ultraCompact400KBZk`),
  per-query error `(3/4)/2^128`, each with `_digest32`, `_checked` and
  `_digest32_checked`. The zero-knowledge profile's parameters are applied to
  the non-hiding proof shape only.

Not proved: a variable-arity pinned instance at the `v6` parameters (no
multi-arity Johnson PCS bound exists at `logBlowup = 2`, `θ = 569/1024`); the
byte-level link from `Profile.verifyBytesPinned` beyond coverage; integer balance (weight
bound, as without pinning); the hiding proof shape. For
the unchanged protocol `Exec/Stark/JohnsonPinning.lean` proves the `L ^ P` union bound over
selections (`fractionLE_selBetaFail`, `fractionLE_selGammaFail`,
`balanced_of_sel_johnson`), and `Exec/Stark/JohnsonLookupsBatch.lean` lifts it
to the batch verifiers for any number of circuits and shards
(`soundness_verifyBatchTensor{,MultiArity}PrunedSpongeJBS`, lookup rounds
`L ^ (B.shards · circuits)` times the unique-decoding errors), useful only for a
handful of pairs.

Recommendation: A for the multi-circuit profiles now; B for Endpoint 1. C is
the only route found to 128-bit cross-shard balance at 128 queries.

## G2: numeric hypotheses

Two groups of numbers are assumed.

**System size.** The Johnson instances assume

```
4 · 2^128 · (L · (constraintBound sys 3 − 1))    ≤ 3 · p^3
4 · 2^128 · (L · zetaBound sys + cosetBound sys)  ≤ 3 · p^3
```

**Batch bounds.** Every theorem is relative to a `Bounds` value `B` (shards,
claims, messages, lengths) and a query budget `N` with `BoundsLE sys B N`.
The lookup rounds' errors are `2 · itemBound sys B / |K|` and
`2 · itemBound sys B · lenBound sys B / |K|`, so `B` enters the error
directly. A check on the key alone cannot discharge these.

`itemBound` charges every shard every circuit at the largest supported height
`2^maxLogDegree`. The pinned verifier instead reads two row budgets of the
bounds, `rows` and `lookupRows`, and rejects a batch whose headers exceed them
(`Admissible.rowBudgetOk`: the sum over shards and active circuits of
`2^logDegree`, and of `2^logDegree · lookups(circuit)`). Its rounds cost
`C(L,2) · rows / |K|` (`z₀`), `2 · rowItemBound / |K|` and
`2 · rowItemBound · lenBound / |K|` (`β`, `γ`), with
`rowItemBound = shards · claims + lookupRows + messages`: constants of the
profile, as the uniform round error of the sponge bound needs, since the
state function is vacuous for preambles outside the budgets. The integer
inequalities a key must satisfy, and the largest budgets they admit, are in
`docs/multi-circuit-johnson-balance.md` §7 ("The admissible row budgets of a
key"); `Admissible.pinningOk` is the check.

Design: pin `B` per profile and check everything numeric in one function.

```lean
structure Profile where
  fri : FriParams
  bounds : BatchBounds
  listSize : Nat     -- L; 1 for unique decoding
  zk : Bool
  rejectInactivePreprocessed : Bool := false

def Profile.numericOk (P : Profile) (sys : System Goldilocks D) : Bool
theorem Profile.numericOk_sound :
    P.numericOk sys = true → hC ∧ hZ ∧ lookupRoundsBelow128 ∧ BoundsLE sys P.bounds N₀
```

The right-hand side lists whatever the concrete instance consumes, including
the lookup-round bounds with the factor `L` from design B. The quantities are
folds over the circuits, so evaluation is cheap; real systems are far inside
the limits (`cosetBound` is about `2^45` for 256 circuits at height `2^32`).

## G3: the verifier must enforce coverage

The bounded event is `accepts ∧ BatchCoveredPruned B a ∧ bad`. An accepted
batch with more shards, claims or messages than `B` is outside the theorem.

Design: make coverage a consequence of acceptance.

```lean
def batchCoveredOk (B : Bounds) (a : BAttemptPruned F EF D) : Bool
theorem batchCoveredOk_sound : batchCoveredOk B a = true → BatchCoveredPruned B a
```

The profile verifier (G7) checks `batchCoveredOk P.bounds` before running
`verifyBatchTensor`. The target theorem then drops the `covered` conjunct.
Under design B, `P.bounds.shards = 1`, so a multi-shard batch is rejected
rather than silently uncovered.

Downstream has runtime limits on batch rows and lookups already; `P.bounds`
must be chosen at or above them so honest proofs still pass.

Under stage-1 pinning the bounded event is
`accepts ∧ BatchCoveredPinned sys B a ∧ bad`: coverage also includes the row
budgets of the headers (`RowBudgetOk`), and the pinned profile verifier checks
both before running the pinned verifier (`Profile.pinnedPreambleChecks`:
`batchCoveredOk` and `Admissible.rowBudgetOk`; `Profile.verifyBytesPinned_covered`).
The row budgets `P.bounds.rows` and `P.bounds.lookupRows` play the role of the
runtime limits on batch rows and lookups above.

## G4: side conditions and integer balance

**`LookupsPlain`.** Ix has an executable system-wide checker with a soundness
proof (`checkCertiFriSystemLookupsPlain_sound` in
`Ix/Cert/MultiStark/GraphAirBridge.lean`). Move it here; it is stated over
`CertiFri.Stark.System` and closes a `TODO.md` item.

**`FixedOk`, `HeightOk`.** Add `Bool` checkers with soundness lemmas if these
are not already decidable.

**Integer balance.** `balanced_int_of_balanced` needs integer lifts of the
multiplicities whose absolute values sum below `p`, over *all* items of the
batch. A bound on the number of entries (`rows · lookups per row`) is not
that. Three pieces are needed:

1. **Per-entry weight.** For each circuit, a bound `w` on `|multiplicity|` of
   any lookup on any row, with a proof that the graph's multiplicity
   expression takes integer values within `[-w, w]`. This is a property of
   the circuit's constraints (for example boolean selectors); it needs either
   a checker for a syntactic class of multiplicity expressions or a
   per-system proof supplied downstream.
2. **Batch weight.** The items are every shard's circuit lookups on every
   row, every public claim with multiplicity one, and the preamble's messages
   with their own multiplicities (`Exec/Stark/Preamble.lean`). Prove
   `Σ |m| ≤ shards · Σ_c rows_c · lookups_c · w_c + claims + Σ |preamble m|`
   and add `that < p` to `numericOk`, with the preamble multiplicities bounded
   by a verifier check.
3. **Message equality.** The conclusion groups items by fingerprint
   polynomial, so two messages that differ by trailing zeros are identified.
   To conclude equality of message lists, prove an encoding lemma for the
   systems in use: for example every message of a channel has a fixed arity,
   or carries its length.

Bundle the key-only checks as `System.admissible : Bool`.

## G5: the hiding proof shape

`shapeOk` (`CertiFri/Stark/Verifier.lean`) requires
`quotientOpened.size = act.length`. The shipped zero-knowledge verifier
(`multi-stark/src/verifier.rs`) expects one more matrix, the randomizer
`R(X)`, and `2 · quotientDegree` slices per circuit. Selecting
`ultraCompact400KBZk` sets FRI parameters only; the Lean STARK verifier would
reject a shipped zero-knowledge proof, and no soundness theorem covers the
hiding shape.

Design:

1. A Lean verifier variant for the hiding shape: the extra matrix, doubled
   quotient slicing, salted leaves.
2. Soundness for it. The quotient identity changes (the randomizer enters
   the batched opening), so `ZetaFailJ` and the size bound `zetaBound` need
   hiding counterparts. Salts only extend the hashed leaves.
3. Test vectors from shipped zero-knowledge proofs, as for the other
   verifiers.

Status: done. The hiding verifier (`CertiFri/Stark/VerifierZk.lean`) and its
soundness are proved end to end, in the ideal model and at the byte level for
the bincode and compact formats, at `ultraCompact400KBZk`,
`compact400KBBalanced` and `compact400KBFast` (one parameter `ZkPreset`,
`P3/GoldilocksExt3ZkPreset.lean`); `docs/hiding-shape-soundness.md` lists
which statement holds for which verifier and key. Multi-shard hiding batches
have per-shard constraint satisfiability only. `goldilocksExt3_ultraCompact400KBZk_hvzk` is
honest-verifier zero knowledge of the algebraic model: the verifier's challenges are inputs of
the simulator, and the prover is a model prover (`docs/hiding-shape-soundness.md` lists where it
differs from multi-stark's). It is not zero knowledge of the Fiat-Shamir proofs the verifier
accepts; no theorem of this branch states that.

**Salt length.** A leaf salt is 32 bytes, the whole keyed-BLAKE3 output (`ZK_LEAF_SALT_BYTES` in
multi-stark, `DomainSep.saltLen` in Lean, one constant on each side, absorbed into the `v6-zk`
challenger seed). The salt terms of the zero-knowledge loss scale as `2^(−8 · saltLen)`; the proved
numeric bounds live with the zero-knowledge theorems, on another branch. It costs 16 bytes per
salted leaf opening over 16-byte salts, about 7.9 to 8.9 KB (5.8 to 5.9 %) per compact proof at
the three hiding presets; `docs/hiding-shape-soundness.md` ("The salt length") has the table. The
soundness theorems are independent of the salt length: the ideal model reads a salt as `saltLen`
base-field values (`saltEmbed`, injective for every length), one salt matrix of width `saltLen` per
height group (`dimsZk sw`).

## G6: from ideal primitives to the byte verifier

`batchTensorPrunedSpongeAccepts` runs the verifier with Merkle hashers and a
challenger backed by the oracle. The byte verifier runs it with BLAKE3 over
byte encodings and a concrete challenger. Moving the decoder does not relate
the two; `TODO.md` section 2 lists the obligations. They are:

1. **Encoding injectivity.** The byte encoding of a row and of a pair of
   digests is injective, and leaf and inner-node encodings are
   domain-separated, so a concrete hash call corresponds to exactly one
   oracle query.
2. **Transcript encoding.** Each observation maps injectively to bytes, so
   distinct ideal transcripts give distinct concrete ones.
3. **Challenge sampling.** The ideal challenger returns uniform field
   elements; the concrete one derives them from hash output. If the
   derivation rejects or reduces, the distributions differ and the difference
   is an explicit additive error term, to be computed and carried into the
   final bound.
4. **Query count.** The number of concrete hash calls per verification is at
   most `shardQueriesPrunedSponge`, so `N` counts what it claims to.

Result: a theorem that the byte verifier's acceptance, with BLAKE3 replaced
by the oracle at the byte level, implies acceptance by
`batchTensorPrunedSpongeAccepts` of the decoded attempt, up to the error from
item 3. This is its own milestone.

Status: items 1 and 4 are proved (`P3/EncodingInjective.lean`,
`P3/ByteQueries.lean`), item 3 is proved together with the fail-closed
property for the whole verifier (`P3/ChallengerUniform.lean`,
`P3/ByteFailClosed.lean`), and item 2 has its deterministic core and the
collision bound (`P3/ByteTranscript.lean`). The theorem itself is stated as
`ByteLinkObligation` (binary) and `ByteLinkObligationMultiArity`, and the
byte-level statements follow from it (`P3/ByteLinkSoundness.lean`). The G6
entry under "Corrections" lists what remains. For the pinned verifier the
same composition is `P3/ByteLinkPinned.lean`, with the link
`ByteLinkObligationPinned` (next section). All three links are proved from a
transcript simulator (`P3/ByteLinkHybrid.lean`), which is the one piece not
proved.

What is proved toward the obligation, and what proving the rest needs:

* **Merkle hashing: proved to agree.** The ideal model hashes a row of base
  elements as its values in `K` (`inputHasher`) and a row of extension
  elements as the values in `K` of the base coordinates of its entries
  (`friHasher`, through `ExtensionOps.toBasis`), which is what
  `ext3HasherSep` does with bytes. The compiled protocol hashes a
  folding-round row as the coordinates of its two (or `2 ^ a`) values
  (`Compiled.Params.encRow`, dimensions of width `2 · leafWidth`) and reads a
  committed folding row back value by value (`Params.entryDec`,
  `entryDec_encRow_getD`); the coordinates come from the field model
  (`FieldModel.leafEnc`, `leafDec`, `leafDec_enc`, `leafEnc_ext`). Every
  ideal-model theorem, down to the round-by-round state functions, the PCS
  `RbrSound` bounds and the Johnson instances, is about this model; the PCS
  and Johnson statements are on oracle-model words and did not change. One
  field-level oracle reproduces both byte hashers (`induced_hashers`), so the
  Merkle queries of the byte verifier are the Merkle queries of the ideal
  verifier under the injective relabelling `leaf r ↦ .rows (r.map base)`,
  `node a b ↦ .node a b`.
* **The transcript: proved from a simulator, constructed in "G6: the transcript
  simulator".** The
  byte challenger chains keyed BLAKE3 over byte encodings and samples by
  rejection; the ideal challenger is a sponge with uniform challenges. Proved
  cores: injectivity of the encodings and uniqueness of collision-free chains
  (`P3/ByteTranscript.lean`), the exact distribution of rejection sampling
  (`P3/ChallengerUniform.lean`), fail-closed sampling
  (`P3/ByteFailClosed.lean`) and the digest-collision bound
  `(Q + N)(Q + N - 1) / 2^257`. The reduction needs a stateful simulator that
  answers the byte adversary's transcript queries from the ideal oracle, and
  an invariant between the two logs carried through `prob`. Items 4 and 5 are
  proved; items 1 to 3 are the content of `PinnedTranscriptSimulation` (see "G6
  architecture"), proved since: `VerifyBytesPinnedSound.pinnedTranscriptSimulation` and the
  squeeze-charged `pinnedTranscriptSimulationSq` (`P3/VerifyBytesPinnedSoundSq.lean`):
  1. *Parsing.* The simulator must parse `d ++ bytes` into observations of
     the kinds the verifier will use, before the proof exists. The kinds are
     functions of the key and of earlier messages for every accepted proof
     (`batchFirstMessage_kinds`, `secondMessage_kinds`, `finalMessage_kinds`;
     the activation bitmaps have the length the shape check enforces), so a
     canonical parser along the simulator's chain exists; it has to be written
     for every round of the pinned transcript (preamble, `z₀`, the claimed
     values, `β`, `γ`, the second message, `ζ`, the opening values, the tensor
     batching, the folding rounds with their proof of work, the final
     polynomial and the query proof of work) and shown to agree with the
     verifier on accepted proofs.
  2. *Chunking.* One byte hash absorbs a whole round; the ideal sponge absorbs
     one digest per step (`splitToSponge`). The simulator issues the sponge
     steps of the chunks in order.
  3. *Challenges spanning several hashes.* A round with `k` sampled words
     reads `⌈8k/32⌉` digests, the later ones rehashes of the previous digest
     alone, and a rejected word shifts every later word. The simulator takes
     the round's ideal answer at the squeeze and produces the byte digests from
     it: a word is the ideal coordinate with probability `p / 2^64`, and
     otherwise a uniform word in `[p, 2^64)`, the choice and the filler bytes
     drawn from spare oracle queries, so the byte digests are exactly uniform
     and their rejection-sampled values are the ideal challenge. The chain
     continues from the last digest of the round, whose position depends on
     the rejections, which the simulator knows.
  4. *Losses.* Proved (`P3/ByteLinkHybrid.lean`). The byte log is bad
     (`TranscriptBad`) when an answer collides with the digest of an earlier
     entry or is the 32-byte prefix of the payload of an earlier query (a
     transcript query placed on a digest before that digest was an answer):
     probability at most `(Q + N)(Q + N - 1) / 2^256`
     (`prob_transcriptBad_le`). The field log is bad (`SpongeBad s₀`) when two
     entries introduce the same digest or one introduces `s₀`: at most
     `M (M + 1) / 2^257` for `M` field queries (`prob_spongeBad_le`).
     Sampling: none.
  5. *Probability.* Proved (`Theory/Oracle/Simulate.lean`). A stateful
     simulation (`OracleComp.simulate`) whose simulator returns logged
     answers for logged queries and uniform answers for fresh ones, under an
     invariant between the two logs and its state (`SimInv`), preserves
     `prob` exactly (`prob_simulate`); memoisation reduces this to the fresh
     queries (`simInv_memo`); `prob_le_of_simulation` bounds an event of a
     simulated experiment by an event after it plus the two bad events.
* The obligation is stated for the bad event of the theorem only. With the
  flat ideal model the Merkle queries coincide and an attempt-preserving
  reduction is expected for every event; the statement is kept as narrow as
  the composition needs.

### G6 architecture: the experiment sequence

The byte-level statement is reached through three experiments over two
oracles. `G : KeyedInput → Digest` is the byte-level oracle (keyed BLAKE3);
`f` is the field-level oracle `STAnsSponge` (Merkle `rows`/`node` queries over
`K`, and sponge queries answered with a digest and a tensor challenge).

| Experiment | Oracle | Merkle hashing | Transcript |
|---|---|---|---|
| `E_byte = byteExperiment verifyM adv attempt` | `G` | `G (leaf bytes)`, `G (node)` | byte chain `G (d ++ bytes m)`, rejection sampling |
| `E_mix` | `G` on leaf/node inputs, `f` on sponge queries | as `E_byte` | ideal sponge `spongeToFS s₀ f` |
| `E_flat = batchExperimentPinnedSponge` | `f` | `f (.rows (coords row))`, `f (.node)` | ideal sponge |

Hops and the lemma that bounds each:

1. **Ideal model with flat folding rows (`E_flat` is sound).** Proved. The
   folding-round hasher of the ideal model hashes an extension row as the row
   of the base coordinates of its entries (`friHasher`, which is what
   `ext3HasherSep` does with bytes). The compiled protocol hashes a
   folding-round row as the concatenation of the coordinates of its values
   (`Compiled.Params.encRow`, dimensions of width `2 · d`, or `2 ^ a · d` for
   arity `2 ^ a`, `d = leafWidth`) and reads a committed folding row back by
   recombining the coordinates (`Params.entryDec`, `entryDec_encRow_getD`);
   the input batches are unchanged. A collision-free log binds a root to one
   coordinate row, hence to one row of values, and the round-by-round state
   functions, the PCS `RbrSound` bounds and the Johnson instances, which are
   stated on the oracle-model words, are unchanged. The ideal-model theorems
   keep their statements and describe the flat model; `induced_hashers`: for
   every byte oracle `G` one field-level oracle reproduces both byte-level
   hashers of the model.
2. **Merkle relabelling (`E_mix = E_flat`, exact).** The experiments are not
   defined. A leaf input `leaf r` maps to `.rows (r.map base)` and a node
   input to `.node`; this is injective with answer type `Digest` on both
   sides, so relabelling the queries of a computation preserves every
   probability (`OracleComp.prob_mapQueries`, proved). No loss, `Q' = Q`.
3. **Transcript hybrid (`E_byte ≤ E_mix + ε`).** Proved from a transcript
   simulator; the simulator is not constructed (below). A simulator answers the
   transcript queries of the byte adversary from the ideal sponge: it parses
   `d ++ bytes m` along the chain it has answered (the kinds of every message
   are functions of the key and of earlier messages, `batchFirstMessage_kinds`,
   ...), issues the sponge steps of the chunks of `m` (one digest per step),
   and answers with a digest whose rejection-sampled words are the ideal
   challenge, filling rejected words and unused bytes from spare queries.
   Losses: a transcript query whose previous digest is answered later
   (`Q_T² / 2^256`), a digest collision in the byte log
   (`(Q + N)(Q + N - 1) / 2^257`, `prob_byteExperiment_digestCollision_le`),
   and none for sampling (`ChallengerUniform`: rejection sampling is exact
   conditional on success; exhaustion rejects, `FailClosed`).
   Expected shape: `Q' Q = c_sim · Q` for the number `c_sim` of sponge steps
   and spare queries the simulator spends per byte query (a constant of the
   pinned transcript), and `ε Q` of order `(Q + N) ^ 2 / 2 ^ 256`.

The final bound is `(Q' Q + S · shardQueriesPinnedSponge) / 2^128 + ε Q` under
`6 · (Q' Q + S · shardQueriesPinnedSponge) ≤ 2^128`.

Status: hop 1 is proved (the flat model is the model of every ideal-model
theorem). Hops 2 and 3 together are the link `ByteLinkObligationPinned`,
which refers to the flat model. It is proved
(`byteLinkObligationPinned_of_simulation`, `P3/ByteLinkPinned.lean`) from two
statements:

* `pinnedQueryCount`, proved: the pinned byte-level check is computed with at
  most `N = pinnedBatchQueries q S = 2304 + S · (50721 + 6985 q)` queries
  (`P3/ByteQueriesPinned.lean`).
* `PinnedTranscriptSimulation P key sys s₀ fslots slots width c`, not proved:
  a `TranscriptSimulator` (`P3/ByteLinkHybrid.lean`) for the pinned byte-level
  check and `batchPinnedPrunedSpongeAccepts`. It has a state, a step that
  answers a fresh byte query by at most `c` field queries, and an invariant
  between the byte log, the state and the field log, such that
  1. *(uniform, fresh)* from every state satisfying the invariant, the step
     answers a fresh byte query with a uniform digest and extends the
     invariant by its answer;
  2. *(sound)* for logs related by the invariant, with no `TranscriptBad`
     entry in the byte log and no `SpongeBad s₀` entry in the field log, if
     the byte-level check accepts an attempt against every oracle agreeing
     with the byte log, the ideal pinned verifier accepts it against every
     oracle agreeing with the field log.

  Item 1 is the coupling of the ideal challenge to uniform byte digests
  (rejection sampling, rehash chain, spare queries) and the relabelling of
  Merkle queries; item 2 is the canonical parser along the chain and the
  chunking into sponge steps, a deterministic statement about logs. The
  probability, the loss accounting and the query count are proved, by one
  generic theorem (`prob_byteExperiment_le_of_simulator`) that also gives
  `ByteLinkObligation` and `ByteLinkObligationMultiArity` from the analogous
  `TranscriptSimulation` and `TranscriptSimulationMultiArity`.

The final statement is `verifyBytesPinned_soundness_v6_569_of_simulation`:
with `M = c · (Q + N)`, the byte-level experiment accepts a bad attempt with
probability at most
`(M + S · shardQueriesPinnedSponge) / 2^128 + (Q + N)(Q + N - 1) / 2^256 + M (M + 1) / 2^257`
under `6 · (M + S · shardQueriesPinnedSponge) ≤ 2^128`, for binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)` and keys passing the
admissibility checks, from `PinnedTranscriptSimulation`.

### G6: the transcript simulator

Proved for the pinned binary verifier. The final statement is
`VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_final`: for a key
decoding to `sys` with the three key checks, a binary profile at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)` with commit proof of
work at most 64 bits, `N = 2304 + S · (50721 + 6985 q)`, `M = (S + 11)(Q + N)`,

    Pr[byte-level acceptance of a batch bad for every ideal log and oracle]
      ≤ (M + S · shardQueriesPinnedSponge) / 2^128
        + ((Q + N)(Q + N - 1) + (Q + N)) / 2^256 + M (M + 1) / 2^257

whenever `6 · (M + S · shardQueriesPinnedSponge) ≤ 2^128`.

The simulator interface (`ByteLinkHybrid.TranscriptSimulator`) is:

1. *On coordinates* (`Theory/Oracle/Split.lean`, `P3/IdealCoords.lean`). A
   fresh byte query must be answered uniformly given the field log. With the
   field oracle's whole answers this is unsatisfiable: a round that samples
   more than four words reads several digests (the rehash chain), and the
   later digests must carry coordinates of the round's ideal answer, which the
   field log holds once the round's query is asked. The simulator therefore
   queries the *coordinates* of field answers one at a time (next state, each
   base coordinate of each field challenge, each number), and the simulated
   adversary runs on the field oracle by `merge`, which asks the whole answer
   for the first coordinate; `prob_merge` (lazy sampling of a product) shows
   this loses nothing.
2. *With faithful acceptance* (`P3/ByteFaithful.lean`). `sound` receives a
   property `Accepts` of the final byte log that the accepting runs of the
   chosen verifier computation have. For the pinned check it is acceptance
   with the *log-strict* challenger (every transcript hash read from the log,
   failing closed otherwise; `exists_faithful`, same query bound `N`).
   Acceptance against every oracle agreeing with the log would not suffice:
   the verifier's hashes need not be in the log.
3. *With the bad event `HybridBad z₀`*: `TranscriptBad`, or some answer equals
   `z₀`, the first 32 bytes of the initial input buffer (else the
   init-prefixed and a digest-prefixed reading of one query can disagree).
   Loss `(Q + N) / 2^256`, in the second term above.

The simulator (`P3/TranscriptSim.lean`) is generic in a grammar: a parser of a
round's bytes given the earlier rounds, and the schedule of its samples. Words
are coupled exactly: a base word is a fresh 64-bit spare `u` when `u ≥ p`, else
the field coordinate; a bits word is the 64-bit number. `uniform` and the query
bound `maxDigests + 10` are proved for every grammar; Merkle hashes are
relabelled (`P3/SimMerkle.lean`). Soundness is the *coupling*
(`P3/SimCoupling.lean`: in good reachable states the rounds of the byte log,
read by the log-strict challenger, carry the ideal challenges; for grammars
that parse each message from one byte string only and have no empty round
after the first) and the *walk* (`P3/PinnedWalk*.lean`: the pinned grammar,
and acceptance by the log-strict pinned verifier gives acceptance by the ideal
one). For the verifier without stage-1 pinning the grammar is the pinned one
without the round of `z₀` (`P3/UnpinnedWalkGrammar.lean`, opening rounds
parametric in `FriTail`), the walk is `P3/UnpinnedWalk.lean`, and the simulator
is `BatchTranscriptSimulation` for the batch check `Profile.batchCheckOf`
(preamble checks, then the STARK verifier); see "The unpinned byte-level
statements". `TranscriptSimulation` and `TranscriptSimulationMultiArity` as
stated in `P3/ByteLinkHybrid.lean` are about `verifyBatchBoundedOf`, which
bounds only the number of shards: the lengths of claims and messages are then
unbounded, an `observeNat n` with `n ≥ p` is the observation of `n - p`, and
the first message is not determined by its bytes, so no grammar parses round
`0`. They are not proved and not needed: `Profile.verifyBytes` checks the size
bounds before it hashes.

## G7: one Lean verifier

Ix's entry point is

```lean
verifyBatchBytes (vkBytes claimsBytes proofBytes : ByteArray) : Bool
```

It decodes all three, runs the verifier to obtain the claims the proof
carries, and compares them with the caller's expected claims. The comparison
is what binds a proof to a statement.

Design: provide the same entry point here, per profile.

```lean
def Profile.verifyBytes (P : Profile) (vkBytes claimsBytes proofBytes : ByteArray) : Bool
```

It must:

- decode the key and check `sys.fri = P.fri` and `sys.admissible`;
- decode the expected claims and the proof;
- check `batchCoveredOk P.bounds` (G3);
- dispatch to `verifyBatchTensor` or `verifyBatchTensorMultiArity` according
  to `P.fri.maxLogArity`, and to the hiding variant for zero-knowledge
  profiles (G5);
- compare the verified claims with the expected claims.

A decoding bug in the proof can only cause rejection. A decoding bug in the
claims or the key changes the statement, so those two decoders need
specification: round-trip lemmas against an encoder, and test vectors from
`multi-stark`.

Downstream then deletes its verifier and its refinement residuals.

## The digest

With `|D| = 2^256` the bound is `N · (3/4)/2^128 + 3 N² / (2 · 2^256)`. Put
`x = N / 2^128`; the bound is `3x/4 + 3x²/2`, which is at most `x` exactly
when `x ≤ 1/6`.

So for the shipped 32-byte digest:

> if `6 N ≤ 2^128`, the error is at most `N / 2^128`.

`N` counts the verifier's queries as well as the adversary's. This is a
literal 128-bit statement for every adversary below about `2^125.4` queries,
and needs no change to the hash. `N` here is the number of *field-level*
queries. For the byte-level pinned verifier it is `(S + 11) M₀` byte-level
queries (or `tightQueries` with the transcript load). So the byte-level form
holds only below the thresholds of "Security level" (`M₀ ≤ 2^94.9` at
`S ≤ 2^16` with the query count alone, `TightBound.cBound_le_six_of_le_94_9`;
`T ≤ 2^120.6` for `S ≤ 2^24` with the transcript load,
`TightBound.tightBound_le_six_of_le_120_6`). Deliver it as a corollary per profile,
alongside the unrestricted bound. The `_digest64` corollaries remain the ones
without the side condition.

Any additive error from G6 item 3 must be folded in before this corollary is
stated.

## The target theorem

Per profile `P`, over the byte-level oracle experiment of G6:

```lean
theorem Profile.soundness (P : Profile) (vkBytes : ByteArray)
    (hkey : P.keyOk vkBytes = true)          -- decodes; fri = P.fri; admissible; numericOk
    (hadv : adv.QueryBound Q) (hN : 6 * N' ≤ 2 ^ 128) :
    prob (fun out =>
        P.verifyBytes vkBytes out.claims out.proof = true ∧
        ¬ ∃ w, Witness P vkBytes out w ∧
               constraintsHold w ∧ intBalanced (items w ++ claimItems out.claims))
      ≤ N' / 2 ^ 128
```

`N' = Q + P.bounds.shards * shardQueries`. `Witness` is the decoded columns
under design A and a member of the Johnson ball under design B.

## The pinned byte-level statement

`CertiFri.P3.ByteLinkPinned.verifyBytesPinned_soundness_v6_569_of_simulation`
(`Proofs/CertiFriProofs/P3/ByteLinkPinned.lean`), the multi-shard headline as
far as it is proved. For a key `vkBytes` that decodes (`decodeKey`) to `key`
with pinned system `sys` (`key.toPinnedSystem`) and a profile `P`, under the
hypotheses below: there is a computation `verifyM` of the byte-level check with
at most `N = pinnedBatchQueries q S_max = 2304 + S_max · (50721 + 6985 q)`
queries (`q = sys.fri.numQueries`), and for every byte-level adversary with at
most `Q` queries with `6 · N' ≤ 2^128` and every output map to (claims, proof)
bytes,

    Pr[ ∃ G agreeing with the final log, P.verifyBytesPinnedOf G vk claims proof
        ∧ ∀ ideal log l and oracle f,
            BatchViolatesPinnedJ s₀ starkModel sys (569/1024) l f (decoded batch) ]
      ≤ N' / 2^128 + (Q + N)(Q + N - 1) / 2^256 + M (M + 1) / 2^257,
    M = c · (Q + N),   N' = M + S_max · shardQueriesPinnedSponge.

`verifyBytesPinned_soundness_v6_569` is the same statement from the link
`ByteLinkObligationPinned` with any `Q'` and `ε`; the version above is it with
the link proved from `pinnedQueryCount` and `PinnedTranscriptSimulation`
(`byteLinkObligationPinned_of_simulation`).

`P.verifyBytesPinnedOf keyedDigest = P.verifyBytesPinned`
(`Profile.verifyBytesPinnedOf_keyedDigest`): the executable verifier is the one
at keyed BLAKE3, and the statement is about a uniformly random `G` (the random
oracle model for keyed BLAKE3). `BatchViolatesPinnedJ`: no choice of one tuple
per (shard, active circuit), each in its Johnson ball, satisfying every
constraint and taking at `z₀` the values the verifier absorbed, has balanced
lookup messages over the whole batch. The event asks this for every ideal log
and oracle, as the byte-level statements without pinning do
(`P3/ByteLinkSoundness.lean`): it is a property of the decoded batch alone. A
statement that reads the committed rows off the byte-level log would need
extraction from that log, which is part of the obligation's proof.

Hypotheses, classified:

| Hypothesis | Kind |
|---|---|
| `decodeKey vkBytes = some key`, `key.toPinnedSystem = some sys` | enforced: `verifyBytesPinned` rejects otherwise (statement is about that key) |
| `P.multiArity = false` (`P.fri.maxLogArity ≤ 1`), `P.fri.logBlowup = 2`, `128 ≤ P.fri.numQueries`, `P.fri.queryPowBits = 20` | choice of profile; the key's FRI parameters are enforced: `verifyBytesPinned` rejects every key with `sys.fri ≠ P.fri` (all of `logBlowup`, `logFinalPolyLen`, `maxLogArity`, `numQueries`, `commitPowBits`, `queryPowBits`). Keys at other parameters, e.g. `(lb 3, 78 q, commit pow 0, pow 20)`, are not covered by this instance and are rejected by a profile at `(2, 128, 0, 20)` |
| `sys.admissible = true` (`FixedOk`, `HeightOk`, plain lookups) | key check the caller must run once per key; `verifyBytesPinned` does not |
| `Admissible.pinningOk p 3 5 P.bounds sys = true` (`hC`, `hZ`, `hpin`, `hβ`, `hγ`, `BoundsLE`, `boundsMax < p`) | key-and-profile check the caller must run once; `verifyBytesPinned` does not |
| `Admissible.mainWidthOk sys = true` (`hmainW`: every circuit has a main column) | key check the caller must run once. A modelling condition: with no value claimed at `z₀` the challenger squeezes `β` right after `z₀` without absorbing, which the chain `nextMsgPinned` does not model |
| size bounds and row budgets of the batch (`BatchCoveredPinned`) | enforced on every proof (`pinnedPreambleChecks`; `verifyBytesPinnedOf_accepts`) |
| `z₀` off the trace domains and the committed cosets of the shard | enforced on every proof (`pinningPointOk`, inside the pinned verifier) |
| `6 · N' ≤ 2^128` | model assumption: query bound of the adversary |
| `32 ≤ fslots`, `numQueries + 1 ≤ slots`, `commitPowBits, queryPowBits ≤ width`, `32 ≤ width` | parameters of the ideal oracle's answer types only; always satisfiable |
| `P.fri.commitPowBits ≤ 64` | choice of profile (the shipped profiles have 0); the ideal answers carry 64-bit numbers |
| `PinnedTranscriptSimulation` | **proved** (`VerifyBytesPinnedSound.pinnedTranscriptSimulation`, `c = S + 11`, `fslots = 32`, `slots = q + 1`, `width = 64`); the final statement `verifyBytesPinned_soundness_v6_569_final` has no hypothesis outside this table (see "G6: the transcript simulator") |

The ideal-model theorem behind it is
`soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checked`.
Downstream's multi-shard batches run exactly the covered parameters
(`(2, 128, 0, 20)`, binary folding, `log_final_poly_len = 0`, `cap_height = 0`,
tensor batching, non-hiding).

## The keyed pinned statement

`CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed`
(`Proofs/CertiFriProofs/P3/VerifyBytesPinnedKeyed.lean`; with every hypothesis a
`Bool` check: `verifyBytesPinned_soundness_v6_569_keyed_checked`) supersedes
the statement above. It differs in four ways.

1. **The key is generated in the experiment from its fixed trace `T`.** In the
   random-oracle model a key digest fixed in advance is the answer of no query
   except with probability `≤ Q / 2^256`, so a statement for a fixed key says
   nothing about the fixed columns of a real key. The experiment hashes the
   low-degree extension of `T` (`fixedMatsF`, `fixedTraceOk`) into a Merkle
   root `d` with the oracle (`keygenRoot`, `merkleRootComp`), hands the key
   bytes `encodeKey (keyWith k₀ d)` to the adversary, and verifies against that
   key. The system `sys.withFixedCommit d` therefore depends on the oracle; one
   bad-log bound covers every `d` because the pinned state functions of these
   systems are keyed by the digest the first message absorbs
   (`Exec/Stark/FixedFamily.lean`), and one transcript simulator covers every
   `d` (the family grammar, `P3/PinnedWalkFamily.lean`). With the tree of `T`
   in a collision-free log, every Johnson-ball tuple has as fixed columns the
   interpolants of `T` (`inBall_fixed_eq_fixedInterp`, `Exec/Stark/FixedKey.lean`).
2. **The batch messages are part of the statement.** `Profile.verifyBytesPinned`
   takes `messagesBytes` and rejects a proof that carries other messages
   (`carriesStatement`); the conclusion is balance against exactly the caller's
   claims and messages.
3. **Balance is over the integers, message by message**
   (`Exec/Stark/BalancePinnedBatch.lean`), under `balanceKeyOk` and the
   verifier-enforced `statementOk` (`Profile.statementChecks`).
4. **The round error is charged to squeeze queries only.** Absorb steps of the
   sponge never change the state function, so the `S + 11` field-level queries
   a byte-level query may cost are charged at most `5` times
   (`P3/TranscriptSimSq.lean`); `S` is left in the collision terms only. The
   `_tight` theorems also remove it from the adversary's part of the
   collision terms, by counting the words its transcript hashes carry (see
   "Security level").

The event is: some oracle agreeing with the final log makes
`P.verifyBytesPinnedOf` accept the generated key, the claims, the messages and
the proof, while `¬ BatchStatementHolds starkModel sys T P.bounds pre`
(`Exec/Stark/SoundnessPinnedFixed.lean`) for the decoded preamble `pre`, whose
claims and messages are the caller's. `BatchStatementHolds` says: there is one
tuple of polynomials per (shard, active circuit) of degree at most the trace
height, whose fixed columns are the interpolants of `T`, on which every
constraint value of the circuit vanishes on every row (at some lookup
challenges and accumulators), and whose lookup messages, with the claims of
the headers and the batch messages, have integer multiplicities (for the
senders, *some* integer lift of total absolute value at most `balanceWeight`;
for the receivers, counts per message congruent to their field sums) with equal
multisets of messages sent and received.

The statement asserts that such a lift exists, not that it is unique. The
only weight hypotheses of the balance theorems are `balanceKeyOk p B sys`
(integer statements), `balanceKeyOk' p B sys` (`FieldWitness.tableBalanceFp`,
`.intBalancedTrim`, `.tableBalanceExact`) and their one-shard forms
`oneShardBalanceKeyOk`, `oneShardBalanceKeyOk'` (the same checks at
`oneShardBounds sys B`); each is the decision of
`balanceWeight B sys < p` (`shards · claims + lookupRows · keyWeight +
messages < p`), and `balanced_int_of_balanced` and
`intBalancedBy_of_fieldBalancedBy` need no more. Under that bound alone a
residue can have two representatives within the weight: in Goldilocks,
`(p − 1)/2` and `−(p + 1)/2` with `W = (p + 1)/2 < p`
(`intLift_not_unique_goldilocks`, `intLift_not_unique_of_odd`,
`Theory/Stark/BalanceLiftUnique.lean`). The lift is unique when
`2 · balanceWeight B sys < p` (`intLift_eq_of_two_mul_lt`; two lifts whose
weights add up to less than `p` are equal, `intLift_eq_of_map_eq`). No theorem
in this document has `2 · balanceWeight B sys < p` as a hypothesis or proves
it from its hypotheses; a consumer that needs the senders' integer
multiplicities to be determined by the field values checks it separately, by
evaluating `2 · balanceWeight B sys < p` on its key and bounds. It holds on
the three real keys (`ixvm-6cf1a6`, `stark-export-c71394`,
`stark-export-bfb46e`, through `Key.toPinnedSystem`; `keyWeight` `18`, `15`
and `42`) at every bound set used in this document (evaluated, not
machine-checked): at the "Real keys" bounds `⟨2^16, 64, 1024, 64, 2^36, 2^40⟩`,
`balanceWeight` is about `2.0e13`, `1.6e13` and `4.6e13` against
`p ≈ 1.8e19`; at the row budgets of `scripts/KeyBalanceChecks.lean`
(`lookupRows ≈ 4.2e16`) it is about `7.6e17`, `6.4e17` and `1.8e18`, so
`2 · balanceWeight < p` with a margin of a factor of at least `5` (the
aggregation key); for the hiding outer keys at one shard
(`docs/hiding-shape-soundness.md`: `keyWeight 15`, `2^26 · 1214` lookup rows)
it is about `1.2e12`.

Two parts of this reading are weaker than they sound: the
constraints hold only at *some* challenges, which matters for constraints that
read the lookup trace or public values, and the multiset equality is real
counting only on channels without table receivers. "Reading the keyed
statement" below states both precisely.

The bound, with `N = pinnedBatchQueries q S`, `N_T = fixedRootQueries`,
`SQ = S · shardQueriesPinnedSponge`, `c = S + 11`, `M₀ = Q + 2 N_T + N`:

    5 · M₀ / 2^128 + SQ / 2^128 + 3 (c M₀ + SQ + N_T)^2 / 2^257
      + (M₀ (M₀ − 1) + M₀) / 2^256 + (c M₀)(c M₀ + 1) / 2^257.

No condition on `Q` is needed. The `N_T` queries are counted twice (key
generation, and the recomputation of the root by the verifier computation of
the hybrid); both are constants of the key.

**The key condition, to be quoted with the bound.** The theorem is about the
key *generated inside the experiment* from the fixed traces `T`: its root is
the answer of the oracle queries of key generation. It applies to an imported
key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`, which a
consumer establishes by running `FixedKeygen.fixedRoot sys T` (keyed BLAKE3,
`CertiFriP3/FixedKeygen.lean`) and comparing the result with the commitment of
the key (`FixedKeygenEq.fixedRoot_eq`,
`FixedKeygenEq.keyedExperiment_root_eq_fixedRoot`). `Key.pinned_cases`
(`P3/PinnedKeyCoverage.lean`) does not establish this: it classifies the shape
of an imported key (one root, or no fixed trace), not where its root came from.
A root fixed in advance is the answer of no oracle query except with
probability `≤ Q / 2^256`, and for such a key the theorem would say nothing
about the fixed columns.

`verifyBytesPinned_soundness_v6_569_imported_plain_base`
(`P3/VerifyBytesPinnedBaseImported.lean`) states the chain from the key bytes,
with only runnable hypotheses: `decodeKey vkBytes = some k`, `k.wireOk`,
`k.check`, `k.toPinnedSystem = some sys`, `fixedTraceOk sys T`,
`k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]`, and the key and
profile checks on `sys`. It concludes (1) `keyWith k (fixedRoot sys T) = k`
and `(keygenBytes k sys T).run keyedDigest = encodeKey k`: key generation from
`T` against keyed BLAKE3 produces `k`; (2) on every run of the experiment whose
final log agrees with keyed BLAKE3, the key the adversary received is `k`;
(3) `verifyBytesPinnedOf G vkBytes = verifyBytesPinnedOf G (encodeKey k)` for
every oracle `G`: the verifier reads the imported bytes as the generated key;
(4) the bound above for the base-field statement `BatchStatementHoldsPlainBase`
(see "Base-field traces"). There is no stronger literal statement: in the
random-oracle model the hash is the random oracle, so "the adversary receives
the real key" can only mean that the adversary receives the key the generation
algorithm computes from `T` with the oracle, which is `k` exactly when the
oracle is instantiated with keyed BLAKE3 (1, 2); the probability is over the
oracle, as for every random-oracle statement.

Hypotheses: `k₀.wireOk`, `(keyWith k₀ default).check`,
`(keyWith k₀ default).toPinnedSystem = some sys` (runnable key checks on the
template, the same for every root); `fixedTraceOk sys T`; `System.admissible`,
`Admissible.pinningOk Goldilocks.order 3 5 P.bounds`, `Admissible.mainWidthOk`,
`balanceKeyOk Goldilocks.order P.bounds` (key/profile checks);
`P.statementChecks`, `P.multiArity = false`, `logBlowup = 2`, `128 ≤ numQueries`,
`queryPowBits = 20`, `commitPowBits ≤ 64` (profile); `∀ vk, (adv vk).QueryBound Q`
(the model's query bound). Size bounds, row budgets, FRI parameters, shapes and
the statement checks are enforced by the verifier.

### Security level

Bits are `−log₂` of the whole bound of the keyed statement, term by term

    t₁ = (5 M₀ + SQ) / 2^128              t₂ = 3 (c M₀ + SQ + N_T)^2 / 2^257
    t₃ = (M₀ (M₀ − 1) + M₀) / 2^256       t₄ = c M₀ (c M₀ + 1) / 2^257

with the query counts of the verifier and of key generation, at blowup 4,
`q` FRI queries, `S` the shard bound and a tallest fixed trace of `2^n` rows:

    N   = pinnedBatchQueries q S = 2304 + S (50721 + 6985 q)      (verifier)
    N_T = fixedRootQueries = 2^(n+4) − 3                         (key generation:
          nodeFromQueries (n + 2), nodeFromQueries h = 2^(h+2) − 3)
    SQ  = S · shardQueriesPinnedSponge = S (S + 75 + 6984 q)      (twoAdicity 32)
    M₀  = Q + 2 N_T + N,   c = S + 11.
## Straight-line extraction

`BatchStatementHolds` says that *some* tuple family witnesses the statement.
In the random-oracle model a witness always exists in a log with a collision,
so a consumer whose top-level statement is "the prover hashed a collision, or
the claim holds" needs a family that is a function of what the prover
committed to. `Exec/Stark/ExtractPinned.lean` defines one and proves knowledge
soundness at the soundness bound.

**The extractor** `extractPinnedFixed s₀ M sys T θ multiArity l a` reads the
final field-level log `l` of `batchExperimentPinnedFixed` (the adversary's
queries, key generation and verification) and the attempt `a = (d, proof)`
(the key's digest and the pinned batch proof, both read by the verifier). It
does not rewind and reads no answer outside `l`:

1. challenges `z₀`, `β`, `γ`: those of the run of the verifier against an
   oracle that agrees with `l` and accepts `a` (`extractChalsFixed`);
2. words: the committed rows of `l` under the key's commitment, the headers'
   main-trace commitments and the proofs' lookup and quotient commitments;
3. per pair (shard, active circuit), a member of the Johnson ball
   (`≤ L` tuples) whose `pre ++ main` coordinates take the pinned values at
   `z₀` and whose columns satisfy the circuit's constraints at `β`, `γ` and
   the proof's accumulators (`pinnedSelect`). Both filters are checks against
   public data.

The pinned members of a stage-1 ball are unique outside `PinFailBatch`, which
the bad event already contains; so the `pre` and `main` coordinates are
determined by the log, and only the lookup accumulator columns are chosen
among candidates. Every choice of one candidate per pair has balanced
messages (`balanced_of_pinnedCand`), which is what makes a per-pair choice
sound.

**Theorems.** `knowledge_pinnedFixed_sq`: Pr[accept within the bounds with
`statementOk` ∧ ¬ `StatementWitness` of the extracted family] ≤ the bound of
`soundness_pinnedFixed_sq`. `knowledge_pinnedFixed_unique_sq` adds that the
extracted stage-1 tuples are the only pinned members of their balls
(`StageOneUnique`). Instances at `v6` over `GoldilocksExt3`:
`knowledge_pinnedFixed_v6_569_sq`, `knowledge_pinnedFixed_v6_569_unique_sq`
(`P3/GoldilocksExt3PinnedExtract.lean`), with the hypotheses of
`soundness_pinnedFixed_v6_569_checked_sq` (all `Bool` key/profile checks, the
fixed-trace shape check and the query bounds). `StatementWitness w` is the
body of `BatchStatementHolds` for `w` (`batchStatementHolds_iff`), so the
knowledge event contains the soundness event.

**Byte level.** `P3/VerifyBytesPinnedExtract.lean` defines `extractBytes`,
which reads the final byte-level log (its Merkle entries as field-level Merkle
entries, `merkleLogOf`; `z₀`, `β`, `γ` from the log-strict challenger,
`byteChals`, a function of the log and the proof computable from them), the
digest of the generated key and the proof bytes.
`verifyBytesPinned_knowledge_v6_569_keyed_checked`
(`P3/VerifyBytesPinnedExtractKeyed.lean`): with exactly the hypotheses of
`verifyBytesPinned_soundness_v6_569_keyed_checked`, Pr[`verifyBytesPinnedOf`
accepts ∧ ¬ `StatementWitness` of `extractBytes`] is at most the bound of that
theorem; `_unique` adds that the extracted stage-1 tuples are the only pinned
members of their stage-1 balls under the byte-level log. The proof:

1. a transcript hybrid whose field-level adversary also returns the byte-level
   log, for events that read it (`prob_byteExperiment_le_hybridLoss_log`), in
   reached simulator states with no bad entry in either log, with every query of
   the field-level log having a coordinate in the coordinate log
   (`Outcome.of_merge_keys`);
2. the byte-level challenges are those of every field-level oracle that agrees
   with the log (`byteChals_eq_pinnedChalsOf`, from the walk,
   `pinned_walk_chals`);
3. every commitment an accepted batch opens is a hash output
   (`commitOutputs_of_verifyBatchPinned`); against the oracle that answers
   everything outside the log with another digest, it is therefore the answer
   of a byte-level Merkle entry, so a digest of the field-level log of the
   simulated adversary; the committed rows of the byte-level Merkle entries are
   those of that log (`spongeCommittedRow_merkleLogOf`), and, without a joint
   hit in the final field-level log, those of the final log under these digests
   (`spongeCommittedRow_append_of_present`);
4. so the candidates of every pair agree on both sides, and every candidate
   family is a witness when the final field-level log is `GoodValid`
   (`knowledge_pinnedFixed_v6_569_all_sq`, at the soundness bound).

**Not provided.** Efficiency: the extractor is a choice function (committed
rows, challenges, ball members). An efficient extractor would replay the
verifier against the log, rebuild the committed words from its Merkle entries,
list-decode with a Guruswami–Sudan decoder and filter; neither the algorithm
nor its agreement with the definition is proved. The quotient columns are not
extracted (they are not part of the statement). The main trace is recovered as
the values of the extracted `main` polynomials on the `2 ^ k` rows; there is no
witness beyond the committed columns.

### Variable arity (Endpoint 1)

The same extractors, with `multiArity = true`, at the two `EP1` presets (`θ`,
`L` as in the table of the next section), at the soundness bound and with the
hypotheses of the corresponding soundness theorems:

| Level | Theorems | File |
|---|---|---|
| field | `knowledge_pinnedFixed_{compact400KBBalanced,ultraCompact400KBZk}_{unique_sq,sq,all_sq}` | `P3/GoldilocksExt3PinnedExtractMulti.lean` |
| byte | `verifyBytesPinned_knowledge_{ep1Balanced,ep1UltraZk}_keyed_checked{_unique,}` | `P3/VerifyBytesPinnedExtractMulti.lean` |

The field-level theorems instantiate the generic ones (`ExtractPinned`,
`ExtractPinnedAll` are generic in `multiArity`). The byte-level extractor is
`extractBytes` unchanged: the challenges `byteChals` are read off the log by
the log-strict challenger and do not depend on the arity. What is specific to
variable arity:

1. challenge agreement along the variable-arity walk
   (`PinnedWalkMultiChals.pinned_walkM_chals`, `pinnedGrammarFamM_walk_chals`,
   `byteChals_eq_pinnedChalsOfM`): rounds `0`–`2` are those of the binary
   verifier, but the grammar must schedule the whole chain `shardChainM`;
2. the variable-arity opening proof runs the same input checks, so every
   commitment it opens is a hash output (`CommitOutputsMulti`,
   `commitOutputs_of_verifyBatchPinned_any`, for either arity);
3. the deterministic core is stated once for any grammar and either arity,
   given challenge agreement (`extractedValidBytesM_of_goodValid_of_chals`);
   the assembly is `verifyBytesPinnedMulti_knowledge_keyed_of_ideal`, from the
   field-level `GoodValid` bound, with the simulator of `pinnedGrammarFamM`.

`Profile.verifyBytesPinned` rejects hiding profiles (`P.zk = true`), so the
`ultraCompact400KBZk` theorems are about the ordinary (non-hiding) proof shape
with the FRI parameters of that preset; for a hiding profile the event is
empty. Axiom pins: `Audit128/ExtractMulti128.lean`.

**Balance in the field.** `balanceKeyOk` and `statementOk` fail on keys with
one lookup tag at several arities. `Exec/Stark/ExtractPinnedField.lean`
restates knowledge soundness with the witness predicate `FieldWitness` (lookup
balance in the field, `Exec/Stark/StatementField.lean`) in place of
`StatementWitness`, without either check and at the same bound:
`knowledge_pinnedFixedField_{all_sq,unique_sq,sq}` (generic in the arity,
`GoodValidField`, `ExtractedValidField`). The extractor is unchanged; every
candidate family is a field witness because its lookup messages are balanced
in the field (`balanced_of_pinnedCand`) and its senders have the integer lift
of `senderBound_of_not_circCFail`. Instances at the `EP1` presets:
`P3/GoldilocksExt3PinnedExtractMultiField.lean` (field level) and
`P3/VerifyBytesPinnedExtractMultiField.lean`
(`verifyBytesPinned_knowledgeField_{ep1Balanced,ep1UltraZk}_keyed_checked{_unique,}`,
byte level, `ExtractedValidBytesField`).

The binary pinned verifier at `v6` has the same field-balance forms, at the
bound of `verifyBytesPinned_soundness_v6_569_keyed_checked_field`:
`knowledge_pinnedFixedField_v6_569_{all_sq,unique_sq,sq}` and
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked{_unique,}`
(`P3/VerifyBytesPinnedExtractBinField.lean`).

**Keys without fixed traces.** By `PinnedKeyCoverage.Key.pinned_cases`, every
pinned key either commits to fixed traces by one root (covered above) or has
no preprocessed index. For the latter the key is a constant of the experiment
and the extractor is `extractBytesKey k sys θ l proofBytes`: the byte-level
log's committed rows and the challenges of the log-strict challenger from the
key's initial state (`byteChalsKey`), then `pinnedSelect`.
`Exec/Stark/ExtractPinnedNoFixed.lean` gives the field-level statement
(`knowledge_pinnedFieldNF_all_sq`, `GoodValidFieldNF`, experiment
`batchExperimentPinnedSponge`); `P3/VerifyBytesPinnedExtractNoFixed.lean` the
byte-level theorems
`verifyBytesPinned_knowledgeField_{v6_569,ep1Balanced,ep1UltraZk}_noFixed{_unique,,_plain}`,
at the bound of `verifyBytesPinned_soundness_v6_569_noFixed_field` (and its
variable-arity counterpart). The `_plain` forms, for keys passing
`Admissible.constraintsPlainOk`, conclude `FieldWitnessPlain` of the stage-1
projections of the extracted family (`FieldWitness.plain`): the extracted
main traces satisfy every constraint of their circuit on every row. Axiom pins:
`Audit128/ExtractKeys128.lean`.

## The keyed pinned statement with variable arity (Endpoint 1)

Worked rows at `q = 128`. These are evaluations of the polynomial above at one
`Q` each (exact rational arithmetic, not machine-checked): the bits are rounded
down and the exponents of `t₂` up, so each figure errs on the side of the larger
bound; the sizes `N`, `N_T`, `SQ`, `M₀` are rounded to two decimals.

| `S` | fixed rows `2^n` | `Q` | `N` | `N_T` | `SQ` | `M₀` | `t₂` | bits | `128 − log₂(5 Q)` |
|---|---|---|---|---|---|---|---|---|---|
| `1` | `2^20` | `2^20` | `2^19.85` | `2^24.00` | `2^19.77` | `2^25.08` | `2^-197.9` | 100.5 | 105.6 |
| `2^16` | `2^24` | `2^40` | `2^35.85` | `2^28.00` | `2^35.87` | `2^40.08` | `2^-143.2` | 85.5 | 85.6 |
| `2^16` | `2^24` | `2^80` | `2^35.85` | `2^28.00` | `2^35.87` | `2^80.00` | `2^-63.4` | 45.6 | 45.6 |
| `2^24` | `2^24` | `2^80` | `2^43.85` | `2^28.00` | `2^48.07` | `2^80.00` | `2^-47.4` | 45.1 | 45.6 |
| `2^32` | `2^24` | `2^60` | `2^51.85` | `2^28.00` | `2^64.00` | `2^60.01` | `2^-71.4` | 63.5 | 65.6 |

The verifier and key-generation counts matter only when `Q` is small against
them (first row: `N_T = 2^24` against `Q = 2^20` costs 5 bits). `SQ` grows as
`S^2` and enters the leading term once `S^2` approaches `5 Q` (last row).

When the collision terms stop being negligible: `t₂ / t₁ ≈ (3/5) c² M₀ / 2^129`
(for `SQ, N_T ≪ c M₀`). They stay below `2^-10` of the leading term while
`c² M₀ ≤ 2^119.7`, and equal it at `c² M₀ ≈ 2^129.7`; these two thresholds are
`Q ≈ 2^87.7` and `Q ≈ 2^97.7` for `S = 2^16`, `Q ≈ 2^71.7` and `Q ≈ 2^81.7` for
`S = 2^24`, `Q ≈ 2^55.7` and `Q ≈ 2^65.7` for `S = 2^32` (where `SQ ≈ S^2 = 2^64`
also enters `t₁`, which moves both a little later). Between them the bits fall below
`128 − log₂(5 Q)` by up to one bit (fourth row: half a bit); past the second the
bound is at least `2 t₁`. For `S ≤ 2^16` and `Q ≤ 2^80` the collision terms are
below `2^-17 t₁`.

`verifyBytesPinned_soundness_v6_569_final`, before the squeeze charging, had
the leading term `(S + 11)(Q + N)/2^128`: `log₂ S` bits fewer for large `S`
(31.9 bits at `S = 2^16`, `Q = 2^80`, rounded down).

**Bits for every adversary at once.** The rows above are the bound at one
`Q`. `128 − log₂ 5 ≈ 125.7` is the leading term alone; it is *not* a statement
for every `Q`. Read as "`ε ≤ M₀ / 2^λ` for every adversary" (`M₀` the
byte-level queries of key generation, adversary and verifier), the bound gives
only `λ = −log₂ sup_{M₀} min(1, ε)/M₀`. The collision terms
`t₂ + t₄ ≈ 4 c² M₀² / 2^257` bring `ε` to `1` at `M₀ ≈ 2^127.5 / c`, so
`λ ≈ 127.5 − log₂ c`. Equivalently, `ε ≤ (6 M₀ + SQ)/2^128` holds only while
`M₀ ≤ 2^k`. Both figures are theorems about the bound `TightBound.cBoundE`
(`P3/TightBoundBits.lean`; at `ε₁ = 1/2^128` it is the bound above,
`TightBound.cBound_eq`), for every shard bound up to `S`, under
`2 N_T + N ≤ 2^48` and `SQ ≤ r (2 N_T + N)` with `r = 2` (`λ`, `S ≤ 2^16`) or
`r = 40` (otherwise). These hold at `q = 128` (`SQ ≤ 1.02 (2 N_T + N)` for
`S ≤ 2^16`, `≤ 18.71 (2 N_T + N)` at `S = 2^24`), and at the EP1 presets
(`≤ 1.04` and `≤ 39.5`). The `λ` theorems hold for every per-round error
`ε₁ ≤ 1/2^128`, so for the knowledge bounds as well:

| `S` | `λ` for every `Q` | theorem | `k` | theorem |
|---|---|---|---|---|
| `1` | 123.7 | `cBound_bits_123_7` | 119.8 | `cBound_le_six_of_le_119_8` |
| `2^10` | 117.4 | `cBound_bits_117_4` | 106.9 | `cBound_le_six_of_le_106_9` |
| `2^16` | 111.4 | `cBound_bits_111_4` | 94.9 | `cBound_le_six_of_le_94_9` |
| `2^24` | 103.4 | `cBound_bits_103_4` | 78.9 | `cBound_le_six_of_le_78_9` |

At `q = 128` and `N_T = 2^28 − 3` or `0`, numerical estimates give
`λ ≈ 123.70, 117.48, 111.4997, 103.49999` and
`k ≈ 119.83, 106.97, 94.9995, 78.99999`. Near `M₀ ≈ 2^λ`, the quadratic
terms leave no room for the next decimal.

#### Where `c = S + 11` comes from, and what removes it

The transcript simulator spends at most `maxDigests + 10` coordinate queries
on one byte-level query (`TranscriptSim.queryBound_simStep`). The
field-level sponge absorbs a message one digest per query (`splitToSponge`
splits it at digests), and the first round of a batch, `batchFirstMessage`,
carries one commitment per shard. So the pinned grammars have
`maxDigests = S + 1`. Every later round of the transcript has at most one
digest. The field-level challenge coordinates and numbers cost at most nine
per byte-level query whatever `S` is. So `c` is the absorb chain of the first
round.

Under the hypothesis `adv.QueryBound Q` alone, this cost cannot be amortised.
An adversary can make every one of its `Q` queries a first-round hash with
`S + 1` fresh commitments. The simulator must then ask `(S + 1) Q` fresh
absorb steps, because the byte answer must be built from the squeeze
answer at the end of the chain. Their next states are uniform digests, and the
field-level collision events (`SpongeBad` of the hybrid and the `JointHit`
term of the ideal side) must cover them. An absorb-state collision would make
the state function of the ideal verifier ambiguous. So any proof through this
field-level model pays `≈ (S Q)² / 2^256`. Charging only squeeze queries (as
for the round error) does not apply to collisions. The transcript cannot be
split per shard without changing the verifier's hashing.

What does remove `S` is counting the adversary's work by what it hashes. A
digest occupies 32 bytes, so a transcript hash of `b` bytes carries at most
`b / 32` digests, and costs the simulator at most
`transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries
(`TranscriptSim.queryBound_simStep_load`; `transcriptLoad` is the number of
32-byte words of a transcript hash, capped at `S + 1`, and zero for other
queries). A weighted query count `QueryCost` (`Theory/Oracle/QueryCost.lean`)
carries this through the simulation (`queryBound_simulate_of_cost`), the
hybrid (`ByteLinkHybrid.prob_byteExperiment_le_of_simulator_cost`,
`prob_byteExperiment_le_hybridLossCost`) and the pinned experiment
(`ByteLinkPinned.prob_byteExperiment_pinned_le_cost`). The `_tight`
theorems (`P3/VerifyBytesPinnedTight.lean`, `P3/VerifyBytesPinnedKeyedTight.lean`)
keep every hypothesis of the theorems they extend. They take one more
parameter, `W`, with `∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (S + 1)) W`
(the adversary's transcript hashes carry at most `W` words in all), and
conclude `ε ≤ tightBound S N_T N SQ Q W`:

    (5 M₀ + SQ) / 2^128 + 3 (M + SQ + N_T)^2 / 2^257
      + (M₀ (M₀ − 1) + M₀) / 2^256 + M (M + 1) / 2^257,
    M = (2 N_T + N)(S + 10) + W + 9 Q.

`S` is left only in the constant `(2 N_T + N)(S + 10)` of key generation and
the verifier (and in `SQ`). Every adversary has `W ≤ (S + 1) Q`
(`TightBound.queryCost_transcriptLoad`). At that load `M = (S + 10) M₀`, and
`tightBound` is at most the earlier bound (`TightBound.tightBound_le_c`), so
the `_tight` theorems imply the earlier ones. For consumers,
`TightBound.tightBound_le_of_le_pow121` gives:
if `x = M + SQ + N_T ≤ 2^121`, then `ε ≤ (5 M₀ + SQ + x / 32) / 2^128`.

With the work `T = M₀ + W` (byte-level queries plus 32-byte words hashed in
transcript hashes, about twice the BLAKE3 compressions they cost), the bound
satisfies `min(1, ε) ≤ T / 2^λ` for every adversary (every `Q` and `W`), and
`ε ≤ (6 T + SQ)/2^128` for `T ≤ 2^k`. Both are theorems
(`P3/TightBoundBits.lean`), for every shard bound up to `S`, under
`2 N_T + N ≤ 2^48` and a bound `SQ ≤ r (2 N_T + N)`:

| `S` | `λ` for every adversary, in `T` | theorem (`r`) | `k` | theorem (`r`) |
|---|---|---|---|---|
| `1`, `2^10`, `2^16` | 124.0 | `TightBound.tightBound_bits_124` (`2`) | 120.6 | `TightBound.tightBound_le_six_of_le_120_6` (`40`) |
| `2^24`, binary (`q ≥ 128`) | 123.4 | `TightBound.tightBound_bits_123_4` (`75/4`) | 120.6 | as above |
| `2^24`, EP1 (`q = 58`, `55`) | 122.5 | `TightBound.tightBound_bits_122_5` (`40`) | 120.6 | as above |

`SQ / (2 N_T + N)` is at most `1.04` for `S ≤ 2^16` (binary and EP1), `18.71`
at `S = 2^24` for the binary verifier and `39.5` for EP1. For `S ≤ 2^16`,
`W = 0` and `Q` near the threshold where the bound reaches one, set
`x = T / 2^128`. The leading terms are `5 x + 163 x²`. The coefficient
`163 = (3 · 9² + 2 + 9²)/2` comes from the nine field-level queries per
byte-level query. At smaller work the `SQ` contribution also matters.
At `q = 128` and `N_T = 2^28 − 3` or `0`, the threshold is approximately
`Q = 2^124.04`. For example, at `Q = 2^124`, `W = 0` and `S = 1`, the
polynomial is about `0.949`, above `T / 2^124.1 ≈ 0.933`. At `S = 2^24`
the smallest work `T = 2 N_T + N` sets the quoted levels through the
leading term `(5 + SQ / (2 N_T + N)) / 2^128`. The estimates are 123.43
bits for binary and 122.58 and 122.52 for Balanced and UltraZk. The
linear-regime threshold corresponds approximately to `163 x = 1`, or `k ≈ 120.65`.
With the query count alone (`W = (S + 1) Q`), the first table still applies.

The generic lemmas for the other byte-level links (8-ary, unpinned,
extractor) are `OracleComp.QueryCost` with `queryBound_simulate_of_cost` and
`queryBound_memo_of_cost`; `ByteLinkHybrid.queryCost_byteExperiment`,
`TranscriptSimulator.queryBound_adversary_of_cost` (in place of
`queryBound_adversary`), `prob_byteExperiment_le_of_simulator_cost` and
`prob_byteExperiment_le_hybridLossCost` (in place of
`prob_byteExperiment_le_hybridLoss`); and
`TranscriptSim.queryBound_simStep_load` with a proof of `ParsesBytes` for the
grammar.

#### The tight bound for the other byte-level theorems

The same argument gives `_tight` forms of the unpinned one-shard, pinned
variable-arity and knowledge (extractor) theorems. The extractor theorems
go through the hybrid that keeps the adversary's log;
`ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost_log`
(`P3/ByteLinkHybridLogCost.lean`) is its weighted form, with
`TranscriptSimulator.queryBound_adversaryLog_of_cost`. The grammars are
covered as follows:

- the unpinned grammars and families (`unpinnedGrammar`, `unpinnedGrammarM`,
  `unpinnedGrammarFam`) in `P3/ByteLinkUnpinnedCost.lean`;
- the pinned variable-arity grammars in `P3/ByteLinkPinnedMultiCost.lean`.

Each of these has `maxDigests = S + 1`, so a byte-level query costs at most
`transcriptLoad .v6Batch (S + 1) x + 9`.

Every `_tight` theorem keeps the hypotheses of the theorem it extends. It adds
the load `W` and concludes `tightBound S N_T N SQ Q W`. For unpinned
knowledge, the per-round error `ε₁ = (3/4)/2^128 + 1/2^150` takes the place
of `1/2^128` (as in the theorems it extends), and the bound is
`TightBound.tightBoundE ε₁ S N_T N SQ Q W`
(`P3/UnpinnedTightBound.lean`). For the unpinned one-shard theorems `S = 1`,
and `N_T = 0` without fixed traces. At `W = (S + 1) Q`, each bound is at most
the earlier bound (`tightBound_le_c`, `tightBoundE_le_c`, and
`tightBound_one_le`, `tightBound_noFixed_le`, `tightBoundE_one_le`,
`tightBoundE_noFixed_le` for `S = 1`, `tightBound_noFixed_le_c` for keys
without fixed traces). The `_of_tight` corollaries of the pinned knowledge and
variable-arity theorems restate this as the earlier theorem.

The unpinned one-shard theorems state the load with the shard bound `1`:
`∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W`. Their generic forms
(`…_of_ideal_tight`) take `P.bounds.shards = 1`, which the named presets
already assume. The pinned variable-arity knowledge theorems, field level
included, are stated at `tightBound`, with the per-round error `1/2^128`.

The theorem families:

| family | soundness `_tight` | knowledge `_tight` |
|---|---|---|
| unpinned one-shard, binary (v6) | `P3/VerifyBytesUnpinnedTight.lean` | `P3/VerifyBytesUnpinnedExtractTight.lean`, `P3/VerifyBytesUnpinnedExtractPlainTight.lean` |
| unpinned one-shard, EP1 (Balanced, UltraZk, Fast) | `P3/VerifyBytesUnpinnedMultiTight.lean` | as above |
| pinned binary | `P3/VerifyBytesPinnedTight.lean`, `P3/VerifyBytesPinnedKeyedTight.lean` | `P3/VerifyBytesPinnedExtractTight.lean` |
| pinned EP1 | `P3/VerifyBytesPinnedMultiTight.lean` | `P3/VerifyBytesPinnedExtractMultiTight.lean` |

Bits, in the format of the table above (`T = M₀ + W`;
`min(1, ε) ≤ T / 2^λ` for every adversary, and `ε ≤ (6 T + SQ) ε₁` for
`T ≤ 2^k`). Here `ε₁` is `(3/4)/2^128 + 1/2^150` for unpinned knowledge and
`1/2^128` otherwise. Every figure is the conclusion of a theorem of
`P3/TightBoundBits.lean` (namespace `TightBound`), whose hypotheses
(`S`, `2 N_T + N ≤ 2^48`, `SQ ≤ r (2 N_T + N)`) hold at `q = 128` for the binary
verifiers and at the EP1 presets:

| family | `S` | `N_T` | soundness `λ` | soundness `k` | knowledge `λ` | knowledge `k` |
|---|---|---|---|---|---|---|
| unpinned one-shard (binary and EP1), keyed | `1` | `2^28` | 124.0 | 120.6 | 124.1 | 120.2 |
| unpinned one-shard (binary and EP1), no fixed traces | `1` | `0` | 124.0 | 120.6 | 124.1 | 120.2 |
| pinned binary and EP1 | `1` | `2^28` | 124.0 | 120.6 | 124.0 | 120.6 |
| pinned binary and EP1 | `2^10` | `2^28` | 124.0 | 120.6 | 124.0 | 120.6 |
| pinned binary and EP1 | `2^16` | `2^28` | 124.0 | 120.6 | 124.0 | 120.6 |
| pinned binary | `2^24` | `2^28` | 123.4 | 120.6 | 123.4 | 120.6 |
| pinned EP1 | `2^24` | `2^28` | 122.5 | 120.6 | 122.5 | 120.6 |

The theorems: `124.0` is `tightBound_bits_124`, `123.4` is
`tightBound_bits_123_4`, `122.5` is `tightBound_bits_122_5`, `124.1` is
`tightBoundE_bits_124_1`; `k = 120.6` is `tightBound_le_six_of_le_120_6`, and
`k = 120.2` is `tightBoundE_le_six_of_le_120_2`. The `N_T` column does not
enter them (`N_T` is bounded only through `2 N_T + N ≤ 2^48`).

The earlier bounds, at `c · M₀`, are `λ = 123.7` for the unpinned one-shard
theorems (`c = 12`, soundness and knowledge, `cBound_bits_123_7`), and the
`S` column of the earlier table for the pinned ones. At `S ≤ 2^16` the arity
changes only `N` and `SQ`, which do not move `λ` or `k`; at `S = 2^24` the EP1
presets have fewer queries `q`, so `N` is about half and `SQ / N` twice that of
the binary verifier, and `λ`, set by `SQ` there, is `0.9` bit lower. Pinned
knowledge has the soundness bound. Unpinned knowledge has a smaller leading
term, which raises `λ` slightly at `S = 1`, where `λ` is set by the collision
terms (approximately `124.11` against `124.04`). `k` is lower for it because the
target `(6 T + SQ) ε₁` is approximately `3/4` as large (`k ≈ 120.24`).

Every bound above is about the key generated from `T` in the experiment; it is
quoted for an imported key only with the key condition of the previous section.

#### Base-field statements at the tight bound

The base-field statements (`…_base`: tables over Goldilocks, see
[Base-field traces](#base-field-traces)) and the tight bound compose in every
family. A bound on `accept ∧ ¬Weak` does not bound `accept ∧ ¬Base`, because
`Base` implies `Weak`; so the soundness forms run the tight hybrid with the
ideal base-field theorem, through reductions that take the good event as a
parameter (`verifyBytesPinnedMulti_keyed_of_ideal_stmt_tight`,
`verifyBytesUnpinned_keyed_of_ideal_tight`,
`verifyBytesUnpinnedMulti_keyed_good_of_ideal_tight`,
`verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal_tight`), and the other
base forms follow from the field form. For keys without fixed traces the
one-shard violation event already contains `accept ∧ ¬FieldBase`
(`violates_of_not_oneShardStatementHoldsFieldBase`). The extractor forms, and
the pinned variable-arity soundness forms without fixed traces, follow from the
`_tight` knowledge theorems: acceptance and validity of the extracted family
imply its base-field validity, so `accept ∧ ¬BaseValid` is contained in
`accept ∧ ¬Valid`.

Every `…_base_tight` theorem has the hypotheses and the event of its `…_base`
theorem, the load hypothesis of the family, and the bound of the family's
`_tight` theorems, so the bits are those of the table above:

| family | files | bound | soundness `λ` / `k` | knowledge `λ` / `k` |
|---|---|---|---|---|
| pinned binary, keyed and imported | `P3/VerifyBytesPinnedKeyedTight.lean`, `P3/VerifyBytesPinnedExtractBaseTight.lean` | `tightBound S N_T N SQ Q W` | as pinned | as pinned |
| pinned binary, no fixed traces | `P3/VerifyBytesPinnedTight.lean`, `P3/VerifyBytesPinnedExtractNoFixedBaseTight.lean` | `tightBound S 0 N SQ Q W` | as pinned | as pinned |
| pinned EP1 (Balanced, UltraZk), keyed and imported | `P3/VerifyBytesPinnedMultiBaseTight.lean`, `P3/VerifyBytesPinnedExtractMultiBaseTight.lean` | `tightBound S N_T N SQ Q W` | as pinned | as pinned |
| pinned EP1, no fixed traces | `P3/VerifyBytesPinnedExtractNoFixedBaseTight.lean` | `tightBound S 0 N SQ Q W` | as pinned | as pinned |
| unpinned one-shard, binary, keyed, no fixed traces and imported | `P3/VerifyBytesUnpinnedBaseTight.lean`, `P3/VerifyBytesUnpinnedExtractBaseTight.lean` | `tightBound 1 N_T N SQ Q W` (`N_T = 0` without fixed traces) | 124.0 / 120.6 | 124.1 / 120.2 (`tightBoundE ε₁`) |
| unpinned one-shard, EP1 (Balanced, UltraZk, Fast) | `P3/VerifyBytesUnpinnedMultiBaseTight.lean`, `P3/VerifyBytesUnpinnedExtractBaseTight.lean` | as above | 124.0 / 120.6 | 124.1 / 120.2 (`tightBoundE ε₁`) |
| compact single proof, EP1 (Balanced, UltraZk, Fast), keyed, no fixed traces and imported | `P3/VerifyBytesCompactSingleBaseTight.lean` (load `transcriptLoad .v6Single 2`) | `tightBound 1 N_T N SQ Q W` (`N_T = 0` without fixed traces) | 124.0 / 120.6 | — |
| compact one-shard batch, EP1 (Balanced, UltraZk, Fast), keyed and no fixed traces | `P3/VerifyCompactBytesBaseTight.lean` | as unpinned one-shard | 124.0 / 120.6 | — |
| imported keys, balance in the field: unpinned one-shard (binary and EP1), pinned EP1 (Balanced, UltraZk) | `P3/VerifyBytesImportedFieldBaseTight.lean` | as the keyed theorem of the family | as the family | — |

"As pinned" is the row of the table above for the shard bound `S`: `λ = 124.0`
and `k = 120.6` up to `S = 2^16`; at `S = 2^24`, `k = 120.6` and `λ = 123.4`
(binary) or `122.5` (EP1). Every theorem is pinned and locked in
`Audit128/BaseTight.lean`; the bits are the theorems of
`P3/TightBoundBits.lean`, locked in `Audit128/BoundCorollaries.lean`.

## Completeness

The converse of the keyed pinned statement: every honest proof of a true
statement is accepted, except on explicit failure events. The prover is a
mathematical (noncomputable) function; no prover program is certified.

**Scope.** The theorems cover:

* the non-hiding verifiers on the bincode batch encoding: `Profile.verifyBytesPinnedOf` and
  `Profile.verifyBytesOf` with `P.zk = false`, on `encodeBatchPinned` / `encodeBatch`; the
  one-shard forms hold at every profile of one shard (`P.bounds.shards = 1`) with the profile's
  own message bound, the class of profiles of the one-shard soundness theorems
  (`P3/CompleteFinalOneShard.lean`);
* the compact verifier read as a batch of one shard, `Profile.verifyCompactBytesOf`, on the
  compact encoding (`encodeCompactV6`) of the honest shard proof, for batches without messages
  (`P3/CompleteCompact.lean`);
* the single-transcript compact verifier, `Profile.verifyCompactSingleBytesOf` (the protocol of
  the proofs Ix ships), on the compact encoding of the honest single proof
  (`P3/CompleteSingleFinal.lean`).

The hiding bincode single proof has a conditional completeness bound, described
[below](#what-is-not-covered). The transparent completion theorem
`verifyBytes_complete_final_ep1UltraZk` uses the `ultraCompact400KBZk` FRI
parameters with a non-hiding profile. These probabilities concern Lean's modeled honest
provers. Equivalence to the bytes produced by the Rust prover remains open.

**A satisfying witness.** `Audit128/CompleteWitness.lean` (in the `CertiFriProofsFixtures`
library) proves every hypothesis of `verifyBytesPinned_complete_final` at once for one
non-degenerate instance at `FriParams.v6Binary`: one pinned circuit with a fixed table `(5, 7)`,
a main column `x = (7, 5)`, the zero `x − t_next` and a lookup of `x` into the table. It proves
`ZerosHold` and `Balanced` and the key and witness checks, with the commitment hypothesis
discharged for every Merkle oracle `GM` by generating the key under `GM`, and applies the final
theorem to them for every number `1 ≤ W ≤ p` of candidates per search (`CompleteWitness.complete_of`).
With `W = 2 ^ 30` candidates at `queryPowBits = 20`, `CompleteWitness.complete_budget` evaluates
every term of the bound on the instance and concludes that the honest run fails with probability
at most `2 ^ −128`, for every `GM`: the search fails with probability at most `2 ^ −1024`
(`powFail_two_pow_le`, `P3/PowFailBound.lean`: `powFail (2 ^ (b + k)) b ≤ 2 ^ −(2 ^ k)`), the ideal
term is at most `1000 / 2 ^ 189`, the rejection terms at most `3015 / 2 ^ 200` and the collision
term at most `2 ^ 80 / 2 ^ 256`. The counts are evaluated by kernel reduction
(`decide +kernel`). The instance's profile is `v6PinnedProfile`, not the profile Ix uses.

### What completeness is about

Completeness here is a statement about the **Lean model of the honest prover**
(`Exec/Stark/HonestProver.lean`, `HonestProverUnpinned.lean`,
`Exec/Stark/PcsHonest.lean`, encoded by `CertiFriP3/WireBatch.lean`, round trip in `P3/BatchRoundTrip.lean`): the bytes
that model produces for a key and a satisfying witness are accepted by the Lean
byte-level verifier (`Profile.verifyBytesPinnedOf`, `Profile.verifyBytesOf`). It
is not a statement about multi-stark's Rust prover, which is not modelled.

The end-to-end form is `P3/CompleteEnd.lean`. For every oracle `GM` of the
Merkle hashes, the transcript oracle `GT` is sampled lazily. The challenge part
of the honest run is bad with probability at most `idealPinned`
(`idealUnpinned` without pinning) plus `collisionBound (runQueries S)`. On every
other `GT`, the verifier under `mix GM GT` accepts, given the runnable checks on
the honest bytes and that the honest run's own proof-of-work witnesses pass
(`HonestPowOk`, `HonestPowOkU`).

What ties the Rust prover to the verifier is testing, not proof:
`CertiFriTest/Stark/V6Bytes.lean` runs the Lean byte-level verifier on batch
proofs written by multi-stark (`multi-stark/tests/v6_byte_fixtures.rs`) and
checks that each is accepted, at each fixture's own parameters. The fixtures
are pinned and unpinned, with one and several shards, and fold by two and by
eight. `CertiFriTest/Stark/StatementHypotheses.lean` and
`UnpinnedOneShardHypotheses.lean` evaluate the hypotheses of the theorems on
real fixtures. multi-stark's own tests, including
`transition_squared_is_rejected_or_proves`, check its prover against its own
verifier. None of this shows that the Rust prover computes the same bytes as the
Lean model.

**The theorem.** `verifyBytesPinnedOf_complete`
(`Proofs/CertiFriProofs/P3/VerifyBytesPinnedComplete.lean`): for an oracle `G`
answering keyed BLAKE3, `Profile.verifyBytesPinnedOf G` accepts
`encodeBatchPinned (honestBytesBatch …)` with the encoded claims of its shards
and the encoded messages of the batch. `verifyBytesPinned_complete` is the
same for the executable verifier (`G = keyedDigest`).
`verifyBytesPinnedOf_complete_except` packages it as: (1) acceptance whenever
the challenge tuple of the honest run is good (`ChallengesGood`), and (2) the
bad tuples are a fraction at most
`(pointBadCount lb ks₀ + |items| + Σ_h pointBadCount lb ks_h) / p³` of all
tuples (`fractionLE_not_challengesGood`), with
`pointBadCount lb ks = 1 + Σ_{k ∈ ks} (2^k + 2·2^(k+lb))`.

**Hypotheses, by kind.**

| Kind | Hypothesis | Runnable |
|---|---|---|
| key | decodes, pinned, profile's FRI parameters; fixed commitment is the root of `fixedMatsF T` under `G` | decoder / equality |
| key | `rankOk`, `fixedTraceOk`, `maxLogDegree ≤ twoAdicity` | yes |
| key | `FixedOk`, `LookupsPlain ∧ ZerosPlain`, `stage2Width = lookupGroups · 3` | `fixedOk`, `lookupsPlainOk`, `constraintsPlainOk`, `stage2WidthOk 3` (`verifyBytesPinnedOf_complete_bool`) |
| witness | `shardWitnessOk`, `pcsShapeOk`; `quotientFitsOk` per active circuit follows from `Key.check` (`verifyBytesPinnedOf_complete_checked`) | yes |
| witness | `ZerosHold` (zeros vanish on every row), `Balanced (honestBatchItems …)` | Prop |
| bytes | `pinnedPreambleChecks`, `statementAdmitted`, `PinnedBatch.wireOk`, claims/messages wire bounds | yes |
| failure events | `BatchDenominatorsOk` at `β, γ`; `ShardPointsGood` at `z₀, ζ_h` | probability bounded |
| proof of work | the search `grind` returns a passing witness in every state | labelled assumption |

**How it brackets soundness.** `BatchStatementHolds` (soundness) asks for one
polynomial tuple per (shard, active circuit) with the fixed interpolants of `T`,
satisfying every constraint on every row at some `β, γ` and accumulators, with
messages balanced over the integers. Completeness assumes: main traces whose
zeros vanish on every row (`ZerosHold`, on the interpolants), fixed columns from
`T`, and the messages balanced in the field by fingerprint (`Balanced`), which
integer balance implies. Differences: the lookup trace is not part of the
witness (the prover builds it for the challenges of the run); balance is in the
field, so a table's free multiplicities need only cancel in the field; the
selectors are the verifier's polynomials evaluated on the domain (first row `n`,
last row `n·g`, transition `g^r − g⁻¹`), in both directions.

**Finding: admissible keys with no accepted honest proofs, and the fix.** The
degree a key records (`recomputeDegrees?` here, `recompute_degrees` in Ix's
`stark-key`, `Interner::degree_of` in multi-stark's compiler) gives the
transition selector degree zero, as Plonky3's `degree_multiple` does (Plonky3
at `3152b14` has a separate `poly_degree` with degree one, but sizes the
quotient from the degree multiples whenever there are no periodic columns). On
the trace domain the selector is `X − g⁻¹`. A zero
`isTransition · isTransition · x · y` therefore records `maxConstraintDegree =
2` and `quotientDegree = 1`, while its constraint polynomial has degree `2n`;
with `x = [1,0,…]`, `y = [0,1,0,…]` it holds on every row, and no quotient chunk
of degree below `n` passes the check at `ζ` except for at most `2n` values of
`ζ`. The multi-stark test `transition_squared_is_rejected_or_proves`
(`multi-stark/src/system.rs`) shows it end to end: before the fix `System::new`
accepts the circuit and `verify_multiple_claims` rejects the honest proof at
height 4.

The fix makes the true-degree check part of the key check on both sides, with
no change to the recorded degree: `Graph.quotientFits`
(`CertiFri/Stark/QuotientFits.lean`), required by `KeyCircuit.validate` and so
by `Key.check`, and `ConstraintGraph::quotient_fits`, asserted by multi-stark's
`System::new`, check that every zero and every lookup constraint has degree
below `(quotientDegree + 1) · n` for every trace height `n = 2^k`, `k ≤ 32`,
with the transition selector of degree one. No key bytes or digests change; a
key that fails is rejected. Ix's `stark-key` decoder must run the same check to
stay equal to `Key.check`. For decoded keys completeness no longer needs the
check as a hypothesis (`verifyBytesPinnedOf_complete_checked`,
`P3/KeyQuotientFits.lean`).

### The final theorems

`verifyBytesPinned_complete_final` and `verifyBytes_complete_final`
(`Proofs/CertiFriProofs/P3/CompleteFinal.lean`) are the end-to-end statements
with the proof of work searched for and every hypothesis runnable or
definitional. The honest prover searches the candidates `0, 1, …, W − 1`
(`candsOf W`, `PowSearch.grindList`, default `0`). For every Merkle oracle `GM`
under which the key commits to the fixed traces, the honest run
`c = honestRunPowC sys T key bw P (candsOf W) GM` (`honestRunPowUC` without
pinning) over the transcript oracle makes at most
`runQueries S + powQueries sys bw W P.multiArity` queries, and

    prob (fun b _ => b = false) c [] ≤ ε
    ∀ GT, c.run GT = true →
      P.verifyBytesPinnedOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
        (encodeMessages bw.messages) (encodeBatchPinned (honestBytesBatch … grind)) = true

with `ε = idealPinned sys T bw + powCost sys bw W P.multiArity +
collisionBound (runQueries S + powQueries sys bw W P.multiArity)`. Without
pinning it is `P.verifyBytesOf … (encodeBatch (honestBytesBatchU …))` with
`ε = idealUnpinned + powCostU + collisionBound (runQueries S + powQueriesU)`.
`powCost` sums `friCost W` over the shards: `3 · rejectProb 256` per extension
sample of the opening prover, and `powFail W b = (1 − 2^−b)^W` per search at
difficulty `b ≠ 0`.

At the production profiles (`P3/CompleteFinalProfiles.lean`, `P3/CompleteFinalFast.lean`),
the profile's constants are evaluated and, with no commit proof of work, the
cost of the searches is the query search's:

| Theorem | Profile | ε |
|---|---|---|
| `verifyBytesPinned_complete_final_v6` | `v6PinnedProfile B r`: `FriParams.v6Binary` `(lb 2, 128 q, commit pow 0, pow 20)`, binary, pinned | `idealPinned + Σ_h (friSamples_h · 3 rejE + powFail W 20) + collisionBound (runQueries S + powQueries)` |
| `verifyBytes_complete_final_ep1Balanced` | `ep1BalancedProfile B r`: `oneShard`, `compact400KBBalanced`, 8-ary | `idealUnpinned + (friSamples_0 · 3 rejE + powFail W 28) + collisionBound (runQueries 1 + powQueriesU)` |
| `verifyBytes_complete_final_ep1UltraZk` | `ep1UltraZkProfile B r`: `oneShard`, `ultraCompact400KBZk`, 8-ary, non-hiding | same with `powFail W 30` |
| `verifyBytes_complete_final_ep1Fast` | `ep1FastProfile B r`: `oneShard`, `compact400KBFast`, 8-ary | same with `powFail W 24` |

The one-shard theorems also conclude `bw.shards.size = 1`; all four have the
statement checks on (`statementOk` is the hypothesis on the statement).

**Every profile of one shard, with messages.** The profiles above are made by `Profile.oneShard`,
which bounds the batch messages by `0`. The one-shard soundness theorems are stated for every
profile `P` with `P.bounds.shards = 1`, whatever its message bound. The completeness theorems of
`P3/CompleteFinalOneShard.lean` are stated for the same class: for `P` with
`P.bounds.shards = 1`, `P.zk = false`, `P.stage1Pinning = false` and the preset's FRI parameters
(`P.fri = …`), with `P.statementAdmitted` on the statement and `witnessPreambleChecks P` on the
witness (so at most `P.bounds.messages` messages), the bound and the conclusion of the table:

| Theorem | `P.fri` | ε |
|---|---|---|
| `verifyBytes_complete_final_oneShard_profile` | any, `1 < maxLogArity`, `commitPowBits = 0` | `idealUnpinned + (friSamples_0 · 3 rejE + powFail W P.fri.queryPowBits) + collisionBound (runQueries 1 + powQueriesU)` |
| `verifyBytes_complete_final_ep1Balanced_profile` | `compact400KBBalanced` | same with `powFail W 28` |
| `verifyBytes_complete_final_ep1UltraZk_profile` | `ultraCompact400KBZk` | same with `powFail W 30` |
| `verifyBytes_complete_final_ep1Fast_profile` | `compact400KBFast` | same with `powFail W 24` |

**The compact verifier read as a batch of one shard** (`P3/CompleteCompact.lean`).
`Profile.verifyCompactBytesOf` decodes compact bytes for the key's layout (`decodeCompactV6` of
`Key.compactShape`), forms the batch of one shard they describe with no messages
(`oneShardBatch`) and checks its bincode encoding with `Profile.verifyBytesOf`; at `keyedDigest`
it is `Profile.verifyCompactBytes` (`verifyCompactBytesOf_keyedDigest`). The honest compact proof
`honestCompactU` is the proof of the single shard of the honest batch. Completeness follows from the
bincode theorem and three facts:

* `decodeCompactV6_encodeCompactV6` (`P3/CompactRoundTrip.lean`): the compact decoder reads back
  the compact encoding of every proof with the lengths the layout fixes (`CompactFits`);
* `compactFits_honestShardProofUnpinned` (`P3/HonestCompact.lean`): the honest shard proof without
  pinning (variable-arity tensor-batched opening prover, pruned multi-proofs) has those lengths,
  for every challenger, state and lookup challenges;
* `honestBytesBatchU_eq_oneShardBatch`: the honest batch of one shard without messages is the
  batch of one shard its proof and claims describe.

The theorems `verifyCompactBytes_complete_final_{oneShard,ep1Balanced,ep1UltraZk,ep1Fast}_profile`
take the hypotheses of the corresponding `verifyBytes_*_profile` theorem, have the same bound, and
in addition:

* the batch has no messages (`bw.messages.isEmpty`): the compact format carries none;
* `allCompactOk sys bw`, a runnable check on every shard (`compactWitnessOk`): the Merkle
  multi-proofs fit the `u32` count of the compact format (`(twoAdicity + 1) · numQueries < 2^32`),
  and no inactive fixed trace is taller than the tallest active trace. The compact layout
  computes the height of the first folding domain from the active traces only (as Rust's
  `compute_layout`), while the opening proof folds from the tallest committed matrix, which can be
  the fixed trace of an inactive circuit; for such a witness the compact decoder rejects the
  honest proof's folding schedule.

**The error in numbers.** With `(1 − x)^W ≤ e^{−xW}`, one search at difficulty
`b` fails with probability at most `exp(−W / 2^b)`, that is `2^{−1.4427·W/2^b}`
(`powFail_le_exp`; `powFail_two_pow_le`: `powFail (2 ^ (b + k)) b ≤ 2 ^ −(2 ^ k)`).
Every production profile has commit proof of work `0`, so the proof-of-work
term is one search per shard: one for each one-shard profile, `S` for the
binary pinned one.

| Profile | `b` | search failure at `W = 2^26` | at `W = 2^32` | smallest `W` for `≤ 2^−40` per search |
|---|---|---|---|---|
| `v6Binary` (pinned) | 20 | `2^−92.3` | `2^−5909` | `29 072 700` (`≈ 2^24.79`) |
| `compact400KBFast` | 24 | `2^−5.77` | `2^−369.3` | `465 163 199` (`≈ 2^28.79`) |
| `compact400KBBalanced` | 28 | `2^−0.36` | `2^−23.1` | `7 442 611 180` (`≈ 2^32.79`) |
| `ultraCompact400KBZk` | 30 | `2^−0.09` | `2^−5.77` | `29 770 444 718` (`≈ 2^34.79`) |

The smallest `W` is `⌈40 ln 2 · 2^b⌉`, which is `≈ 2^{b + 4.79}`. It is far
below `p ≈ 2^64`, so the hypothesis `W ≤ p` costs nothing.

The other terms are negligible at these sizes:

* **Rejection.** `rejectProb 256 = ((2^32 − 1)/2^64)^256 < 2^−8191`. It is
  charged `3(3 + 2S)` times by `idealPinned`/`idealUnpinned`, and
  `3 · friSamples` times per shard by the opening prover's term, so it stays
  below `2^−8150`.
* **Collision.** `collisionBound Q = Q(Q + 1)/2^257`. Here
  `Q = 6144 (3 + 2S) + powQueries`, and `powQueries` is about
  `(friRounds + 1)·W` per shard. With `W = 2^32` and at most `2^4` rounds this
  is `Q ≲ 2^37 S`, so the term is `≲ 2^−183 S²`.
* **Ideal fraction.** `(pointBadCount + |items| + …)/p^3` with
  `p^3 ≈ 2^191.99`. The counts grow polynomially in the trace heights and the
  number of messages (`pointBadCount` is linear in the committed heights).
  Below `2^60` in all, this term is `≤ 2^−131`.

So at each profile the completeness error is the proof-of-work term to within
a factor `1 + 2^−90`. At `W = 2^32` it is below `2^−40` for `v6Binary` and
`compact400KBFast` only. `compact400KBBalanced` needs `W ≥ 2^32.79` and
`ultraCompact400KBZk` needs `W ≥ 2^34.79`. A search over the whole
field (`W = p`) gives `≤ 2^{−1.4427·2^{64−b}}`, which is
`< 2^−10^9` at every profile here.

**Every hypothesis.** "Guarded" means `#guard`ed with the theorem's own
definition in `Proofs/CertiFriProofs/Audit128/CompleteFinalFixtures.lean` on
the fixtures `pinned_three_shard` (binary pinned), `ep1_ultra_one_shard`
(`ultraCompact400KBZk`), `ep1_balanced` (one circuit, one shard), and
`unpinned_one_shard_balanced` and `unpinned_one_shard_fast` (two circuits with a fixed table of
`512` rows, one shard, exactly `compact400KBBalanced` and `compact400KBFast`). At the profiles
`ep1BalancedProfile` and `ep1FastProfile` of the theorems of the table above (made by
`Profile.oneShard`, which bounds the messages by `0`) every runnable check holds on the last two
except `witnessPreambleChecks`: their batches carry two batch messages. The `*_profile` theorems
(`P3/CompleteFinalOneShard.lean`) take any profile of one shard with its own message bound, and at
the profile of the one-shard soundness theorems (`OneShardPresetHypotheses.profile`: bounds
`⟨1, 64, 1024, 64, 2^36, 2^40⟩`, statement checks on) every runnable hypothesis holds on
`unpinned_one_shard_balanced`, `unpinned_one_shard_fast` and `unpinned_one_shard_ultra_keyed`,
with their two messages (`balancedProfileChecks`, `fastProfileChecks`, `ultraProfileChecks`). The
witness checks are evaluated on a witness with the shape (activation bitmaps,
log heights, claims, messages) of the fixture's proof, which is all they read.

| Hypothesis | Status |
|---|---|
| `decodeKey vkBytes = some key`, `key.toPinnedSystem / toSystem = some sys` | verifier-enforced (the verifier's own first steps) |
| `decide (sys.fri = P.fri)` | runnable. Guarded true at `v6Binary` (`pinned_three_shard`), `ultraCompact400KBZk` (`ep1_ultra_one_shard`), `compact400KBBalanced` (`unpinned_one_shard_balanced`) and `compact400KBFast` (`unpinned_one_shard_fast`); `ep1_balanced` has `logFinalPolyLen 0`, not `8`, and the guard records that the check fails on it |
| `P.zk = false`, `P.stage1Pinning`, `P.multiArity` | `rfl` at the production profiles; guarded |
| `Admissible.fixedOk`, `rankOk`, `lookupsPlainOk`, `constraintsPlainOk`, `stage2WidthOk 3` | runnable key checks; guarded on all three |
| `maxLogDegree ≤ twoAdicity`, `quotientFitsOk` per active circuit | discharged from the decoded key (`Key.check`) |
| `fixedTraceOk sys T` | runnable; guarded on all three |
| `bw.shards.size != 0`, `allShardsOk`, `allPcsShapeOk(U)`, `shardCountOk`, `messagesWireOkB` | runnable witness checks; guarded |
| `witnessPinnedPreambleChecks` / `witnessPreambleChecks` | runnable (the profile's preamble checks on the witness); guarded; false on the batches with messages at the one-shard profiles (bound `0`) |
| `statementAdmitted` / `statementOk` on `witnessClaims bw`, `bw.messages` | runnable; guarded |
| `honestWireOk sys bw`, `claimsWireOkB (witnessClaims bw)` | runnable; guarded |
| `ZerosHold` on every shard, `Balanced (honestBatchItems …)` | the definition of a satisfying witness |
| `sys.preprocessedCommit` is the Merkle root of `fixedMatsF T` under `GM` | key generation (keygen-enforced) |
| `1 ≤ W ≤ p` | parameter of the prover's search; `1 ≤ W` makes the search return `0` at difficulty zero (`grindList_zero`), as the canonical witnesses require |

Axioms: `Audit128/CompleteFinal.lean` pins `[propext, Classical.choice,
Quot.sound]` for each theorem above; `Audit128/Complete2.lean` pins the same for the one-shard
`*_profile` theorems, the compact theorems, the compact round trip, the fit of the honest proof
to the compact layout, the proof-of-work bounds, `CompleteWitness.complete_budget` and the
single-transcript theorems, and locks their statements.

The compact theorems take two more runnable hypotheses than the bincode ones: `bw.messages.isEmpty`
(the fixtures with messages are outside the compact format) and `allCompactOk`.
`CompleteFinalFixtures` guards `allCompactOk` on the witnesses of `ep1_ultra_one_shard`,
`unpinned_one_shard_balanced` and `unpinned_one_shard_fast`, and every runnable hypothesis of the
compact theorem at `ultraCompact400KBZk` on `ep1_ultra_one_shard`, which has no messages.

### The single-transcript compact verifier

`Profile.verifyCompactSingleBytesOf` (`P3/CompactOracle.lean`) checks a compact proof under
multi-stark's single-proof transcript (`.v6Single` keys, `v6SingleInit key`, `firstMessage`, no
shard position). `verifyCompactSingleBytes_complete_final` (`P3/CompleteSingleFinal.lean`) is its
completeness theorem, for a profile that is not hiding, not pinned, folds by more than two and has
no commit proof of work, and a witness of one shard `w` (the batch `⟨#[w], #[]⟩` of the bincode
theorems). The hypotheses are those of the one-shard bincode theorems on that batch together with
`compactWitnessOk sys w`. For every Merkle oracle `GM` the honest single run `honestRunSingle`
makes at most `runQueries 1 + powQueriesU` transcript queries, fails with probability at most

    idealUnpinned + (friSamples · 3 · rejE + powFail W P.fri.queryPowBits) + collisionBound (…)

and on every transcript oracle `GT` on which it succeeds `verifyCompactSingleBytesOf (mixS GM GT)`
accepts the compact encoding of the honest single proof (`honestCompactSingle`) with the encoded
claims of `w`. `mixS GM GT` answers the `.v6Single` transcript queries by `GT` and every other query
by `GM`. The presets `_ep1Balanced`, `_ep1UltraZk`, `_ep1Fast` have `powFail W 28`, `30`, `24`.

The proof reuses the batch development through three pieces:

* `P3/OracleRename.lean`: `keySwap` exchanges the transcript keys of `.v6Batch` and `.v6Single`
  and fixes the Merkle keys, which the two domains share. So `transcriptOf .v6Single G =
  transcriptOf .v6Batch (G ∘ keySwap)`, and renaming the queries of an oracle computation by
  `keySwap` keeps its query bound and its probability of failure (`prob_rename_keySwap`);
* `P3/HonestRunSingle.lean`: the unpinned honest run with its proof of work from any start state,
  each shard forked by a tag (`honestRunPowUCWith`); the batch run is the instance with the tag
  `observeNat h` (`honestRunPowUC_eq_with`, `rfl`), the single run the instance with no tag from
  the state after the single first message;
* `Exec/Stark/CompletenessSingle.lean` and `P3/VerifyCompactSingleComplete.lean`: the
  single-proof verifier (`verifyTensorMultiArity` from any state after the lookup challenges)
  accepts the honest single proof unless the denominators of the claims vanish or the point `ζ`
  is bad, with `residual = 0` from balance; at the byte level, the compact single verifier
  accepts the compact encoding of the honest single proof (`verifyCompactSingleBytesOf_complete`),
  which fits the layout (`compactFits_honestCompactSingle`).

On `ep1_ultra_one_shard`, a batch of one shard without messages, every runnable hypothesis holds
at `ultraP`: `ultraChecks` and `allCompactOk` are guarded in `CompleteFinalFixtures`.

### What is not covered

**Hiding proofs.** `HidingComplete.hidingSingle_complete_concrete`
(`Exec/Zk/HidingCompleteFinal.lean`) bounds rejection of the modeled hiding
bincode single proof. Key generation computes the fixed-table root through the
same random oracle and supplies it to the prover and verifier. The bound adds
the probabilities of failed grinding, a bad out-of-domain point and failure of
the chosen lookup-denominator condition. `prob_not_powOk_completeExp` and
`avg_prob_not_powOk_completeExp` in `Exec/Zk/HidingCompletePowAvg.lean`
bound the grinding term for each salt table and after averaging over salts.
`powWitnessCanonicalZk_honest` establishes the canonical witnesses at zero
difficulty for the matching FRI parameters.

The concrete theorem assumes that the algebraic engine satisfies the AIR and
quotient identity at good challenges. For the per-circuit engine,
`WholeProofPer.levelMatch3_fixDeep` proves the FRI level identity from, among
other conditions, a `LayMatch` mapping each term to its actual opening group
and column. Instantiating that mapping for the concrete layout, connecting
the per-circuit engine to completeness, and proving completeness for the
shipped hiding compact bytes and the Rust prover remain open.

### Upstream report: the transition selector's degree

For filing with Plonky3 (and multi-stark).

**Where.** Plonky3 at `3152b14a89067c83775a8076cc262ffc48a1fd7c`:

* `air/src/symbolic/expression.rs`, `impl SymLeaf for BaseLeaf<F>`,
  `fn degree_multiple`: `Self::IsTransition | Self::Constant(_) => 0`. The same
  impl's `fn poly_degree` gives `Self::IsTransition => 1`, with the comment
  "the transition selector only needs to vanish on the last row and so is
  linear".
* `air/src/symbolic/builder.rs`, `fn get_max_constraint_degree_extension`: when
  `layout.num_periodic_columns == 0` it returns the largest `degree_multiple`
  and skips `poly_degree`, with the comment "the linear transition selector
  never changes the constraint degree, and every other leaf scales with
  `trace_len - 1`". `uni-stark/src/symbolic.rs`,
  `get_log_num_quotient_chunks` / `get_log_quotient_degree_extension`, then
  size the quotient as `log2_ceil(max(D, 2) - 1)` chunks of the trace height.

The comment is false for a constraint with more than one transition factor: on
a trace of `n` rows such a constraint with degree multiple `D` and `t`
transition factors has degree `D (n - 1) + t`, and the quotient by `X^n - 1`
fits in `max(D, 2) - 1` chunks only if `t < D` (or there is slack in the power
of two). multi-stark copies the rule (`src/graph.rs`, `Interner::degree_of`:
`Node::IsTransition => 0`), and so does Ix's key decoder (`stark-key`,
`recompute_degrees`).

**Minimal counterexample.** One circuit, two main columns `x`, `y`, no lookups,
the single constraint `IsTransition · IsTransition · x · y`. Its degree
multiple is `2`, so it gets one quotient chunk; its polynomial degree is `2n`,
so its quotient has degree `n`. The trace `x = [1, 0, 0, …]`,
`y = [0, 1, 0, …]` satisfies it on every row (`x · y = 0`).

**Observed.** multi-stark (this repository's `multi-stark`, the test
`transition_squared_is_rejected_or_proves` in `src/system.rs`, run before the
fix): `System::new` accepts the circuit, `prove_multiple_claims` produces a
proof, and `verify_multiple_claims` rejects it at height 4. The check at the
out-of-domain point can pass for at most `2n` values of `ζ`, so every honest
proof of this true statement is rejected except with negligible probability.
Soundness is not affected: the verifier only rejects more.

**Fix.** Count the transition selector as degree one when sizing the quotient,
or check, as this repository now does, that every constraint's polynomial
degree (columns and the first-row and last-row selectors `n - 1`, the
transition selector `1`) is below `(quotient_degree + 1) · n` for every
supported `n` (`ConstraintGraph::quotient_fits` in multi-stark,
`Graph.quotientFits` in `Key.check`). For Plonky3 the smallest change is to
drop the shortcut in `get_max_constraint_degree_extension` and use
`poly_degree` with `trace_len` the smallest supported trace height, or to
count `IsTransition` as degree one in `degree_multiple`; the latter can raise
the number of quotient chunks of existing AIRs.

### Downstream: the `stark-key` decoder

Ix's `stark-key` (`crates/stark-key/src/lib.rs`) must run the same check so that
its decoder accepts exactly the keys `Key.check` accepts. With a multi-stark
that has `ConstraintGraph::quotient_fits` and `graph::MAX_TRACE_LOG`, in
`fn decode_circuit`, after the line that builds
`let graph = ConstraintGraph { … };` and before `Ok(Circuit { … })`:

```rust
  // The quotient fits in its chunks on every trace height: the recorded degree
  // counts the transition selector as zero, but on the trace domain it is
  // `X − g⁻¹`, of degree one (`Graph.quotientFits` of CertiFRI's `Key.check`).
  let quotient_degree = (max_constraint_degree.max(2) - 1).next_power_of_two();
  if let Err(k) = graph.quotient_fits(
    quotient_degree,
    lookup_group_size,
    multi_stark::graph::MAX_TRACE_LOG,
  ) {
    return Err(format!(
      "a constraint does not fit in {quotient_degree} quotient chunks on a trace of 2^{k} rows"
    ));
  }
```

`quotient_fits` computes, for `k = 0, …, 32` and `n = 2^k`, a degree bound per
node (constants and public values `0`, columns and the first-row and last-row
selectors `n − 1`, the transition selector `1`, sums the larger operand,
products the sum of the operands) and requires every zero below
`(quotient_degree + 1)·n`, and for every lookup group of `max(group_size, 1)`
lookups, with `m_j` the largest bound of the arguments of lookup `j` and `s`
their sum, `s + n − 1` and every `mult_j + s − m_j` below the same bound. It
reads no key bytes beyond those already decoded, and no current key changes:
the IxVM, recursive-verifier and aggregation keys pass it.

**Soundness is unaffected.** The soundness bounds take the degree of the
polynomial the out-of-domain check is about from `zetaDegree`
(`CertiFri/Stark/Admissible.lean`), which uses the true node degrees
(`Admissible.sweepDeg`, transition selector of degree one) and the number of
committed quotient chunks; `numericOk` and `pinningOk` use `zetaBound` and
`constraintBound`, which do not read the recorded degree. A recorded degree
that is too small only shrinks the quotient the prover can commit to.
**The real keys.** `scripts/CompletenessKeyChecks.lean` on the key files of the
downstream systems (IxVM, 247 circuits; the recursive verifier, 67; aggregation,
74; and the three test keys): every check is true on every key, `Key.check`
with the quotient-fit check included.


**Without pinning, and with variable-arity folding.** The same statement holds
for the unpinned batch verifier (`verifyBatchTensor`,
`verifyBatchTensorMultiArity`) and `Profile.verifyBytes`
(`verifyBytesOf_complete`, `verifyBytes_complete`, `verifyBytesOf_complete_except`
in `P3/VerifyBytesComplete.lean`; `verifyBytesOf_complete_checked` for decoded
keys), with ζ the only point and no `z₀` term in the bound. Both byte-level
theorems cover profiles that fold with variable arity, e.g. the Endpoint-1
parameters `compact400KBBalanced` (`verifyBytesOf_complete_compact400KBBalanced`,
`verifyBytesPinnedOf_complete_compact400KBBalanced`). A hiding profile is
rejected by both verifiers, so it has no completeness theorem.

**From ideal challenges to the oracle.** `HonestChallengesUniform`: under the
oracle `mix GM GT`, with the transcript oracle `GT` sampled lazily, the
challenge tuple of the honest run is bad with probability at most the ideal
bound plus `collisionBound (runQueries S)`. It is proved
(`honestChallengesUniform_mix`, `honestChallengesUniformU_mix`,
`P3/HonestRunBound.lean`) by running the honest prover as an oracle computation
(its Merkle roots fix the transcript points), with each transcript query fresh
up to a collision; the final theorems carry no ideal-challenge hypothesis.

## Straight-line extraction

`BatchStatementHolds` says that *some* tuple family witnesses the statement.
In the random-oracle model a witness always exists in a log with a collision,
so a consumer whose top-level statement is "the prover hashed a collision, or
the claim holds" needs a family that is a function of what the prover
committed to. `Exec/Stark/ExtractPinned.lean` defines one and proves knowledge
soundness at the soundness bound.

**The extractor** `extractPinnedFixed s₀ M sys T θ multiArity l a` reads the
final field-level log `l` of `batchExperimentPinnedFixed` (the adversary's
queries, key generation and verification) and the attempt `a = (d, proof)`
(the key's digest and the pinned batch proof, both read by the verifier). It
does not rewind and reads no answer outside `l`:

1. challenges `z₀`, `β`, `γ`: those of the run of the verifier against an
   oracle that agrees with `l` and accepts `a` (`extractChalsFixed`);
2. words: the committed rows of `l` under the key's commitment, the headers'
   main-trace commitments and the proofs' lookup and quotient commitments;
3. per pair (shard, active circuit), a member of the Johnson ball
   (`≤ L` tuples) whose `pre ++ main` coordinates take the pinned values at
   `z₀` and whose columns satisfy the circuit's constraints at `β`, `γ` and
   the proof's accumulators (`pinnedSelect`). Both filters are checks against
   public data.

The pinned members of a stage-1 ball are unique outside `PinFailBatch`, which
the bad event already contains; so the `pre` and `main` coordinates are
determined by the log, and only the lookup accumulator columns are chosen
among candidates. Every choice of one candidate per pair has balanced
messages (`balanced_of_pinnedCand`), which is what makes a per-pair choice
sound.

**Theorems.** `knowledge_pinnedFixed_sq`: Pr[accept within the bounds with
`statementOk` ∧ ¬ `StatementWitness` of the extracted family] ≤ the bound of
`soundness_pinnedFixed_sq`. `knowledge_pinnedFixed_unique_sq` adds that the
extracted stage-1 tuples are the only pinned members of their balls
(`StageOneUnique`). Instances at `v6` over `GoldilocksExt3`:
`knowledge_pinnedFixed_v6_569_sq`, `knowledge_pinnedFixed_v6_569_unique_sq`
(`P3/GoldilocksExt3PinnedExtract.lean`), with the hypotheses of
`soundness_pinnedFixed_v6_569_checked_sq` (all `Bool` key/profile checks, the
fixed-trace shape check and the query bounds). `StatementWitness w` is the
body of `BatchStatementHolds` for `w` (`batchStatementHolds_iff`), so the
knowledge event contains the soundness event.

**Byte level.** `P3/VerifyBytesPinnedExtract.lean` defines `extractBytes`,
which reads the final byte-level log (its Merkle entries as field-level Merkle
entries, `merkleLogOf`; `z₀`, `β`, `γ` from the log-strict challenger,
`byteChals`, a function of the log and the proof computable from them), the
digest of the generated key and the proof bytes.
`verifyBytesPinned_knowledge_v6_569_keyed_checked`
(`P3/VerifyBytesPinnedExtractKeyed.lean`): with exactly the hypotheses of
`verifyBytesPinned_soundness_v6_569_keyed_checked`, Pr[`verifyBytesPinnedOf`
accepts ∧ ¬ `StatementWitness` of `extractBytes`] is at most the bound of that
theorem; `_unique` adds that the extracted stage-1 tuples are the only pinned
members of their stage-1 balls under the byte-level log. The proof:

1. a transcript hybrid whose field-level adversary also returns the byte-level
   log, for events that read it (`prob_byteExperiment_le_hybridLoss_log`), in
   reached simulator states with no bad entry in either log, with every query of
   the field-level log having a coordinate in the coordinate log
   (`Outcome.of_merge_keys`);
2. the byte-level challenges are those of every field-level oracle that agrees
   with the log (`byteChals_eq_pinnedChalsOf`, from the walk,
   `pinned_walk_chals`);
3. every commitment an accepted batch opens is a hash output
   (`commitOutputs_of_verifyBatchPinned`); against the oracle that answers
   everything outside the log with another digest, it is therefore the answer
   of a byte-level Merkle entry, so a digest of the field-level log of the
   simulated adversary; the committed rows of the byte-level Merkle entries are
   those of that log (`spongeCommittedRow_merkleLogOf`), and, without a joint
   hit in the final field-level log, those of the final log under these digests
   (`spongeCommittedRow_append_of_present`);
4. so the candidates of every pair agree on both sides, and every candidate
   family is a witness when the final field-level log is `GoodValid`
   (`knowledge_pinnedFixed_v6_569_all_sq`, at the soundness bound).

**Not provided.** Efficiency: the extractor is a choice function (committed
rows, challenges, ball members). An efficient extractor would replay the
verifier against the log, rebuild the committed words from its Merkle entries,
list-decode with a Guruswami–Sudan decoder and filter; neither the algorithm
nor its agreement with the definition is proved. The quotient columns are not
extracted (they are not part of the statement). The main trace is recovered as
the values of the extracted `main` polynomials on the `2 ^ k` rows; there is no
witness beyond the committed columns.

### The unpinned one-shard verifier

Without stage-1 pinning there is no value at an early point that names one
member of a stage-1 ball. The shard's commitments (fixed, main, lookup and
quotient columns) are close, jointly on one dense set of the top domain, to a
list of at most `L` tuples (`InShardBall`, the pullback ball of
`Exec/Stark/JohnsonShardBall.lean`).

**Selection rule.** The proof opens every committed column at the
out-of-domain point `ζ` (and the fixed, main and lookup columns at the
successor of `ζ` on the trace domain). These openings play the role of the
pins: the extractor selects a member of the ball with quotients that takes the
opened values (`OpensTo`, `openSelect`), and outputs its fixed, main and
lookup coordinates. Why this is a witness, and why it is determined:

1. *Existence.* If the joint opening claims of the opening protocol do not
   fail, the decoded polynomials of the claims form one member of the ball,
   and it takes the claimed values (`exists_opensTo_of_not_claimsFailJoint`,
   split out of the proof of `claimsFailJoint_of_shardZFailJ`). The opening
   protocol accepts, so in a good log its claims do not fail. The state
   function `sdoomedTensorJ1L` of the soundness theorem charges the opening
   protocol only when every member of the ball fails a constraint, so it says
   nothing about the openings of a shard that has a valid member. The refined
   state function `sdoomedTensorJ1O` (`Exec/Stark/OneShardOpenDefs.lean`)
   keeps the opening protocol doomed unconditionally, at the same error per
   round (`εpcs`).
2. *Validity.* `sdoomedTensorJ1O` charges the constraint rounds member by
   member: a member that fails a constraint has a non-zero `α`-folded
   constraint, and then every member of the ball with quotients that extends
   it fails the identity at `ζ`. The verifier checks the identity at `ζ` on
   the opened values (`constraintsOk`), so a member that takes them satisfies
   every constraint (`not_circZFail_of_opensTo`). The union over the at most
   `L` members is the same factor `L` as in the universal form. Balance of
   its lookup messages follows from the residual check as before.
3. *Uniqueness.* Distinct members of the stage-1 ball (at most `L` tuples,
   fixed by the first message, before `ζ`) differ at `ζ` except with
   probability `L² · 2 ^ maxLogDegree / |K|` (`ZetaSeparates01`,
   `fractionLE_zetaSeparates01`), charged to the `ζ` round (`roundErrJ1O`).
   Outside it the stage-1 coordinates of the extraction are the only member
   of the stage-1 ball with the opened values at `ζ`. At `v6` this adds at
   most `2^-150` per round (`roundErrJ1O_le_128`: per-round error
   `(3/4)/2^128 + 2^-150`); at the `EP1` presets likewise
   (`roundErrJ1O_le_128_of`).

**Review of the refined state function.** `sdoomedTensorJ1O` differs from
`sdoomedTensorJ1L` in three places; each was checked against the message
order of the transcript (message `0`: preamble and stage-1 commitments,
challenge `β`; message `1`, challenge `γ`; message `2`: lookup commitment and
accumulators, challenge `α`; message `3`: quotient commitment, challenge
`ζ`; message `4`: opened values; then the opening protocol):

1. *Per-member charging is the same union bound.* The universal-form proofs
   (`fractionLE_shardAlphaFailJ`, `fractionLE_shardZetaFailJ`) already bound,
   for each member of the `≤ L` finset of the ball, the fraction of challenges
   bad for that member, and take the union. The refined rounds use the same
   per-member bounds and the same union; only the conclusion changes from
   "every member fails" to "each member that fails the previous round fails
   this one". The `w12` ball read in the `α` round is fixed by messages `0`
   and `2`, before `α`; the `w12 + qw` ball read in the `ζ` round is fixed by
   messages `0`, `2` and `3`, before `ζ`. Errors per round: unchanged.
2. *`ZetaSeparates01` is charged in the `ζ` round* (the step that appends
   message `3` and samples `ζ`), on the stage-1 ball under the committed rows
   of message `0` (stage-1 and fixed commitments only, `inShardBall01_congr`).
   That ball is fixed before `ζ` is sampled, so the event "two distinct
   members agree at the fresh `ζ`" is a union of at most `L²` root events of
   nonzero polynomials of degree `≤ 2 ^ maxLogDegree`; the round error grows
   by `L² · 2 ^ maxLogDegree / |K|` (`roundErrJ1O`), at most `2^-150` at the
   shipped presets. The clause is kept, unchanged, in all later states (the
   rows of message `0` do not change when messages are appended,
   `comOf_appendT`).
3. *The unconditional opening-protocol clause needs no new hypothesis.* The
   hypothesis `hpcs` is the round-by-round soundness of the joint opening
   protocol from its initial (trivially doomed) state, the same instance as
   before (`rbrSound_pcsTensorJointJ_v6_569`, and the variable-arity ones);
   only the premise under which the state function invokes it is dropped
   (previously `ShardCFailJ ∧ Check`). Its round error `εpcs` is charged in the
   same rounds. The clause still sits under `SupportedJ` of the shard view, as
   before.

A list-valued extractor is not needed: the stage-1 tuple is a function of the
log and the proof's public openings, outside an event of the stated
probability. The lookup (stage-2) coordinates are not unique in general (two
members can share the stage-1 tuple), but every member that opens to the
proof is a valid witness.

**Extractor.** `extractOneShard s₀ M sys T θ l a`
(`Exec/Stark/ExtractOneShard.lean`) reads the log `l` and the attempt
`a = (d, batch)`: `ζ` of the run of the verifier against an oracle that
agrees with `l` and accepts (`extractZetaOneShard`), the committed rows of
`l` under the key's digest and the shard's commitments, and the selection
above for shard `0`, laid out over the pairs of the preamble
(`oneShardTuple`). It does not rewind and reads nothing outside the key, the
proof and `l` (`extractOneShard_congr`).

**Theorems** (field level, key generated from fixed traces, charging squeeze
queries, bound `(Qs + shardQ) · εmax + 3 (Q + shardQ + fixedRootQueries)² /
(2|D|)` with `εmax ≥ roundErrJ1O`):

* `knowledge_tensorFixed_field_unique_sq`: no balance-key or statement check;
  the extraction is a field witness (`OneShardFieldWitness`: degrees, fixed
  columns equal to the interpolants of `T`, constraints, lookup balance in the
  field) and its stage-1 tuple is unique (`ExtractedOneShardFieldValid`).
* `knowledge_tensorFixed_unique_sq`, `knowledge_tensorFixed_sq`: with
  `oneShardBalanceKeyOk` and `statementOk`, the extraction is a
  `StatementWitness` for `oneShardBounds`, the body of the unpinned one-shard
  statement `OneShardStatementHolds` (`statementWitness_of_fieldWitness`), so
  the soundness event of `soundness_tensorFixed_sq` is contained in the
  knowledge event.
* Field statement of one shard (`OneShardStatementHoldsField`, no key
  check, the form that applies to real keys whose channel check fails):
  `knowledge_tensorFixed_fieldWitness_unique_sq`,
  `knowledge_tensorFixedMulti_fieldWitness_unique_sq`
  (`Exec/Stark/ExtractOneShardField.lean`) and the instances
  `knowledge_tensorFixedField_v6_569_unique_sq`,
  `knowledge_tensorFixedMultiField_{compact400KBBalanced,ultraCompact400KBZk}_unique_sq`.
* Plain per-row form (`Exec/Stark/ExtractOneShardPlain.lean`): for keys whose
  zeros are plain (`constraintsPlainOk`), the stage-1 projections of the
  extraction satisfy `FieldWitnessPlain` (the body of
  `OneShardStatementHoldsFieldPlain`): fixed columns equal the fixed traces
  on every row, and every zero vanishes on every row of the extracted fixed
  and main columns (`knowledge_tensorFixed{,Multi}_fieldPlain_unique_sq`).
* Base field (`Exec/Stark/ExtractOneShardBase.lean`, against
  `verified128/auditbase`): every member of the shard ball under base-field
  rows has base-field coefficients (`inShardBall_coeff_mem_base`: the pullback
  `a ↦ shift · a^(2^gap)` is at most `2^gap`-to-one, so a circuit of height
  `2^k` keeps more than `2^k` base agreement points), so the extraction is
  base-valued and its stage-1 projections are read off base-field tables on
  which every zero vanishes (`knowledge_tensorFixed_fieldPlainBase_unique_sq`,
  via `exists_stageOneTables`): an execution over Goldilocks.
* Variable arity: `knowledge_tensorFixedMulti_*`
  (`Exec/Stark/ExtractOneShardMulti.lean`).
* Instances over `GoldilocksExt3`: `knowledge_tensorFixed_v6_569_*`
  (`P3/GoldilocksExt3ExtractOneShard.lean`) and
  `knowledge_tensorFixedMulti_{compact400KBBalanced,ultraCompact400KBZk}_*`
  (`P3/GoldilocksExt3ExtractOneShardMulti.lean`), with the hypotheses of the
  corresponding soundness instances (all `Bool` checks), the `_field_` forms
  without `oneShardBalanceKeyOk`.

**Byte level (binary).** `P3/VerifyBytesUnpinnedExtract.lean` defines
`extractBytesU k₀ sys θ l d proofBytes`: the same selection under the
committed rows of the Merkle entries of the final byte-level log
(`merkleLogOf`), at the out-of-domain point the log-strict challenger samples
(`byteZeta`, a function of the log and the proof). With the hypotheses of
`verifyBytes_oneShard_soundness_v6_569_keyed_field` (no key check),
`verifyBytes_oneShard_knowledge_v6_569_keyed_field` bounds Pr[`verifyBytesOf`
accepts ∧ the extraction is not a `FieldWitness` of the decoded preamble at
the bounds of one shard, or its stage-1 tuple is not the only member of the
stage-1 ball under the byte-level log with its values at `byteZeta`] by the
keyed soundness bound with per-round error `(3/4)/2^128 + 2^-150`;
`verifyBytes_oneShard_knowledge_v6_569_keyed{,_unique}` are the integer
forms. The proof follows the pinned lift: the log-carrying hybrid; the walk
gives `byteZeta = zetaOfBatchTensor` (`byteZeta_eq_zetaOfBatchTensor`); the
stage-1, stage-2, quotient and fixed commitments of an accepted batch are
hash outputs (`commitOutputs_of_verifyBatchTensor`), so the committed rows of
the two logs agree under them; and in a good field-level log every member of
the ball that opens to the proof is a witness (`knowledge_tensorFixed_all_sq`,
`GoodValidU`).

**Byte level (variable arity).** `P3/VerifyBytesUnpinnedExtractMulti.lean`:
`verifyBytes_oneShard_knowledge_{ep1Balanced,ep1UltraZk}_keyed_field` (no key
check), `_keyed_unique`, `_keyed`, with the same extractor (`ζ`, the committed
rows and the ball do not depend on the folding arity) and the hypotheses of
`verifyBytes_oneShard_soundness_{ep1Balanced,ep1UltraZk}_keyed` (minus the key
and statement checks for the field form); pieces: `byteZeta_eq_zetaOfBatchTensorMulti`,
`commitOutputs_of_verifyBatchTensorMultiArity_of_getElem?`,
`knowledge_tensorFixedMulti_{compact400KBBalanced,ultraCompact400KBZk}_all_sq`.

**Not provided.** Efficiency, as for the pinned extractor. Multi-shard
unpinned batches have no extractor: their soundness (`unpinned multi-shard
Johnson soundness`) gives per-shard balls but no lookup balance across shards
beyond unique decoding, so there is no statement with a cross-shard balanced
witness to extract; and the joint-ball union over shards would cost `L ^ S`.


## The unpinned byte-level statements

`Profile.verifyBytes` (no stage-1 pinning), binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)`, keyed BLAKE3 a random
oracle `G` (`Profile.verifyBytesOf`). Both statements charge the round error to
squeeze queries only (leading constant `5`) and have no condition on `Q`.

**The pieces.** The batch check `Profile.batchCheckOf` (preamble checks, then
`verifyBatchTensor` against `G`) has a computation with at most
`N = byteBatchQueries q S = 1536 + S (50721 + 6985 q)` queries whose accepting
runs are accepted by the log-strict challenger (`exists_faithfulBatch`,
`P3/ByteFaithfulBatch.lean`). The grammar (`P3/UnpinnedWalkGrammar.lean`) has
the rounds `batchFirstMessage → β`, `[ext β] → γ`,
`[ext γ, observeNat k] ++ secondMessage → α`, `[digest quotientCommit] → ζ`,
the claimed values, then the rounds of the opening proof (`FriTail`;
`binaryTail` is that of the pinned grammar). The walk
(`P3/UnpinnedWalk.lean`) reuses `mainChallenges_joint` and
`verifyClaimsFromTensor_joint` of the pinned walk; its own pieces are
`prefixU_joint` (`β`, `γ`) and `shardU_joint`. `batchTranscriptSimulationSq`:
at most `S + 11` coordinate queries per byte-level query, at most `5` of them
squeeze coordinates. The grammar for the family `sys.withFixedCommit d` is
`P3/UnpinnedWalkFamily.lean`.

**Any number of shards: constraints only.**
`UnpinnedWalk.verifyBytes_soundness_v6_569_sq`
(`P3/VerifyBytesUnpinnedSound.lean`): for a key decoding to `sys`
(`Key.toSystem`) with `System.admissible` and
`Admissible.numericOk Goldilocks.order 3 5 P.bounds`, `commitPowBits ≤ 64`,
`N = byteBatchQueries q S`, `c = S + 11`, `M = c (Q + N)`,
`SQ = S · shardQueriesPrunedSponge`,

    Pr[verifyBytesOf G accepts ∧ ∀ ideal log, oracle: BatchViolatesTensorPrunedSpongeJ (569/1024)]
      ≤ (5 (Q + N) + SQ) / 2^128 + 3 (M + SQ)^2 / 2^257
        + ((Q + N)(Q + N − 1) + (Q + N)) / 2^256 + M (M + 1) / 2^257.

`BatchViolatesTensorPrunedSpongeJ`: some shard has no tuple in the Johnson
balls of its commitments satisfying every constraint. No lookup balance: the
lookup challenges are drawn before any column is fixed, and the Johnson ball of
a batch has up to `L^(S · C)` stage-1 tuples (`C` circuits), which the two
lookup rounds would have to pay for; this is what stage-1 pinning is for. The
key is fixed in advance here, so the fixed columns are not tied to it.

**One shard: constraints and integer balance, generated key.**
`VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed`
(`P3/VerifyBytesUnpinnedKeyed.lean`), for profiles with `P.bounds.shards = 1`
(`Profile.oneShard`). The key is generated in the experiment from its fixed
trace `T` as in "The keyed pinned statement"; the claims and messages are the
caller's (`carriesStatement`); the conclusion is
`OneShardStatementHolds starkModel sys T P.bounds pre`
(`Exec/Stark/OneShardStatement.lean`): `BatchStatementHolds` at the bounds of
one shard (`oneShardBounds`: one shard, row budgets
`Σ_c 2^maxLogDegree` and `Σ_c 2^maxLogDegree · lookups_c`): one tuple per
active circuit of degree at most the trace height, fixed columns the
interpolants of `T`, every constraint satisfied on every row, lookup messages
with the caller's claims and messages balanced over the integers message by
message. The row-budget argument of the pinned statement carries over without
a verifier-enforced budget: one shard activates each circuit at most once at
height at most `2^maxLogDegree`, so the key alone bounds the rows
(`headerRows_le_of_headerOk`), and the key check is
`oneShardBalanceKeyOk p B sys = balanceKeyOk p (oneShardBounds sys B) sys`.
With `N_T = fixedRootQueries`, `N = byteBatchQueries q 1`,
`M₀ = (N_T + Q) + (N_T + N)`, `c = 12`, `SQ = shardQueriesPrunedSponge`:

    5 M₀ / 2^128 + SQ / 2^128 + 3 (c M₀ + SQ + N_T)^2 / 2^257
      + (M₀ (M₀ − 1) + M₀) / 2^256 + c M₀ (c M₀ + 1) / 2^257.

Hypotheses, classified:

| Hypothesis | Kind |
|---|---|
| `k₀.wireOk`, `(keyWith k₀ default).check`, `(keyWith k₀ default).toSystem = some sys` | key checks on the template, runnable, the same for every root |
| `fixedTraceOk sys T` | check of the fixed trace |
| `sys.admissible`, `Admissible.numericOk Goldilocks.order 3 5 P.bounds sys`, `oneShardBalanceKeyOk Goldilocks.order P.bounds sys` | key/profile checks (`Bool`) |
| trace height at most `2^29` | enforced by the verifier: `Key.toSystem` caps `maxLogDegree` at `31 − logBlowup` (see "The trace-height caps") |
| `P.bounds.shards = 1`, `P.multiArity = false`, `P.fri.logBlowup = 2`, `128 ≤ P.fri.numQueries`, `P.fri.queryPowBits = 20`, `P.fri.commitPowBits ≤ 64`, `P.statementChecks` | choice of profile; the key's FRI parameters are enforced (`sys.fri = P.fri`) |
| size bounds, shapes, statement checks, claims and messages | enforced by the verifier |
| `∀ vk, (adv vk).QueryBound Q` | model assumption: query bound |

**Every key, field balance, plain constraints, keys without fixed traces.**
The integer statement above needs `oneShardBalanceKeyOk`, which contains the
channel check of `balanceKeyOk` and fails on the real keys (one lookup tag at
many arities; grouped circuits pad messages with trailing zeros). As for the
pinned verifier ("Lookup balance for every key"), the one-shard statements come
in a family (`P3/VerifyBytesUnpinnedKeyedField.lean`,
`P3/VerifyBytesUnpinnedNoFixed.lean`), all with the bound above:

| Theorem | Key | Conclusion | Extra hypotheses |
|---|---|---|---|
| `verifyBytes_oneShard_soundness_v6_569_keyed` | generated (`keyWith k₀ d`) | `OneShardStatementHolds` (integer) | `oneShardBalanceKeyOk`, `P.statementChecks` |
| `…_keyed_field` | generated | `OneShardStatementHoldsField` | none |
| `…_keyed_plain_field` | generated | `OneShardStatementHoldsFieldPlain` | `constraintsPlainOk` |
| `…_keyed_plain` | generated | `OneShardStatementHoldsPlain` (integer) | `oneShardBalanceKeyOk`, `P.statementChecks`, `constraintsPlainOk` |
| `…_noFixed_field`, `…_noFixed`, `…_noFixed_plain_field`, `…_noFixed_plain` | fixed in advance, no preprocessed index | the same four at `emptyTrace sys` | as above; bound with `fixedRootQueries = 0` |

`Key.unpinned_cases`: every key that passes `Key.check` and describes a system
without pinning is of one of the two kinds. The one-shard statements are
`BatchStatementHolds*` at `oneShardBounds` (`Exec/Stark/OneShardField.lean`);
`OneShardStatementHoldsField.toInt` recovers the integer statement under the
channel checks, and with the weight check alone,
`oneShardBalanceKeyOk' p B sys = balanceKeyOk' p (oneShardBounds sys B) sys`
(`1 · claims + Σ_c 2^maxLogDegree · lookups_c · keyWeight + messages < p`) and
unit batch messages, `OneShardStatementHoldsField.tableBalanceFp` /
`.intBalancedTrim` give integer balance per fingerprint polynomial, i.e. of
messages up to trailing zeros. The fixed-key one-shard statement behind the
no-fixed theorems is `UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq`
(event: no tuple of the shard's Johnson ball satisfies the constraints and
field balance, for every ideal log and oracle).

For more than one shard only the constraint statement above holds; balance
across shards needs the pinned verifier.

### Security level

The table evaluates the byte-level bound at `q = 128`, with `S = 2^16` for
the constraint-only example and `S = 1` for the joint statement. Taking
`N_T = 0` or `2^28` gives the same `−log₂` values rounded down to a tenth.
The numbers are evaluations of the polynomial, not separate Lean theorems.

| Statement | `Q = 2^60` | `Q = 2^80` |
|---|---|---|
| constraints at `S = 2^16` (`verifyBytes_soundness_v6_569_sq`) | 65.6 | 45.6 |
| one shard, constraints + integer balance, generated key | 65.6 | 45.6 |
## The keyed pinned statement with variable arity (Endpoint 1)

`CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked`
and `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`
(`Proofs/CertiFriProofs/P3/VerifyBytesPinnedMultiKeyed.lean`; axiom pins in
`Audit128/Ep1Bytes.lean`) are the statement of "The keyed pinned statement" for the pinned
verifier that folds with variable arity (`Stark.verifyBatchPinned true`, chosen by
`Profile.verifyBatchPinned` when `P.multiArity`), at the two `EP1` presets:

| Theorem | FRI parameters | `θ`, `L` |
|---|---|---|
| `_ep1Balanced_keyed_checked` | `FriParams.compact400KBBalanced`: `logBlowup 4`, `58` queries, query proof of work `28`, `maxLogArity 3`, `logFinalPolyLen 8`, commit proof of work `0` | `77/256`, `8` |
| `_ep1UltraZk_keyed_checked` | `FriParams.ultraCompact400KBZk`: `logBlowup 4`, `55` queries, query proof of work `30`, `maxLogArity 3`, `logFinalPolyLen 8`, commit proof of work `0` | `37/128`, `10` |

The experiment, the event and the bound are those of the binary statement, word for word: with
`N = pinnedBatchQueries q S`, `N_T = fixedRootQueries`, `SQ = S · shardQueriesPinnedSponge`,
`c = S + 11`, `M₀ = (N_T + Q) + (N_T + N)`,

    (5 M₀ + SQ) / 2^128 + 3 (c M₀ + SQ + N_T)^2 / 2^257
      + (M₀ (M₀ − 1) + M₀) / 2^256 + (c M₀)(c M₀ + 1) / 2^257.

Hypotheses: `k₀.wireOk`, `(keyWith k₀ default).check`,
`(keyWith k₀ default).toPinnedSystem = some sys`, `fixedTraceOk sys T`, `System.admissible`,
`Admissible.pinningOk Goldilocks.order 3 L P.bounds` (`L = 8` or `10`), `Admissible.mainWidthOk`,
`balanceKeyOk Goldilocks.order P.bounds` (runnable key and key/profile checks); `P.fri` equal to
the preset and `P.statementChecks` (choice of profile); `∀ vk, (adv vk).QueryBound Q` (the model's
query bound). The key's FRI parameters, sizes, shapes, row budgets, the statement checks and the
pinning point are enforced by the verifier.

**Hiding.** `Profile.verifyBytesPinned` rejects every profile with `P.zk = true`, so the hiding
variant of the zero-knowledge profile is not reachable through the byte-level verifier; the
`ultraCompact400KBZk` theorem covers its FRI parameters on the ordinary (non-hiding) proof shape,
and for a hiding profile the event is empty.

**Why the binary round model covers variable arity.** A folding round of arity `2^a` absorbs one
commitment (and the commit witness when `commitPowBits ≠ 0`) and samples one folding challenge,
as a binary round does; the arities enter the transcript only in the final message
(`finalMessageMulti`: the `2^8` coefficients of the final polynomial as extension elements, then
one base element per round), whose kinds are those of the binary final message with
`R = (scheduleOfShape params shape).length` rounds. The query phase samples `numQueries` indices
of `logMaxHeight` bits as before. The grammar `pinnedGrammarM` (`P3/PinnedWalkMultiGrammar.lean`)
is therefore the binary grammar with `R` read from the canonical schedule of the opening shape,
which the grammar knows from rounds `0` and `3`; it has the three properties the generic coupling
reads (`pinnedGrammarM_props`). The walk (`P3/PinnedWalkMultiFri.lean`,
`P3/PinnedWalkMulti.lean`, `P3/PinnedWalkMultiFamily.lean`) is the binary walk with
`verifyClaimsFromTensorMultiArity_joint`; `ByteQueries.transcriptTailTensorMulti_eq` puts the
variable-arity transcript in the form `tailAfterSchedule` that the binary folding-round lemma
(`commitPhase_joint`) already handles for any `R`. The faithful computation, the query count and
the simulator's query bounds were already generic in the arity.

**Ideal model.** `soundness_pinnedFixed_compact400KBBalanced_checked_sq` and
`soundness_pinnedFixed_ultraCompact400KBZk_checked_sq` (`P3/GoldilocksExt3PinnedFixedMulti.lean`)
are `soundness_pinnedFixed_sq` with `multiArity = true` and the multi-arity Johnson PCS bounds
`rbrSound_pcsTensorPMulti_*` for every member `sys.withFixedCommit d`, per-round error
`(3/4)/2^128`.

The table evaluates the keyed byte-level bound above at `S = 1` and `S = 2^16`
and at `N_T = 0` and `N_T = 2^28`. In all four cases the leading contribution
is `5 Q / 2^128`, and the full polynomial gives the displayed `−log₂`
values rounded down to a tenth. At larger shard counts the values can be lower.

| Preset | `Q = 2^60` | `Q = 2^80` |
|---|---|---|
| `compact400KBBalanced` | 65.6 | 45.6 |
| `ultraCompact400KBZk` (non-hiding) | 65.6 | 45.6 |

## Reading the keyed statement

An independent review of `verifyBytesPinned_soundness_v6_569_keyed_checked`
found the experiment, the binding and the bound sound, and four places where
the conclusion or its coverage is easy to over-read. Each is closed by a
proved statement.

### User constraints, without challenges

In `BatchStatementHolds` the lookup challenges `β, γ`, the accumulators and the
stage-2 columns are existential per batch, and the conjunct "no constraint
value fails" covers the zeros of the graph together with the LogUp
constraints. For the LogUp constraints that is the intended reading (what they
mean is the balance conjunct). A user zero that reads a stage-2 column or a
`.pub` node (a coordinate of `β`, `γ`, or an accumulator) is then only known to
vanish for *some* such values, which enforces nothing.

`Admissible.constraintsPlainOk` (`CertiFri/Stark/ConstraintsPlain.lean`) is a
runnable key check: every zero of every circuit lies in the longest prefix of
nodes that read neither the lookup trace nor a public value. For such keys
`BatchStatementHoldsPlain` (`Exec/Stark/StatementPlain.lean`) states, with one
tuple of fixed and main columns per (shard, active circuit), whose fixed columns
are the interpolants of `T` and take on row `r` of the pair's trace domain the
value of row `r` of `T` (`fixedVal`; the trace height of the pair is that of its
fixed trace, from the verifier's shape check, `heights_of_verifyBytesPinnedOf`):
every zero of the graph evaluates to zero on every row
`r < 2^k` of the trace domain, reading the fixed and main columns at the row
and the next row (cyclically, `r + 1 mod 2^k`) and Plonky3's selectors
(unnormalised: `isFirstRow = n` on row 0, `isLastRow = g·n` on the last row,
`isTransition = x − g⁻¹`), with no lookup trace, no public values and no
challenges. The lookup conjunct reads the same tuples.
`BatchStatementHolds.plain` derives it, and
`verifyBytesPinned_soundness_v6_569_keyed_plain`
(`P3/VerifyBytesPinnedKeyedPlain.lean`) is the keyed theorem with this
conclusion and the extra hypothesis `constraintsPlainOk sys = true`, at the
same bound.

Which systems fail the check: multi-stark's compiler (`compile`,
`multi-stark/src/graph.rs`) interns lookups, then base constraints, then the
coordinates of extension constraints. Base constraints may read public values
(not the lookup trace); extension constraints may read both. No production
circuit does either: Aiur's circuits (ix, `crates/aiur`) have neither public
values nor extension constraints, the Plonky3 adapter asserts no public values,
and in multi-stark extension constraints occur only in unit tests. A key that
fails the check keeps the weaker theorem `_keyed_checked`, whose constraint
conjunct is existential in the challenges; it is not silently covered.

### Base-field traces

In `BatchStatementHolds` and its plain and field forms the tuples are
polynomials over `Fp3Model`, the cubic extension. The fixed coordinates are
tied to `T`, but nothing said that the main coordinates take Goldilocks values
on the rows: the statement held for some execution over the extension. The
base-field statements close this.

Every committed matrix of the STARK is a matrix of Goldilocks elements: the
leaves of the four input commitments (fixed, main, stage 2, quotient) are rows
of base-field elements, and the model reads a committed row only when all its
entries are base-field values (`StarkModel.baseRows`). The stage-2 (LogUp)
accumulators and the quotient chunks, which are extension elements, are
committed as three base-field columns each, and the constraints recombine them
with the basis (`logupConstraintValues` reads columns `g · d + k`). So every
coordinate of a Johnson-ball tuple, of every kind, agrees with a base-valued
word on a set `B` of base-field points with `|B| ≥ θ · 2^(k + lb)`. When
`1 < θ · 2^lb` (the rate is below `θ`; `569/1024 · 4 > 1`, and at blowup 16
`77/256 · 16 > 1` and `37/128 · 16 > 1`), `|B| > 2^k` exceeds the degree bound,
and the tuple coordinate is the Lagrange interpolant of base values at base
points: it has base-field coefficients (`coeff_mem_base_of_agree`,
`inBall_coeff_mem_base`, `Exec/Stark/BaseField.lean`). The basis argument
(`f = f₀ + α f₁ + α² f₂`, `f₁ = f₂ = 0` from `|B| > deg`) is the same fact; the
proof uses the interpolation form. The lemma is generic in `θ`, the blowup and
the folding arity; it needs the trace height within the two-adic subgroup,
which acceptance gives (`twoAdic_of_verifyBatchPinned`, from the shape check of
the opening protocol). What stays over the extension: the challenges, the
lookup accumulators as extension elements, the values at the out-of-domain
point, and the lookup balance (`Balanced` by fingerprint in `Fp3Model`, or the
integer statement whose messages are lists of `Fp3Model` values); the messages
and multiplicities themselves are values of the base-field tables.

The statements (`Exec/Stark/BaseFieldStatement.lean`):
`BatchStatementHoldsBase` and `BatchStatementHoldsFieldBase` add to
`BatchStatementHolds` and `BatchStatementHoldsField` that every coordinate of
every tuple has Goldilocks coefficients (`TuplesBase`).
`BatchStatementHoldsPlainBase` and `BatchStatementHoldsFieldPlainBase` (for
`constraintsPlainOk` keys) give, per (shard, active circuit), a table
`row → column → Goldilocks` of the fixed and main columns, equal to `T` on the
fixed columns, on every row of which every zero of the circuit vanishes in
`ZMod p` (`tableRow`: the row and the next row cyclically, the selectors
`n` on row 0, `n·g` on the last row, `g^r − g⁻¹`, no lookup trace, no public
values), and stage-1 tuples of Goldilocks coefficients that take the table
values on the rows and carry the lookup conjunct. No extension field appears in
what these say about the execution.

The theorems, with the hypotheses and bounds of the theorems they strengthen:

| Base-field theorem | Strengthens |
|---|---|
| `…_keyed_base`, `…_keyed_checked_base` | `…_keyed`, `…_keyed_checked` |
| `…_keyed_plain_base` | `…_keyed_plain` |
| `…_keyed_field_base`, `…_keyed_checked_field_base`, `…_keyed_plain_field_base` | the `_field` theorems |
| `…_noFixed_base`, `…_noFixed_plain_base`, `…_noFixed_field_base`, `…_noFixed_plain_field_base` | the `noFixed` theorems |
| `…_imported_plain_base` | the key condition, from the key bytes |

(`P3/VerifyBytesPinnedBaseKeyed.lean`, `P3/VerifyBytesPinnedBaseNoFixed.lean`,
`P3/VerifyBytesPinnedBaseImported.lean`; axioms pinned in
`Audit128/BaseField.lean`.) The field-level theorem is
`soundness_pinnedFixedFieldBase_sq`; the integer forms follow from the field
form and the channel checks, with the same tuples (`FieldWitness.toIntWitness`).

Other selections of tuples (`Exec/Stark/BaseFieldBall.lean`): any family of
ball members under base-field rows is a family of base-field tuples
(`tuplesBase_of_inBall`, and `tuplesBase_of_inBall1` for the stage-1 ball),
given `1 < θ · 2^lb` and the two-adic height bound. The extractor's selection
`pinnedSelect` is a family of `PinnedCand`s, whose first conjunct is the ball,
so it is base-valued with the bound from `twoAdic_of_verifyBatchPinned`. A
one-shard unpinned witness takes the bound from
`twoAdic_of_verifyClaimsFromTensor` (or its variable-arity form) and the
coefficients from `inBall_coeff_mem_base`; `exists_stageOneTables` then gives
the Goldilocks tables of its plain form.

### What the lookup conclusion means, channel by channel

The integers `R` of the table receivers (free-multiplicity lookups,
`keyRecv`) are chosen by the prover: balance pins only the field sum of the
receivers' multiplicities per message, and a table entry repeated over rows or
shards can be split among them in any way. So `sentMsgs (S ++ R) =
receivedMsgs (S ++ R)` is not "the messages sent are the messages received" in
general. `Exec/Stark/LookupMeaning.lean` states what holds
(`lookupMeaning_batchItemsJT`, `BatchStatementHolds.lookupMeaning`,
`BatchStatementHoldsPlain.lookupMeaning`), under `balanceKeyOk`, so that every
message carries its channel `(tag, arity)` (`OnChan`). Channels are
classified by the runnable `CertiFri/Stark/LookupChannels.lean`
(`chanHasReceiver`, `senderOnlyChan`, `tableChans`, `senderOnlyChans`;
`lookupIsTable` is `keyRecv`, `keyRecv_eq_lookupIsTable`).

* **Sender-only channels** (`senderOnlyChan sys ch`: no lookup with unbounded
  multiplicity sends on `ch`): exact counting. `R` has no item on `ch`, every
  message on `ch` has net integer count zero among the senders (claims, batch
  messages, bounded lookups), and `(sentMsgs S).filter (OnChan ι ch) =
  (receivedMsgs S).filter (OnChan ι ch)`: the multiset of messages pushed on
  `ch` is the multiset pulled.
* **Table channels** (`chanHasReceiver sys ch`): membership only. Every message
  with a nonzero net count among the senders is the message of a row of a table:
  a receiver lookup of an active circuit of some shard, on a row below its trace
  height. Nothing compares the count with a table multiplicity: a table proves
  "this tuple is in the table", not how often it is used.

### Lookup balance for every key: the field statements

The integer theorems above need `balanceKeyOk` (every lookup on a constant tag,
one arity per tag) and `statementOk`. Evaluated on the keys of the downstream
zkVM (Aiur: the 247-circuit IxVM key, the recursive verifier key, the
aggregation key) `admissible`, `pinningOk`, `mainWidthOk`, `wireOk` and the
weight bound hold, but `balanceKeyOk` fails: the call tag `1` is used at 20–30
arities and the memory tag `2` at 12–20, and 415–1638 lookups of grouped
circuits have a first argument that is a column expression
(`Σ selector_i · tag_i`). The integer theorems apply to none of them.

**Field statements.** `BatchStatementHoldsField` and
`BatchStatementHoldsFieldPlain` (`Exec/Stark/StatementField.lean`) keep every
conjunct of `BatchStatementHolds` / `BatchStatementHoldsPlain` except the
integer one, and state balance as the verifier proves it: the lookup messages
of the stage-1 projections of the witness, with the claims of every shard and
the messages of the batch, are `Balanced` in the field (one balance across all
shards, by fingerprint polynomial). The witness also carries the sender bound:
if the batch messages have multiplicity `±1`, the bounded lookups, claims and
messages have an integer lift within `balanceWeight B sys`. The byte-level
theorems `verifyBytesPinned_soundness_v6_569_keyed{,_checked,_plain}_field`
(`P3/VerifyBytesPinnedKeyedField.lean`) and
`verifyBytesPinned_soundness_v6_569_noFixed{,_plain}_field`
(`P3/VerifyBytesPinnedNoFixedField.lean`) have the hypotheses of the integer
theorems without `balanceKeyOk` and without `P.statementChecks`, the same
bounds, and these conclusions. `BatchStatementHoldsField.toInt` derives
`BatchStatementHolds` from the field statement under the two checks, so the
field theorems are at least as strong wherever both apply.

**Counting for a consumer with count bounds.** `FieldWitness.tableBalanceFp`:
with the weight check `balanceKeyOk' p B sys`
(`shards · claims + lookupRows · keyWeight + messages < p`,
`CertiFri/Stark/BalanceField.lean`; it holds on the three real keys, with the
row budgets of `KeyChecks`) and `messagesUnitOk` of the batch messages, for
every fingerprint polynomial the integer net count of the senders cancels
against the field sum of the multiplicities of the table receivers with that
fingerprint, and every fingerprint sent with a nonzero net count is received
(`TableBalanceBy hornerPoly`). A fingerprint polynomial `Σ m_i X^i` identifies
a message up to trailing zeros: `hornerPoly m = hornerPoly m'` iff
`trimZeros m = trimZeros m'` (`Exec/Stark/TrailingZeros.lean`).
`FieldWitness.intBalancedTrim` restates it as integer balance of the trimmed
messages: table balance by `trimZeros`, and integers for the receivers with
which the multisets of trimmed messages sent and received are equal.

**Trailing zeros are used by the real keys.** In a grouped circuit a lookup
`(Σ s_i·t_i, Σ s_i·f_i, Σ s_i·a_{i,1}, …)` of arity `n` (up to 163), with one
selector `s_i` on, sends the message of branch `i` followed by zeros: the
message of a function of arity `n_i < n` padded to `n`. The callee receives it
at arity `n_i`. Sender and receiver match only up to trailing zeros. Examples
from the verifier key (circuit/lookup, `scripts/KeyBalanceChecks.lean`):
`C2/L1`, arity 163, selector `m246`, branch `(2, 10, …)` with at most 13
nonzero arguments, against the memory lookups `(2, 10, …)` of arity 13 (`C0/L48`);
`C2/L1` branch `(1, 45, …)` against the call `(1, 45, …)` of arity 37
(`C0/L27`). The analysis finds 160 such (circuit, prefix, padded arity, short
arity) combinations in the verifier key, 282 in the aggregation key and 1237
in the IxVM key. Integer balance of exact messages therefore fails for
honest proofs that exercise such a branch; integer balance up to trailing zeros is what holds
and what is proved.

**Channels by constant prefix.** Among the lookups whose first two arguments
are constants, the prefix `(tag, index)` fixes the arity on all three keys
(`prefixChansOk 2`, `CertiFri/Stark/PrefixChannels.lean`; 99, 108 and 304
prefix channels); no two such lookups with the same prefix have different
arities, so there is no trailing-zero pair between constant-prefix lookups.
On such a channel of arity `n`, a message of length `n` is its trimmed form
padded with zeros (`trimZeros_append_replicate`,
`eq_of_trimZeros_eq_of_length_eq`, `Exec/Stark/PrefixChannels.lean`): the
trimmed count is the count of the messages of the channel, with the padded
messages of the grouped lookups counted on the channel they trim to. The
grouped lookups are dynamic (no constant prefix) and get the trimmed
conclusion only. Exact-length balance is certified per lookup by
`statementExactOk`/`exactLookupOk` (`CertiFri/Stark/StatementExact.lean`): a
lookup is exact when its signature (the constants among its arguments, and its
arity) is separated from every signature of another arity, by a differing
constant or a nonzero constant past the shorter arity; it generalises
`systemArityOk`. On the three real keys no lookup is exact: every
constant-prefix signature meets a dynamic signature of another arity with no
separating constant (verifier key: `C0/L0`, `(1, 0, …)` of arity 18, against
an arity-3 lookup with no constant argument), which is the padding above. On
multi-stark's test keys it is strictly more general than `balanceKeyOk`:
`mixed_memory` fails `balanceKeyOk` (tags at several arities) and passes
`exactKeyOk` (all 53 lookups exact); `grouped` fails both, with 9 of its 19
lookups exact; `pinned_three_shard` passes both.
`FieldWitness.tableBalanceExact` (exact table balance by message from
`statementExactOk`, `balanceKeyOk'` and `messagesUnitOk`) and
`FieldWitness.exactLookup` (per exact lookup) are in
`Exec/Stark/StatementFieldExact.lean`.

Evaluation (`scripts/KeyBalanceChecks.lean`, bounds `2^16` shards, `2^17`
messages, row budgets from a `3 p^3 / 2^130` round budget):

| Key | circuits / lookups | admissible, pinningOk, mainWidthOk, wireOk | `balanceKeyOk` (`systemArityOk`, `chansOk`) | `balanceKeyOk'` (`keyWeight`) | `prefixChansOk 1` / `2` (dynamic) | `exactKeyOk` (exact lookups) | padding matches |
| --- | --- | --- | --- | --- | --- | --- | --- |
| verifier (`c71394`) | 67 / 1238 | all true | false (false, false) | true (15) | false / true (415) | false (0) | 160 |
| aggregation (`bfb46e`) | 74 / 1353 | all true | false (false, false) | true (42) | false / true (548) | false (0) | 282 |
| IxVM (`6cf1a6`) | 247 / 3642 | all true | false (false, false) | true (18) | false / true (1638) | false (0) | 1237 |
| `pinned_three_shard` | 4 / 17 | all true | true | true (1) | true / true (0) | true (17) | 0 |
| `grouped` | 3 / 19 | all true | false | true (3) | false / true (3) | false (9) | 2 |
| `mixed_memory` | 5 / 53 | all true | false | true (1) | false / true (0) | true (53) | 0 |

| Theorem | Keys | Conclusion on lookups |
| --- | --- | --- |
| `…_keyed_checked`, `…_noFixed` (and `_plain`) | `balanceKeyOk`, with `statementChecks`; fixture only, no real Aiur key | integer multiset balance of exact messages; per channel `(tag, arity)`: exact counts on sender-only channels, membership on table channels (`LookupMeaning`) |
| `…_keyed_checked_field`, `…_noFixed_field` (and `_plain_field`) | every admissible key (no channel check) | `Balanced` in the field over the extracted witness, claims and messages included, plus the sender bound |
| + `FieldWitness.tableBalanceFp` | `balanceKeyOk'` and `messagesUnitOk`: all three real keys | per fingerprint polynomial: integer sender count = − field sum of receiver multiplicities; nonzero counts are received |
| + `FieldWitness.intBalancedTrim` | same | integer multiset balance of messages up to trailing zeros (`trimZeros`) |
| + `trimZeros_injOn_length`, `prefixChansOk 2` | same; `prefixChansOk 2` holds on all three | on a prefix channel `(tag, index)` of arity `n`: messages of length `n` counted exactly; padded messages of dynamic lookups count on the channel they trim to |
| + `statementExactOk`, `FieldWitness.tableBalanceExact` / `exactLookup` | keys and statements passing it (`pinned_three_shard`, `mixed_memory`; no lookup of the real keys) | exact-message table balance (`TableBalanceBy id`), per exact lookup or for the whole batch |

### The key generator

The theorem's key commitment is `Merkle.root (baseHasherOf .v6Batch G)
(fixedMatsF starkModel sys T)`, and `fixedMatsF` is noncomputable.
`CertiFriP3/FixedKeygen.lean` computes it: the base-field low-degree extension
of each fixed trace, the values of the interpolant on the trace domain of
`twoAdicGenerator` at the points `Goldilocks.generator ·
twoAdicGenerator(h)^rev(j)` of the coset, bit-reversed as `cosetPoint`; the
matrices in circuit order, rows of equal height concatenated as in
`MerkleTreeMmcs`, cap height 0, keyed BLAKE3 in the `v6Batch` leaf and node
domains (`fixedRoot`). Each column is extended by a radix-2 transform
(`cosetLde`: inverse transform to coefficients, scaling by the powers of the
shift, transform of the blown-up size), `O(N log N)` field operations for `N`
committed rows; when the blown-up domain does not exist in the field, by the
Lagrange formula with precomputed barycentric weights (`baryMatrix`).
`P3/FixedKeygenFast.lean` proves what both compute (`toModel_nttGo`,
`toModel_cosetLde`, `toModel_baryEntry`, on `Theory/Ntt.lean`), and
`P3/FixedKeygenEq.lean` proves the extension equal to the model and, under an
injective embedding, to the entrywise Lagrange formula
(`fixedMatrix_eq_lagrangeMatrix`, `baryMatrix_eq_lagrangeMatrix`); the root is
equal to the model for every hasher (`fixedRootWith_eq`,
`fixedRootWith_baseHasherOf`) and for keyed BLAKE3 (`fixedRoot_eq`,
`run_keygenRoot`), and in the experiment, against an oracle agreeing with keyed
BLAKE3, the generated key is `keyWith k₀ (fixedRoot sys T)`
(`keyedExperiment_root_eq_fixedRoot`).

Against the real generator: `multi-stark/tests/fixed_trace_fixture.rs` dumps
the fixed traces of the `pinned_three_shard` system
(`pinned_three_shard/fixed_trace.bin`) and asserts that the key's
preprocessed root is the root in `system.bin`, and dumps the root of two
synthetic fixed traces of `2^10` and `2^8` rows (`fixed-keygen/synthetic_root.bin`);
`CertiFriTest/Stark/FixedKeygen.lean` recomputes both roots with `fixedRoot`.
They match.

### Coverage and the hypotheses on a real fixture

`keyWith k₀ d` carries one commitment root, and the wire trailer then requires
a circuit with a fixed trace. Keys without fixed traces are covered by
`verifyBytesPinned_soundness_v6_569_noFixed` (`P3/VerifyBytesPinnedNoFixed.lean`):
a fixed key, no key generation, the conclusion `BatchStatementHolds` of the
keyed theorem at the empty fixed traces `emptyTrace sys`, and the keyed bound at
`N_T = 0`. For such keys the fixed-key shape is not vacuous: nothing is
committed, so no digest has to be opened by an oracle answer. With
`constraintsPlainOk`, `verifyBytesPinned_soundness_v6_569_noFixed_plain`
(`P3/VerifyBytesPinnedNoFixedPlain.lean`) concludes `BatchStatementHoldsPlain`
at the empty fixed traces.

The two theorems cover every pinned key: `Key.pinned_cases`
(`P3/PinnedKeyCoverage.lean`, through a specification of the `trailerOk` loop)
proves that a key `k` with `k.check` and `k.toPinnedSystem = some sys` either
has no preprocessed index (the no-fixed theorems apply) or carries one root `d`
with `keyWith k d = k`, `(keyWith k default).check` and
`(keyWith k d').toPinnedSystem = some (sys.withFixedCommit d')` for every `d'`
(the keyed theorems apply with `k₀ := k`). This classifies the shape of a key
only: the keyed theorems are about `k` as the key generated from `T` exactly
when its root `d` is `FixedKeygen.fixedRoot sys T` (the key condition, "The
keyed pinned statement"; `verifyBytesPinned_soundness_v6_569_imported_plain_base`).

`CertiFriTest/Stark/StatementHypotheses.lean` evaluates every hypothesis of the
final theorems on `pinned_three_shard` with `statementChecks` on and the
fixture's claims and messages. All hold: `k₀.wireOk`, `(keyWith k₀ default).check`,
`toPinnedSystem`, `fixedTraceOk sys T` (`T` from the dump), `sys.admissible`,
`pinningOk Goldilocks.order 3 5`, `mainWidthOk`, `balanceKeyOk`,
`statementOk sys claims messages`, `constraintsPlainOk`, the profile conditions,
the recomputed root equal to the key's, and acceptance by `verifyBytesPinned`.

### The key checkers and the hypotheses at the exact presets

The verifiers do not run the key and profile hypotheses of the theorems (`System.admissible`,
`pinningOk`/`numericOk`, `mainWidthOk`, `balanceKeyOk`, `constraintsPlainOk`, `fixedTraceOk`,
the root of the fixed traces, the wire checks, the profile equalities). `CertiFriP3/KeyChecks.lean`
bundles them in one executable checker per family of theorems, in the main library:

| Checker | Verifier | Key | Theorems |
|---|---|---|---|
| `Profile.keyChecksPinned P pre k₀ T balance plain` | `verifyBytesPinned` | template `k₀`, fixed traces `T` | keyed pinned soundness and knowledge |
| `Profile.keyChecksPinnedImported P pre vkBytes T balance plain` | `verifyBytesPinned` | key bytes, root recomputed from `T` | imported pinned soundness |
| `Profile.keyChecksPinnedNoFixed P pre k balance plain` | `verifyBytesPinned` | no fixed traces | pinned no-fixed soundness and knowledge |
| `Profile.keyChecksOneShard P pre k₀ T balance plain` | `verifyBytes`, one shard | template `k₀`, fixed traces `T` | keyed one-shard soundness and knowledge |
| `Profile.keyChecksOneShardImported P pre vkBytes T balance plain` | `verifyBytes`, one shard | key bytes, root recomputed from `T` | imported one-shard soundness |
| `Profile.keyChecksOneShardNoFixed P pre k plain` | `verifyBytes`, one shard | no fixed traces | no-fixed one-shard soundness and knowledge |

`pre : Preset` is `binary`, `balanced`, `ultraZk` or `fast`; the checker requires the profile's FRI
parameters to be those of the preset (and, for the pinned checkers, a preset with pinned theorems:
there is no pinned theorem at `compact400KBFast`) and uses its Johnson list bound (`5`, `8`, `10`,
`8`). `balance` adds `balanceKeyOk` (one-shard: at `oneShardBounds`) and `P.statementChecks`;
`plain` adds `constraintsPlainOk`. The checkers read the library's `KeyChecks.keyWith`,
`KeyChecks.fixedTraceOk` and `KeyChecks.oneShardBounds`, which `P3/KeyChecks.lean` proves equal
(`rfl`) to the definitions the theorems state, and proves for each checker that `true` gives every
hypothesis of its family (`keyChecks*_spec`, `pinnedSysOk_spec`, `oneShardSysOk_spec`,
`Preset.friOk_*`). `P3/KeyChecksPinned.lean` and `P3/KeyChecksOneShard.lean` restate the theorems
with the checker as the only hypothesis besides the adversary's query bound; where the statement
is the same at several presets (up to the extractor's agreement `Preset.theta`) one theorem covers
them all: `verifyBytesPinned_soundness_keyed_checked`, `verifyBytesPinned_knowledge_keyed_unique_checked`,
`verifyBytesPinned_knowledgeField_keyed_unique_checked`,
`verifyBytesPinned_knowledgeField_noFixed_plain_checked` (binary, balanced, ultraZk);
`verifyBytesPinned_soundness_v6_569_{keyed_plain_base,keyed_plain_field_base,imported_plain_base,noFixed_plain_base,noFixed_plain_field_base}_checked`
(binary); `verifyBytes_oneShard_{soundness_keyed,soundness_keyed_plain_field,knowledge_keyed_plain_field,soundness_noFixed_plain_field,knowledge_noFixed_plain_field}_checked`
(all four presets).

**Imported keys with balance in the field.** The imported-key theorems assumed `balanceKeyOk`
(integer balance), which the real keys fail (below). `P3/VerifyBytesPinnedImportedField.lean` and
`P3/VerifyBytesUnpinnedImportedField.lean` give the four items of the imported theorem (the key
generated from `T` is `k`, the generated key of every run agreeing with keyed BLAKE3 is `k`, the
verifier reads `vkBytes` as `k`, and the bound) for the statements with base-field tables and
balance in the field, from the keyed `*_keyed_plain_field_base[_tight]` theorems, without
`balanceKeyOk` and the statement checks:
`verifyBytesPinned_soundness_{v6_569,ep1Balanced,ep1UltraZk}_imported_plain_field_base`,
`verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight`, and
`verifyBytes_oneShard_soundness_{v6_569,ep1Balanced,ep1UltraZk,ep1Fast}_imported_plain_field_base`.
`P3/KeyChecksImported.lean` restates them over `keyChecksPinnedImported pre vkBytes T false true`
(`verifyBytesPinned_soundness_imported_plain_field_base_checked`, binary, balanced, ultraZk; and
the binary `_tight_checked`) and `keyChecksOneShardImported pre vkBytes T false true`
(`verifyBytes_oneShard_soundness_imported_plain_field_base_checked`, all four presets). No
imported form of the knowledge theorems exists.

**The compact single-proof verifier.** `P3/VerifyBytesCompactSingleImportedField.lean` gives the
same for `Profile.verifyCompactSingleBytes`:
`verifyCompactSingleBytes_soundness_ep1{Balanced,UltraZk,Fast}_imported_plain_field_base[_tight]`,
concluding `OneShardStatementHoldsFieldPlainBase` (Goldilocks tables, every zero on every row in
`ZMod p`, the fixed columns equal to `T`, lookups balanced in the cubic extension) without
`oneShardBalanceKeyOk` and the statement checks. `P3/KeyChecksCompactSingle.lean` restates them
with `keyChecksOneShardImported pre vkBytes T false true` as the only hypothesis on the key, the
fixed traces and the profile
(`verifyCompactSingleBytes_soundness_ep1X_checked_plain_field_base[_tight]`), and gives the forms
for keys without fixed traces under `decodeKey vkBytes = some k` and
`keyChecksOneShardNoFixed pre k true`
(`verifyCompactSingleBytes_soundness_ep1X_noFixed_checked_plain_field_base[_tight]`).
`CertiFriTest/Stark/CompactChecked.lean` evaluates the checkers on the compact fixtures at the
three presets, and `Audit128/CompactCheckedFixtures.lean` instantiates the checked theorems
there. The checked theorems take no seed `s₀`: their statements do not mention it, and they
instantiate the theorems they restate at `default`.

**Canonical key decoders.** `P3/KeyCanonical.lean` and `P3/ZkKeyCanonical.lean` prove that the
key decoders accept only canonical encodings: `decodeKey b = some k → encodeKey k = b`
(`encodeKey_of_decodeKey`) and the same for `decodeZkKey` (`encodeZkKey_of_decodeZkKey`), so each
is injective on the bytes it accepts (`decodeKey_injective`, `decodeZkKey_injective`). The compact
verifiers read the key with the same decoders; their compact layout is derived from the decoded
key. A key is therefore identified by its bytes: two different byte strings never pass as the
same key.

(all four presets). `Audit128/KeyChecks.lean` pins their axioms and locks their statements;
`Audit128/Signatures.lean` locks (`#guard_msgs in #check @`) the full statement of the 112
byte-level soundness and knowledge theorems pinned in `Audit128/` and of `Key.pinned_cases` /
`Key.unpinned_cases`.

**Fixtures at the exact presets.** `multi-stark/tests/v6_byte_fixtures.rs` (`v6_hypothesis_fixtures`)
makes, from the two-circuit system with a fixed table, batches with claims and two batch messages
(a push and a pull that the batch needs to balance): `pinned_three_shard_messages` (binary, four
rows), `pinned_three_shard_balanced` and `pinned_three_shard_ultra` (three shards, `512` rows,
exactly `compact400KBBalanced` / `ultraCompact400KBZk`, final polynomial of `256` coefficients),
`unpinned_one_shard_{balanced,fast,ultra_keyed}` (one shard, `512` rows).
`CertiFriTest/Stark/PinnedPresetHypotheses.lean` and `OneShardPresetHypotheses.lean` evaluate
every hypothesis of the keyed, plain, base, knowledge and imported theorems at each fixture's
preset with bounds `⟨2^16, 64, 1024, 64, 2^36, 2^40⟩` (one shard: `shards = 1`) and the statement
checks on, one by one and through the checkers, and check that the verifier accepts the batch and
rejects changed proofs, claims, messages, keys and parameters. Every hypothesis holds on every
fixture, including `pinningOk` at `L = 8` and `L = 10` and `statementOk` on the messages; no
theorem's hypotheses are vacuous on these batches.

**Real keys.** The checkers evaluated (scratch file, not part of the build) on the `v7` keys of
three Ix programs, all pinned at the binary preset (`logBlowup 2`, `128` queries, query proof of
work `20`), with the bounds above and the fixed tables Ix dumps for them (three tables, `256 × 12`,
`65536 × 15`, `1024 × 3`):

| Check | IxVM (`ixvm-6cf1a6`, 247 circuits) | verifier (`stark-export-c71394`, 67) | aggregation (`stark-export-bfb46e`, 74) |
|---|---|---|---|
| `decodeKey`, `k.wireOk`, `(keyWith k default).check`, `toPinnedSystem` | true | true | true |
| `Preset.binary.friOk P` (`sys.fri = P.fri`) | true | true | true |
| `sys.admissible` | true | true | true |
| `pinningOk Goldilocks.order 3 5 P.bounds sys` | true | true | true |
| `mainWidthOk` | true | true | true |
| `constraintsPlainOk` | true | true | true |
| `fixedTraceOk sys T` (dumped tables) | true | true | true |
| root recomputed from `T` = key root; `keyWith k root = k` | true | true | true |
| `balanceKeyOk` (`systemArityOk`) | **false** (false) | **false** (false) | **false** (false) |
| `balanceKeyOk'` | true | true | true |
| `keyChecksPinned .binary k T false true` (field, plain) | true | true | true |
| `keyChecksPinnedImported .binary bytes T false true`: every hypothesis of `verifyBytesPinned_soundness_v6_569_imported_plain_field_base[_tight]` | true | true | true |
| `keyChecksPinned .binary k T true false` (integer balance) | false | false | false |
| `keyChecksPinnedImported .binary bytes T true true` | false | false | false |

The real keys pass every check of the field forms, including the recomputation of their root
from the fixed tables, but fail `balanceKeyOk`: their lookups are not all on channels of fixed
arity (`systemArityOk` is false). The integer-balance theorems therefore do not apply to them,
including `verifyBytesPinned_soundness_v6_569_imported_plain_base`. They satisfy every hypothesis
of the imported theorems with balance in the field,
`verifyBytesPinned_soundness_v6_569_imported_plain_field_base` and its `_tight` form (through
`verifyBytesPinned_soundness_imported_plain_field_base_checked`), which are about their key bytes
directly, and of the keyed field forms (`verifyBytesPinned_knowledgeField_keyed_unique_checked`).

**December 3 key exports.** The imported-key checks for plain constraints and
balance in the field also return `true` on the 247-circuit IxVM, 85-circuit
verifier and 97-circuit aggregation keys at the binary pinned preset. The
Rust and Lean key producers give identical bytes for each program. With
`S = 2^16`, one claim per shard, at most `2 S` messages, and the row budgets
of `scripts/KeyBalanceChecks.lean`, the bounds on total absolute sender
weight are respectively 763898910490929954, 636582425409141063 and
1782430791145241082. Twice each weight is below the Goldilocks
characteristic, the extra hypothesis of `intLift_eq_of_two_mul_lt`.

For the `stark-export-9819a39f` outer system the imported-key checks also
pass at Balanced, Compact and Fast, in both transparent and 32-byte hiding
modes, with one shard and one claim. Each check used the matching preset,
verified the key root against its fixed tables and had `balance = false`,
`plain = true`. The profile gates reject a changed query count, hiding mode
or pinning flag. All six keys have 85 circuits and 1,306 lookups, with 403
lookups lacking constant tags. The field result applies to these keys. Exact counting of original messages needs an additional encoding argument.

**What the field statement gives a consumer of these keys.** The keys fail the fixed-arity channel
check for two reasons: the same tag is sent at different arities, and the grouped lookups take their tag from columns
(`Σ s_i · t_i`), so their channel is not a constant of the key. The field statements
(`BatchStatementHoldsFieldPlainBase`, through `FieldWitnessPlain`) then give, for the extracted
tables:

* `Balanced` in `Fp3Model`: for every fingerprint polynomial `Σ m_i X^i`, the multiplicities of
  the lookup messages, claims and batch messages with that polynomial add up to zero in the cubic
  extension. A polynomial determines a message only up to trailing zeros (`Exec/Stark/TrailingZeros.lean`),
  so messages of different lengths that agree up to trailing zeros are counted together;
* when the batch messages have multiplicity `±1` (`messagesUnitOk`), an integer lift of the
  senders' multiplicities (claims, batch messages and the lookups the weight analysis bounds) of
  total absolute value at most `balanceWeight B sys` (`IntLift`; existence, not uniqueness, see
  above). With `balanceKeyOk'`, `FieldWitness.tableBalanceFp` and `FieldWitness.intBalancedTrim`
  turn these into integer counts per fingerprint polynomial, that is, per message up to trailing
  zeros, with the table receivers' multiplicities known only as field sums.

They do not give exact cancellation of the original variable-length messages: no theorem
concludes, for these keys, that every message sent with an integer multiplicity is received the
same number of times *as the same message of the same length*. `exactKeyOk` and `systemArityOk`
are the checks under which the statements do conclude that, and both fail here. A consumer that
needs message-level cancellation (for example, that each call of a function of arity `n` is
answered by a return of the same function with the same `n` arguments) has to supply an
injectivity argument about its own message encoding: that two messages its circuits can send or
receive that agree up to trailing zeros are equal (for instance, because the tag determines the
length, or because the last argument is never zero). That argument is about the program, not the
verifier, and is not proved here.

## The keyed pinned statement with variable arity (Endpoint 1)

`CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked`
and `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`
(`Proofs/CertiFriProofs/P3/VerifyBytesPinnedMultiKeyed.lean`; axiom pins in
`Audit128/Ep1Bytes.lean`) are the statement of "The keyed pinned statement" for the pinned
verifier that folds with variable arity (`Stark.verifyBatchPinned true`, chosen by
`Profile.verifyBatchPinned` when `P.multiArity`), at the two `EP1` presets:

| Theorem | FRI parameters | `θ`, `L` |
|---|---|---|
| `_ep1Balanced_keyed_checked` | `FriParams.compact400KBBalanced`: `logBlowup 4`, `58` queries, query proof of work `28`, `maxLogArity 3`, `logFinalPolyLen 8`, commit proof of work `0` | `77/256`, `8` |
| `_ep1UltraZk_keyed_checked` | `FriParams.ultraCompact400KBZk`: `logBlowup 4`, `55` queries, query proof of work `30`, `maxLogArity 3`, `logFinalPolyLen 8`, commit proof of work `0` | `37/128`, `10` |

The experiment, the event and the bound are those of the binary statement, word for word: with
`N = pinnedBatchQueries q S`, `N_T = fixedRootQueries`, `SQ = S · shardQueriesPinnedSponge`,
`c = S + 11`, `M₀ = (N_T + Q) + (N_T + N)`,

    (5 M₀ + SQ) / 2^128 + 3 (c M₀ + SQ + N_T)^2 / 2^257
      + (M₀ (M₀ − 1) + M₀) / 2^256 + (c M₀)(c M₀ + 1) / 2^257.

Hypotheses: `k₀.wireOk`, `(keyWith k₀ default).check`,
`(keyWith k₀ default).toPinnedSystem = some sys`, `fixedTraceOk sys T`, `System.admissible`,
`Admissible.pinningOk Goldilocks.order 3 L P.bounds` (`L = 8` or `10`), `Admissible.mainWidthOk`,
`balanceKeyOk Goldilocks.order P.bounds` (runnable key and key/profile checks); `P.fri` equal to
the preset and `P.statementChecks` (choice of profile); `∀ vk, (adv vk).QueryBound Q` (the model's
query bound). The key's FRI parameters, sizes, shapes, row budgets, the statement checks and the
pinning point are enforced by the verifier.

**Hiding.** `Profile.verifyBytesPinned` rejects every profile with `P.zk = true`, so the hiding
variant of the zero-knowledge profile is not reachable through the byte-level verifier; the
`ultraCompact400KBZk` theorem covers its FRI parameters on the ordinary (non-hiding) proof shape,
and for a hiding profile the event is empty.

**Why the binary round model covers variable arity.** A folding round of arity `2^a` absorbs one
commitment (and the commit witness when `commitPowBits ≠ 0`) and samples one folding challenge,
as a binary round does; the arities enter the transcript only in the final message
(`finalMessageMulti`: the `2^8` coefficients of the final polynomial as extension elements, then
one base element per round), whose kinds are those of the binary final message with
`R = (scheduleOfShape params shape).length` rounds. The query phase samples `numQueries` indices
of `logMaxHeight` bits as before. The grammar `pinnedGrammarM` (`P3/PinnedWalkMultiGrammar.lean`)
is therefore the binary grammar with `R` read from the canonical schedule of the opening shape,
which the grammar knows from rounds `0` and `3`; it has the three properties the generic coupling
reads (`pinnedGrammarM_props`). The walk (`P3/PinnedWalkMultiFri.lean`,
`P3/PinnedWalkMulti.lean`, `P3/PinnedWalkMultiFamily.lean`) is the binary walk with
`verifyClaimsFromTensorMultiArity_joint`; `ByteQueries.transcriptTailTensorMulti_eq` puts the
variable-arity transcript in the form `tailAfterSchedule` that the binary folding-round lemma
(`commitPhase_joint`) already handles for any `R`. The faithful computation, the query count and
the simulator's query bounds were already generic in the arity.

**Ideal model.** `soundness_pinnedFixed_compact400KBBalanced_checked_sq` and
`soundness_pinnedFixed_ultraCompact400KBZk_checked_sq` (`P3/GoldilocksExt3PinnedFixedMulti.lean`)
are `soundness_pinnedFixed_sq` with `multiArity = true` and the multi-arity Johnson PCS bounds
`rbrSound_pcsTensorPMulti_*` for every member `sys.withFixedCommit d`, per-round error
`(3/4)/2^128`.

The table evaluates the keyed byte-level bound above at `S = 1` and `S = 2^16`
and at `N_T = 0` and `N_T = 2^28`. In all four cases the leading contribution
is `5 Q / 2^128`, and the full polynomial gives the displayed `−log₂`
values rounded down to a tenth. At larger shard counts the values can be lower.

| Preset | `Q = 2^60` | `Q = 2^80` |
|---|---|---|
| `compact400KBBalanced` | 65.6 | 45.6 |
| `ultraCompact400KBZk` (non-hiding) | 65.6 | 45.6 |


## The unpinned byte-level statements with variable arity (Endpoint 1)

`Profile.verifyBytes` without stage-1 pinning for profiles that fold with variable arity
(`P.multiArity`, so `Profile.batchCheckOf` runs `Stark.verifyBatchTensorMultiArity`), at the
three 8-ary presets of the downstream prover (`maxLogArity 3`, `logFinalPolyLen 8`, commit proof
of work `0`):

| Preset | `logBlowup`, queries, query PoW | `θ`, `L` | height cap (enforced, `Key.toSystem`) |
|---|---|---|---|
| `FriParams.compact400KBBalanced` | `4`, `58`, `28` | `77/256`, `8` | `2^27` rows (the theorem allows `2^28`) |
| `FriParams.ultraCompact400KBZk` | `4`, `55`, `30` | `37/128`, `10` | `2^27` rows |
| `FriParams.compact400KBFast` | `4`, `62`, `24` | `79/256`, `8` | `2^27` rows (the theorem allows `2^28`) |

`FriParams.compact400KBFast` is defined in `CertiFri/MultiArityFast.lean`. Its query error is
`(79/256)^62 / 2^24 ≤ (3/4)/2^128` (`johnson_79_256_fast_le`), and the joint variable-arity PCS
bound `rbrSound_pcsTensorMultiJoint_compact400KBFast_full` reuses the curve-list constants of the
balanced preset (`Rmax 5`, `Lmax 33`, `LJ_ub 6`), which bound those of `θ = 79/256`.

**The pieces.** The grammar is `unpinnedGrammarWith multiTail` (`P3/UnpinnedWalkMulti.lean`):
the unpinned binary grammar whose opening rounds (`FriTail`) are those of the variable-arity
pinned grammar, `R = roundsM params shape` folding rounds read from the canonical schedule of the
opening shape, then `finalMessageMulti`. The walk `unpinnedM_walk` reuses `prefixU_joint`,
`mainChallenges_joint` and `verifyClaimsFromTensorMultiArity_joint`; the simulators are
`batchTranscriptSimulationM` / `batchTranscriptSimulationSqM` (key fixed in advance) and
`fixedBatchTranscriptSimulationSqM` (`P3/ByteLinkUnpinnedFixedMulti.lean`, generated key), each with
at most `S + 11` coordinate queries per byte-level query, at most `5` of them squeeze coordinates.
The ideal side for a generated key is `soundness_tensorFixedMulti_sq`
(`Exec/Stark/OneShardFamilyMulti.lean`, `Exec/Stark/OneShardFixedMulti.lean`), the argument of
`soundness_tensorFixed_sq` with `sdoomedTensorMultiJ1L` and the variable-arity joint PCS bound, and
its preset instances `soundness_tensorFixedMulti_*_checked_sq`.

**One shard: constraints, fixed columns and integer balance, generated key.**
`VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed`,
`_ep1UltraZk_keyed` (`P3/VerifyBytesUnpinnedMultiKeyed.lean`) and `_ep1Fast_keyed`
(`P3/UnpinnedMultiFast.lean`): the statement, event and bound of the binary one-shard keyed
statement (`verifyBytes_oneShard_soundness_v6_569_keyed`) word for word: conclusion
`OneShardStatementHolds starkModel sys T P.bounds pre`; with `N = byteBatchQueries q 1`,
`N_T = fixedRootQueries`, `SQ = shardQueriesPrunedSponge`, `c = 12`, `M₀ = (N_T + Q) + (N_T + N)`,

    (5 M₀ + SQ) / 2^128 + 3 (c M₀ + SQ + N_T)^2 / 2^257
      + (M₀ (M₀ − 1) + M₀) / 2^256 + c M₀ (c M₀ + 1) / 2^257.

| Hypothesis | Kind |
|---|---|
| `k₀.wireOk`, `(keyWith k₀ default).check`, `(keyWith k₀ default).toSystem = some sys` | key checks on the template, runnable, the same for every root |
| `fixedTraceOk sys T` | check of the fixed trace |
| `sys.admissible`, `Admissible.numericOk Goldilocks.order 3 L P.bounds sys` (`L = 8`, `10`, `8`), `oneShardBalanceKeyOk Goldilocks.order P.bounds sys` | key/profile checks (`Bool`) |
| trace height at most `2^27` | enforced by the verifier (`Key.toSystem`, see "The trace-height caps") |
| `P.bounds.shards = 1`, `P.fri` equal to the preset, `P.statementChecks` | choice of profile; the key's FRI parameters are enforced (`sys.fri = P.fri`), `P.multiArity` follows from `P.fri` |
| size bounds, shapes, statement checks, claims and messages | enforced by the verifier |
| `∀ vk, (adv vk).QueryBound Q` | model assumption: query bound |

**One shard, balance in the field: the forms that apply to real keys.** The channel check
`oneShardBalanceKeyOk` fails on keys whose circuits are grouped, and `P.statementChecks` is a
choice of profile; the following drop both, with the same bound
(`P3/VerifyBytesUnpinnedMultiField.lean`), for `X ∈ {Balanced, UltraZk, Fast}`:

| Theorem | Key | Conclusion | Extra hypothesis |
|---|---|---|---|
| `verifyBytes_oneShard_soundness_ep1X_keyed_field` | generated from `T` (`keyWith k₀ d`) | `OneShardStatementHoldsField` | — |
| `verifyBytes_oneShard_soundness_ep1X_keyed_plain_field` | generated from `T` | `OneShardStatementHoldsFieldPlain` | `Admissible.constraintsPlainOk sys` |
| `verifyBytes_oneShard_soundness_ep1X_noFixed_field` | no preprocessed index, given to the adversary | `OneShardStatementHoldsField` at `emptyTrace sys` | `sys.preprocessedIndices.all Option.isNone` |
| `verifyBytes_oneShard_soundness_ep1X_noFixed_plain_field` | no preprocessed index | `OneShardStatementHoldsFieldPlain` at `emptyTrace sys` | both |

Every key that passes `Key.check` and describes a system without pinning is of one of the two kinds
(`VerifyBytesUnpinnedNoFixed.Key.unpinned_cases`). Integer balance by fingerprint polynomial or up
to trailing zeros follows from the field statement under the weight check `oneShardBalanceKeyOk'`
and unit messages (`OneShardStatementHoldsField.tableBalanceFp`, `.intBalancedTrim`). The ideal
side is `soundness_tensorFixedMultiField_sq` and `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_sq`
(`Exec/Stark/OneShardFieldMulti.lean`) and their preset instances
(`P3/GoldilocksExt3OneShardFieldMulti.lean`). For a key without fixed traces `N_T = 0`. The
hypotheses: the key checks (`wireOk`, `check`, `toSystem`), `fixedTraceOk sys T` (keyed),
`sys.admissible`, `Admissible.numericOk Goldilocks.order 3 L P.bounds sys`, the height cap — all
runnable `Bool` checks or decidable inequalities on the key; `P.bounds.shards = 1` and `P.fri`
equal to the preset (choice of profile); the query bound of the model.

**Any number of shards: constraints only.** `UnpinnedWalk.verifyBytes_soundness_ep1Balanced_sq`,
`verifyBytes_soundness_ep1UltraZk_sq` (`P3/VerifyBytesUnpinnedMultiSound.lean`), key fixed in
advance, the statement of `verifyBytes_soundness_v6_569_sq` at `θ = 77/256` (`37/128`) with the
numeric check at `L = 8` (`10`), from the squeeze-charged variable-arity Johnson theorem
`soundness_verifyBatchTensorMultiArityPrunedSpongeJ_sq` (`Exec/Stark/SoundnessTensorMultiSq.lean`).
No lookup balance and no tie of the fixed columns to a key, for the reason given in "The unpinned
byte-level statements": the lookup challenges come before any column is fixed at a point.

**Hiding.** `Profile.verifyBytes` rejects every profile with `P.zk = true`; the
`ultraCompact400KBZk` theorems are about the ordinary (non-hiding) proof shape at its FRI
parameters, and for a hiding profile the event is empty.

**`TranscriptSimulationMultiArity`.** As stated in `P3/ByteLinkHybrid.lean` it is about
`verifyBatchMultiArityBoundedOf`, which bounds only the number of shards; with unbounded claim and
message counts an `observeNat n` with `n ≥ p` observes `n − p`, the first message is not determined
by its bytes, and no grammar parses round `0`. It is not proved and not needed: the simulator of
the check `Profile.verifyBytes` makes (`Profile.batchCheckOf`, size bounds before hashing) is
`batchTranscriptSimulationM`.

The table evaluates the byte-level bound above at `S = 1` for the one-shard
forms and `S = 2^16` for the constraint-only example. For `N_T = 0`
or `2^28`, the full bound has the same `−log₂` values rounded down to a tenth.

| Statement | `Q = 2^60` | `Q = 2^80` |
|---|---|---|
| one shard, keyed, `compact400KBBalanced` | 65.6 | 45.6 |
| one shard, keyed, `ultraCompact400KBZk` (non-hiding) | 65.6 | 45.6 |
| one shard, keyed, `compact400KBFast` | 65.6 | 45.6 |
| one shard, field forms (keyed, no fixed traces, plain), all three presets | 65.6 | 45.6 |
| constraints at `S = 2^16`, `compact400KBBalanced` / `ultraCompact400KBZk` | 65.6 | 45.6 |

## The trace-height caps

The one-shard Johnson bounds of the opening proof reach `128` bits only on
evaluation domains of bounded size: `logMaxHeight ≤ 31` at the binary `v6`
parameters (`rbrSound_pcsTensorJoint_johnson_v6_569_1024_full`) and at
`FriParams.ultraCompact400KBZk`, `≤ 32` at `compact400KBBalanced` and
`compact400KBFast` (`P3/GoldilocksExt3JohnsonLogup.lean`,
`P3/UnpinnedMultiFast.lean`). The ideal theorems carry this as
`sys.maxLogDegree + logBlowup ≤ 31` (or `≤ 32`).

With `maxLogDegree := twoAdicity − logBlowup` in `Key.toSystem` (the
earlier definition), every key the verifier accepts had
`maxLogDegree + logBlowup = 32`: the unpinned one-shard byte theorems at the
binary profile and at `ultraCompact400KBZk` assumed a cap that no decoded key
satisfied, and were vacuous.

| Profile | `logBlowup` | cap the theorem needs | cap enforced | where |
|---|---|---|---|---|
| binary `v6` (`128` queries, PoW `20`), unpinned | `2` | `2^29` rows | `2^29` | `Key.toSystem`, `Stark.shapeOk` |
| `compact400KBBalanced`, unpinned | `4` | `2^28` | `2^27` | same |
| `compact400KBFast`, unpinned | `4` | `2^28` | `2^27` | same |
| `ultraCompact400KBZk`, unpinned | `4` | `2^27` | `2^27` | same |
| every pinned profile | any | row budgets (`pinningOk`) | `2^(32 − logBlowup)` | `Key.toPinnedSystem`, row budgets |
| hiding (`verified128/hiding`) | `2`, `4` | `2^28`, `2^26` | same | `ZkKey.toSystem` |

**Enforcement.** One rule for every unpinned key: `Key.toSystem` builds the
system with `maxLogDegree := unpinnedMaxLogLdeHeight − logBlowup`
(`unpinnedMaxLogLdeHeight = 31`, `CertiFriP3/Wire.lean`), and the shape check
of the STARK verifier rejects every header with `k > maxLogDegree` or
`k + log₂ q > maxLogDegree`. `Key.toSystem_maxLogDegree` states the value;
`Profile.maxLogDegree` and `Profile.verifyBytes_maxLogDegree`
(`CertiFriP3/VerifyBytes.lean`) state it for an accepted key. The byte-level
theorems no longer take a height hypothesis: they derive it from `hks` and
`sys.fri = P.fri`. The ideal theorems keep theirs, now satisfied by every
unpinned key. Balanced and Fast are capped one level below what their theorem
allows, so that the rule is one constant rather than a table of presets.

**multi-stark.** `GoldilocksV6Config` without stage-1 pinning has
`max_log_degree() = V6_UNPINNED_MAX_LOG_LDE_HEIGHT − log_blowup`
(`v6_max_log_degree`, `src/types.rs`); with pinning it keeps
`TWO_ADICITY − log_blowup`. The prover refuses taller traces and the batch
verifier rejects them (`BatchShapeMismatch`), so Lean and Rust accept the
same proofs. Downstream, every place that recomputes the cap from the
parameters (`32 − logBlowup`) must use `31 − logBlowup` for unpinned keys.

**Raising the caps.** At `logMaxHeight = 32` the binary and UltraZk bounds
fail only the `α`-round inequality (`hα_exact`), by at most a factor of
two (it holds at `31`); a sharper bound on the tensor challenge count `Kmax` (now `32`) would
lift them to the natural `2^(32 − logBlowup)`. Not done.

### The quotient-domain bound is not a soundness check

For every active circuit with a trace of `2^k` rows, `Stark.shapeOk` checks
two bounds against `maxLogDegree`: the trace domain, `k ≤ maxLogDegree`, and
the quotient domain, `k + log₂ quotientDegree ≤ maxLogDegree`. The second is
what the honest prover needs: it evaluates the quotient on a domain of
`2^k · quotientDegree` points, then on its blown-up coset, before splitting it
into `quotientDegree` chunks of degree below `2^k`. Those domains must exist
in the two-adic subgroup the system supports (the two-adicity budget, 32 for
Goldilocks). The verifier never uses that domain. Each chunk is committed and
opened like a trace column, on the coset of `2^(k + logBlowup)` points, and
is read at `ζ` only, where the quotient is reassembled as
`∑ (ζ^(2^k))^i · chunk_i`. The FRI domains the soundness proofs need come
from the trace bound together with the key's admissibility
(`maxLogDegree + logBlowup` within the two-adicity and the Johnson caps
above).

The soundness theorems therefore hold without the quotient-domain bound.
`CertiFri/Stark/PinnedWeak.lean` parameterises the shape check by the
quotient-domain term: `shapeOkWith qlog` checks `k + qlog c ≤ maxLogDegree`,
`shapeOk` is `shapeOkWith quotientLog` (by `rfl`), and `shapeOkWeak`, which
checks `k ≤ maxLogDegree` in its place, is `shapeOkWith (fun _ => 0)`. The
pinned verifiers are parameterised the same way: `verifyBatchPinnedWith`,
`Profile.verifyBytesPinnedWith` (`CertiFriP3/VerifyBytesPinnedWeak.lean`),
and the weak entry points `verifyBatchPinnedWeak` and
`Profile.verifyBytesPinnedWeak`. The shipped definitions are unchanged.
Every lemma of the pinned soundness chain that reads the shape check or the
verifier is proved for every `qlog` (the theorems named `…With`). The
existing theorems are their instances at `quotientLog`, and
`P3/VerifyBytesPinnedWeak.lean` states the instances at `fun _ => 0`:
`verifyBytesPinnedWeak_soundness_v6_569_final`, `…_keyed_checked`,
`…_keyed_plain_field`, `…_keyed_plain_field_base_tight`, `…_noFixed`,
`…_noFixed_plain_field`, `…_noFixed_plain_field_base_tight` and
`…_imported_plain_field_base_tight_checked`, and
`P3/VerifyBytesPinnedWeakExtract.lean` states the knowledge-soundness forms
(`verifyBytesPinnedWeak_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`, the
simultaneous `…_sim_checked_unique_plain_field_base_tight` and the two-key forms). They have the
bounds and conclusions of the shipped theorems. `Exec/Stark/PinnedWeak.lean` proves that
a smaller quotient-domain term accepts more (`shapeOkWith_mono`,
`verifyBatchPinnedWith_mono`), so every batch the shipped verifier accepts is
accepted by the weak one. The weak statements are therefore the stronger
statements.

A downstream verifier that performs every other check of
`Profile.verifyBytesPinned` but checks only `k ≤ maxLogDegree` is
`Profile.verifyBytesPinnedWeak`, and has the soundness of the shipped
verifier. It also accepts headers, for example `k = 29` or `30` with
`quotientDegree ≥ 2` at `logBlowup = 2`, that the shipped prover does not
produce, because their quotient domain would exceed `maxLogDegree`.
Completeness is unaffected, since every honest proof passes both checks.

#### Unpinned one-shard batches and compact single proofs

`Profile.verifyBytesWeak` accepts bincode batches. Its checked soundness theorem
covers one shard at the binary, balanced, ultra-compact and fast presets.
`Profile.verifyCompactSingleBytesWeak` accepts compact single proofs at the
three EP1 presets, with a separate theorem for keys without fixed traces.
Both entry points use the transparent proof shape, including when the FRI
parameters are `ultraCompact400KBZk`. The hiding verifier uses its own
quotient-domain condition for the doubled domains.

For an imported key with fixed traces, the checked batch theorem takes
`P.keyChecksOneShardImported pre vkBytes T false true = true`. It checks the
unpinned one-shard profile, the system and numeric bounds for the preset,
plain constraints, and the commitment recomputed from the supplied fixed
traces `T`. The compact no-fixed theorem requires the key to decode and pass
`keyChecksOneShardNoFixed`. The witness has Goldilocks tables that satisfy
the constraints on every row, agree with the specified fixed columns, and
have field-balanced lookup messages by fingerprint. Exact-length integer
message balance needs the separate channel and multiplicity hypotheses.

The probability statement is in the classical keyed-byte random-oracle
experiment. The imported-key experiment generates its commitment by querying
that oracle. Evaluating the oracle-backed verifier at keyed BLAKE3 gives the
executable verdict. For one shard the usual bound is
`(5 M₀ + SQ) / 2^128 + 3 (12 M₀ + SQ + N_T)^2 / 2^257 + hybridLossCost (12 M₀) M₀`,
where `M₀ = Q + N + 2 N_T`, `N` bounds verifier queries, `N_T` bounds the
fixed-root computation, and `SQ` bounds the field-level verifier queries.
The tight forms use `tightBound 1 N_T N SQ Q W` under the same query and
transcript-load budgets as the shipped verifiers. Substituting the weak
shape check adds no error term. The 17 statements and their axioms are
locked in `Audit128/UnpinnedWeak.lean`.

`CertiFriTest/Stark/WeakBytes.lean` checks acceptance on all four unpinned
batch presets and six compact proofs, with and without fixed columns. It
also checks malformed inputs and the height boundary on the binary fixture.
The two circuits each have four trace rows. At `maxLogDegree = 2`, the weak
STARK verifier accepts and the shipped verifier rejects because one circuit
has two quotient chunks. At `3` both accept, and at `1` both reject.
These fixtures exercise the Lean verifier on Rust prover output. Applying the
bounds to another key requires its profile, its fixed traces where applicable,
and the corresponding key checks. A deployment with stage-1 pinning uses
the pinned theorems. A claim about a Rust or in-circuit verifier also requires
a link from its acceptance to the Lean entry point.

**The rule.** Every hypothesis of a headline theorem is either enforced by
the verifier (a check that fails closed on the bytes it reads) or evaluated
to `true` on a real fixture in `CertiFriTest/`. A hypothesis that is a
decidable property of the key or profile and has not been evaluated on a key
the verifier accepts does not count. `CertiFriTest/Stark/StatementHypotheses.lean`,
`FieldBalanceHypotheses.lean` (pinned) and `UnpinnedOneShardHypotheses.lean`
(unpinned one shard: `unpinned_one_shard` at the binary profile,
`ep1_ultra_one_shard` at `ultraCompact400KBZk`) are those evaluations.

## Simultaneous knowledge soundness

The keyed knowledge theorems bound one output of one adversary: the experiment
runs the verifier on that output, and the bound is the probability that it
accepts while the extracted witness is invalid. A consumer that verifies many
proofs (the nodes of a recursion or aggregation tree) composes them by a union
bound over node positions and loses `log₂ n` bits for `n` nodes. The
simultaneous theorems (`P3/VerifyBytesPinnedExtractSim.lean`,
`P3/SetupKeyedSim.lean`) bound one event of the final log instead, which covers
at once every node verified under the same profile and key.

**Scope.** Each simultaneous theorem fixes:

* one profile `P`, at the binary pinned preset of its hypotheses
  (`P.multiArity = false`, `logBlowup 2`, at least `128` queries, query proof
  of work `20`), with its bounds `P.bounds`;
* one key template `k₀`, its system `sys` and one fixed trace `T`. The
  attempts may name any digest `d`, but the logged check `fixedCheckOf P k₀
  sys T` accepts only when `d` is the root of the fixed matrices of `T` under
  the oracle, so every attempt the event counts is a verification under the
  one key `keyWith k₀ d` generated from `T`. The `_twoKey_` forms add the key
  generation for a second `(sys', T')` to the setup only; their event is still
  about `(k₀, sys, T)`.

Claims, messages and proofs vary freely between attempts. A verification
counts only when its whole oracle transcript is in the final log: the
check must run from `l` without a query that `l` does not answer. A
verification whose queries the computation under study did not make, in full,
is outside the event, whatever its outcome. A tree whose nodes are verified
under different keys or profiles (IxVM proofs, the recursive verifier,
aggregation, an outer layer) is covered only per (profile, key, fixed trace):
each is a separate instance of the theorem, and a bound for the whole tree
needs a separate composition argument over those instances (for example a
union bound over the distinct instances), which is not proved here. The
extracted witness (`extractBytes` through `pinnedSelect`) and the selected
attempt (`pickAttempt`) are classical selections (`Classical.choose`,
noncomputable definitions); no implementation of the extractor, polynomial-time
or otherwise, is proved to compute them (see "What is not provided" in
`Exec/Stark/ExtractPinned.lean`).

**Logged verification.** For the computation `verifyM` of `fixedCheckOf P k₀
sys T` that the theorems provide, `LogInvalidAccepted P k₀ verifyM Valid l`
says that the log `l` contains an accepted verification of some attempt whose
extracted witness is invalid. There are a digest `d` and a statement
`st = (claims, messages, proof)` such that:

* `Outcome (verifyM (d, pinnedBatchOf proof)) l true l`: the run of the check
  from `l` asks no query that `l` does not answer, and it accepts. The theorems
  do not run the verifier. The attempt counts only if the computation under
  study (the adversary, or the whole prover of a tree) made every query of
  its verification.
* Some oracle agreeing with `l` makes `verifyBytesPinnedOf` accept `st` on
  the key bytes `encodeKey (keyWith k₀ d)`. These are the checks that read no
  oracle beyond `fixedCheckOf`: the key, claims, messages and proof decode,
  the key's FRI parameters are the profile's, and the statement checks pass.
  `verifyM` does not include them. The extraction reads `sys.fri = P.fri` from
  them, and the base-field event implication reads the trace heights.
* `¬ Valid l d (pinnedBatchOf proof)`, for `ExtractedValidBytesField` or
  `ExtractedFieldPlainBaseValidBytes`.

**Statement.** `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base`
has the hypotheses of the keyed theorem
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`
(no new ones). For every byte-level computation `E` with at most `Q` queries,

    prob (fun _ l => LogInvalidAccepted P k₀ verifyM
        (ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569/1024)) l) E []
      ≤ (5 M₀ + SQ) / 2^128 + 3 (c M₀ + SQ + N_T)^2 / 2^257
        + (M₀ (M₀ − 1) + M₀) / 2^256 + c M₀ (c M₀ + 1) / 2^257,   M₀ = Q.

`E` is arbitrary, so the bound applies to every setup. After the key
generation for `T` (`afterSetup (keygenRoot sys T) adv`, `_sim_keyed_`), `M₀ =
N_T + Q`. After the key generation for `T'` followed by that for `T`
(`_sim_twoKey_`), `M₀ = (N_T' + N_T) + Q`. After any setup with `N_G` queries
(`_sim_afterSetup_`), `M₀ = N_G + Q`. This is the keyed expression with its
`M₀ = (N_T + Q) + (N_T + N)` replaced by the queries of the computation alone.
The verifier's `N` queries are charged only when the computation makes them.
The terms `SQ` and `N_T` inside `t₂` stay. In the proof, the field-level
experiment computes the root of `T` and runs the field-level verifier on one
attempt, which is chosen from the final byte-level log as a witness of the
event (`pickAttempt`). The transcript hybrid for events of the final log
(`ByteLinkHybrid.prob_le_hybridLossCost_log_all`) needs no byte-level verifier
run. The tight forms (`_tight`) replace `c M₀` with
`M = N_G (S + 1) + W + 9 M₀`, where `W` bounds the adversary's transcript load:
`(5 M₀ + SQ)/2^128 + 3 (M + SQ + N_T)^2/2^257 + hybridLossCost M M₀`.

**The per-output form is an instance.** The keyed experiment runs the
verifier on the output, so its final log answers that verification
(`logInvalidAccepted_of_byteExperiment`). As a computation it makes
`(N_T + Q) + (N_T + N)` queries, and at that count the simultaneous bound is
the keyed bound.
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_sim`
derives the keyed theorem this way.

**Bits for a tree.** The table assumes `q = 128`, fixed traces of `2^24` rows
and `S = 1` or `S = 2^16`; the bits are the same in both cases. A tree of `n`
nodes under the per-output bound costs `n · κ`. Under the simultaneous bound it
costs `κ` once, with `Q` counting every query of the whole prover, when all
`n` nodes are verifications under the one profile and key of the theorem
("Scope" above). `t₁` dominates. The bits are `−log₂` of the bound evaluated
exactly and rounded down (`128 − log₂(5 Q) = 65.68` and `45.68`); they are not
machine-checked.

| `Q` | one output | `n = 2^10`: per-output / simultaneous | `n = 2^20` | `n = 2^30` |
|---|---|---|---|---|
| `2^60` | 65.6 | 55.6 / 65.6 | 45.6 / 65.6 | 35.6 / 65.6 |
| `2^80` | 45.6 | 35.6 / 45.6 | 25.6 / 45.6 | 15.6 / 45.6 |

## Milestones

| # | Deliverable | Depends on | Acceptance |
|---|---|---|---|
| M0 | Merge PR #8 | — | downstream pin is a commit on `main` |
| M1 | `Profile`, `numericOk`, `batchCoveredOk`, `admissible`; `LookupsPlain` checker moved from Ix | M0 | instances restated over `Bool`; a test evaluates the checks on a `multi-stark` fixture key |
| M2 | Design A: query lemma at `δ = 3071/8192`, round bounds, concrete instance | M1 | literal-error STARK-with-lookups theorem at `(2, 160, 0, 20)` in `Audit128` |
| M3 | Generalised LogUp sum identity | M0 | existing `_lookups` theorems unchanged as corollaries |
| M4 | Design B: stage-1 projection, joint-witness theorem, balanced Endpoint 1 instance | M1, M3 | `β`, `γ` round errors are `L ·` the unique-decoding ones; one witness for both properties |
| M5 | Integer balance: per-entry weight, batch weight, message equality | M1 | target theorem states integer balance over the full batch item list |
| M6 | Hiding-shape verifier and soundness | M0 | shipped zero-knowledge vectors accepted; compact Endpoint 1 instance of M4 |
| M7 | Ideal-to-byte link with explicit error term | M0 | theorem relating byte-level acceptance to `batchTensorPrunedSpongeAccepts` |
| M8 | `Profile.verifyBytes` with claims, key and claims decoders specified | M1, M7 | downstream removes its duplicate verifier |
| M9 | `6 N ≤ 2^128` corollaries and `Profile.soundness` | M2 or M4, M5, M7, M8 | one theorem per profile |
| M10 | Costed proposal for design C | M4 | separate document |

After M0, M1, M3, M6 and M7 are independent of each other. M7 and M5 are on
every profile's path. M2 completes IxVM at the cost of 160 queries; M4 and M6
complete Endpoint 1 at its shipped parameters.

## Resolved while preparing the work packages

- **Challenge sampling (G6 item 3).** `CertiFriP3/Challenger.lean` samples a
  base element by rejection (`sampleBaseWith`, at most `rejectionFuel = 256`
  words) and fails closed when the fuel runs out; extension elements are
  three such samples. Conditional on success the element is exactly uniform,
  and failure makes the verifier reject. So the error term is zero for
  soundness. M7 has to prove exactly that: over a uniform byte stream the
  accepted sample is uniform on the field.
- **Design A starting point.** `P3/GoldilocksExt3Soundness.lean` already has
  `soundness_verifyBatchTensorPrunedSponge_lookups_digest32` for any `δ`
  with strict margin; the bound is `N' · starkErrTensor … δ + 3 N'² / (2|D|)`.
  M2 is: bound `starkErrTensor starkModel sys B (3071/8192)` by
  `(3/4)/2^128` under `numericOk`, then specialise.
- **Bounds.** `Bounds` has `shards`, `claims`, `messages`, `len`
  (`Exec/Stark/Preamble.lean`); `itemBound` and `lenBound` are defined there;
  `BoundsLE` is in `Exec/Stark/Encode.lean`.
- **Endpoint 1 circuit count.** The shrinker packs its definitions into one
  circuit only in its `pack_single_circuit` mode
  (`crates/stark-shrinker/src/circuit_merge.rs` downstream). Design B
  therefore states `sys.circuits.size = 1` and `B.shards = 1` as hypotheses,
  and applies only to keys built in that mode.
- **Stage-1 projection.** `ConstraintFailJ` quantifies over tuples of width
  `w12 c = pre + main + stage2`, and `projTuple` drops only the quotient. The
  projection to `pre + main` does not exist and is part of M4.

## Work packages

Each package is a branch off `4f563b7` in its own worktree. New material goes
in new files so packages do not collide; existing theorems are not edited.
Axiom pins go in a per-package file `Proofs/CertiFriProofs/Audit128/<Pkg>.lean`
in the style of `Audit128.lean`, to be folded into it on merge.

| Pkg | Milestones | New files (under `Proofs/CertiFriProofs/` unless noted) |
|---|---|---|
| `checkers` | M1 | `CertiFri/Stark/Admissible.lean` (executable, Mathlib-free); `Exec/Stark/AdmissibleSound.lean` |
| `ud160` | M2, digest corollaries of M9 | `P3/GoldilocksExt3Ud160.lean`; `P3/Digest32Budget.lean` |
| `johnson-lookups` | M3, M4 | `Exec/Stark/LookupsGeneral.lean`; `Exec/Stark/JohnsonLookups.lean`; `P3/GoldilocksExt3JohnsonLookups.lean` |
| `int-balance` | M5 | `Theory/Stark/BalanceWeight.lean`; `Exec/Stark/BalanceIntBatch.lean`; `Theory/Stark/{BalanceReceiver,LookupRoles,Booleanity,ChannelArity,FixedTable,SweepNodes}.lean`; `Exec/Stark/BalanceReceiverBatch.lean` |
| `hiding-shape` | M6 | `CertiFri/Stark/VerifierZk.lean` (executable); `Exec/Stark/ShapeZk.lean` |
| `byte-link` | M7 | `P3/EncodingInjective.lean`; `P3/ChallengerUniform.lean`; `P3/ByteOracle.lean`; `P3/ByteQueries.lean`; `P3/ByteFailClosed.lean`; `P3/ByteTranscript.lean`; `P3/ByteLink.lean`; `P3/ByteLinkSoundness.lean`; `P3/ByteLinkPinned.lean`; `Theory/Oracle/Relabel.lean` |
| `verify-bytes` | M8 | `CertiFriP3/Wire.lean`, `CertiFriP3/VerifyBytes.lean` (executable); `P3/WireRoundTrip.lean` |

M9's `Profile.soundness` and M10 wait for these to land and build.

## Corrections from the first implementation pass

The work packages were written without building `CertiFriProofs`. Files that
import only Mathlib, `CertiFri` or `CertiFriP3` were compile-checked; the rest
were not. The pass changed the design in the following places.

**G1, design A.** Bounding `pcsErrTensor` concretely needs two more size
hypotheses, `maxWidthBound sys 3 ≤ 2^32` and `maxOpeningsBound sys ≤ 2^32`,
and `sys.maxLogDegree ≤ 32`. The companion check `Admissible.openingOk`
computes all three; `soundness_verifyBatchTensorPrunedSponge{,_lookups}_ud160_checked`
(`P3/GoldilocksExt3Checked.lean`) take it with `admissible` and `numericOk`
at `L = 1` in place of every hypothesis on the system and the bounds. Constraint
soundness and lookup balance are separate theorems, each with the full
per-query bound; the target theorem needs either a combined event or a
union bound that doubles the error.

**G1, design B.** The plan holds. The `pre ++ main` projection lands in a
stage-1 ball with the same `θ` and degree bound, because those words never
read the stage-2 or quotient commitments. Delivered: the generalised sum
identity, the stage-1 ball and its size bound, both lookup-round events and
their fraction bounds, the deterministic joint-witness core
(`balanced_of_johnson`), the extended state function, and bad-log
probability bounds for both Endpoint 1 profiles. The headline is
`soundness_verifyBatchTensor{,MultiArity}PrunedSpongeJBL`
(`Exec/Stark/JohnsonLookupsSoundness.lean`), with one witness for constraint
satisfaction and balance, and concrete instances for both Endpoint 1
profiles. Beyond the hypotheses of the constraint-only Johnson theorems it
assumes `sys.circuits.size = 1`, `LookupsPlain` for that circuit,
`(2 : K) ≠ 0`, and `B.shards = 1`. It covers the batch verifier only. The
`_checked` forms of the two instances (`P3/GoldilocksExt3Checked.lean`)
replace every hypothesis on the system and the bounds by `admissible`,
`numericOk` (whose lookup rounds carry the factor `L`) and `singleOk` (one
circuit, one shard); the `_digest32` corollaries (`P3/Digest32Budget.lean`)
and their `_checked` forms give `≤ N' / 2^128` under `6 N' ≤ 2^128`. The
instances for `ultraCompact400KBZk` apply its FRI parameters to the
non-hiding proof shape; acceptance by the hiding-shape verifier is not
covered (G5).

**G4, integer balance.** The per-entry weight plan covers senders only.
Table receivers use a prover-chosen main-trace column as the multiplicity
(`m(0)` in tables, `var(0)` in `u32_add` and `blake3` in `multi-stark`), so
no weight bound holds for them. The receiver argument is now proved
(`Theory/Stark/BalanceReceiver.lean`). With senders `S` lifted to integers
whose absolute values add up to less than `p`, and receivers `T` with any
multiplicities in the field, field balance of `S ++ T` gives
`TableBalanceBy key S T`: every key the senders use with a nonzero net
integer multiplicity is the key of a receiver's message (membership), and the
receivers of one key have multiplicities adding up to minus the image of that
net multiplicity (counting). When the receivers' keys are pairwise distinct,
each receiver's multiplicity is the image of minus the net sender count of
its entry, and `S` followed by those integers is balanced over the integers
(`TableBalanceBy.intBalancedBy_of_nodup`). When an entry repeats across rows
only the sum over its rows is determined, and the individual multiplicities
need not be images of integers: the counting statement is all that holds.
Messages are lifted from fingerprints to lists by `HasArity`
(`TableBalanceBy.id_of_injOn`).

At the batch: `LookupRoles.lean` classifies lookups (`lookupRecv`: a receiver
unless the weight analysis bounds the multiplicity), tags the messages of a
batch (`batchMsgsT`) and bounds the senders by `batchWeight`;
`Exec/Stark/BalanceReceiverBatch.lean` gives `tableBalance_allItems_of_checks`
and `tableBalance_of_batchLookupsBalanced` for `allItems`, and
`tableBalance_itemsJ_of_checks` for the joint witness of the Johnson theorems.
Booleanity is derived from zeros `c * (c - 1)`, `(c - 1) * c` or `c * c - c`
(`Booleanity.lean`, `boolZeroCols`), with the connection to `ConstraintFail`
and `CircCFail`. Arity is checked by `systemArityOk` and `preambleArityOk`
(channel tag as a constant first argument, `ChannelArity.lean`). A table on
the fixed trace has a distinctness check over the key's fixed trace values
(`fixedTableOk`, `FixedTable.lean`). Selectors are excluded from the
checkable multiplicities: on the trace rows `isFirstRow` is `n` or `0`,
`isLastRow` is `n * g` or `0`, `isTransition` is `g ^ r - g⁻¹`, and
multi-stark's compiler rejects selectors in lookups.

Still to be supplied by a system: `itemWeightBound < p`; the bounds on the
preamble messages; for the distinct-entry conclusions, distinctness of the
receivers' messages across the whole batch (a table active in two shards
repeats its entries); for a fixed table, that the decoded fixed columns are
the images of the key's fixed trace (a property of the key commitment, not
proved); for a main-trace table, distinctness forced by the circuit's own
constraints, for which there is no check.

**G5, hiding shape.** A Lean verifier for the hiding shape exists
(`CertiFri/Stark/VerifierZk.lean`), with a `hidingMmcs` wrapper for salted
leaves. With one active circuit the check at `ζ` reduces to the non-hiding
identity for `System.hidingView`. Proved for one active circuit, in the
Johnson regime, multi-arity (`docs/hiding-shape-soundness.md`):

- the hiding Johnson balls (degree `2 ^ (k + 1)`, coset `2 ^ (k + 1 + lb)`),
  the `α` and `ζ` rounds and the coset round
  (`Exec/Stark/JohnsonZk.lean`), with the Johnson list bound shared with the
  ordinary shape (`exists_wordBallFinset`);
- the link `claimsFail_of_zetaFailJZk`: accepted hiding checks and a failing
  `ζ` check make the hiding opening claims fail;
- the hiding state function `sdoomedTensorMultiJLZk`, its round errors
  (`ζ` round `L · zetaBoundZk / |K| + cosetBoundZk / |K|`), the bad-log bound
  `prob_not_goodLogTensorMultiSpongeJZk_le`, and `good_of_sdoomedTensorMultiJLZk`
  (`Exec/Stark/StateZk.lean`); the PCS rounds are the shape-generic theorems
  at `hidingShape`;
- the `GoldilocksExt3` instance for `ultraCompact400KBZk` with per-query error
  `(3 / 4) / 2 ^ 128` under `4 · 2 ^ 128 · (10 · zetaBoundZk + cosetBoundZk) ≤ 3 p ^ 3`
  (`P3/GoldilocksExt3JohnsonStarkZk.lean`);
- binding of `hidingMmcs (prunedMmcs H)` (`hidingMmcs_prunedMmcs_binding`).

The end-to-end statements about `verifyBatchTensorMultiArityZk` and
`verifyTensorMultiArityZk` against the oracle, with salted leaves, more than
one active circuit and lookup balance for one shard, are proved; the byte-level
verifiers for hiding profiles are `Profile.verifyBytesZk`,
`Profile.verifyBytesZkSingle` and `Profile.verifyCompactZkBytes` (see
`docs/hiding-shape-soundness.md`).

**G6, byte link.** The link is stated for both verifiers. Its
deterministic parts, the probability and the loss accounting are proved; the
transcript simulator is not (item 7).

1. **Leaf queries.** Done. The ideal hasher of the folding rounds hashes the
   base coordinates of a row (`friHasher`), as the code does; the compiled
   model hashes a folding row as the coordinates of its values and reads it
   back by recombining them (`Compiled.Params.encRow`, `entryDec`), and the
   field model carries the coordinates (`FieldModel.leafEnc`, `leafDec`,
   `leafEnc_ext`). One field-level oracle reproduces both byte hashers for
   every byte oracle (`induced_hashers`). A row-kind tag on the ideal query
   would not have done it (a base row of length `3k` and an extension row of
   length `k` with the same coordinates are one byte input), nor a role
   argument (which matrices share a height depends on the prover's `active`
   and `logDegrees`). No change to the hasher format was needed:
   coordinates are injective, so Merkle binding to coordinate rows is binding
   to rows of values.
2. **Transcript.** Proved (`P3/ByteTranscript.lean`): the encoding of
   observations is prefix-free for fixed kinds, a hash input
   `d ++ bytes(m)` determines `d` and `m`, chains of transcript hashes of
   equal length and kinds ending in the same digest are equal in a log
   without a digest collision (`ByteChain.unique`), and a byte-level
   experiment of `N` queries has such a collision with probability at most
   `N(N-1)/2^257`. The kinds of the STARK and FRI messages are functions of
   the key and of sizes in the proof (`batchFirstMessage_kinds`, ...); the
   batch preamble is self-delimiting except for the activation bitmaps. Not
   proved: the transcript simulator these feed (item 7).
3. **Query count.** Proved (`P3/ByteQueries.lean`): the byte verifiers of
   batches of at most `S` shards, binary and multi-arity, are computed with
   at most `byteBatchQueries q S = 2·768 + S·(50721 + 6985 q)` queries,
   `q = numQueries`. The transcript term charges one hash per sampled word,
   so 256 per base element and 768 per extension element; this exceeds the
   sponge steps the field-level experiment charges, so the obligation is
   restated with the byte count. The verifier does not bound the number of
   shards; the counted verifier is `verifyBatchBoundedOf S`, which rejects
   more than `S` headers first, as `verifyBytes` does.
4. **Fail-closed.** Proved (`P3/ByteFailClosed.lean`): from a state that is
   not exhausted, both verifiers give the same verdict with a challenger in
   which a failed sample is absorbing, and with that challenger a failure in
   the lookup, constraint, batching or folding challenges makes the batch,
   the shard or the opening proof reject.
5. **Multi-arity.** `ByteLinkObligationMultiArity` states the link for
   `verifyBatchTensorMultiArity`.
6. **Composition.** `P3/ByteLinkSoundness.lean` composes the obligations with
   the 160-query unique-decoding, the Johnson and the joint-witness theorems:
   the byte-level error is the field-level error at `Q' Q + S · shardQueries`
   plus `ε Q`. `Profile.verifyBytesOf_keyedDigest` identifies
   `verifyBytes` with the byte verifier at keyed BLAKE3, and
   `verifyBytes_soundness_of_link` is the random-oracle statement for it;
   nothing is proved about BLAKE3.
7. **Hybrid.** Proved from a transcript simulator (`P3/ByteLinkHybrid.lean`):
   stateful simulation with exact distribution
   (`Theory/Oracle/Simulate.lean`), the byte-log bad event `TranscriptBad` at
   `(Q + N)(Q + N - 1) / 2^256`, the field-log bad event `SpongeBad s₀` at
   `M (M + 1) / 2^257`, and the three links
   `byteLinkObligation_of_simulation`,
   `byteLinkObligationMultiArity_of_simulation`,
   `byteLinkObligationPinned_of_simulation`, with `Q' Q = M = c · (Q + N)`.
   The pinned query count is proved (`pinnedQueryCount`,
   `N = 2304 + S · (50721 + 6985 q)`). `PinnedTranscriptSimulation` is
   proved ("G6: the transcript simulator"); `TranscriptSimulation` and
   `TranscriptSimulationMultiArity` are not.

Sampling is exact, as claimed.

**G7, byte verifier.** `Profile.verifyBytes` exists, with decoders that fail
closed. `Profile` and `BatchBounds` have one definition
(`CertiFri/Stark/Admissible.lean`), with the FRI parameters, the bounds, `L`,
`zk` and `rejectInactivePreprocessed`.

`CertiFriTest/Stark/V6Bytes.lean` runs it on five `v6` batch fixtures written
by the Rust prover (`CertiFriTest/vectors/stark/v6-bytes`, taken from Ix's
`Tests/Fixtures/MultiStark`): one and two circuits, with and without a fixed
table, one and two shards, batch messages. For each, under a profile with the
key's FRI parameters and the batch's sizes as bounds, the verifier accepts,
and rejects after a flipped byte of the proof (four positions), of the claims
(two) or of the key, a truncated proof, one shard fewer in the bounds, a
shorter length bound, another query count, or a hiding profile. On every key
`admissible`, `numericOk` at `L = 1` and `openingOk` are `true`; `singleOk`
is `true` only for the one-circuit, one-shard fixture. Proofs of a fixed
table at another height are rejected. The fixtures fold by two with `77`
queries and `10` bits of query grinding, so they exercise the decoders and the
binary-folding verifier, not the Endpoint 1 profiles (8-ary folding,
`verifyBatchTensorMultiArity`) or any parameters with a 128-bit theorem.

The byte-level verifiers accept the canonical encodings multi-stark's
verifier accepts and no others. A grinding witness at zero grinding bits is
not absorbed, as in Plonky3, so the STARK verifier alone accepts any value of
it; the byte-level verifiers require it to be zero
(`Profile.powWitnessesCanonical`, in `Profile.preambleChecks`), as multi-stark
(`pow_witnesses_admissible`) and Ix do. The fixed-trace openings of a key
without fixed traces are absent; the decoder rejects a present but empty round
(`Wire.preprocessedRound`), as multi-stark's verifier does. The fixtures under
`noncanonical/` exercise both. One difference from Ix's verifier shows up on
the fixtures. A batch with an inactive circuit that has a fixed
trace (the second shard of `two_shard`) is accepted, as by the Rust verifier;
Ix rejects it. A profile can ask for Ix's behaviour with
`rejectInactivePreprocessed := true` (default `false`): `verifyBytes` then
checks `Admissible.fixedActiveOk` on the preamble before verifying, and
`Profile.verifyBytes_fixedActive` states that every accepted batch activates,
in every shard, every circuit with a fixed trace. The test covers both
settings on `two_shard`.

**Zero-knowledge model.** `SoundnessZk.minZkLogDegree` now takes the folding
arity and is the floor of `min_zk_log_degree` and of the Lean verifier,
`log₂ next_pow2(Q · 2 ^ max(a, 1) + 2 D)`. The `lb = 4, q = 58` profile, which
is 8-ary, needs `log N ≥ 9`, not 7. The HVZK theorems need a higher floor than
the verifier enforces: every opened point and its successor are blinded, so
they assume `2 · Q · 2 ^ a + 2 ≤ N` (`log N ≥ 10` for the compact profile),
or `Q · 2 ^ a + 2 ≤ N` for query sets closed under the trace generator
(`_logN9`). The model has one randomizer and one trace height; the prover
commits at least four randomizer columns and allows a height per circuit.

**Direction.** Soundness theorems here are about the Lean verifier. For them
to apply, the Lean verifier must be the one deployed: natively through
`verifyBytes`, and in-circuit by compiling the same source. The Rust
verifier then matters only for completeness. Zero knowledge remains a claim
about the Rust prover.

## Open questions

1. Is 25% more queries acceptable for IxVM, or is design C worth its
   protocol change? Keeping 128 queries without C is not an option for
   batches of more than about 64 shards
   (`docs/multi-circuit-johnson-balance.md`).
2. Is the shipped Endpoint 1 batch always one shard, so `B.shards = 1`
   rejects no honest proof?
3. Which syntactic class of multiplicity expressions covers the systems in
   use, so the per-entry weight bound can be checked and not proved per
   system?
4. Can the kernel evaluate `keyOk` on a real IxVM key in reasonable time?
5. Under design C, do IxVM's shapes stay inside `kCol + kOpen ≤ 32` with the
   extra opening point?

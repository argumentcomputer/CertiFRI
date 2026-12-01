# Lookup balance across circuits and shards in the Johnson regime

Status: analysis, 2026-11-30. Branch `verified128/multi-circuit`.

Profile under study: the multi-circuit profile (IxVM, recursion, aggregation),
`logBlowup = 2` (rate `ρ = 1/4`), 128 queries, 20 proof-of-work bits, agreement
`θ = 569/1024`, Johnson list bound `L = 5`, over the cubic Goldilocks extension
`K` with `|K| = p³ ≈ 2^192`. Verifier: `verifyBatchTensor`
(`CertiFri/Stark/Verifier.lean`).

## Summary

The statement "cross-circuit, cross-shard lookup balance holds with error
`(3/4)/2^128` per query" is **false for the protocol as it stands**, for
batches of more than about 64 shards. There is an attack of cost about
`2^114.5` oracle queries (with about `2^64` offline work) that makes the
verifier accept a batch for which no choice of one Johnson-ball member per
(shard, circuit) is both constraint-satisfying and balanced. The cost is set
by unique decoding: each shard used by the attacker must pass its FRI queries
at agreement `5/8`, which costs `2^20 · (8/5)^128 = 2^106.8`, and about `2^8`
such shards give the attacker enough freedom to solve a subset-sum over `K`
after seeing `β, γ`. The unique-decoding level of this profile is
`2^-106.8` per query, the target `2^-128.4`; the attack sits at about
`2^-114.5`, between them.

Within **one shard** the picture is different: all matrices of a shard share
one set of FRI query positions, so the attacker's freedom is bounded by the
Johnson list of the shard taken jointly (at most `L = 5`), not `L^circuits`.
This is proved: the joint ball of a shard (one agreement set across circuits
and heights, `Theory/PcsRbrTensorJoint.lean`, `Exec/Stark/JohnsonShardBall.lean`)
gives the unpinned verifier a 128-bit bound for one shard with any number of
circuits at all three parameter sets, lookup rounds paying the factor `L`
(`soundness_verifyBatchTensor{,MultiArity}PrunedSpongeJ1_*`). Proofs of one
shard of a multi-circuit system therefore do not need pinning (§9); pinned
proofs of one shard remain covered as well.

Design C (an out-of-domain sample `z₀` after the stage-1 commitments, with the
stage-1 matrices opened at `z₀` before `β`) removes the exponential factor:
the selection is pinned except with probability
`P · C(L,2) · 2^k / |K|` for `P` pairs, additive over pairs. The pinning lemma
and the abstract round-by-round statement are proved in
`Proofs/CertiFriProofs/Exec/Stark/JohnsonPinning.lean`.

Rigorous vs heuristic in the attack: the two-codeword construction, the
query-phase passing probability, the per-shard independence of FRI queries and
the "no selection is balanced" property are rigorous. That a solution of the
subset-sum exists and is found by a generalized-birthday algorithm in the
stated time is the standard heuristic that the per-shard differences behave
like independent uniform elements of `K`.

## 1. What the verifier shares and where it forks

Read off `verifyBatchTensor`:

1. `batchFirstMessage` absorbs the system shape, the fixed commitment, **every
   shard's header** (activation bitmap, stage-1 commitment, log heights,
   claims) and the batch messages.
2. `lookupChallenges` squeezes `β` and `γ` once. These are shared.
3. For each shard `i`, `shardOkTensor` runs from the shared state after
   absorbing `observeNat i`: `mainChallenges` absorbs **that shard's**
   stage-2 commitment and intermediate accumulators, squeezes `α`, absorbs the
   quotient commitment, squeezes `ζ`; then `verifyClaimsFromTensor` runs the
   opening proof of that shard from that state (FRI folding challenges,
   proof of work, query indices).
4. The final check is `Σ_i residual(proof_i) + messagesAccumulator = 0`, with
   each shard's first circuit entered with the lookup sum of its claims.

Consequences.

* **Per-shard transcripts fork after `β, γ`.** Everything a shard's FRI
  queries depend on, beyond the shared prefix, is that shard's own stage-2
  commitment, accumulators, quotient commitment, FRI commitments and PoW
  witness. An attacker can therefore grind shards one at a time; costs add
  across shards, they do not multiply.
* **Within a shard, query positions are shared.** One opening proof per shard
  batches every matrix of the shard (stage 1, stage 2, quotient, fixed). The
  query index is sampled once at the largest height and shifted
  (`index >>> j`) for each lower level (`reducedOpeningsTensor`,
  `CertiFri/Verifier.lean`). A query passes only if its position lies in the
  agreement set of every opened matrix, lifted to the largest domain.
* **Nothing between the stage-1 commitments and `β` pins a codeword.** The
  accumulators are absorbed after `β, γ`, in each shard's fork. The only
  binding before `β` is the Merkle root of each stage-1 matrix.

## 2. How close can one word be to two codewords?

Codewords here are evaluations of polynomials of degree at most `2^k` on a
coset of size `n = 2^{k+2}`. Two distinct such codewords agree on at most
`2^k = ρn` points. If a word `w` agrees with `c₀` on `A₀` and with `c₁` on
`A₁`, then `A₀ ∩ A₁ ⊆ {c₀ = c₁}`, so

    |A₀| + |A₁| ≤ n + |A₀ ∩ A₁| ≤ (1 + ρ) n.

Hence `min(|A₀|, |A₁|) ≤ (1 + ρ)/2 · n = 5n/8`, the unique-decoding agreement,
and this is attained: take `c₁ = c₀ + λ·Z` with `Z` of degree `2^k` vanishing
on a set `A` of `2^k` coset points, split the complement of `A` into halves
`X₀, X₁`, and let `w` be `c₀` on `A ∪ X₀` and `c₁` on `X₁`. Then `w` agrees
with each of `c₀, c₁` on exactly `5n/8 > θ n`, so both are in the Johnson ball
of `w` (`θ = 0.5557`). Asymmetric splits trade agreements:
`|A₀| = θ n` allows `|A₁| = (1 − θ + ρ) n = 0.694 n`.

With `m` codewords at common agreement `a`, the agreement sets are pairwise
`ρ`-intersecting, and the Cauchy–Schwarz (Johnson) argument on the
indicator sum gives `m ≤ (a − ρ)/(a² − ρ)`: `m ≤ 5` at `a = θ`, `m ≤ 2` at
`a = 5/8`. Three codewords force `a ≤ (1 + 3ρ)/3 = 7/12` by inclusion–exclusion
(`3a − 3ρ ≤ 1`), so a three-way choice costs `2^20 · (12/7)^128 = 2^119.5` per
shard for `log₂ 3` bits: worse per bit than two-way choices at `5/8`.

## 3. Passing the query phase with a chosen codeword

Suppose shard `s` has committed `w` as above and, after `β, γ`, the attacker
decides that the shard follows `c_b`. It computes the stage-2 trace, the
accumulators and the quotient honestly from `c_b`, claims `c_b(ζ)` and
`c_b(ζ g)`, and runs the commit phase of FRI honestly on the low-degree
DEEP combination built from `c_b`. The constraint check at `ζ` passes, and a
query at position `x` passes exactly when `x` (shifted to each matrix's
height) lies in `A_b`: there the opened leaf equals `c_b(x)`, the reduced
opening equals the honest DEEP value, and the first fold uses the sibling from
the honest commit-phase layer. Off `A_b` the reduced opening differs from the
honest one and the fold check fails.

So with 128 queries the passing probability is exactly `(|A_b|/n)^128`; at
`5/8` that is `2^-86.79`. Fresh query positions cost one proof-of-work
witness, `2^20` queries in expectation, so passing costs about
`2^20 · (8/5)^128 = 2^106.8` queries per shard. This is rigorous, given that
query indices are uniform (exact, see the design document's note on
`sampleBaseWith`).

Within a shard, several circuits do not help: a query must lie in the
intersection of the chosen circuits' agreement sets, and selections that
differ at some circuit have joint agreement sets intersecting in at most
`ρn`. The selections of one shard that pass at joint agreement `a` therefore
number at most `(a − ρ)/(a² − ρ)`, the Johnson bound of §2: the shard's
freedom is one bit at `a = 5/8`, `log₂ 5` bits at `a = θ`, whatever the number
of circuits.

## 4. Turning freedom into balance: a subset-sum over shards

Fix a system with a circuit that has a column constrained only through its
lookups (for example a table's multiplicity column, which `multi-stark`
receivers take from the main trace; see G4 in the design document). Use the
difference `λ·Z` of §2 in that column: both traces satisfy every constraint,
and they send the same messages with multiplicities that differ by
`λ·Z(h)` on row `h`. In each attacking shard `s` the two choices contribute
lookup sums `v_{s,0}(β,γ)` and `v_{s,1}(β,γ)`; write
`Δ_s = v_{s,1} − v_{s,0}`.

Add a public claim `m*` that no circuit can send. Then **no selection is
balanced**: the fingerprint of `m*` has net multiplicity one in every
selection. This is rigorous. The verifier's sum check holds for selection
`b ∈ {0,1}^S` exactly when

    Σ_s b_s Δ_s = t,   t = −(baseline sum) − 1/(β + fp(m*)),

an equation in `K ≅ F_p³`, `|K| ≈ 2^192`. After `β, γ` are drawn the attacker
solves it, then grinds each shard to pass with its chosen codeword.

Shards needed. A random instance has about `2^{S − 192}` solutions.

* `S ≈ 256`: solutions exist; a 4-list generalized-birthday search (64 shards
  per list, lists of `2^64` sums, matching 64 bits per level) finds one with
  about `2^64` offline work and memory. Oracle cost:
  `256 · 2^106.8 ≈ 2^114.8`.
* `S ≈ 1024`: 32 lists of `2^32`, offline about `2^37`; oracle cost
  `2^116.8`.
* Counting oracle queries only, the attacker can trade shards for
  re-drawing `β, γ` (a fresh batch message costs a few queries): the total
  `2^{192−S} + S · 2^106.8` is minimal near `S = 90`, at about `2^113.3`, but
  each re-draw needs a fresh subset-sum, so the real cost is far higher.

The heuristic step is that the `Δ_s(β,γ)` behave as independent uniform
elements of `K`; generalized-birthday algorithms over `Z_p` (matching on
leading digits) are standard and the instance is far denser than needed.

Requirements on the batch: about 70 or more shards allowed by the verifier;
below about 64 shards the attack costs at least `2^{192 − S} > 2^128`.

## 5. Accumulators and the cross-shard check

Within a shard the stage-2 constraints force the outgoing accumulator of each
circuit to be the incoming one plus the lookup sum of the codeword the shard
follows (`lookupSum_of_forall_not_circCFail`), so each shard's residual is
determined by its choice: `r_s = claims_s + v_{s,b_s}`. The claimed
accumulators are absorbed after `β, γ`, in the shard's fork; they cannot bind
a choice before `β`. The cross-shard check is the single equation
`Σ_s r_s + messages = 0`: one equation over `K`, which is exactly the
subset-sum of §4. Nothing else in the protocol constrains the selection.

## 6. Conclusion for Part 1

| Quantity | Value (log₂ per query) |
|---|---|
| Target `(3/4)/2^128` | −128.4 |
| Johnson constraint soundness, `θ^128 / 2^20` | −128.5 |
| Unique-decoding query error, `(5/8)^128 / 2^20` | −106.8 |
| Attack on cross-shard balance, 256 shards | about −114.8 (heuristic) |
| Union bound over selections, `γ` round `L^P · 2 · itemBound · lenBound / |K|` (proved) | below −128.4 only for `P ≤ 7` pairs, with `itemBound · lenBound ≈ 2^45` (§9) |

* Cross-shard balance at the 128-bit level is not achievable with this
  protocol and these parameters once the verifier admits more than about 64
  shards. The true per-query error lies between about `2^-114.8` and the
  unique-decoding level `2^-106.8`.
* Cross-circuit balance within one shard is plausibly true with a factor `L`
  (joint Johnson list of the shard). The proof would need the PCS layer to
  produce one agreement set for all matrices of a shard on the lifted domain;
  the present `ClaimsFail` gives a common set per height level only, and the
  constraint events are stated per circuit.
* The cheapest sound alternatives: design A (160 queries, unique decoding,
  `2^-128.45`), or design C (one extra out-of-domain sample before `β`).

## 7. Design C: what is proved

File `Proofs/CertiFriProofs/Exec/Stark/JohnsonPinning.lean`, axioms pinned in
`Proofs/CertiFriProofs/Audit128/JohnsonPinning.lean`.

The pinning lemma.

* `fractionLE_pinFails`: a set of at most `L` tuples of polynomials of degree
  at most `d` has two distinct members agreeing at `z` on every coordinate for
  at most a fraction `C(L,2) · d / |K|` of the `z`.
* `card_pinned_le_one`, `eq_of_not_pinFails`: outside that fraction, the
  claimed vector at `z` determines at most one member.
* `fractionLE_pinFail1`: the same for the stage-1 ball of one active circuit
  (`InBall1`), at `d = 2^k`.
* `fractionLE_pinFailBatch`: the union over every (shard, circuit) pair of a
  preamble within the row budget `rows` (`RowBudgetOk`), additive, each pair
  of trace height `2^k` contributing `C(L,2) · 2^k / |K|`:
  `C(L,2) · rows / |K|`, where the trace heights of the pairs sum to at most
  `rows` (`sum_shardPairs_eq_preambleRows`).

The rounds of the variant (state function `PinnedDoomed`, challenges `z₀`,
`β`, `γ`; claimed values `y` sent after `z₀`):

* `fractionLE_pinnedDoomed_zero`: round `z₀`, the error above.
* `fractionLE_pinnedDoomed_one{,_bounds}`: round `β`, `2 · rowItemBound / |K|`,
  for every `y`, with `rowItemBound = shards · claims + lookupRows + messages`
  the number of lookup messages of a batch within the row budget
  `lookupRows` (`length_batchItemsJ_le_rows`).
* `fractionLE_pinnedDoomed_two{,_bounds}`: round `γ`,
  `2 · rowItemBound · lenBound / |K|`.
* `balanced_of_pinned_johnson`: if each pair's tuple lies in its Johnson ball,
  satisfies every constraint, and its stage-1 projection matches the claimed
  values at `z₀`, the pinned state survived the three rounds and the
  verifier's accumulator checks pass, then the messages of the whole batch,
  read off those same tuples, are balanced. One witness for both properties,
  across all circuits and shards.

For the protocol as it stands, the same file proves the honest union bound:
`fractionLE_selBetaFail{,_bounds}`, `fractionLE_selGammaFail{,_bounds}`
(factor `L^P`, `P ≤ B.shards · circuits`) and `balanced_of_sel_johnson`.
`Exec/Stark/JohnsonLookupsBatch.lean` carries it to the executable verifiers:
`soundness_verifyBatchTensorPrunedSpongeJBS` and
`soundness_verifyBatchTensorMultiArityPrunedSpongeJBS` bound, for any number
of circuits and shards, the probability that the pruned tensor batch verifier
accepts while no choice of one Johnson-ball tuple per pair is both
constraint-satisfying and balanced over the whole batch, by
`N · εmax + 3N²/(2|D|)` with `εmax` above `roundErrJBS` (lookup rounds
`L^(B.shards · circuits)` times the unique-decoding errors). This generalises
the one-circuit, one-shard theorem of design B; it is a 128-bit statement only
for a handful of pairs (one shard with a few circuits).

With `L = 5` and a row budget `rows ≤ 2^56` (for example `2^24` pairs of
height `2^32`), the `z₀` round costs `10 · 2^56 / 2^192 ≈ 2^-132.7`, and `β, γ`
cost the unique-decoding errors.

### The link to the executable verifier

Files `Exec/Stark/PinnedLink.lean` and `Exec/Stark/JohnsonPinnedBatch.lean`,
axioms pinned in `Audit128/JohnsonPinnedBatch.lean`.

* `ConstraintFailJW`, `AlphaFailJW`, `ZetaFailJW` (`Exec/Stark/JohnsonBall.lean`):
  the Johnson constraint events over the ball members satisfying a condition
  `ok` fixed before `α`; `fractionLE_alphaFailJW`, `fractionLE_zetaFailJW` give
  the errors of the unrestricted events (`L · (constraintBound − 1)/|K|`,
  `L · zetaBound/|K|`), which are now their instances at `ok = True`. Under
  pinning `ok` is `PinOk`: the `pre` and `main` coordinates take the pinned
  values at `z₀`. The values are absorbed before `β`, so they are fixed
  before `α`.
* `starkShapePinned`, `claimShape_openingClaimsPinned`: the claim shape of
  `openingClaimsPinned` (three points on every active main and fixed matrix).
  `forget_starkShapePinned`: up to the number of points it is `starkShape`, so
  the first domain, the widths and the heights do not change.
* `claimsFail_of_zetaFailJPinned` (**the PCS link**): if a shard passes its
  pinned checks while, for some active circuit, every Johnson-ball tuple that
  takes the pinned values at `z₀` fails the check at `ζ`, the pinned opening
  claims fail. When they do not fail, each height has one agreement set and one
  decoder (`exists_decoder_of_not_claimsFail`, `decodeOnSet_eq`); the decoded
  tuple of the circuit is in its ball, explains the opened rows at `ζ` and
  `ζ·g`, and its `pre` and `main` columns take the claimed values at `z₀`,
  which are the pinned values (the third row of the main and fixed matrices).
  `z₀` off the cosets of the shard is checked by the verifier
  (`pinningPointOk_model`), so this costs no round error.
* `exists_balanced_of_verifyBatchPinned`: for `verifyBatchPinned` (both
  arities, any challenger), if it accepts, `PinnedDoomed` holds at the `z₀`,
  `β`, `γ` it draws with the values it absorbed, and in every shard the `α`
  and `ζ` events of the pinned constraint argument did not happen and the
  pinned opening claims do not fail (`PinnedClaimsFail`), then there is one
  tuple per (shard, active circuit) in its Johnson ball, satisfying every
  constraint, with `SelPinned`, whose messages over the whole batch are
  balanced. This discharges the `SelPinned` hypothesis of
  `balanced_of_pinned_johnson` for the executable verifier.

The executable transcript matches the abstract rounds: `z₀` is squeezed after
`batchFirstMessage` (every header, hence every stage-1 commitment, and the
fixed commitment), the pinned values are absorbed after `z₀` and before `β`,
in the order `SelPinned` indexes them; `PinnedDoomed` bounds each lookup round
for every choice of the values. No protocol problem was found.

### The probability bound (both arities)

Files `Exec/Stark/StatePinned.lean`, `Exec/Stark/ShardGoodPinned.lean`,
`Exec/Stark/StatePinnedMulti.lean`, `Exec/Stark/SoundnessPinnedSponge.lean`,
`Exec/Stark/SoundnessPinnedSpongeMulti.lean`, `Exec/Stark/SoundnessPinnedBatch.lean`,
`P3/GoldilocksExt3JohnsonPinned.lean`, `P3/GoldilocksExt3JohnsonPinnedMulti.lean`;
axioms pinned in `Audit128/JohnsonPinnedBatch.lean`.

The interaction model of the pinned transcript is a parallel of the one of
`Exec/Stark/SoundnessTensorSponge.lean`, not a generalisation of it: the shard
layer there is written against `openingClaims`, `starkShape` and
`checkAfterChallengesTensor` (the claims, the shape and the round indices of
the verifier without pinning), and the pinned verifier differs in all three.
What is shared is reused: the sponge layer (`GoodLogSponge`,
`prob_not_goodLogSponge_le`, `deriveSpongeA`) is generic in the state function
and the message function; the views of a shard (`tViewOf`, `comOf`,
`valuesOf`) are read off the chain with its second round removed (`shiftP`),
where the rounds of a shard sit at the indices of the verifier without
pinning; the compiled tensor verifiers and the restoration of pruned paths
(`unprune_verifyWithTensor_pruned`, `unprune_verifyWithTensorMulti_pruned`) are
generic in the claims.

The two arities share one proof wherever the arity does not enter. The state
function takes the state of the opening protocol as a parameter
(`PinPcsState`; `pinPcsBin`, `pinPcsMulti`, `pinPcs multiArity`), and its
round bound takes the round bound of that state as a hypothesis (`PinPcsStep`);
the `z₀`, `β`, `γ`, `α` and `ζ` rounds, the bad-log bound, the chain of a shard
(`nextMsgPinned multiArity`), the experiment (`shardCompPinnedSponge`,
`batchExperimentPinnedSponge multiArity`), the batch theorem and the headline
are one statement each for both arities. What is written twice, once per
arity, is what reads the opening protocol: its messages and challenges
(`pcsMsgP`/`pcsMsgPM`, `pcsTP`/`pcsTPM`), the opening rounds
(`pinPcsStep_bin`/`pinPcsStep_multi`), the accepted-transcript lemma
(`good_of_sdoomedPinShardL`/`good_of_sdoomedPinShardLM`; the variable-arity one
goes through `claimsFail_firstMessageP`, shared, and
`claimsFailMulti_of_claimsFail`), the executable link
(`verifyClaimsFromTensor_ufree`/`verifyClaimsFromTensorMultiArity_ufree`,
`run_of_verifyClaimsFromTensor`/`run_of_verifyClaimsFromTensorMultiArity`,
`accepts_pcsTP`/`accepts_pcsTPM`, `shard_goodPinned_of_doomedL`/
`shard_goodPinnedMulti_of_doomedL`), and the experiment for one shard
(`restorePinnedPathsHashM`/`restorePinnedPathsMultiHashM`,
`shardCompPinnedBinSponge`/`shardCompPinnedMultiSponge`,
`unprune_checkPinned`/`unprune_checkPinnedMulti`,
`shard_goodPinnedBinSponge`/`shard_goodPinnedMultiSponge`), exactly as the
multi-arity layer without pinning differs from the binary one
(`Exec/MultiArity/StarkState.lean`, `Exec/MultiArity/StarkSoundness.lean`).

* `nextMsgPinned multiArity`: the chain of a shard. Rounds `0` (first message,
  `z₀`), `1` (`pinnedMessage`, `β`), `2` (`β`, `γ`), `3` (`γ`, shard position,
  lookup trace and sums, `α`), `4` (quotient, `ζ`), `5` (values of
  `openingClaimsPinned`), then the opening protocol of `starkShapePinned`
  (`pinnedTailMsg`: `messages`, or `messagesMulti` with `scheduleOfShape` of the
  pinned shape).
* `pinsOf`, `pinnedMessage_injective`, `pinsOf_pinnedMessage`: the claimed
  values are determined by the message the verifier absorbs, given the layout
  the headers fix (`pinsOk`), so the `β` round is bounded for the one array of
  claimed values the message encodes.
* `sdoomedPinnedL` (state function): `PinnedDoomed` at the first three
  challenges, with the claimed values of round `1`, conjoined with
  `sdoomedPinShardL`, the Johnson state of the shard restricted by `PinOk`,
  whose opening protocol is that of the pinned shape (`SupportedP`, points
  `shapePointsP`: `ζ`, `ζ·g`, `z₀`), in the state `Pd`. For the binary verifier
  `Pd = pinPcsBin` (`pcsTP`, `doomedTensor`); for the variable-arity one
  `Pd = pinPcsMulti` (`SupportedP.paramsMulti`, the schedule `scheduleOfShape`
  of the pinned shape, `pcsTPM`, `doomedTensorMulti`).
* `roundErrP`, `fractionLE_sdoomedPinnedL`, `prob_not_goodLogPinnedSponge_le`:
  round errors `z₀`: `C(L,2) · rows/|K|` (`z₀` off the cosets is the verifier's
  own check); `β`: `2 · rowItemBound/|K|`; `γ`: `2 · rowItemBound · lenBound/|K|`;
  `α`: `L · (constraintBound − 1)/|K|`;
  `ζ`: `L · zetaBound/|K| + cosetBound/|K|`; the opening rounds: `εpcs`, for
  any `Pd` with `PinPcsStep Pd εpcs`. `pinPcsStep_bin`, `pinPcsStep_multi`,
  `pinPcsStep`: `PinPcsStep` from an `RbrSound` hypothesis at the pinned shape
  (`PinnedPcsRbr multiArity`: binary, or `0 < maxLogArity` and the multi-arity
  bound with the schedule of the pinned shape). Bad-log bound
  `N · εmax + 3N²/(2|D|)`.
* The row budgets and the uniform round error. The trace heights `2^k` of the
  pairs are the adversary's: it writes them into the shard headers, which the
  first message absorbs before `z₀`. The state function's lookup part
  (`PinPrefixDoomed`) is a statement about every preamble that is within the
  size bounds (`PreOk`) **and the row budgets** (`RowBudgetOk`): the trace
  heights of the pairs sum to at most `B.rows`, and times the number of
  lookups of the circuit to at most `B.lookupRows`. For any other preamble the
  state holds vacuously, so the error of each of the rounds `z₀`, `β`, `γ` is
  the one of the budgets, `C(L,2) · rows/|K|`, `2 · rowItemBound/|K|`,
  `2 · rowItemBound · lenBound/|K|`, for every transcript: a constant of the
  bounds, as the uniform `εmax` of the sponge bad-log bound needs. The
  conclusion is about accepted batches within the budgets
  (`BatchCoveredPinned`), and the pinned byte-level verifier checks the budgets
  on the decoded headers before verifying anything
  (`Profile.pinnedPreambleChecks`, `Admissible.rowBudgetOk`;
  `Profile.verifyBytesPinned_covered`).
* `shard_goodPinned_of_doomedL`, `unprune_checkPinned`,
  `shard_goodPinnedBinSponge` (binary), `shard_goodPinnedMulti_of_doomedL`,
  `unprune_checkPinnedMulti`, `shard_goodPinnedMultiSponge` (variable arity),
  `shard_goodPinnedSponge` (either): an accepted shard (pruned paths) in a good
  log has, for every active circuit, a Johnson-ball tuple that takes the
  claimed values at `z₀` and satisfies every constraint. The variable-arity
  experiment for one shard has the query budget of the binary one,
  `shardQueriesPinnedSponge`.
* `verifyBatchPinnedPrunedSpongeJ_good` and
  **`soundness_verifyBatchPinnedPrunedSpongeJ multiArity`**: for
  `verifyBatchPinned multiArity` (`verifyBatchTensorPinned`,
  `verifyBatchTensorMultiArityPinned`) with pruned paths over the incremental
  sponge, any number of circuits and shards, under `PinnedPcsRbr multiArity`,
  `Pr[accepts ∧ BatchCoveredPinned ∧ BatchViolatesPinnedJ] ≤ N'·εmax + 3N'²/(2|D|)`,
  `N' = Q + B.shards · shardQueriesPinnedSponge`. `BatchViolatesPinnedJ`: no
  choice of one tuple per pair, each in its Johnson ball and satisfying every
  constraint, with `SelPinned` at the `z₀` the verifier drew and the values it
  absorbed, has balanced messages over the whole batch (`batchItemsJ`).
  Hypotheses on the system: plain lookups, `FixedOk`, `HeightOk`,
  characteristic not two, and every circuit has a main column (`hmainW`).
  `soundness_verifyBatchTensorPinnedPrunedSpongeJ` and
  `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ` state it for each
  arity with the PCS hypothesis spelled out.
* **`soundness_verifyBatchPinnedPrunedSpongeJ_v6_569`** (binary) over `GoldilocksExt3`
  at `logBlowup = 2`, `128 ≤ numQueries`, `queryPowBits = 20`,
  `θ = 569/1024`, `L = 5`, per-query error `(3/4)/2^128`, under `hC`, `hZ`,
  `hβ : 4·2^128·(2·rowItemBound) ≤ 3p³`,
  `hγ : 4·2^128·(2·rowItemBound·lenBound) ≤ 3p³` and
  `hpin : 4·2^128·(10·rows) ≤ 3p³`. The PCS
  hypothesis is discharged by `rbrSound_pcsTensor_johnson_v6_569_1024_full` at
  `starkShapePinned` (`rbrSound_pcsTensorP_v6_569`): the pinned verifier
  checks `tensorCapOk` on the pinned claims, which `SupportedP` carries.
  `_digest32`: `≤ N'/2^128` for `6N' ≤ 2^128` with the 32-byte digest.
  `_checked`, `_digest32_checked`: the hypotheses on the system and the bounds
  replaced by `System.admissible`, `Admissible.pinningOk` at `L = 5` (the
  numeric check of the pinned verifier: `hC`, `hZ`, `hpin`, `hβ`, `hγ` and
  the bound below `p`) and `Admissible.mainWidthOk`
  (`CertiFri/Stark/Admissible.lean`, soundness in `AdmissibleSound.lean`).
  `Admissible.numericOk`, whose lookup rounds carry the factor `L` and the
  worst-case `itemBound`, is the check of the verifier without pinning only.
* **`soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced`**
  and **`_ultraCompact400KBZk`** (variable arity, folding by up to `8`) over
  `GoldilocksExt3`, with `sys.fri = FriParams.compact400KBBalanced`
  (`logBlowup = 4`, `58` queries, `queryPowBits = 28`, `θ = 77/256`, `L = 8`)
  or `FriParams.ultraCompact400KBZk` (`logBlowup = 4`, `55` queries,
  `queryPowBits = 30`, `θ = 37/128`, `L = 10`), per-query error `(3/4)/2^128`,
  under `hC`, `hZ` at `L`, the unique-decoding `hβ`, `hγ` and
  `hpin : 4·2^128·(C(L,2)·rows) ≤ 3p³`
  (`C(8,2) = 28`, `C(10,2) = 45`). The PCS hypothesis is discharged by
  `rbrSound_pcsTensorMulti_{compact400KBBalanced,ultraCompact400KBZk}_full`
  (every valid schedule, every shape within the tensor cap) at the pinned shape
  (`rbrSound_pcsTensorPMulti_compact400KBBalanced`, `_ultraCompact400KBZk`).
  Each with `_digest32`, `_checked` (`pinningOk` at `L = 8` or `10`) and
  `_digest32_checked`. The zero-knowledge profile's FRI parameters
  are applied to the ordinary (non-hiding) proof shape; the hiding shape is
  not covered.
* No variable-arity instance at the `v6` parameters (`logBlowup = 2`, `128`
  queries, `θ = 569/1024`): there is no multi-arity Johnson PCS bound at those
  parameters, pinned or not.

`hmainW` is a modelling condition, not a protocol problem: when a batch
claims no value at `z₀` (every active circuit without fixed or main column),
the challenger squeezes `β` right after `z₀` without absorbing anything, so
`z₀` and `β` are two outputs of one squeeze; the chain `nextMsgPinned` does not
model that case, and every circuit of a real system has main columns.

### Not proved, and what it needs

* **A variable-arity instance at the `v6` parameters**: not needed by the
  multi-shard profile in use, which folds by two
  (`max_log_arity = 1`, `log_final_poly_len = 0`). The multi-arity Johnson PCS
  lemma `rbrSound_pcsTensorMulti_johnson_log_of_profile`
  (`P3/GoldilocksExt3MultiAritySoundness.lean`) is generic in the arity
  schedule and the final polynomial length; by hand its numeric side
  conditions hold at `(lb 2, θ = 569/1024, ≥ 128 q, pow 20)` with the
  constants of the binary instance (`Rmax = 9`, `Lmax = 27`, `LJ = 3`,
  `Hmax = Kmax = 32`; the `α` condition with about `0.27` bits to spare), so
  such an instance should be a short corollary if it is ever needed. It is not
  stated.
* **The byte-level link**, partly. Proved (`P3/ByteLinkPinned.lean`):
  the pinned verifier against a byte-level oracle `G`
  (`verifyBatchPinnedOf`) and `Profile.verifyBytesPinnedOf`, equal to the
  executable verifiers at keyed BLAKE3; acceptance decodes the key, claims and
  batch, fixes the key's pinned system with the profile's FRI parameters and
  gives `BatchCoveredPinned` (`Profile.verifyBytesPinnedOf_accepts`); and the
  byte-level statement `verifyBytesPinned_soundness_v6_569` from one named
  obligation, `ByteLinkObligationPinned` (a reduction from the byte-level
  experiment to `batchExperimentPinnedSponge` for the bad event). The ideal
  model it reduces to hashes folding rows as the base coordinates of their
  entries, as the bytes do, so one field-level oracle reproduces both byte
  hashers (`induced_hashers`); every ideal-model theorem, this one included,
  is about that model. The obligation itself, the hybrid between the byte
  transcript chain and the ideal sponge, is not proved; see the design
  document, G6.
* **Integer balance** from field balance (`balanced_int_of_balanced`) needs the
  weight bound on the messages, as for the verifier without pinning.
* **The hiding proof shape** is not covered, as for the verifier without
  pinning.
* **A per-shard factor `L` instead of `L^circuits` without pinning** is
  proved for one shard (§9). For several shards it would not suffice: the
  cross-shard attack of §4 needs only per-shard freedom. The pinned theorem
  carries no `L^circuits` anywhere (`α`, `ζ`: `L`; `β`, `γ`: none; `z₀`:
  `C(L,2) · rows`), so the joint ball does not tighten it.

With `L = 5` (`C(5,2) = 10`) and `|K| = p³`, `hpin` holds when
`rows ≤ 0.075 · p³ / 2^128 ≈ 2^60.26`; with `L = 8` (`C(8,2) = 28`) when it is
at most `≈ 2^58.8`, with `L = 10` (`C(10,2) = 45`) when it is at most
`≈ 2^58.1`. The `γ` round binds the lookups: `hγ` holds when
`rowItemBound · lenBound ≤ 3p³ / 2^131 ≈ 2^62.585`.

### The admissible row budgets of a key

`Admissible.pinningOk p d L B sys` is a conjunction of integer inequalities,
which a downstream verifier (in Rust, or in a circuit) can mirror exactly. With
`T = 4 · 2^128` and `P = 3 · p^d` (`p = 2^64 − 2^32 + 1`, `d = 3`):

    T · (L · (constraintBound − 1))            ≤ P
    T · (L · zetaBound + cosetBound)            ≤ P
    T · (L(L−1)/2 · rows)                       ≤ P      -- z₀
    T · (2 · (S·C + lookupRows + M))            ≤ P      -- β
    T · (2 · (S·C + lookupRows + M) · lenBound)  ≤ P      -- γ
    boundsMax < p

with `S`, `C`, `M` the bounds on shards, claims per shard and messages,
`lenBound = max(len, longest lookup message of a circuit)`, and
`L(L−1)/2` computed with integer division. The budgets enter only the `z₀`,
`β`, `γ` lines, so the largest admissible ones are quotients:

    rows       ≤ ⌊P / (T · L(L−1)/2)⌋
    lookupRows ≤ ⌊P / (T · 2 · max(1, lenBound))⌋ − S·C − M

The verifier then rejects a batch unless, over its headers (each log height
first checked `≤ maxLogDegree`),

    Σ_shards Σ_{active c} 2^{logDegree}                ≤ rows
    Σ_shards Σ_{active c} 2^{logDegree} · lookups(c)   ≤ lookupRows

(`Admissible.rowBudgetOk`. Lean computes the sums exactly; a mirror in
fixed-width integers must saturate or reject on overflow, which the
per-term bound `2^maxLogDegree · lookups(c)` makes easy to rule out with
128-bit accumulators.)

For a key of `247` circuits with `3352` lookups whose longest lookup message
has `163` field elements, at `L = 5`, `C = 1`, `M = 0`, `len ≤ 163`:
`⌊P / (T · 2 · 163)⌋ = 42438828360792905`, so `S · (1 + lookup rows per
shard) ≤ 42438828360792905`. A shard of all `247` circuits at `2^23` rows has
`3352 · 2^23 = 28118614016` lookup rows, so the `γ` round admits
`⌊42438828360792905 / 28118614017⌋ = 1509278` such shards per batch
(`rows`: `1509278 · 247 · 2^23 ≈ 2^51.5`, far below
`⌊P / (T · 10)⌋ = 1383505804561848730 ≈ 2^60.26`). The bound that charges every
pair at `2^maxLogDegree = 2^30` and multiplies the lookup rounds by `L`
(`Admissible.numericOk`) admits `2358` shards. These numbers are checked in
`CertiFriTest/Stark/V6Bytes.lean`.

## 8. Design C: the executable protocol

Rust: `multi-stark/src/batch.rs` ("Stage-1 pinning"), `src/pinning.rs`,
`prove_after_challenges_pinned` / `verify_after_challenges_pinned`. Lean:
`CertiFri/Stark/Pinned.lean` (`verifyBatchPinned`, `verifyBatchTensorPinned`,
`verifyBatchTensorMultiArityPinned`), `CertiFriP3/Wire.lean`
(`decodeBatchPinned`, the key's flag), `CertiFriP3/VerifyBytes.lean`
(`Profile.verifyBytesPinned`, `Profile.verifyBytesAny`). The verifiers without
pinning (`verifyBatchTensor` and the rest) are unchanged. The single-proof
protocol is not pinned; under pinning a proof of one shard is a pinned batch of
one shard and no messages (§9), and the single-proof protocol is refused.

### The flag and its domain separation

Pinning is a per-system option: `ProofConfig::stage_1_pinning`, set with
`GoldilocksV6Config::with_stage_1_pinning`, meant for multi-circuit systems,
proved in one shard or several, and left off for one circuit in one shard. It
is carried

* in the key, as an eighth `u16` parameter after `query_proof_of_work_bits`
  (`0` or `1`, anything else rejected; `KeyParams.stage1Pinning`);
* in the challenger seed: `build_v6_challenger_seed` (and `v6Seed`) append the
  `u64` `1` after the seven parameters when it is set. Every transcript
  continues the seed with the extension degree as a `u64` (`3`), so no pinned
  transcript is an unpinned one and conversely;
* in the profile (`Profile.stage1Pinning`). `Profile.verifyBytes` rejects a
  pinned profile and a pinned key; `Profile.verifyBytesPinned` rejects an
  unpinned profile and an unpinned key.

### Transcript order (batch)

1. Seed; `observe_shape` / `v6BatchInit` and `shapeMessage`; the fixed
   commitment; the number of headers and every header (activation bitmap,
   stage-1 commitment, log heights, claims); the messages
   (`batchFirstMessage`).
2. Squeeze `z₀ ∈ K` (one extension element, not absorbed back).
3. Absorb every claimed value at `z₀` as an extension element: for each shard
   in order, for each active circuit in active order, the fixed columns (only
   if the circuit has a fixed trace), then the main columns, in column order.
   No lengths; the layout is checked against the headers first.
4. Squeeze `β`, absorb it, squeeze `γ`, absorb it (`lookupChallenges`).
5. Each shard forks as before: absorb its position, the stage-2 commitment and
   accumulators, squeeze `α`, absorb the quotient commitment, squeeze `ζ`, run
   the opening proof.

### Opening claims of a shard

Commitments in the order stage 1, stage 2, quotient, fixed (as without
pinning). Under stage 1, every active circuit's main matrix is opened at `ζ`,
`ζ·g`, `z₀`; under the fixed commitment, every active circuit's fixed matrix
at `ζ`, `ζ·g`, `z₀`, an inactive one at `ζ`; stage 2 at `ζ`, `ζ·g`; the
quotient at `ζ`. `z₀` comes last in its matrix's list; the order of points
within a matrix does not change the cost. The verifier rejects `z₀ = 0`, and a
`z₀` with `z₀^(2^k) = 1` (trace domain) or `(z₀/g)^(2^(k+logBlowup)) = 1`
(the committed coset, `g` the coset shift) for any active height `2^k` of the
shard (`pinningPointOk`).

### Proof layout

`BatchProof::to_bytes`: the preamble, the shard proofs (bincode, as before),
then, under pinning only, `Vec<Vec<Vec<Challenge>>>`: per shard, per active
circuit, the claimed values (fixed then main). The shard proofs do not repeat
the values at `z₀`: their opened-value rows are those of an unpinned proof.
Without pinning the bytes are exactly those of the unpinned protocol.

### Effect on the tensor batching

`kOpen = ⌈log₂ M⌉`, `M` the largest number of (matrix, point) groups at one
height. Per active circuit at a height: stage 1 (2), stage 2 (2), quotient (1),
fixed if any (2): 5 or 7 groups, an inactive fixed trace 1. Pinning adds one
to stage 1 and one to an active fixed trace: 6 or 9. Since `9/7 < 2`, `kOpen`
grows by at most one; `kCol` and `logMaxHeight` do not change (no new matrix).

* Fixtures (`pinned_three_shard`, `W = 6`, `kCol = 3`): `M` per shard
  `12, 6, 7` → `15, 7, 9`; `kCol + kOpen` `7, 6, 6` → `7, 6, 7`.
* `2^8` circuits, all at one height (worst case for `M`), each with a fixed
  trace: `M = 1792 → 2304`, `kOpen = 11 → 12`; with `W ≤ 2^16`,
  `kCol + kOpen ≤ 16 + 12 = 28 ≤ 32`. `M ≤ 2^16` holds up to 7281 circuits at
  one height. The trace height (up to `2^32` committed rows) only enters
  `logMaxHeight ≤ 32`, which pinning does not touch. The Tier-2 cap
  (`tensorCapOk`, `kCol + kOpen ≤ 32`) is not at risk. The Tier-0 `htensor`
  budget `kCol + kOpen + logMaxHeight ≤ 37` (38), which the verifier does not
  check, loses at most one unit.

### Cost (analytic)

Notation for one shard: `A` active circuits, `F` of them with a fixed trace;
`w_c = f_c + m_c` fixed plus main width of circuit `c`; `S = Σ_c w_c` over
active circuits; `n_c` trace rows, `N_c = 2^logBlowup · n_c` committed rows;
`D = 3`; `Q` queries.

* **Proof size**, per shard: `S` extension elements, `24·S` bytes, plus
  `8·(A + 1)` bytes of lengths; plus 8 bytes per batch. Nothing else changes:
  the query openings of the input matrices are per matrix, not per point, and
  the FRI layers are the same size.
* **Transcript**: one squeeze (`z₀`) and `Σ_shards S` extension absorptions in
  the shared transcript, once per batch; in each shard's opening proof the PCS
  absorbs `A + F` more points and `S` more values (the claims are absorbed
  before the batching challenges).
* **Verifier, per query**: for each of the `A + F` pinned matrices one more
  opening term at its height: one more denominator `z₀ − x` in the batched
  inversion and one more column combination of the claimed values against the
  opened row (at most `w_c` extension-by-base products). No extra Merkle
  hashing. Per shard, once: `pinningPointOk`, `2·A` repeated squarings of at
  most `32` steps each.
* **Prover**: before `β`, the values at `z₀` by barycentric evaluation: per
  active circuit one batch inversion of `n_c` elements and `n_c · m_c`
  extension-by-base products (the fixed columns once per circuit per batch).
  A shard whose stage 1 was retained is evaluated from its commitment, and its
  opening proof takes those values as its values at `z₀`
  (`ProofConfig::open_with_known`, implemented by the CPU `v6` PCS) instead of
  evaluating the columns again. In the batched-opening quotient, the matrix is
  compressed once (`rowwise_packed_dot_product`, `O(N_c · w_c)`, shared by all
  its points), so `z₀` costs one more inverse-denominator table of `N`
  elements per committed height and, per pinned matrix, one more pass of three
  extension multiplications per committed row (`O(N_c)`, independent of the
  width).
* **Prover transcript**: the shared prefix (seed, preamble, `z₀`, every
  claimed value, `β`, `γ`) is computed once per batch (`BatchTranscript`,
  `PinningTranscript::absorb`) and each shard continues from a copy of the
  challenger: `O(preamble + Σ_shards S)` per batch, not per shard.
* **Streamed proving** (`Retention::Regenerate`): the witness of each shard is
  supplied once more between the rounds, to evaluate its main columns at `z₀`
  from the raw traces without recommitting, and again in round two, where it
  is recommitted and compared with its header. That shard's opening then
  evaluates its committed columns at `z₀` and compares them with the claimed
  values: the comparison is what ties the witness supplied for the pinning
  round to the commitment, and it costs the evaluation the opening of an
  unpinned prover would not do, `n_c · w_c` per pinned matrix. A supplier that
  returns another witness in either round makes the prover return an error
  (`ProveError::HeaderMismatch`, `ProveError::PinnedValuesMismatch`).

## 9. One shard, many circuits

Single (non-batch) proofs of one shard of a multi-circuit system are made in
the Johnson regime at `(logBlowup 2, 128 queries, pow 20)`, `θ = 569/1024`,
`L = 5`, and at the two Endpoint 1 parameter sets folding by eight,
`(logBlowup 4, 58 queries, pow 28)`, `L = 8`, and `(logBlowup 4, 55 queries,
pow 30)`, `L = 10`.

**One shard does not need pinning.** The unpinned batch verifier is 128-bit
for one shard with any number of circuits at all three parameter sets, with
the lookup rounds paying the factor `L`, not `L^circuits`
(`P3/GoldilocksExt3JohnsonLogup.lean`):

* `soundness_verifyBatchTensorPrunedSpongeJ1_v6_569` (binary, `L = 5`),
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced`
  (`L = 8`) and `_ultraCompact400KBZk` (`L = 10`), each with a `_digest64`
  form, and the single-proof forms `soundness_verifyTensor*PrunedSpongeJ1_*`.
  Event: the unpinned verifier (`verifyBatchTensor`,
  `verifyBatchTensorMultiArity`, pruned paths, incremental sponge) accepts a
  batch with `B.shards = 1` within the size bounds while no single shard-wide
  tuple in the joint Johnson ball (`InShardBall`: one `θ`-dense agreement set
  of the top committed domain shared by all active circuits and heights)
  satisfies every constraint of every active circuit and has balanced lookup
  messages (`SingleShardSoundJ`). Bound `N · (3/4)/2^128 + 3N²/(2|D|)`.
* Round errors (`roundErrJ1`): `β`: `L · 2 · itemBound/|K|`; `γ`:
  `L · 2 · itemBound · lenBound/|K|`; `α`: `L · (constraintBound − 1)/|K|`;
  `ζ`: `L · zetaBound/|K| + cosetBound/|K|`; opening rounds: the joint
  tensor PCS bound.
* The PCS statement behind it (`Theory/PcsRbrTensorJoint.lean`,
  `doomedTensorJoint`, `doomedTensorMultiJoint`): if the opening claims of a
  shard fail jointly, i.e. there is no single agreement set of density `θ` on
  the top domain on which every committed matrix of every height is explained
  by low-degree polynomials consistent with the claims, the opening protocol
  rejects except with the Johnson round errors. The list of joint
  explanations has size at most `L` (`JohnsonShardBall.lean`, pullback of the
  interleaved Johnson list to the top shard domain), so a union bound over
  that list costs `L` for every challenge drawn before the openings.
* Hypotheses: `B.shards = 1`, plain lookups, `FixedOk`, `HeightOk`, the
  numeric conditions `hB`, `hG`, `hC`, `hZ` at `L` with the worst-case
  `itemBound` (the shape of `Admissible.numericOk`), and a height cap:
  `maxLogDegree ≤ 29` at `v6`, `≤ 28` for `compact400KBBalanced`, `≤ 27` for
  `ultraCompact400KBZk`.

What this changes:

* Downstream can prove single multi-circuit proofs of one shard without
  pinning and save the `z₀` opening point on every pinned matrix; the
  constraint and lookup statement is the same, a joint tuple instead of one
  tuple per circuit.
* The pinned one-shard corollaries below stay: they are instances of the batch
  theorem at `B.shards = 1` and cost no code. Their lookup rounds carry no `L`
  and use the row budget instead of the worst-case `itemBound`, and they have
  no height cap beyond `openingOk`; the unpinned theorem has no `z₀` round and
  no `hmainW`.
* For several shards the unpinned bound is still `L^(shards · circuits)`
  (`soundness_verifyBatchTensor*PrunedSpongeJBS`) and the lookup argument of
  §4 is an attack, not a limit of the proof; pinning is what covers multi-shard
  batches. The joint ball does not help across shards: each shard has its own
  opening proof and query positions.

The analysis that preceded this result (the unpinned per-circuit bound pays
`L^circuits` and admits at most 26, 20 and 18 circuits at the three parameter
sets; the lifted-domain argument says the true factor is `L`) is what
`PcsRbrTensorJoint.lean` and `JohnsonShardBall.lean` now prove.

### What is done: pinned proofs of one shard

A proof of one shard of a system with stage-1 pinning is a pinned batch of one
shard and no messages. Nothing new is verified: the batch verifier, its wire
format and its theorems apply as they are.

* Rust: `System::prove_one_shard(key, claims, stage_1)` returns the
  `BatchProof` of one shard (`Result<_, ProveError>`), byte for byte the one
  `prove_batch` makes for that shard without messages; `System::verify_one_shard
  (claims, batch)` requires one header, one proof, no messages and exactly
  `claims` in the header, then runs `verify_batch`. Under
  `stage_1_pinning` the single-proof protocol is refused: `prove_committed`
  (hence `prove`, `prove_multiple_claims` and the streaming forms) panics, and
  `verify_multiple_claims` (hence `verify`) returns `InvalidSystem`.
* Lean: `Profile.oneShard` (bounds of one shard and no messages);
  `Profile.verifyBytesPinned` of that profile is the byte-level verifier of a
  pinned proof of one shard, and `Profile.verifyBytesPinned_oneShard` states
  that it accepts only such batches. Fixtures `pinned_one_shard`,
  `pinned_one_shard_8ary` (two circuits, one shard) in
  `CertiFriTest/vectors/stark/v6-bytes`, checked in `CertiFriTest/Stark/V6Bytes.lean`.
* Proofs (`P3/GoldilocksExt3JohnsonPinnedOneShard.lean`, axioms pinned in
  `Audit128/JohnsonPinnedBatch.lean`): the pinned batch headlines at
  `B.shards = 1`, `soundness_oneShardPinnedPrunedSpongeJ_v6_569_checked`,
  `soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked`,
  `_ultraCompact400KBZk_checked`, and their `_digest32_checked` forms:
  `≤ N · (3/4)/2^128 + 3N²/(2|D|)`, `N = Q + shardQueriesPinnedSponge`, for any
  number of circuits within the checks.

The round errors of a pinned proof of one shard, against `2^63.585` points:

* `z₀`: `C(L,2) · rows` points (`Admissible.pinningOk`), `rows` the row
  budget, which for one shard bounds the sum of the trace heights of its active
  circuits: `rows ≤ 2^60.263` at `L = 5`, `2^58.778` at `L = 8`, `2^58.093` at
  `L = 10`. The key format allows at most `65535 < 2^16` circuits, so with
  `k ≤ 32` (as `Admissible.openingOk` requires) a shard has fewer than `2^48`
  rows: a budget covering every shard of every such key passes the check.
* `β`, `γ`: `2 · rowItemBound` and `2 · rowItemBound · lenBound` points, with
  no factor `L` (`rowItemBound · lenBound ≤ 2^62.585`).
* `α`, `ζ`, the opening rounds: as without pinning.

A batch of several shards pays for the rows of all its shards, as its headers
state them, not for `B.shards` shards at the largest height (§7, "The
admissible row budgets of a key").

### Who runs the checks

`Admissible.pinningOk` is exactly the numeric hypotheses `hC`, `hZ`, `hpin`,
`hβ`, `hγ` and `BoundsLE` of the pinned theorems; with `mainWidthOk` and
`System.admissible` it is a check on a key and a profile (the bounds `B`,
including the largest number of shards and the row budgets the verifier
admits), not on a proof. Neither `Profile.verifyBytesPinned` nor multi-stark
runs it. Whoever accepts a key for a profile must run these checks once, with
the profile's bounds, before relying on the theorems; the byte-level verifier
then enforces the bounds and the row budgets on the headers of each proof
(`Admissible.batchCoveredOk`, `Admissible.rowBudgetOk`;
`Profile.verifyBytesPinned_covered`).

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
The present proofs work per circuit and therefore pay `L^circuits`; removing
that factor needs a joint (cross-circuit, cross-height) ball from the PCS
layer, which is not proved.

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
| Union bound over selections, `γ` round `L^P · 2 · itemBound · lenBound / |K|` (proved) | below −128.4 only for `P ≤ 8` pairs, with `itemBound · lenBound ≈ 2^45` |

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
  preamble within the bounds, additive:
  `B.shards · circuits · C(L,2) · 2^maxLogDegree / |K|`.

The rounds of the variant (state function `PinnedDoomed`, challenges `z₀`,
`β`, `γ`; claimed values `y` sent after `z₀`):

* `fractionLE_pinnedDoomed_zero`: round `z₀`, the error above.
* `fractionLE_pinnedDoomed_one{,_bounds}`: round `β`, `2 · itemBound / |K|`,
  for every `y`.
* `fractionLE_pinnedDoomed_two{,_bounds}`: round `γ`,
  `2 · itemBound · lenBound / |K|`.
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

With the shipped numbers (`L = 5`, `2^k ≤ 2^32`, `P ≤ 2^24` pairs), the `z₀`
round costs `2^24 · 10 · 2^32 / 2^192 ≈ 2^-132.7`, and `β, γ` cost the
unique-decoding errors.

### Not proved, and what it needs

* **The link from the PCS to `SelPinned`.** The abstract theorem assumes that
  the tuple the constraint argument produces matches the claimed values at
  `z₀`. For a verifier that opens the stage-1 matrices at `z₀` this is what
  the Johnson-regime PCS gives when `z₀` is one of the opening points of those
  matrices: the negation of `ClaimsFail` provides a member of the ball
  consistent with every claim of its level, including the one at `z₀`. The
  constraint events (`ConstraintFailJ`, `AlphaFailJ`, `ZetaFailJ`) have to be
  restated over the members consistent with the `z₀` claims.
* **An executable verifier for the variant** and its transcript plumbing
  (`batchFirstMessage` extended with `z₀` and the claimed values, an extra
  opening point per stage-1 matrix, `z₀` off every LDE coset). None is
  written; the existing verifier is unchanged.
* **The tensor cap.** One more opening point on the stage-1 matrices raises
  `maxOpeningsPerHeight`, so `kOpen` may grow by one; whether IxVM's shapes
  stay inside `kCol + kOpen ≤ 32` is unchecked.
* **A per-shard factor `L` instead of `L^circuits`** needs a joint ball across
  the circuits of a shard, from a PCS statement on the lifted domain.

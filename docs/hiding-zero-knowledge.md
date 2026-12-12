# Zero knowledge of the hiding (`v6-zk`) STARK

The whole-proof theorem `WholeProofPer.Generated.privacy` bounds the distinguishing
advantage for single-proof bincode bytes after generating the fixed-trace key in
the shared programmable random oracle. The adversary receives the serialized key
before choosing its witness. The prover and simulator use its commitment and node
table. This specializes the local privacy bound for the concrete prover with a
fixed public shape and the checks in `WholeProofZkHeadlinePerN.lean`.
The algebraic view has exact honest-verifier zero knowledge outside the
bad-challenge set. See the [loss and scope](#whole-proof-loss-and-scope) below
for the query bound and the remaining production assumptions. The full
generated-key theorem statement and its axioms are locked in `Audit128/ZeroKnowledgeGenerated.lean`.
The fixed-key theorem and numerical bounds are locked in `Audit128/ZeroKnowledgeFaithful.lean`.

## What the verifier sees, and the opening count

From the Rust prover (`multi-stark/src/p3_adapter/{zk,spill_zk,fri_batching}.rs`,
`src/prover.rs`, Plonky3 `fri/src/prover.rs`):

- Every committed column is a polynomial with coefficients in the base field
  `F` (Goldilocks); extension-valued columns are flattened to `d = 3` base
  columns. Witness columns are blinded as `T₀ + (X^N − 1)·b` with `deg b < N`
  and `b` uniform over `F` (`interleave_random_rows`).
- A query opens **one row** (one point `x` of the LDE coset) of each input
  matrix, not a folding coset; the `2^a` coset belongs to the FRI codeword,
  the batched combination of all columns including the randomizer.
- Columns are opened at `ζ ∈ K` (and `g ζ` for columns read on the next row),
  quotient slices and the randomizer at `ζ` only.
- The quotient slices satisfy `∑ X^{kN} c'_k = Q` identically, so the slice rows
  at `x` reveal `Q(x) = Num(x, T(x), T(g x)) / Den(x)`: the hidden value
  `T(g x)` enters.

Base-field functionals of one blinding polynomial `b` (`N` unknowns) fixed by
the view: `2d = 6` for `ζ`, `g ζ` (each value in `K` is `d` coordinates;
`BaseFieldEval.lean`) plus one per point of `xs ∪ g·xs` (at most `2 Q = 110`).
So `2d + |xs ∪ g·xs| ≤ N` is the condition (`Good.count`): `116 ≤ N`, i.e.
`log N ≥ 7`. The verifier's floor `log N ≥ 9` (`min_zk_log_degree`,
`Q · 2^a + 2d`) is therefore sufficient; the earlier HVZK floor `log N ≥ 10`
(`V6ZkHvzk.lean`, `2 Q 2^a + 2`) over-counted cosets that are not opened. The
quotient masks need `d + Q ≤ N`, the randomizer `d + Q + 1 ≤ 2 N_max`. The FRI
layer values and the final polynomial impose no count: conditioned on the
openings, the batched polynomial is uniform on an affine space whose residue
the simulator computes (`RandomizerMask.lean`), and every FRI message is a
function of it. No leak was found at the shipped parameters.

The verifier does not reject `ζ ∈ F`; for such `ζ` the opened values lie in
`F` and the simulator's uniform values in `K` differ. This is the bad event
`ζ ∈ F`, of probability `|F| / |K| = 1 / p²` (`fp3_baseField_prob_eq`).

## The theorems

`Exec/Zk/HidingHvzk.lean`, `hiding_hvzk`: for a circuit (`ShapeOk`: `[K:F]`
prime, `Den` monic, `S ≥ 1`, `N > 0`, `g ≠ 0`, `g^N = 1`, no `g^k = 1` for
`1 ≤ k ≤ d`), an honest witness (`Honest`: trace columns of degree `< N`,
`Den` divides the constraint numerator for every blinding, quotient of degree
`< S N`) and good challenges (`Good`: `ζ ∉ F`, `ζ^N ≠ 1`, distinct query points
off the trace domain and off the roots of `Den`, `Den(ζ) ≠ 0`, randomizer
weights spanning `K` over `F`, `2d + |xs ∪ g xs| ≤ N`):

    unifMass (realView C ch t) y = unifMass (assemble ch) y      for every y

`realView` is the honest prover's view (column openings at `ζ`, `g ζ`, `xs`;
slice openings at `ζ`, `xs`; randomizer openings; the batched FRI polynomial),
`assemble` the simulator, which reads only the public circuit, the challenges
and a uniform sample. `hiding_hvzk_comp`: the same for every function of the
view, in particular the whole FRI transcript.

`Exec/Zk/HidingHvzkMulti.lean`, `hiding_hvzk_multi`: the same for `n` active
circuits of one trace height with the boundary mask (`P` accumulators, `P·d`
mask columns of degree `< 2N`, published accumulators `A₀ + μ` with `μ` the
mask values at the first row); the numerators may read the mask columns and
the published accumulators. The masks need `d + m + 1 ≤ 2N`, implied by the
column count.

`Theory/Oracle/Program.lean`, `nizk_of_hvzkRom`: for adversaries `A1`
(`Q1` queries) and `A2` (`Q2` queries),
`|realGame − simGame| ≤ εhvzk + Q1 (δP + δS)`, where `εhvzk` bounds the
distance of the honest prover's (proof, oracle log) from the simulator's
(proof, programmed log) against `Q2`-query distinguishers and `δP`, `δS` bound
the probability that a fixed query is one the prover makes or the simulator
programs. `hvzkRom_of_hidden` adds the hidden-entries term `Q2 (δ + δ')`
(salted leaves the adversary must guess).

`Theory/Oracle/FiatShamirZk.lean`, `nizk_fiatShamir`: for an `r`-round
public-coin protocol whose honest transcript, for every good challenge vector,
has the distribution of a witness-free simulator, the chained Fiat–Shamir
transform satisfies `|realGame − simGame| ≤ εbad + 2 Q1 δ0`, with `εbad` the
probability of a bad challenge vector and `δ0` the largest probability of a
first message.

## The bad challenges, in closed form

With `p = |F|` (Goldilocks) and `K = F_{p³}`, `Good` can fail in two ways:

- `ζ ∈ F`. The challenger samples `ζ` uniformly in `K` (three base words by
  exact rejection sampling), so the probability is exactly `p / p³ = 1/p²`
  (`fp3_baseField_prob_eq`). `ζ^N = 1` and `Den(ζ) = 0` imply `ζ ∈ F` because
  `Den = X^N − 1` splits over `F` (`N | 2^32`), so they add nothing.
- The randomizer weights do not span `K` over `F`. Under tensor batching
  (`fri_batching.rs:142–231`) the four randomizer columns get
  `w_open[m_R] · (1, r₀, r₁, r₀ r₁)` with `r₀, r₁` the first two column
  challenges and `w_open[m_R]` a product of opening challenges. The span fails
  iff `w_open[m_R] = 0` (probability at most `k_open / p³`, a union over the
  `k_open` factors) or `1, r₀, r₁, r₀ r₁` lie in a 2-dimensional `F`-subspace
  (probability at most `2 / p²`, `fp3_tensor4_span_failure_prob_le`).

So `Pr[¬ Good] ≤ 1/p² + 2/p² + k_open/p³ = 3/p² + k_open/p³`, which is
`≈ 2^−126.4` (`p ≈ 2^64`). The query conditions cost nothing: LDE points are
`7 · ω^i`, never in a trace domain, and the theorem is stated for the distinct
query points (the transcript with repeated queries is a function of it). Over
the quadratic extension (`d = 2`, also allowed by `ShapeOk`) the first term is
`1/p = 2^−64`.

Both terms can be removed without touching soundness:

- `ζ ∈ F`: sample `ζ` outside `F` by construction, i.e. resample (squeeze
  again) while `ζ ∈ F`, in the prover and the verifier alike; `ζ` is then
  uniform on `K ∖ F` and the bad event is empty. The soundness bounds change
  by the factor `|K| / |K ∖ F|`, at most `1 + 2/p²`.
- span failure: weight the randomizer columns by `w_open[m_R] · e_j` for a
  fixed `F`-basis `e` of `K` (commit `R` as one extension-valued column,
  `d` base columns) instead of by the tensor column weights, or resample the
  column challenges while `1, r₀, r₁, r₀ r₁` do not span. The remaining term
  `w_open[m_R] = 0` (`k_open / p³ ≈ 2^−190`) is removed likewise by resampling
  an opening challenge that is zero.

With both changes the zero-knowledge loss has no bad-challenge term. Neither
change is made here.

`Exec/Zk/HidingNizk.lean`, `hiding_nizk`: the composition of `hiding_hvzk`
with `nizk_fiatShamir` for the hiding circuit with **ideal hiding
commitments**: a `k + 1`-round public-coin protocol whose first `k` messages
are fresh uniform handles from a finite type `H` (the commitments) and whose
last message is the algebraic view at the challenges decoded by a public map
`dec`; the simulator (handles uniform, view `assemble`, no witness) programs the
chained oracle. For every adversary with `Q1` queries before and `Q2` after
the proof:

    |realGame − simGame| ≤ Pr_cs[¬ Good C (dec cs)] + Q1 · 2 / |H|.

The realisation of the ideal commitments by salted Merkle trees computed with
the same oracle is item 2 below.

## What is hidden, and from whom

Hidden: the witness columns of the circuits (main trace and lookup columns,
and the masks) beyond what the public statement fixes. Public and not hidden,
and given to the simulator: the circuit and its constraint data (fixed
columns, publics, the challenges drawn before `ζ`), the claims, which
circuits are active and their heights, and the published lookup data that
`Num` reads. Against: any adversary, statistically, with `Q1` oracle queries
before and `Q2` after it receives the proof.

**The leakage function.** The theorems give the simulator the public
coefficients of `Num`, so they are zero knowledge *relative to* whatever those
coefficients carry. For a single proof (`System::prove`) they carry nothing
beyond the statement: the last accumulator is fixed by the claims and the
others are published masked (`A'_p = S_p + μ_p`, uniform; `hiding_hvzk_multi`).
In batch mode (`System::prove_batch` with a `v6-zk` configuration, which
multi-stark allows, `batch.rs:655–799`) each shard `k` publishes its residual

    res_k(w; β, γ) = Σ_{rows r of shard k} Σ_{lookups ℓ} m_ℓ(r) / (β + fp_γ(args_ℓ(r)))
                     + (claims of shard k),

an element of `K` that depends on the witness of the shard; only `Σ_k res_k` is
fixed by the public messages. With one shard nothing leaks; with `s ≥ 2`
shards the leakage function is `L(w) = (res_k(w; β, γ))_{k < s}` at the
challenges `β, γ`, and the theorem holds relative to `L` (the residuals enter
each shard's `Num` as public coefficients). **Downstream use:** ix proves its
zero-knowledge proofs with `System::prove` (`crates/aiur/src/trace/stark/zk.rs`,
`ZkBackend::prove`, `prove_streaming`; the `--stark-128-zk` shrinker decodes a
single `Proof<GoldilocksBlake3V6ZkConfig>`, `compact_codec.rs:736–829`), never
`prove_batch` in zero-knowledge mode, so the residual leak does not arise for
ix. Stage-1 pinning (an extra opening of every main column at `z₀`) is only
for batch proofs and only offered by the non-hiding configuration: the hiding
configuration keeps the default `false` (`config.rs:238`), so it does not
arise; a hiding batch with pinning would open main columns at a
third extension point `z₀`, raising the column count to `3d + |xs ∪ g·xs| ≤ N`
(`119 ≤ 512`) and adding the bad event that `z₀` is conjugate to `ζ` or
`g ζ` (probability at most `2d / |K|`); not modelled.

## Self-review of the statements

- **What the simulator receives.** `assemble ch core` reads the challenges
  `ch`, the public circuit `C` (heights, generator, `Den`, `Num` with its
  public coefficients, the basis) and a uniform core sample; never the witness
  `t` (nor `A₀` in `hiding_hvzk_multi`). `hiding_nizk`'s simulator reads
  only the statement (`Unit`, the circuit fixed), its randomness and the
  challenges it programs.
- **`Honest` versus constraint satisfaction.** `Den ∣ Num(f)` for every
  blinding is equivalent to `Den ∣ Num(t)` (`f ≡ t` and `f(gX) ≡ t(gX)` modulo
  `X^N − 1`), i.e. the `α`-folded constraint vanishes on every row of the trace
  domain. This is implied by constraint satisfaction, and implies it except
  with probability `(#constraints)/|K|` over `α`; as a hypothesis about the
  honest witness only the first direction is used. `qdeg` is the degree bound
  of the quotient, which follows from the constraint degree and
  `S = 2 q_zk`.
- **Is the view the full proof?** No. `View` holds the opened values and the
  batched FRI input; the following are covered elsewhere or open:
  commitments, Merkle authentication paths and salts (ideal handles in
  `hiding_nizk`; salted trees: open, in progress), FRI layer commitments and
  paths (functions of the FRI input and fresh salts), the final polynomial and
  query answers (functions of the FRI input: `hiding_hvzk_comp`), the
  proof-of-work witness (open, in progress), the public preprocessed openings
  and DEEP terms (public), the stage-1 pins (not used in zero-knowledge mode by
  ix; see above), and circuits of different heights (`hiding_hvzk_heights_fri`).

## What remains

All files below build (`lake build --wfail` of each module).

1. **Circuits of different heights.** The multi-height results cover executions
   with the indicated activation bitmap and trace heights. The concrete whole-proof
   check requires two distinct active heights. Applying it to an Aiur execution
   requires checking the heights of that execution.
   - `Exec/Zk/HidingHvzkHeights.lean`, `hiding_hvzk_heights`: `n` circuits on
     several trace heights, each blinded, sliced and opened at its own height
     (`ζ`, `g_h ζ`, its own query points), the mask on its own height, the FRI
     part an arbitrary function `V` of the top polynomial and the roll-in
     polynomials, under the roll-in simulation property `RollSim V`.
   - `Theory/Zk/MultiRollIn.lean`, `multiRoll_simulation` and
     `multiRoll_rollSim`: `RollSim` holds for the multi-arity folding view with
     roll-ins (`multiRollView`: every layer on its queried cosets, every
     rolled-in reduced opening at its positions, the final polynomial), the
     roll-in of layer `k` being the reduced opening rescaled to the layer's
     coset (`mrRescale`: Plonky3 adds the smaller matrices' reduced openings by
     index, so on layer `k`, which lives on `G^{A}·H`, the roll-in is
     `W(G^{1−A}·Y)`). The shift that makes the roll-ins simulatable is
     `L = Σ_i (c·(W_i − W'_i))(X^{A_0⋯A_{i−1}}) + (X − β_0)·E(X^{A_0})`, with
     `E` interpolated so that `L` vanishes at the conjugates of `ζ`; the
     correction term folds to zero after the first round, so any first arity
     `A_0 ≥ 2` works (`FoldLift.lean`'s single-round lift needed `A_0 ≥ d`).
   - `Exec/Zk/HidingHvzkHeightsFri.lean`, `hiding_hvzk_heights_fri`: the
     composition, with the folding view as the FRI part.
   - The extra challenge conditions: `β_0` is not a conjugate of `ζ`
     (probability at most `(d − 1)/|K|`), and the `A_0`-th powers of the
     conjugates of `ζ` are distinct and outside the layer-1 positions. Over
     Goldilocks/`Fp3Model` the latter follow from `ζ ∉ F`: if `ζ^A ∈ F` with
     `A` a power of two then `ζ^{p−1}` is an `A`-th root of unity `μ ∈ F`, so
     `σ(ζ) = μζ`, `μ³ = 1` and `μ = 1`, i.e. `ζ ∈ F` (not yet a Lean lemma).
     The degree budget `A_0·(d − 1 + |P_1|) + 1 < 2N_top − 1` holds at the
     shipped parameters (`|P_1| ≤ 55`, `A_0 ≤ 8`: `8·57 + 1 < 1023`).
2. **Salted Merkle commitments made with the oracle.**
   `Theory/Oracle/SaltedHiding.lean`: unopened salted leaves are invisible to
   a `Q`-query distinguisher up to `Q · L_u / |Salt|`
   (`abs_avg_expect_saltedLeaves_sub_le`), so a prover whose oracle log
   decomposes into a witness-independent public part plus its unopened salted
   leaves is HVZK in the ROM with loss `εalg + 2 Q2 L_u / |Salt|`
   (`hvzkRom_of_saltedLeaves`). Open, as precisely typed Props: the
   decomposition for the real prover (`HonestSaltedDecomposition`) and the
   freshness of an honest salted binary tree's queries
   (`SaltedTreeFreshness`, loss `2^k (Q + 2^{k+1})/|Salt| +
   2^{k+1}(Q + 2^{k+1})/|D|`); the decomposition needs that `expect` is
   invariant under permutations of a log without repeated keys. The tree
   freshness is proved (`saltedTreeFreshness_of_nodeHit`, by induction on the
   depth); `nodeHit` (the node key of two fresh
   subtrees is fresh, probability at most `(Q + 2^{k+2})/|D|`) and
   `saltedTreeFreshness` are proved.
3. **Proof-of-work nonce.** `powSimulation`: the least passing nonce found by
   searching `N` candidates against fresh oracle answers has the same
   distribution (with the oracle entries up to it) as the simulator's search
   on sampled answers that it programs. Nothing leaks: the search keys contain
   the transcript state, so a pre-query is covered by the first-message term.
4. **Byte-level transcript.** `P3/ByteZk.lean`: an oracle model of the byte
   challenger (rehash chain, rejection sampling, proof-of-work search) with run
   lemmas against a fixed oracle; the programming lemma for a lazily sampled
   oracle (`expect_eq_avg_progRun`, `expect_eq_avg_decode`) and the resulting
   NIZK reduction for a simulator that programs the digests it samples and
   decodes them like the verifier (`nizk_progSim`); the byte-level statement
   `ByteLevelZk` with loss `3/p² + k_open/p³ + n_base·rejectProb + n_T²/2^256
   + 2 Q1 (n_T + 1)/2^256`, derived (`byteLevelZk_of`) from four named Props:
   `HidingByteHvzkFromBad` (bookkeeping from `hiding_hvzk`), `ShippedBadBound`
   (needs the shipped challenge decoding, not formalised), and
   `HidingByteUnpredictable`; with ideal (digest-handle) commitments.

## Design: the whole-proof theorem

For the `ultraCompact400KBZk` hiding preset, the target is that the bytes `encodeZkSingle p` of the
honest single proof `p` are statistically close to bytes a simulator produces
from the statement (key, claims) and a programmable oracle, against adversaries
with `Q1`/`Q2` queries, with an explicit loss.

The proof object (`ZkShardProof`, `CertiFriP3/WireZkSingle.lean`) splits into
parts, each a function of pieces already treated:

| part of the proof | what it is a function of | treated by |
|---|---|---|
| stage-1, stage-2, quotient commitments | salted trees over the LDE rows of the committed polynomials | `saltedTreeFreshness`, `hvzkRom_of_saltedLeaves` |
| opened rows at the query indices | the committed polynomials at the query points = the `xs` values of `realView` (columns, slices, randomizer, mask per height) | `hiding_hvzk_heights_fri` |
| salts of opened leaves, sibling digests | fresh salts and digests of unopened subtrees | `HonestSaltedDecomposition` (generic part in progress) |
| opened values at `ζ`, `g ζ` | `realView` | `hiding_hvzk_heights_fri` |
| intermediate accumulators | `A₀ + μ` | `hiding_hvzk_heights` |
| FRI layer commitments | salted trees over the layer codewords | as the input commitments |
| FRI sibling values, final polynomial | `multiRollView` of the top polynomial and roll-ins | `multiRoll_rollSim` |
| proof-of-work witness | the transcript state and the oracle | `powSimulation` |
| challenges | the byte transcript | `ByteZk`, `DecodeZk` (in progress) |

## Whole-proof loss and scope

The Rust hiding prover and Lean wire format use **32-byte Merkle salts**.
For the prover and simulator in `nizk_hidingSingle_concreteN`,
`zkLossD_split_queries` gives the exact contribution of the adversary's
oracle queries. Let `Q₁` count queries before the proof and `Q₂` those after it.
Write `U = (nF + 3)(lg + 1)2^lg`, `M = memoQD q fuel cb lg nRd TS` and
`B = max M (proverQD q fuel cb lg nRd TS)`. Here `lg` is the maximum domain
log height, `q` the FRI query count, `cb` the commit-grinding difficulty,
`nRd` the schedule length, `TS` the tensor size and `nF` the bound on the
number of FRI trees. At fixed parameters and lookup loss,

```
zkLossD(Q₁,Q₂) − zkLossD(0,0)
  = 2 U (Q₁ + Q₂) / 2^256 + 2 (M + B) Q₁ / 2^256.
```

The first term counts salt guesses. The second counts digest queries in
the phase before the proof. With `cb = 0`, `q ≤ 62`, `lg ≤ 31`,
`nRd ≤ 19`, `nF ≤ 19`, `TS ≤ 64` and `fuel ≤ 2^64`,
`zkLossD_compact_query_bound` bounds their sum by `(Q₁ + Q₂)/2^185`.
Both lemmas are in `Exec/Zk/WholeProofZkQueryLoss.lean`.

For `C1 ≤ 64`, `kOpen ≤ 64` and fixed-tree log height `hfix ≤ 31`,
`Exec/Zk/WholeProofZkLossBound.lean` also bounds the whole expression.

| Grinding fuel | Bound on the distinguishing advantage |
| --- | --- |
| Up to `2^64` | `2^-109 + εL + (Q₁ + Q₂)/2^185` |
| Up to `2^37` | `2^-126 + εL + (Q₁ + Q₂)/2^185` |

`Generated.loss_le_of_compactLossShapeB` applies these estimates to the exact
generated-key game loss when `compactLossShapeB` accepts. On the serialized
`threeCircuit8ary` and `ultraCompact` fixtures, `compactLossShapeBytes` accepts
with `nF = 19` and `hfix = 31`. It rejects the binary three-circuit fixture with
nonzero commit grinding. These tests cover the dimensional assumptions. The prover's
layout and witness relation require the checks in the privacy theorem itself.

These are bounds for the finite-fuel games in the theorem. The additive
`εL` is the key-dependent lookup failure term. The query-free
bound includes the lookup failure probability, setup and prover terms, and
the algebraic summand `3/p² ≈ 2^-126.42` for the Goldilocks order `p`.
Consequently this estimate alone cannot certify 128 bits of whole-proof
hiding, even for an adversary that asks zero queries.

The relation fixes the public activation bitmap and the heights of the active
circuits. The current executable shape checks require at least two distinct
active trace heights and a nonempty FRI schedule. In `Exec/Zk/HidingGeneratedPrivacy.lean`, the public fixed-column maps, Merkle
matrices, and preprocessed salt come from the same fixed traces `T`. Setup installs
the sampled root in both the serialized key and the prover's transcript and shares
the oracle prefix with the adversary. The loss depends only on the checked
template dimensions. The original `nizk_hidingSingle_concreteN` still applies to
its fixed-key game. `HidingRootSetup.generatedKey_toSystem` and
`decode_generatedKey` give the separate imported-key consistency and wire checks.
Using the theorem for a serialized production key requires showing that the
template key decodes to its stated system and satisfies those checks.
The privacy theorem checks the maximum committed fixed-matrix height with
`fixedHB`. For honest opening or verifier acceptance, the committed LDE rows
must also match the polynomial evaluated for each fixed slot. For example, the
32-row active table in `V6ZkFixedChecks` can be supplied only 16 rows and
still meet the height cap. Setup interpolates the supplied 16 values, while
opening the active column on 32 rows pads the missing values with zero.
The `fixLayB` regression accepts the 32-row table and rejects the
16-row substitution. `RootSetup.generatedKey_fixedRows` proves that the accepted
layout identifies every committed row with its opening polynomials.
`RootSetup.generatedKey_keyOk3` packages this result with the shape and slot checks.
These setup checks apply to every sampled root. The row check evaluates the
Lagrange formula on every fixed LDE row and can be expensive for large fixed tables.
A caller also supplies the witness relation's AIR numerators, layout, widths,
final degree and claims projection.

The byte output is `encodeZkSingle`. A production privacy result also needs
a refinement for the Rust prover's seed-derived salts and masks, the Rust
grinding search versus the model's finite fuel, and any outer encoding whose
bytes are observed. Honest verification of the output is a separate
completeness claim.

## The named Props of the whole-proof theorem

The earlier modular theorem is `nizk_hidingSingle` (`Exec/Zk/WholeProofZk.lean`), with
`nizk_hidingSingle_preset` at the three hiding presets and
`nizk_hidingSingle_parts` taking every part as a named hypothesis. It is
stated for:

- the memoized prover `wholeProve`, started from the key-generation log, with
  fixed digests read from keygen's table (the keyed game `keyedA1`);
- the per-mask simulator `wholeProofSim`, with a circuit per challenge record:
  the record `toC cl c` reads the claims and the run challenges, so the
  numerators may read `α`, `β`, `γ` and the lookup sum of the claims;
- the relation `wholeRel`: a table covering the fixed tree and a witness honest
  at all but a fraction `εL` of the stage-2 pairs `(β, γ)`.

History: an earlier statement under the same name used the unmemoized prover,
one circuit and a hybrid step `SaltedFsComposition`. Some of its hypotheses
were false for the model: the unmemoized prover repeats queries
(`not_progFresh_hidingSingleProofO`) and, with fixed traces, always logs a
public key (`not_proverUnpredictable_hidingSingleProve`); one circuit cannot
describe numerators that read the challenges. The present statement replaces
it.

The table below records the named Props and their status. The aim is a
headline with none of them as hypotheses: each is a property of the honest
prover model or of the simulator, to be proved. The only modelling assumption
is the random oracle itself: the keyed byte hash is modelled as a random oracle.

| Lean name | meaning | status | kind |
|---|---|---|---|
| `StreamAlgLaw`, `StreamBGLaw` | the challenges read from the stream run on uniform oracle answers are within `δ` of uniform | proved for the memoized prover (`streamAlgLaw_memo`, `streamBGLaw_of_dims`) | prover model |
| `WholeBadBound` | the record of the stream run is bad with probability `≤ ε` | discharged (`wholeBadBound_memo`) from `hgood` | prover model |
| `AlgRealizesRun` | the algebraic part of the proof is a public function of the honest view at the run's challenges | reduced to the oracle-free `LayReproducesP` (`algRealizesRunP_of_reproduces`) | prover model |
| `LayOpens` | the code run on the simulator's layout `lay cl c v` opens exactly the view `v` at challenges `c` | proved for the canonical `pub` (`layOpensP_algPartAt`) | simulator |
| `ClaimShapeEq`, `SameDimsK` | the dummy, the honest and the laid-out algebraic parts open claims of one shape and commit matrices of equal dimensions | open: needs the concrete maps | prover model / simulator |
| `RealFresh`, `DummyFresh` | every query of the real (dummy) programmed run is fresh, except with probability `ε` | proved at `epsMemo` (`realFresh_of_shape`, `dummyFresh_of_shape`) | prover model |
| `LayoutFresh` | the same for the run on the simulator's layout | open | simulator |
| `FreshAgree` | fresh runs with equal dimensions consume the same answers at the same positions: equal challenges, equal bytes, logs equal outside the unopened leaves | in progress (`freshAgreeK_holds` for one circuit) | prover model |
| `HiddenUnhit` | a `Q₂`-query distinguisher hits an unopened leaf's key with probability `≤ ε` | in progress | prover model |
| `ProverUnpredictable`, `SimUnpredictable` | a fixed query is one the prover (simulator) makes with probability `≤ δ` | reduced to the key origin `CodeKeysFrom` (`proverUnpredictable_of_keys`, `simUnpredictable_of_keys`) | prover model / simulator |
| `StarkChecksHonest` | the honest proof passes the shape, residual, accumulator, `ζ` and constraint checks | open | prover model (completeness) |
| `FriQueriesHonest` | the honest proof passes the FRI query, PoW and commit checks | open | prover model (completeness) |
| `PrunedComplete` | the pruned MMCS verifier accepts honest pruned openings | proved on `verified128/complete` (`prunedMmcs_verifyMultiBatch_tree`); to be imported | prover model (completeness) |
| `ClaimsCommitmentsHonest` | the claim commitments are the salted roots of the committed batches | open (definitional for the prover's batches; a direct proof timed out) | prover model (completeness) |
| `HidingAlg` from the trace | the algebraic engine of `hidingSingleProofO` computed from the trace polynomials and the prover's randomness | open (an input today) | prover model |

### Findings of the satisfiability sweep

Some named Props were found to be unsatisfiable by the model. These negative
results are proved and pinned in `Audit128.ZeroKnowledge`.

- **Unpredictability with fixed traces** (`not_proverUnpredictable_hidingSingleProve`,
  `Exec/Zk/WholeProofSweep.lean`).
  - With a preprocessed tree, every run of the prover and of the simulator queries
    a leaf key of the public fixed tree.
  - Restatement: the key carries keygen's node table, and the game starts from
    keygen's log (`Exec/Zk/HidingProverKeyed.lean`).
- **Freshness of the unmemoized prover** (`not_progFresh_hidingSingleProofO`).
  - The unmemoized prover repeats queries, so its programmed runs are never fresh.
  - Restatement: the memoized prover `hidingSingleProofMO`, equal on every oracle
    (`run_hidingSingleProofMO`), together with the count form of freshness
    (`Exec/Zk/WholeProofFresh.lean`).
- **Small layers** (`not_wholeBadBound_of_small`, `not_wholeBadBound_of_count`).
  - A layer below the opening count makes every record bad.
  - The floor is enforced by the code: `ZkKey.check` gives
    `minLogDegree = minZkLogDegree`, and the shape check gives every active height
    `≥ minLogDegree`.
  - The per-layer count follows (`Exec/Zk/WholeProofFloor.lean`,
    `hGood_count_of_floor`), as do the FRI conditions (`friGood_hD_of_floor`,
    `friGood_hEdeg_of_floor`).
- **Vacuous parts.** With the unmemoized prover, `FreshAgree` and `HiddenUnhit`
  held vacuously; with the memoized prover, whose runs are fresh except with
  probability `epsMemo`, they carry content.
- **The mask count.** `HGood.mask_count` needs
  `finrank + |MPts| + 1 ≤ 2·N_lm`, where `MPts` collects the query points of
  every layer.
  - This follows from the floor only for at most `2^(max a 1 + 1) = 16` distinct
    heights (`hGood_maskCount_of_layers`).
  - An accepted key allows log heights 9 to 26, which is 18 layers. At 18 layers
    the condition needs `18q + 4 ≤ 1024`:

    | preset | q | 18q + 4 | at 18 layers |
    |---|---|---|---|
    | `ultraCompact400KBZk` | 55 | 994 | holds |
    | `compact400KBBalanced` | 58 | 1048 | fails |
    | `compact400KBFast` | 62 | 1120 | fails (17 layers already give 1058) |

  - Where the protocol opens the mask matrix: the PCS opens it only at `ζ` and at
    its own layer's query points. The quotient of circuit `pos` contains
    `L_first·(−U_pos + U_{pos−1})`, so the quotient openings expose mask columns
    `pos` and `pos − 1` at layer(pos)'s query points.
  - Each mask column is therefore read by at most two circuits. It is exposed at
    no more than `3 + 3q` points, which is 172 / 181 / 193 against 1024 at the
    three presets, for any number of heights.
  - The per-mask theorem `hiding_hvzk_heights_mask`
    (`Exec/Zk/HidingHvzkHeightsMask.lean`) samples each mask on its own point set
    and generalises the old theorem (`HGood.toM`). Its count follows from
    `ZkKey.check` and the shape (`maskCountP_of_check_shape`,
    `Exec/Zk/WholeProofMaskFloor.lean`), with no limit on the number of heights.
  - The whole-proof statement uses the per-mask simulator, so the Balanced and
    Fast preset theorem is not limited to 16 distinct active heights.
  - This matters for Ix. The outer system has 67 circuits with
    witness-dependent heights between `2⁹` and `2²⁶`, so 17 or 18 distinct heights
    are possible in principle.
  - The exported outer shapes (`stark-128-*.shape.txt`) list the circuits'
    widths and constraints but not their heights, which depend on the witness.
    The number of distinct heights of real outer proofs is therefore not
    determined by the key.

The completeness rows (`StarkChecksHonest`, `FriQueriesHonest`,
`PrunedComplete`, `ClaimsCommitmentsHonest`) are not hypotheses of the
zero-knowledge theorem. They show that the prover model is the prover whose
bytes the verifier accepts, which is what ties the theorem to the Rust prover.

## Progress towards the whole-proof theorem

- **Single-proof bytes.** `P3/ByteZkSingle.lean`: the byte-level prover and
  simulator output `encodeZkSingle` and start from the single-proof challenger
  (`singleInit`, the first message split around the stage-1 commitment and
  tied to `firstMessage` by `observeAll_firstMessage_single`); the statement
  carries the claims. The byte obligations are stated once (`…Gen`) for any
  statement type, initial state and output encoding, with the batch statement
  an instance.
- **The shipped challenge decoding.** `P3/DecodeZk.lean`: `decH` reads the
  multi-height challenge record `HChal` from the verifier's own challenges
  (`zkChallenges`, the tensor schedule), with the decoded weights proved equal
  to the verifier's multipliers in its reduced openings
  (`toModel_reducedOpeningsTensor`) and the decoded query points equal to the
  LDE points it reads (`mem_layerPts`); repeated query indices are merged, so
  the single-circuit `Chal`/`Good` (which needs distinct points) is not the
  right target for the shipped queries, `HChal`/`HGood` is. The bad set over
  the uniform sample (ζ, r₀, r₁, opening challenges, β₀) has probability at
  most `3/p² + k_open/p³ + 2/p³` (`avg_algBad_betaBad_le`), and a good sample
  gives `HGood` and the `β₀` condition (`hGood_of_not_bad`), given shape facts
  (heights powers of two, `Den = X^N − 1`, row counts, `W_R ≥ 4`).
- **Challenge conditions discharged.** `P3/GoldilocksExt3ConjPow.lean`:
  `hinj_of_not_mem_range`, `hdisj_of_not_mem_range` (the `A₀`-th powers of the
  conjugates of `ζ ∉ F` are distinct and outside `F`, for `A₀` a power of two);
  `Exec/Zk/HidingHeightsAveraged.lean`, `hiding_hvzk_heights_fri_avg_fp3`:
  the multi-height theorem averaged over uniform `(ζ, β₀)`, with loss
  `1/p² + 2/p³ + ε_rest`.
- **Salted commitments with the same oracle.** `Theory/Oracle/SaltedTreeZk.lean`:
  commit-and-open with salted leaves is HVZK in the ROM (`hvzkRom_openProve`,
  binary tree `hvzkRom_proveTree`), with loss
  `εfresh + 2·(Q₂ + N)·|unopened|/|Salt|`, given the opened-rows law
  `OpenedRowsLaw` (the opened rows of the real prover have the law of the
  simulator's rows). The proof object carries every digest in query order and
  the opened rows and salts. The argument: lazy sampling equals sampling the
  `N` answers in order up to a non-fresh query (`abs_expect_sub_avg_stream`);
  the unopened leaves' entries are hidden keys of the log
  (`abs_expect_agree_sub_le_prob`), so the honest log can be replaced by its
  public part. `Theory/Oracle/SaltedMmcsZk.lean` instantiates this for
  Plonky3's mixed-height salted MMCS: `mmcsCommit` equals `Merkle.root` of the
  salted matrices (`run_mmcsCommit`), with its exact query count, labelled
  stream log and freshness bound (one salt hit and one compression hit per
  injected level), giving `hvzkRom_mmcs` / `hvzkRom_hidingMmcs`.
- **The honest single prover.** `Exec/Zk/HidingProver*.lean`: an oracle-level
  prover `hidingSingleProofO` / `hidingSingleProve` (output `encodeZkSingle`)
  that commits every height group with the salted mixed-height MMCS, derives the
  challenges with the single-proof challenger, folds with the shipped schedule,
  grinds and opens; run lemmas against a fixed oracle; acceptance by the single
  verifier (`hidingSingleComplete_of`) from named obligations
  (`StarkChecksHonest`, `FriQueriesHonest`, `PrunedComplete`).
- **The whole-proof theorem.** `Exec/Zk/WholeProofZk.lean`:
  `nizk_hidingSingle` (via `hvzkRom_hidingSingle`, `nizk_hidingSingle_parts`
  and `nizk_of_hvzkRom`) bounds the distinguishing advantage between the bytes
  of the memoized prover `wholeProve`, run after key generation, and the bytes
  of `wholeProofSim`, which sees only the key, the claims with keygen's table
  and a programmable oracle. The simulator runs the code on a public dummy
  under the programmed answer stream to read the challenges, lays out the
  per-mask simulated view (`assembleM` on a uniform core, for the circuit of
  the record `toC cl c`) and reruns the code on that layout with the same
  answers. The hybrid step is `LayHybridClose` (`Exec/Zk/WholeProofHybrid.lean`),
  from the freshness of the three stream runs, the agreement of fresh runs and
  the hidden-key bound. The query bound, the real and dummy freshness, the
  layout opening, the challenge laws, the bad-record bound and both
  unpredictability bounds are discharged; the theorem is conditional on shape
  conditions, the interface of the concrete maps (`LayReproducesP`,
  `ClaimShapeEq`, `SameDimsK`), the key origin `CodeKeysFrom` and the residuals
  `LayoutFresh`, `FreshAgree`, `HiddenUnhit`. The decidable shape conditions
  hold on the `ultra_compact_400kb_zk` single fixture
  (`CertiFriTest/Stark/V6ZkWholeProofZk.lean`,
  `CertiFriTest/Stark/V6ZkWholeProofZkMemo.lean`).
- **A modelling finding.** The ideal byte model of `P3/ByteZk*.lean` sends the
  whole view as the last message, while the real transcript interleaves it with
  the challenges (accumulators before `α`, opened values before the schedule,
  final polynomial before the query indices). It is therefore not one side of a
  hybrid with the real prover; the whole-proof theorem works with the real
  transcript directly.
- **Open for the byte level:** that the byte challenger's output has the law of
  the uniform sample up to chain collisions and rejection failures
  (`ShippedBadBound` parts (1)–(2)); the remaining byte obligations
  (`P3/ByteZkObligations.lean`, not yet compiled); `OpenedRowsLaw` for the
  STARK rows; relating the proof object of `hvzkRom_openProve` to the pruned
  `HidingMultiProof`; and the honest single prover
  (`Exec/Zk/HidingProver*.lean`, not yet compiled).

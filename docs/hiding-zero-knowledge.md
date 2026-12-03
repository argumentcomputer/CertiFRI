# Zero knowledge of the hiding (`v6-zk`) STARK

Status: honest-verifier zero knowledge of the algebraic view of one active
circuit is proved exactly (distance `0`) in the base-field model the Rust
prover implements, for every challenge outside a bad set of probability at most
`|F| / |K|` plus the randomizer-span failure. The Fiat–Shamir step (HVZK of a
public-coin protocol ⇒ NIZK against `Q`-query adversaries in the random-oracle
model, with oracle programming) is proved generically. What remains is listed
at the end. Axiom pins: `Proofs/CertiFriProofs/Audit128/ZeroKnowledge.lean`.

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

1. **Circuits of different heights — proved, built.** Every Aiur
   zero-knowledge proof commits circuits of several heights
   (`ZkBackend::prove`).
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

Target: for the shipped hiding preset (`ultraCompact400KBZk`, the only hiding
`FriParams` in `CertiFri/MultiArity.lean`), the bytes `encodeZkSingle p` of the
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

The remaining modelling step is an oracle-level honest prover that produces
exactly this object: it commits every matrix group of a height with the salted
mixed-height MMCS (`hidingMmcs` over `prunedMmcs`), derives the challenges with
the single-proof challenger (`v6ZkSingleInit`, `firstMessage`), folds the FRI
input with the shipped arity schedule, grinds, and opens. Its correctness is the
statement that the Lean single-proof verifier accepts its output (completeness,
the counterpart of `Exec/Stark/CompletenessPinned.lean` for the hiding shape),
which ties the model to the bytes the Rust prover writes; the hypotheses of the
final theorem are then checked on the hiding fixtures of
`CertiFriTest/Stark/V6ZkSingle.lean`.

## The loss as a function of the queries, and the salt length

`wholeZkLoss` (`Exec/Zk/WholeProofZk.lean`) for a distinguisher making `Q₁`
oracle queries before it sees the proof and `Q₂` after is

```
ε(Q₁, Q₂) = 2·Q₁·(LS/2¹²⁸ + (NN + nT + 1)/2²⁵⁶)        unpredictability, both sides
          + 2·(Q₂ + M)·U/2¹²⁸                           hidden unopened leaves
          + LS·M/2¹²⁸ + (NN + nT)·M/2²⁵⁶                freshness of the honest run
          + 3/p² + kOpen/p³ + 2/p³ + rejBad + nT²/2²⁵⁶   bad challenges
```

where `LS` is the number of salted hash inputs of the proof (one per leaf row
and per injected shorter-height row, over every salted tree), `U ≤ LS` the
unopened ones, `NN` the compressions, `nT` the transcript queries and
`M = LS + NN + nT`. Collecting the terms linear in the queries:

```
ε(Q₁, Q₂) ≤ (Q₁ + Q₂) · 2·LS / 2¹²⁸  +  3·LS·M / 2¹²⁸  +  2⁻¹²⁶
          = (Q₁ + Q₂) · 2^-λ  +  ε₀ ,   λ = 127 − log₂ LS
```

Per preset. The three hiding presets (`ultraCompact400KBZk`,
`compact400KBBalanced`, `compact400KBFast`) all have `logBlowup = 4`, and the
hiding system caps traces at `2^(32−2−4) = 2²⁶` rows, so the largest LDE has
`2³⁰` rows at every preset; the query count does not enter the salt terms.

- A mixed-height input tree of height `2³⁰` has fewer than `2³¹` salted inputs:
  `2³⁰` leaves plus at most one injected input per node of each shorter height.
- The three salted input trees (stage 1, stage 2, quotient) therefore have
  `< 3·2³¹` salted inputs between them.
- The FRI round trees add fewer than `2²⁷·8/7`: rows of `2³⁰/8` cosets, shrinking
  by the arity each round.

So at the maximum height `LS ≈ U ≈ 2^32.6`. That gives:

- **per query:** `λ ≈ 94` bits, i.e. `2·LS/2¹²⁸ ≈ 2^-94.4`;
- **query-free term:** `ε₀ ≈ 2^-60`, since `M ≈ 2·LS`.

The preset theorem `nizk_hidingSingle_preset` assumes the coarser budgets
`LS, U, NN ≤ 2³⁷`, which give `λ = 90`. At `Q₁, Q₂ ≤ 2⁶⁴` that is the stated
`< 2⁻²⁴`. Both the per-query term and `ε₀` come from the 16-byte salts; the
algebraic and challenge terms are near `2⁻¹²⁶`.

With an `s`-byte salt, `λ ≈ 8s − 33.6` and `ε₀ ≈ 2^(67.8 − 8s)` at the maximum
height:

| salt bytes | λ per query | ε₀ | extra proof bytes per opened salted input |
|---|---|---|---|
| 16 (shipped) | 94 | 2⁻⁶⁰ | 0 |
| 20 | 126 | 2⁻⁹² | 4 |
| 21 | 134 | 2⁻¹⁰⁰ | 5 |
| 24 | 158 | 2⁻¹²⁴ | 8 |
| 25 | 166 | 2⁻¹³² | 9 |
| 32 | 222 | 2⁻¹⁸⁸ | 16 |

So 21 bytes is the shortest salt with at least 128 bits per query, and 25 bytes
also brings `ε₀` below `2⁻¹²⁸`.

What a longer salt costs:

- A proof opens one salt per query, per height group of each input tree, and per
  FRI round.
- The extra bytes are `(s − 16)·Q·(Σ_trees g_t + R)`, where `Q` is the number of
  queries, `g_t` the number of height groups of tree `t` and `R` the number of
  FRI rounds.
- Worked example: `ultraCompact400KBZk` (`Q = 55`) at the maximum height, with one
  height group per input tree and six rounds (arity 8, from `2³⁰` down to `2¹²`).
  That is 495 opened salts: `+2.0 KB` at 20 bytes, `+2.5 KB` at 21, `+4.0 KB` at
  24, `+7.9 KB` at 32.
- Each further height group adds `Q·(s − 16)` bytes.

This would be a protocol change, in the Rust prover and `Wire.Salt`. It is not
made here.

## The named Props of the whole-proof theorem

**The first whole-proof statement is superseded and is not a headline.**
`nizk_hidingSingle` and `nizk_hidingSingle_preset` (`Exec/Zk/WholeProofZk.lean`)
remain in the tree, but several of their hypotheses are false for the model:

- `hP` and `hS` fail whenever the key has fixed traces
  (`not_proverUnpredictable_preset`, `not_simUnpredictable_preset`);
- `hcomp`, through `RealFresh`, `DummyFresh` and `LayoutFresh`, fails because
  the unmemoized prover repeats queries (`not_progFresh_hidingSingleProofO`);
- `hbad` fails for layers below the opening count
  (`not_wholeBadBound_of_small`, `not_wholeBadBound_of_count`), and at the
  Balanced and Fast presets for more than 16 distinct heights (the old mask
  condition).

The replacement is stated in `Exec/Zk/WholeProofZkMemo.lean`, with:

- the memoized prover started from the key-generation log, with fixed digests
  read from keygen's table;
- the per-mask simulator;
- the keyed unpredictability game.

The table below records the named Props of the first statement and their
status. The aim is a
headline with none of them as hypotheses: each is a property of the honest
prover model or of the simulator, to be proved. The only modelling assumption
is the random oracle itself: the keyed byte hash is modelled as a random oracle.

| Lean name | meaning | status | kind |
|---|---|---|---|
| `StreamAlgLaw` | the challenges read from the real honest run on uniform oracle answers are within `δ` of uniform `(ζ, r₀, r₁, opening challenges, β₀)` | in progress: one draw proved (`expect_rejectM_le`, `expect_ext3M_le`, `baseDrawClose`, `ext3DrawClose`); composition along the run open | prover model |
| `AlgRealizesRun` | the opened values, accumulators, rows, siblings and final polynomial of the honest proof are a public function of `realView` at the run's challenges | open: needs `HidingAlg` computed from the trace | prover model |
| `LayOpens` | the honest code run on the simulator's layout `lay c v` opens exactly the view `v` at challenges `c` | open: needs the concrete `lay` | simulator |
| `SameDims` | the dummy, the honest and the laid-out algebraic parts commit matrices of equal dimensions | open: needs the concrete maps | prover model / simulator |
| `WholeQueryBound` | the honest prover makes at most `N` oracle queries | in progress | prover model |
| `RealFresh`, `DummyFresh` | every query of the real (dummy) programmed run is fresh, except with probability `ε` | in progress; reduced to lazily sampled freshness (`realFresh_of_lazy`, `dummyFresh_of_lazy`) | prover model |
| `LayoutFresh` | the same for the run on the simulator's layout | open | simulator |
| `FreshAgree` | fresh runs with equal dimensions consume the same answers at the same positions: equal challenges, equal bytes, logs equal outside the unopened leaves | open | prover model |
| `HiddenUnhit` | a `Q₂`-query distinguisher hits an unopened leaf's key with probability `≤ ε` | in progress | prover model |
| `ProverUnpredictable`, `SimUnpredictable` at `wholeProve`, `wholeProofSim` | a fixed query is one the prover (simulator) makes with probability `≤ δ` | open for the whole runs; proved for the ideal byte model (`unpredictable_heights`) | prover model / simulator |
| `StarkChecksHonest` | the honest proof passes the shape, residual, accumulator, `ζ` and constraint checks | open | prover model (completeness) |
| `FriQueriesHonest` | the honest proof passes the FRI query, PoW and commit checks | open | prover model (completeness) |
| `PrunedComplete` | the pruned MMCS verifier accepts honest pruned openings | proved on `verified128/complete` (`prunedMmcs_verifyMultiBatch_tree`); to be imported | prover model (completeness) |
| `ClaimsCommitmentsHonest` | the claim commitments are the salted roots of the committed batches | open (definitional for the prover's batches; a direct proof timed out) | prover model (completeness) |
| `HidingAlg` from the trace | the algebraic engine of `hidingSingleProofO` computed from the trace polynomials and the prover's randomness | open (an input today) | prover model |

### Findings of the satisfiability sweep

Some named Props were found to be unsatisfiable by the model. These negative
results are proved and pinned in `Audit128.ZeroKnowledge`.

- **Unpredictability with fixed traces** (`not_proverUnpredictable_preset`,
  `not_simUnpredictable_preset`, `Exec/Zk/WholeProofSweep.lean`).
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
- **Vacuous parts** (`freshAgree_of_not_progFresh`, `hiddenUnhit_false`).
  - `FreshAgree` and `HiddenUnhit` hold vacuously as first stated.
  - They become meaningful after the restatements above.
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
  - Until the whole-proof statement is switched to the per-mask simulator, the
    Balanced and Fast preset theorem is vacuous for proofs with more than 16
    distinct active heights. For those proofs the old condition `mask_count`
    fails at every challenge record, so `WholeBadBound` cannot hold.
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
  `nizk_hidingSingle` (via `hvzkRom_hidingSingle` and `nizk_of_hvzkRom`)
  bounds the distinguishing advantage between the honest bytes
  `encodeZkSingle p` and the bytes of `wholeProofSim`, which sees only the key,
  the claims and a programmable oracle. The simulator runs the honest code on a
  public dummy under the programmed answer stream to read the challenges, lays
  out the simulated algebraic view (`assemble` on a uniform core) with dummy rows
  at the unopened positions and fresh salts, and reruns the honest code on that
  layout with the same answers. The loss is
  `fsLoss + badLoss + 2·Q₁·unpredLoss`; at the hiding presets
  (`ultraCompact400KBZk`, `compact400KBBalanced`, `compact400KBFast`) and query
  budgets `Q₁, Q₂ ≤ 2⁶⁴` it is below `2⁻²⁴` (`nizk_hidingSingle_preset`). The
  dominant terms come from the 16-byte salts: hidden leaves against later
  queries, `2·Q₂·U/2¹²⁸`, and salted keys against earlier queries; the
  algebraic term is about `2⁻¹²⁶`. The decidable hypotheses (opening count,
  heights, `W_R ≥ 4`, query counts, query budgets) hold on the
  `ultra_compact_400kb_zk` single fixture (`CertiFriTest/Stark/V6ZkWholeProofZk.lean`).
  The theorem is conditional on named Props: the hybrid step
  `SaltedFsComposition` (stream freshness, equal challenges from equal
  answers, hidden unopened leaves, the algebraic gap at the run's record), the
  challenge law `StreamAlgLaw` (word-level law of one draw proved in
  `P3/ByteZkBad.lean`), `AlgRealizesRun`, `LayOpens`, `SameDims` for the
  concrete maps, and prover/simulator unpredictability.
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

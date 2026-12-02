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

## The bad challenges

Over Goldilocks and its cubic extension, `Good` fails only if `ζ ∈ F`
(`1/p²`; `ζ^N = 1` and `Den(ζ) = 0` imply it, since `Den = X^N − 1` splits
over `F`) or the randomizer weights fail to span `K`: under tensor batching the
weights are `w_open · (1, r₀, r₁, r₀ r₁)`, failing when `r₀ ∈ F` or `r₁ ∈ F` or
`w_open = 0`, about `2/p² + k_open/p³`. The query conditions cost nothing:
LDE points are `7 · ω^i`, never in a trace domain, and the theorem is stated for
the distinct query points (the transcript with repeated queries is a function
of it). Total `≈ 3/p² ≈ 2^−126.4`, just under a strict 128-bit target. Over the
quadratic extension (`d = 2`, also allowed by `ShapeOk`) the first term is
`1/p = 2^−64`.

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

Hidden: the witness columns of the circuit (main trace and lookup columns)
beyond what the public statement fixes. Public and not hidden: the circuit,
fixed (preprocessed) columns, the claims and messages, which circuits are
active and their heights, and everything the constraint data `Num` carries in
the clear: in batch mode the published shard residual of the lookup argument
(a sum of `mult / (β + fingerprint)` over the shard's messages) depends on the
witness and is revealed. Against: any adversary, statistically, with a bound
on its oracle queries (`Q1` before and `Q2` after it receives the proof).

## What remains

1. Circuits of different heights, whose DEEP quotients enter FRI at later rounds (a lift
   `M(X) · D(X^{A^r})` with `fold^r(M) = 1` and `M` vanishing at the
   conjugates of `ζ` makes the roll-in simulatable; not formalised).
2. Composition of `hiding_hvzk` with `nizk_fiatShamir`: the protocol as a
   public-coin protocol whose commitments are salted Merkle roots computed with
   the oracle, and the hidden-entries bound for unopened salted leaves
   (`Theory/Zk/SaltedMerkle.lean` proves it for a separate Merkle oracle).
3. The byte-level transcript (`P3/TranscriptSim.lean`): the simulator samples
   uniform digests and decodes the challenges by the verifier's rejection
   sampling, so `hiding_hvzk`, which holds pointwise in the challenges,
   applies unchanged; the residual is the bookkeeping of the duplex-sponge
   states (Chiesa–Orrù §7, term `t / |Σ|^min(δ, c)`).
4. Proof-of-work nonces: the honest prover returns the least passing nonce;
   the simulator reproduces it against the programmed oracle.

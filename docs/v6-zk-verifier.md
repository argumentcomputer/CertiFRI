# The multi-stark `v6-zk` verifier: specification, port and soundness plan

Status (2026-11-30, branch `jcb/ep1-zk-verifier`): the executable verifier is
ported and agrees with multi-stark on every test vector (honest proofs
accepted, 25 kinds of tampered proofs rejected). **No soundness theorem covers
it yet.** What is proved is listed in [What is proved](#what-is-proved); the
plan for the rest is in [Soundness plan](#soundness-plan).

## 1. Scope and sources

The verifier checks one multi-stark proof made under
`GoldilocksBlake3V6ZkConfig` (protocol `v6-zk`), the configuration of
`ix compress --stark-128-zk` (Endpoint 1, `ShrinkMode::Stark128Zk`).

| What | Where (revision) |
|---|---|
| STARK verifier, `is_zk` paths | CertiFRI `multi-stark/src/verifier.rs` (9ae7dc7): `verify_multiple_claims` :221, `verify_after_challenges` :310, `verify_shape` :661 |
| Shape prefix of the transcript | `multi-stark/src/system.rs:502` (`observe_shape`) |
| `v6-zk` configuration, seed, challenger | `multi-stark/src/types.rs:3596-3960` (`GoldilocksV6ZkConfig`, `build_v6_zk_challenger_seed` :3613, `with_options` :3699, `initialise_challenger_for_mode` :3947) |
| Hiding PCS (domain doubling) | `multi-stark/src/p3_adapter/spill_zk.rs:1522` (`HidingSpillableTwoAdicFriPcs::verify`) |
| Hiding Merkle tree (salted leaves) | `multi-stark/src/p3_adapter/zk.rs:455-791` (`hash_leaf_rows_with_salt`, `verify_hiding_multi_batch` :572) |
| Constants, HVZK floor | `zk.rs:24` (`ZK_LEAF_SALT_BYTES = 16`), `:33` (`ZK_RANDOMIZER_WIDTH = 4`), `:166` (`min_zk_log_degree`, arity-aware since CertiFRI 2c2f50a) |
| Tensor FRI, grinding admissibility | `multi-stark/src/p3_adapter/fri_batching.rs:253` (`pow_witnesses_admissible`), `:277` (`verify_fri_with_batching`), `:398` (`tensor_shape_within_tier2_cap`) |
| Endpoint 1 wrapper | ix `crates/stark-shrinker/src/plonkish.rs` (`origin/jcb/ixcc` and `remediation/t4-ix-stark`): `ENDPOINT1_PROFILES`, `check_endpoint1_outer_layout` (exactly one circuit, height fixed by a preprocessed matrix), `OuterSystem::verify_bytes` |
| ix floor fix | ix 6cb0725a2 (`remediation/t4-ix-stark`): `min_zk_log_degree_for_arity`, enforced in `verify_bytes` and in the envelope header check; ix still pins multi-stark at CertiFRI e815d47 |

The Lean port:

| Lean | File |
|---|---|
| `CertiFri.Stark.verifyZk` (generic) | `CertiFri/Stark/Zk.lean` |
| `CertiFri.P3.hidingMmcs` | `CertiFriP3/HidingPruned.lean` |
| `CertiFri.P3.verifyV6Zk`, `verifyEp1Zk`, `verifyEp1ZkIxPin` | `CertiFriP3/V6Zk.lean` |
| Tests | `CertiFriTest/Stark/Zk.lean`, `ZkVector.lean`, `ZkDiff.lean` (`lake exe certifri-zk-diff`) |
| Vector generator (Rust) | `CertiFriTest/vectors/stark_zk/` |
| Lemmas | `Proofs/CertiFriProofs/Exec/Zk/VerifierZk.lean` |

## 2. What `v6-zk` adds to `v6`

`v6-zk` keeps the `v6` STARK (tensor-batched multi-arity FRI over
`Fp[X]/(X^3 - X - 1)`, BLAKE3 `derive_key` domain separation, `vk_digest` in
the shape) and changes the following. Every item is checked by the Lean
verifier as stated.

1. **Domain separation.** Transcript `derive_key("multi-stark/v6-zk/transcript/single")`,
   Merkle leaf `".../v6-zk/merkle/leaf"`, node `".../v6-zk/merkle/compress"`
   (`types.rs:3947`, `spill_zk.rs:654`). Lean: `challenger3V6ZkSingle`,
   `zkBaseHasher`/`zkExt3Hasher` (`DomainSep.v6ZkSingle`).
2. **Seed.** `"multi-stark/v6-zk"` then, as `u64` LE: `3, 2, 0, 1, 16, W_R,
   min_log_degree, log_blowup, cap_height, log_final_poly_len, max_log_arity,
   num_queries, commit_pow, query_pow` (`types.rs:3613`). Lean: `v6ZkSeed`.
   The `min_log_degree` in the seed is the configuration's: arity-aware at
   CertiFRI ≥ 2c2f50a (9 for `ultraCompact400KBZk`), legacy `log2(next_pow2(2q + 2D))`
   at e815d47 (7), which is what ix ships today. See §5.
3. **Salted Merkle leaves (hiding MMCS).** Every hashed group of rows gets a
   16-byte salt appended: `leaf = H_leaf(LE bytes of the rows of the height group ‖ salt)`;
   injections are `compress(node, H_leaf(rows ‖ salt))` (`zk.rs:455,572`). The
   opening proof carries the salts, per height group (tallest first), per
   distinct node of that layer above the queries (ascending), and the pruned
   sibling digests. Both the trace commitments (base rows) and the FRI
   codewords (`ExtensionMmcs`: extension rows flattened, 24 bytes per element)
   are salted. Lean: `hidingMmcs`.
4. **2x odd-coset LDE.** Every committed polynomial has degree below twice its
   domain (`T = T₀ + Z_H·b`): the PCS verifies every matrix on a domain of
   `2^(k+1)` points (`spill_zk.rs:1522-1545`), while the STARK uses the trace
   domain of `2^k` points for `ζ·g`, the selectors and the vanishing
   polynomial. Lean: `doubleDomains` inside `openingClaimsZk`.
5. **Blinded quotient.** `q_zk = max(d, 1).next_power_of_two()`
   (`Circuit::quotient_degree_for(true)`), and each circuit opens `2 q_zk`
   blinded chunks (`c'_k = c_k − ρ_{k−1} + X^N ρ_k`), recombined at `ζ` as
   `Σ_{i<2q} (ζ^N)^i c'_i(ζ)` (`verifier.rs:621-635`, `zk.rs:200-330`, `shifted_quotient_slices_zk` :223). Lean:
   `Circuit.quotientDegreeZk`, `circuitOkZk`.
6. **Randomizer `R(X)`.** One more matrix in the quotient round, `W_R ≥ 4`
   base columns, opened at `ζ` on the largest trace domain
   (`verifier.rs:413-419,1066-1083`). It enters no constraint; it masks the
   batched FRI codeword. Lean: `openingClaimsZk` (`randMat`), `shapeOkZk`.
7. **Masked accumulators** (only with more than one active circuit,
   `use_zk_acc_mask`, `verifier.rs:343`). One more matrix in the lookup round,
   `(n − 1)·D` columns `U_0 … U_{n−2}`, opened at `ζ` on the smallest trace
   domain (`:405-412`). In circuit `p` the lookup boundary term is injected on
   the *first* row, normalised by `1/n` instead of `1/(n·g)`, and corrected:
   `Δ_p = acc_{p+1} − acc_p − [p+1<n] U_p(ζ) + [p>0] U_{p−1}(ζ)` (`:513-592`).
   Lean: `masked`, `maskDelta`, `circuitOkZk`.
8. **Shape.** `log_degree ≥ min_log_degree` (HVZK floor), `log_degree ≤
   31 − log_blowup`, `log_degree + 1 + log2(q_zk) ≤ 32`, `q_zk ≤ 2^log_blowup`,
   `W_R ≥ 4`, `log_blowup ≥ 1` (`verifier.rs:689-700,952-990`). Lean:
   `shapeOkZk`, `ZkParams.ofFri`.

Not ZK-specific, but enforced by the same Rust code path and ported:
`pow_witnesses_admissible` (a zero-bit grinding witness must be zero),
`tensor_shape_within_tier2_cap` (`log_max_height ≤ 32`, `k_col + k_open ≤
32`, on the doubled shape), and `ζ` outside the domain of every inactive fixed
trace (`verifier.rs:451-462`; the `v6` Lean port omits this check).

## 3. The algorithm (`verifyZk`)

Inputs: the system `sys` (circuits, preprocessed commitment and slots, FRI
parameters), its `vk_digest`, the `ZkParams` (`W_R`, enforced height floor,
`max_log_degree = 31 − lb`, `max_log_quotient_domain = 32`,
`max_quotient_degree = 2^lb`), the seed's `min_log_degree`, the claims and the
proof. Output `Bool`. With `n` active circuits, `masked = (n > 1)`:

1. `shapeOkZk`: as `shapeOk` of `v6` with the changes of §2.8, plus: the lookup
   round has `n + masked` matrices (the mask: one row of `(n−1)·D` values),
   the quotient round `n + 1` (the randomizer: one row of `W_R` values),
   quotient rows of `2·q_zk·D` values.
2. The lookup sum leaving the last active circuit is zero.
3. `powAdmissible`.
4. Transcript: `s₀ = new(seed)`; observe `3, 2, vk_digest`; then `v6`'s
   `firstMessage` (circuit sizes, activation bitmap, preprocessed commitment,
   stage-1 commitment, log heights, length-prefixed claims); sample `β`, observe
   it, sample `γ`, observe it.
5. Claims accumulator `Σ 1/(β + fingerprint_γ(claim))`; every denominator
   nonzero.
6. Observe the stage-2 commitment and the intermediate accumulators, sample
   `α`, observe the quotient commitment, sample `ζ`. `ζ ≠ 0`, `ζ^(2^k) ≠ 1` for
   every active trace and every inactive fixed trace.
7. Opening claims: stage 1 (each active trace at `ζ, ζ·g`), stage 2 (same, plus
   the mask at `ζ` on the smallest domain), quotient (each circuit's chunks at
   `ζ`, plus the randomizer at `ζ` on the largest domain), preprocessed (as
   `v6`); every domain doubled.
8. `tensorCapOk` on their shape; the opening proof (`verifyClaimsFromTensorMultiArity`
   with the hiding commitment schemes): observe every claimed value, sample the
   tensor challenges, fold with the canonical multi-arity schedule, check
   grinding, query, Merkle (salted) and final polynomial.
9. For each active circuit, the constraint values (graph zeros, then logUp
   values with the boundary term of §2.7), folded with `α`, times
   `1/Z_H(ζ)`, equal the recombined `2·q_zk`-chunk quotient.

`verifyEp1Zk` additionally requires one circuit with a fixed trace and FRI
parameters in `{ultraCompact400KBZk, compact400KBBalanced}`, with
`ZkParams = v6ZkParams fri` (arity-aware floor 9, `W_R = 4`).

## 4. Lean versus Rust: deliberate differences

* The system is trusted input (the verifying key). `check_well_formed`, the
  preprocessed-commitment root count and the preprocessed height checks of
  `verify_shape` are properties of the key, not of the proof, and are not
  rechecked. An Endpoint 1 verifier pins the key (T1.7).
* Commitments are single digests: cap height 0 only, as Endpoint 1 requires.
  Root counts are a decoding matter.
* The FRI schedule is the canonical one (`scheduleOfShape`); Rust accepts any
  schedule the proof declares that lands every input height on a round. Lean
  rejects a non-canonical schedule (completeness only).
* Repeated query indices: Rust compares the rows of duplicate queries; Lean
  checks each query along its own restored path. The two agree unless the
  salted hash collides.
* A failed check gives `false`, not an error; out-of-range reads give zero
  where Rust panics (excluded by `shapeOkZk`).

## 5. The two seeds ix can meet

ix pins multi-stark at CertiFRI e815d47, before the arity-aware floor: its
`v6-zk` seed binds `min_log_degree = 7` for `ultraCompact400KBZk` (8 for
`compact400KBBalanced`), while ix 6cb0725a2 enforces the arity-aware floor 9
on the trace heights and in the envelope header. CertiFRI ≥ 2c2f50a binds 9 in
the seed. `verifyV6Zk` takes the seed's value as a separate argument:
`verifyEp1Zk` is the CertiFRI ≥ 2c2f50a transcript, `verifyEp1ZkIxPin` the
e815d47 one; both enforce floor 9. The tests run both (vectors from both
provers). Bumping ix's pin (T1.2) retires `verifyEp1ZkIxPin`.

## 6. Differential tests

`CertiFriTest/vectors/stark_zk` proves five statements with multi-stark,
checks each with multi-stark's verifier, replays `β, γ, α, ζ`, applies 25
named tampers and records multi-stark's verdict on each:

| Vector | Content |
|---|---|
| `zk_single_small` (committed) | 1 circuit, no fixed trace, 32 rows; lb 2, binary FRI, lfp 0, q 6 |
| `zk_multi` | 4 circuits (masked accumulators), heights 256/256/256/128, grouped lookups, extension constraints; lb 2, 4-ary FRI, lfp 1, q 16, grinding 1/3 bits |
| `zk_multi_sparse` (committed) | same, circuit 1 inactive (3 masked, an inactive fixed trace) |
| `zk_ep1_ultra` | Endpoint 1 `ultraCompact400KBZk` (lb 4, 8-ary, lfp 8, q 55, qpow 30), 1 circuit with a fixed trace, 2^12 rows |
| `zk_ep1_balanced` | Endpoint 1 `compact400KBBalanced` (q 58, qpow 28), same circuit |

For each vector the Lean side checks (`CertiFriTest.Stark.Zk.checks`): the
seed and configuration are multi-stark's; `β, γ, α, ζ` are multi-stark's; the
honest proof is accepted (and by the Endpoint 1 entry for the EP1 vectors);
every tamper gets multi-stark's verdict (all rejected); four more changed
statements are rejected (wrong `vk_digest`, the other seed, a floor above the
trace, a wrong `W_R`). The committed vectors run at build time (`#guard`); all
run with `lake exe certifri-zk-diff <files>`. Results on the box
(2026-11-30, `~/runs/ep1-l8/logs/gate1-zkdiff.log`): 9 vectors (5 from
multi-stark at 9ae7dc7, 4 from e815d47), 299 checks, 0 failures. Mean Lean
verification time of an EP1 proof (compiled): about 6 ms; multi-stark: about
1 ms.

Regenerate: `cd CertiFriTest/vectors/stark_zk && cargo run --release -- --out <dir>`;
proofs are randomized (hiding), so files differ run to run.

## 7. What is proved

On `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.

* `CertiFri.P3.hidingMmcs_accepts`, `hidingMmcs_query`: an accepted hiding
  opening is an accepted opening of the certified Merkle tree
  (`Merkle.verifyOpenings`) over salt-augmented rows, whose first entries are
  the opened rows (`augmentRows_real`).
* `CertiFri.P3.hidingMmcs_binding`: two accepted hiding openings under one
  root that address the same row of a matrix open the same row, or the salted
  hasher collides.
* `CertiFri.Exec.Zk.verifyZk_accepts`: an accepting run, check by check.
* `claimShape_doubleDomains`, `claimPoints_doubleDomains`,
  `claimValues_doubleDomains`, `widthsUniform_doubleDomains`,
  `commitments_doubleDomains`: doubling the domains changes only the degree
  bounds; the transcript of the opening proof reads the same values.
* `openingClaimsZk_unmasked`: with one active circuit (Endpoint 1) the `v6-zk`
  claims are the `v6` claims plus the randomizer, doubled.
* `sum_maskedDelta`, `maskDelta_one`: the masks telescope out of the global
  lookup balance; with one circuit there is no mask.

Already in CertiFRI and reused: `salted_merkle_binding_of_no_collision`,
`salted_sponge_soundness_le`, `zk_oddCoset_blinding_agrees_on_trace`,
`zk_oddCoset_blinding_natDegree_lt`, `zk_quotient_telescoping_sum`,
`zk_quotient_degree_lt`, `fp3_tensor4_spans_of_not_base`
(`Proofs/CertiFriProofs/Exec/SoundnessZk.lean`), and the hiding theorem
`v6Zk_hvzk` (`Exec/Zk/V6ZkHvzk.lean`). None of these is about `verifyZk`.

## 8. Soundness statement

**Unique decoding (target of this lane).** The analogue of
`soundness_verifyTensorMultiArityPruned_ud` and its `_lookups_ud` companion
(`Exec/MultiArity/StarkSoundness.lean:3315,3352`) for `verifyZk` with
`hidingMmcs`:

> For a system with `FixedOk`, `HeightOk⁺` (fixed heights fit
> `max_log_degree`), `BoundsLE sys B N`, FRI parameters with
> `2δ + 2^(−lb) < 1`, and any adversary making at most `Q` oracle queries in
> the random-oracle experiment for `verifyZk` (salted leaf hash, compression
> and challenger as oracles; the salts are part of what the adversary commits),
> the probability that the verifier accepts while the committed columns,
> decoded within relative distance `δ` as polynomials of degree below
> `2^(k+1)`, restrict on the trace domains `H_{2^k}` to base-field traces that
> violate a constraint, or whose lookups do not balance with the claims, is at
> most `(Q + q_V) · ε_ZK + c·(Q + q_V)²/|D|`.

`ε_ZK` is `starkErrTensor` with: the PCS error of the doubled shape (with the
randomizer and mask matrices), the constraint-folding term unchanged, the
out-of-domain term with the composition degree of degree-`< 2N` traces and a
quotient of `2 q_zk` chunks of degree `< 2N` (so `deg(Z_H·Q) < (2q_zk + 2)N`),
and the coset term for the doubled LDE cosets. The conclusion (traces exist
that satisfy the constraints and balance the lookups) is the same as `v6`'s:
blinding changes the committed polynomials off the trace domain only.

**Johnson (after Milestone 4 lands upstream).** Replace the UD PCS error by
the Johnson-regime `RbrSound` for `ultraCompact400KBZk` and
`compact400KBBalanced` (as in `goldilocksExt3_ultraCompact400KBZk_sponge_blake3_full`,
on the doubled shape) and the DEEP-ALI step by Milestone 4's list-decoding
per-circuit argument, at decoded degree `2^(k+1)`. To check then (plan D3):
the bits at the production EP1 shape with the doubled LDE
(`log_max_height = k + 1 + 4`, `kCol`, `kOpen` with `W_R = 4` and `2 q_zk·D`
quotient columns) within the proved tensor cap.

## 9. Soundness plan

The `v6` STARK soundness proof (`Exec/Stark/*`, `Exec/MultiArity/*`) is reused
step by step; the steps that change are:

* **Z1 (done) Decomposition and claims.** `verifyZk_accepts`; the transcript of
  the opening proof depends only on the commitments, the claimed values and the
  proof (`claimValues_doubleDomains` …), so `transcriptTailTensorMulti_ufreeTensor`
  and its relatives apply unchanged.
* **Z2 Hiding Merkle in the ROM.** Done: the executable reduction
  (`hidingMmcs_accepts`) and binding (`hidingMmcs_binding`). To do: the
  extraction lemma of `shard_goodTensorMultiPruned` for `hidingMmcs`: run the
  existing `MerkleRO` extraction over leaf type `ZkEntry T` (salts are extra
  width-one matrices the FRI never reads) and project the `.val` entries;
  `salted_sponge_soundness_le` gives the collision term with no loss. (M)
* **Z3 PCS on doubled shapes.** `starkShapeZk` and `claimShape_openingClaimsZk`
  (the `v6` `starkShape` with `logDegree + 1`, the mask and the randomizer);
  `rbrSound_pcsTensorMulti_ud` is generic in the shape. `HeightOk⁺`:
  `k + 1 + lb ≤ twoAdicity`. (S–M)
* **Z4 Columns.** `colPoly` at log-height `k + 1 + lb` decodes to degree
  `≤ 2^(k+1)` (`natDegree_colPoly_le`, `coeff_colPoly_mem_base` unchanged); the
  trace is the restriction to `H_{2^k}`; `T(g·x)` on `H_{2^k}` is the next row.
  `OffCosets` for the doubled cosets. (M)
* **Z5 DEEP-ALI at doubled degree.** `ConstraintFail` (on `H_{2^k}`) and
  `fractionLE_alphaFail` unchanged; `fractionLE_zetaFailZk` with
  `zetaBoundZk`: the composition of degree-`< 2N` columns, and
  `quotientValue (2 q_zk)` as the value of `Σ_{i<2q} X^{iN} c'_i`
  (degree `< (2q_zk + 1)N`, `zk_quotient_degree_lt`). (L: the analogue of
  `Shard.lean`/`Link.lean`, ~1.5–2k lines)
* **Z6 Lookups with masks.** Per circuit, the logUp constraints with the
  first-row injection (selector value `N` at `1`, normalised by `1/N`) give
  `Σ_rows terms = Δ_p(1)`; over the circuits `sum_maskedDelta` (done) gives
  `acc_n − acc_0`. One circuit: unchanged from `v6` (last row, `1/(N·g)`).
  The generalisation of `lookupSum_of_not_constraintFail`. (M)
* **Z7 Assembly and instantiation.** `soundness_verifyZkPruned_ud` and
  `_lookups_ud` from Z1–Z6 and the existing `prob_not_goodLogTensorMulti_le`
  machinery; instantiate over `GoldilocksExt3` at the two EP1 profiles with
  `v6ZkParams`; discharge the side conditions of the one-circuit EP1 system.
  Then the Johnson replacement after Milestone 4. (M, then M)

Estimated total: L (Z5 is the bulk); Z2, Z3 and Z6 can proceed in parallel.

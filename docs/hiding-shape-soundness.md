# Soundness of the hiding (`v6-zk`) proof shape

Status: end-to-end soundness of the hiding batch verifier is proved in the ideal
model (Johnson regime, multi-arity, any number of active circuits; lookup
balance for one shard). Milestone M6 of
`docs/verified-128-bit-stark-design.md` (G5).

## The executable verifier

`CertiFri/Stark/VerifierZk.lean` (Mathlib-free):

- `shapeOkZk hp sys proof` — `verify_shape` with `is_zk`: one extra quotient
  matrix (the randomizer, `W_R` columns), one extra lookup matrix (the boundary
  mask, `(n - 1) * d` columns) when `n > 1` circuits are active,
  `2 * q_zk` quotient slices with `q_zk = nextPowerOfTwo (max maxConstraintDegree 1)`,
  the floor `minLogDegree ≤ k`, `q_zk ≤ 2 ^ logBlowup`,
  `k + 1 + log₂ q_zk ≤ maxLogQuotientDomain`, `W_R ≥ 4`, `logBlowup ≥ 1`.
- `openingClaimsZk` — every matrix at `logDegree = k + 1` (the PCS doubles each
  domain), successor of `ζ` on the trace domain (`nextPoint k`), the mask
  appended to the lookup commitment on the smallest trace domain, the
  randomizer appended to the quotient commitment on the largest.
- `constraintsOkZk` — for `n ≤ 1` it *is* `constraintsOk sys.hidingView`; for
  `n > 1` it is `circuitOkMasked` (first-row injection, mask-corrected delta).
- `zetaOkZk`, `checkAfterChallengesTensor{,MultiArity}Zk`,
  `verifyTensor{,MultiArity}Zk`, `shardOkTensor{,MultiArity}Zk`,
  `verifyBatchTensor{,MultiArity}Zk`.
- `hidingMmcs inner` — the salted MMCS: `inner` over `T ⊕ S` opened on
  `dims ++ saltDims` (one width-1 virtual matrix per height group), each
  query's rows followed by its salts.

## What is proved

All in `Proofs/CertiFriProofs`, axioms pinned in `Audit128/HidingShape.lean`
(the standard three only).

`Exec/Stark/ShapeZk.lean`: the shape facts (`shapeZkFacts_of_shapeOkZk`,
`active_of_shapeOkZk`, `claimShape_openingClaimsZk`,
`logMaxHeight_hidingShape_le`), the reduction of the check at `ζ` for one
active circuit (`constraintsOk_hidingView_of_checkAfterChallengesTensor{,MultiArity}Zk`),
`hidingMmcs_accepts`, the definitions `shardColsZk`, `ZetaFailZk`,
`OffCosetsZk`, `zetaBoundZk`, `cosetBoundZk`, `fractionLE_zetaFailZk`.

`Exec/Stark/JohnsonBall.lean`: `exists_wordBallFinset`, the Johnson list bound
for any family of words at any height; `exists_ballFinset` (ordinary shape)
and `exists_ballFinsetZk` (hiding shape) are both instances.

`Exec/Stark/JohnsonZk.lean`:

- `widthsUniform_openingClaimsZk`, `point_of_mem_openingClaimsZk` (every
  opening point of a matrix committed at log-height `h` is `ζ` or
  `ζ · g_{h - 1}`).
- `circWordZk`, `InBallZk`: the committed words of an active circuit, read at
  log-height `k + 1 + lb`, and its Johnson ball of tuples of degree at most
  `2 ^ (k + 1)`. `ConstraintFailJZk`, `AlphaFailJZk`, `ZetaFailJZk`: the
  events `CircCFail`, `CircAFail`, `CircZFail` of `System.hidingView` for every
  tuple of the ball.
- `fractionLE_alphaFailJZk` (`L · (constraintBound - 1) / |K|`),
  `fractionLE_zetaFailJZk` (`L · zetaBoundZk / |K|`),
  `fractionLE_offCosetsZk` (`cosetBoundZk / |K|`, at most `4 C + 2` matrices).
- `claimsFail_of_zetaFailJZk`: a proof that passes `shapeOkZk`,
  `constraintsOk sys.hidingView` and `zetaOk`, with `ζ` off its cosets and
  `ZetaFailJZk`, has failing hiding opening claims.

`Exec/Stark/StateZk.lean`:

- `shapePointsZk`, `claimPoints_openingClaimsZk`: the opening points of the
  hiding claims are a function of the shape and `ζ`.
- `ShardView.shapeZk`, `SupportedZk` (first domain in the field, final height,
  bitmap length, height `≤ maxLogDegree + 1 + lb`, tensor cap),
  `ShardView.CheckZk` (the hiding verifier's `shapeOkZk`, `constraintsOkZk`,
  `zetaOkZk` on some proof with the view's commitments and values),
  `pcsMsgMultiZk`, `pcsTTensorMultiZk`, `sdoomedTensorMultiJLZk`,
  `roundErrJZk`.
- `fractionLE_sdoomedTensorMultiJLZk`: round errors `0, 0`,
  `L · (constraintBound - 1) / |K|`,
  `L · zetaBoundZk / |K| + cosetBoundZk / |K|`, `εpcs`, given the round errors
  `εpcs` of the opening protocol at every supported hiding shape.
- `prob_not_goodLogTensorMultiSpongeJZk_le`: a bad sponge log for the hiding
  state function has probability at most `N · εmax + 3 N² / (2 |D|)`.
- `good_of_sdoomedTensorMultiJLZk`: for a system with one circuit, a doomed
  full transcript on which `CheckZk` holds, the proof-of-work checks pass and
  the opening protocol accepts has no `ConstraintFailJZk`.

`P3/GoldilocksExt3JohnsonStarkZk.lean` (`ultraCompact400KBZk`, `θ = 37/128`,
`L = 10`):

- `roundErrJZk_le_128`: every round error is at most `(3/4) / 2^128` under
  `hC : 4 · 2^128 · (L · (constraintBound sys 3 - 1)) ≤ 3 p³` (unchanged) and
  `hZ : 4 · 2^128 · (L · zetaBoundZk sys + cosetBoundZk sys) ≤ 3 p³`. The
  `ζ` round roughly doubles: `zetaBoundZk` has columns of degree `2^(k+1)` and
  `2 q_zk` quotient chunks, and
  `cosetBoundZk = 8 (C + 1) 2^(maxLogDegree + 1 + lb)`.
- `rbrSound_pcsTensorMultiJZk_ultraCompact400KBZk`: the shape-generic PCS
  theorem at the hiding shape.
- `prob_not_goodLogZk_ultraCompact400KBZk`: the bad-log bound with
  per-query error `(3/4) / 2^128`, for `32 ≤ fslots`, `56 ≤ slots`,
  `32 ≤ width`.

`Exec/Stark/HidingMmcs.lean`: `hidingMmcs_prunedMmcs_opens` and
`hidingMmcs_prunedMmcs_binding`: two openings that `hidingMmcs (prunedMmcs H)`
accepts under one root and one list of matrices, at queries addressing the
same row of a real matrix, open the same row, or `H` collides. The salt
matrices do not change the height of the tree
(`maxLogHeight_append_saltDims`).

## End-to-end soundness in the ideal model

Proved, for `verifyBatchTensorMultiArityZk` instantiated with the salted
commitment scheme against the sponge oracle, for any number of circuits and
of active circuits per shard. Axioms pinned in `Audit128/HidingBytes.lean`.

**Salts.** A salt is a value `s : S` carried into the oracle field by a map
`ι : S → K`: an input leaf hashes `rows.map embed ++ [ι s]`
(`inputHasherZk`), a folding leaf the base coordinates of its extension
entries then `ι s` (`friHasherZk`, Rust's `ExtensionMmcs` over the hiding
scheme). A salted pruned opening is then a plain one at `dimsZk dims =
dims ++ saltDims dims` (`Exec/Stark/HidingRun*.lean`), and the committed rows
are read through `unsaltCom` (`Exec/Stark/HidingModel.lean`); the
round-by-round theorems of the opening protocol apply unchanged to the
unsalted readings. `unpruneZk` (`Exec/Stark/HidingUnpruneBatch.lean`)
restores the Merkle paths of an accepted pruned hiding check and gives its run
facts.

**More than one active circuit.** The check with masked intermediate sums is
sound: on the trace domain the first-row selector is non-zero only at `1`, so
circuit `pos` reads the masks only through `μ_p = U_p(1)`, one value shared by
consecutive circuits, and the `μ` terms telescope away
(`lookupSum_of_forall_not_circCFailMasked`, `Exec/Stark/MaskedZk.lean`). The
mask columns form one tuple of the same shard-wide Johnson ball as the traces
(`InShardBallZkMasked`, `Exec/Stark/JohnsonMaskedZk.lean`), so the list size
stays `L`. The out-of-domain degree bound is `zetaBoundZkMasked ≥
zetaBoundZk`.

**Shard-wide balls.** `InShardBallZk` (`Exec/Stark/JohnsonShardBallZk.lean`)
pulls every column of degree `≤ 2^(k+1)` back from height `k + 1 + lb` to the
top subgroup; the link `claimsFailJoint_of_shardZFailJZk{,Masked}` and the
residual identity `toModel_residual_of_shardTupleZk{,Masked}` are the hiding
counterparts of `Exec/Stark/JohnsonShardLink.lean` and
`toModel_residual_of_shardTuple`.

**Theorems.**

- `soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed`
  (`Exec/Stark/SoundnessBatchZkClosed.lean`): any number of shards,
  constraints. The bad event: accepted, within the bounds, and some shard has
  no tuple of its joint Johnson ball satisfying its constraints (the masked
  ones when the shard has more than one active circuit).
- `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed`: one shard,
  constraints and lookup balance: no tuple of the ball both satisfies the
  constraints and has balanced lookup messages (round errors
  `roundErrJ1Zk`, `Exec/Stark/StateTensorJohnsonLogupZk.lean`).
- Both are bounded by `N · εmax + 3 N² / (2 |D|)`, `N = Q + S ·
  shardQueriesPrunedSponge sys B 32`; at `ultraCompact400KBZk`
  (`P3/GoldilocksExt3JohnsonZkClosed.lean`, `θ = 37/128`, `L = 10`)
  `εmax = (3/4)/2^128` under the numeric hypotheses `hB`, `hG`, `hC` and
  `hZ : 4 · 2^128 · (10 · zetaBoundZkMasked + cosetBoundZk) ≤ 3 p³`.

**The height cap.** The joint opening-protocol bound at `θ = 37/128` holds
for a first domain of at most `2^31` points: at `2^32` its `α` condition needs
at most 18 tensor challenges, and the verifier allows 32. A hiding trace of
`2^k` rows is committed at height `k + 1 + lb`, so the hiding system of a key
(`ZkKey.toSystem`) has `maxLogDegree = 32 − 2 − lb` (26 at `lb = 4`), the
`max_log_degree` of multi-stark's hiding configuration, and `shapeOkZk`
rejects every taller trace.
`ZkKey.maxLogDegree_add_five_le_of_toSystem` discharges the height hypothesis
for every hiding key.

## Byte level

Written, not yet compiled (`P3/VerifyBytesZkSound.lean`,
`P3/VerifyBytesZkEp1.lean`; the grammar, faithful computation, query bounds
and simulator pieces `P3/HidingMmcsCongr.lean`, `P3/TranscriptSimZk.lean`,
`P3/ByteQueriesZk.lean`, `P3/ByteFaithfulZk.lean`, `P3/UnpinnedWalkZk.lean`,
`P3/UnpinnedWalkZkWalk.lean` are built). A byte salt enters the ideal oracle
as `saltEmbed : Salt16 → Fp3Model`, injective since `p³ > 2¹²⁸`; a salted
byte leaf is `rowBytes row ++ salt` and maps to the ideal query
`rows (row.map embed ++ [saltEmbed s])`.

`verifyBytesZk_soundness_v6zk` (constraints, any number of shards) and
`verifyBytesZk_soundness_v6zk_oneShard` (constraints and lookup balance,
`P.bounds.shards = 1`), for `Profile.verifyBytesZk` with
`P.fri = ultraCompact400KBZk` and a key that decodes (`decodeZkKey`), has a
system (`ZkKey.toSystem`) and `logBlowup = 4`, under the runnable checks
`FixedOk`, `HeightOk`, `boundsMax < p`, `hC`, `hZ` (and `LookupsPlain`, `hB`,
`hG` for one shard): for an adversary of `Q` byte-level queries,

`(c (Q + N) + SQ) · (3/4)/2^128 + 3 (c (Q + N) + SQ)² / 2^257 + hybridLoss c N Q`,
`c = S + 11`, `N = 1536 + 434896 S`, `SQ = S · shardQueriesPrunedSponge`.

| `Q` | `S = 1` | `S = 16` |
|---|---|---|
| `2^40` | ≈ 84.8 bits | ≈ 83.7 bits |
| `2^60` | ≈ 64.8 bits | ≈ 63.7 bits |
| `2^64` | ≈ 60.8 bits | |
| `2^80` | | ≈ 43.7 bits |

The factor `c = S + 11` comes from ideal theorems that charge every ideal
query; ideal theorems charging only squeeze queries would give `5`, as for the
non-hiding unpinned statement.

## What remains

1. **Single hiding proofs.** Ix ships hiding proofs as one `Proof` under the
   `ZkTranscriptSingle` domain; the byte verifier and the theorems here are
   about batches (`ZkTranscriptBatch`). A single proof is the batch of one
   shard only up to the transcript domain and the claim layout.
2. **Binary folding.** The ideal chain is for the multi-arity verifier
   (`verifyBatchTensorMultiArityZk`); the binary hiding verifier has accept
   definitions only.
3. **The key format.** Ix's `stark-key` has no hiding key format; the one of
   `CertiFriP3/WireZk.lean` is the `v6` layout with the randomizer width and
   the height floor as two more parameters and the vk digest in the
   `ZkVerifyingKey` domain.

## Discrepancies between the Rust verifier and the Lean `v6-zk` model

1. Resolved: `SoundnessZk.minZkLogDegree` takes the folding arity and is the
   floor of `min_zk_log_degree` and `VerifierZk.minZkLogDegree`,
   `log₂ next_pow2(Q · 2^max(a, 1) + 2D)`. The `lb = 4, q = 58` profile is
   8-ary and needs `log N ≥ 9` (`negControl_zk_trap1_arity`). The HVZK
   theorems need a higher floor than the verifier enforces:
   `2 · Q · 2^a + 2 ≤ N` (`log N ≥ 10` for `ultraCompact400KBZk`), or
   `Q · 2^a + 2 ≤ N` for query sets closed under the trace generator
   (`_logN9`). The verifier's floor is the right one and the HVZK model
   over-counts: a query opens one row of each input matrix at the query's
   reduced index (`fri_batching.rs`, `opened_values.len() == indices.len()`);
   the `2^a` folding coset belongs to the commit-phase codeword, the batched
   combination of all matrices including the randomizer `R`, not to input
   rows. A blinded column `T₀ + Z_H · b` (`deg b < N`) is therefore
   constrained by at most `2 Q` base-field values (`T(x)` at each query and,
   through the opened quotient row `Q(x) = C(T(x), T(g x), …)/Z_H(x)`,
   `T(g x)`) and `2 D` base-field equations at `ζ`, `g ζ`: `2 Q + 2 D ≤ N`
   suffices (`log N ≥ 7` at `Q = 55`, `D = 3`), and `Q · 2^{max(a,1)} + 2 D`
   is at least that for every `a`. The HVZK model should take one input
   opening per query (`numOpenings = Q`); the masking of the FRI siblings and
   the final polynomial by `R` is a separate counting condition on `R`.
2. The HVZK model (`Exec/Zk/V6ZkHvzk.lean`) has one FRI randomizer polynomial
   of degree `2^{Σ arities} · finalPolyLen + 1` with a single `randomizerOod`
   value. Rust commits `W_R ≥ 4` base-field columns of degree below
   `2 N_max` inside the quotient commitment and opens all `W_R` at `ζ`.
3. The HVZK model has one trace height for all circuits; Rust allows a height
   per circuit, with the mask on the smallest domain and the randomizer on the
   largest.
4. Rust rejects `ζ` in the domain of an inactive fixed trace and checks
   `q ≤ 2^logBlowup`; the non-hiding Lean `zetaOk` and `shapeOk` do not.
   `zetaOkZk` and `shapeOkZk` do.
5. A line-by-line audit of `VerifierZk.lean` against `verifier.rs`,
   `batch.rs`, `spill_zk.rs`, `zk.rs` and `fri_batching.rs` found the shape,
   the opening claims (log-height `k + 1`, coset shift `1`, successor
   `g_k ζ` on the trace domain, mask on the smallest and randomizer on the
   largest doubled domain, inactive fixed traces at
   `log₂ preprocessedHeight + 1`), the check at `ζ` (signs and indices of
   the masks, first-row injection normalised by `(2^k)⁻¹`), the transcript
   (nothing hiding-specific is absorbed; salts are not observed) and the
   salted leaves identical. Three differences were found, none of which lets
   Lean accept what Rust rejects in a way that matters:
   - Rust's hiding `max_log_degree` was `32 − 1 − lb`, one above the Lean
     hiding system's `32 − 2 − lb`; both are now `32 − 2 − lb` (see the
     height cap below).
   - Rust rejects `preprocessed_opened = Some([])` for a system without
     fixed traces; a decoder reading it as `#[]` accepts a second encoding
     of the same proof (malleability, not soundness).
   - Rust accepts any per-round arity schedule with the right sum; Lean
     requires the canonical one (completeness only).
6. Items 1–3 for zero knowledge are addressed by `Exec/Zk/HidingHvzk.lean`
   (`docs/hiding-zero-knowledge.md`): base-field blinding, one input row per
   query, `W_R` base-field randomizer columns of degree below `2 N` opened at
   `ζ` and at the query rows, the batched FRI polynomial resampled from its
   residue; the floor `log N ≥ 9` suffices. One active circuit (one height).

## The height cap in Rust and in Ix

The Lean hiding system accepts at most `2^(32 − 2 − lb)` rows per circuit
(`2^26` at `lb = 4`), because the joint opening-protocol bound at
`θ = 37/128` holds for a first domain of at most `2^31` points and fails at
`2^32` (its `α` condition would need at most 18 tensor challenges; the
verifier allows 32).

multi-stark now applies the same cap: `GoldilocksV6ZkConfig::with_options`
sets `max_log_degree = v6_zk_max_log_degree(lb) = 31 − 1 − lb`
(`V6_ZK_MAX_LOG_LDE_HEIGHT = 31`), so the prover refuses and the verifier
rejects a hiding trace taller than `2^26` rows at `lb = 4`, and the two
verifiers accept the same proofs; every accepted proof is inside the theorem
(`hiding_height_cap` in `multi-stark/tests/v6_zk_byte_fixtures.rs` pins the
cap; the checked-in fixtures still verify). The cost is a maximum of `2^26`
rows per circuit in one hiding proof at `lb = 4`.

Still to change downstream: Ix's prover (`check_shape_for` in
`crates/aiur/src/trace/stark.rs`, and the `max_log_deg` of
`crates/aiur/src/trace/stark/zk.rs`) accepts `log + 1 + lb ≤ 32` for the
hiding backend, one row-doubling more than multi-stark now proves or
verifies; it should require `log + 2 + lb ≤ 32`, so that an execution of
`2^27` rows fails at shape checking instead of in multi-stark's prover.
Nothing else in the hiding single-proof path caps a circuit's height (the
only other bound is the weighted row budget `2^39`).

The 8-ary presets `compact400KBBalanced` and `compact400KBFast` have joint
opening bounds up to a first domain of `2^32` points, so the cap is a bit
lower than they need (`P3/GoldilocksExt3ZkPresets.lean` takes
`maxLogDegree + 5 ≤ 32`); one cap for every hiding key keeps the system of a
key independent of the profile.

## For the zero-knowledge argument: salts and the transcript

The leaf salts are never observed by the challenger: the transcript absorbs
the Merkle roots and the opened values only (`zk.rs`, `spill_zk.rs`; the
Lean verifiers read salts only inside `hidingMmcs`). Consequences for a
simulator that programs the random oracle:

- the challenges are functions of roots and opened values, so a simulator
  that fixes the opened values (from the algebraic HVZK simulator) and samples
  the roots can program the challenger queries without knowing any salt;
- the salts enter only the leaf hash queries. A simulated unopened leaf is a
  hash of an unknown row and a fresh 128-bit salt, so a distinguisher that
  queries the oracle on a guessed (row, salt) pair hits a programmed leaf with
  probability at most (number of its queries) / 2^128 per leaf, as in
  `v6Zk_hvzk` (`N_RO · L_unopened / |Salt|`);
- opened leaves reveal their salts in the proof, so their hashes are
  consistent with the oracle by construction; the salts of opened leaves give
  no information about unopened ones (independent per leaf; in Rust they are
  derived from a fresh 256-bit seed by keyed BLAKE3, which the ROM model
  treats as independent uniform salts);
- the soundness proofs here do not use the salts at all: the ideal model maps a
  salt into the oracle field (`ι`, `saltEmbed`) only so that a salted leaf is
  an ordinary leaf of the ideal Merkle model.

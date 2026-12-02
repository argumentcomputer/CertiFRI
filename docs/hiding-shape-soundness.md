# Soundness of the hiding (`v6-zk`) proof shape

Status: the round-by-round core is proved for one active circuit, in the
Johnson regime, multi-arity; the end-to-end statement about the hiding
verifier against the oracle is not. Milestone M6 of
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

## What remains

1. **The end-to-end theorem.** A statement of the form
   `prob (accepts ∧ covered ∧ violates) ≤ N · (3/4)/2^128 + 3 N²/(2|D|)` for
   `verifyBatchTensorMultiArityZk` with `hidingMmcs (prunedMmcs H)` needs:
   - a salted leaf in the ideal model: the hasher over `F ⊕ Salt` and the
     committed rows read from leaves whose last entry per height group is a
     salt (`spongeCommittedRow` and `Compiled.Committed` keyed by
     `dims ++ saltDims`), and a run lemma relating the executable salted
     opening check to the model check of the opening protocol;
     `hidingMmcs_prunedMmcs_binding` is the binding step;
   - hiding counterparts of the deterministic shard lemmas:
     `nextMsgTensorMulti` with `openingClaimsZk` values,
     `shard_goodTensorMultiJ_of_doomedL`,
     `unprune_of_checkAfterChallengesTensorMultiArity_pruned`,
     `shard_goodTensorMultiSpongeJ_of_derive_verify`, and the batch wrappers,
     with `good_of_sdoomedTensorMultiJLZk` in place of
     `good_of_sdoomedTensorMultiJL`.
2. **Lookup balance.** `LookupDoomedJ` reads the stage-1 ball at the trace
   height; the hiding counterpart needs the stage-1 ball at `k + 1` and
   `balanced_of_johnson` for it, then `sdoomedTensorMultiJLZk` with the lookup
   rounds. The lookup identity reads the columns on the trace domain only, so
   no new argument is needed.
3. **More than one active circuit.** The boundary term reads the decoded mask
   (`compPolyMasked`, `ZetaFailZkMasked`); `natDegree_logupValues_le` must be
   generalized to a non-constant delta, and the lookup identity needs the
   telescoping of the masks.
4. **One proof for both shapes.** The hiding events and state function
   parallel the ordinary ones with the shape, the column height (`k` or
   `k + 1`), the successor point and the circuit view changed. Generalizing
   `ShardView.shape`, `Supported`, `pcsMsgMulti`'s points and the `…J`
   events over that layout would merge `StateZk.lean` with the Johnson part
   of `MultiArity/StarkState.lean`; only the Johnson list bound is shared so
   far.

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
   salted leaves identical. Three differences remain, none of which lets
   Lean accept what Rust rejects in a way that matters:
   - Rust's hiding `max_log_degree` is `32 − 1 − lb`; the key builder sets
     `twoAdicity − lb`. A proof at `k = 32 − lb` is rejected by Lean later
     (`tensorCapOk`, the FRI height bound), so acceptance agrees.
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

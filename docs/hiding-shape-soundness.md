# Soundness of the hiding (`v6-zk`) proof shape

Status: end-to-end soundness of the hiding verifiers is proved in the ideal
model (Johnson regime, multi-arity, any number of active circuits; lookup
balance for one shard) and at the byte level for the bincode and compact
formats, batches and single proofs, at the three 8-ary hiding presets (see
"Byte level" for which statement holds where). Milestone M6 of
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
  `dims ++ saltDims 1 dims` (one width-1 virtual matrix of salts per height
  group), each query's rows followed by its salts.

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

**Salts.** A salt is a value `s : S` carried into the oracle field as `sw`
values by a map `ι : S → Vector K sw`: an input leaf hashes
`rows.map embed ++ (ι s).toArray` (`inputHasherZk`), a folding leaf the base
coordinates of its extension entries then the values of `ι s` (`friHasherZk`,
Rust's `ExtensionMmcs` over the hiding scheme). A salted pruned opening is
then a plain one at `dimsZk sw dims = dims ++ saltDims sw dims`, one salt
matrix of width `sw` per height group (`Exec/Stark/HidingRun*.lean`), and the
committed rows are read through `unsaltCom sw` (`Exec/Stark/HidingModel.lean`); the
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

Proved (`P3/VerifyBytesZkSound.lean`, `P3/VerifyBytesZkSq.lean`,
`P3/VerifyBytesZkSingleSound.lean`, `P3/VerifyBytesZkSingleSq.lean`, and the
files listed below). A byte salt enters the ideal oracle as
`saltEmbed : Salt → Vector Fp3Model saltLen`, one base-field element per
byte, injective for every salt length since `256 < p`; a salted byte leaf is
`rowBytes row ++ salt` and maps to the ideal query
`rows (row.map embed ++ (saltEmbed s).toArray)`. No soundness statement
depends on the salt length. The theorems charge the squeeze
queries only (`_sq`): for an adversary of `Q` byte-level queries the bound is

`(5 (Q + N) + SQ) · (3/4)/2^128 + 3 (c (Q + N) + SQ)² / 2^257 + hybridLoss c N Q`,

`c = S + 11` (`12` for a single proof), `N = byteBatchQueries q S`,
`SQ = S · shardQueriesPrunedSponge`; for a key generated from fixed traces
`T`, `Q` and `N` are replaced by `N_T + Q` and `N_T + N` and the squared term
gains `N_T = fixedRootQueriesZk`.

### The presets

The three 8-ary hiding presets are one parameter, `ZkPreset`
(`P3/GoldilocksExt3ZkPreset.lean`): the FRI parameters, the agreement `θ`, the
Johnson list bound `L`, the numeric facts of the Johnson regime and the joint
opening bound `(3/4)/2^128` at `θ`.

| preset | `ZkPreset` | queries, PoW | `θ` | `L` |
|---|---|---|---|---|
| `ultraCompact400KBZk` | `ZkPreset.ultra` | 55, 30 | `37/128` | 10 |
| `compact400KBBalanced` (Ix's default hiding profile) | `ZkPreset.balanced` | 58, 28 | `77/256` | 8 |
| `compact400KBFast` | `ZkPreset.fast` | 62, 24 | `79/256` | 8 |

Every theorem named `…_preset_sq` takes `(pr : ZkPreset) (hfriP : P.fri = pr.fri)`
and states the numeric hypotheses `hB`, `hG`, `hC`, `hZ` with the factor
`pr.L`; it holds at each preset by instantiating `pr`. The theorems without
`_preset` are the earlier statements at a single preset.

### Which statement, for which verifier

The strength of a statement, weakest first:

* **weak** (`_sq`, `_lookups_sq`, `_checked`): the event is
  `accept ∧ ∀ l' f, Violates … l' f attempt`, i.e. the conclusion is that for
  *some* log and oracle the constraints (and, with `_lookups`, lookup balance
  in the field) are satisfiable by a tuple over `Fp3` at some challenges. The
  log is arbitrary, so the fixed columns are not tied to any fixed trace and
  nothing is base-valued;
* **field** (`field`, `plain_field`, `fieldLift`): a statement about the
  decoded preamble alone (`OneShardStatementHoldsField{,Fixed}Zk`,
  `…FieldLift{,Fixed}Zk`): one tuple per active circuit, the zeros on every
  row (at challenges, or plain), lookup balance in `Fp3`, and with `Lift` the
  integer lift of the senders; for a generated key, the fixed coordinates are
  the interpolants of `T`;
* **int**: integer balance message by message (`OneShardStatementHoldsInt{,Fixed}Zk`),
  under the key check `oneShardBalanceKeyOk` and `P.statementChecks`;
* **base** (`field_base`, `int_base`, `keyed_base`): every coordinate of the
  tuple has Goldilocks coefficients (`TupleBaseZk`);
* **plain base** (`plain_field_base`, `plain_int_base`): for plain zeros
  (`Admissible.constraintsPlainOk`), Goldilocks tables of the fixed and main
  traces on the trace domain on which every zero vanishes in `ZMod p`
  (`StageOneTablesZk`), for a generated key with the fixed columns equal to
  `T` (`FixedTablesZk`).

| verifier | key | `ultraCompact400KBZk` | `compact400KBBalanced`, `compact400KBFast` |
|---|---|---|---|
| bincode batch, any number of shards | any | weak (constraints only) | weak (constraints only) |
| bincode batch, one shard | without fixed traces | weak, field … plain base | weak; field … plain base (`_preset_sq`) |
| bincode batch, one shard | generated from `T` | field … plain base | field … plain base (`_preset_sq`) |
| bincode single proof | without fixed traces | weak, fieldLift … plain base | weak; fieldLift … plain base (`_preset_sq`) |
| bincode single proof | generated from `T` | field … plain base | field … plain base (`_preset_sq`) |
| compact single proof | without fixed traces | weak, fieldLift … plain base | weak; fieldLift … plain base (`_preset_sq`) |
| compact single proof | generated from `T` | field … plain base | field … plain base (`_preset_sq`) |
| bincode / compact single proof | imported (`hroot`) | see `P3/VerifyBytesZkSingleImported*.lean`, `P3/VerifyCompactZkBytesImported*.lean` | see the `…Preset` imported files |

Files: `P3/VerifyBytesZkNoFixed.lean`, `P3/VerifyBytesZkKeyed.lean`,
`P3/VerifyBytesZkSingleKeyed.lean`, `P3/VerifyBytesZkIntBalance.lean`,
`P3/VerifyBytesZkBase.lean`, `P3/VerifyBytesZkKeyedBase.lean`,
`P3/VerifyBytesZkPlainBase.lean` (at `ultraCompact400KBZk`);
`P3/VerifyBytesZkPresetForms.lean`, `P3/VerifyCompactZkBytesPreset.lean`
(at any preset); `P3/VerifyCompactZkBytes.lean` (compact, at
`ultraCompact400KBZk`, and the weak forms at the two other presets).

### Multi-shard hiding batches

For more than one shard the theorems
(`verifyBytesZk_soundness_v6zk{,_sq,_balanced_sq,_fast_sq,_sq_checked}`) are
per-shard constraint satisfiability only: the event is
`BatchViolatesTensorPrunedSpongeJZk`, some shard with no tuple of its ball
satisfying its constraints at the accumulators the proof supplies. Nothing is
stated about lookup balance across shards, the claims, or the fixed columns.
A claims-and-balance statement for several hiding shards would need the
hiding counterpart of the unpinned multi-shard walk
(`P3/UnpinnedWalkMulti*.lean`) with the masks of every shard, and is out of
scope: Ix ships hiding proofs as single proofs, for which the one-shard
statements above apply.

### Imported keys

Ix's verifier receives hiding key bytes, so the theorems it relies on are the
imported-key forms: under runnable checks on the key bytes `vkBytes`, the fixed
traces `T` and the profile, the key generated from `T` against keyed BLAKE3 is
the decoded key, the verifier reads `vkBytes` as the bytes of that key, and the
bound of the keyed theorem holds
(`P3/VerifyBytesZkSingleImported{,Base,Preset}.lean`,
`P3/VerifyCompactZkBytesImported{,Base}.lean`). The strong statements
(`{field_base, int_base, plain_field_base, plain_int_base}`) exist for bincode
single proofs at every preset and for compact bytes at `ultraCompact400KBZk`.
The checks are bundled into one executable checker,
`Profile.zkKeyChecksSingleImported pre vkBytes T balance plain`
(`CertiFriP3/ZkKeyChecks.lean`); `P3/ZkKeyChecks.lean` proves that it gives
every hypothesis (`zkKeyChecksSingleImported_sound`).

### Ix's outer hiding keys

The 67-circuit results below are for the earlier `stark-export-c71394be` package.
For the `stark-export-9819a39f` package, the Balanced, Compact and Fast hiding
exports use 32-byte Merkle salts, 85 circuits and 1,306 lookups. At their matching
profiles, `zkKeyChecksSingleImported` returns `true` for `balance = false` and
`plain = true`, including the recomputation of the fixed-table root. The gate
rejects a transparent profile, a pinned profile and a different query count.
The exact-message check still fails on these keys. Tags 1 and 2 occur at
multiple arities and 403 lookups lack a constant first argument.

The three outer hiding keys of Ix (`stark-128-zk-{compact,balanced,fast}`: 67
circuits, 1214 lookups, `W_R = 4`, `min_log_degree = 9`, three fixed tables in
circuits 52, 53, 54 of `512 × 12`, `65536 × 15`, `1024 × 3`) were evaluated
against every hypothesis of the imported-key theorems, with a profile of one
shard, one claim of length at most 16 and the statement checks on:

| check | compact (ultra, `L = 10`) | balanced (`L = 8`) | fast (`L = 8`) |
|---|---|---|---|
| `decodeZkKey`, `ZkKey.check` (`minLogDegree = minZkLogDegree q 3 3 = 9`) | true | true | true |
| wire checks, `toSystem` (`maxLogDegree = 26`), `logBlowup = 4` | true | true | true |
| `fixedTraceOkZk` (`log₂ h + lb + 1` = 14, 21, 15) and a fixed trace | true | true | true |
| commitment `= KeygenZk.fixedRootZk sys T` | true | true | true |
| preset, `0 < maxLogArity`, `LookupsPlain`, `FixedOk`, `HeightOk` | true | true | true |
| `numericOkZk p 3 L` (`hB hG hC hZ hNp`) | true | true | true |
| `constraintsPlainOk` | true | true | true |
| `oneShardBalanceKeyOk` (`hkey`) | **false** | **false** | **false** |

The checker is therefore true with `balance = false` (both values of `plain`)
and false with `balance = true` for all three keys: the statements with balance
in the field (`…_field_base`, `…_plain_field_base`) apply to Ix's outer keys,
the statements with integer balance do not. `oneShardBalanceKeyOk` fails in
`systemArityOk (keyChans sys) sys`, not in the weight bound (key weight 15,
`2 ^ 26 · 1214` lookup rows, total `1.2 · 10 ^ 12 < p`): the outer system sends
on tags `1` and `2` with many arities (tag `1` with arities from 3 to 163, tag
`2` from 6 to 37; 32 channels with repeated tags, so `chansOk` fails), and 415
of its lookups do not have a constant first argument.

What the field statements give a consumer of these keys
(`FieldWitnessZk`, inside `OneShardStatementHolds{Field,FieldPlainBase}…Zk`): the lookup
messages of the shard, its claims and the batch messages are `Balanced` in `Fp3`, that is, for
every fingerprint polynomial `Σ m_i X^i` their multiplicities with that polynomial add up to zero
in the cubic extension, and a polynomial identifies a message only up to trailing zeros; and,
when every batch message has multiplicity `±1`, the senders' multiplicities have an integer lift
of total absolute value at most `balanceWeight (oneShardBounds sys B) sys` (`IntLift`: some lift
exists; it is unique when twice the weight is below `p`, `intLift_eq_of_two_mul_lt`; the
hypothesis `oneShardBalanceKeyOk'` of `FieldWitnessZk.tableBalanceFp` gives only weight `< p`,
and `2 · 1.2 · 10 ^ 12 < p` for these keys is an evaluation, not a hypothesis of a theorem). They
do not give integer cancellation of each original variable-length message (the conclusion of
the `int` statements, which need `oneShardBalanceKeyOk`): because tags are reused at several
arities and 415 lookups have no constant tag, messages of different lengths that agree
up to trailing zeros are counted together, and table receivers' multiplicities are known only as
field sums. Message-level cancellation for these keys needs, on the consumer's side, an
injectivity argument about Ix's message encoding (two messages its circuits can produce that
agree up to trailing zeros are equal), which is not proved here.

The commitment is computed by the radix-2 coset transform of the key generator,
compiled: the three tables at the doubled blowup (`2 ^ 21` committed rows for
the largest) take about a minute.

## What remains

1. **Integer balance for Ix's outer keys.** `oneShardBalanceKeyOk` fails on
   the outer keys (channels of several arities, lookups without a constant
   tag): the statements with integer balance need either a channel layout of
   fixed arity in Ix or a balance key check that allows it. `statementOk` of
   Ix's claims is not evaluated here.
2. **The tight bound.** No hiding theorem uses the transcript-load accounting
   of the transparent theorems; the hiding bounds carry the factor `c`.
3. **Multi-shard balance**, as above.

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
  hash of an unknown row and a fresh salt of `8 · saltLen` bits, so a
  distinguisher that queries the oracle on a guessed (row, salt) pair hits a
  programmed leaf with probability at most (number of its queries) /
  2^(8 · saltLen) per leaf, as in
  `v6Zk_hvzk` (`N_RO · L_unopened / |Salt|`);
- opened leaves reveal their salts in the proof, so their hashes are
  consistent with the oracle by construction; the salts of opened leaves give
  no information about unopened ones (independent per leaf; in Rust they are
  derived from a fresh 256-bit seed by keyed BLAKE3, which the ROM model
  treats as independent uniform salts);
- the soundness proofs here do not use the salts at all: the ideal model maps a
  salt into the oracle field (`ι`, `saltEmbed`) only so that a salted leaf is
  an ordinary leaf of the ideal Merkle model.

## The salt length

A leaf salt is `saltLen = 32` bytes: `ZK_LEAF_SALT_BYTES` in
`multi-stark/src/p3_adapter/zk.rs`, `DomainSep.saltLen` in
`CertiFriP3/DomainSep.lean` (the CUDA leaf kernels carry a copy,
`ZK_LEAF_SALT_BYTES` in `multi-stark/cuda/kernels.cu`, checked against the
Rust constant whenever a hiding tree is built on the device). The length is
absorbed into the `v6-zk` challenger seed (`build_v6_zk_challenger_seed`,
`v6ZkSeed`), so proofs at different salt lengths have different transcripts.
A salt is the first `saltLen` bytes of a keyed BLAKE3 output, so
`saltLen ≤ 32`; at 32 it is the whole output. The code does not require a
multiple of the 8-byte word: a salted leaf is the row bytes followed by
exactly `saltLen` salt bytes.

**Why the length matters.** The salt terms of the zero-knowledge loss (an
adversary's oracle query hitting an unopened programmed leaf, as in
`v6Zk_hvzk`) scale as `2^(−8 · saltLen)`: each salt byte gains eight bits.
The proved numeric bounds live with the zero-knowledge theorems, on another
branch; this document states none. The soundness theorems do not depend on
the salt length.

**Proof size.** Every salted leaf opening carries one salt: a hiding proof has
one salt per height group per distinct opened leaf index, in each input
commitment and each folding round. The salt count of a proof depends on how
its query indices coincide; the counts and compact sizes below are those of
the fixtures under `CertiFriTest/vectors/stark/v6-zk-compact` (the three
hiding presets at the three-circuit fixture system), the sizes at the other
lengths computed from the same salt counts.

| preset | salts | compact at 16 B | at 24 B | at 25 B | at 32 B (fixture) | 32 B − 16 B |
|---|---|---|---|---|---|---|
| `compact400KBBalanced` | 522 | 141 184 | 145 360 | 145 882 | 149 536 | +8 352 (+5.9 %) |
| `ultraCompact400KBZk` | 495 | 136 240 | 140 200 | 140 695 | 144 160 | +7 920 (+5.8 %) |
| `compact400KBFast` | 558 | 150 848 | 155 312 | 155 870 | 159 776 | +8 928 (+5.9 %) |

Each byte of salt length adds one byte per salt: 16 bytes per salted leaf
opening from 16 to 32 bytes, 9 from 16 to 25, 8 from 16 to 24. The bincode
proofs (`proof.bin`) grow by the same amounts.

# Soundness of the hiding (`v6-zk`) proof shape: statement-level plan

Status: plan. Milestone M6 of `docs/verified-128-bit-stark-design.md` (G5).

## What exists

Executable (`CertiFri/Stark/VerifierZk.lean`, Mathlib-free):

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
- `Circuit.hidingView`, `System.hidingView`, `Circuit.quotientDegree_hidingView`.

Proofs (`Proofs/CertiFriProofs/Exec/Stark/ShapeZk.lean`):

- Compile-checked against Mathlib + CertiFri: `shapeZkFacts_of_shapeOkZk`,
  `active_of_shapeOkZk`, `rowsOk_fixed_of_shapeOkZk`,
  `claimShape_openingClaimsZk` (claims have shape `hidingShape`),
  `logMaxHeight_hidingShape_le` (`≤ maxLogDegree + 1 + logBlowup`),
  `constraintsOkZk_of_not_usesAccMask`,
  `constraintsOk_hidingView_of_checkAfterChallengesTensor{,MultiArity}Zk`,
  the `_spec` lemmas, `hidingMmcs_accepts`.
- Not compiled: `shardColsZk`, `maskColsZk`, `ConstraintFailZk`,
  `AlphaFailZk`, `ZetaFailZk`, `OffCosetsZk`, `zetaBoundZk`, `cosetBoundZk`,
  `degLE_shardColsZk`, `fractionLE_zetaFailZk`, `compPolyMasked`,
  `ZetaFailZkMasked`.

## The reduction, and where it stops

For `n ≤ 1` active circuits an accepted hiding proof passes
`constraintsOk sys.hidingView proof β γ acc α ζ`: the hiding check at `ζ` is the
non-hiding one with the combined quotient
`Q'(ζ) = ∑_{i < 2 q_zk} (ζ^N)^i c'_i(ζ)`. As polynomials, `ZetaFailZk` is
`CircZFail` for `sys.hidingView` on the hiding columns. Three things do not
reduce:

1. **The opening claims.** A hiding proof's claims are not the claims of any
   non-hiding proof: the committed degree is `2 ^ (k + 1)` while the successor
   point is `ζ · g_k`, not `ζ · g_{k+1}`; and there are extra matrices. So
   `claimsFail_of_zetaFail`, `Supported`, `ShardView.shape = starkShape` and
   everything built on them need the hiding shape.
2. **The commitment scheme.** The input and commit-phase MMCS are
   `hidingMmcs (prunedMmcs H)` with `H` over `F ⊕ Salt16` (resp.
   `EF ⊕ Salt16`), not `prunedMmcs H` over `F`.
3. **More than one active circuit.** The boundary term is
   `L_first(X) · (Δ − U_p(X) + U_{p−1}(X)) / N` with `U` a committed
   polynomial (`compPolyMasked`). On the trace domain `L_first` is nonzero only
   at `X = 1`, so the row constraints read `U(1)` (the masks `μ_p`), but the
   polynomial identity at `ζ` is not `CircZFail` for any constant delta. The
   replacing identity is `ZetaFailZkMasked`.

So soundness is **not** a short corollary of
`soundness_verifyBatchTensorMultiArityPrunedSpongeJ` or the `_ud` theorems.
It is the same round structure with hiding counterparts of the shape-dependent
lemmas and a new `ζ` round error. No new probabilistic argument is needed for
`n ≤ 1`.

## Target theorem (Endpoint 1 compact, one circuit, one shard)

```lean
theorem soundness_verifyBatchTensorMultiArityZkPrunedSpongeJ_ultraCompact400KBZk (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hp : HidingParams) (hhp : hp = HidingParams.ofFri sys.fri 3 32 4)
    (hone : sys.circuits.size = 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZk sys + cosetBoundZk sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {adv : OracleComp (STAnsSpongeZk Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk Goldilocks GoldilocksExt3 D) :
    prob (fun out l => ∃ f, (∀ x y, l.dlookup x = some y → f x = y) ∧
        batchTensorMultiArityZkPrunedSpongeAccepts s₀ starkModel sys hp f (attempt out.1) = true ∧
        BatchCoveredPruned B (attempt out.1) ∧
        BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys hp (37 / 128) l f (attempt out.1))
      (batchExperimentTensorMultiStarkZkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSpongeZk sys hp B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSpongeZk sys hp B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D)
```

`batchTensorMultiArityZkPrunedSpongeAccepts` runs `verifyBatchTensorMultiArityZk`
with `hidingMmcs (prunedMmcs H_in)` and `hidingMmcs (prunedMmcs H_fri)`, both
hashers oracle-backed over `F ⊕ Salt16` / `EF ⊕ Salt16`. The violation is
`BatchViolatesTensorPrunedSpongeJ` with the Johnson ball taken over the
decoded hiding columns (degree `≤ 2^(k+1)`) and the constraints of
`sys.hidingView`. The UD variant is the same with `starkErrTensorZk`. The
`_lookups` variant (design B) composes as for the non-hiding shape; it is
unaffected by blinding because the rows of `T` on the trace domain are those of
`T₀`.

## Lemmas that carry over unchanged

- Everything about one circuit's constraints as polynomials in
  `Theory/Stark/Air.lean` (`fractionLE_foldAlpha`, `fractionLE_zeta`,
  `eval_compPoly`, `natDegree_compPoly_sub_le`): applied to
  `c.hidingView` with `dcol = 2 ^ (k + 1)`. `fractionLE_zetaFailZk` is this.
- The `α` round (`fractionLE_alphaFail{,J}`): the constraint count of
  `c.hidingView` is that of `c`, so `constraintBound` is unchanged.
- The `β`, `γ` rounds and `Exec/Stark/Lookups.lean` for `n ≤ 1`: the lookup
  identity reads the columns on the trace domain only.
- The PCS round theorems (`rbrSound_pcsTensorMulti_*`, `rbrSound_pcsTensorMultiJ_*`,
  `pcsErrTensor`): they are generic in the claim shape. Instantiate at
  `hidingShape`; the shape is in the proved Tier-2 cap whenever
  `logMaxHeight ≤ 32` (`logMaxHeight_hidingShape_le` with
  `maxLogDegree = 31 − logBlowup`) and `kCol + kOpen ≤ 32` (checked at run time
  by `tensorCapOk`).
- `PcsRbr.ClaimsFail` machinery in `Exec/Stark/Link.lean` that is shape-generic:
  `opened_rowWith`, `exists_claimRef_col`, `exists_decoder_of_not_claimsFail`.
- Merkle binding (`Merkle.verifyOpenings_binding`, `prunedMmcs_accepts`) for the
  inner scheme over `F ⊕ S`.

## Lemmas that need hiding counterparts

| Non-hiding | Hiding counterpart | Change |
|---|---|---|
| `starkShape`, `claimShape_openingClaims` | `hidingShape`, `claimShape_openingClaimsZk` | done (checked) |
| `logMaxHeight_starkShape_le` | `logMaxHeight_hidingShape_le` | done (checked); `+1` |
| `widthsUniform_openingClaims` | `widthsUniform_openingClaimsZk` | copy; rows from `ShapeZkFacts` |
| `point_of_mem_openingClaims` | `…Zk` | points `ζ`, `ζ · g_{logDegree − 1}` |
| `shardCols`, `degLE_shardCols` | `shardColsZk`, `degLE_shardColsZk` | written; degree `2^(k+1)` |
| `ZetaFail`, `zetaBound`, `fractionLE_zetaFail` | `ZetaFailZk`, `zetaBoundZk`, `fractionLE_zetaFailZk` | written |
| `OffCosets`, `cosetBound`, `fractionLE_offCosets` | `OffCosetsZk`, `cosetBoundZk` | proof: copy, `4C + 2` matrices, height `+1` |
| `claimsFail_of_zetaFail{,J}` | `claimsFail_of_zetaFailZk{,J}` | from `shapeOkZk`, `constraintsOk sys.hidingView` (reduction lemma), `zetaOk`, `OffCosetsZk` |
| `InBall`, `circWord`, `exists_ballFinset` | `InBallZk` | ball at height `k + 1 + lb`, width `w12 + 2 q_zk d` |
| `ZetaFailJ`, `fractionLE_zetaFailJ` | `ZetaFailJZk` | `CircZFail` of `sys.hidingView`, `degLE_colsOfTuple` at `2^(k+1)` |
| `ShardView.shape`, `Supported{,J}`, `roundErr`, `roundErrJ` | `…Zk` | shape `hidingShape`; round 3 uses `zetaBoundZk`, `cosetBoundZk` |
| `shard_good*`, `verify*_good`, `soundness_verify*PrunedSponge*` | `…Zk` | follow the existing proofs |
| `shardQueriesPrunedSponge` | `…Zk` | more leaves per query: salts, `W_R` columns, extra matrices |
| Merkle oracle model (`MerkleAccept`, `MerkleCommitted`, `Compiled.Committed`) | salted rows | the committed `F`-row is the prefix of the `F ⊕ S` leaf; drop the salt before the base-field filter of `Columns.lean` |

Recommended route: generalize the state machinery once over a "layout"
(shape function, column height offset `0`/`1`, circuit view) rather than copying
the tensor-state files; the non-hiding instance is then
`(starkShape, 0, id)` and the existing theorems become corollaries.

For `hidingMmcs` the needed lemma is: an accepted opening of
`hidingMmcs (prunedMmcs H)` determines, under no collision of `H`, the rows of
every real matrix (`Merkle.groupRows_inj` on `dims ++ saltDims`, whose first
`dims.size` rows are `rows.map (·.map Sum.inl)`; `Sum.inl` is injective).
`hidingMmcs_accepts` gives the inner acceptance; the remaining step is that the
`mapM` in `hidingMmcs` produces those prefixes.

## The new round error

Round 3 (`ζ`) becomes `(zetaBoundZk sys + cosetBoundZk sys) / |K|` (UD) and
`L · zetaBoundZk / |K| + cosetBoundZk / |K|` (Johnson), with

- `zetaBoundZk sys = max_c max_{k ≤ maxLogDegree} (c.hidingView).zetaDegree (2^k) (2^(k+1))`,
  i.e. `max((gs + 1) · max(maxNodeDeg (2^(k+1)) (2^k − 1), 2^(k+1)), 2^k · 2 q_zk + 2^(k+1))`:
  about twice `zetaBound` (columns of twice the degree; `2 q_zk N + 2N` versus
  `q N + N`);
- `cosetBoundZk sys = 8 (C + 1) 2^(maxLogDegree + 1 + logBlowup)`: two more
  matrices and cosets of twice the size.

Rounds 0–2 are unchanged. The PCS rounds are those of the existing theorems
at `hidingShape` (one more bit of height, `W_R` more columns in the quotient
batch). The hypothesis `hZ` changes accordingly.

For `n > 1` the round of `ζ` needs a new degree bound for `compPolyMasked`:
the injected term has degree `≤ (2^k − 1) + 2^(k_min + 1)`, so
`natDegree_logupValues_le` must be generalized to a non-constant delta.
The lookup identity needs the first-row injection and the `U(1)` terms, which
telescope over the circuits of a shard (`Σ_p (a'_p − a'_{p−1} − U_p(1) +
U_{p−1}(1)) = a'_{n−1} − acc0`, with `U_{−1} = U_{n−1} = 0`). This is not on the
Endpoint 1 path (one circuit).

## Discrepancies between the Rust verifier and the Lean `v6-zk` model

1. `minZkLogDegree` in `Exec/SoundnessZk.lean` is `nextPow2Log (2Q + 2D)` and
   its docstring says it matches `min_zk_log_degree`; Rust uses
   `(Q << max(max_log_arity, 1)) + 2D`. They differ for multi-arity
   configurations: for `ultraCompact400KBZk` (`Q = 55`, arity `3`, `D = 3`) Rust
   requires `log N ≥ 9`, the model `≥ 7`. `minZkLogDegree` in `VerifierZk.lean`
   follows Rust.
2. The HVZK model (`Exec/Zk/V6ZkHvzk.lean`) has one FRI randomizer polynomial
   of degree `2^{Σ arities} · finalPolyLen + 1` with a single `randomizerOod`
   value. Rust commits `W_R ≥ 4` base-field columns of degree below
   `2 N_max` inside the quotient commitment and opens all `W_R` at `ζ`.
3. The HVZK model has one trace height for all circuits; Rust allows a height
   per circuit, with the mask on the smallest domain and the randomizer on the
   largest.
4. `goldilocksExt3_ultraCompact400KBZk_hvzk` needs `log N ≥ 10`; the Rust floor
   admits `log N = 9`, covered only by the `_logN9` variant, which assumes the
   query points are closed under multiplication by `g` (`hclosed`).
5. Rust rejects `ζ` in the domain of an inactive fixed trace and checks
   `q ≤ 2^logBlowup`; the non-hiding Lean `zetaOk` and `shapeOk` do not.
   `zetaOkZk` and `shapeOkZk` do.

import CryptixProofs.CertiFRI.P3.GoldilocksExt3MultiAritySoundness

/-!
# Johnson-regime STARK soundness over `GoldilocksExt3` (Lemma E)

Concrete instantiation of the Johnson-regime (`2 ^ (-lb) < θ ^ 2`, beyond the unique-decoding
radius) tensor STARK soundness theorems of `Exec/Stark/SoundnessTensorSponge.lean` over
`GoldilocksExt3` (`Fp3Model`, `|K| = p ^ 3`):

* `roundErrJ_le_128`: every Johnson round error is at most `(3 / 4) / 2 ^ 128`, under explicit
  system-size hypotheses on `L * (constraintBound - 1)` and `L * zetaBound + cosetBound`.
* `rbrSound_pcsTensorJ_v6_569` / `rbrSound_pcsTensorJ_v6_71`: the tensor PCS bound for every
  Johnson-supported shard of a `v6` system (`lb = 2`, `q ≥ 128`, query PoW `20`), discharged
  from the unconditional full-Goldilocks Johnson PCS theorems with the runtime tensor cap
  (`kCol + kOpen ≤ 32`) carried by `SupportedJ`.
* `rbrSound_pcsTensorMultiJ_compact400KBBalanced` / `_ultraCompact400KBZk`: the same for the
  multi-arity `EP1` presets.
* `soundness_verifyBatchTensorPrunedSpongeJ_v6_569`: pruned batch sponge (`c = 3 / 2`) soundness of
  `Stark.verifyBatchTensor` for `v6` at `θ = 569 / 1024` (Johnson list bound `L = 5`), for ANY
  number of shards, with per-query error `(3 / 4) / 2 ^ 128`; the `BLAKE2b-512` corollary is the
  literal `≤ N / 2 ^ 128` for `N ≤ 2 ^ 128`.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced` (`θ = 77 / 256`,
  `L = 8`) and `_ultraCompact400KBZk` (`θ = 37 / 128`, `L = 10`) for `EP1`.

The conclusion is **constraint soundness through per-circuit Johnson balls**: every active circuit
of every shard of an accepted batch has a tuple of its Johnson ball (polynomials of the committed
degree agreeing with the committed columns on a `θ`-fraction of the coset) satisfying all of its
constraints. No lookup-balance claim is made in the Johnson regime: LogUp items span all circuits
and shards, so a list-decoding union bound over them would cost `L ^ (#circuits · S)`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section JohnsonErr

variable {D : Type} [Inhabited D] [DecidableEq D]

set_option maxRecDepth 4000 in
omit [Inhabited D] [DecidableEq D] in
/-- **Lemma E (numeric).** Every Johnson-regime round error over `GoldilocksExt3` is at most
`(3 / 4) / 2 ^ 128`, provided the Johnson list bound `L` times the constraint bound and the
out-of-domain bound fit under `(3 / 4) · p ^ 3 / 2 ^ 128 ≈ 2 ^ 63.6`. -/
theorem roundErrJ_le_128 (sys : System Goldilocks D) (L : ℕ)
    (hC : 4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ 128) i ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  unfold roundErrJ
  split_ifs with h01 h2 h3
  · positivity
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at h
    linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * zetaBound sys + cosetBound sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hZ
    push_cast at h
    linarith
  · exact le_rfl

end JohnsonErr

section JohnsonPcs

variable {D : Type} [Inhabited D] [DecidableEq D]

omit [Inhabited D] [DecidableEq D] in
/-- **Johnson tensor PCS bound for every Johnson-supported `v6` shard (`θ = 569 / 1024`).** -/
theorem rbrSound_pcsTensorJ_v6_569 (sys : System Goldilocks D) (hbl : sys.fri.logBlowup = 2)
    (hqn : 128 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 20)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound (hs.sup.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.shape starkModel sys))
        (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord starkModel sys hs.sup) (569 / 1024) hs.sup.params.queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorJ_of_nonempty (by positivity) (by norm_num) v hs fun hne => ?_
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 32 := hs.sup.two
  have hheight : sys.fri.logFinalHeight ≤ logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) :=
    (hs.sup.final m hm).trans (Cryptix.CertiFRI.Exec.le_logMaxHeight hm)
  exact rbrSound_pcsTensor_johnson_v6_569_1024_full sys.fri (v.shape starkModel sys) hbl hqn hqpow
    hmax hheight hs.cap

omit [Inhabited D] [DecidableEq D] in
/-- **Johnson tensor PCS bound for every Johnson-supported `v6` shard (`θ = 71 / 128`).** -/
theorem rbrSound_pcsTensorJ_v6_71 (sys : System Goldilocks D) (hbl : sys.fri.logBlowup = 2)
    (hqn : 128 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 20)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound (hs.sup.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.shape starkModel sys))
        (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord starkModel sys hs.sup) (71 / 128) hs.sup.params.queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorJ_of_nonempty (by positivity) (by norm_num) v hs fun hne => ?_
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 32 := hs.sup.two
  have hheight : sys.fri.logFinalHeight ≤ logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) :=
    (hs.sup.final m hm).trans (Cryptix.CertiFRI.Exec.le_logMaxHeight hm)
  exact rbrSound_pcsTensor_johnson_v6_full sys.fri (v.shape starkModel sys) hbl hqn hqpow
    hmax hheight hs.cap

omit [Inhabited D] [DecidableEq D] in
/-- **Johnson multi-arity tensor PCS bound for every Johnson-supported
`FriParams.compact400KBBalanced` shard (`θ = 77 / 256`).** -/
theorem rbrSound_pcsTensorMultiJ_compact400KBBalanced (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
          (starkTensorCoordMulti starkModel sys hs.sup hcap) (77 / 256)
          (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 32 := hs.sup.two
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_compact400KBBalanced_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
/-- **Johnson multi-arity tensor PCS bound for every Johnson-supported
`FriParams.ultraCompact400KBZk` shard (`θ = 37 / 128`).**

The FRI parameters of the zero-knowledge profile are applied to the ordinary
(non-hiding) proof shape. The openings of a hiding-shape proof, checked by
`Cryptix/CertiFRI/Stark/VerifierZk.lean`, are not covered. -/
theorem rbrSound_pcsTensorMultiJ_ultraCompact400KBZk (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
          (starkTensorCoordMulti starkModel sys hs.sup hcap) (37 / 128)
          (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 32 := hs.sup.two
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_ultraCompact400KBZk_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

end JohnsonPcs

section JohnsonStark

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Johnson-regime `v6` STARK soundness (`θ = 569 / 1024`, `L = 5`)**: incremental-sponge
(`c = 3 / 2`) pruned `Stark.verifyBatchTensor` over `GoldilocksExt3`, for ANY number of shards
`S ≤ B.shards`, with per-query error `(3 / 4) / 2 ^ 128`: the probability that an accepted batch
has a shard with an active circuit failing some constraint for EVERY tuple of its Johnson ball is
at most `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_569 (s₀ : D) (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) B hfixed hheightOk hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensorJ_v6_569 sys hbl hqn hqpow v hs)
    (roundErrJ_le_128 sys 5 hC hZ) (by positivity) hadv attempt

/-- **Johnson-regime `v6` STARK soundness, `BLAKE2b-512` (`Digest64`) literal bound:**
`≤ N / 2 ^ 128` for `N = Q + S_max · shardQueries ≤ 2 ^ 128`, for ANY number of shards. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64 (s₀ : Digest64)
    (sys : System Goldilocks Digest64)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + B.shards * shardQueriesPrunedSponge sys B 32 ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine (soundness_verifyBatchTensorPrunedSpongeJ_v6_569 B s₀ sys hbl hqn hqpow hfixed hheightOk
    hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv attempt).trans ?_
  have hcol := digest64_sponge_collision_le_quarter_128 hQ
  calc ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest64)
      ≤ ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / (4 * 2 ^ 128) :=
        add_le_add le_rfl hcol
    _ = ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by ring

/-- **Johnson-regime `v6` STARK soundness (`θ = 71 / 128`, `L = 5`)** for ANY number of shards. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_71 (s₀ : D) (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (71 / 128) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPrunedSpongeJ s₀ starkModel sys (71 / 128) B hfixed hheightOk hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensorJ_v6_71 sys hbl hqn hqpow v hs)
    (roundErrJ_le_128 sys 5 hC hZ) (by positivity) hadv attempt

/-- **Johnson-regime `EP1` STARK soundness for `FriParams.compact400KBBalanced`
(`θ = 77 / 256`, `L = 8`)**: incremental-sponge pruned `Stark.verifyBatchTensorMultiArity` over
`GoldilocksExt3`, for ANY number of shards, with per-query error `(3 / 4) / 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ s₀ starkModel sys hcap (77 / 256) B
    hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJ_compact400KBBalanced sys hfri hcap v hs)
    (roundErrJ_le_128 sys 8 hC hZ) (by positivity) hadv attempt

/-- **Johnson-regime `EP1` STARK soundness for `FriParams.ultraCompact400KBZk`
(`θ = 37 / 128`, `L = 10`)**, for ANY number of shards.

The theorem applies the FRI parameters of the zero-knowledge profile to the
ordinary (non-hiding) proof shape that `Stark.verifyBatchTensorMultiArity`
accepts. Acceptance by the hiding-shape verifier
(`Cryptix/CertiFRI/Stark/VerifierZk.lean`), which reads a randomizer matrix and twice
as many quotient chunks per circuit, is not covered by it. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ s₀ starkModel sys hcap (37 / 128) B
    hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJ_ultraCompact400KBZk sys hfri hcap v hs)
    (roundErrJ_le_128 sys 10 hC hZ) (by positivity) hadv attempt

end JohnsonStark

end Cryptix.CertiFRI.P3.GoldilocksExt3

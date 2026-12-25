import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorMultiSq
import CryptixProofs.CertiFRI.P3.UnpinnedWalkMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Checked
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed

/-!
# Random-oracle constraint soundness of the variable-arity byte-level verifier, any number of shards

`Profile.verifyBytes` without stage-1 pinning for profiles that fold with variable arity
(`Profile.multiArity`), at the two `EP1` presets, for a key given to the adversary in advance and
any number of shards. The counterpart of `P3/VerifyBytesUnpinnedSound.lean`.

The statement is constraint soundness in the Johnson regime: the decoded batch has a shard whose
active circuit fails some constraint for every tuple of its Johnson ball
(`BatchViolatesTensorPrunedSpongeJ`). Lookup balance is not part of it: without stage-1 pinning the
lookup challenges are drawn before any column is fixed at a point, and the Johnson ball of a batch
of `S` shards has up to `L ^ (S · C)` stage-1 tuples that the lookup rounds would have to pay for.
Lookup balance and the fixed columns for one shard are in `P3/VerifyBytesUnpinnedMultiKeyed.lean`.

## Main results

* `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_checked_sq`,
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_checked_sq`: the
  field-level bound charging the round error to squeeze queries,
  `(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`.
* `verifyBytes_soundness_ep1Balanced_sq`, `verifyBytes_soundness_ep1UltraZk_sq`: the byte-level
  bound
  `(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (M + S · shardQ) ^ 2 / 2 ^ 257
  + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`,
  `N = byteBatchQueries q S`, `M = (S + 11)(Q + N)`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : BatchBounds)

/-- **The variable-arity tensor batch verifier at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, charging the squeeze queries**, with the checks of an admissible key and the
numeric check at `L = 8`, for any number of shards. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_checked_sq
    (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ_sq s₀ starkModel sys hcap (77 / 256)
    B.toBounds hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num)
    (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots
    hslots (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJ_compact400KBBalanced sys hfri hcap v hs)
    (roundErrJ_le_128 sys 8 hC hZ) (by positivity) hadv hadvS attempt

/-- **The variable-arity tensor batch verifier at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, charging the squeeze queries**, with the checks of an admissible key and the
numeric check at `L = 10`, for any number of shards, on the ordinary (non-hiding) proof shape. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_checked_sq
    (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ_sq s₀ starkModel sys hcap (37 / 128)
    B.toBounds hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num)
    (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
    hfslots hslots (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJ_ultraCompact400KBZk sys hfri hcap v hs)
    (roundErrJ_le_128 sys 10 hC hZ) (by positivity) hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3

namespace Cryptix.CertiFRI.P3.UnpinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim ByteFaithful ChainCoupling

/-- **The byte-level batch experiment of a variable-arity profile, charging the round error to
squeeze queries**, from the field-level bound `hideal` of the variable-arity verifier. -/
theorem prob_byteExperiment_batch_le_sqM {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = true) {θ : ℝ}
    (hcap : 0 < sys.fri.maxLogArity)
    {s₀ z₀ : Digest} {fslots slots width N c csq : ℕ}
    {verifyM : Batch → OracleComp ByteAns Bool} {Accepts : Log ByteAns → Batch → Prop}
    (hv : ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots width s₀ z₀
      (fun f b => if P.multiArity then batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f b
        else batchTensorPrunedSpongeAccepts s₀ starkModel sys f b) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    (hideal : ∀ {A : Type} {adv : OracleComp (IAns fslots slots width) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → Batch,
        prob (fun out l =>
            ∃ f : ∀ x, IAns fslots slots width x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                  true ∧
                BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys θ l f (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest))
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Batch) :
    prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
          BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys θ l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ((csq * (Q + N) + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((c * (Q + N) + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLoss c N Q := by
  have hlink := prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt
      (fun a => ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
        BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys θ l f a)
      (fun a => BatchCoveredPruned P.bounds.toBounds a ∧
        ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
        BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys θ l f a)
      (fun _ _ hacc hbad => ⟨Profile.batchCovered_of_batchCheckOf hacc, hbad⟩)
      (fun a => batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap
        P.bounds.toBounds (.pure a) attempt)
      (fun a l out l'' h => by
        obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
        obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
        exact outcome_bind_pure_fst h₂)
  have hideal' := hideal (S.queryBound_adversary hv.queryBound hadv attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadv attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  refine hlink.trans (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal') le_rfl)
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  simp only [hma, ↓reduceIte] at hacc
  exact ⟨f, hfl, hacc, hcov, hbad l f⟩

/-- **Random-oracle constraint soundness of `Profile.verifyBytes` for variable-arity profiles,
for any number of shards, from the field-level bound.** The byte-level bound of
`verifyBytes_soundness_v6_569_sq` for a profile that folds with variable arity, whenever the
variable-arity field-level verifier of the key's system has the squeeze-charged bound `hideal`
(needed only when the FRI parameters of the key are those of the profile). -/
theorem verifyBytes_soundness_multi_sq_of_ideal {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {θ : ℝ} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A}
      {Q Qs : ℕ}, adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → Batch,
        prob (fun out l =>
            ∃ f : ∀ x, IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                  true ∧
                BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys θ l f (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
            P.bounds.toBounds adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let fslots := max 32 (fslotsBound sys 3)
    let slots := sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (IAns fslots slots 64)) (f : ∀ x, IAns fslots slots 64 x),
                BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys θ l' f
                  (batchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => batchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  intro N c SQ fslots slots
  have : NeZero fslots := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    batchTranscriptSimulationSqM (key := key) (fslots := fslots) (slots := slots) hma hNp
      (le_max_left _ _) le_rfl s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, key', sys', -, -, -, hk', hs', hf', -⟩ := Profile.verifyBytesOf_batchCheck hacc
      rw [hk] at hk'
      cases hk'
      rw [hs] at hs'
      cases hs'
      exact hf hf'
    · rw [prob_false]
      exact add_nonneg (by positivity) (hybridLoss_nonneg c N Q)
  have hmain := prob_byteExperiment_batch_le_sqM hma (hf ▸ hcapP) hv hfaith S hsq
    (fun hadv hadvS attempt => hideal hf hadv hadvS attempt) adv hadv
    fun a => batchOf (output a).2.2
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesOf_batchCheck hacc
    rw [hk] at hk'
    cases hk'
    rw [hs] at hs'
    cases hs'
    have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv adv _ hout G hG, hbo]
    exact hchk
  · refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (Q + N) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Random-oracle constraint soundness of `Profile.verifyBytes` at `FriParams.compact400KBBalanced`
(`logBlowup 4`, `58` queries, query proof of work `28`, arity up to `8`), for any number of
shards.** For a key that decodes to a system passing `System.admissible` and the numeric check at
`L = 8`: an adversary with at most `Q` queries outputs claims, messages and a proof that
`Profile.verifyBytesOf P G` accepts, for an oracle `G` agreeing with the final log, while the
decoded batch violates the constraints in the Johnson regime at `θ = 77 / 256` for every ideal log
and oracle, with probability at most
`(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (M + S · shardQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`,
`N = byteBatchQueries q S`, `M = (S + 11)(Q + N)`. -/
theorem verifyBytes_soundness_ep1Balanced_sq {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let fslots := max 32 (fslotsBound sys 3)
    let slots := sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (IAns fslots slots 64)) (f : ∀ x, IAns fslots slots 64 x),
                BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l' f
                  (batchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => batchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyBytes_soundness_multi_sq_of_ideal hk hs
    (VerifyBytesUnpinnedMultiKeyed.multiArity_of_compact400KBBalanced hfri)
    (by rw [hfri]; decide) (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_checked_sq P.bounds
        s₀ sys (hf.trans hfri) hadm hnum (le_max_right _ _) le_rfl (by norm_num) hadv hadvS
        attempt

/-- **Random-oracle constraint soundness of `Profile.verifyBytes` at the FRI parameters of
`FriParams.ultraCompact400KBZk` (`logBlowup 4`, `55` queries, query proof of work `30`, arity up
to `8`), for any number of shards**, with the numeric check at `L = 10` and `θ = 37 / 128`;
otherwise as `verifyBytes_soundness_ep1Balanced_sq`. `Profile.verifyBytes` accepts nothing for a
hiding profile, so the statement is about the ordinary proof shape. -/
theorem verifyBytes_soundness_ep1UltraZk_sq {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let fslots := max 32 (fslotsBound sys 3)
    let slots := sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (IAns fslots slots 64)) (f : ∀ x, IAns fslots slots 64 x),
                BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l' f
                  (batchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => batchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyBytes_soundness_multi_sq_of_ideal hk hs
    (VerifyBytesUnpinnedMultiKeyed.multiArity_of_ultraCompact400KBZk hfri)
    (by rw [hfri]; decide) (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_checked_sq P.bounds
        s₀ sys (hf.trans hfri) hadm hnum (le_max_right _ _) le_rfl (by norm_num) hadv hadvS
        attempt

end Cryptix.CertiFRI.P3.UnpinnedWalk

import CryptixProofs.CertiFRI.P3.GoldilocksExt3ZkPreset
import CryptixProofs.CertiFRI.P3.VerifyBytesZkPlainBase

/-!
# Byte-level soundness of the one-shard hiding verifiers at any hiding preset

The byte-level theorems of the hiding verifiers at `ultraCompact400KBZk`
(`P3/VerifyBytesZkSq.lean`, `P3/VerifyBytesZkSingleSq.lean`, `P3/VerifyBytesZkNoFixed.lean`,
`P3/VerifyBytesZkKeyed.lean`, `P3/VerifyBytesZkSingleKeyed.lean`, `P3/VerifyBytesZkIntBalance.lean`,
`P3/VerifyBytesZkBase.lean`, `P3/VerifyBytesZkKeyedBase.lean`, `P3/VerifyBytesZkPlainBase.lean`)
for every hiding preset `pr : ZkPreset` (`P3/GoldilocksExt3ZkPreset.lean`): the profile has the FRI
parameters of the preset (`P.fri = pr.fri`), the numeric hypotheses on the key carry the list bound
`pr.L` of the preset, and the ideal theorems are taken at agreement `pr.θ`. The bounds are those of
the theorems at `ultraCompact400KBZk`.

Four theorems carry the probability argument:

* `verifyBytesZk_soundness_v6zk_oneShard_preset_sq`,
  `verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq`: keys without fixed traces, the event of
  the ideal conclusion (no tuple of the hiding ball with the constraints and balanced lookups);
* `verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq`,
  `verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq`: keys generated from fixed traces `T`,
  the event `¬ OneShardStatementHoldsFieldFixedBaseZk` (fixed columns tied to `T`, base-field
  tuples).

Every other theorem follows from these four by an inclusion of events, as at
`ultraCompact400KBZk`: the statements with balance in the field (`field`), with every zero on
every row (`plain_field`), with the sender bound (`fieldLift`), with integer balance (`int`), with
base-field tuples (`field_base`, `int_base`) and with base-field tables (`plain_field_base`,
`plain_int_base`), for one-shard batches and single proofs, keyed and without fixed traces.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard,
constraints and lookup balance, charging the squeeze queries**, any number of circuits and of
active circuits. -/
theorem verifyBytesZk_soundness_v6zk_oneShard_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = pr.fri.logBlowup)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
                  key.hidingParams pr.θ DomainSep.saltLen l' f (zkBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := pr.multiArity hfriP
  have htwo : sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 :=
    ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hs hlb pr.lb_le
  exact verifyBytesZk_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
      key.hidingParams pr.θ DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = pr.fri := hf.trans hfriP
      have hslots : pr.fri.numQueries + 1 ≤ sys.fri.numQueries + 1 := le_of_eq (by rw [hfri])
      have hI :=
        soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq
          P.bounds.toBounds pr s₀ sys hfri key.hidingParams saltEmbed hplain hfixed hheightOk htwo
          hshards1 (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ le_rfl hslots
          (by norm_num) hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)


/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard,
with the statement of the shard and lookup balance in the field, charging the squeeze queries.**
The hypotheses of `verifyBytesZk_soundness_v6zk_oneShard_preset_sq`; the event is that
`Profile.verifyBytesZkOf P G` accepts, against an oracle agreeing with the final log, while the
decoded preamble does not satisfy `OneShardStatementHoldsFieldZk`. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = pr.fri.logBlowup)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldZk starkModel sys
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_soundness_v6zk_oneShard_preset_sq hk hs pr hfriP
      hshards1
    hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun l' f => ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  obtain ⟨-, b, hb, hchk⟩ := verifyBytesZkOf_batchCheck hk hs hacc
  have hbo : zkBatchOf (output out.1).2.2 = b := by simp [zkBatchOf, hb]
  obtain ⟨hdr, proof, hhdr, hproof⟩ := single_of_batchCheckZkOf hma hshards1 hchk
  rw [hbo] at hbad ⊢
  by_contra hnv
  exact hbad (oneShardStatementHoldsFieldZk_of_not_violates hhdr hproof hnv)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard,
with every zero enforced on every row and lookup balance in the field, charging the squeeze
queries**, for a key whose zeros are plain (`Admissible.constraintsPlainOk`): the event is that
an accepted batch fails `OneShardStatementHoldsFieldPlainZk`. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_plain_field_preset_sq {P : Profile} {vkBytes :
    ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = pr.fri.logBlowup)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainZk starkModel sys
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq hk hs pr
      hfriP
    hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hF => hE.2 (hF.plain hplainC)⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard,
with lookup balance in the field and the sender bound, charging the squeeze queries.** The
hypotheses of `verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq`; the event is that
`Profile.verifyBytesZkOf P G` accepts, against an oracle agreeing with the final log, while the
decoded preamble does not satisfy `OneShardStatementHoldsFieldLiftZk` at the bounds of the
profile. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_fieldLift_preset_sq {P : Profile} {vkBytes :
    ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = pr.fri.logBlowup)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftZk starkModel sys P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq hk hs pr
      hfriP
    hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.lift (verifyBytesZkOf_preOk hk hs hma hacc).2.1)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard,
with integer lookup balance, charging the squeeze queries.** The hypotheses of
`verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq`, the key check of integer balance of one
shard
in the characteristic of Goldilocks (`oneShardBalanceKeyOk`) and a profile that checks the
statement (`P.statementChecks`); the event is that `Profile.verifyBytesZkOf P G` accepts, against
an oracle agreeing with the final log, while the decoded preamble does not satisfy
`OneShardStatementHoldsIntZk` at the bounds of the profile. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_int_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = pr.fri.logBlowup)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntZk starkModel sys P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have := fp3Model_charP
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_fieldLift_preset_sq hk hs
      pr hfriP
    hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey ((verifyBytesZkOf_preOk hk hs hma hacc).2.2 hstmt))

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard,
with lookup balance in the field, the sender bound and base-field traces, charging the squeeze
queries.** The hypotheses and the bound of `verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq`;
the
event is that an accepted batch fails `OneShardStatementHoldsFieldLiftBaseZk` at the bounds of
the profile. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq {P : Profile} {vkBytes :
    ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = pr.fri.logBlowup)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftBaseZk starkModel sys P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := pr.multiArity hfriP
  have htwo5 := ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hs hlb pr.lb_le
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_soundness_v6zk_oneShard_preset_sq hk hs pr hfriP
      hshards1
    hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun l' f => ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  obtain ⟨hf, b, hb, hchk⟩ := verifyBytesZkOf_batchCheck hk hs hacc
  have hbo : zkBatchOf (output out.1).2.2 = b := by simp [zkBatchOf, hb]
  obtain ⟨hdr, proof, hhdr, hproof⟩ := single_of_batchCheckZkOf hma hshards1 hchk
  obtain ⟨htwo, hθ⟩ := pr.heights (hf.trans hfriP) htwo5
  rw [hbo] at hbad ⊢
  by_contra hnv
  exact hbad (oneShardStatementHoldsFieldLiftBaseZk_of_not_violates hhdr hproof
    (preOk_of_batchCheckZkOf hma hchk) hheightOk htwo hθ hnv)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard,
with integer lookup balance and base-field traces, charging the squeeze queries.** The
hypotheses of `verifyBytesZk_oneShard_soundness_v6zk_int_preset_sq`; the event is that an accepted
batch
fails `OneShardStatementHoldsIntBaseZk` at the bounds of the profile. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = pr.fri.logBlowup)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntBaseZk starkModel sys P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have := fp3Model_charP
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq hk hs
    pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey ((verifyBytesZkOf_preOk hk hs hma hacc).2.2 hstmt))

/-- **Random-oracle soundness of the one-shard hiding byte-level verifier at a hiding preset,
with every zero enforced on every row and base-field tables, balance in the field.** The
hypotheses and the bound of `verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq` and a key
whose
zeros are plain (`Admissible.constraintsPlainOk`); the event is that an accepted batch fails
`OneShardStatementHoldsFieldPlainBaseZk` with tables over `ZMod p` (`Goldilocks.toZMod`). -/
theorem verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_preset_sq {P : Profile}
    {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = pr.fri.logBlowup)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := pr.multiArity hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hs hlb pr.lb_le
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq
    hk hs pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC (verifyBytesZkOf_preOk hk hs hma hacc).2.1 htwoK)

/-- **Random-oracle soundness of the one-shard hiding byte-level verifier at a hiding preset,
with every zero enforced on every row, base-field tables and integer balance.** The hypotheses
and the bound of `verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq` and a key whose zeros
are
plain; the event is that an accepted batch fails `OneShardStatementHoldsIntPlainBaseZk`. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_preset_sq {P : Profile} {vkBytes :
    ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = pr.fri.logBlowup)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := pr.multiArity hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hs hlb pr.lb_le
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq
    hk hs pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC (verifyBytesZkOf_preOk hk hs hma hacc).2.1 htwoK)

end Cryptix.CertiFRI.P3.VerifyBytesZkSound

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset, constraints and
lookup balance, charging the squeeze queries**, any number of circuits and active circuits. -/
theorem verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
                  key.hidingParams pr.θ DomainSep.saltLen l' f (zkSingleOf (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := pr.multiArity hfriP
  have htwo : sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 :=
    ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hs hlb pr.lb_le
  exact verifyBytesZkSingle_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
      key.hidingParams pr.θ DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = pr.fri := hf.trans hfriP
      have hslots : pr.fri.numQueries + 1 ≤ sys.fri.numQueries + 1 := le_of_eq (by rw [hfri])
      have hI := soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq
        P.bounds.toBounds pr s₀ sys hfri key.hidingParams saltEmbed hplain hfixed hheightOk htwo
        (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ le_rfl hslots
        (by norm_num) hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)


/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset, with
lookup balance in the field and the sender bound, charging the squeeze queries.** The hypotheses
and the bound of `verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq`; the event is that
`Profile.verifyBytesZkSingleOf P G` accepts, against an oracle agreeing with the final log, while
the preamble of the decoded single proof does not satisfy `OneShardStatementHoldsFieldLiftZk` at
the bounds of the profile. -/
theorem verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftZk starkModel sys P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq hk hs pr
      hfriP hlb
    hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun l' f => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  obtain ⟨-, hchk⟩ := verifyBytesZkSingleOf_singleCheck hk hs hacc
  by_contra hnv
  exact hbad ((oneShardStatementHoldsFieldZk_of_not_singleViolates hnv).lift
    (preOk_of_singleCheckZkOf hma hchk))

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset, with
integer lookup balance, charging the squeeze queries.** The hypotheses of
`verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq`, the key check of integer balance of one
shard
(`oneShardBalanceKeyOk`) and a profile that checks the statement; the event is that an accepted
single proof fails `OneShardStatementHoldsIntZk` at the bounds of the profile. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_int_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntZk starkModel sys P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have := fp3Model_charP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq hk hs pr
      hfriP hlb
    hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey (verifyBytesZkSingleOf_statementOk hk hs hacc hstmt))

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset, with
lookup balance in the field, the sender bound and base-field traces, charging the squeeze
queries.** The hypotheses and the bound of `verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq`;
the
event is that an accepted single proof fails `OneShardStatementHoldsFieldLiftBaseZk` at the
bounds of the profile. -/
theorem verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftBaseZk starkModel sys P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := pr.multiArity hfriP
  have htwo5 := ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hs hlb pr.lb_le
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq hk hs pr
      hfriP hlb
    hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun l' f => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  obtain ⟨hf, hchk⟩ := verifyBytesZkSingleOf_singleCheck hk hs hacc
  obtain ⟨htwo, hθ⟩ := pr.heights (hf.trans hfriP) htwo5
  by_contra hnv
  exact hbad (oneShardStatementHoldsFieldLiftBaseZk_of_not_singleViolates
    (preOk_of_singleCheckZkOf hma hchk) hheightOk htwo hθ hnv)

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset, with
integer lookup balance and base-field traces, charging the squeeze queries.** The hypotheses of
`verifyBytesZkSingle_soundness_v6zk_int_preset_sq`; the event is that an accepted single proof fails
`OneShardStatementHoldsIntBaseZk` at the bounds of the profile. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntBaseZk starkModel sys P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have := fp3Model_charP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq hk hs pr
      hfriP
    hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey (verifyBytesZkSingleOf_statementOk hk hs hacc hstmt))

/-- **Random-oracle soundness of the hiding byte-level single-proof verifier at
a hiding preset,
with every zero enforced on every row and base-field tables, balance in the field.** The
hypotheses and the bound of `verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq` and a key
whose
zeros are plain; the event is that an accepted single proof fails
`OneShardStatementHoldsFieldPlainBaseZk`. -/
theorem verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq {P : Profile} {vkBytes :
    ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := pr.multiArity hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hs hlb pr.lb_le
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq
    hk hs pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC (preOk_of_singleCheckZkOf hma (verifyBytesZkSingleOf_singleCheck hk hs hacc).2) htwoK)

/-- **Random-oracle soundness of the hiding byte-level single-proof verifier at
a hiding preset,
with every zero enforced on every row, base-field tables and integer balance.** The hypotheses
and the bound of `verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq` and a key whose zeros are
plain;
the event is that an accepted single proof fails `OneShardStatementHoldsIntPlainBaseZk`. -/
theorem verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq {P : Profile} {vkBytes :
    ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := pr.multiArity hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hs hlb pr.lb_le
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq
    hk hs pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC (preOk_of_singleCheckZkOf hma (verifyBytesZkSingleOf_singleCheck hk hs hacc).2) htwoK)

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

namespace Cryptix.CertiFRI.P3.VerifyBytesZkKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk VerifyBytesZkSound ByteLinkPinnedFixed

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard and
hiding keys generated from fixed traces, with lookup balance in the field and base-field tuples,
charging the squeeze queries**: the event is that an accepted batch on the generated key fails
`OneShardStatementHoldsFieldFixedBaseZk` for `T`. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedBatchTranscriptSimulationZkSq (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hNp hfix1 le_rfl le_rfl s₀
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck
  have hsys := zkKeyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversaryZk k₀ sys T hadv
  let attempt : Digest × A → Digest × ZkBatch := fun p => (p.1, zkBatchOf (output p.2).2.2)
  let E : Digest × ZkBatch → Prop := fun a =>
    ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
          (zkBatchOf (output out.1.2).2.2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperimentZk k₀ sys T hout G hG
    obtain ⟨hchk, hf⟩ := fixedBatchCheckZkOf_of_verifyBytesZkOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  have hfri : sys.fri = pr.fri := hf.trans hfriP
  have hslots : pr.fri.numQueries + 1 ≤ sys.fri.numQueries + 1 := le_of_eq (by rw [hfri])
  have htwo : sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 :=
    ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hks hlb pr.lb_le
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentFixedZk s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
      P.bounds.toBounds (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversaryZk k₀ sys T adv)
    hadvK attempt E (fun a => BatchCoveredZk P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedBatchCheckZkOf, Bool.and_eq_true] at h
      exact ⟨batchCoveredZk_of_batchCheckZkOf h.2, hE⟩) cont hcont
  have hideal := soundness_fixedZkBase_preset_sq P.bounds.toBounds pr s₀ sys hfri
    k₀.hidingParams saltEmbed T fixedSaltsZk hplain hfixed hheightOk htwo hshards1
    (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ hT le_rfl hslots (by norm_num)
    hcap (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt).bind cont =
      batchExperimentFixedZk s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
        P.bounds.toBounds (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt) attempt :=
    bind_batchExperimentFixedZk s₀ sys k₀.hidingParams hcap T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal) le_rfl
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad⟩


/-- **Random-oracle soundness of the hiding byte-level verifier at a hiding preset for keys
generated from fixed traces, with lookup balance in the field**: the event is that an accepted
proof on the generated key fails `OneShardStatementHoldsFieldFixedZk` for `T`. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq hw
    hrw hml hck hks hT hfix1 pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hF => hE.2 hF.toFixed⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard and
hiding keys generated from fixed traces, with every zero enforced on every row of the fixed and
main columns and lookup balance in the field**, for a key whose zeros are plain
(`Admissible.constraintsPlainOk`): the event is that an accepted batch fails
`OneShardStatementHoldsFieldPlainFixedZk` for `T`. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq hw
      hrw hml
    hck hks hT hfix1 pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hF => hE.2 (hF.plain hplainC)⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard and
hiding keys generated from fixed traces, with lookup balance in the field and the sender bound,
charging the squeeze queries.** The hypotheses and the bound of
`verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq`; the event is that an accepted batch
on
the generated key fails `OneShardStatementHoldsFieldLiftFixedZk` for `T` at the bounds of the
profile. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedZk starkModel sys T P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq hw
      hrw hml
    hck hks hT hfix1 pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.lift (verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).1)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard and
hiding keys generated from fixed traces, with integer lookup balance, charging the squeeze
queries.** The hypotheses of `verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq`, the key
check of integer balance of one shard (`oneShardBalanceKeyOk`, on the system of the template) and
a profile that checks the statement; the event is that an accepted batch on the generated key
fails `OneShardStatementHoldsIntFixedZk` for `T` at the bounds of the profile. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_int_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedZk starkModel sys T P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have := fp3Model_charP
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_preset_sq
      hw hrw
    hml hck hks hT hfix1 pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey ((verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).2 hstmt))

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard and
hiding keys generated from fixed traces, with lookup balance in the field, the sender bound and
base-field tuples.** The hypotheses and the bound of
`verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq`; the event is that an accepted batch
on
the generated key fails `OneShardStatementHoldsFieldLiftFixedBaseZk` for `T` at the bounds of the
profile. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ
        s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.lift (verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).1)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at a hiding preset for one shard and
hiding keys generated from fixed traces, with integer lookup balance and base-field tuples.** The
hypotheses of `verifyBytesZk_oneShard_soundness_v6zk_keyed_int_preset_sq`; the event is that an
accepted
batch on the generated key fails `OneShardStatementHoldsIntFixedBaseZk` for `T` at the bounds of
the profile. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have := fp3Model_charP
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ
        s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey ((verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).2 hstmt))

/-- **Random-oracle soundness of the one-shard hiding byte-level verifier at
a hiding preset for
keys generated from fixed traces, with every zero enforced on every row and base-field tables,
balance in the field.** The hypotheses and the bound of
`verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq` and a key whose zeros are plain;
the
event is that an accepted batch on the generated key fails
`OneShardStatementHoldsFieldPlainFixedBaseZk` for `T`. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_preset_sq {P : Profile} {k₀ :
    ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := pr.multiArity hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hks hlb pr.lb_le
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ
        s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC hT (verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).1
    (verifyBytesZkOf_keyed_heights hw hrw hml hck hks hma hacc) htwoK)

/-- **Random-oracle soundness of the one-shard hiding byte-level verifier at
a hiding preset for
keys generated from fixed traces, with every zero enforced on every row, base-field tables and
integer balance.** The hypotheses and the bound of
`verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq` and a key whose zeros are plain;
the
event is that an accepted batch on the generated key fails
`OneShardStatementHoldsIntPlainFixedBaseZk`
for `T`. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_preset_sq {P : Profile} {k₀ :
    ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := pr.multiArity hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hks hlb pr.lb_le
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ
    hkey hstmt s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC hT (verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).1
    (verifyBytesZkOf_keyed_heights hw hrw hml hck hks hma hacc) htwoK)

end Cryptix.CertiFRI.P3.VerifyBytesZkKeyed

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset for hiding keys
generated from fixed traces, with lookup balance in the field and base-field tuples, charging the
squeeze queries**: the event is that an accepted single proof on the generated key fails
`OneShardStatementHoldsFieldFixedBaseZk` for `T`. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedSingleTranscriptSimulationZkSq (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀
      sys T hma hNp hfix1 le_rfl le_rfl s₀
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck
  have hsys := zkKeyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversaryZk k₀ sys T hadv
  let attempt : Digest × A → Digest × ZkSingleAttempt :=
    fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)
  let E : Digest × ZkSingleAttempt → Prop := fun a =>
    ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
          (output out.1.2).1 (output out.1.2).2 = true) ∧
        ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
          (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperimentZk k₀ sys T hout G hG
    obtain ⟨hchk, hf⟩ :=
      fixedSingleCheckZkOf_of_verifyBytesZkSingleOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)))
      (hybridLoss_nonneg 12 (NT + N) (NT + Q))
  have hfri : sys.fri = pr.fri := hf.trans hfriP
  have hslots : pr.fri.numQueries + 1 ≤ sys.fri.numQueries + 1 := le_of_eq (by rw [hfri])
  have htwo : sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 :=
    ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hks hlb pr.lb_le
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    experimentFixedZkSingle s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
      P.bounds.toBounds (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversaryZk k₀ sys T adv)
    hadvK attempt E (fun a => SingleCoveredZk P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedSingleCheckZkOf, Bool.and_eq_true] at h
      exact ⟨singleCoveredZk_of_singleCheckZkOf h.2, hE⟩) cont hcont
  have hideal := soundness_fixedZkSingleBase_preset_sq P.bounds.toBounds pr s₀ sys hfri
    k₀.hidingParams saltEmbed T fixedSaltsZk hplain hfixed hheightOk htwo
    (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ hT le_rfl hslots (by norm_num)
    hcap (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt).bind cont =
      experimentFixedZkSingle s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
        P.bounds.toBounds (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt) attempt :=
    bind_experimentFixedZkSingle s₀ sys k₀.hidingParams hcap T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal) le_rfl
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad⟩


/-- **Random-oracle soundness of the hiding byte-level verifier at a hiding preset for keys
generated from fixed traces, with lookup balance in the field**: the event is that an accepted
proof on the generated key fails `OneShardStatementHoldsFieldFixedZk` for `T`. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq hw
    hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hF => hE.2 hF.toFixed⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset for hiding
keys generated from fixed traces, with every zero enforced on every row of the fixed and main
columns and lookup balance in the field**, for a key whose zeros are plain
(`Admissible.constraintsPlainOk`): the event is that an accepted single proof fails
`OneShardStatementHoldsFieldPlainFixedZk` for `T`. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq hw hrw
      hml
    hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hF => hE.2 (hF.plain hplainC)⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset for hiding
keys generated from fixed traces, with lookup balance in the field and the sender bound.** The
hypotheses and the bound of `verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq`; the event
is that
an accepted single proof on the generated key fails `OneShardStatementHoldsFieldLiftFixedZk` for
`T` at the bounds of the profile. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedZk starkModel sys T P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.lift (verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).1)

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset for hiding
keys generated from fixed traces, with integer lookup balance.** The hypotheses of
`verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq`, the key check of integer balance of one
shard
(`oneShardBalanceKeyOk`, on the system of the template) and a profile that checks the statement;
the event is that an accepted single proof on the generated key fails
`OneShardStatementHoldsIntFixedZk` for `T` at the bounds of the profile. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedZk starkModel sys T P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have := fp3Model_charP
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey
    ((verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).2 hstmt))

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset for hiding
keys generated from fixed traces, with lookup balance in the field, the sender bound and
base-field tuples.** The hypotheses and the bound of
`verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq`; the event is that an accepted single
proof on
the generated key fails `OneShardStatementHoldsFieldLiftFixedBaseZk` for `T` at the bounds of the
profile: the trace columns of the tuple are Goldilocks-valued (`TupleBaseZk`). -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.lift (verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).1)

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at a hiding preset for hiding
keys generated from fixed traces, with integer lookup balance and base-field tuples.** The
hypotheses of `verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq`; the event is that an
accepted
single proof on the generated key fails `OneShardStatementHoldsIntFixedBaseZk` for `T` at the
bounds of the profile. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have := fp3Model_charP
  have hma := pr.multiArity hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey
    ((verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).2 hstmt))

/-- **Random-oracle soundness of the hiding byte-level single-proof verifier at
a hiding preset,
for keys generated from fixed traces, with every zero enforced on every row and base-field tables,
balance in the field.** The hypotheses and the bound of
`verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq` and a key whose zeros are plain;
the event
is that an accepted single proof on the generated key fails
`OneShardStatementHoldsFieldPlainFixedBaseZk` for `T`: Goldilocks tables of the fixed and main
traces on which every zero vanishes on every row. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq {P : Profile} {k₀ :
    ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := pr.multiArity hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hks hlb pr.lb_le
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC hT (verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).1
    (verifyBytesZkSingleOf_keyed_heights hw hrw hml hck hks hma hacc) htwoK)

/-- **Random-oracle soundness of the hiding byte-level single-proof verifier at
a hiding preset,
for keys generated from fixed traces, with every zero enforced on every row, base-field tables and
integer balance.** The hypotheses and the bound of
`verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq` and a key whose zeros are plain; the
event
is that an accepted single proof on the generated key fails
`OneShardStatementHoldsIntPlainFixedBaseZk` for `T`. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := pr.multiArity hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem hks hlb pr.lb_le
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey
        hstmt s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC hT (verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).1
    (verifyBytesZkSingleOf_keyed_heights hw hrw hml hck hks hma hacc) htwoK)

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

import CryptixProofs.CertiFRI.P3.VerifyBytesZkSq
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleSq
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ZkPresets

/-!
# Random-oracle soundness of the hiding byte-level verifiers at the other `EP1` presets

The byte-level theorems of `P3/VerifyBytesZkSq.lean` and `P3/VerifyBytesZkSingleSq.lean`
(charging the squeeze queries) with the ideal theorems of `P3/GoldilocksExt3ZkPresets.lean`, for
a profile at `FriParams.compact400KBBalanced` (`58` queries, query proof of work `28`,
`θ = 77 / 256`, `L = 8`) or `FriParams.compact400KBFast` (`62` queries, query proof of work `24`,
`θ = 79 / 256`, `L = 8`) and a hiding key at `logBlowup = 4`:

* `verifyBytesZk_soundness_v6zk_{balanced,fast}_sq`: batch, constraints, any number of shards;
* `verifyBytesZk_soundness_v6zk_oneShard_{balanced,fast}_sq`: batch, constraints and lookup
  balance, one shard;
* `verifyBytesZkSingle_soundness_v6zk_{balanced,fast}_sq`: single proof, constraints;
* `verifyBytesZkSingle_soundness_v6zk_lookups_{balanced,fast}_sq`: single proof, constraints and
  lookup balance.

The bounds and the hypotheses are those of the `ultraCompact400KBZk` theorems, with the Johnson
list bound `L = 8` in the size hypotheses `hB`, `hG`, `hC`, `hZ`. The height hypothesis of the
ideal theorems, `maxLogDegree + 5 ≤ 32`, holds for the system of every hiding key at
`logBlowup = 4` (`ZkKey.maxLogDegree_add_five_le_of_toSystem`).
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- **Random-oracle constraint soundness of `Profile.verifyBytesZk` at `compact400KBBalanced`,
for any number of shards, charging the squeeze queries.** -/
theorem verifyBytesZk_soundness_v6zk_balanced_sq {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBBalanced)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (77 / 256) DomainSep.saltLen
                  l' f (zkBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced hfriP
  have htwo : sys.maxLogDegree + 5 ≤ 32 :=
    (ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb).trans (by norm_num)
  exact verifyBytesZk_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams
      (77 / 256) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.compact400KBBalanced := hf.trans hfriP
      have hslots : 59 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI :=
        soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_compact400KBBalanced_closed_sq
          P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hfixed hheightOk htwo
          (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hC hZ le_rfl hslots (by norm_num)
          hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `compact400KBBalanced` for one shard,
constraints and lookup balance, charging the squeeze queries**, any number of circuits and of
active circuits. -/
theorem verifyBytesZk_soundness_v6zk_oneShard_balanced_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBBalanced)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                  key.hidingParams (77 / 256) DomainSep.saltLen l' f (zkBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced hfriP
  have htwo : sys.maxLogDegree + 5 ≤ 32 :=
    (ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb).trans (by norm_num)
  exact verifyBytesZk_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
      key.hidingParams (77 / 256) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.compact400KBBalanced := hf.trans hfriP
      have hslots : 59 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI :=
        soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_compact400KBBalanced_closed_sq
          P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hplain hfixed hheightOk htwo
          hshards1 (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ le_rfl hslots
          (by norm_num) hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

/-- **Random-oracle constraint soundness of `Profile.verifyBytesZk` at `compact400KBFast`,
for any number of shards, charging the squeeze queries.** -/
theorem verifyBytesZk_soundness_v6zk_fast_sq {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBFast)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (79 / 256) DomainSep.saltLen
                  l' f (zkBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesUnpinnedMultiKeyed.multiArity_of_compact400KBFast hfriP
  have htwo : sys.maxLogDegree + 5 ≤ 32 :=
    (ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb).trans (by norm_num)
  exact verifyBytesZk_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams
      (79 / 256) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.compact400KBFast := hf.trans hfriP
      have hslots : 63 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI :=
        soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_compact400KBFast_closed_sq
          P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hfixed hheightOk htwo
          (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hC hZ le_rfl hslots (by norm_num)
          hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `compact400KBFast` for one shard,
constraints and lookup balance, charging the squeeze queries**, any number of circuits and of
active circuits. -/
theorem verifyBytesZk_soundness_v6zk_oneShard_fast_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBFast)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                  key.hidingParams (79 / 256) DomainSep.saltLen l' f (zkBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesUnpinnedMultiKeyed.multiArity_of_compact400KBFast hfriP
  have htwo : sys.maxLogDegree + 5 ≤ 32 :=
    (ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb).trans (by norm_num)
  exact verifyBytesZk_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
      key.hidingParams (79 / 256) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.compact400KBFast := hf.trans hfriP
      have hslots : 63 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI :=
        soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_compact400KBFast_closed_sq
          P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hplain hfixed hheightOk htwo
          hshards1 (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ le_rfl hslots
          (by norm_num) hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

end Cryptix.CertiFRI.P3.VerifyBytesZkSound

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- **Random-oracle constraint soundness of `Profile.verifyBytesZkSingle` at
`compact400KBBalanced`, charging the squeeze queries**, any number of circuits and active
circuits. -/
theorem verifyBytesZkSingle_soundness_v6zk_balanced_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBBalanced)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (77 / 256) DomainSep.saltLen
                  l' f (zkSingleOf (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced hfriP
  have htwo : sys.maxLogDegree + 5 ≤ 32 :=
    (ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb).trans (by norm_num)
  exact verifyBytesZkSingle_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams
      (77 / 256) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.compact400KBBalanced := hf.trans hfriP
      have hslots : 59 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI := soundness_verifyTensorMultiArityPrunedSpongeJZk_compact400KBBalanced_closed_sq
        P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hfixed hheightOk htwo
        (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hC hZ le_rfl hslots (by norm_num) hcap
        hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `compact400KBBalanced`,
constraints and lookup balance, charging the squeeze queries**, any number of circuits and active
circuits. -/
theorem verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBBalanced)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                  key.hidingParams (77 / 256) DomainSep.saltLen l' f (zkSingleOf (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced hfriP
  have htwo : sys.maxLogDegree + 5 ≤ 32 :=
    (ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb).trans (by norm_num)
  exact verifyBytesZkSingle_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
      key.hidingParams (77 / 256) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.compact400KBBalanced := hf.trans hfriP
      have hslots : 59 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI := soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_compact400KBBalanced_closed_sq
        P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hplain hfixed hheightOk htwo
        (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ le_rfl hslots
        (by norm_num) hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

/-- **Random-oracle constraint soundness of `Profile.verifyBytesZkSingle` at
`compact400KBFast`, charging the squeeze queries**, any number of circuits and active
circuits. -/
theorem verifyBytesZkSingle_soundness_v6zk_fast_sq {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBFast)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (79 / 256) DomainSep.saltLen
                  l' f (zkSingleOf (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesUnpinnedMultiKeyed.multiArity_of_compact400KBFast hfriP
  have htwo : sys.maxLogDegree + 5 ≤ 32 :=
    (ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb).trans (by norm_num)
  exact verifyBytesZkSingle_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams
      (79 / 256) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.compact400KBFast := hf.trans hfriP
      have hslots : 63 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI := soundness_verifyTensorMultiArityPrunedSpongeJZk_compact400KBFast_closed_sq
        P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hfixed hheightOk htwo
        (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hC hZ le_rfl hslots (by norm_num) hcap
        hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `compact400KBFast`,
constraints and lookup balance, charging the squeeze queries**, any number of circuits and active
circuits. -/
theorem verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBFast)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                  key.hidingParams (79 / 256) DomainSep.saltLen l' f (zkSingleOf (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesUnpinnedMultiKeyed.multiArity_of_compact400KBFast hfriP
  have htwo : sys.maxLogDegree + 5 ≤ 32 :=
    (ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb).trans (by norm_num)
  exact verifyBytesZkSingle_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
      key.hidingParams (79 / 256) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.compact400KBFast := hf.trans hfriP
      have hslots : 63 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI := soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_compact400KBFast_closed_sq
        P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hplain hfixed hheightOk htwo
        (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ le_rfl hslots
        (by norm_num) hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

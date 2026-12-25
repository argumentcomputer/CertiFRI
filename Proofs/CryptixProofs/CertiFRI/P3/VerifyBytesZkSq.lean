import CryptixProofs.CertiFRI.P3.VerifyBytesZkEp1
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ZkSq

/-!
# Random-oracle soundness of the hiding byte-level verifier, charging the squeeze queries

The byte-level statement `VerifyBytesZkSound.verifyBytesZk_soundness_of_ideal` with the ideal
theorems of the hiding verifier at `FriParams.ultraCompact400KBZk` that charge the round error to
the squeeze queries only (`P3/GoldilocksExt3ZkSq.lean`). The transcript simulator asks at most `5`
squeeze coordinates per byte-level query (`VerifyBytesZkSound.batchTranscriptSimulationZk`), so the
linear term is `(5 (Q + N) + SQ) · (3/4) / 2 ^ 128` in place of
`(c (Q + N) + SQ) · (3/4) / 2 ^ 128`, `c = S + 11`:

* `verifyBytesZk_soundness_v6zk_sq`: constraint soundness for any number of shards;
* `verifyBytesZk_soundness_v6zk_oneShard_sq`: constraints and lookup balance for one shard.

Both bounds are

`(5 (Q + N) + SQ) · (3/4) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + hybridLoss c N Q`,

`c = S + 11`, `N = byteBatchQueries 55 S`, `SQ = S · shardQueriesPrunedSponge`. The hypotheses are
those of `P3/VerifyBytesZkEp1.lean`.

## Security

The dominant term is `5 (Q + N) · (3/4) / 2 ^ 128 = 3.75 (Q + N) / 2 ^ 128`, whatever the number
of shards: about `128 − log₂ 3.75 − log₂ Q ≈ 126.1 − log₂ Q` bits for `Q ≫ N`.

| adversary queries `Q` | bound (bits) |
|---|---|
| `2 ^ 40` | `≈ 86.1` |
| `2 ^ 60` | `≈ 66.1` |
| `2 ^ 64` | `≈ 62.1` |
| `2 ^ 80` | `≈ 46.1` |

The quadratic terms (`3 M² / 2 ^ 257` and `hybridLoss`, `M = c (Q + N) + SQ`) stay below the
linear term for `M ≤ 2 ^ 128`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- **Random-oracle constraint soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk`,
for any number of shards, charging the squeeze queries.** -/
theorem verifyBytesZk_soundness_v6zk_sq {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (37 / 128) DomainSep.saltLen
                  l' f (zkBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwo := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
  exact verifyBytesZk_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams
      (37 / 128) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
      have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI :=
        soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed_sq
          P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hfixed hheightOk htwo
          (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hC hZ le_rfl hslots (by norm_num)
          hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard,
constraints and lookup balance, charging the squeeze queries**, any number of circuits and of
active circuits. -/
theorem verifyBytesZk_soundness_v6zk_oneShard_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                  key.hidingParams (37 / 128) DomainSep.saltLen l' f (zkBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwo := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
  exact verifyBytesZk_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
      key.hidingParams (37 / 128) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
      have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI :=
        soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed_sq
          P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hplain hfixed hheightOk htwo
          hshards1 (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ le_rfl hslots
          (by norm_num) hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

end Cryptix.CertiFRI.P3.VerifyBytesZkSound

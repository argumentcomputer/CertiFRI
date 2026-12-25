import CryptixProofs.CertiFRI.P3.VerifyBytesZkSound
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonZkClosed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiKeyed

/-!
# Random-oracle soundness of the hiding byte-level verifier at `ultraCompact400KBZk`

The byte-level statement `VerifyBytesZkSound.verifyBytesZk_soundness_of_ideal` with the ideal
theorems of the hiding verifier at `FriParams.ultraCompact400KBZk` (`θ = 37/128`, `L = 10`,
`P3/GoldilocksExt3JohnsonZkClosed.lean`) plugged in, for a hiding key `vkBytes` decoding to a key
`key` with `logBlowup = 4` and system `sys = key.toSystem`:

* `verifyBytesZk_soundness_v6zk`: **constraint soundness for any number of shards** (some active
  circuit set of some shard has no member of its joint Johnson ball satisfying its constraints,
  `BatchViolatesTensorPrunedSpongeJZk`);
* `verifyBytesZk_soundness_v6zk_oneShard`: **constraints and lookup balance for one shard**
  (`P.bounds.shards = 1`, `BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk`, lookups plain).

Both bounds are

`(c (Q + N) + SQ) · (3/4) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + hybridLoss c N Q`,

`c = S + 11`, `N = byteBatchQueries 55 S = 1536 + 434896 S`, `SQ = S · shardQueriesPrunedSponge`,
`hybridLoss c N Q = ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`,
`M = c (Q + N)`, for an adversary with at most `Q` byte-level queries.

The hypotheses are runnable checks: on the key (`logBlowup = 4`, `0 < maxLogArity`), on its
system (`FixedOk`, `HeightOk`, lookups plain, bounds below `p`, the size inequalities `hC`, `hZ`
(and `hB`, `hG` for balance) of the ideal instance) and on the profile (its FRI parameters, one
shard for balance). The height hypothesis of the ideal instances is a fact of every hiding key at
`logBlowup = 4` (`ZkKey.maxLogDegree_add_five_le_of_toSystem`).

## Security

The dominant term is `c (Q + N) · (3/4) / 2 ^ 128`. For `Q ≫ N` (`N ≈ 2 ^ 18.7` at `S = 1`,
`≈ 2 ^ 22.7` at `S = 16`) it is `≈ 0.75 c Q / 2 ^ 128`, so the bound is about
`128 − log₂(0.75 c) − log₂ Q` bits:

| adversary queries `Q` | shards `S` | `c` | bound (bits) |
|---|---|---|---|
| `2 ^ 40` | `1` | `12` | `≈ 84.8` |
| `2 ^ 60` | `1` | `12` | `≈ 64.8` |
| `2 ^ 64` | `1` | `12` | `≈ 60.8` |
| `2 ^ 40` | `16` | `27` | `≈ 83.7` |
| `2 ^ 60` | `16` | `27` | `≈ 63.7` |
| `2 ^ 80` | `16` | `27` | `≈ 43.7` |

The quadratic terms (`3 M² / 2 ^ 257` and `hybridLoss`, `M = c (Q + N)`) stay below the linear
term for `M ≤ 2 ^ 128`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- The ideal bounds at `ultraCompact400KBZk` are nonnegative. Stated for variables, so that
the bound passed to `verifyBytesZk_soundness_of_ideal` is not unfolded at the counts of a
system. -/
theorem idealBound128_nonneg (SQ a b : ℕ) :
    (0 : ℝ) ≤ ((b + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((a + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 := by
  positivity

/-- **Random-oracle constraint soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk`,
for any number of shards.** -/
theorem verifyBytesZk_soundness_v6zk {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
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
            ((c * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwo := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
  exact verifyBytesZk_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams
      (37 / 128) DomainSep.saltLen l f a)
    (fun Q _ => ((Q + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a _ => idealBound128_nonneg SQ a a)
    (fun hf {A} {adv} {Q} {_} hadv _ attempt => by
      have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
      have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI := soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed
        P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hfixed hheightOk htwo
        (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hC hZ le_rfl hslots (by norm_num) hcap
        hadv attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard,
constraints and lookup balance**, any number of circuits and of active circuits. -/
theorem verifyBytesZk_soundness_v6zk_oneShard {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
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
            ((c * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwo := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
  exact verifyBytesZk_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
      key.hidingParams (37 / 128) DomainSep.saltLen l f a)
    (fun Q _ => ((Q + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a _ => idealBound128_nonneg SQ a a)
    (fun hf {A} {adv} {Q} {_} hadv _ attempt => by
      have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
      have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI := soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed
        P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hplain hfixed hheightOk htwo
        hshards1 (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ le_rfl hslots
        (by norm_num) hadv attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

end Cryptix.CertiFRI.P3.VerifyBytesZkSound

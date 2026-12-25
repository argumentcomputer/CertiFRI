import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleSound
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ZkSingleSq

/-!
# Random-oracle soundness of the hiding byte-level single-proof verifier, charging the squeeze
queries

The byte-level statement `VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_of_ideal` with
the ideal theorems of the hiding single-proof verifier at `FriParams.ultraCompact400KBZk` that
charge the round error to the squeeze queries only (`P3/GoldilocksExt3ZkSingleSq.lean`). The
transcript simulator asks at most `5` squeeze coordinates per byte-level query
(`VerifyBytesZkSingleSound.singleTranscriptSimulationZk`), so the linear term is
`(5 (Q + N) + SQ) · (3/4) / 2 ^ 128` in place of `(12 (Q + N) + SQ) · (3/4) / 2 ^ 128`:

* `verifyBytesZkSingle_soundness_v6zk_sq`: constraints, any number of circuits and active
  circuits;
* `verifyBytesZkSingle_soundness_v6zk_lookups_sq`: constraints and lookup balance.

Both bounds are

`(5 (Q + N) + SQ) · (3/4) / 2 ^ 128 + 3 (12 (Q + N) + SQ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q`,

`N = byteBatchQueries 55 1`, `SQ = shardQueriesPrunedSponge sys B 32`, with the hypotheses of
`P3/VerifyBytesZkSingleSound.lean`: the bound of `P3/VerifyBytesZkSq.lean` at one shard.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- **Random-oracle constraint soundness of `Profile.verifyBytesZkSingle` at
`ultraCompact400KBZk`, charging the squeeze queries**, any number of circuits and active
circuits. -/
theorem verifyBytesZkSingle_soundness_v6zk_sq {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (37 / 128) DomainSep.saltLen
                  l' f (zkSingleOf (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwo := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
  exact verifyBytesZkSingle_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams
      (37 / 128) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
      have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI := soundness_verifyTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed_sq
        P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hfixed hheightOk htwo
        (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hC hZ le_rfl hslots (by norm_num) hcap
        hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk`,
constraints and lookup balance, charging the squeeze queries**, any number of circuits and active
circuits. -/
theorem verifyBytesZkSingle_soundness_v6zk_lookups_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
                  key.hidingParams (37 / 128) DomainSep.saltLen l' f (zkSingleOf (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwo := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
  exact verifyBytesZkSingle_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
      key.hidingParams (37 / 128) DomainSep.saltLen l f a)
    (fun Q Qs => ((Qs + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a b => idealBound128_nonneg SQ a b)
    (fun hf {A} {adv} {Q} {Qs} hadv hadvS attempt => by
      have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
      have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI := soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed_sq
        P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hplain hfixed hheightOk htwo
        (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ le_rfl hslots
        (by norm_num) hcap hadv hadvS attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

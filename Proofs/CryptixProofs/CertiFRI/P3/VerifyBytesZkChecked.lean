import CryptixProofs.CertiFRI.P3.VerifyBytesZkPresets
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleZkSound

/-!
# The hiding byte-level theorems under runnable checks

The byte-level theorems of the hiding verifiers charging the squeeze queries, at
`FriParams.ultraCompact400KBZk` (`P3/VerifyBytesZkSq.lean`, `P3/VerifyBytesZkSingleSq.lean`) and at
`compact400KBBalanced`, `compact400KBFast` (`P3/VerifyBytesZkPresets.lean`), with the hypotheses
on the system of the key (`hplain`, `hfixed`, `hheightOk`) replaced by `System.admissible` and the
size hypotheses (`hB`, `hG`, `hC`, `hZ`, `hNp`) by the numeric checks of the hiding verifier
(`Admissible.numericOkZk`, `Admissible.constraintsNumericOkZk`,
`Cryptix/CertiFRI/Stark/AdmissibleZk.lean`). Every hypothesis of the `…_checked` theorems is then a `Bool`
check on the key bytes, the decoded key, its system or the profile, or an equality of the profile
with a preset; the height hypothesis of the ideal theorems is a fact of every hiding key
(`ZkKey.maxLogDegree_add_five_le_of_toSystem`). `CryptixTest/CertiFRI/Stark/ZkHypotheses.lean` evaluates
the checks on the fixtures of multi-stark at `ultraCompact400KBZk`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- `verifyBytesZk_soundness_v6zk_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.constraintsNumericOkZk`
(Johnson list bound `10`) for the sizes. -/
theorem verifyBytesZk_soundness_v6zk_sq_checked {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.constraintsNumericOkZk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, -⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hNp⟩ := Admissible.constraintsNumericOkZk_sound hnum
  exact verifyBytesZk_soundness_v6zk_sq
    hk hs hfriP hlb hcap hfixed hheightOk hNp hC hZ s₀

/-- `verifyBytesZk_soundness_v6zk_oneShard_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.numericOkZk`
(Johnson list bound `10`) for the sizes. -/
theorem verifyBytesZk_soundness_v6zk_oneShard_sq_checked {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOkZk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hB, hG, hNp⟩ := Admissible.numericOkZk_sound hnum
  exact verifyBytesZk_soundness_v6zk_oneShard_sq
    hk hs hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀

/-- `verifyBytesZk_soundness_v6zk_balanced_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.constraintsNumericOkZk`
(Johnson list bound `8`) for the sizes. -/
theorem verifyBytesZk_soundness_v6zk_balanced_sq_checked {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBBalanced)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.constraintsNumericOkZk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, -⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hNp⟩ := Admissible.constraintsNumericOkZk_sound hnum
  exact verifyBytesZk_soundness_v6zk_balanced_sq
    hk hs hfriP hlb hcap hfixed hheightOk hNp hC hZ s₀

/-- `verifyBytesZk_soundness_v6zk_oneShard_balanced_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.numericOkZk`
(Johnson list bound `8`) for the sizes. -/
theorem verifyBytesZk_soundness_v6zk_oneShard_balanced_sq_checked {P : Profile}
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBBalanced)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOkZk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hB, hG, hNp⟩ := Admissible.numericOkZk_sound hnum
  exact verifyBytesZk_soundness_v6zk_oneShard_balanced_sq
    hk hs hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀

/-- `verifyBytesZk_soundness_v6zk_fast_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.constraintsNumericOkZk`
(Johnson list bound `8`) for the sizes. -/
theorem verifyBytesZk_soundness_v6zk_fast_sq_checked {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBFast)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.constraintsNumericOkZk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, -⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hNp⟩ := Admissible.constraintsNumericOkZk_sound hnum
  exact verifyBytesZk_soundness_v6zk_fast_sq
    hk hs hfriP hlb hcap hfixed hheightOk hNp hC hZ s₀

/-- `verifyBytesZk_soundness_v6zk_oneShard_fast_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.numericOkZk`
(Johnson list bound `8`) for the sizes. -/
theorem verifyBytesZk_soundness_v6zk_oneShard_fast_sq_checked {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBFast)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOkZk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hB, hG, hNp⟩ := Admissible.numericOkZk_sound hnum
  exact verifyBytesZk_soundness_v6zk_oneShard_fast_sq
    hk hs hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀

end Cryptix.CertiFRI.P3.VerifyBytesZkSound

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- `verifyBytesZkSingle_soundness_v6zk_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.constraintsNumericOkZk`
(Johnson list bound `10`) for the sizes. -/
theorem verifyBytesZkSingle_soundness_v6zk_sq_checked {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.constraintsNumericOkZk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, -⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hNp⟩ := Admissible.constraintsNumericOkZk_sound hnum
  exact verifyBytesZkSingle_soundness_v6zk_sq
    hk hs hfriP hlb hcap hfixed hheightOk hNp hC hZ s₀

/-- `verifyBytesZkSingle_soundness_v6zk_lookups_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.numericOkZk`
(Johnson list bound `10`) for the sizes. -/
theorem verifyBytesZkSingle_soundness_v6zk_lookups_sq_checked {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOkZk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hB, hG, hNp⟩ := Admissible.numericOkZk_sound hnum
  exact verifyBytesZkSingle_soundness_v6zk_lookups_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀

/-- `verifyBytesZkSingle_soundness_v6zk_balanced_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.constraintsNumericOkZk`
(Johnson list bound `8`) for the sizes. -/
theorem verifyBytesZkSingle_soundness_v6zk_balanced_sq_checked {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBBalanced)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.constraintsNumericOkZk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, -⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hNp⟩ := Admissible.constraintsNumericOkZk_sound hnum
  exact verifyBytesZkSingle_soundness_v6zk_balanced_sq
    hk hs hfriP hlb hcap hfixed hheightOk hNp hC hZ s₀

/-- `verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.numericOkZk`
(Johnson list bound `8`) for the sizes. -/
theorem verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq_checked {P : Profile}
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBBalanced)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOkZk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hB, hG, hNp⟩ := Admissible.numericOkZk_sound hnum
  exact verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀

/-- `verifyBytesZkSingle_soundness_v6zk_fast_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.constraintsNumericOkZk`
(Johnson list bound `8`) for the sizes. -/
theorem verifyBytesZkSingle_soundness_v6zk_fast_sq_checked {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBFast)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.constraintsNumericOkZk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, -⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hNp⟩ := Admissible.constraintsNumericOkZk_sound hnum
  exact verifyBytesZkSingle_soundness_v6zk_fast_sq
    hk hs hfriP hlb hcap hfixed hheightOk hNp hC hZ s₀

/-- `verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq` under runnable checks:
`System.admissible` for the system of the key and `Admissible.numericOkZk`
(Johnson list bound `8`) for the sizes. -/
theorem verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq_checked {P : Profile}
    {vkBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.compact400KBFast)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOkZk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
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
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  obtain ⟨hC, hZ, hB, hG, hNp⟩ := Admissible.numericOkZk_sound hnum
  exact verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

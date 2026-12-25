import CryptixProofs.CertiFRI.P3.CompactZkTransfer
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleSq
import CryptixProofs.CertiFRI.P3.VerifyBytesZkChecked
import CryptixProofs.CertiFRI.P3.VerifyBytesZkPresets
import CryptixProofs.CertiFRI.P3.VerifyBytesZkIntBalance
import CryptixProofs.CertiFRI.P3.VerifyBytesZkBase
import CryptixProofs.CertiFRI.P3.VerifyBytesZkPlainBase
import CryptixProofs.CertiFRI.P3.VerifyBytesZkKeyedBase
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-!
# Random-oracle soundness of the hiding compact verifier

Every byte-level theorem of the hiding single-proof verifier `Profile.verifyBytesZkSingle`, for
`Profile.verifyCompactZkBytes`, the verifier of the hiding outer proofs Ix ships in the compact
format: the same hypotheses, the same experiment and the same bound, by the transfer of
`P3/CompactZkTransfer.lean` (`compactZk_transfer` for a key given by its bytes,
`compactZk_keyed_transfer` for keys generated from fixed traces). The compact bytes and their
bincode re-encoding carry the same hiding single proof under the same transcript, so the
adversary is unchanged and the decoded attempt is the same (`zkSingleOf_zkOutput`).

## Main results

`verifyCompactZkBytes_soundness_<form>` for every `verifyBytesZkSingle_soundness_<form>`:

* at `ultraCompact400KBZk`: `v6zk`, `v6zk_lookups`, `v6zk_sq`, `v6zk_lookups_sq`,
  `v6zk_sq_checked`, `v6zk_lookups_sq_checked`, `v6zk_fieldLift_sq`, `v6zk_int_sq`,
  `v6zk_field_base_sq`, `v6zk_int_base_sq`, `v6zk_plain_field_base_sq`, `v6zk_plain_int_base_sq`;
* at `compact400KBBalanced` and `compact400KBFast`: `v6zk_{balanced,fast}_sq`,
  `v6zk_lookups_{balanced,fast}_sq` and their `_checked` forms;
* for keys generated from fixed traces, at `ultraCompact400KBZk`: `v6zk_keyed_field_sq`,
  `v6zk_keyed_plain_field_sq`, `v6zk_keyed_base_sq`, `v6zk_keyed_fieldLift_sq`,
  `v6zk_keyed_int_sq`, `v6zk_keyed_field_base_sq`, `v6zk_keyed_int_base_sq`,
  `v6zk_keyed_plain_field_base_sq`, `v6zk_keyed_plain_int_base_sq`.
-/

namespace Cryptix.CertiFRI.P3.VerifyCompactZkBytes

open Cryptix.CertiFRI.P3.CompactZkTransfer

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful ChainCoupling UnpinnedWalkZkSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (37 / 128) DomainSep.saltLen
                  l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((12 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk
    hk hs hfriP hlb hcap hfixed hheightOk hNp hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (37 / 128) DomainSep.saltLen
        l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful ChainCoupling UnpinnedWalkZkSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_lookups {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
                  key.hidingParams (37 / 128) DomainSep.saltLen l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((12 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
        key.hidingParams (37 / 128) DomainSep.saltLen l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_sq {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (37 / 128) DomainSep.saltLen
                  l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_sq
    hk hs hfriP hlb hcap hfixed hheightOk hNp hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (37 / 128) DomainSep.saltLen
        l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_lookups_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
                  key.hidingParams (37 / 128) DomainSep.saltLen l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
        key.hidingParams (37 / 128) DomainSep.saltLen l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_sq_checked` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_sq_checked {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (37 / 128) DomainSep.saltLen
                  l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_sq_checked
    hk hs hfriP hlb hcap hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (37 / 128) DomainSep.saltLen
        l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_sq_checked` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_lookups_sq_checked {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
                  key.hidingParams (37 / 128) DomainSep.saltLen l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_sq_checked
    hk hs hfriP hlb hcap hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
        key.hidingParams (37 / 128) DomainSep.saltLen l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_balanced_sq_checked` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_balanced_sq_checked {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (77 / 256) DomainSep.saltLen
                  l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_balanced_sq_checked
    hk hs hfriP hlb hcap hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (77 / 256) DomainSep.saltLen
        l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq_checked` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_lookups_balanced_sq_checked {P : Profile}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
                  key.hidingParams (77 / 256) DomainSep.saltLen l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq_checked
    hk hs hfriP hlb hcap hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
        key.hidingParams (77 / 256) DomainSep.saltLen l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fast_sq_checked` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_fast_sq_checked {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (79 / 256) DomainSep.saltLen
                  l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fast_sq_checked
    hk hs hfriP hlb hcap hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (79 / 256) DomainSep.saltLen
        l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq_checked` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_lookups_fast_sq_checked {P : Profile}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
                  key.hidingParams (79 / 256) DomainSep.saltLen l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq_checked
    hk hs hfriP hlb hcap hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
        key.hidingParams (79 / 256) DomainSep.saltLen l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_balanced_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_balanced_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (77 / 256) DomainSep.saltLen
                  l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_balanced_sq
    hk hs hfriP hlb hcap hfixed hheightOk hNp hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (77 / 256) DomainSep.saltLen
        l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_lookups_balanced_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
                  key.hidingParams (77 / 256) DomainSep.saltLen l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
        key.hidingParams (77 / 256) DomainSep.saltLen l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fast_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_fast_sq {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (79 / 256) DomainSep.saltLen
                  l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fast_sq
    hk hs hfriP hlb hcap hfixed hheightOk hNp hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (79 / 256) DomainSep.saltLen
        l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_lookups_fast_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
                  key.hidingParams (79 / 256) DomainSep.saltLen l' f (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
        (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
        SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
        key.hidingParams (79 / 256) DomainSep.saltLen l' f a) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_fieldLift_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftZk starkModel sys P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsFieldLiftZk starkModel sys P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_int_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntZk starkModel sys P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsIntZk starkModel sys P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_field_base_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftBaseZk starkModel sys P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsFieldLiftBaseZk starkModel sys P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_int_base_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntBaseZk starkModel sys P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsIntBaseZk starkModel sys P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_plain_field_base_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsFieldPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_plain_int_base_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsIntPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_field_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedZk starkModel sys T P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldLiftFixedZk starkModel sys T P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_int_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedZk starkModel sys T P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsIntFixedZk starkModel sys T P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_field_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_int_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
        Goldilocks.toZMod P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
        Goldilocks.toZMod P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

end Cryptix.CertiFRI.P3.VerifyCompactZkBytes

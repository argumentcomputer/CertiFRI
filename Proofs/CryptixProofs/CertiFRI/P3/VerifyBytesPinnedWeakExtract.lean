import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedWeak
import CryptixProofs.CertiFRI.P3.SetupKeyedExtractBase
import CryptixProofs.CertiFRI.P3.SetupKeyedSim

/-!
# Knowledge soundness of the pinned byte-level verifier without the quotient-domain bound

The knowledge-soundness theorems of the pinned byte-level verifier are proved for the shape check
`shapeOkWith qlog`, for every `qlog` (the theorems named `…With`); this file states their instances
for the verifier without the quotient-domain bound (`qlog = fun _ => 0`,
`Profile.verifyBytesPinnedWeak`, `P3/VerifyBytesPinnedWeak.lean`), with the same bounds and
conclusions as the shipped theorems.

## Main results

* `verifyBytesPinnedWeak_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`
* `verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`
* `verifyBytesPinnedWeak_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base`
* `verifyBytesPinnedWeak_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tight`
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire
  GoldilocksExt3
open VerifyBytesPinnedKeyed VerifyBytesPinnedExtractBase VerifyBytesPinnedExtractSim SetupKeyed
  TranscriptSim TightBound Polynomial

/-- **`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base` without the
quotient-domain bound**: the statement of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`, with the same
bound, for the pinned byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every shard
(`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_knowledgeField_v6_569_keyed_checked_unique_plain_field_base
  {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_baseWith (qlog := fun _ => 0)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀)

/-- **`verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight` without
the quotient-domain bound**: the statement of
`verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`, with the same
bound, for the pinned byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every shard
(`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
  {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q :=
  verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tightWith (qlog := fun _ => 0)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀)

/-- **`verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base` without the
quotient-domain bound**: the statement of
`verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base`, with the same
bound, for the pinned byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every shard
(`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base
  {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest)
    (sys' : System Goldilocks Digest) (T' : FixedTrace Goldilocks) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let NT' := fixedRootQueries starkModel sys' T'
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k₀ r.1.1.2)) (output r.1.2).1
                  (output r.1.2).2.1 (output r.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l r.1.1.2
                (pinnedBatchOf (output r.1.2).2.2))
            (byteExperiment verifyM
              (afterSetup (pairSetup (keygenRoot sys' T') (keygenRoot sys T))
                fun k => adv (encodeKey (keyWith k₀ k.2)))
              fun p => (p.1.2, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + (NT' + Q)) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + (NT' + Q)) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + (NT' + Q)) + (NT + N) : ℕ) : ℝ) *
                    (((NT + (NT' + Q)) + (NT + N) : ℕ) - 1) +
                  ((NT + (NT' + Q)) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + (NT' + Q)) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + (NT' + Q)) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_baseWith (qlog := fun _ => 0)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀) (sys' := sys') (T' := T')

/-- **`verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tight`
without the quotient-domain bound**: the statement of
`verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tight`, with the
same bound, for the pinned byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every
shard (`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tight {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest)
    (sys' : System Goldilocks Digest) (T' : FixedTrace Goldilocks) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let NT' := fixedRootQueries starkModel sys' T'
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q W : ℕ),
        (∀ k, (adv k).QueryBound Q) →
        (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          (afterSetup (pairSetup (keygenRoot sys' T') (keygenRoot sys T)) adv) [] ≤
          ((5 * ((NT' + NT) + Q) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * (((NT' + NT) * (P.bounds.shards + 1) + W + ((NT' + NT) + Q) * 9 + SQ + NT : ℕ) :
              ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost ((NT' + NT) * (P.bounds.shards + 1) + W + ((NT' + NT) + Q) * 9)
              ((NT' + NT) + Q) :=
  verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tightWith (qlog := fun _ => 0)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀) (sys' := sys') (T' := T')

end Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak

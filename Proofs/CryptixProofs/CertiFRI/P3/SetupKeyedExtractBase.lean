import CryptixProofs.CertiFRI.P3.SetupKeyedExtract
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBase

/-!
# Knowledge soundness of the binary pinned verifier with base-field tables, after a setup

The knowledge theorem of `P3/VerifyBytesPinnedExtractBase.lean` with balance in the field and
base-field tables (`ExtractedFieldPlainBaseValidBytes`), for every byte-level adversary that
determines the commitment of its key (`KeyedFamilyBound`), after an arbitrary setup, and for the
second of two generated keys. The bounds are those of `P3/SetupKeyedExtract.lean`: the keyed
bound with the adversary-side query count `N_T + Q` replaced by the query bound `M` of the
byte-level adversary, `N_T + (N_S + Q)` after a setup with at most `N_S` queries, and
`N_T + (N_T' + Q)` after the generation of the root of other fixed traces `T'`.

## Results

* `verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base`.
* `verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique_plain_field_base`.
* `verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base`.
* `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_keyedFamily`:
  the keyed theorem as the instance at `keyedAdversary`.
-/

namespace Cryptix.CertiFRI.P3.SetupKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedExtractBase

/-- `verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_baseWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
   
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d
            (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_uniqueWith (qlog := qlog) hw
    hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, h.mono (fun _ _ _ ⟨hacc, hnot⟩ => ⟨hacc, fun hv' => hnot (hacc.elim
    fun _ hG => (extractedFieldPlainBaseValidBytes_of_validWith (qlog := qlog)) hdec hsys hfixed hplainC hT hθ hG.2
      hv')⟩) fun _ => le_rfl⟩

/-- **Knowledge soundness with balance in the field and base-field tables of the binary pinned
byte-level verifier for every adversary that determines the commitment of its key**, under the
hypotheses of `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`:
the probability that `verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the
adversary's output while the family extracted from the final log does not satisfy
`ExtractedFieldPlainBaseValidBytes` is at most the keyed bound with `N_T + Q` replaced by the
adversary's query bound `M`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d
            (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_baseWith (qlog := Stark.quotientLog)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀) ..

/-- **Knowledge soundness with balance in the field and base-field tables of the binary pinned
byte-level verifier after an arbitrary setup.** Under the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`: for every setup
with at most `NS` queries and every adversary with at most `Q` queries on the setup's output and
the bytes of every key, in the experiment that runs the setup, generates the key from `T` by
oracle queries, runs the adversary and then the byte-level check, the probability that
`verifyBytesPinnedOf` accepts the generated key with the adversary's output, against an oracle
agreeing with the final log, while the family extracted from the final log does not satisfy
`ExtractedFieldPlainBaseValidBytes`, is at most the keyed bound at `NS + Q` adversary
queries. -/
theorem verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique_plain_field_base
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (S A : Type) (setup : OracleComp ByteAns S) (NS : ℕ), setup.QueryBound NS →
      ∀ (adv : S → ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ s vk, (adv s vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1.2)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l out.1.1.2
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (setupKeyedAdversary setup k₀ sys T adv)
              fun p => (p.1.2, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + (NS + Q)) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + (NS + Q)) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + (NS + Q)) + (NT + N) : ℕ) : ℝ) *
                    (((NT + (NS + Q)) + (NT + N) : ℕ) - 1) +
                  ((NT + (NS + Q)) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + (NS + Q)) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + (NS + Q)) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base hw hck hks
      hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun S A setup NS hS adv Q hadv output => h.setup k₀ hS adv hadv output⟩

/-- `verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_baseWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
   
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ r.1.1.2)) (output r.1.2).1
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
                  (((c * ((NT + (NT' + Q)) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT NT' SQ c
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_baseWith (qlog := qlog) hw hck hks
      hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.twoKey k₀ sys' T' adv hadv output⟩

/-- **Knowledge soundness with balance in the field and base-field tables of the binary pinned
byte-level verifier for the second of two generated keys.** Under the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base` for the template
`k₀`, the system `sys` and the fixed traces `T`: for every other system `sys'` with fixed traces
`T'` and every adversary with at most `Q` queries on the bytes of every key, in the experiment
that generates the root of `T'`, then the key from `T`, runs the adversary on the second key's
bytes and then the byte-level check on the second key, the probability that
`verifyBytesPinnedOf` accepts the second key with the adversary's output, against an oracle
agreeing with the final log, while the family extracted from the final log does not satisfy
`ExtractedFieldPlainBaseValidBytes`, is at most the keyed bound at `N_T' + Q` adversary queries,
`N_T' = fixedRootQueries starkModel sys' T'`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ r.1.1.2)) (output r.1.2).1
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
  verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_baseWith (qlog := Stark.quotientLog)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀) (sys' := sys') (T' := T') ..

theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base hw hck
      hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀) := by
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base hw hck hks
      hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

end Cryptix.CertiFRI.P3.SetupKeyed

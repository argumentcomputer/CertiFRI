import CryptixProofs.CertiFRI.P3.BitsDischarge
import CryptixProofs.CertiFRI.P3.VerifyCompactBytes
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractBaseTight

/-!
# Straight-line byte-level knowledge soundness of `Profile.verifyCompactBytes`

`Profile.verifyCompactBytes` decodes compact one-shard bytes and claims into the one-shard batch
`compactBatchOf key claimsBytes compactBytes` and delegates to `Profile.verifyBytes`. Generalizing
the event transfers `compact_keyed_transfer` and `compact_noFixed_transfer` of
`P3/VerifyCompactBytes.lean` to predicates over the final byte-level log `l`, the key digest `d`,
and the decoded batch `b` lifts every base-field one-shard knowledge soundness theorem of
`P3/VerifyBytesUnpinnedExtractBaseTight.lean` to `Profile.verifyCompactBytes`, together with its
124.1-bit corollary via `TightBound.tightBoundE_bits_124_1`.

## Main results

* `compact_keyed_extract_transfer`, `compact_noFixed_extract_transfer`: log- and batch-dependent
  event transfers from `Profile.verifyBytesOf` to `Profile.verifyCompactBytesOf`.
* `extractCompactBytesU`, `extractCompactBytesK`: straight-line byte-level extractors for compact
  one-shard proofs.
* For each preset `ep1Balanced`, `ep1UltraZk`, and `ep1Fast`:
  - `verifyCompactBytes_knowledge_<preset>_keyed_plain_field_base_{tight,bits_124_1}`
  - `verifyCompactBytes_knowledge_<preset>_keyed_plain_base_unique_{tight,bits_124_1}`
  - `verifyCompactBytes_knowledge_<preset>_keyed_plain_base_{tight,bits_124_1}`
  - `verifyCompactBytes_knowledge_<preset>_noFixed_plain_field_base_{tight,bits_124_1}`
  - `verifyCompactBytes_knowledge_<preset>_noFixed_plain_base_{tight,bits_124_1}`
-/

namespace Cryptix.CertiFRI.P3.VerifyCompactBytes

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  VerifyBytesUnpinnedMultiKeyed VerifyBytesUnpinnedExtract TranscriptSim TightBound

/-! ## Straight-line extractors and log-dependent transfers -/

/-- **Byte-level straight-line extractor for `Profile.verifyCompactBytes` with a generated key**:
applies `extractBytesUOf` to the one-shard batch `compactBatchOf` decoded from compact bytes. -/
noncomputable def extractCompactBytesU (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (claimsBytes compactBytes : ByteArray) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Polynomial Fp3Model :=
  extractBytesUOf k₀ sys θ l d (compactBatchOf (keyWith k₀ default) claimsBytes compactBytes)

/-- **Byte-level straight-line extractor for `Profile.verifyCompactBytes` with a fixed key**:
applies `extractBytesKOf` to the one-shard batch `compactBatchOf` decoded from compact bytes. -/
noncomputable def extractCompactBytesK (k : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (claimsBytes compactBytes : ByteArray) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Polynomial Fp3Model :=
  extractBytesKOf k sys θ l (compactBatchOf k claimsBytes compactBytes)

/-- **Log- and batch-dependent transfer for generated keys**: lifts any knowledge-soundness bound
for `Profile.verifyBytesOf` to `Profile.verifyCompactBytesOf` in the same experiment. -/
theorem compact_keyed_extract_transfer {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    {verifyM : Digest × Batch → OracleComp ByteAns Bool} {A : Type}
    {adv : ByteArray → OracleComp ByteAns A} (Bad : Log ByteAns → Digest → Batch → Prop)
    {ε : ℝ}
    (h : ∀ output : A → ByteArray × ByteArray × ByteArray,
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
              (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
          Bad l out.1.1 (batchOf (output out.1.2).2.2))
        (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
          fun p => (p.1, batchOf (output p.2).2.2)) [] ≤ ε)
    (output : A → ByteArray × ByteArray) :
    prob (fun out l =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
            (output out.1.2).2 = true) ∧
        Bad l out.1.1
          (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
      (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
        fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2)) [] ≤
      ε := by
  have hb := h (batchOutput (keyWith k₀ default) output)
  simp only [batchOf_batchOutput] at hb
  refine (prob_mono (fun out l hE => ?_) _ _).trans hb
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  exact ⟨⟨G, hG, verifyBytesOf_batchOutput (decodeKey_keyWith hw hck out.1.1)
    (compactToBatchBytes_keyWith k₀ out.1.1) output out.1.2 hacc⟩, hbad⟩

/-- **Log- and batch-dependent transfer for a fixed key without fixed traces**. -/
theorem compact_noFixed_extract_transfer {P : Profile} {k : Key}
    (hk : decodeKey (encodeKey k) = some k)
    {verifyM : Batch → OracleComp ByteAns Bool} {A : Type}
    {adv : ByteArray → OracleComp ByteAns A} (Bad : Log ByteAns → Batch → Prop)
    {ε : ℝ}
    (h : ∀ output : A → ByteArray × ByteArray × ByteArray,
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
              (output out.1).2.2 = true) ∧
          Bad l (batchOf (output out.1).2.2))
        (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤ ε)
    (output : A → ByteArray × ByteArray) :
    prob (fun out l =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
        Bad l (compactBatchOf k (output out.1).1 (output out.1).2))
      (byteExperiment verifyM (adv (encodeKey k))
        fun a => compactBatchOf k (output a).1 (output a).2) [] ≤ ε := by
  have hb := h (batchOutput k output)
  simp only [batchOf_batchOutput] at hb
  refine (prob_mono (fun out l hE => ?_) _ _).trans hb
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  exact ⟨⟨G, hG, verifyBytesOf_batchOutput hk rfl output out.1 hacc⟩, hbad⟩

private theorem compact_tightE_bits_124_1_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hks : (keyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOk sys T = true) (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 (fixedRootQueries starkModel sys T)
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ (124.1 : ℝ) := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
    (numQueries_lt_of_keyWith_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds (fixedRootQueries starkModel sys T) hS
  exact tightBoundE_bits_124_1 1 _ _ _ Q W (by decide) hN hSQ

private theorem compact_tightE_bits_124_1_noFixed {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      ((Q + ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards + W : ℕ) : ℝ) /
        2 ^ (124.1 : ℝ) := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (Nat.zero_le _) hS
    (numQueries_lt_of_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds 0 hS
  have h := tightBoundE_bits_124_1 1 0 _ _ Q W (by decide) hN hSQ
  simpa only [Nat.zero_add] using h

/-! ## `compact400KBBalanced` -/

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.compact400KBBalanced` for
generated keys, over the base field, with field balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_keyed_extract_transfer (Key.wireOk_spec hw) hck
      (fun l d b => ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l d b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `compact400KBBalanced`
(generated keys, field balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.compact400KBBalanced` for
generated keys, over the base field, with integer balance and stage-1 uniqueness, tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_keyed_extract_transfer (Key.wireOk_spec hw) hck
      (fun l d b => ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l d b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `compact400KBBalanced`
(generated keys, integer balance, stage-1 uniqueness, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.compact400KBBalanced` for
generated keys, over the base field, with integer balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
                PlainWitness starkModel sys T (oneShardBounds sys P.bounds)
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (77 / 256) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) ∧
                  StageOneTables starkModel sys T Goldilocks.toZMod
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (77 / 256) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) t)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `compact400KBBalanced`
(generated keys, integer balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
                PlainWitness starkModel sys T (oneShardBounds sys P.bounds)
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (77 / 256) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) ∧
                  StageOneTables starkModel sys T Goldilocks.toZMod
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (77 / 256) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) t)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.compact400KBBalanced` for
keys without fixed traces, over the base field, with field balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_noFixed_extract_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun l b => ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `compact400KBBalanced`
(no fixed traces, field balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.compact400KBBalanced` for
keys without fixed traces, over the base field, with integer balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_noFixed_extract_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun l b => ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `compact400KBBalanced`
(no fixed traces, integer balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-! ## `ultraCompact400KBZk` (non-hiding) -/

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.ultraCompact400KBZk` for
generated keys, over the base field, with field balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_keyed_extract_transfer (Key.wireOk_spec hw) hck
      (fun l d b => ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l d b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `ultraCompact400KBZk`
(generated keys, field balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.ultraCompact400KBZk` for
generated keys, over the base field, with integer balance and stage-1 uniqueness, tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_keyed_extract_transfer (Key.wireOk_spec hw) hck
      (fun l d b => ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l d b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `ultraCompact400KBZk`
(generated keys, integer balance, stage-1 uniqueness, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.ultraCompact400KBZk` for
generated keys, over the base field, with integer balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
                PlainWitness starkModel sys T (oneShardBounds sys P.bounds)
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (37 / 128) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) ∧
                  StageOneTables starkModel sys T Goldilocks.toZMod
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (37 / 128) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) t)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `ultraCompact400KBZk`
(generated keys, integer balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
                PlainWitness starkModel sys T (oneShardBounds sys P.bounds)
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (37 / 128) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) ∧
                  StageOneTables starkModel sys T Goldilocks.toZMod
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (37 / 128) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) t)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.ultraCompact400KBZk` for
keys without fixed traces, over the base field, with field balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_noFixed_extract_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun l b => ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `ultraCompact400KBZk`
(no fixed traces, field balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.ultraCompact400KBZk` for
keys without fixed traces, over the base field, with integer balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1UltraZk_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_noFixed_extract_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun l b => ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `ultraCompact400KBZk`
(no fixed traces, integer balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1UltraZk_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1UltraZk_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-! ## `compact400KBFast` -/

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.compact400KBFast` for
generated keys, over the base field, with field balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_keyed_extract_transfer (Key.wireOk_spec hw) hck
      (fun l d b => ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l d b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `compact400KBFast`
(generated keys, field balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.compact400KBFast` for
generated keys, over the base field, with integer balance and stage-1 uniqueness, tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_keyed_extract_transfer (Key.wireOk_spec hw) hck
      (fun l d b => ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l d b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `compact400KBFast`
(generated keys, integer balance, stage-1 uniqueness, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_unique_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_unique_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.compact400KBFast` for
generated keys, over the base field, with integer balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
                PlainWitness starkModel sys T (oneShardBounds sys P.bounds)
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (79 / 256) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) ∧
                  StageOneTables starkModel sys T Goldilocks.toZMod
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (79 / 256) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) t)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_unique_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `compact400KBFast`
(generated keys, integer balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ ∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
                PlainWitness starkModel sys T (oneShardBounds sys P.bounds)
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (79 / 256) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) ∧
                  StageOneTables starkModel sys T Goldilocks.toZMod
                    (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                      (output out.1.2).2).preamble
                    (fun h p => projTuple1 _
                      (extractCompactBytesU k₀ sys (79 / 256) l out.1.1
                        (output out.1.2).1 (output out.1.2).2 h p)) t)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_tight hw hck hks hT hshards1
      hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.compact400KBFast` for
keys without fixed traces, over the base field, with field balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1Fast_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_noFixed_extract_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun l b => ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `compact400KBFast`
(no fixed traces, field balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Fast_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyCompactBytes` at `FriParams.compact400KBFast` for
keys without fixed traces, over the base field, with integer balance, at the tight bound.** -/
theorem verifyCompactBytes_knowledge_ep1Fast_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    compact_noFixed_extract_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun l b => ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l b)
      (hbound A adv Q W hadv hload) output⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyCompactBytes` at `compact400KBFast`
(no fixed traces, integer balance, base-field tables).** -/
theorem verifyCompactBytes_knowledge_ep1Fast_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactBatchOf k (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactBytes_knowledge_ep1Fast_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hbound A adv Q W hadv hload output)
      (compact_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

end Cryptix.CertiFRI.P3.VerifyCompactBytes

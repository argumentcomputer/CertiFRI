import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractBase
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractPlainTight

/-!
# Byte-level one-shard extraction over the base field at the tight bound

The knowledge theorems of `P3/VerifyBytesUnpinnedExtractBase.lean`, with their hypotheses and
events, for every adversary with at most `Q` queries and every `W` bounding its transcript load
on every key (`QueryCost (transcriptLoad .v6Batch 2) W`), at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W` (`P3/UnpinnedTightBound.lean`),
with `N_T = 0` for keys without fixed traces.

Each is the monotonicity of probability along an event implication. For an extractor the event
is "accepted, and the extraction is not valid"; on an accepted batch of one shard, validity of the
plain or integer statement implies validity over the base field
(`extractedFieldPlainBaseValidBytesU_of_accepts`, `extractedPlainBaseValidBytesU_of_accepts`,
`extractedFieldPlainBaseValidBytesK_of_accepts`), so the event over the base field is contained
in the event of the corresponding knowledge theorem at the tight bound
(`P3/VerifyBytesUnpinnedExtractTight.lean`, `P3/VerifyBytesUnpinnedExtractPlainTight.lean`).

For keys without fixed traces with integer balance, the field statement of one shard gives the
integer statement on an accepted batch (`extractedPlainBaseValidBytesK_of_accepts`): the batch
check bounds the preamble (`preOk_of_batchCheckOfU`), the statement checks of the profile give
`statementOk` for its claims and messages, and under the integer balance check of the key for one
shard a field witness is a witness of the statement (`statementWitness_of_fieldWitness`); its
plain form then has base-field tables as for the other forms.

## Main results

* `preOk_of_batchCheckOfU`: a batch accepted by the batch check, for either folding arity, has a
  preamble within the bounds of the profile.
* `ExtractedPlainBaseValidBytesK`, `ExtractedPlainBaseValidBytesK.holds`,
  `extractedPlainBaseValidBytesK_of_accepts`: the integer form over the base field for a fixed key.
* `verifyBytes_oneShard_knowledge_{v6_569,ep1Balanced,ep1UltraZk,ep1Fast}_keyed_plain_field_base_tight`,
  `…_keyed_plain_base_unique_tight`, `…_keyed_plain_base_tight`: keys generated from fixed traces.
* `verifyBytes_oneShard_knowledge_{v6_569,ep1Balanced,ep1UltraZk,ep1Fast}_noFixed_plain_field_base_tight`,
  `…_noFixed_plain_base_tight`: keys without fixed traces.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
  Cryptix.CertiFRI.Fri
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedMultiKeyed TranscriptSim TightBound
open Polynomial

/-! ## The preamble of an accepted batch -/

section Preamble

/-- A header of a batch accepted by the binary verifier is within the bounds when its claims are:
it agrees with a proof that passes the shape check. -/
theorem headerOk_of_verifyBatchTensorU {σ : Type} {inputMmcs : Mmcs Goldilocks Digest}
    {friMmcs : Mmcs GoldilocksExt3 Digest}
    {chal : Challenger σ Goldilocks GoldilocksExt3 Digest} {init : σ}
    {sys : System Goldilocks Digest} {B : Bounds}
    {b : BatchProof Goldilocks GoldilocksExt3 Digest inputMmcs.MultiProof friMmcs.MultiProof}
    (hacc : verifyBatchTensor inputMmcs friMmcs chal init sys b = true) {i : ℕ}
    {hdr : ShardHeader Goldilocks Digest} (hh : b.preamble.headers[i]? = some hdr)
    (hc : hdr.claims.size ≤ B.claims) (hcl : ∀ c ∈ hdr.claims, c.size ≤ B.len) :
    HeaderOk sys B hdr := by
  simp only [verifyBatchTensor, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc
  obtain ⟨⟨-, hszb⟩, ⟨-, hall⟩, -⟩ := hacc
  have hsz : b.preamble.headers.size = b.proofs.size := beq_iff_eq.mp hszb
  have hi : i < b.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
  have h := hall ((hdr, b.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
  simp only [shardOkTensor, checkAfterChallengesTensor, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -⟩ := h
  exact headerOk_of_shardOkS sys B hshape hactive hlogs hc hcl

/-- The variable-arity form of `headerOk_of_verifyBatchTensorU`. -/
theorem headerOk_of_verifyBatchTensorMultiArityU {σ : Type}
    {inputMmcs : Mmcs Goldilocks Digest} {friMmcs : Mmcs GoldilocksExt3 Digest}
    {chal : Challenger σ Goldilocks GoldilocksExt3 Digest} {init : σ}
    {sys : System Goldilocks Digest} {B : Bounds}
    {b : BatchProof Goldilocks GoldilocksExt3 Digest inputMmcs.MultiProof friMmcs.MultiProof}
    (hacc : verifyBatchTensorMultiArity inputMmcs friMmcs chal init sys b = true) {i : ℕ}
    {hdr : ShardHeader Goldilocks Digest} (hh : b.preamble.headers[i]? = some hdr)
    (hc : hdr.claims.size ≤ B.claims) (hcl : ∀ c ∈ hdr.claims, c.size ≤ B.len) :
    HeaderOk sys B hdr := by
  simp only [verifyBatchTensorMultiArity, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    ne_eq] at hacc
  obtain ⟨⟨-, hszb⟩, ⟨-, hall⟩, -⟩ := hacc
  have hsz : b.preamble.headers.size = b.proofs.size := beq_iff_eq.mp hszb
  have hi : i < b.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
  have h := hall ((hdr, b.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
  simp only [shardOkTensorMultiArity, checkAfterChallengesTensorMultiArity, Bool.and_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -⟩ := h
  exact headerOk_of_shardOkS sys B hshape hactive hlogs hc hcl

/-- **A batch accepted by the batch check has a preamble within the bounds of the profile**, for
either folding arity: the coverage check bounds the shards, claims and messages, and the shape
check of every shard the activation bits and the trace heights. -/
theorem preOk_of_batchCheckOfU {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {b : Batch} (hchk : P.batchCheckOf key sys G b = true) :
    PreOk sys P.bounds.toBounds b.preamble := by
  have hcov := Profile.batchCovered_of_batchCheckOf hchk
  refine ⟨hcov.shards, fun hdr hmem => ?_, hcov.messages, hcov.message_len⟩
  obtain ⟨i, hh⟩ := Array.mem_iff_getElem?.mp hmem
  have hc := hcov.claims hdr hmem
  cases hm : P.multiArity
  · simp only [Profile.batchCheckOf, hm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      verifyBatchOf] at hchk
    exact headerOk_of_verifyBatchTensorU hchk.2 hh hc.1 hc.2
  · simp only [Profile.batchCheckOf, hm, ↓reduceIte, Bool.and_eq_true,
      verifyBatchMultiArityOf] at hchk
    exact headerOk_of_verifyBatchTensorMultiArityU hchk.2 hh hc.1 hc.2

end Preamble

/-! ## Integer balance over the base field for a fixed key -/

section NoFixedInt

/-- **The byte-level extraction for a fixed key is an execution over the base field, with integer
lookup balance**: as `ExtractedFieldPlainBaseValidBytesK`, with `PlainWitness` (the body of
`OneShardStatementHoldsPlainBase`) in place of `FieldWitnessPlain`. -/
def ExtractedPlainBaseValidBytesK (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (b : Batch) : Prop :=
  (∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
    PlainWitness starkModel sys T (oneShardBounds sys B) b.preamble
        (fun h p => projTuple1 _ (extractBytesKOf key sys θ l b h p)) ∧
      StageOneTables starkModel sys T Goldilocks.toZMod b.preamble
        (fun h p => projTuple1 _ (extractBytesKOf key sys θ l b h p)) t) ∧
    ExtractedStageOneUniqueBytesK key sys θ l b

/-- The plain statement of one shard with base-field tables holds when the extraction for a fixed
key is valid over the base field with integer balance. -/
theorem ExtractedPlainBaseValidBytesK.holds {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {θ : ℝ} {l : Log ByteAns} {b : Batch}
    (h : ExtractedPlainBaseValidBytesK key sys T B θ l b) :
    OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod B b.preamble :=
  let ⟨⟨t, hw, ht⟩, _⟩ := h
  ⟨_, t, hw, ht⟩

/-- **On an accepted batch, the field validity of the extraction for a fixed key gives its
validity over the base field with integer balance**, for either folding arity: when
`verifyBytesOf` accepts the bytes of `key` for a profile of one shard that checks the statement,
the key passes the integer balance check of one shard, the constraints are plain, the fixed
traces pass `fixedTraceOk`, and `1 < θ · 2 ^ logBlowup` at the profile's blowup. -/
theorem extractedPlainBaseValidBytesK_of_accepts {P : Profile} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {θ : ℝ} {l : Log ByteAns} {G : DomainSep.KeyedInput → Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray} {key : Key}
    (hdec : decodeKey (encodeKey key) = some key) (hks : key.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hacc : P.verifyBytesOf G (encodeKey key) claimsBytes messagesBytes proofBytes = true)
    (hv : ExtractedFieldValidBytesK key sys T P.bounds θ l (batchOf proofBytes)) :
    ExtractedPlainBaseValidBytesK key sys T P.bounds θ l (batchOf proofBytes) := by
  obtain ⟨hdr, proof, hh, hp, hball, -, -⟩ := hv.2
  obtain ⟨hf, hhdr, htwo, hheights⟩ := oneShard_of_verifyBytesOf hdec hks hshards1 hacc hh
  have hθ' : 1 < θ * 2 ^ sys.fri.logBlowup := by rw [hf]; exact hθ
  have hbase := tuplesBase_extractBytesKOf hhdr hp hball htwo hθ'
  obtain ⟨-, key', sys', expected, msgs, b, hk', hs', -, -, -, hb, -, hchk, hcl, hml, hadmit⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  have hpre : PreOk sys P.bounds.toBounds (batchOf proofBytes).preamble := by
    rw [hbo]; exact preOk_of_batchCheckOfU hchk
  have hst : Model.statementOk sys (Model.preambleClaims (batchOf proofBytes).preamble)
      (batchOf proofBytes).preamble.messages = true := by
    have h := Profile.statementAdmitted_spec hadmit hstmt
    rw [← hcl, ← hml, batchClaims_eq] at h
    rw [hbo]; exact h
  obtain ⟨hdeg, hfix, hcons, -, hbal⟩ := hv.1
  have := fp3Model_charP
  have hint : IntWitness starkModel sys T (oneShardBounds sys P.bounds)
      (batchOf proofBytes).preamble (extractBytesKOf key sys θ l (batchOf proofBytes)) :=
    statementWitness_of_fieldWitness hpre hhdr ⟨hdeg, hfix, hcons, hbal⟩ hkey hst
  have hpw := hint.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hpw.2.1 hpw.2.2.1
    (twoAdic_pairs_of_logMaxHeight hhdr htwo)
  exact ⟨⟨t, hpw, ht⟩, hv.2⟩

end NoFixedInt

/-! ## Knowledge soundness over the base field at the tight bound -/

/-- **Knowledge soundness of the one-shard byte-level verifier at the binary preset (`logBlowup 2`) for keys
generated from fixed traces, over the base field, with lookup balance in the field, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base` (the extraction at
agreement `θ = 569 / 1024` is not an execution over Goldilocks, `ExtractedFieldPlainBaseValidBytesU`),
for an adversary with at most `Q` queries and transcript load at most `W` on every key, at the
bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W` of `verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight`, along
`extractedFieldPlainBaseValidBytesU_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight hw hck hks hT
    hshards1 hma hbl hqn hqpow hcpow hadm hnum hplainC s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at the binary preset (`logBlowup 2`) for keys
generated from fixed traces, over the base field, with integer lookup balance, with the stage-1
tuple determined by the byte-level log and the openings, at the tight bound.** The hypotheses and
the event of `verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique` (the extraction at agreement `θ = 569 / 1024` fails
`ExtractedPlainBaseValidBytesU`), for an adversary with at most `Q` queries and transcript load at
most `W` on every key, at the bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W` of `verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight`, along
`extractedPlainBaseValidBytesU_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight hw hck hks hT
    hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hplainC hT hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at the binary preset (`logBlowup 2`) for keys
generated from fixed traces, over the base field, with integer lookup balance, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base` (the stage-1 projections of
`extractBytesU` at agreement `θ = 569 / 1024` are not read off base-field tables satisfying
`PlainWitness`), at the bound of `verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique_tight`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
                PlainWitness starkModel sys T (oneShardBounds sys P.bounds)
                    (batchOf (output out.1.2).2.2).preamble
                    (fun h p => projTuple1 _
                      (extractBytesU k₀ sys (569 / 1024) l out.1.1 (output out.1.2).2.2 h p)) ∧
                  StageOneTables starkModel sys T Goldilocks.toZMod
                    (batchOf (output out.1.2).2.2).preamble
                    (fun h p => projTuple1 _
                      (extractBytesU k₀ sys (569 / 1024) l out.1.1 (output out.1.2).2.2 h p)) t)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique_tight hw hck hks hT
    hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at the binary preset (`logBlowup 2`) for keys
without fixed traces, over the base field, with lookup balance in the field, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base` (the extraction at
agreement `θ = 569 / 1024` fails `ExtractedFieldPlainBaseValidBytesK` for the empty fixed traces), for
an adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W` of `verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight`, along
`extractedFieldPlainBaseValidBytesK_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base_tight
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight hw hck hks
    hnf hshards1 hma hbl hqn hqpow hcpow hadm hnum hplainC s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at the binary preset (`logBlowup 2`) for keys
without fixed traces, over the base field, with integer lookup balance, at the tight bound.** The
hypotheses of `verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight`, the integer balance check of the key for one shard, the
statement checks of the profile and `Admissible.constraintsPlainOk`. The event: `verifyBytesOf`
accepts the key `k` with the adversary's output, against an oracle agreeing with the final log,
while the extraction at agreement `θ = 569 / 1024` is not an execution over Goldilocks with integer
balance (`ExtractedPlainBaseValidBytesK` for the empty fixed traces: `PlainWitness` and base-field
tables, the body of `OneShardStatementHoldsPlainBase`), or its stage-1 tuple is not determined by
the byte-level log and the openings. The bound is `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`, that of `verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight`,
along `extractedPlainBaseValidBytesK_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_base_tight
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight hw hck hks
    hnf hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hkey hstmt hplainC hT hG.2
        hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with lookup balance in the field, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base` (the extraction at
agreement `θ = 77 / 256` is not an execution over Goldilocks, `ExtractedFieldPlainBaseValidBytesU`),
for an adversary with at most `Q` queries and transcript load at most `W` on every key, at the
bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W` of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight`, along
`extractedFieldPlainBaseValidBytesU_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight hw hck hks hT
    hshards1 hfri hadm hnum hplainC s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance, with the stage-1
tuple determined by the byte-level log and the openings, at the tight bound.** The hypotheses and
the event of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique` (the extraction at agreement `θ = 77 / 256` fails
`ExtractedPlainBaseValidBytesU`), for an adversary with at most `Q` queries and transcript load at
most `W` on every key, at the bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W` of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight`, along
`extractedPlainBaseValidBytesU_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight hw hck hks hT
    hshards1 hfri hadm hnum hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hplainC hT hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base` (the stage-1 projections of
`extractBytesU` at agreement `θ = 77 / 256` are not read off base-field tables satisfying
`PlainWitness`), at the bound of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_tight`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
                PlainWitness starkModel sys T (oneShardBounds sys P.bounds)
                    (batchOf (output out.1.2).2.2).preamble
                    (fun h p => projTuple1 _
                      (extractBytesU k₀ sys (77 / 256) l out.1.1 (output out.1.2).2.2 h p)) ∧
                  StageOneTables starkModel sys T Goldilocks.toZMod
                    (batchOf (output out.1.2).2.2).preamble
                    (fun h p => projTuple1 _
                      (extractBytesU k₀ sys (77 / 256) l out.1.1 (output out.1.2).2.2 h p)) t)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_tight hw hck hks hT
    hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` (`logBlowup 4`) for keys
without fixed traces, over the base field, with lookup balance in the field, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base` (the extraction at
agreement `θ = 77 / 256` fails `ExtractedFieldPlainBaseValidBytesK` for the empty fixed traces), for
an adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W` of `verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight`, along
`extractedFieldPlainBaseValidBytesK_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base_tight
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight hw hck hks
    hnf hshards1 hfri hadm hnum hplainC s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` (`logBlowup 4`) for keys
without fixed traces, over the base field, with integer lookup balance, at the tight bound.** The
hypotheses of `verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight`, the integer balance check of the key for one shard, the
statement checks of the profile and `Admissible.constraintsPlainOk`. The event: `verifyBytesOf`
accepts the key `k` with the adversary's output, against an oracle agreeing with the final log,
while the extraction at agreement `θ = 77 / 256` is not an execution over Goldilocks with integer
balance (`ExtractedPlainBaseValidBytesK` for the empty fixed traces: `PlainWitness` and base-field
tables, the body of `OneShardStatementHoldsPlainBase`), or its stage-1 tuple is not determined by
the byte-level log and the openings. The bound is `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`, that of `verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight`,
along `extractedPlainBaseValidBytesK_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_base_tight
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight hw hck hks
    hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hkey hstmt hplainC hT hG.2
        hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with lookup balance in the field, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base` (the extraction at
agreement `θ = 37 / 128` is not an execution over Goldilocks, `ExtractedFieldPlainBaseValidBytesU`),
for an adversary with at most `Q` queries and transcript load at most `W` on every key, at the
bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W` of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight`, along
`extractedFieldPlainBaseValidBytesU_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight hw hck hks hT
    hshards1 hfri hadm hnum hplainC s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance, with the stage-1
tuple determined by the byte-level log and the openings, at the tight bound.** The hypotheses and
the event of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique` (the extraction at agreement `θ = 37 / 128` fails
`ExtractedPlainBaseValidBytesU`), for an adversary with at most `Q` queries and transcript load at
most `W` on every key, at the bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W` of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight`, along
`extractedPlainBaseValidBytesU_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight hw hck hks hT
    hshards1 hfri hadm hnum hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hplainC hT hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base` (the stage-1 projections of
`extractBytesU` at agreement `θ = 37 / 128` are not read off base-field tables satisfying
`PlainWitness`), at the bound of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique_tight`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
                PlainWitness starkModel sys T (oneShardBounds sys P.bounds)
                    (batchOf (output out.1.2).2.2).preamble
                    (fun h p => projTuple1 _
                      (extractBytesU k₀ sys (37 / 128) l out.1.1 (output out.1.2).2.2 h p)) ∧
                  StageOneTables starkModel sys T Goldilocks.toZMod
                    (batchOf (output out.1.2).2.2).preamble
                    (fun h p => projTuple1 _
                      (extractBytesU k₀ sys (37 / 128) l out.1.1 (output out.1.2).2.2 h p)) t)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique_tight hw hck hks hT
    hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` (`logBlowup 4`) for keys
without fixed traces, over the base field, with lookup balance in the field, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base` (the extraction at
agreement `θ = 37 / 128` fails `ExtractedFieldPlainBaseValidBytesK` for the empty fixed traces), for
an adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W` of `verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight`, along
`extractedFieldPlainBaseValidBytesK_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base_tight
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight hw hck hks
    hnf hshards1 hfri hadm hnum hplainC s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` (`logBlowup 4`) for keys
without fixed traces, over the base field, with integer lookup balance, at the tight bound.** The
hypotheses of `verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight`, the integer balance check of the key for one shard, the
statement checks of the profile and `Admissible.constraintsPlainOk`. The event: `verifyBytesOf`
accepts the key `k` with the adversary's output, against an oracle agreeing with the final log,
while the extraction at agreement `θ = 37 / 128` is not an execution over Goldilocks with integer
balance (`ExtractedPlainBaseValidBytesK` for the empty fixed traces: `PlainWitness` and base-field
tables, the body of `OneShardStatementHoldsPlainBase`), or its stage-1 tuple is not determined by
the byte-level log and the openings. The bound is `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`, that of `verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight`,
along `extractedPlainBaseValidBytesK_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_base_tight
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight hw hck hks
    hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hkey hstmt hplainC hT hG.2
        hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with lookup balance in the field, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base` (the extraction at
agreement `θ = 79 / 256` is not an execution over Goldilocks, `ExtractedFieldPlainBaseValidBytesU`),
for an adversary with at most `Q` queries and transcript load at most `W` on every key, at the
bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W` of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight`, along
`extractedFieldPlainBaseValidBytesU_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight hw hck hks hT
    hshards1 hfri hadm hnum hplainC s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance, with the stage-1
tuple determined by the byte-level log and the openings, at the tight bound.** The hypotheses and
the event of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique` (the extraction at agreement `θ = 79 / 256` fails
`ExtractedPlainBaseValidBytesU`), for an adversary with at most `Q` queries and transcript load at
most `W` on every key, at the bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W` of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight`, along
`extractedPlainBaseValidBytesU_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight hw hck hks hT
    hshards1 hfri hadm hnum hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hplainC hT hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base` (the stage-1 projections of
`extractBytesU` at agreement `θ = 79 / 256` are not read off base-field tables satisfying
`PlainWitness`), at the bound of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique_tight`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
                PlainWitness starkModel sys T (oneShardBounds sys P.bounds)
                    (batchOf (output out.1.2).2.2).preamble
                    (fun h p => projTuple1 _
                      (extractBytesU k₀ sys (79 / 256) l out.1.1 (output out.1.2).2.2 h p)) ∧
                  StageOneTables starkModel sys T Goldilocks.toZMod
                    (batchOf (output out.1.2).2.2).preamble
                    (fun h p => projTuple1 _
                      (extractBytesU k₀ sys (79 / 256) l out.1.1 (output out.1.2).2.2 h p)) t)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique_tight hw hck hks hT
    hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` (`logBlowup 4`) for keys
without fixed traces, over the base field, with lookup balance in the field, at the tight
bound.** The hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_base` (the extraction at
agreement `θ = 79 / 256` fails `ExtractedFieldPlainBaseValidBytesK` for the empty fixed traces), for
an adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W` of `verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight`, along
`extractedFieldPlainBaseValidBytesK_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_base_tight
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight hw hck hks
    hnf hshards1 hfri hadm hnum hplainC s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` (`logBlowup 4`) for keys
without fixed traces, over the base field, with integer lookup balance, at the tight bound.** The
hypotheses of `verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight`, the integer balance check of the key for one shard, the
statement checks of the profile and `Admissible.constraintsPlainOk`. The event: `verifyBytesOf`
accepts the key `k` with the adversary's output, against an oracle agreeing with the final log,
while the extraction at agreement `θ = 79 / 256` is not an execution over Goldilocks with integer
balance (`ExtractedPlainBaseValidBytesK` for the empty fixed traces: `PlainWitness` and base-field
tables, the body of `OneShardStatementHoldsPlainBase`), or its stage-1 tuple is not determined by
the byte-level log and the openings. The bound is `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`, that of `verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight`,
along `extractedPlainBaseValidBytesK_of_accepts`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_base_tight
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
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
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight hw hck hks
    hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hkey hstmt hplainC hT hG.2
        hv)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

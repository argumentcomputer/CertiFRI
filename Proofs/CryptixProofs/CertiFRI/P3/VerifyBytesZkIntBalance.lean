import CryptixProofs.CertiFRI.Exec.Stark.StatementFieldZk
import CryptixProofs.CertiFRI.P3.VerifyBytesZkKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleSq

/-!
# Byte-level soundness of the one-shard hiding verifier with the sender bound and integer balance

The byte-level theorems of the one-shard hiding verifier at `ultraCompact400KBZk`
(`verifyBytesZk_oneShard_soundness_v6zk_field_sq`,
`verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq`,
`verifyBytesZkSingle_soundness_v6zk_lookups_sq`) conclude with balance of the lookup messages in
the field. An accepted batch has a preamble within the bounds of the profile
(`preOk_of_batchCheckZkOf`, `preOk_of_singleCheckZkOf`), so the statements carry the sender
bound as well (`OneShardStatementHoldsFieldZk.lift`): the theorems below have the same bounds and
hypotheses, with the events `¬ OneShardStatementHoldsFieldLiftZk` and
`¬ OneShardStatementHoldsFieldLiftFixedZk`.

With the key check of integer balance `oneShardBalanceKeyOk Goldilocks.order P.bounds sys`
(computed from the key) and a profile that checks the statement (`P.statementChecks`), the
accepted statement passes `statementOk`, and the conclusion is integer balance message by message
(`OneShardStatementHoldsIntZk`, `OneShardStatementHoldsIntFixedZk`), with the same bounds.

## Main results

* `verifyBytesZk_oneShard_soundness_v6zk_fieldLift_sq`,
  `verifyBytesZk_oneShard_soundness_v6zk_int_sq`: keys without fixed traces.
* `verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_sq`,
  `verifyBytesZk_oneShard_soundness_v6zk_keyed_int_sq`: keys generated from fixed traces.
* `verifyBytesZkSingle_soundness_v6zk_fieldLift_sq`, `verifyBytesZkSingle_soundness_v6zk_int_sq`:
  single proofs.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-! ## Preambles of accepted batches -/

/-- The claims a hiding batch carries are the claims of its preamble. -/
theorem batchClaimsZk_eq (b : ZkBatch) : batchClaimsZk b = Model.preambleClaims b.preamble := by
  unfold batchClaimsZk Model.preambleClaims
  rw [Array.flatMap]
  apply Array.toList_inj.mp
  rw [← Array.foldl_toList]
  simp
  rfl

/-- **An accepted hiding batch of a variable-arity profile has a preamble within the bounds of
the profile**: the coverage check bounds the shards, claims and messages, and the shape check of
every shard the activation bits and the trace heights. -/
theorem preOk_of_batchCheckZkOf {P : Profile} {G : DomainSep.KeyedInput → Digest} {key : ZkKey}
    {sys : System Goldilocks Digest} {b : ZkBatch} (hma : P.multiArity = true)
    (h : P.batchCheckZkOf G key sys b = true) : PreOk sys P.bounds.toBounds b.preamble := by
  simp only [Profile.batchCheckZkOf, Profile.verifyBatchZkOf, hma, ↓reduceIte,
    Bool.and_eq_true] at h
  obtain ⟨hpre, hv⟩ := h
  have hpre' : (Admissible.batchCoveredOk P.bounds b &&
      ((!P.rejectInactivePreprocessed || Admissible.fixedActiveOk sys b.preamble)
        && P.powWitnessesCanonicalZk b)) = true := hpre
  have hcov : Admissible.batchCoveredOk P.bounds b = true := (Bool.and_eq_true_iff.mp hpre').1
  obtain ⟨hsh, hcl, hms, hml⟩ := Admissible.batchCoveredOk_spec hcov
  simp only [Stark.verifyBatchTensorMultiArityZk, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at hv
  obtain ⟨⟨-, hsz⟩, ⟨-, hall⟩, -⟩ := hv
  refine ⟨hsh, fun hdr hmem => ?_, hms, hml⟩
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hmem
  have hlt : i < b.proofs.size := by
    have := (Array.getElem?_eq_some_iff.mp hi).1
    exact lt_of_lt_of_eq this hsz
  have h := hall ((hdr, b.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hi, Array.getElem?_eq_getElem hlt⟩)
  simp only [Stark.shardOkTensorMultiArityZk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -⟩ := h
  exact headerOk_of_shapeOkZk sys key.hidingParams P.bounds.toBounds hshape hactive hlogs
    (hcl hdr hmem).1 (hcl hdr hmem).2

/-- **What acceptance by `Profile.verifyBytesZkOf P G` gives for the statement**: the decoded
batch passes the batch check, its preamble is within the bounds of a variable-arity profile, and
for a profile that checks the statement, its claims and messages pass `statementOk`. -/
theorem verifyBytesZkOf_preOk {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hma : P.multiArity = true)
    (h : P.verifyBytesZkOf G vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.batchCheckZkOf G key sys (zkBatchOf proofBytes) = true ∧
      PreOk sys P.bounds.toBounds (zkBatchOf proofBytes).preamble ∧
      (P.statementChecks = true →
        Model.statementOk sys (Model.preambleClaims (zkBatchOf proofBytes).preamble)
          (zkBatchOf proofBytes).preamble.messages = true) := by
  obtain ⟨-, -, key', sys', expected, msgs, b, hk', hs', -, -, -, hb, hchk, hcl, hml, hadmit⟩ :=
    Profile.verifyBytesZkOf_eq_true h
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have hbo : zkBatchOf proofBytes = b := by simp [zkBatchOf, hb]
  rw [hbo]
  refine ⟨hchk, preOk_of_batchCheckZkOf hma hchk, fun hstmt => ?_⟩
  have hst := Profile.statementAdmitted_spec hadmit hstmt
  rw [← hcl, ← hml, batchClaimsZk_eq] at hst
  exact hst

/-! ## Keys without fixed traces -/

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard,
with lookup balance in the field and the sender bound, charging the squeeze queries.** The
hypotheses of `verifyBytesZk_oneShard_soundness_v6zk_field_sq`; the event is that
`Profile.verifyBytesZkOf P G` accepts, against an oracle agreeing with the final log, while the
decoded preamble does not satisfy `OneShardStatementHoldsFieldLiftZk` at the bounds of the
profile. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_fieldLift_sq {P : Profile} {vkBytes : ByteArray}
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
              ¬ OneShardStatementHoldsFieldLiftZk starkModel sys P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_field_sq hk hs hfriP
    hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.lift (verifyBytesZkOf_preOk hk hs hma hacc).2.1)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard,
with integer lookup balance, charging the squeeze queries.** The hypotheses of
`verifyBytesZk_oneShard_soundness_v6zk_field_sq`, the key check of integer balance of one shard
in the characteristic of Goldilocks (`oneShardBalanceKeyOk`) and a profile that checks the
statement (`P.statementChecks`); the event is that `Profile.verifyBytesZkOf P G` accepts, against
an oracle agreeing with the final log, while the decoded preamble does not satisfy
`OneShardStatementHoldsIntZk` at the bounds of the profile. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_int_sq {P : Profile} {vkBytes : ByteArray}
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
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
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
              ¬ OneShardStatementHoldsIntZk starkModel sys P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have := fp3Model_charP
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_fieldLift_sq hk hs hfriP
    hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey ((verifyBytesZkOf_preOk hk hs hma hacc).2.2 hstmt))

end Cryptix.CertiFRI.P3.VerifyBytesZkSound

namespace Cryptix.CertiFRI.P3.VerifyBytesZkKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk VerifyBytesZkSound ByteLinkPinnedFixed

/-! ## Keys generated from fixed traces -/

/-- An accepted batch on the bytes of a key generated from `k₀` has a preamble within the bounds
of the template's system, and, for a profile that checks the statement, a statement passing
`statementOk` for the template's system. -/
theorem verifyBytesZkOf_keyed_preOk {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys) (hma : P.multiArity = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    PreOk sys P.bounds.toBounds (zkBatchOf proofBytes).preamble ∧
      (P.statementChecks = true →
        Model.statementOk sys (Model.preambleClaims (zkBatchOf proofBytes).preamble)
          (zkBatchOf proofBytes).preamble.messages = true) := by
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck
  have hsys := zkKeyWith_toSystem hks
  obtain ⟨-, hpre', hst⟩ := verifyBytesZkOf_preOk (hdec d) (hsys d) hma hacc
  exact ⟨⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
    (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
    (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩, hst⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard and
hiding keys generated from fixed traces, with lookup balance in the field and the sender bound,
charging the squeeze queries.** The hypotheses and the bound of
`verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq`; the event is that an accepted batch on
the generated key fails `OneShardStatementHoldsFieldLiftFixedZk` for `T` at the bounds of the
profile. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk) (hshards1 : P.bounds.shards = 1)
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
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedZk starkModel sys T P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq hw hrw hml
    hck hks hT hfix1 hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.lift (verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).1)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard and
hiding keys generated from fixed traces, with integer lookup balance, charging the squeeze
queries.** The hypotheses of `verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq`, the key
check of integer balance of one shard (`oneShardBalanceKeyOk`, on the system of the template) and
a profile that checks the statement; the event is that an accepted batch on the generated key
fails `OneShardStatementHoldsIntFixedZk` for `T` at the bounds of the profile. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_int_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk) (hshards1 : P.bounds.shards = 1)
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
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedZk starkModel sys T P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have := fp3Model_charP
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_sq hw hrw
    hml hck hks hT hfix1 hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey ((verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).2 hstmt))

end Cryptix.CertiFRI.P3.VerifyBytesZkKeyed

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-! ## Single proofs -/

/-- **An accepted hiding single proof of a variable-arity profile has a preamble within the
bounds of the profile.** -/
theorem preOk_of_singleCheckZkOf {P : Profile} {G : DomainSep.KeyedInput → Digest} {key : ZkKey}
    {sys : System Goldilocks Digest} {a : ZkSingleAttempt} (hma : P.multiArity = true)
    (h : P.singleCheckZkOf G key sys a.claims a.proof = true) :
    PreOk sys P.bounds.toBounds a.preamble := by
  simp only [Profile.singleCheckZkOf, Profile.verifySingleZkOf, hma, ↓reduceIte,
    Bool.and_eq_true] at h
  obtain ⟨hpre, hv⟩ := h
  have hpre' : (Admissible.preambleCoveredOk P.bounds (zkSinglePreamble a.proof a.claims) &&
      ((!P.rejectInactivePreprocessed ||
        Admissible.fixedActiveOk sys (zkSinglePreamble a.proof a.claims))
        && P.powWitnessCanonicalZk a.proof)) = true := hpre
  have hcov : Admissible.preambleCoveredOk P.bounds a.preamble = true :=
    (Bool.and_eq_true_iff.mp hpre').1
  obtain ⟨hsh, hcl, hms, hml⟩ := Admissible.preambleCoveredOk_spec hcov
  simp only [Stark.verifyTensorMultiArityZk, Bool.and_eq_true] at hv
  have hshape : shapeOkZk key.hidingParams sys a.proof = true := hv.1.1
  refine ⟨hsh, fun hdr hmem => ?_, hms, hml⟩
  have hdr_eq : hdr = singleHeaderZk a := by
    simpa [SAttemptPrunedZk.preamble, singleHeaderZk] using hmem
  subst hdr_eq
  exact headerOk_of_shapeOkZk sys key.hidingParams P.bounds.toBounds hshape rfl rfl
    (hcl _ hmem).1 (hcl _ hmem).2

/-- **A single proof that the ideal conclusion does not reject satisfies the statement of the
shard.** If for some log `l` and oracle `f` the single proof does not violate its constraints or
its lookup balance (`SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk`), then
`OneShardStatementHoldsFieldZk` holds for its preamble. -/
theorem oneShardStatementHoldsFieldZk_of_not_singleViolates {F EF D K S : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    [DecidableEq D] [DecidableEq F] [DecidableEq EF] {s₀ : D} {M : StarkModel F EF K}
    {sys : System F D} {prm : HidingParams} {θ : ℝ} {sw : ℕ} {fslots slots width : ℕ}
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x} {a : SAttemptPrunedZk F EF D S}
    (h : ¬ SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f a) :
    OneShardStatementHoldsFieldZk M sys a.preamble := by
  have hs : SingleShardSoundJZk M sys prm θ (tupleOkZk M sys prm θ)
      (M.baseRows (unsaltCom sw (spongeCommittedRow l))) a.preamble (singleHeaderZk a) a.proof
      (singleLookupZk M sys (spongeToFS s₀ f) a).1
      (singleLookupZk M sys (spongeToFS s₀ f) a).2 := by
    by_contra hns
    exact h ⟨trivial, hns⟩
  obtain ⟨V, ⟨hdeg, -⟩, hok, hbal⟩ := hs
  exact ⟨singleHeaderZk a, rfl, V,
    (viewOfProofZk M (singleHeaderZk a) a.proof (singleLookupZk M sys (spongeToFS s₀ f) a).1
      (singleLookupZk M sys (spongeToFS s₀ f) a).2).β,
    (viewOfProofZk M (singleHeaderZk a) a.proof (singleLookupZk M sys (spongeToFS s₀ f) a).1
      (singleLookupZk M sys (spongeToFS s₀ f) a).2).γ,
    M.ext.toModel (viewOfProofZk M (singleHeaderZk a) a.proof
      (singleLookupZk M sys (spongeToFS s₀ f) a).1
      (singleLookupZk M sys (spongeToFS s₀ f) a).2).acc0,
    (viewOfProofZk M (singleHeaderZk a) a.proof (singleLookupZk M sys (spongeToFS s₀ f) a).1
      (singleLookupZk M sys (spongeToFS s₀ f) a).2).accs.map M.ext.toModel,
    hdeg, fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz, hbal⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk`, with
lookup balance in the field and the sender bound, charging the squeeze queries.** The hypotheses
and the bound of `verifyBytesZkSingle_soundness_v6zk_lookups_sq`; the event is that
`Profile.verifyBytesZkSingleOf P G` accepts, against an oracle agreeing with the final log, while
the preamble of the decoded single proof does not satisfy `OneShardStatementHoldsFieldLiftZk` at
the bounds of the profile. -/
theorem verifyBytesZkSingle_soundness_v6zk_fieldLift_sq {P : Profile} {vkBytes : ByteArray}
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
              ¬ OneShardStatementHoldsFieldLiftZk starkModel sys P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_lookups_sq hk hs hfriP hlb
    hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun l' f => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  obtain ⟨-, hchk⟩ := verifyBytesZkSingleOf_singleCheck hk hs hacc
  by_contra hnv
  exact hbad ((oneShardStatementHoldsFieldZk_of_not_singleViolates hnv).lift
    (preOk_of_singleCheckZkOf hma hchk))

/-- The claims of the preamble of a single proof are its claims. -/
theorem preambleClaims_single (a : ZkSingleAttempt) :
    Model.preambleClaims a.preamble = a.claims := by
  apply Array.toList_inj.mp
  simp [Model.preambleClaims, SAttemptPrunedZk.preamble]

/-- **What acceptance by `Profile.verifyBytesZkSingleOf P G` gives for the statement**: for a
profile that checks the statement, the claims of the decoded single proof, with no batch message,
pass `statementOk`. -/
theorem verifyBytesZkSingleOf_statementOk {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes proofBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys)
    (h : P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes = true)
    (hstmt : P.statementChecks = true) :
    Model.statementOk sys (Model.preambleClaims (zkSingleOf claimsBytes proofBytes).preamble)
      (zkSingleOf claimsBytes proofBytes).preamble.messages = true := by
  obtain ⟨-, -, key', sys', claims, p, hk', hs', -, hc, hp, -, hadmit⟩ :=
    Profile.verifyBytesZkSingleOf_eq_true h
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have ho : zkSingleOf claimsBytes proofBytes = ⟨claims, p⟩ := by
    simp only [zkSingleOf, hc, hp]
  rw [ho, preambleClaims_single]
  exact Profile.statementAdmitted_spec hadmit hstmt

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk`, with
integer lookup balance, charging the squeeze queries.** The hypotheses of
`verifyBytesZkSingle_soundness_v6zk_lookups_sq`, the key check of integer balance of one shard
(`oneShardBalanceKeyOk`) and a profile that checks the statement; the event is that an accepted
single proof fails `OneShardStatementHoldsIntZk` at the bounds of the profile. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_int_sq {P : Profile} {vkBytes : ByteArray}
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
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntZk starkModel sys P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have := fp3Model_charP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_fieldLift_sq hk hs hfriP hlb
    hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey (verifyBytesZkSingleOf_statementOk hk hs hacc hstmt))

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractPlain
import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardBase
import CryptixProofs.CertiFRI.Exec.Stark.OneShardStatementBase

/-!
# Byte-level one-shard extraction over the base field

The byte-level extractions of `P3/VerifyBytesUnpinnedExtract.lean` (keys generated from fixed
traces, `extractBytesU`) and `P3/VerifyBytesUnpinnedExtractNoFixed.lean` (keys without fixed
traces, `extractBytesK`) select a member of the shard ball with quotients, a tuple of
polynomials over `Fp3Model`. The validity predicates of those files already state that the
selected tuple is in the shard ball under base-field rows (`ExtractedStageOneUniqueBytesU`,
`ExtractedStageOneUniqueBytesK`). On an accepted batch of one shard this makes the extraction an
execution over Goldilocks:

* the batch has exactly one header, and the shape check of the opening protocol of its shard
  bounds the top height of the shard by the two-adicity of Goldilocks
  (`oneShard_of_verifyBytesOf`, for both folding arities);
* a member of the shard ball has Goldilocks coefficients once `1 < θ · 2 ^ logBlowup`
  (`tuplesBase_oneShardTuple`): `569 / 1024 · 4`, `77 / 256 · 16`, `37 / 128 · 16` and
  `79 / 256 · 16` all exceed `1`;
* base-field stage-1 tuples on which every zero vanishes give base-field tables on which every
  zero vanishes in `GoldilocksField = ZMod p` (`exists_stageOneTables`).

So, on an accepted batch, the plain validity predicates imply their base forms, deterministically
(`extractedFieldPlainBaseValidBytesU_of_accepts`, `extractedPlainBaseValidBytesU_of_accepts`,
`extractedFieldPlainBaseValidBytesK_of_accepts`). Each knowledge theorem of this file is the
monotonicity of probability along that implication, composed with the knowledge theorem of the
plain or integer statement: the hypotheses (plus `Admissible.constraintsPlainOk` where the source
does not have it) and the bound are those of the source theorem, and any other bound on the event
of the source transfers along the same implication.

## Main results

* `ExtractedFieldPlainBaseValidBytesU`, `ExtractedPlainBaseValidBytesU`,
  `ExtractedFieldPlainBaseValidBytesK`: the extracted stage-1 projections satisfy the plain
  statement of one shard and are read off base-field tables, and the extracted stage-1 tuple is
  determined by the byte-level log and the openings.
* `ExtractedFieldPlainBaseValidBytesU.holds`, `ExtractedPlainBaseValidBytesU.holds`,
  `ExtractedFieldPlainBaseValidBytesK.holds`: they give `OneShardStatementHoldsFieldPlainBase` and
  `OneShardStatementHoldsPlainBase`.
* `extractedFieldPlainBaseValidBytesU_of_accepts`, `extractedPlainBaseValidBytesU_of_accepts`,
  `extractedFieldPlainBaseValidBytesK_of_accepts`: the event implications, for either arity.
* `verifyBytes_oneShard_knowledge_{v6_569,ep1Balanced,ep1UltraZk,ep1Fast}_keyed_plain_field_base`,
  `…_keyed_plain_base_unique`, `…_keyed_plain_base`: keys generated from fixed traces.
* `verifyBytes_oneShard_knowledge_{v6_569,ep1Balanced,ep1UltraZk,ep1Fast}_noFixed_plain_field_base`:
  keys without fixed traces.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
  Cryptix.CertiFRI.Fri
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedMultiKeyed
open Polynomial

/-! ## What acceptance gives -/

section Accept

/-- The shape check of the binary opening protocol bounds the top height of the opened shape,
which is `starkShape` for a proof that passes the shape check of the system. -/
theorem logMaxHeight_le_of_verifyClaimsFromTensorU {σ : Type}
    {inputMmcs : Mmcs Goldilocks Digest} {friMmcs : Mmcs GoldilocksExt3 Digest}
    {chal : Challenger σ Goldilocks GoldilocksExt3 Digest} {s : σ}
    {sys : System Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest inputMmcs.MultiProof friMmcs.MultiProof}
    {ζ : GoldilocksExt3} (hshape : Stark.shapeOk sys proof = true)
    (h : verifyClaimsFromTensor inputMmcs friMmcs chal s sys.fri (openingClaims sys proof ζ)
      proof.openingProof = true) :
    logMaxHeight sys.fri.logBlowup
        (starkShape sys starkModel.extData.d proof.active proof.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks) := by
  simp only [verifyClaimsFromTensor, verifyFromTensor, Bool.and_eq_true] at h
  have htwo := logMaxHeight_le_of_shapeOk' h.2.1
  rw [claimShape_openingClaims sys proof hshape] at htwo
  exact htwo

/-- The variable-arity form of `logMaxHeight_le_of_verifyClaimsFromTensorU`. -/
theorem logMaxHeight_le_of_verifyClaimsFromTensorMultiArityU {σ : Type}
    {inputMmcs : Mmcs Goldilocks Digest} {friMmcs : Mmcs GoldilocksExt3 Digest}
    {chal : Challenger σ Goldilocks GoldilocksExt3 Digest} {s : σ}
    {sys : System Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest inputMmcs.MultiProof friMmcs.MultiProof}
    {ζ : GoldilocksExt3} (hshape : Stark.shapeOk sys proof = true)
    (h : verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal s sys.fri
      (openingClaims sys proof ζ) proof.openingProof = true) :
    logMaxHeight sys.fri.logBlowup
        (starkShape sys starkModel.extData.d proof.active proof.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks) := by
  simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule, Bool.and_eq_true] at h
  have htwo := logMaxHeight_le_of_shapeOkMultiArity' h.2.1
  rw [claimShape_openingClaims sys proof hshape] at htwo
  exact htwo

/-- **Every shard of a batch accepted by the binary verifier has its top height within the
two-adic subgroup of Goldilocks**: the shard passes the shape check of the opening protocol,
whose shape is `starkShape` of its header. -/
theorem logMaxHeight_le_of_verifyBatchTensorU {σ : Type} {inputMmcs : Mmcs Goldilocks Digest}
    {friMmcs : Mmcs GoldilocksExt3 Digest}
    {chal : Challenger σ Goldilocks GoldilocksExt3 Digest} {init : σ}
    {sys : System Goldilocks Digest}
    {b : BatchProof Goldilocks GoldilocksExt3 Digest inputMmcs.MultiProof friMmcs.MultiProof}
    (hacc : verifyBatchTensor inputMmcs friMmcs chal init sys b = true) {i : ℕ}
    {hdr : ShardHeader Goldilocks Digest} (hh : b.preamble.headers[i]? = some hdr) :
    logMaxHeight sys.fri.logBlowup
        (starkShape sys starkModel.extData.d hdr.active hdr.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks) := by
  simp only [verifyBatchTensor, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc
  obtain ⟨⟨-, hszb⟩, ⟨-, hall⟩, -⟩ := hacc
  have hsz : b.preamble.headers.size = b.proofs.size := beq_iff_eq.mp hszb
  have hi : i < b.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
  have h := hall ((hdr, b.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
  simp only [shardOkTensor, checkAfterChallengesTensor, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -, ⟨⟨-, -⟩, hver⟩, -⟩ := h
  rw [hactive, hlogs]
  exact logMaxHeight_le_of_verifyClaimsFromTensorU hshape hver

/-- The variable-arity form of `logMaxHeight_le_of_verifyBatchTensorU`. -/
theorem logMaxHeight_le_of_verifyBatchTensorMultiArityU {σ : Type}
    {inputMmcs : Mmcs Goldilocks Digest} {friMmcs : Mmcs GoldilocksExt3 Digest}
    {chal : Challenger σ Goldilocks GoldilocksExt3 Digest} {init : σ}
    {sys : System Goldilocks Digest}
    {b : BatchProof Goldilocks GoldilocksExt3 Digest inputMmcs.MultiProof friMmcs.MultiProof}
    (hacc : verifyBatchTensorMultiArity inputMmcs friMmcs chal init sys b = true) {i : ℕ}
    {hdr : ShardHeader Goldilocks Digest} (hh : b.preamble.headers[i]? = some hdr) :
    logMaxHeight sys.fri.logBlowup
        (starkShape sys starkModel.extData.d hdr.active hdr.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks) := by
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
  obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -, ⟨⟨-, -⟩, hver⟩, -⟩ := h
  rw [hactive, hlogs]
  exact logMaxHeight_le_of_verifyClaimsFromTensorMultiArityU hshape hver

/-- **The batch check bounds the top height of every shard by the two-adicity**, for either
folding arity. -/
theorem logMaxHeight_le_of_batchCheckOf {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {G : DomainSep.KeyedInput → Digest} {b : Batch}
    (hchk : P.batchCheckOf key sys G b = true) {i : ℕ} {hdr : ShardHeader Goldilocks Digest}
    (hh : b.preamble.headers[i]? = some hdr) :
    logMaxHeight sys.fri.logBlowup
        (starkShape sys starkModel.extData.d hdr.active hdr.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks) := by
  cases hm : P.multiArity
  · simp only [Profile.batchCheckOf, hm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      verifyBatchOf] at hchk
    exact logMaxHeight_le_of_verifyBatchTensorU hchk.2 hh
  · simp only [Profile.batchCheckOf, hm, ↓reduceIte, Bool.and_eq_true,
      verifyBatchMultiArityOf] at hchk
    exact logMaxHeight_le_of_verifyBatchTensorMultiArityU hchk.2 hh

/-- **The batch check accepts only batches with the heights of the fixed traces**, for either
folding arity. -/
theorem heights_of_batchCheckOfAny {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {b : Batch} (hchk : P.batchCheckOf key sys G b = true) :
    ∀ q ∈ shardPairs b.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  cases hm : P.multiArity
  · simp only [Profile.batchCheckOf, hm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      verifyBatchOf] at hchk
    exact heights_of_verifyBatchTensor hchk.2
  · exact heights_of_batchCheckOfM hm hchk

private theorem array_eq_singleton_of_getElem?B {α : Type} {arr : Array α} {x : α}
    (hsz : arr.size = 1) (h0 : arr[0]? = some x) : arr = #[x] := by
  cases arr with
  | mk l =>
    cases l with
    | nil => cases hsz
    | cons a t =>
      cases t with
      | nil =>
        have hax : a = x := Option.some.inj h0
        subst hax; rfl
      | cons _ _ => cases hsz

/-- **What acceptance gives for one shard.** If `verifyBytesOf` accepts the bytes of a key that
decodes to `key`, whose system is `sys`, for a profile of one shard, and the decoded batch has a
header `hdr` at shard `0`: the system has the profile's FRI parameters, `hdr` is the only header,
the top height of its shard is within the two-adic subgroup of Goldilocks, and every active
circuit has the height of its fixed trace. -/
theorem oneShard_of_verifyBytesOf {P : Profile} {vkBytes claimsBytes messagesBytes proofBytes :
    ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hdec : decodeKey vkBytes = some key) (hks : key.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) {G : DomainSep.KeyedInput → Digest}
    (hacc : P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes = true)
    {hdr : ShardHeader Goldilocks Digest}
    (hh : (batchOf proofBytes).preamble.headers[0]? = some hdr) :
    sys.fri = P.fri ∧ (batchOf proofBytes).preamble.headers = #[hdr] ∧
      logMaxHeight sys.fri.logBlowup
          (starkShape sys starkModel.extData.d hdr.active hdr.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := Goldilocks) ∧
      ∀ q ∈ shardPairs (batchOf proofBytes).preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  obtain ⟨-, key', sys', -, -, b, hk, hs, hf, -, -, hb, hcov, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk
  cases hk
  rw [hks] at hs
  cases hs
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  rw [hbo] at hh ⊢
  have hsz : b.preamble.headers.size = 1 := by
    have h1 := hcov.shards
    simp only [BatchBounds.toBounds, hshards1] at h1
    have h0 := (Array.getElem?_eq_some_iff.mp hh).1
    omega
  exact ⟨hf, array_eq_singleton_of_getElem?B hsz hh, logMaxHeight_le_of_batchCheckOf hchk hh,
    heights_of_batchCheckOfAny hchk⟩

/-- **Every trace height of a preamble of one shard is within the two-adicity** when the top
height of its shard is. -/
theorem twoAdic_pairs_of_logMaxHeight {sys : System Goldilocks Digest}
    {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (hhdr : pre.headers = #[hdr])
    (htwo : logMaxHeight sys.fri.logBlowup
        (starkShape sys starkModel.extData.d hdr.active hdr.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks)) :
    ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
  intro q hq
  obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
  have hk : hdr.logDegrees.getD i.val 0 + sys.fri.logBlowup ≤
      logMaxHeight sys.fri.logBlowup
        (starkShape sys starkModel.extData.d hdr.active hdr.logDegrees) :=
    height_le_logMaxHeight_of_mem (d := starkModel.extData.d)
      (getElem_mem_zipIdx (activeIndices hdr.active) i)
  show hdr.logDegrees.getD i.val 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)
  omega

end Accept

/-! ## The extracted families are base-valued -/

section Family

/-- **The extracted family for a generated key is base-valued** when the selected tuple is in the
shard ball, the batch has one header, its top height is within the two-adicity and
`1 < θ · 2 ^ logBlowup`. -/
theorem tuplesBase_extractBytesUOf {k₀ : Key} {sys : System Goldilocks Digest} {θ : ℝ}
    {l : Log ByteAns} {d : Digest} {b : Batch} {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hhdr : b.preamble.headers = #[hdr]) (hp : b.proofs[0]? = some proof)
    (hball : InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys l) hdr.active
      hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
      (fun c => w12 c + qwOf starkModel c) (extractTupleU k₀ sys θ l d b hdr proof))
    (htwo : logMaxHeight (sys.withFixedCommit d).fri.logBlowup
        (starkShape (sys.withFixedCommit d) starkModel.extData.d hdr.active hdr.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks))
    (hθ : 1 < θ * 2 ^ (sys.withFixedCommit d).fri.logBlowup) :
    TuplesBase starkModel b.preamble (extractBytesUOf k₀ sys θ l d b) := by
  have hh : b.preamble.headers[0]? = some hdr := by rw [hhdr]; rfl
  have hext : extractBytesUOf k₀ sys θ l d b = oneShardTuple (sys.withFixedCommit d) hdr
      (projShard12 starkModel (sys.withFixedCommit d)
        (extractTupleU k₀ sys θ l d b hdr proof)) := by
    unfold extractBytesUOf; rw [hh, hp]
  rw [hext]
  exact tuplesBase_oneShardTuple hhdr hball htwo hθ

/-- **The extracted family for a fixed key is base-valued**, under the conditions of
`tuplesBase_extractBytesUOf`. -/
theorem tuplesBase_extractBytesKOf {key : Key} {sys : System Goldilocks Digest} {θ : ℝ}
    {l : Log ByteAns} {b : Batch} {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hhdr : b.preamble.headers = #[hdr]) (hp : b.proofs[0]? = some proof)
    (hball : InShardBall starkModel sys (byteRowsU sys l) hdr.active
      hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
      (fun c => w12 c + qwOf starkModel c) (extractTupleK key sys θ l b hdr proof))
    (htwo : logMaxHeight sys.fri.logBlowup
        (starkShape sys starkModel.extData.d hdr.active hdr.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) :
    TuplesBase starkModel b.preamble (extractBytesKOf key sys θ l b) := by
  have hh : b.preamble.headers[0]? = some hdr := by rw [hhdr]; rfl
  have hext : extractBytesKOf key sys θ l b = oneShardTuple sys hdr
      (projShard12 starkModel sys (extractTupleK key sys θ l b hdr proof)) := by
    unfold extractBytesKOf; rw [hh, hp]
  rw [hext]
  exact tuplesBase_oneShardTuple hhdr hball htwo hθ

end Family

/-! ## Validity over the base field -/

section Valid

/-- **The byte-level extraction for a generated key is an execution over the base field**: the
stage-1 projections of the extracted family satisfy the plain field statement of one shard
(`FieldWitnessPlain` at `oneShardBounds`) and are read off base-field tables, through
`Goldilocks.toZMod`, on which every zero vanishes (`StageOneTables`), which is the body of
`OneShardStatementHoldsFieldPlainBase`; and the extracted stage-1 tuple is determined by the
byte-level log and the openings. -/
def ExtractedFieldPlainBaseValidBytesU (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (b : Batch) : Prop :=
  (∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
    FieldWitnessPlain starkModel sys T (oneShardBounds sys B) b.preamble
        (fun h p => projTuple1 _ (extractBytesUOf k₀ sys θ l d b h p)) ∧
      StageOneTables starkModel sys T Goldilocks.toZMod b.preamble
        (fun h p => projTuple1 _ (extractBytesUOf k₀ sys θ l d b h p)) t) ∧
    ExtractedStageOneUniqueBytesU k₀ sys θ l d b

/-- **The byte-level extraction for a generated key is an execution over the base field, with
integer lookup balance**: as `ExtractedFieldPlainBaseValidBytesU`, with `PlainWitness` (the body
of `OneShardStatementHoldsPlainBase`) in place of `FieldWitnessPlain`. -/
def ExtractedPlainBaseValidBytesU (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (b : Batch) : Prop :=
  (∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
    PlainWitness starkModel sys T (oneShardBounds sys B) b.preamble
        (fun h p => projTuple1 _ (extractBytesUOf k₀ sys θ l d b h p)) ∧
      StageOneTables starkModel sys T Goldilocks.toZMod b.preamble
        (fun h p => projTuple1 _ (extractBytesUOf k₀ sys θ l d b h p)) t) ∧
    ExtractedStageOneUniqueBytesU k₀ sys θ l d b

/-- **The byte-level extraction for a fixed key is an execution over the base field**: as
`ExtractedFieldPlainBaseValidBytesU`, for the extractor `extractBytesK`. -/
def ExtractedFieldPlainBaseValidBytesK (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (b : Batch) : Prop :=
  (∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
    FieldWitnessPlain starkModel sys T (oneShardBounds sys B) b.preamble
        (fun h p => projTuple1 _ (extractBytesKOf key sys θ l b h p)) ∧
      StageOneTables starkModel sys T Goldilocks.toZMod b.preamble
        (fun h p => projTuple1 _ (extractBytesKOf key sys θ l b h p)) t) ∧
    ExtractedStageOneUniqueBytesK key sys θ l b

/-- The plain field statement of one shard with base-field tables holds when the extraction is
valid over the base field. -/
theorem ExtractedFieldPlainBaseValidBytesU.holds {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {θ : ℝ} {l : Log ByteAns} {d : Digest}
    {b : Batch} (h : ExtractedFieldPlainBaseValidBytesU k₀ sys T B θ l d b) :
    OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B b.preamble :=
  let ⟨⟨t, hw, ht⟩, _⟩ := h
  ⟨_, t, hw, ht⟩

/-- The plain statement of one shard with base-field tables holds when the extraction is valid
over the base field with integer balance. -/
theorem ExtractedPlainBaseValidBytesU.holds {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {θ : ℝ} {l : Log ByteAns} {d : Digest}
    {b : Batch} (h : ExtractedPlainBaseValidBytesU k₀ sys T B θ l d b) :
    OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod B b.preamble :=
  let ⟨⟨t, hw, ht⟩, _⟩ := h
  ⟨_, t, hw, ht⟩

/-- The plain field statement of one shard with base-field tables holds when the extraction for
a fixed key is valid over the base field. -/
theorem ExtractedFieldPlainBaseValidBytesK.holds {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {θ : ℝ} {l : Log ByteAns} {b : Batch}
    (h : ExtractedFieldPlainBaseValidBytesK key sys T B θ l b) :
    OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B b.preamble :=
  let ⟨⟨t, hw, ht⟩, _⟩ := h
  ⟨_, t, hw, ht⟩

end Valid

/-! ## The event implications -/

section Implication

variable {P : Profile} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {θ : ℝ}
  {l : Log ByteAns} {G : DomainSep.KeyedInput → Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray}

/-- **On an accepted batch, the plain field validity of the extraction for a generated key gives
its validity over the base field**, for either folding arity: when `verifyBytesOf` accepts the
key `keyWith k₀ d` for a profile of one shard, and `1 < θ · 2 ^ logBlowup` at the profile's
blowup. -/
theorem extractedFieldPlainBaseValidBytesU_of_accepts {k₀ : Key} {d : Digest}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hshards1 : P.bounds.shards = 1) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (hv : ExtractedFieldPlainValidBytesU k₀ sys T P.bounds θ l d (batchOf proofBytes)) :
    ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds θ l d (batchOf proofBytes) := by
  obtain ⟨hdr, proof, hh, hp, hball, -, -⟩ := hv.2
  obtain ⟨hf, hhdr, htwo, -⟩ := oneShard_of_verifyBytesOf (hdec d) (hsys d) hshards1 hacc hh
  have hθ' : 1 < θ * 2 ^ (sys.withFixedCommit d).fri.logBlowup := by rw [hf]; exact hθ
  have hbase := tuplesBase_extractBytesUOf hhdr hp hball htwo hθ'
  obtain ⟨-, hfix, hzero, -, -⟩ := hv.1
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hfix hzero
    (twoAdic_pairs_of_logMaxHeight hhdr htwo)
  exact ⟨⟨t, hv.1, ht⟩, hv.2⟩

/-- **On an accepted batch, the validity of the extraction for a generated key gives its validity
over the base field with integer balance**, for plain zeros and fixed traces passing
`fixedTraceOk`, under the conditions of `extractedFieldPlainBaseValidBytesU_of_accepts`. -/
theorem extractedPlainBaseValidBytesU_of_accepts {k₀ : Key} {d : Digest}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hshards1 : P.bounds.shards = 1) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hacc : P.verifyBytesOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (hv : ExtractedValidBytesU k₀ sys T P.bounds θ l d (batchOf proofBytes)) :
    ExtractedPlainBaseValidBytesU k₀ sys T P.bounds θ l d (batchOf proofBytes) := by
  obtain ⟨hdr, proof, hh, hp, hball, -, -⟩ := hv.2
  obtain ⟨hf, hhdr, htwo, hheights⟩ :=
    oneShard_of_verifyBytesOf (hdec d) (hsys d) hshards1 hacc hh
  have hθ' : 1 < θ * 2 ^ (sys.withFixedCommit d).fri.logBlowup := by rw [hf]; exact hθ
  have hbase := tuplesBase_extractBytesUOf hhdr hp hball htwo hθ'
  have hint : IntWitness starkModel sys T (oneShardBounds sys P.bounds)
      (batchOf proofBytes).preamble (extractBytesUOf k₀ sys θ l d (batchOf proofBytes)) := hv.1
  have hpw := hint.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hpw.2.1 hpw.2.2.1
    (twoAdic_pairs_of_logMaxHeight hhdr htwo)
  exact ⟨⟨t, hpw, ht⟩, hv.2⟩

/-- **On an accepted batch, the plain field validity of the extraction for a fixed key gives its
validity over the base field**, for either folding arity: when `verifyBytesOf` accepts the bytes
of `key` for a profile of one shard, and `1 < θ · 2 ^ logBlowup` at the profile's blowup. -/
theorem extractedFieldPlainBaseValidBytesK_of_accepts {key : Key}
    (hdec : decodeKey (encodeKey key) = some key) (hks : key.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesOf G (encodeKey key) claimsBytes messagesBytes proofBytes = true)
    (hv : ExtractedFieldPlainValidBytesK key sys T P.bounds θ l (batchOf proofBytes)) :
    ExtractedFieldPlainBaseValidBytesK key sys T P.bounds θ l (batchOf proofBytes) := by
  obtain ⟨hdr, proof, hh, hp, hball, -, -⟩ := hv.2
  obtain ⟨hf, hhdr, htwo, -⟩ := oneShard_of_verifyBytesOf hdec hks hshards1 hacc hh
  have hθ' : 1 < θ * 2 ^ sys.fri.logBlowup := by rw [hf]; exact hθ
  have hbase := tuplesBase_extractBytesKOf hhdr hp hball htwo hθ'
  obtain ⟨-, hfix, hzero, -, -⟩ := hv.1
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hfix hzero
    (twoAdic_pairs_of_logMaxHeight hhdr htwo)
  exact ⟨⟨t, hv.1, ht⟩, hv.2⟩

end Implication

/-! ## Knowledge soundness over the base field -/

/-- **Knowledge soundness of the one-shard byte-level verifier at the binary preset (`logBlowup 2`) for keys
generated from fixed traces, over the base field, with lookup balance in the field.** The
hypotheses of `verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field`. The event: `verifyBytesOf`
accepts the generated key with the adversary's output, against an oracle agreeing with the final
log, while the extraction at agreement `θ = 569 / 1024` is not an execution over Goldilocks
(`ExtractedFieldPlainBaseValidBytesU`: base-field tables, equal to `T` on the fixed columns, on
every row of which every zero vanishes in `ZMod p`, with lookup balance in the field, the body of
`OneShardStatementHoldsFieldPlainBase`), or its stage-1 tuple is not determined by the byte-level
log and the openings. The bound is that of `verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field`,
along `extractedFieldPlainBaseValidBytesU_of_accepts`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field hw hck
    hks hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hplainC s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at the binary preset (`logBlowup 2`) for keys
generated from fixed traces, over the base field, with integer lookup balance, with the stage-1
tuple determined by the byte-level log and the openings.** The hypotheses of
`verifyBytes_oneShard_knowledge_v6_569_keyed_unique` (the integer balance check of the key and the
statement checks of the profile included) and `Admissible.constraintsPlainOk`. The event:
`verifyBytesOf` accepts the generated key with the adversary's output while the extraction at
agreement `θ = 569 / 1024` is not an execution over Goldilocks with integer balance
(`ExtractedPlainBaseValidBytesU`: `PlainWitness` and base-field tables, the body of
`OneShardStatementHoldsPlainBase`), or its stage-1 tuple is not determined by the byte-level log
and the openings. The bound is that of `verifyBytes_oneShard_knowledge_v6_569_keyed_unique`, along
`extractedPlainBaseValidBytesU_of_accepts`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_keyed_unique hw hck hks
    hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hplainC hT hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at the binary preset (`logBlowup 2`) for keys
generated from fixed traces, over the base field, with integer lookup balance.** The hypotheses of
`verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique`. The event: `verifyBytesOf` accepts
the generated key with the adversary's output while the stage-1 projections of the family
extracted at agreement `θ = 569 / 1024` (`extractBytesU`) are not read off base-field tables satisfying
the plain statement of one shard with integer balance (`PlainWitness` at `oneShardBounds` and
`StageOneTables` through `Goldilocks.toZMod`, the body of `OneShardStatementHoldsPlainBase`). The
bound is that of `verifyBytes_oneShard_knowledge_v6_569_keyed_unique`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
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
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique hw
    hck hks hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at the binary preset (`logBlowup 2`) for keys
without fixed traces, over the base field, with lookup balance in the field.** The hypotheses of
`verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field`. The event: `verifyBytesOf` accepts the
key `k`, given to the adversary, with the adversary's output, against an oracle agreeing with the
final log, while the extraction at agreement `θ = 569 / 1024` is not an execution over Goldilocks
(`ExtractedFieldPlainBaseValidBytesK` for the empty fixed traces: base-field tables on every row
of which every zero vanishes in `ZMod p`, with lookup balance in the field, the body of
`OneShardStatementHoldsFieldPlainBase`), or its stage-1 tuple is not determined by the byte-level
log and the openings. The bound is that of `verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field`,
along `extractedFieldPlainBaseValidBytesK_of_accepts`. The key is fixed in advance: it passes
`Key.wireOk` and `Key.check`, and its system has no preprocessed index. -/
theorem verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base {P : Profile} {k : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field hw hck
    hks hnf hshards1 hma hbl hqn hqpow hcpow hadm hnum hplainC s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with lookup balance in the field.** The
hypotheses of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field`. The event: `verifyBytesOf`
accepts the generated key with the adversary's output, against an oracle agreeing with the final
log, while the extraction at agreement `θ = 77 / 256` is not an execution over Goldilocks
(`ExtractedFieldPlainBaseValidBytesU`: base-field tables, equal to `T` on the fixed columns, on
every row of which every zero vanishes in `ZMod p`, with lookup balance in the field, the body of
`OneShardStatementHoldsFieldPlainBase`), or its stage-1 tuple is not determined by the byte-level
log and the openings. The bound is that of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field`,
along `extractedFieldPlainBaseValidBytesU_of_accepts`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field hw hck
    hks hT hshards1 hfri hadm hnum hplainC s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance, with the stage-1
tuple determined by the byte-level log and the openings.** The hypotheses of
`verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique` (the integer balance check of the key and the
statement checks of the profile included) and `Admissible.constraintsPlainOk`. The event:
`verifyBytesOf` accepts the generated key with the adversary's output while the extraction at
agreement `θ = 77 / 256` is not an execution over Goldilocks with integer balance
(`ExtractedPlainBaseValidBytesU`: `PlainWitness` and base-field tables, the body of
`OneShardStatementHoldsPlainBase`), or its stage-1 tuple is not determined by the byte-level log
and the openings. The bound is that of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique`, along
`extractedPlainBaseValidBytesU_of_accepts`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique hw hck hks
    hT hshards1 hfri hadm hnum hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hplainC hT hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance.** The hypotheses of
`verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique`. The event: `verifyBytesOf` accepts
the generated key with the adversary's output while the stage-1 projections of the family
extracted at agreement `θ = 77 / 256` (`extractBytesU`) are not read off base-field tables satisfying
the plain statement of one shard with integer balance (`PlainWitness` at `oneShardBounds` and
`StageOneTables` through `Goldilocks.toZMod`, the body of `OneShardStatementHoldsPlainBase`). The
bound is that of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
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
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique hw
    hck hks hT hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` (`logBlowup 4`) for keys
without fixed traces, over the base field, with lookup balance in the field.** The hypotheses of
`verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field`. The event: `verifyBytesOf` accepts the
key `k`, given to the adversary, with the adversary's output, against an oracle agreeing with the
final log, while the extraction at agreement `θ = 77 / 256` is not an execution over Goldilocks
(`ExtractedFieldPlainBaseValidBytesK` for the empty fixed traces: base-field tables on every row
of which every zero vanishes in `ZMod p`, with lookup balance in the field, the body of
`OneShardStatementHoldsFieldPlainBase`), or its stage-1 tuple is not determined by the byte-level
log and the openings. The bound is that of `verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field`,
along `extractedFieldPlainBaseValidBytesK_of_accepts`. The key is fixed in advance: it passes
`Key.wireOk` and `Key.check`, and its system has no preprocessed index. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field hw hck
    hks hnf hshards1 hfri hadm hnum hplainC s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with lookup balance in the field.** The
hypotheses of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field`. The event: `verifyBytesOf`
accepts the generated key with the adversary's output, against an oracle agreeing with the final
log, while the extraction at agreement `θ = 37 / 128` is not an execution over Goldilocks
(`ExtractedFieldPlainBaseValidBytesU`: base-field tables, equal to `T` on the fixed columns, on
every row of which every zero vanishes in `ZMod p`, with lookup balance in the field, the body of
`OneShardStatementHoldsFieldPlainBase`), or its stage-1 tuple is not determined by the byte-level
log and the openings. The bound is that of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field`,
along `extractedFieldPlainBaseValidBytesU_of_accepts`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field hw hck
    hks hT hshards1 hfri hadm hnum hplainC s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance, with the stage-1
tuple determined by the byte-level log and the openings.** The hypotheses of
`verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique` (the integer balance check of the key and the
statement checks of the profile included) and `Admissible.constraintsPlainOk`. The event:
`verifyBytesOf` accepts the generated key with the adversary's output while the extraction at
agreement `θ = 37 / 128` is not an execution over Goldilocks with integer balance
(`ExtractedPlainBaseValidBytesU`: `PlainWitness` and base-field tables, the body of
`OneShardStatementHoldsPlainBase`), or its stage-1 tuple is not determined by the byte-level log
and the openings. The bound is that of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique`, along
`extractedPlainBaseValidBytesU_of_accepts`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique hw hck hks
    hT hshards1 hfri hadm hnum hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hplainC hT hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance.** The hypotheses of
`verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique`. The event: `verifyBytesOf` accepts
the generated key with the adversary's output while the stage-1 projections of the family
extracted at agreement `θ = 37 / 128` (`extractBytesU`) are not read off base-field tables satisfying
the plain statement of one shard with integer balance (`PlainWitness` at `oneShardBounds` and
`StageOneTables` through `Goldilocks.toZMod`, the body of `OneShardStatementHoldsPlainBase`). The
bound is that of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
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
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique hw
    hck hks hT hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` (`logBlowup 4`) for keys
without fixed traces, over the base field, with lookup balance in the field.** The hypotheses of
`verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field`. The event: `verifyBytesOf` accepts the
key `k`, given to the adversary, with the adversary's output, against an oracle agreeing with the
final log, while the extraction at agreement `θ = 37 / 128` is not an execution over Goldilocks
(`ExtractedFieldPlainBaseValidBytesK` for the empty fixed traces: base-field tables on every row
of which every zero vanishes in `ZMod p`, with lookup balance in the field, the body of
`OneShardStatementHoldsFieldPlainBase`), or its stage-1 tuple is not determined by the byte-level
log and the openings. The bound is that of `verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field`,
along `extractedFieldPlainBaseValidBytesK_of_accepts`. The key is fixed in advance: it passes
`Key.wireOk` and `Key.check`, and its system has no preprocessed index. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field hw hck
    hks hnf hshards1 hfri hadm hnum hplainC s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with lookup balance in the field.** The
hypotheses of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field`. The event: `verifyBytesOf`
accepts the generated key with the adversary's output, against an oracle agreeing with the final
log, while the extraction at agreement `θ = 79 / 256` is not an execution over Goldilocks
(`ExtractedFieldPlainBaseValidBytesU`: base-field tables, equal to `T` on the fixed columns, on
every row of which every zero vanishes in `ZMod p`, with lookup balance in the field, the body of
`OneShardStatementHoldsFieldPlainBase`), or its stage-1 tuple is not determined by the byte-level
log and the openings. The bound is that of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field`,
along `extractedFieldPlainBaseValidBytesU_of_accepts`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field hw hck
    hks hT hshards1 hfri hadm hnum hplainC s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance, with the stage-1
tuple determined by the byte-level log and the openings.** The hypotheses of
`verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique` (the integer balance check of the key and the
statement checks of the profile included) and `Admissible.constraintsPlainOk`. The event:
`verifyBytesOf` accepts the generated key with the adversary's output while the extraction at
agreement `θ = 79 / 256` is not an execution over Goldilocks with integer balance
(`ExtractedPlainBaseValidBytesU`: `PlainWitness` and base-field tables, the body of
`OneShardStatementHoldsPlainBase`), or its stage-1 tuple is not determined by the byte-level log
and the openings. The bound is that of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique`, along
`extractedPlainBaseValidBytesU_of_accepts`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique hw hck hks
    hT hshards1 hfri hadm hnum hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_accepts hdec hsys hshards1 hθ hplainC hT hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` (`logBlowup 4`) for keys
generated from fixed traces, over the base field, with integer lookup balance.** The hypotheses of
`verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique`. The event: `verifyBytesOf` accepts
the generated key with the adversary's output while the stage-1 projections of the family
extracted at agreement `θ = 79 / 256` (`extractBytesU`) are not read off base-field tables satisfying
the plain statement of one shard with integer balance (`PlainWitness` at `oneShardBounds` and
`StageOneTables` through `Goldilocks.toZMod`, the body of `OneShardStatementHoldsPlainBase`). The
bound is that of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique`. The key is generated inside the experiment from `T` (`keyedAdversary`); an imported key `k` is covered exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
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
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique hw
    hck hks hT hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 hv.1⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` (`logBlowup 4`) for keys
without fixed traces, over the base field, with lookup balance in the field.** The hypotheses of
`verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field`. The event: `verifyBytesOf` accepts the
key `k`, given to the adversary, with the adversary's output, against an oracle agreeing with the
final log, while the extraction at agreement `θ = 79 / 256` is not an execution over Goldilocks
(`ExtractedFieldPlainBaseValidBytesK` for the empty fixed traces: base-field tables on every row
of which every zero vanishes in `ZMod p`, with lookup balance in the field, the body of
`OneShardStatementHoldsFieldPlainBase`), or its stage-1 tuple is not determined by the byte-level
log and the openings. The bound is that of `verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field`,
along `extractedFieldPlainBaseValidBytesK_of_accepts`. The key is fixed in advance: it passes
`Key.wireOk` and `Key.check`, and its system has no preprocessed index. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_base {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field hw hck
    hks hnf hshards1 hfri hadm hnum hplainC s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_accepts hdec hks hshards1 hθ hG.2 hv)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractMultiFast
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiField

/-!
# Straight-line extraction for the one-shard byte-level verifier, keys without fixed traces

The counterpart of `P3/VerifyBytesUnpinnedExtract.lean` and
`P3/VerifyBytesUnpinnedExtractMulti.lean` for the keys of `VerifyBytesUnpinnedNoFixed`: a key `k`
whose system has no preprocessed index, fixed in advance and given to the adversary (as in
`verifyBytes_oneShard_soundness_v6_569_noFixed_field` and the `_noFixed_field` theorems of
`P3/VerifyBytesUnpinnedMultiField.lean`). There is no key generation in the experiment; the
transcript is read by the grammar of the key itself (`unpinnedGrammar P k sys`, or
`unpinnedGrammarM P k sys` for variable arity).

## The extractor

`extractBytesK k sys θ l proofBytes`: the committed rows of the Merkle entries of the byte-level
log `l` (`byteRowsU`), the out-of-domain point `ζ` of shard `0` read off `l` by the log-strict
challenger from the `v6` initial state of `k` (`byteZetaK`), and the selection by the openings
(`openSelect`) in the shard ball with quotients; its `pre`, `main` and `stage2` coordinates, read
as a family over the pairs of the preamble.

## Proof

As for generated keys. The commitment to the fixed traces, if the system has one, is opened by
the input checks like the stage-1, stage-2 and quotient commitments, so it is the answer of a
byte-level Merkle entry too (`commitOutputs_of_verifyBatchTensor_of_getElem?`). The field-level
strong form is that of a fixed system without fixed columns (`GoodValidUSys`,
`GoodValidUSysMulti`, `Exec/Stark/ExtractOneShardAllSys.lean`).

## Results

* `byteZetaK`, `byteZetaK_eq_zetaOfBatchTensor`, `byteZetaK_eq_zetaOfBatchTensorMulti`.
* `extractBytesK`, `ExtractedFieldValidBytesK`: the extractor and its validity.
* `verifyBytes_oneShard_knowledge_v6_569_noFixed_field`,
  `verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field`,
  `verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field`,
  `verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field`: **knowledge soundness** under the
  hypotheses of the corresponding `_noFixed_field` soundness theorems, at their bound with the
  per-round error `(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` in place of `(3 / 4) / 2 ^ 128`.
-/

/-! ## The out-of-domain point read off the byte-level log, for a fixed key -/

namespace Cryptix.CertiFRI.P3.UnpinnedWalkChals

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript
open PinnedWalk PinnedWalkFamily UnpinnedWalk
open Cryptix.CertiFRI.Oracle.OracleComp ByteLinkHybrid Cryptix.CertiFRI.P3.Wire

/-- **The out-of-domain point of shard `0` read off a byte-level log** by the log-strict
challenger of the `v6` transcript, for the key `key` with system `sys` and the batch `b`: the `ζ`
of `mainChallenges` of the proof of shard `0`, from the state after the lookup challenges and the
index `0` of the shard; `0` when the batch has no proof. -/
noncomputable def byteZetaK (key : Key) (sys : System Goldilocks Digest) (l : Log ByteAns)
    (b : Batch) : GoldilocksExt3 :=
  match b.proofs[0]? with
  | none => 0
  | some proof =>
    (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe
      (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys b.preamble).2.2
        (observeNat 0)) proof).zeta

variable {P : Profile} {key : Key} {sys : System Goldilocks Digest}
  {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- **The out-of-domain point read off the byte-level log is that of the field-level run**
(binary folding): in a state the transcript simulator of the grammar of the key reaches without a
bad entry in either log, from a byte-level log on which the batch check accepts `b`, `byteZetaK`
is `zetaOfBatchTensor` against every oracle that agrees with the coordinate log. -/
theorem byteZetaK_eq_zetaOfBatchTensor (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (s₀ : Digest) {l st l' L} {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammar P key sys) s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammar P key sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : StrictAcceptsBatch P key sys l b)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y)
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hp : b.proofs[0]? = some proof) :
    byteZetaK key sys l b = zetaOfBatchTensor s₀ GoldilocksExt3.starkModel sys f b := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props binaryTail P key sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) h₁ h₂ h₃
    l st l' L f hr hco hb hb' hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  have e : byteZetaK key sys l b =
      (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe
        (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys b.preamble).2.2
          (observeNat 0)) proof).zeta := by
    unfold byteZetaK; rw [hp]
  rw [e, zetaOfBatchTensor_eq_mainChallenges s₀ GoldilocksExt3.starkModel sys f b hp]
  exact unpinned_walk_zeta hNp hfslots s₀ hc b hs.1 _ _ hs.2 hp

/-- **The out-of-domain point read off the byte-level log is that of the field-level run**
(variable arity). -/
theorem byteZetaK_eq_zetaOfBatchTensorMulti (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (s₀ : Digest) {l st l' L} {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarM P key sys) s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarM P key sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : StrictAcceptsBatch P key sys l b)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y)
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hp : b.proofs[0]? = some proof) :
    byteZetaK key sys l b = zetaOfBatchTensorMulti s₀ GoldilocksExt3.starkModel sys f b := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props multiTail P key sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) h₁ h₂ h₃
    l st l' L f hr hco hb hb' hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [↓reduceIte] at hs
  have e : byteZetaK key sys l b =
      (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe
        (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys b.preamble).2.2
          (observeNat 0)) proof).zeta := by
    unfold byteZetaK; rw [hp]
  rw [e, zetaOfBatchTensorMulti_eq_mainChallenges s₀ GoldilocksExt3.starkModel sys f b hp]
  exact unpinnedM_walk_zeta hNp hfslots s₀ hc b hs.1 _ _ hs.2 hp

/-- **The transcript simulator of the grammar of a key is sound for the binary batch verifier of
its system.** -/
theorem fixedKeySound (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L b, Reach DigestWords.digestWords .v6Batch (unpinnedGrammar P key sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (unpinnedGrammar P key sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      StrictAcceptsBatch P key sys l b →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        batchTensorPrunedSpongeAccepts s₀ GoldilocksExt3.starkModel sys f b = true := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props binaryTail P key sys
  intro l st l' L b hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  unfold batchTensorPrunedSpongeAccepts batchTensorPrunedAccepts
  exact unpinned_walk hNp hfslots hslots s₀
    (PinnedSim.coupling_of (fslots := fslots) (slots := slots) (s₀ := s₀) h₁ h₂ h₃
      l st l' L f hr hco hb hb' hf) b hs.1 _ _ hs.2

/-- **The transcript simulator of the grammar of a key is sound for the variable-arity batch
verifier of its system.** -/
theorem fixedKeySoundM (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L b, Reach DigestWords.digestWords .v6Batch (unpinnedGrammarM P key sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (unpinnedGrammarM P key sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      StrictAcceptsBatch P key sys l b →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        batchTensorMultiArityPrunedSpongeAccepts s₀ GoldilocksExt3.starkModel sys f b = true := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props multiTail P key sys
  intro l st l' L b hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [↓reduceIte] at hs
  unfold batchTensorMultiArityPrunedSpongeAccepts batchTensorMultiArityPrunedAccepts
  exact unpinnedM_walk hNp hfslots hslots s₀
    (PinnedSim.coupling_of (fslots := fslots) (slots := slots) (s₀ := s₀) h₁ h₂ h₃
      l st l' L f hr hco hb hb' hf) b hs.1 _ _ hs.2

end Cryptix.CertiFRI.P3.UnpinnedWalkChals

/-! ## The extractor for a fixed key -/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed ByteFaithful UnpinnedWalk VerifyBytesPinnedKeyed
  VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedMultiKeyed VerifyBytesPinnedNoFixed IdealCoords
  TranscriptSim ExtractWords CommitOutputs UnpinnedWalkChals ChainCoupling
  VerifyBytesPinnedExtract
open Polynomial

/-- The number of field slots of the transcript simulator, `max 32 (fslotsBound sys 3)`, is
positive. -/
private theorem neZero_max32K (n : ℕ) : NeZero (max 32 n) := ⟨by omega⟩

attribute [local instance] neZero_max32K

/-- **The selected tuple of shard `0`, for a fixed key**: a member of the shard ball with
quotients, under the committed rows of the byte-level log, that opens to the values of `proof` at
the out-of-domain point read off the log, if there is one. -/
noncomputable def extractTupleK (key : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (b : Batch) (hdr : ShardHeader Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    ShardTuple sys hdr.active (fun c => w12 c + qwOf starkModel c) Fp3Model :=
  openSelect starkModel sys θ (byteRowsU sys l) hdr proof (byteZetaK key sys l b)

/-- **The byte-level extracted family of a batch, for a fixed key**: the `pre`, `main` and
`stage2` coordinates of the selected tuple of shard `0`, as a family over the pairs of the
preamble. -/
noncomputable def extractBytesKOf (key : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (b : Batch) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  match b.preamble.headers[0]?, b.proofs[0]? with
  | some hdr, some proof => oneShardTuple sys hdr
      (projShard12 starkModel sys (extractTupleK key sys θ l b hdr proof))
  | _, _ => fun _ _ _ => 0

/-- **The byte-level extractor for a fixed key**: from the byte-level log `l` and the proof bytes,
the extracted family of the decoded batch. -/
noncomputable def extractBytesK (key : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (proofBytes : ByteArray) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  extractBytesKOf key sys θ l (batchOf proofBytes)

/-- **The stage-1 tuple of the extraction for a fixed key is determined by the byte-level log and
the openings**: as `ExtractedStageOneUniqueBytesU`, with the out-of-domain point `byteZetaK`. -/
def ExtractedStageOneUniqueBytesK (key : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (b : Batch) : Prop :=
  ∃ (hdr : ShardHeader Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)),
    b.preamble.headers[0]? = some hdr ∧ b.proofs[0]? = some proof ∧
    InShardBall starkModel sys (byteRowsU sys l) hdr.active hdr.logDegrees
      hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
      (fun c => w12 c + qwOf starkModel c) (extractTupleK key sys θ l b hdr proof) ∧
    OpensTo starkModel sys hdr.active hdr.logDegrees proof (byteZetaK key sys l b)
      (extractTupleK key sys θ l b hdr proof) ∧
    ∀ U : ShardTuple sys hdr.active w01 Fp3Model,
      InShardBall starkModel sys (byteRowsU sys l) hdr.active hdr.logDegrees
        hdr.stage1Commit default default θ w01 U →
      (∀ i j, (U i j).eval (starkModel.ext.toModel (byteZetaK key sys l b)) =
        (projShard01 sys (projShard12 starkModel sys (extractTupleK key sys θ l b hdr proof))
          i j).eval (starkModel.ext.toModel (byteZetaK key sys l b))) →
      U = projShard01 sys (projShard12 starkModel sys (extractTupleK key sys θ l b hdr proof))

/-- The byte-level extraction for a fixed key is valid with balance in the field, in the form of
`OneShardFieldWitness`. -/
def ExtractedOneShardFieldValidBytesK (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (θ : ℝ) (l : Log ByteAns) (b : Batch) : Prop :=
  OneShardFieldWitness starkModel sys T b.preamble (extractBytesKOf key sys θ l b) ∧
    ExtractedStageOneUniqueBytesK key sys θ l b

/-- **The byte-level extraction for a fixed key witnesses the field statement of one shard**: the
extracted family is a `FieldWitness` of the preamble at the bounds of one shard (whose existence
is `OneShardStatementHoldsField`), and its stage-1 tuple is determined by the byte-level log and
the openings. -/
def ExtractedFieldValidBytesK (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (b : Batch) : Prop :=
  FieldWitness starkModel sys T (oneShardBounds sys B) b.preamble (extractBytesKOf key sys θ l b) ∧
    ExtractedStageOneUniqueBytesK key sys θ l b

/-- The extracted family of `ExtractedFieldValidBytesK` is `extractBytesK`. -/
theorem extractBytesK_eq (key : Key) (sys : System Goldilocks Digest) (θ : ℝ) (l : Log ByteAns)
    (proofBytes : ByteArray) :
    extractBytesK key sys θ l proofBytes = extractBytesKOf key sys θ l (batchOf proofBytes) :=
  rfl

/-! ## The deterministic core -/

section Core

variable {P : Profile} {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}

private theorem exists_ne_digestK (r : Digest) : ∃ v : Digest, v ≠ r := by
  have : Nontrivial Digest :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_digest]; norm_num)
  exact exists_ne r

/-- The oracle that answers the log and every other query with `v`. -/
private noncomputable def avoidK (l : Log ByteAns) (v : Digest) :
    DomainSep.KeyedInput → Digest :=
  fun x => (l.dlookup x).getD v

private theorem avoidK_agrees (l : Log ByteAns) (v : Digest) :
    ∀ x y, l.dlookup x = some y → avoidK l v x = y :=
  fun x y h => by simp [avoidK, h]

/-- A digest the Merkle hasher of the avoiding oracle outputs is the answer of a byte-level Merkle
entry of the log. -/
private theorem answer_of_isHashOutputK {l : Log ByteAns} {r v : Digest} (hv : v ≠ r)
    (h : IsHashOutput (baseHasherOf .v6Batch (avoidK l v)) r) :
    ∃ x, l.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q := by
  obtain ⟨x, hx, q, hq⟩ := exists_merkleQ_of_isHashOutput h
  refine ⟨x, ?_, q, hq⟩
  cases hlx : l.dlookup x with
  | none =>
    simp only [avoidK, hlx, Option.getD_none] at hx
    exact absurd hx hv
  | some y =>
    simp only [avoidK, hlx, Option.getD_some] at hx
    rw [hx]

/-- **From the facts of the field-level log to the byte-level extraction, for a fixed key.** The
committed rows of the field-level log `L''` and of the Merkle entries of the byte-level log agree
under the stage-1, stage-2 and quotient commitments of the proof and under the commitment to the
fixed traces of the system (`hrows`, `hc*`), and the out-of-domain points agree (`hz`): then every
member of the field-level ball that opens to the proof gives the byte-level extraction. -/
private theorem extractedOneShardFieldValidBytesK_of_facts {θ : ℝ} {lb : Log ByteAns}
    {L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {b : Batch} {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    {ζ : GoldilocksExt3}
    (hh : b.preamble.headers[0]? = some hdr) (hp : b.proofs[0]? = some proof)
    (hst1 : hdr.stage1Commit = proof.stage1Commit)
    (hz : byteZetaK key sys lb b = ζ)
    (hs1 : byteRowsU sys lb proof.stage1Commit =
      starkModel.baseRows (spongeCommittedRow L'') proof.stage1Commit)
    (hs2 : byteRowsU sys lb proof.stage2Commit =
      starkModel.baseRows (spongeCommittedRow L'') proof.stage2Commit)
    (hs3 : byteRowsU sys lb proof.quotientCommit =
      starkModel.baseRows (spongeCommittedRow L'') proof.quotientCommit)
    (h3 : ∀ root, sys.preprocessedCommit = some root →
      byteRowsU sys lb root = starkModel.baseRows (spongeCommittedRow L'') root)
    (hex : ∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L'')) hdr.active
        hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
        (fun c => w12 c + qwOf starkModel c) W ∧
      OpensTo starkModel sys hdr.active hdr.logDegrees proof ζ W)
    (hW : ∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L'')) hdr.active
        hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
        (fun c => w12 c + qwOf starkModel c) W →
      OpensTo starkModel sys hdr.active hdr.logDegrees proof ζ W →
      OneShardFieldWitness starkModel sys T b.preamble
          (oneShardTuple sys hdr (projShard12 starkModel sys W)) ∧
        ∀ U : ShardTuple sys hdr.active w01 Fp3Model,
          InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L'')) hdr.active
            hdr.logDegrees hdr.stage1Commit default default θ w01 U →
          (∀ i j, (U i j).eval (starkModel.ext.toModel ζ) =
            (projShard01 sys (projShard12 starkModel sys W) i j).eval
              (starkModel.ext.toModel ζ)) →
          U = projShard01 sys (projShard12 starkModel sys W)) :
    ExtractedOneShardFieldValidBytesK key sys T θ lb b := by
  have hs1' : byteRowsU sys lb hdr.stage1Commit =
      starkModel.baseRows (spongeCommittedRow L'') hdr.stage1Commit := by
    rw [hst1]; exact hs1
  have hball : ∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel sys (byteRowsU sys lb) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W ↔
        InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L'')) hdr.active
          hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W :=
    fun W => inShardBall_congr hs1' hs2 hs3 h3
  have hspec : InShardBall starkModel sys (byteRowsU sys lb) hdr.active hdr.logDegrees
        hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
        (fun c => w12 c + qwOf starkModel c) (extractTupleK key sys θ lb b hdr proof) ∧
      OpensTo starkModel sys hdr.active hdr.logDegrees proof (byteZetaK key sys lb b)
        (extractTupleK key sys θ lb b hdr proof) := by
    refine openSelect_spec ?_
    obtain ⟨W, hWb, hWo⟩ := hex
    refine ⟨W, (hball W).mpr hWb, ?_⟩
    rw [hz]; exact hWo
  obtain ⟨hWB, hWO⟩ := hspec
  have hWO' := hWO
  rw [hz] at hWO'
  obtain ⟨hwit, huniq⟩ := hW _ ((hball _).mp hWB) hWO'
  have hext : extractBytesKOf key sys θ lb b = oneShardTuple sys hdr
      (projShard12 starkModel sys (extractTupleK key sys θ lb b hdr proof)) := by
    unfold extractBytesKOf; rw [hh, hp]
  refine ⟨by rw [hext]; exact hwit, hdr, proof, hh, hp, hWB, hWO, fun U hU hev => ?_⟩
  refine huniq U ((inShardBall01_congr hs1' h3).mp hU) ?_
  rw [← hz]; exact hev

/-- **The deterministic core for a fixed key (binary folding).** In a state the transcript
simulator of the grammar of the key reaches, with a field-level log `L` that carries the
coordinate log and holds no query without a coordinate there, no bad entry in either log, a
byte-level log on which the batch check accepts `b`, and a final field-level log `L''` extending
`L` that is `GoodValidUSys`: for every oracle that agrees with `L''` and accepts, the byte-level
extraction is valid with balance in the field. -/
theorem extractedOneShardFieldValidBytesK_of_goodValid (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hqn : 0 < sys.fri.numQueries) (s₀ : Digest) {θ : ℝ} {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammar P key sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammar P key sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : StrictAcceptsBatch P key sys lb b)
    (f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : batchTensorPrunedSpongeAccepts s₀ starkModel sys f b = true)
    (hgood : GoodValidUSys s₀ starkModel sys T θ P.bounds.toBounds L'' b) :
    ExtractedOneShardFieldValidBytesK key sys T θ lb b := by
  obtain ⟨hnoHit, hall⟩ := hgood
  obtain ⟨hdr, proof, hh, hp, -, -, hst1, hex, hW⟩ := hall f hf hfacc
  have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y h =>
    hf x y (dlookup_of_prefix h hpre)
  have hz : byteZetaK key sys lb b = zetaOfBatchTensor s₀ starkModel sys f b :=
    byteZetaK_eq_zetaOfBatchTensor hma hNp (le_max_left _ _) s₀ hr hco hb hb' hacc f hfL hp
  have hlookL := spongeHashLookup_eq_merkleLogOf hr hco hkeys
  have hrowsL := spongeCommittedRow_merkleLogOf hr hco hkeys
  have hrows : ∀ r, (∃ x, lb.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q) →
      spongeCommittedRow L'' r =
        spongeCommittedRow (merkleLogOf (fslots := max 32 (fslotsBound sys 3))
          (slots := sys.fri.numQueries + 1) lb) r := by
    rintro r ⟨x, hx, q, hq⟩
    have h1 := (spongeHashLookup_merkleLogOf (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) lb q r).mpr ⟨x, hq, hx⟩
    have h2 : spongeHashLookup L q = some r := by rw [hlookL]; exact h1
    obtain ⟨t, rfl⟩ := hpre
    rw [spongeCommittedRow_append_of_present (present_of_dlookup_other h2) hnoHit, hrowsL]
  have hout : ∀ v,
      IsHashOutput (baseHasherOf .v6Batch (avoidK lb v)) proof.stage1Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidK lb v)) proof.stage2Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidK lb v)) proof.quotientCommit ∧
        ∀ c, sys.preprocessedCommit = some c →
          IsHashOutput (baseHasherOf .v6Batch (avoidK lb v)) c := by
    intro v
    have hs := hacc (avoidK lb v) (avoidK_agrees lb v)
    rw [hma, Bool.and_eq_true] at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    exact commitOutputs_of_verifyBatchTensor_of_getElem?
      (H₁ := baseHasherOf .v6Batch (avoidK lb v)) (H₂ := ext3HasherOf .v6Batch (avoidK lb v))
      (sys := sys) hqn hs.2 hp
  have hsame : ∀ r, (∀ v, IsHashOutput (baseHasherOf .v6Batch (avoidK lb v)) r) →
      byteRowsU sys lb r = starkModel.baseRows (spongeCommittedRow L'') r := by
    intro r hr'
    obtain ⟨v, hv⟩ := exists_ne_digestK r
    exact baseRows_congr _ (hrows r (answer_of_isHashOutputK hv (hr' v))).symm
  exact extractedOneShardFieldValidBytesK_of_facts hh hp hst1 hz
    (hsame _ fun v => (hout v).1) (hsame _ fun v => (hout v).2.1)
    (hsame _ fun v => (hout v).2.2.1)
    (fun root hroot => hsame _ fun v => (hout v).2.2.2 root hroot) hex hW

/-- **The deterministic core for a fixed key (variable arity).** As
`extractedOneShardFieldValidBytesK_of_goodValid`, for the variable-arity grammar and verifier and
a final field-level log that is `GoodValidUSysMulti`. -/
theorem extractedOneShardFieldValidBytesKM_of_goodValid (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hqn : 0 < sys.fri.numQueries) (s₀ : Digest) {θ : ℝ} {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarM P key sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarM P key sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : StrictAcceptsBatch P key sys lb b)
    (f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f b = true)
    (hgood : GoodValidUSysMulti s₀ starkModel sys T θ P.bounds.toBounds L'' b) :
    ExtractedOneShardFieldValidBytesK key sys T θ lb b := by
  obtain ⟨hnoHit, hall⟩ := hgood
  obtain ⟨hdr, proof, hh, hp, -, -, hst1, hex, hW⟩ := hall f hf hfacc
  have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y h =>
    hf x y (dlookup_of_prefix h hpre)
  have hz : byteZetaK key sys lb b = zetaOfBatchTensorMulti s₀ starkModel sys f b :=
    byteZetaK_eq_zetaOfBatchTensorMulti hma hNp (le_max_left _ _) s₀ hr hco hb hb' hacc f hfL hp
  have hlookL := spongeHashLookup_eq_merkleLogOf hr hco hkeys
  have hrowsL := spongeCommittedRow_merkleLogOf hr hco hkeys
  have hrows : ∀ r, (∃ x, lb.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q) →
      spongeCommittedRow L'' r =
        spongeCommittedRow (merkleLogOf (fslots := max 32 (fslotsBound sys 3))
          (slots := sys.fri.numQueries + 1) lb) r := by
    rintro r ⟨x, hx, q, hq⟩
    have h1 := (spongeHashLookup_merkleLogOf (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) lb q r).mpr ⟨x, hq, hx⟩
    have h2 : spongeHashLookup L q = some r := by rw [hlookL]; exact h1
    obtain ⟨t, rfl⟩ := hpre
    rw [spongeCommittedRow_append_of_present (present_of_dlookup_other h2) hnoHit, hrowsL]
  have hout : ∀ v,
      IsHashOutput (baseHasherOf .v6Batch (avoidK lb v)) proof.stage1Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidK lb v)) proof.stage2Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidK lb v)) proof.quotientCommit ∧
        ∀ c, sys.preprocessedCommit = some c →
          IsHashOutput (baseHasherOf .v6Batch (avoidK lb v)) c := by
    intro v
    have hs := hacc (avoidK lb v) (avoidK_agrees lb v)
    rw [hma, Bool.and_eq_true] at hs
    simp only [↓reduceIte] at hs
    exact commitOutputs_of_verifyBatchTensorMultiArity_of_getElem?
      (H₁ := baseHasherOf .v6Batch (avoidK lb v)) (H₂ := ext3HasherOf .v6Batch (avoidK lb v))
      (sys := sys) hqn hs.2 hp
  have hsame : ∀ r, (∀ v, IsHashOutput (baseHasherOf .v6Batch (avoidK lb v)) r) →
      byteRowsU sys lb r = starkModel.baseRows (spongeCommittedRow L'') r := by
    intro r hr'
    obtain ⟨v, hv⟩ := exists_ne_digestK r
    exact baseRows_congr _ (hrows r (answer_of_isHashOutputK hv (hr' v))).symm
  exact extractedOneShardFieldValidBytesK_of_facts hh hp hst1 hz
    (hsame _ fun v => (hout v).1) (hsame _ fun v => (hout v).2.1)
    (hsame _ fun v => (hout v).2.2.1)
    (fun root hroot => hsame _ fun v => (hout v).2.2.2 root hroot) hex hW

end Core

/-- A field witness of a preamble within the bounds, with a single header, is a `FieldWitness`
at the bounds of one shard; and the extraction of `ExtractedOneShardFieldValidBytesK` with these
facts is valid in the sense of `ExtractedFieldValidBytesK`. -/
theorem extractedFieldValidBytesK_of_oneShard {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {θ : ℝ} {l : Log ByteAns} {b : Batch}
    {hdr : ShardHeader Goldilocks Digest} (hpre : PreOk sys B.toBounds b.preamble)
    (hhdr : b.preamble.headers = #[hdr]) (h : ExtractedOneShardFieldValidBytesK key sys T θ l b) :
    ExtractedFieldValidBytesK key sys T B θ l b :=
  ⟨fieldWitness_of_oneShardFieldWitness hpre hhdr h.1, h.2⟩

/-! ## Knowledge soundness from the field-level bound -/

/-- **Knowledge soundness of the one-shard binary byte-level verifier for a key without fixed
traces, from the field-level bound.** For a key `k` fixed in advance and given to the adversary,
passing the wire and key checks and describing a system `sys` without preprocessed indices and
passing the numeric check at some list bound `L`, a binary one-shard profile with at least one
query: the probability that `verifyBytesOf` accepts `k` with the adversary's output while the
extraction (`ExtractedFieldValidBytesK` at agreement `θ`, for the empty fixed traces) is not
valid is at most
`(5 (Q + N) + SQ) ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`, whenever the
field-level binary verifier of `sys` has, for every adversary with at most `Q` queries of which at
most `Qs` squeeze, the bound
`(Qs + SQ) ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + SQ) ^ 2 / (2 |D|)`
on accepting while the final log is not `GoodValidUSys` (`hideal`). -/
theorem verifyBytesUnpinned_knowledge_noFixed_field_of_ideal {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {θ : ℝ} {L : ℕ}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hma : P.multiArity = false) (hqP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (_ : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A}
      {Q Qs : ℕ}, adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → Batch,
        prob (fun out l =>
            (∃ f : ∀ x, IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
              ¬ GoodValidUSys s₀ starkModel sys (emptyTrace sys) θ P.bounds.toBounds l
                (attempt out.1))
          (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest)) :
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
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatch P k sys
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, key', sys', -, -, -, hk', hs', hf', -⟩ := Profile.verifyBytesOf_batchCheck hacc
      rw [hdec] at hk'
      cases hk'
      rw [hks] at hs'
      cases hs'
      exact hf hf'
    · rw [prob_false, add_assoc]
      exact add_nonneg (add_nonneg (by positivity) (by positivity)) (hybridLoss_nonneg c N Q)
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqP
  let attempt : A → Batch := fun a => batchOf (output a).2.2
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammar P k sys) s₀
    (prefixDigest (unpinnedGrammar P k sys).initBytes)
    (fun f b => batchTensorPrunedSpongeAccepts s₀ starkModel sys f b)
    (StrictAcceptsBatch P k sys)
    (fixedKeySound hma hNp (le_max_left _ _) le_rfl s₀)
  let E : Log ByteAns → Batch → Prop := fun l b =>
    ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l b
  let attemptL : A × Log ByteAns → Batch := fun p => attempt p.1
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) ((A × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds (.pure a) attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    exact outcome_bind_pure_fst h₂
  have hmain := prob_byteExperiment_le_hybridLoss_log S hv hfaith (adv (encodeKey k))
    (hadv _) attempt E cont hcont
  have hQ := S.queryBound_adversaryLog hv.queryBound (hadv (encodeKey k)) attempt
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
      (unpinnedGrammar P k sys) s₀ s x) hv.queryBound (hadv (encodeKey k)) attempt
  have hideal' := hideal hf hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (adv (encodeKey k)) attempt).bind cont =
      batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds
        (S.adversaryLog verifyM (adv (encodeKey k)) attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesOf_batchCheck hacc
    rw [hdec] at hk'
    cases hk'
    rw [hks] at hs'
    cases hs'
    have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    show P.batchCheckOf k sys G (batchOf (output out.1).2.2) = true
    rw [hbo]
    exact hchk
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal')
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
  obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1) :=
    Profile.batchCovered_of_batchCheckOf (hV G0 hG0)
  refine ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot ?_⟩
  have hw' := extractedOneShardFieldValidBytesK_of_goodValid hma hNp hqn0 s₀ hr hco hkeys hb hb'
    hpre hAcc f hf' hfacc hg
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ := hg.2 f hf' hfacc
  exact extractedFieldValidBytesK_of_oneShard hpre' hhdr1 hw'

/-- **Knowledge soundness of the one-shard variable-arity byte-level verifier for a key without
fixed traces, from the field-level bound**: as
`verifyBytesUnpinned_knowledge_noFixed_field_of_ideal`, for a profile that folds with variable
arity, with the field-level bound of the variable-arity verifier of `sys` on
`GoodValidUSysMulti`. -/
theorem verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {θ : ℝ} {L : ℕ}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity) (hqP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A}
      {Q Qs : ℕ}, adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → Batch,
        prob (fun out l =>
            (∃ f : ∀ x, IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                  true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
              ¬ GoodValidUSysMulti s₀ starkModel sys (emptyTrace sys) θ P.bounds.toBounds l
                (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
            P.bounds.toBounds adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest)) :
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
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatch P k sys
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, key', sys', -, -, -, hk', hs', hf', -⟩ := Profile.verifyBytesOf_batchCheck hacc
      rw [hdec] at hk'
      cases hk'
      rw [hks] at hs'
      cases hs'
      exact hf hf'
    · rw [prob_false, add_assoc]
      exact add_nonneg (add_nonneg (by positivity) (by positivity)) (hybridLoss_nonneg c N Q)
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqP
  let attempt : A → Batch := fun a => batchOf (output a).2.2
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarM P k sys) s₀
    (prefixDigest (unpinnedGrammarM P k sys).initBytes)
    (fun f b => batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f b)
    (StrictAcceptsBatch P k sys)
    (fixedKeySoundM hma hNp (le_max_left _ _) le_rfl s₀)
  let E : Log ByteAns → Batch → Prop := fun l b =>
    ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l b
  let attemptL : A × Log ByteAns → Batch := fun p => attempt p.1
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) ((A × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP) P.bounds.toBounds
      (.pure a) attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    exact outcome_bind_pure_fst h₂
  have hmain := prob_byteExperiment_le_hybridLoss_log S hv hfaith (adv (encodeKey k))
    (hadv _) attempt E cont hcont
  have hQ := S.queryBound_adversaryLog hv.queryBound (hadv (encodeKey k)) attempt
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
      (unpinnedGrammarM P k sys) s₀ s x) hv.queryBound (hadv (encodeKey k)) attempt
  have hideal' := hideal hf hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (adv (encodeKey k)) attempt).bind cont =
      batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
        P.bounds.toBounds (S.adversaryLog verifyM (adv (encodeKey k)) attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesOf_batchCheck hacc
    rw [hdec] at hk'
    cases hk'
    rw [hks] at hs'
    cases hs'
    have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    show P.batchCheckOf k sys G (batchOf (output out.1).2.2) = true
    rw [hbo]
    exact hchk
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal')
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
  obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1) :=
    Profile.batchCovered_of_batchCheckOf (hV G0 hG0)
  refine ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot ?_⟩
  have hw' := extractedOneShardFieldValidBytesKM_of_goodValid hma hNp hqn0 s₀ hr hco hkeys hb hb'
    hpre hAcc f hf' hfacc hg
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ := hg.2 f hf' hfacc
  exact extractedFieldValidBytesK_of_oneShard hpre' hhdr1 hw'

/-! ## Knowledge soundness at the presets -/

/-- **Knowledge soundness of the one-shard byte-level verifier for keys without fixed traces, with
the field statement of one shard**, for binary profiles of one shard at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)` with at most 64 bits of commit-phase proof
of work: the hypotheses of `verifyBytes_oneShard_soundness_v6_569_noFixed_field`. The probability
that `verifyBytesOf` accepts the key `k`, given to the adversary, with the adversary's output
while the extraction at agreement `θ = 569 / 1024` is not valid (`ExtractedFieldValidBytesK` for
the empty fixed traces) is at most
`(5 (Q + N) + SQ) ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`,
`N = byteBatchQueries q 1`, `c = 12`: the bound of
`verifyBytes_oneShard_soundness_v6_569_noFixed_field`
with the per-round error `(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` in place of `(3 / 4) / 2 ^ 128`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (s₀ : Digest) :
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
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinned_knowledge_noFixed_field_of_ideal hw hck hks hma (by omega) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorSys_v6_569_all_sq s₀ sys (emptyTrace sys) P.bounds (by rw [hf]; exact hbl)
        (by rw [hf]; exact hqn) (by rw [hf]; exact hqpow) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide)
        (preprocessedIndices_getD_eq_none hnf) (le_max_right _ _) le_rfl
        (by rw [hf]; exact hcpow) (by rw [hf, hqpow]; norm_num) (by norm_num) hadv hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys without fixed traces, at
`FriParams.compact400KBBalanced`, with the field statement of one shard**: the hypotheses of
`verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field`.
The probability that `verifyBytesOf` accepts the key `k`, given to the adversary, with the
adversary's output while the extraction at agreement `θ = 77 / 256` is not valid
(`ExtractedFieldValidBytesK` for the empty fixed traces) is at most the bound of
`verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field` with the per-round error
`(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` in place of `(3 / 4) / 2 ^ 128`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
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
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal hw hck hks
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorSysMulti_compact400KBBalanced_all_sq s₀ sys (emptyTrace sys)
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (preprocessedIndices_getD_eq_none hnf)
        (le_max_right _ _) le_rfl (by norm_num) hadv hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys without fixed traces, at
`FriParams.ultraCompact400KBZk`, with the field statement of one shard**: the hypotheses of
`verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field`.
The probability that `verifyBytesOf` accepts the key `k`, given to the adversary, with the
adversary's output while the extraction at agreement `θ = 37 / 128` is not valid
(`ExtractedFieldValidBytesK` for the empty fixed traces) is at most the bound of
`verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field` with the per-round error
`(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` in place of `(3 / 4) / 2 ^ 128`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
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
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal hw hck hks
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorSysMulti_ultraCompact400KBZk_all_sq s₀ sys (emptyTrace sys)
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (preprocessedIndices_getD_eq_none hnf)
        (le_max_right _ _) le_rfl (by norm_num) hadv hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys without fixed traces, at
`FriParams.compact400KBFast`, with the field statement of one shard**: the hypotheses of
`verifyBytes_oneShard_soundness_ep1Fast_noFixed_field`.
The probability that `verifyBytesOf` accepts the key `k`, given to the adversary, with the
adversary's output while the extraction at agreement `θ = 79 / 256` is not valid
(`ExtractedFieldValidBytesK` for the empty fixed traces) is at most the bound of
`verifyBytes_oneShard_soundness_ep1Fast_noFixed_field` with the per-round error
`(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` in place of `(3 / 4) / 2 ^ 128`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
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
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal hw hck hks
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorSysMulti_compact400KBFast_all_sq s₀ sys (emptyTrace sys)
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (preprocessedIndices_getD_eq_none hnf)
        (le_max_right _ _) le_rfl (by norm_num) hadv hadvS attempt

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

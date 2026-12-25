import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedKeyed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ExtractOneShardAll
import CryptixProofs.CertiFRI.P3.ByteLinkHybridLog
import CryptixProofs.CertiFRI.P3.UnpinnedWalkChals
import CryptixProofs.CertiFRI.P3.ExtractWords
import CryptixProofs.CertiFRI.P3.CommitOutputsUnpinned
import CryptixProofs.CertiFRI.Exec.Stark.OneShardField

/-!
# Straight-line extraction for the one-shard byte-level verifier with a generated key

Knowledge soundness of `Profile.verifyBytes` without stage-1 pinning, for profiles of one shard
and keys generated from fixed traces inside the random-oracle experiment, under the hypotheses of
`verifyBytes_oneShard_soundness_v6_569_keyed` (`P3/VerifyBytesUnpinnedKeyed.lean`).

## The extractor

`extractBytesU k₀ sys θ l d proofBytes` reads the final byte-level log `l` of the experiment (key
generation, the adversary, the check), the digest `d` of the generated key and the proof bytes.
Nothing else: no rewinding, no answer outside `l`.

* **Words**: the byte-level Merkle entries of `l`, read as field-level Merkle entries with the same
  answers (`merkleLogOf`); the committed rows under a root are those its openings show
  (`byteRowsU`).
* **Out-of-domain point**: the `ζ` of shard `0` that the log-strict byte-level challenger samples
  from the `v6` initial state of the key `keyWith k₀ d` (`byteZeta`).
* **Selection**: `openSelect`, a member of the shard ball with quotients at agreement `θ`, under
  these rows and the stage-1, stage-2, quotient and fixed commitments, that takes the values the
  proof opens at `ζ`; its `pre`, `main` and `stage2` coordinates, read as a family over the pairs
  of the preamble (`oneShardTuple`).

## Proof

The transcript hybrid for events that read the byte-level log
(`ByteLinkHybrid.prob_byteExperiment_le_hybridLoss_log`) bounds the byte-level event by the
field-level event for the simulated adversary that also returns the byte-level log, in states the
simulator reaches with no bad entry in either log. There, against every field-level oracle `f`
that agrees with the final field-level log `L''` and accepts:

* the out-of-domain point read off the byte-level log is that of `f`
  (`byteZeta_eq_zetaOfBatchTensor`);
* the stage-1, stage-2 and quotient commitments of the proof, and the key's digest, are answers of
  byte-level Merkle entries: against the oracle that answers every query outside the log with a
  digest other than the commitment, the accepting checks hash to it
  (`commitOutputs_of_verifyBatchTensor`, `isHashOutput_root`). So they are digests of the
  field-level log `L` the simulated adversary leaves, and, without a joint hit in `L''`, the
  committed rows under them in `L''` are those of `L`, which are those of the byte-level Merkle
  entries (`ExtractWords`);
* so the shard balls, and the members opening to the proof, are the same on both sides, and every
  such member is a field witness with a unique stage-1 projection when the final field-level log
  is `GoodValidU` (`knowledge_tensorFixed_v6_569_all_sq`).

The selection by the openings charges the separation of the stage-1 ball at `ζ` to the round of
`ζ`, so the per-round error is `(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` where soundness has
`(3 / 4) / 2 ^ 128`.

## Results

* `byteRowsU`, `extractTupleU`, `extractBytesUOf`, `extractBytesU`: the byte-level extractor.
* `ExtractedStageOneUniqueBytesU`, `ExtractedValidBytesU`, `ExtractedFieldValidBytesU`,
  `ExtractedOneShardFieldValidBytesU`: validity.
* `extractedOneShardFieldValidBytesU_of_goodValid`, `extractedFieldValidBytesU_of_goodValid`,
  `extractedValidBytesU_of_goodValid`: the deterministic core.
* `verifyBytes_oneShard_knowledge_v6_569_keyed_unique`,
  `verifyBytes_oneShard_knowledge_v6_569_keyed`,
  `verifyBytes_oneShard_knowledge_v6_569_keyed_field`:
  **knowledge soundness**.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed ByteFaithful UnpinnedWalk VerifyBytesPinnedKeyed
  VerifyBytesUnpinnedKeyed IdealCoords TranscriptSim ExtractWords CommitOutputs UnpinnedWalkChals
  ChainCoupling VerifyBytesPinnedExtract
open Polynomial

/-- The number of field slots of the transcript simulator, `max 32 (fslotsBound sys 3)`, is
positive. -/
private theorem neZero_max32 (n : ℕ) : NeZero (max 32 n) := ⟨by omega⟩

attribute [local instance] neZero_max32

/-! ## The byte-level extractor -/

/-- The committed rows of the Merkle entries of the byte-level log `l`. -/
noncomputable abbrev byteRowsU (sys : System Goldilocks Digest) (l : Log ByteAns) :
    Compiled.Committed Fp3Model Digest :=
  starkModel.baseRows (spongeCommittedRow
    (merkleLogOf (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1) l))

/-- **The selected tuple of shard `0`**: a member of the shard ball with quotients, under the
committed rows of the byte-level log, that opens to the values of `proof` at the out-of-domain
point read off the log, if there is one. -/
noncomputable def extractTupleU (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (b : Batch) (hdr : ShardHeader Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    ShardTuple (sys.withFixedCommit d) hdr.active (fun c => w12 c + qwOf starkModel c) Fp3Model :=
  openSelect starkModel (sys.withFixedCommit d) θ (byteRowsU sys l) hdr proof
    (byteZeta k₀ sys l d b)

/-- **The byte-level extracted family of a batch**: the `pre`, `main` and `stage2` coordinates of
the selected tuple of shard `0`, as a family over the pairs of the preamble. -/
noncomputable def extractBytesUOf (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (b : Batch) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  match b.preamble.headers[0]?, b.proofs[0]? with
  | some hdr, some proof => oneShardTuple (sys.withFixedCommit d) hdr
      (projShard12 starkModel (sys.withFixedCommit d) (extractTupleU k₀ sys θ l d b hdr proof))
  | _, _ => fun _ _ _ => 0

/-- **The byte-level extractor**: from the byte-level log `l`, the digest `d` of the generated key
and the proof bytes, the extracted family of the decoded batch. -/
noncomputable def extractBytesU (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (proofBytes : ByteArray) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  extractBytesUOf k₀ sys θ l d (batchOf proofBytes)

/-! ## Validity -/

/-- **The stage-1 tuple of the extraction is determined by the byte-level log and the openings**:
the batch has a header and a proof of shard `0`, the selected tuple is in the shard ball with
quotients under the committed rows of the byte-level log and opens to the values of the proof at
the `ζ` read off the log, and its `pre` and `main` coordinates are the only member of the stage-1
ball, under the same rows, with their values at `ζ`. -/
def ExtractedStageOneUniqueBytesU (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (b : Batch) : Prop :=
  ∃ (hdr : ShardHeader Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)),
    b.preamble.headers[0]? = some hdr ∧ b.proofs[0]? = some proof ∧
    InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys l) hdr.active hdr.logDegrees
      hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
      (fun c => w12 c + qwOf starkModel c) (extractTupleU k₀ sys θ l d b hdr proof) ∧
    OpensTo starkModel (sys.withFixedCommit d) hdr.active hdr.logDegrees proof
      (byteZeta k₀ sys l d b) (extractTupleU k₀ sys θ l d b hdr proof) ∧
    ∀ U : ShardTuple (sys.withFixedCommit d) hdr.active w01 Fp3Model,
      InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys l) hdr.active hdr.logDegrees
        hdr.stage1Commit default default θ w01 U →
      (∀ i j, (U i j).eval (starkModel.ext.toModel (byteZeta k₀ sys l d b)) =
        (projShard01 (sys.withFixedCommit d) (projShard12 starkModel (sys.withFixedCommit d)
          (extractTupleU k₀ sys θ l d b hdr proof)) i j).eval
          (starkModel.ext.toModel (byteZeta k₀ sys l d b))) →
      U = projShard01 (sys.withFixedCommit d) (projShard12 starkModel (sys.withFixedCommit d)
        (extractTupleU k₀ sys θ l d b hdr proof))

/-- **The byte-level extraction is valid**: the extracted family witnesses the statement of one
shard (`StatementWitness` for `oneShardBounds`, whose existence is `OneShardStatementHolds`), and
its stage-1 tuple is determined by the byte-level log and the openings. -/
def ExtractedValidBytesU (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest) (b : Batch) : Prop :=
  StatementWitness starkModel sys T (oneShardBounds sys B) b.preamble
      (extractBytesUOf k₀ sys θ l d b) ∧
    ExtractedStageOneUniqueBytesU k₀ sys θ l d b

/-- **The byte-level extraction is valid with balance in the field**: the extracted family is a
field witness of the preamble (`OneShardFieldWitness`), and its stage-1 tuple is determined by the
byte-level log and the openings. -/
def ExtractedOneShardFieldValidBytesU (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (θ : ℝ) (l : Log ByteAns) (d : Digest) (b : Batch) : Prop :=
  OneShardFieldWitness starkModel sys T b.preamble (extractBytesUOf k₀ sys θ l d b) ∧
    ExtractedStageOneUniqueBytesU k₀ sys θ l d b

/-- **The byte-level extraction witnesses the field statement of one shard**: the extracted
family is a `FieldWitness` of the preamble at the bounds of one shard (`oneShardBounds`, whose
existence is `OneShardStatementHoldsField`), and its stage-1 tuple is determined by the byte-level
log and the openings. -/
def ExtractedFieldValidBytesU (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (b : Batch) : Prop :=
  FieldWitness starkModel sys T (oneShardBounds sys B) b.preamble
      (extractBytesUOf k₀ sys θ l d b) ∧
    ExtractedStageOneUniqueBytesU k₀ sys θ l d b

/-- **A field witness of a preamble of one shard within the bounds is a `FieldWitness` at the
bounds of one shard**: the sender bound follows from the constraints and the row budget. -/
theorem fieldWitness_of_oneShardFieldWitness {sys : System Goldilocks Digest} {B : BatchBounds}
    {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (hpre : PreOk sys B.toBounds pre) (hhdr : pre.headers = #[hdr])
    {T : FixedTrace Goldilocks}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X]}
    (hw : OneShardFieldWitness starkModel sys T pre w) :
    FieldWitness starkModel sys T (oneShardBounds sys B) pre w := by
  obtain ⟨hdeg, hfix, ⟨β, γ, acc0, accs, hfail⟩, hbal⟩ := hw
  exact ⟨hdeg, hfix, ⟨β, γ, acc0, accs, hfail⟩,
    senderBound_of_not_circCFail (preOk_oneShardBounds hpre hhdr)
      (rowBudgetOk_oneShardBounds hpre hhdr) hfail, hbal⟩

/-- The field statement of one shard holds when the extraction witnesses it. -/
theorem oneShardStatementHoldsField_of_extractedFieldValidBytesU {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {B : BatchBounds} {θ : ℝ}
    {l : Log ByteAns} {d : Digest} {b : Batch} (h : ExtractedFieldValidBytesU k₀ sys T B θ l d b) :
    OneShardStatementHoldsField starkModel sys T B b.preamble :=
  ⟨_, h.1⟩

/-- The extracted family of `ExtractedValidBytesU` is `extractBytesU`. -/
theorem extractBytesU_eq (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ) (l : Log ByteAns)
    (d : Digest) (proofBytes : ByteArray) :
    extractBytesU k₀ sys θ l d proofBytes = extractBytesUOf k₀ sys θ l d (batchOf proofBytes) :=
  rfl

/-! ## The deterministic core -/

section Core

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}

private theorem exists_ne_digestU (r : Digest) : ∃ v : Digest, v ≠ r := by
  have : Nontrivial Digest :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_digest]; norm_num)
  exact exists_ne r

/-- The oracle that answers the log and every other query with `v`. -/
private noncomputable def avoidU (l : Log ByteAns) (v : Digest) :
    DomainSep.KeyedInput → Digest :=
  fun x => (l.dlookup x).getD v

private theorem avoidU_agrees (l : Log ByteAns) (v : Digest) :
    ∀ x y, l.dlookup x = some y → avoidU l v x = y :=
  fun x y h => by simp [avoidU, h]

/-- A digest the Merkle hasher of the avoiding oracle outputs is the answer of a byte-level Merkle
entry of the log. -/
private theorem answer_of_isHashOutputU {l : Log ByteAns} {r v : Digest} (hv : v ≠ r)
    (h : IsHashOutput (baseHasherOf .v6Batch (avoidU l v)) r) :
    ∃ x, l.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q := by
  obtain ⟨x, hx, q, hq⟩ := exists_merkleQ_of_isHashOutput h
  refine ⟨x, ?_, q, hq⟩
  cases hlx : l.dlookup x with
  | none =>
    simp only [avoidU, hlx, Option.getD_none] at hx
    exact absurd hx hv
  | some y =>
    simp only [avoidU, hlx, Option.getD_some] at hx
    rw [hx]

/-- **The deterministic core, with balance in the field.** In a state the transcript simulator of
the family grammar reaches, with a field-level log `L` that carries the coordinate log and holds no
query without a coordinate there, no bad entry in either log, a byte-level log on which the check
accepts the attempt `(d, b)`, and a final field-level log `L''` extending `L` that is
`GoodValidU`: for every oracle that agrees with `L''` and accepts, the byte-level extraction is
valid with balance in the field. -/
theorem extractedOneShardFieldValidBytesU_of_goodValid (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hqn : 0 < sys.fri.numQueries) (s₀ : Digest) {θ : ℝ} {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {d : Digest} {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀ lb
      st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAcceptsBatch P k₀ sys T lb (d, b))
    (f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : tensorFixedAccepts s₀ starkModel sys T f (d, b) = true)
    (hgood : GoodValidU s₀ starkModel sys T θ P.bounds.toBounds L'' (d, b)) :
    ExtractedOneShardFieldValidBytesU k₀ sys T θ lb d b := by
  obtain ⟨hnoHit, hall⟩ := hgood
  obtain ⟨hdr, proof, hh, hp, -, -, hst1, hex, hW⟩ := hall f hf hfacc
  have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y h =>
    hf x y (dlookup_of_prefix h hpre)
  have hz : byteZeta k₀ sys lb d b =
      zetaOfBatchTensor s₀ starkModel (sys.withFixedCommit d) f b :=
    byteZeta_eq_zetaOfBatchTensor (T := T) (a := (d, b)) hma hNp (le_max_left _ _) s₀ hr hco hb
      hb' hacc f hfL hp
  have hlookL := spongeHashLookup_eq_merkleLogOf hr hco hkeys
  have hrowsL := spongeCommittedRow_merkleLogOf hr hco hkeys
  -- the committed rows under a digest answered by a byte-level Merkle entry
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
  -- the commitments of the proof and the key's digest are such digests
  have hout : ∀ v,
      IsHashOutput (baseHasherOf .v6Batch (avoidU lb v)) proof.stage1Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidU lb v)) proof.stage2Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidU lb v)) proof.quotientCommit := by
    intro v
    have hs := hacc.2 (avoidU lb v) (avoidU_agrees lb v)
    rw [hma, Bool.and_eq_true] at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨h₁, h₂, h₃, -⟩ := commitOutputs_of_verifyBatchTensor_of_getElem?
      (H₁ := baseHasherOf .v6Batch (avoidU lb v)) (H₂ := ext3HasherOf .v6Batch (avoidU lb v))
      (sys := sys.withFixedCommit d) hqn hs.2 hp
    exact ⟨h₁, h₂, h₃⟩
  have hc1 : ∃ x, lb.dlookup x = some proof.stage1Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestU proof.stage1Commit
    exact answer_of_isHashOutputU hv (hout v).1
  have hc2 : ∃ x, lb.dlookup x = some proof.stage2Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestU proof.stage2Commit
    exact answer_of_isHashOutputU hv (hout v).2.1
  have hc3 : ∃ x, lb.dlookup x = some proof.quotientCommit ∧
      ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestU proof.quotientCommit
    exact answer_of_isHashOutputU hv (hout v).2.2
  have hkeyD : ∃ x, lb.dlookup x = some d ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestU d
    have h : Cryptix.CertiFRI.Merkle.root (baseHasherOf .v6Batch (avoidU lb v))
        (fixedMatsF starkModel sys T) = d := hacc.1 (avoidU lb v) (avoidU_agrees lb v)
    refine answer_of_isHashOutputU hv ?_
    rw [← h]
    exact isHashOutput_root _ _
  -- the balls are the same under the two logs
  have h3 : ∀ root, (sys.withFixedCommit d).preprocessedCommit = some root →
      byteRowsU sys lb root = starkModel.baseRows (spongeCommittedRow L'') root := by
    intro root hroot
    cases hroot
    exact baseRows_congr _ (hrows d hkeyD).symm
  have hs1 : byteRowsU sys lb hdr.stage1Commit =
      starkModel.baseRows (spongeCommittedRow L'') hdr.stage1Commit := by
    rw [hst1]; exact baseRows_congr _ (hrows _ hc1).symm
  have hs2 : byteRowsU sys lb proof.stage2Commit =
      starkModel.baseRows (spongeCommittedRow L'') proof.stage2Commit :=
    baseRows_congr _ (hrows _ hc2).symm
  have hs3 : byteRowsU sys lb proof.quotientCommit =
      starkModel.baseRows (spongeCommittedRow L'') proof.quotientCommit :=
    baseRows_congr _ (hrows _ hc3).symm
  have hball : ∀ W : ShardTuple (sys.withFixedCommit d) hdr.active
      (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys lb) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W ↔
        InShardBall starkModel (sys.withFixedCommit d)
          (starkModel.baseRows (spongeCommittedRow L'')) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W :=
    fun W => inShardBall_congr hs1 hs2 hs3 h3
  -- the selected tuple is a member that opens to the proof
  have hspec : InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys lb) hdr.active
        hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
        (fun c => w12 c + qwOf starkModel c) (extractTupleU k₀ sys θ lb d b hdr proof) ∧
      OpensTo starkModel (sys.withFixedCommit d) hdr.active hdr.logDegrees proof
        (byteZeta k₀ sys lb d b) (extractTupleU k₀ sys θ lb d b hdr proof) := by
    refine openSelect_spec ?_
    obtain ⟨W, hWb, hWo⟩ := hex
    refine ⟨W, (hball W).mpr hWb, ?_⟩
    rw [hz]; exact hWo
  obtain ⟨hWB, hWO⟩ := hspec
  have hWO' := hWO
  rw [hz] at hWO'
  obtain ⟨hwit, huniq⟩ := hW _ ((hball _).mp hWB) hWO'
  have hext : extractBytesUOf k₀ sys θ lb d b = oneShardTuple (sys.withFixedCommit d) hdr
      (projShard12 starkModel (sys.withFixedCommit d)
        (extractTupleU k₀ sys θ lb d b hdr proof)) := by
    unfold extractBytesUOf; rw [hh, hp]
  refine ⟨by rw [hext]; exact hwit, hdr, proof, hh, hp, hWB, hWO, fun U hU hev => ?_⟩
  refine huniq U ((inShardBall01_congr hs1 h3).mp hU) ?_
  rw [← hz]; exact hev

/-- **The deterministic core.** Under the hypotheses of
`extractedOneShardFieldValidBytesU_of_goodValid`,
with the check of integer balance for one shard and claims and messages that pass `statementOk`,
the byte-level extraction is valid. -/
theorem extractedValidBytesU_of_goodValid (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hqn : 0 < sys.fri.numQueries)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true) (s₀ : Digest) {θ : ℝ}
    {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {d : Digest} {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀ lb
      st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAcceptsBatch P k₀ sys T lb (d, b))
    (f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : tensorFixedAccepts s₀ starkModel sys T f (d, b) = true)
    (hgood : GoodValidU s₀ starkModel sys T θ P.bounds.toBounds L'' (d, b))
    (hstmt : Model.statementOk sys (Model.preambleClaims b.preamble) b.preamble.messages = true) :
    ExtractedValidBytesU k₀ sys T P.bounds θ lb d b := by
  have hw := extractedOneShardFieldValidBytesU_of_goodValid hma hNp hqn s₀ hr hco hkeys hb hb'
    hpre hacc f hf hfacc hgood
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ := hgood.2 f hf hfacc
  have hpreS : PreOk sys P.bounds.toBounds b.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  have := fp3Model_charP
  exact ⟨statementWitness_of_fieldWitness hpreS hhdr1 hw.1 hkey hstmt, hw.2⟩

/-- **The deterministic core, with the field statement of one shard.** Under the hypotheses of
`extractedOneShardFieldValidBytesU_of_goodValid`, with no check on the key or on the claims and
messages, the extracted family is a `FieldWitness` of the decoded preamble at the bounds of one
shard, and its stage-1 tuple is determined by the byte-level log and the openings. -/
theorem extractedFieldValidBytesU_of_goodValid (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hqn : 0 < sys.fri.numQueries) (s₀ : Digest) {θ : ℝ} {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {d : Digest} {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀ lb
      st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAcceptsBatch P k₀ sys T lb (d, b))
    (f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : tensorFixedAccepts s₀ starkModel sys T f (d, b) = true)
    (hgood : GoodValidU s₀ starkModel sys T θ P.bounds.toBounds L'' (d, b)) :
    ExtractedFieldValidBytesU k₀ sys T P.bounds θ lb d b := by
  have hw := extractedOneShardFieldValidBytesU_of_goodValid hma hNp hqn s₀ hr hco hkeys hb hb'
    hpre hacc f hf hfacc hgood
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ := hgood.2 f hf hfacc
  have hpreS : PreOk sys P.bounds.toBounds b.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  exact ⟨fieldWitness_of_oneShardFieldWitness hpreS hhdr1 hw.1, hw.2⟩

end Core

/-! ## Knowledge soundness -/

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, with the stage-1 tuple determined by the byte-level log and the openings**, under the
hypotheses of `verifyBytes_oneShard_soundness_v6_569_keyed`.

There is a computation of the byte-level check such that, for every byte-level adversary with at
most `Q` queries on the bytes of every key, outputting claims, messages and a proof: in the
experiment that generates the key from `T` by oracle queries, runs the adversary on its bytes and
then the check, the probability that `verifyBytesOf` accepts the generated key with the
adversary's output, against an oracle agreeing with the final log, while the extraction from the
final byte-level log, the digest of the generated key and the proof (`ExtractedValidBytesU`) does
not witness the statement of one shard of the decoded preamble, or its stage-1 tuple is not the
only member of the stage-1 ball under the byte-level log with its values at the `ζ` read off the
log, is at most
`(5 M₀ + shardQ) ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (c M₀ + shardQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`,
`N = byteBatchQueries q 1`, `M₀ = (N_T + Q) + (N_T + N)`, `c = 12`: the bound of
`verifyBytes_oneShard_soundness_v6_569_keyed` with the per-round error
`(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` in place of `(3 / 4) / 2 ^ 128`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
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
              ¬ ExtractedValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatch P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hqn0 : 0 < sys.fri.numQueries := by omega
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes)
    (fun f a => tensorFixedAccepts s₀ starkModel sys T f a)
    (FixedAcceptsBatch P k₀ sys T)
    (fixedBatchSound P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    Model.statementOk sys (Model.preambleClaims a.2.preamble) a.2.preamble.messages = true ∧
      ¬ ExtractedValidBytesU k₀ sys T P.bounds (569 / 1024) l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × Batch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds (.pure a) attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss_log S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E cont hcont
  have hQ := S.queryBound_adversaryLog hv.queryBound hadvK attempt
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
      (unpinnedGrammarFam binaryTail P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal := knowledge_tensorFixed_v6_569_all_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hnum hT hshards1 (by rw [Key.toSystem_maxLogDegree hks, hbl']; decide) (le_max_right _ _) le_rfl hcpow' (by rw [hqpow']; norm_num)
    (by norm_num) hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL :=
    bind_batchExperimentTensorFixed s₀ sys T _ _ attemptL
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [← hcl, ← hml, batchClaims_eq, statementOk_withFixedCommit] at h
      exact h
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal)
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hst, hnot⟩ := hE
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1).2 := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    have h := hV G0 hG0
    simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
    exact Profile.batchCovered_of_batchCheckOf h.2
  exact ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot (extractedValidBytesU_of_goodValid hma hNp hqn0
    hkey s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg hst)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces**: under the hypotheses of `verifyBytes_oneShard_soundness_v6_569_keyed`, the probability
that `verifyBytesOf` accepts the generated key with the adversary's output while the family
extracted from the final byte-level log, the digest of the generated key and the proof bytes
(`extractBytesU` at `θ = 569 / 1024`) does not witness the statement of one shard of the decoded
preamble (`StatementWitness` for `oneShardBounds`) is at most the bound of
`verifyBytes_oneShard_knowledge_v6_569_keyed_unique`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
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
              ¬ StatementWitness starkModel sys T (oneShardBounds sys P.bounds)
                (batchOf (output out.1.2).2.2).preamble
                (extractBytesU k₀ sys (569 / 1024) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_v6_569_keyed_unique hw hck hks hT
    hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, with balance in the field**: the hypotheses of
`verifyBytes_oneShard_knowledge_v6_569_keyed_unique` without the check of integer balance and
without the statement checks of the profile. The probability that `verifyBytesOf` accepts the
generated key with the adversary's output while the extraction is not valid with balance in the
field (`ExtractedFieldValidBytesU`: the extracted family is a `FieldWitness` of the decoded
preamble at the bounds of one shard, so `OneShardStatementHoldsField` holds, and its stage-1
tuple is determined by the byte-level log and the openings) is at most
the same bound. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (s₀ : Digest) :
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
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatch P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hqn0 : 0 < sys.fri.numQueries := by omega
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes)
    (fun f a => tensorFixedAccepts s₀ starkModel sys T f a)
    (FixedAcceptsBatch P k₀ sys T)
    (fixedBatchSound P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (569 / 1024) l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × Batch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds (.pure a) attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss_log S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E cont hcont
  have hQ := S.queryBound_adversaryLog hv.queryBound hadvK attempt
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
      (unpinnedGrammarFam binaryTail P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal := knowledge_tensorFixed_v6_569_all_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hnum hT hshards1 (by rw [Key.toSystem_maxLogDegree hks, hbl']; decide) (le_max_right _ _) le_rfl hcpow' (by rw [hqpow']; norm_num)
    (by norm_num) hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL :=
    bind_batchExperimentTensorFixed s₀ sys T _ _ attemptL
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -⟩ := fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
      (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal)
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1).2 := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    have h := hV G0 hG0
    simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
    exact Profile.batchCovered_of_batchCheckOf h.2
  exact ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot (extractedFieldValidBytesU_of_goodValid hma hNp
    hqn0 s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg)⟩

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

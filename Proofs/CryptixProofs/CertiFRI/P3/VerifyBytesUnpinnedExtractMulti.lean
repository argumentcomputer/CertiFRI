import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtract
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ExtractOneShardAllMulti
import CryptixProofs.CertiFRI.P3.UnpinnedWalkChalsMulti
import CryptixProofs.CertiFRI.P3.CommitOutputsUnpinnedMulti

/-!
# Straight-line extraction for the one-shard variable-arity byte-level verifier

The variable-arity counterpart of `P3/VerifyBytesUnpinnedExtract.lean`: knowledge soundness of
`Profile.verifyBytes` without stage-1 pinning, for profiles of one shard that fold with variable
arity (`Profile.multiArity`), with keys generated from fixed traces inside the random-oracle
experiment, at the two `EP1` presets `FriParams.compact400KBBalanced` and
`FriParams.ultraCompact400KBZk`.

## The extractor

The extractor and the validity predicates are those of the binary verifier (`extractBytesU`,
`ExtractedFieldValidBytesU`, `ExtractedValidBytesU`): the rounds up to the out-of-domain point `ζ`
of shard `0` do not depend on the folding arity, so `byteZeta` reads the same `ζ`, and the shard
ball, its rows and the openings are those of the proof.

## Proof

As for the binary verifier, with the variable-arity grammar (`unpinnedGrammarFam multiTail`), the
`ζ` of the variable-arity walk (`byteZeta_eq_zetaOfBatchTensorMulti`), the commitments opened by the
variable-arity input checks (`commitOutputs_of_verifyBatchTensorMultiArity_of_getElem?`) and the
field-level form `GoodValidUMulti` (`Exec/Stark/ExtractOneShardAllMulti.lean`). The selection by
the openings charges the separation of the stage-1 ball at `ζ` to the round of `ζ`, so the
per-round error is `(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` where soundness has `(3 / 4) / 2 ^ 128`.

## Results

* `extractedOneShardFieldValidBytesUM_of_goodValid`, `extractedFieldValidBytesUM_of_goodValid`,
  `extractedValidBytesUM_of_goodValid`: the deterministic core.
* `verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal`,
  `verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal`: the byte-level bounds from the
  field-level bound of `GoodValidUMulti`.
* `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field`,
  `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique`,
  `verifyBytes_oneShard_knowledge_ep1Balanced_keyed`, and the same for `ep1UltraZk`:
  **knowledge soundness at the two `EP1` presets**.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed ByteFaithful UnpinnedWalk VerifyBytesPinnedKeyed
  VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedMultiKeyed IdealCoords TranscriptSim ExtractWords
  CommitOutputs UnpinnedWalkChals ChainCoupling VerifyBytesPinnedExtract
open Polynomial

/-- The number of field slots of the transcript simulator, `max 32 (fslotsBound sys 3)`, is
positive. -/
private theorem neZero_max32M (n : ℕ) : NeZero (max 32 n) := ⟨by omega⟩

attribute [local instance] neZero_max32M

/-! ## The deterministic core -/

section Core

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}

private theorem exists_ne_digestUM (r : Digest) : ∃ v : Digest, v ≠ r := by
  have : Nontrivial Digest :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_digest]; norm_num)
  exact exists_ne r

/-- The oracle that answers the log and every other query with `v`. -/
private noncomputable def avoidUM (l : Log ByteAns) (v : Digest) :
    DomainSep.KeyedInput → Digest :=
  fun x => (l.dlookup x).getD v

private theorem avoidUM_agrees (l : Log ByteAns) (v : Digest) :
    ∀ x y, l.dlookup x = some y → avoidUM l v x = y :=
  fun x y h => by simp [avoidUM, h]

/-- A digest the Merkle hasher of the avoiding oracle outputs is the answer of a byte-level Merkle
entry of the log. -/
private theorem answer_of_isHashOutputUM {l : Log ByteAns} {r v : Digest} (hv : v ≠ r)
    (h : IsHashOutput (baseHasherOf .v6Batch (avoidUM l v)) r) :
    ∃ x, l.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q := by
  obtain ⟨x, hx, q, hq⟩ := exists_merkleQ_of_isHashOutput h
  refine ⟨x, ?_, q, hq⟩
  cases hlx : l.dlookup x with
  | none =>
    simp only [avoidUM, hlx, Option.getD_none] at hx
    exact absurd hx hv
  | some y =>
    simp only [avoidUM, hlx, Option.getD_some] at hx
    rw [hx]

/-- **The deterministic core, with balance in the field.** In a state the transcript simulator of
the family grammar reaches, with a field-level log `L` that carries the coordinate log and holds no
query without a coordinate there, no bad entry in either log, a byte-level log on which the check
accepts the attempt `(d, b)`, and a final field-level log `L''` extending `L` that is
`GoodValidUMulti`: for every oracle that agrees with `L''` and accepts, the byte-level extraction is
valid with balance in the field. -/
theorem extractedOneShardFieldValidBytesUM_of_goodValid (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hqn : 0 < sys.fri.numQueries) (s₀ : Digest) {θ : ℝ} {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {d : Digest} {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀ lb
      st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAcceptsBatch P k₀ sys T lb (d, b))
    (f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : tensorFixedMultiAccepts s₀ starkModel sys T f (d, b) = true)
    (hgood : GoodValidUMulti s₀ starkModel sys T θ P.bounds.toBounds L'' (d, b)) :
    ExtractedOneShardFieldValidBytesU k₀ sys T θ lb d b := by
  obtain ⟨hnoHit, hall⟩ := hgood
  obtain ⟨hdr, proof, hh, hp, -, -, hst1, hex, hW⟩ := hall f hf hfacc
  have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y h =>
    hf x y (dlookup_of_prefix h hpre)
  have hz : byteZeta k₀ sys lb d b =
      zetaOfBatchTensorMulti s₀ starkModel (sys.withFixedCommit d) f b :=
    byteZeta_eq_zetaOfBatchTensorMulti (T := T) (a := (d, b)) hma hNp (le_max_left _ _) s₀ hr hco hb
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
      IsHashOutput (baseHasherOf .v6Batch (avoidUM lb v)) proof.stage1Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidUM lb v)) proof.stage2Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidUM lb v)) proof.quotientCommit := by
    intro v
    have hs := hacc.2 (avoidUM lb v) (avoidUM_agrees lb v)
    rw [hma, Bool.and_eq_true] at hs
    simp only [↓reduceIte] at hs
    obtain ⟨h₁, h₂, h₃, -⟩ := commitOutputs_of_verifyBatchTensorMultiArity_of_getElem?
      (H₁ := baseHasherOf .v6Batch (avoidUM lb v)) (H₂ := ext3HasherOf .v6Batch (avoidUM lb v))
      (sys := sys.withFixedCommit d) hqn hs.2 hp
    exact ⟨h₁, h₂, h₃⟩
  have hc1 : ∃ x, lb.dlookup x = some proof.stage1Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestUM proof.stage1Commit
    exact answer_of_isHashOutputUM hv (hout v).1
  have hc2 : ∃ x, lb.dlookup x = some proof.stage2Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestUM proof.stage2Commit
    exact answer_of_isHashOutputUM hv (hout v).2.1
  have hc3 : ∃ x, lb.dlookup x = some proof.quotientCommit ∧
      ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestUM proof.quotientCommit
    exact answer_of_isHashOutputUM hv (hout v).2.2
  have hkeyD : ∃ x, lb.dlookup x = some d ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestUM d
    have h : Cryptix.CertiFRI.Merkle.root (baseHasherOf .v6Batch (avoidUM lb v))
        (fixedMatsF starkModel sys T) = d := hacc.1 (avoidUM lb v) (avoidUM_agrees lb v)
    refine answer_of_isHashOutputUM hv ?_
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
`extractedOneShardFieldValidBytesUM_of_goodValid`,
with the check of integer balance for one shard and claims and messages that pass `statementOk`,
the byte-level extraction is valid. -/
theorem extractedValidBytesUM_of_goodValid (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hqn : 0 < sys.fri.numQueries)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true) (s₀ : Digest) {θ : ℝ}
    {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {d : Digest} {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀ lb
      st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAcceptsBatch P k₀ sys T lb (d, b))
    (f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : tensorFixedMultiAccepts s₀ starkModel sys T f (d, b) = true)
    (hgood : GoodValidUMulti s₀ starkModel sys T θ P.bounds.toBounds L'' (d, b))
    (hstmt : Model.statementOk sys (Model.preambleClaims b.preamble) b.preamble.messages = true) :
    ExtractedValidBytesU k₀ sys T P.bounds θ lb d b := by
  have hw := extractedOneShardFieldValidBytesUM_of_goodValid hma hNp hqn s₀ hr hco hkeys hb hb'
    hpre hacc f hf hfacc hgood
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ := hgood.2 f hf hfacc
  have hpreS : PreOk sys P.bounds.toBounds b.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  have := fp3Model_charP
  exact ⟨statementWitness_of_fieldWitness hpreS hhdr1 hw.1 hkey hstmt, hw.2⟩

/-- **The deterministic core, with the field statement of one shard.** Under the hypotheses of
`extractedOneShardFieldValidBytesUM_of_goodValid`, with no check on the key or on the claims and
messages, the extracted family is a `FieldWitness` of the decoded preamble at the bounds of one
shard, and its stage-1 tuple is determined by the byte-level log and the openings. -/
theorem extractedFieldValidBytesUM_of_goodValid (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hqn : 0 < sys.fri.numQueries) (s₀ : Digest) {θ : ℝ} {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {d : Digest} {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀ lb
      st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAcceptsBatch P k₀ sys T lb (d, b))
    (f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : tensorFixedMultiAccepts s₀ starkModel sys T f (d, b) = true)
    (hgood : GoodValidUMulti s₀ starkModel sys T θ P.bounds.toBounds L'' (d, b)) :
    ExtractedFieldValidBytesU k₀ sys T P.bounds θ lb d b := by
  have hw := extractedOneShardFieldValidBytesUM_of_goodValid hma hNp hqn s₀ hr hco hkeys hb hb'
    hpre hacc f hf hfacc hgood
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ := hgood.2 f hf hfacc
  have hpreS : PreOk sys P.bounds.toBounds b.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  exact ⟨fieldWitness_of_oneShardFieldWitness hpreS hhdr1 hw.1, hw.2⟩

end Core

/-! ## Knowledge soundness from the field-level bound -/

/-- **Knowledge soundness of the one-shard variable-arity byte-level verifier for generated keys,
with the field statement of one shard, from the field-level bound.** For a one-shard profile that
folds with variable arity, with at least one query, a template key passing the wire and key
checks, and a system passing the numeric check at some list bound `L`: the probability that
`verifyBytesOf` accepts the generated key with the adversary's output while the extraction is not
valid (`ExtractedFieldValidBytesU` at agreement `θ`) is at most
`(5 M₀ + SQ) ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`, whenever the field-level
variable-arity verifier for keys generated from `T` has, for every adversary with at most `Q`
queries of which at most `Qs` squeeze, the bound
`(Qs + SQ) ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + SQ + N_T) ^ 2 / (2 |D|)` on accepting while
the final log is not `GoodValidUMulti` (`hideal`, needed only when the FRI parameters of the key
are those of the profile). -/
theorem verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ} {θ : ℝ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity) (hqP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × Batch,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
              ¬ GoodValidUMulti s₀ starkModel sys T θ P.bounds.toBounds l (attempt out.1))
          (batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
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
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds θ l out.1.1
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
  have hdec := decodeKey_keyWith hw hck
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
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqP
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes)
    (fun f a => tensorFixedMultiAccepts s₀ starkModel sys T f a)
    (FixedAcceptsBatch P k₀ sys T)
    (fixedBatchSoundM P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds θ l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × Batch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attemptL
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
      (unpinnedGrammarFam multiTail P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal' := hideal hf hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -⟩ := fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
      (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal')
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1).2 := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    have h := hV G0 hG0
    simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
    exact Profile.batchCovered_of_batchCheckOf h.2
  exact ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot (extractedFieldValidBytesUM_of_goodValid hma hNp
    hqn0 s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg)⟩

/-- **Knowledge soundness of the one-shard variable-arity byte-level verifier for generated keys,
from the field-level bound.** The hypotheses of
`verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal`, with the check of integer balance for
one shard and the statement checks of the profile: the probability that `verifyBytesOf` accepts
the generated key with the adversary's output while the extraction does not witness the statement
of one shard or its stage-1 tuple is not determined by the byte-level log and the openings
(`ExtractedValidBytesU` at agreement `θ`) is at most the same bound. -/
theorem verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ} {θ : ℝ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity) (hqP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × Batch,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
              ¬ GoodValidUMulti s₀ starkModel sys T θ P.bounds.toBounds l (attempt out.1))
          (batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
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
              ¬ ExtractedValidBytesU k₀ sys T P.bounds θ l out.1.1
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
  have hdec := decodeKey_keyWith hw hck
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
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqP
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes)
    (fun f a => tensorFixedMultiAccepts s₀ starkModel sys T f a)
    (FixedAcceptsBatch P k₀ sys T)
    (fixedBatchSoundM P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    Model.statementOk sys (Model.preambleClaims a.2.preamble) a.2.preamble.messages = true ∧
      ¬ ExtractedValidBytesU k₀ sys T P.bounds θ l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × Batch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attemptL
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
      (unpinnedGrammarFam multiTail P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal' := hideal hf hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL := rfl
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
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal')
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hst, hnot⟩ := hE
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1).2 := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    have h := hV G0 hG0
    simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
    exact Profile.batchCovered_of_batchCheckOf h.2
  exact ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot (extractedValidBytesUM_of_goodValid hma hNp hqn0
    hkey s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg hst)⟩

/-! ## The `EP1` presets -/

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBBalanced`, with the field statement of one shard**: the
hypotheses of
`verifyBytes_oneShard_soundness_ep1Balanced_keyed_field`, the field form of
`verifyBytes_oneShard_soundness_ep1Balanced_keyed` (no check of integer balance, no statement
checks of the profile). The probability that `verifyBytesOf` accepts the generated
key with the adversary's output while the extraction at agreement `θ = 77 / 256` is not valid
(`ExtractedFieldValidBytesU`: the extracted family is a `FieldWitness` of the decoded preamble at
the bounds of one shard, so `OneShardStatementHoldsField` holds, and its stage-1 tuple is
determined by the byte-level log and the openings) is at most
`(5 M₀ + SQ) ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`,
`N = byteBatchQueries q 1`, `M₀ = (N_T + Q) + (N_T + N)`, `c = 12`: the bound of
`verifyBytes_oneShard_soundness_ep1Balanced_keyed` with the per-round error
`(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` in place of `(3 / 4) / 2 ^ 128`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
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
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_compact400KBBalanced_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl (by norm_num) hadv
        hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBBalanced`, with the stage-1 tuple determined by the byte-level
log and the openings**,
under the hypotheses of `verifyBytes_oneShard_soundness_ep1Balanced_keyed`: the probability that
`verifyBytesOf` accepts the generated key with the adversary's output while the extraction at
agreement `θ = 77 / 256` does not witness the statement of one shard of the decoded preamble, or its
stage-1 tuple is not the only member of the stage-1 ball under the byte-level log with its values
at the `ζ` read off the log (`ExtractedValidBytesU`), is at most the bound of
`verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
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
              ¬ ExtractedValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) (by rw [hfri]; decide)
    hnum hkey hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_compact400KBBalanced_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl (by norm_num) hadv
        hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBBalanced`**: under the hypotheses of
`verifyBytes_oneShard_soundness_ep1Balanced_keyed`,
the probability that `verifyBytesOf` accepts the generated key with the adversary's output while
the family extracted from the final byte-level log, the digest of the generated key and the proof
bytes (`extractBytesU` at `θ = 77 / 256`) does not witness the statement of one shard of the decoded
preamble (`StatementWitness` for `oneShardBounds`) is at most the bound of
`verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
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
                (extractBytesU k₀ sys (77 / 256) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique hw hck hks hT
    hshards1 hfri hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at the FRI parameters of `FriParams.ultraCompact400KBZk`, with the field statement of
one shard**: the
hypotheses of
`verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field`, the field form of
`verifyBytes_oneShard_soundness_ep1UltraZk_keyed` (no check of integer balance, no statement
checks of the profile). The probability that `verifyBytesOf` accepts the generated
key with the adversary's output while the extraction at agreement `θ = 37 / 128` is not valid
(`ExtractedFieldValidBytesU`: the extracted family is a `FieldWitness` of the decoded preamble at
the bounds of one shard, so `OneShardStatementHoldsField` holds, and its stage-1 tuple is
determined by the byte-level log and the openings) is at most
`(5 M₀ + SQ) ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`,
`N = byteBatchQueries q 1`, `M₀ = (N_T + Q) + (N_T + N)`, `c = 12`: the bound of
`verifyBytes_oneShard_soundness_ep1UltraZk_keyed` with the per-round error
`(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` in place of `(3 / 4) / 2 ^ 128`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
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
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_ultraCompact400KBZk_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl (by norm_num) hadv
        hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at the FRI parameters of `FriParams.ultraCompact400KBZk`, with the stage-1 tuple
determined by the byte-level
log and the openings**,
under the hypotheses of `verifyBytes_oneShard_soundness_ep1UltraZk_keyed`: the probability that
`verifyBytesOf` accepts the generated key with the adversary's output while the extraction at
agreement `θ = 37 / 128` does not witness the statement of one shard of the decoded preamble, or its
stage-1 tuple is not the only member of the stage-1 ball under the byte-level log with its values
at the `ζ` read off the log (`ExtractedValidBytesU`), is at most the bound of
`verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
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
              ¬ ExtractedValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) (by rw [hfri]; decide)
    hnum hkey hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_ultraCompact400KBZk_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl (by norm_num) hadv
        hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at the FRI parameters of `FriParams.ultraCompact400KBZk`**: under the hypotheses of
`verifyBytes_oneShard_soundness_ep1UltraZk_keyed`,
the probability that `verifyBytesOf` accepts the generated key with the adversary's output while
the family extracted from the final byte-level log, the digest of the generated key and the proof
bytes (`extractBytesU` at `θ = 37 / 128`) does not witness the statement of one shard of the decoded
preamble (`StatementWitness` for `oneShardBounds`) is at most the bound of
`verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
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
                (extractBytesU k₀ sys (37 / 128) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique hw hck hks hT
    hshards1 hfri hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedExtractMultiField

/-!
# Straight-line extraction with balance in the field for the variable-arity byte-level verifier

The theorems of `P3/VerifyBytesPinnedExtractMulti.lean` conclude with `StatementWitness`, whose
lookup balance is over the integers, and need the key check `balanceKeyOk` and the statement
checks of the profile (`P.statementChecks`), which keys with one lookup tag at several arities
fail. The theorems of this file bound the same experiment, with the same extractor `extractBytes`
and the same bound, without either check, on the event that the extracted family is not a
witness with lookup balance in the field (`FieldWitness`, `Exec/Stark/StatementField.lean`).

The proof is that of `P3/VerifyBytesPinnedExtractMulti.lean` with `GoodValidField`
(`Exec/Stark/ExtractPinnedField.lean`) in place of `GoodValid`: the deterministic core reads the
validity of the candidate families only through the predicate the field-level theorem provides.

`Profile.verifyBytesPinned` rejects every hiding profile: the `ultraCompact400KBZk` theorems are
about the ordinary (non-hiding) proof shape.

## Results

* `ExtractedValidBytesField`: the extracted family is a `FieldWitness` and its stage-1 tuples are
  the only pinned members of their stage-1 balls under the byte-level log.
* `extractedValidBytesFieldM_of_goodValidField_of_chals`,
  `extractedValidBytesFieldM_of_goodValidField`: the deterministic core.
* `verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal`: the byte-level bound from the
  field-level `GoodValidField` bound.
* `verifyBytesPinned_knowledgeField_{ep1Balanced,ep1UltraZk}_keyed_checked{_unique,}`: the two
  `EP1` instances.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteFaithful VerifyBytesPinnedKeyed VerifyBytesPinnedExtract IdealCoords
  TranscriptSim ExtractWords CommitOutputs PinnedWalkMultiChals PinnedWalkMulti
  VerifyBytesPinnedMultiKeyed ChainCoupling
open Polynomial

/-- **The byte-level extracted family is a valid field witness** for the log `l`, the key digest
`d` and the pinned batch `pb`: `ExtractedValidBytes` with `FieldWitness` in place of
`StatementWitness`. -/
def ExtractedValidBytesField (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (pb : PinnedBatch) : Prop :=
  FieldWitness starkModel sys T B pb.batch.preamble
      (pinnedSelect starkModel (sys.withFixedCommit d)
        (starkModel.baseRows
          (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l)))
        θ pb.batch.proofs pb.pinned (byteChals k₀ sys l d pb).1 (byteChals k₀ sys l d pb).2.1
        (byteChals k₀ sys l d pb).2.2 pb.batch.preamble) ∧
    StageOneUnique starkModel (sys.withFixedCommit d) θ
      (starkModel.baseRows
        (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l)))
      pb.batch.preamble (starkModel.ext.toModel (byteChals k₀ sys l d pb).1)
      (batchPinVals starkModel pb.pinned)
      (pinnedSelect starkModel (sys.withFixedCommit d)
        (starkModel.baseRows
          (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l)))
        θ pb.batch.proofs pb.pinned (byteChals k₀ sys l d pb).1 (byteChals k₀ sys l d pb).2.1
        (byteChals k₀ sys l d pb).2.2 pb.batch.preamble)

section CoreField

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}

private theorem exists_ne_digest (r : Digest) : ∃ v : Digest, v ≠ r := by
  have : Nontrivial Digest :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_digest]; norm_num)
  exact exists_ne r

/-- The oracle that answers the log and every other query with `v`. -/
private noncomputable def avoid (l : Log ByteAns) (v : Digest) : DomainSep.KeyedInput → Digest :=
  fun x => (l.dlookup x).getD v

private theorem avoid_agrees (l : Log ByteAns) (v : Digest) :
    ∀ x y, l.dlookup x = some y → avoid l v x = y :=
  fun x y h => by simp [avoid, h]

/-- A digest the Merkle hasher of the avoiding oracle outputs is the answer of a byte-level Merkle
entry of the log. -/
private theorem answer_of_isHashOutput {l : Log ByteAns} {r v : Digest} (hv : v ≠ r)
    (h : IsHashOutput (baseHasherOf .v6Batch (avoid l v)) r) :
    ∃ x, l.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q := by
  obtain ⟨x, hx, q, hq⟩ := exists_merkleQ_of_isHashOutput h
  refine ⟨x, ?_, q, hq⟩
  cases hlx : l.dlookup x with
  | none =>
    simp only [avoid, hlx, Option.getD_none] at hx
    exact absurd hx hv
  | some y =>
    simp only [avoid, hlx, Option.getD_some] at hx
    rw [hx]

/-- `extractedValidBytesFieldM_of_goodValidField_of_chals`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem extractedValidBytesFieldM_of_goodValidField_of_chalsWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (hqn : 0 < sys.fri.numQueries)
    (s₀ : Digest)
    {G : Grammar} {θ : ℝ} {lb : Log ByteAns} {st : St 32 (sys.fri.numQueries + 1)}
    {l2 : CLog 32 (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)}
    {d : Digest} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch G s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hpre : L <+: L'') (hacc : FixedAcceptsWith qlog P k₀ sys T lb (d, pb))
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : pinnedFixedAcceptsWith qlog s₀ starkModel sys T P.multiArity f (d, pb) = true)
    (hch : byteChals k₀ sys lb d pb = pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb)
    (hgood : GoodValidFieldWith qlog s₀ starkModel sys T θ P.bounds P.multiArity L'' (d, pb)) :
    ExtractedValidBytesField k₀ sys T P.bounds θ lb d pb := by
  obtain ⟨hnoHit, hall⟩ := hgood
  obtain ⟨hsz, hst1, hcand, hvalid⟩ := hall f hf hfacc
  have hlookL := spongeHashLookup_eq_merkleLogOf hr hco hkeys
  have hrowsL := spongeCommittedRow_merkleLogOf hr hco hkeys
  -- the committed rows under a digest answered by a byte-level Merkle entry
  have hrows : ∀ r, (∃ x, lb.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q) →
      spongeCommittedRow L'' r =
        spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) lb) r := by
    rintro r ⟨x, hx, q, hq⟩
    have h1 := (spongeHashLookup_merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1)
      lb q r).mpr ⟨x, hq, hx⟩
    have h2 : spongeHashLookup L q = some r := by rw [hlookL]; exact h1
    obtain ⟨t, rfl⟩ := hpre
    rw [spongeCommittedRow_append_of_present (present_of_dlookup_other h2) hnoHit, hrowsL]
  -- the commitments of the proofs and the key's digest are such digests
  have hcommit : ∀ k (hk : k < pb.batch.proofs.size),
      (∃ x, lb.dlookup x = some pb.batch.proofs[k].stage1Commit ∧
        ∃ q, merkleQ .v6Batch x = some q) ∧
      (∃ x, lb.dlookup x = some pb.batch.proofs[k].stage2Commit ∧
        ∃ q, merkleQ .v6Batch x = some q) := by
    intro k hk
    have hout : ∀ v,
        (IsHashOutput (baseHasherOf .v6Batch (avoid lb v)) pb.batch.proofs[k].stage1Commit ∧
          IsHashOutput (baseHasherOf .v6Batch (avoid lb v)) pb.batch.proofs[k].stage2Commit) := by
      intro v
      have hs := hacc.2 (avoid lb v) (avoid_agrees lb v)
      rw [Bool.and_eq_true] at hs
      have hq : 0 < (sys.withFixedCommit d).fri.numQueries := hqn
      obtain ⟨h₁, h₂, -⟩ := commitOutputs_of_verifyBatchPinned_anyWith (qlog := qlog) (multiArity := P.multiArity)
        (sys := sys.withFixedCommit d) hq hs.2 hk
      exact ⟨h₁, h₂⟩
    obtain ⟨v₁, hv₁⟩ := exists_ne_digest pb.batch.proofs[k].stage1Commit
    obtain ⟨v₂, hv₂⟩ := exists_ne_digest pb.batch.proofs[k].stage2Commit
    exact ⟨answer_of_isHashOutput hv₁ (hout v₁).1,
      answer_of_isHashOutput hv₂ (hout v₂).2⟩
  have hkey : ∃ x, lb.dlookup x = some d ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digest d
    have h : Merkle.root (baseHasherOf .v6Batch (avoid lb v)) (fixedMatsF starkModel sys T) = d :=
      hacc.1 (avoid lb v) (avoid_agrees lb v)
    refine answer_of_isHashOutput hv ?_
    rw [← h]
    exact isHashOutput_root _ _
  -- the candidates are the same under the two logs
  set comB := starkModel.baseRows
    (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) lb))
  set comL := starkModel.baseRows (spongeCommittedRow L'')
  have h3 : ∀ root, (sys.withFixedCommit d).preprocessedCommit = some root →
      comB root = comL root := by
    intro root hroot
    cases hroot
    exact baseRows_congr _ (hrows d hkey).symm
  have hpair : ∀ q ∈ shardPairs pb.batch.preamble,
      comB q.2.1.stage1Commit = comL q.2.1.stage1Commit ∧
        comB (stage2Of pb.batch.proofs q.1) = comL (stage2Of pb.batch.proofs q.1) := by
    intro q hq
    have hh := (mem_shardPairs_iff.mp hq).1
    have hk : q.1 < pb.batch.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
    have hp : pb.batch.proofs[q.1]? = some pb.batch.proofs[q.1] := Array.getElem?_eq_getElem hk
    rw [hst1 _ _ _ hh hp]
    have hs2 : stage2Of pb.batch.proofs q.1 = pb.batch.proofs[q.1].stage2Commit := by
      simp [stage2Of, hp]
    rw [hs2]
    exact ⟨baseRows_congr _ (hrows _ (hcommit _ hk).1).symm,
      baseRows_congr _ (hrows _ (hcommit _ hk).2).symm⟩
  have hiff : ∀ q ∈ shardPairs pb.batch.preamble, ∀ v,
      PinnedCand starkModel (sys.withFixedCommit d) comB θ pb.batch.proofs pb.pinned
          (byteChals k₀ sys lb d pb).1 (byteChals k₀ sys lb d pb).2.1
          (byteChals k₀ sys lb d pb).2.2 q v ↔
        PinnedCand starkModel (sys.withFixedCommit d) comL θ pb.batch.proofs pb.pinned
          (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).1
          (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).2.1
          (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).2.2 q v := by
    intro q hq v
    rw [hch]
    exact pinnedCand_congr (hpair q hq).1 (hpair q hq).2 h3 v
  have hw : ∀ q ∈ shardPairs pb.batch.preamble,
      PinnedCand starkModel (sys.withFixedCommit d) comL θ pb.batch.proofs pb.pinned
        (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).1
        (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).2.1
        (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).2.2 q
        (pinnedSelect starkModel (sys.withFixedCommit d) comB θ pb.batch.proofs pb.pinned
          (byteChals k₀ sys lb d pb).1 (byteChals k₀ sys lb d pb).2.1
          (byteChals k₀ sys lb d pb).2.2 pb.batch.preamble q.1 q.2.2) := by
    intro q hq
    obtain ⟨v, hv⟩ := hcand q hq
    exact (hiff q hq _).mp (pinnedSelect_spec hq ⟨v, (hiff q hq v).mpr hv⟩)
  obtain ⟨hW, hU⟩ := hvalid _ hw
  refine ⟨hW, fun q hq v hv hy => hU q hq v ?_ ?_⟩
  · exact (inBall1_congr (hpair q hq).1 h3).mp hv
  · intro i
    rw [← hch]
    exact hy i

/-- **The deterministic core, for either arity and any grammar of the simulator.** In a state the
transcript simulator of a grammar `G` reaches, with a field-level log `L` that carries the
coordinate log and holds no query without a coordinate there, a byte-level log on which the check
accepts the attempt `(d, pb)`, and a final field-level log `L''` extending `L` that is
`GoodValidField`: for every oracle `f` that agrees with `L''` and accepts, and whose challenges are
those read off the byte-level log (`hch`), the byte-level extracted family is valid. -/
theorem extractedValidBytesFieldM_of_goodValidField_of_chals (hqn : 0 < sys.fri.numQueries)
    (s₀ : Digest)
    {G : Grammar} {θ : ℝ} {lb : Log ByteAns} {st : St 32 (sys.fri.numQueries + 1)}
    {l2 : CLog 32 (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)}
    {d : Digest} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch G s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hpre : L <+: L'') (hacc : FixedAccepts P k₀ sys T lb (d, pb))
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : pinnedFixedAccepts s₀ starkModel sys T P.multiArity f (d, pb) = true)
    (hch : byteChals k₀ sys lb d pb = pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb)
    (hgood : GoodValidField s₀ starkModel sys T θ P.bounds P.multiArity L'' (d, pb)) :
    ExtractedValidBytesField k₀ sys T P.bounds θ lb d pb :=
  extractedValidBytesFieldM_of_goodValidField_of_chalsWith (qlog := Stark.quotientLog) (hqn := hqn)
    (s₀ := s₀) (hr := hr) (hco := hco) (hkeys := hkeys) (hpre := hpre) (hacc := hacc) (f := f)
    (hf := hf) (hfacc := hfacc) (hch := hch) (hgood := hgood) ..

/-- **The deterministic core for the variable-arity family grammar.** In a state the transcript
simulator of `pinnedGrammarFamM` reaches with no bad entry in either log, with a field-level log
`L` that carries the coordinate log and holds no query without a coordinate there, a byte-level
log on which the check accepts `(d, pb)`, and a final field-level log `L''` extending `L` that is
`GoodValidField`: for every oracle that agrees with `L''` and accepts, the byte-level extracted
family is a valid field witness. -/
theorem extractedValidBytesFieldM_of_goodValidField (hma : P.multiArity = true) {L₀ : ℕ}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hqn : 0 < sys.fri.numQueries) (s₀ : Digest)
    {θ : ℝ} {lb : Log ByteAns} {st : St 32 (sys.fri.numQueries + 1)}
    {l2 : CLog 32 (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)}
    {d : Digest} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAccepts P k₀ sys T lb (d, pb))
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : pinnedFixedAccepts s₀ starkModel sys T P.multiArity f (d, pb) = true)
    (hgood : GoodValidField s₀ starkModel sys T θ P.bounds P.multiArity L'' (d, pb)) :
    ExtractedValidBytesField k₀ sys T P.bounds θ lb d pb := by
  have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y h =>
    hf x y (dlookup_of_prefix h hpre)
  have hch : byteChals k₀ sys lb d pb =
      pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb :=
    byteChals_eq_pinnedChalsOfM (T := T) hma hadm hpinOk hmainOk le_rfl s₀ hr hco hb hb' hacc f hfL
  exact extractedValidBytesFieldM_of_goodValidField_of_chals hqn s₀ hr hco hkeys hpre hacc f hf
    hfacc hch hgood

end CoreField

/-! ## Knowledge soundness -/

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for generated
keys, variable arity, from the field-level bound of `GoodValidField`.** For a profile that folds
with variable arity, a template key passing the wire and key checks, and a system passing the
admissibility checks at some list bound `L₀`, without the integer balance check of the key or the
statement checks of the profile: the byte-level bound of `verifyBytesPinnedMulti_keyed_of_ideal`
holds for the event that the verifier accepts while the family extracted at agreement `θ` from
the final byte-level log is not valid (`ExtractedValidBytesField`), whenever the field-level
variable-arity verifier for keys generated from `T` has the bound
`(Qs + SQ) · (3 / 4) / 2 ^ 128 + 3 (Q + SQ + N_T) ^ 2 / (2 |D|)` for the event that it accepts
while the final log is not `GoodValidField` at `θ` (`hideal`, needed only when the FRI parameters
of the key are those of the profile). -/
theorem verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L₀ : ℕ} {θ : ℝ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → 0 < sys.fri.numQueries ∧ ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
              BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                (attempt out.1).2 ∧
              ¬ GoodValidField s₀ starkModel sys T θ P.bounds true l (attempt out.1))
          (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesField k₀ sys T P.bounds θ l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  obtain ⟨hqn0, hideal⟩ := hideal hf
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes)
    (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a)
    (FixedAccepts P k₀ sys T) (fixedSoundM P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  let E : Log ByteAns → Digest × PinnedBatch → Prop := fun l a =>
    ¬ ExtractedValidBytesField k₀ sys T P.bounds θ l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × PinnedBatch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true (.pure a) attemptL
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
      (pinnedGrammarFamM P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal' := hideal hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -⟩ := fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
      (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
    have hcov : BatchCoveredPinned (sys.withFixedCommit (attemptL out.1).1) P.bounds.toBounds
        (attemptL out.1).2 := by
      obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
      have h := hV G0 hG0
      simp only [fixedCheckOf, Bool.and_eq_true] at h
      exact batchCoveredPinned_of_pinnedBatchCheckOf h.2
    have hfacc' := hfacc
    rw [hma] at hfacc'
    refine ⟨⟨f, hf', hfacc'⟩, hcov, fun hg => hnot ?_⟩
    rw [← hma] at hg
    exact extractedValidBytesFieldM_of_goodValidField hma hadm hpinOk hmainOk hqn0 s₀ hr hco hkeys
      hb hb' hpre hAcc f hf' hfacc hg
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith


/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for keys
generated from fixed traces, with the stage-1 tuples determined by the byte-level log, at the
`EP1` preset `FriParams.compact400KBBalanced`.**
The key template `k₀` passes the executable wire check and the checks of a key with one
commitment root and describes a pinned system `sys` passing the checks of an admissible key at
`L = 8`; `T` passes the shape check of fixed traces. Neither the integer balance check of the
key nor the statement checks of the profile are assumed. For every byte-level adversary with at
most `Q` queries on the bytes of every key: the probability that `verifyBytesPinnedOf` accepts
the generated key with the adversary's output while the family extracted at `θ = 77 / 256` from the
final byte-level log, the digest of the key and the proof (`ExtractedValidBytesField`) is not a
`FieldWitness` of the decoded preamble, or its stage-1 tuples are not the only pinned members of
their stage-1 balls, is at most the bound of
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesField k₀ sys T P.bounds (77 / 256) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.compact400KBBalanced]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixedField_compact400KBBalanced_all_sq s₀ sys T P.bounds (hf.trans hfri)
          hadm hpinOk hmainOk hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for keys
generated from fixed traces, at the `EP1` preset `FriParams.compact400KBBalanced`:** with the
hypotheses of
`verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique`, the probability that
`verifyBytesPinnedOf` accepts the generated key with the adversary's output while the family
extracted from the final byte-level log, the digest of the generated key and the proof bytes
(`extractBytes` at `θ = 77 / 256`) is not a `FieldWitness` of the decoded preamble is at most the
bound of `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ FieldWitness starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble
                (extractBytes k₀ sys (77 / 256) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for keys
generated from fixed traces, with the stage-1 tuples determined by the byte-level log, at the FRI
parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`, non-hiding proof shape.**
The key template `k₀` passes the executable wire check and the checks of a key with one
commitment root and describes a pinned system `sys` passing the checks of an admissible key at
`L = 10`; `T` passes the shape check of fixed traces. Neither the integer balance check of the
key nor the statement checks of the profile are assumed. For every byte-level adversary with at
most `Q` queries on the bytes of every key: the probability that `verifyBytesPinnedOf` accepts
the generated key with the adversary's output while the family extracted at `θ = 37 / 128` from the
final byte-level log, the digest of the key and the proof (`ExtractedValidBytesField`) is not a
`FieldWitness` of the decoded preamble, or its stage-1 tuples are not the only pinned members of
their stage-1 balls, is at most the bound of
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesField k₀ sys T P.bounds (37 / 128) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixedField_ultraCompact400KBZk_all_sq s₀ sys T P.bounds (hf.trans hfri)
          hadm hpinOk hmainOk hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for keys
generated from fixed traces, at the FRI parameters of the `EP1` preset
`FriParams.ultraCompact400KBZk`, non-hiding proof shape:** with the hypotheses of
`verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique`, the probability that
`verifyBytesPinnedOf` accepts the generated key with the adversary's output while the family
extracted from the final byte-level log, the digest of the generated key and the proof bytes
(`extractBytes` at `θ = 37 / 128`) is not a `FieldWitness` of the decoded preamble is at most the
bound of `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ FieldWitness starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble
                (extractBytes k₀ sys (37 / 128) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti

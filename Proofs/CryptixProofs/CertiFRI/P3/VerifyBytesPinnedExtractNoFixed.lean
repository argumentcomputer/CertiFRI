import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixedField
import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinnedNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiField
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedSq

/-!
# Straight-line extraction for pinned keys without fixed traces

Every pinned key that passes `Key.check` either commits to fixed traces by one root, and is
covered by the keyed knowledge theorems for keys generated from fixed traces, or has no
preprocessed index (`PinnedKeyCoverage.Key.pinned_cases`). This file covers the second kind,
binary at `v6` and at the two `EP1` presets, with lookup balance in the field
(`FieldWitness` for the empty fixed traces `emptyTrace sys`, whose fixed conjunct is vacuous),
at the bounds of `verifyBytesPinned_soundness_v6_569_noFixed_field` and its variable-arity
counterparts.

## The extractor

A key `k` without fixed traces is a constant of the experiment: the adversary gets its bytes and
the byte-level check runs. `extractBytesKey k sys θ l proofBytes` reads only the final byte-level
log `l` and the proof bytes: the committed rows of the byte-level Merkle entries of `l`
(`merkleLogOf`), the challenges `z₀`, `β`, `γ` of the log-strict challenger from the initial state
of `k` (`byteChalsKey`), and, for every pair (shard, active circuit), a member of the Johnson ball
at `θ` selected by the values pinned at `z₀` and the constraints at `β`, `γ` (`pinnedSelect`, a
classical choice; no efficiency is claimed).

## Proof

The transcript hybrid with the byte-level log for the simulator of the grammar of the key
(`pinnedGrammar`, or `pinnedGrammarM` for variable arity) bounds the byte-level event by the
field-level event `¬ GoodValidFieldNF` (`Exec/Stark/ExtractPinnedNoFixed.lean`) of the experiment
`batchExperimentPinnedSponge`. In a reached state with no bad entry in either log, the challenges
read off the byte-level log are those of every oracle that agrees with the field-level log (the
walk, `pinned_walk_chals`, `pinned_walkM_chals`); every commitment the accepted proof opens is the
answer of a byte-level Merkle entry (`commitOutputs_of_verifyBatchPinned_any`), so its committed
rows are the same under both logs; so the extracted family is a candidate family.

## Results

* `byteChalsKey`, `selKey`, `extractBytesKey`, `ExtractedValidBytesKeyField`.
* `verifyBytesPinnedKey_knowledgeField_of_ideal`: the byte-level bound from the field-level one,
  for any grammar whose simulator is sound and whose walk gives the challenges.
* `verifyBytesPinned_knowledgeField_v6_569_noFixed{_unique,,_plain}`,
  `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed{_unique,,_plain}`,
  `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed{_unique,,_plain}`. The `_plain` forms, for
  keys passing `Admissible.constraintsPlainOk`: the stage-1 projections of the extracted family
  satisfy `FieldWitnessPlain`, so the extracted main traces satisfy every constraint of their
  circuit on every row.
-/

/-! ## Field level -/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **Every candidate family is a field witness, for a key without fixed traces, at `v6` over
`GoldilocksExt3`**, at the bound of `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked_sq`. -/
theorem knowledge_pinnedFieldNF_v6_569_all_sq (B : BatchBounds) (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true) ∧
          BatchCoveredPinned sys B.toBounds (attempt out.1) ∧
          ¬ GoodValidFieldNF s₀ starkModel sys T (569 / 1024) B false l (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact knowledge_pinnedFieldNF_all_sq s₀ starkModel sys T (569 / 1024) B false hnf
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorP_v6_569 sys hbl hqn hqpow v hs)
    (roundErrP_le_128 sys B.toBounds 5 hC hZ hβ hγ hpin) (by positivity) hadv hadvS attempt

/-- **Every candidate family is a field witness, for a key without fixed traces, at
`FriParams.compact400KBBalanced` over `GoldilocksExt3`, variable arity**, at the bound of the
pinned batch verifier for a fixed key. -/
theorem knowledge_pinnedFieldNF_compact400KBBalanced_all_sq (B : BatchBounds) (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true) ∧
          BatchCoveredPinned sys B.toBounds (attempt out.1) ∧
          ¬ GoodValidFieldNF s₀ starkModel sys T (77 / 256) B true l (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_pinnedFieldNF_all_sq s₀ starkModel sys T (77 / 256) B true hnf
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
    (by positivity) hfslots hslots (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    ⟨hcap, fun v hs => rbrSound_pcsTensorPMulti_compact400KBBalanced sys hfri hcap v hs⟩
    (roundErrP_le_128 sys B.toBounds 8 hC hZ hβ hγ hpin) (by positivity) hadv hadvS attempt

/-- **Every candidate family is a field witness, for a key without fixed traces, at
`FriParams.ultraCompact400KBZk` over `GoldilocksExt3`, variable arity**, at the bound of the
pinned batch verifier for a fixed key. -/
theorem knowledge_pinnedFieldNF_ultraCompact400KBZk_all_sq (B : BatchBounds) (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true) ∧
          BatchCoveredPinned sys B.toBounds (attempt out.1) ∧
          ¬ GoodValidFieldNF s₀ starkModel sys T (37 / 128) B true l (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_pinnedFieldNF_all_sq s₀ starkModel sys T (37 / 128) B true hnf
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
    (by positivity) hfslots hslots (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    ⟨hcap, fun v hs => rbrSound_pcsTensorPMulti_ultraCompact400KBZk sys hfri hcap v hs⟩
    (roundErrP_le_128 sys B.toBounds 10 hC hZ hβ hγ hpin) (by positivity) hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3

/-! ## Byte level -/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteFaithful IdealCoords TranscriptSim ExtractWords CommitOutputs ChainCoupling
  VerifyBytesPinnedExtract VerifyBytesPinnedNoFixed PinnedWalk
open Polynomial

/-! ### The extractor -/

/-- **The challenges `z₀`, `β`, `γ` read off a byte-level log** by the log-strict challenger of
the `v6` transcript, from the initial state of the key `k`, for the pinned batch `pb`. -/
noncomputable def byteChalsKey (k : Key) (sys : System Goldilocks Digest) (l : Log ByteAns)
    (pb : PinnedBatch) : GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3 :=
  ((z0Of (strictLog .v6Batch l) (some (v6BatchInit k)) sys pb.batch.preamble).1,
    (lcOf (strictLog .v6Batch l) (some (v6BatchInit k)) sys pb.batch.preamble pb.pinned).1,
    (lcOf (strictLog .v6Batch l) (some (v6BatchInit k)) sys pb.batch.preamble pb.pinned).2.1)

/-- The committed rows of the byte-level Merkle entries of `l`. -/
noncomputable def rowsKey (sys : System Goldilocks Digest) (l : Log ByteAns) :
    Compiled.Committed Fp3Model Digest :=
  starkModel.baseRows
    (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l))

/-- The family selected from the byte-level log `l` for the pinned batch `pb`. -/
noncomputable def selKey (k : Key) (sys : System Goldilocks Digest) (θ : ℝ) (l : Log ByteAns)
    (pb : PinnedBatch) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  pinnedSelect starkModel sys (rowsKey sys l) θ pb.batch.proofs pb.pinned
    (byteChalsKey k sys l pb).1 (byteChalsKey k sys l pb).2.1 (byteChalsKey k sys l pb).2.2
    pb.batch.preamble

/-- **The byte-level extractor for a key `k` without fixed traces**: from the byte-level log `l`
and the proof bytes, one tuple of polynomials per pair (shard, active circuit). -/
noncomputable def extractBytesKey (k : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (proofBytes : ByteArray) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  selKey k sys θ l (pinnedBatchOf proofBytes)

/-- **The extracted family is valid**: a `FieldWitness` for the empty fixed traces, with stage-1
tuples that are the only members of their stage-1 balls under the committed rows of the
byte-level log taking the pinned values at the `z₀` read off it. -/
def ExtractedValidBytesKeyField (k : Key) (sys : System Goldilocks Digest) (B : BatchBounds)
    (θ : ℝ) (l : Log ByteAns) (pb : PinnedBatch) : Prop :=
  FieldWitness starkModel sys (emptyTrace sys) B pb.batch.preamble (selKey k sys θ l pb) ∧
    StageOneUnique starkModel sys θ (rowsKey sys l) pb.batch.preamble
      (starkModel.ext.toModel (byteChalsKey k sys l pb).1) (batchPinVals starkModel pb.pinned)
      (selKey k sys θ l pb)

/-! ### Challenge agreement -/

section Chals

variable {P : Profile} {k : Key} {sys : System Goldilocks Digest}
  {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- **The challenges read off the byte-level log are those of the field-level run**, binary
grammar of the key: in a state the transcript simulator reaches without a bad entry in either
log, from a byte-level log on which the check accepts, `byteChalsKey` is `pinnedChalsOf` against
every oracle that agrees with the coordinate log. -/
theorem byteChalsKey_eq_pinnedChalsOf (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots) (s₀ : Digest)
    {l st l' L} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (PinnedWalk.pinnedGrammar P k sys) s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (PinnedWalk.pinnedGrammar P k sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L) (hacc : StrictAccepts P k sys l pb)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) :
    byteChalsKey k sys l pb = pinnedChalsOf s₀ GoldilocksExt3.starkModel sys f pb := by
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hs' := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := PinnedWalk.pinnedGrammar_props P k sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) p₁ p₂ p₃
    l st l' L f hr hco hb hb' hf
  obtain ⟨e₁, e₂, e₃⟩ := PinnedWalkChals.pinned_walk_chals hadm hpinOk hmainOk hfslots s₀ hc pb
    hs'.1 _ _ hs'.2
  unfold byteChalsKey
  rw [e₁, e₂, e₃]
  rfl

/-- **The challenges read off the byte-level log are those of the field-level run**, variable
arity grammar of the key. -/
theorem byteChalsKey_eq_pinnedChalsOfM (hma : P.multiArity = true) {L₀ : ℕ}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots) (s₀ : Digest)
    {l st l' L} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (PinnedWalkMulti.pinnedGrammarM P k sys) s₀ l st
      l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (PinnedWalkMulti.pinnedGrammarM P k sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L) (hacc : StrictAccepts P k sys l pb)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) :
    byteChalsKey k sys l pb = pinnedChalsOf s₀ GoldilocksExt3.starkModel sys f pb := by
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hs' := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := PinnedWalkMulti.pinnedGrammarM_props P k sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) p₁ p₂ p₃
    l st l' L f hr hco hb hb' hf
  obtain ⟨e₁, e₂, e₃⟩ := PinnedWalkMultiChals.pinned_walkM_chals hadm hpinOk hmainOk hfslots s₀
    hc pb hs'.1 _ _ hs'.2
  unfold byteChalsKey
  rw [e₁, e₂, e₃]
  rfl

/-- **The simulator of the binary grammar of the key is sound and gives the challenges.** -/
theorem soundChals_binary (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L pb,
      Reach DigestWords.digestWords .v6Batch (PinnedWalk.pinnedGrammar P k sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (PinnedWalk.pinnedGrammar P k sys).initBytes) l →
      ¬ SpongeBad s₀ L → StrictAccepts P k sys l pb →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb = true ∧
          byteChalsKey k sys l pb = pinnedChalsOf s₀ starkModel sys f pb := by
  intro l st l' L pb hr hco hb hb' hacc f hf
  refine ⟨?_, byteChalsKey_eq_pinnedChalsOf hma hadm hpinOk hmainOk hfslots s₀ hr hco hb hb'
    hacc f hf⟩
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs
  obtain ⟨p₁, p₂, p₃⟩ := PinnedWalk.pinnedGrammar_props P k sys
  unfold batchPinnedPrunedSpongeAccepts
  rw [hma]
  exact PinnedWalk.pinnedWalk_walk hadm hpinOk hmainOk hfslots hslots s₀ l f
    (PinnedSim.coupling_of (s₀ := s₀) p₁ p₂ p₃ l st l' L f hr hco hb hb' hf) pb hs.1 _ _ hs.2

/-- **The simulator of the variable-arity grammar of the key is sound and gives the
challenges.** -/
theorem soundChals_multi (hma : P.multiArity = true) {L₀ : ℕ} (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L pb,
      Reach DigestWords.digestWords .v6Batch (PinnedWalkMulti.pinnedGrammarM P k sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (PinnedWalkMulti.pinnedGrammarM P k sys).initBytes) l →
      ¬ SpongeBad s₀ L → StrictAccepts P k sys l pb →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb = true ∧
          byteChalsKey k sys l pb = pinnedChalsOf s₀ starkModel sys f pb := by
  intro l st l' L pb hr hco hb hb' hacc f hf
  refine ⟨?_, byteChalsKey_eq_pinnedChalsOfM hma hadm hpinOk hmainOk hfslots s₀ hr hco hb hb'
    hacc f hf⟩
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs
  obtain ⟨p₁, p₂, p₃⟩ := PinnedWalkMulti.pinnedGrammarM_props P k sys
  unfold batchPinnedPrunedSpongeAccepts
  rw [hma]
  exact PinnedWalkMulti.pinnedWalkM_walk hadm hpinOk hmainOk hfslots hslots s₀ l f
    (PinnedSim.coupling_of (s₀ := s₀) p₁ p₂ p₃ l st l' L f hr hco hb hb' hf) pb hs.1 _ _ hs.2

end Chals

/-! ### The deterministic core -/

section Core

variable {P : Profile} {k : Key} {sys : System Goldilocks Digest}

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

/-- **The deterministic core, for a key without fixed traces, either arity and any grammar of the
simulator.** In a reached state with a field-level log `L` that carries the coordinate log and
holds no query without a coordinate there, a byte-level log on which the check accepts `pb`, and a
final field-level log `L''` extending `L` that is `GoodValidFieldNF`: for every oracle `f` that
agrees with `L''` and accepts, and whose challenges are those read off the byte-level log, the
byte-level extracted family is valid. -/
theorem extractedValidBytesKeyField_of_goodValid (hqn : 0 < sys.fri.numQueries) (s₀ : Digest)
    {Gr : Grammar} {θ : ℝ} {lb : Log ByteAns} {st : St 32 (sys.fri.numQueries + 1)}
    {l2 : CLog 32 (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch Gr s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hpre : L <+: L'') (hacc : StrictAccepts P k sys lb pb)
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb = true)
    (hch : byteChalsKey k sys lb pb = pinnedChalsOf s₀ starkModel sys f pb)
    (hgood : GoodValidFieldNF s₀ starkModel sys (emptyTrace sys) θ P.bounds P.multiArity L''
      pb) :
    ExtractedValidBytesKeyField k sys P.bounds θ lb pb := by
  obtain ⟨hnoHit, hall⟩ := hgood
  obtain ⟨hsz, hst1, hcand, hvalid⟩ := hall f hf hfacc
  have hlookL := spongeHashLookup_eq_merkleLogOf hr hco hkeys
  have hrowsL := spongeCommittedRow_merkleLogOf hr hco hkeys
  have hrows : ∀ r, (∃ x, lb.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q) →
      spongeCommittedRow L'' r =
        spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) lb) r := by
    rintro r ⟨x, hx, q, hq⟩
    have h1 := (spongeHashLookup_merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1)
      lb q r).mpr ⟨x, hq, hx⟩
    have h2 : spongeHashLookup L q = some r := by rw [hlookL]; exact h1
    obtain ⟨t, rfl⟩ := hpre
    rw [spongeCommittedRow_append_of_present (present_of_dlookup_other h2) hnoHit, hrowsL]
  have hout : ∀ v, verifyBatchPinned P.multiArity (prunedMmcs (baseHasherOf .v6Batch (avoid lb v)))
      (prunedMmcs (ext3HasherOf .v6Batch (avoid lb v))) (strictLog .v6Batch lb)
      (some (v6BatchInit k)) sys pb = true := by
    intro v
    have hs := hacc (avoid lb v) (avoid_agrees lb v)
    rw [Bool.and_eq_true] at hs
    exact hs.2
  -- every commitment the proof opens is the answer of a byte-level Merkle entry
  have hans : ∀ kk (hk : kk < pb.batch.proofs.size),
      (∃ x, lb.dlookup x = some pb.batch.proofs[kk].stage1Commit ∧
        ∃ q, merkleQ .v6Batch x = some q) ∧
      (∃ x, lb.dlookup x = some pb.batch.proofs[kk].stage2Commit ∧
        ∃ q, merkleQ .v6Batch x = some q) ∧
      ∀ c, sys.preprocessedCommit = some c →
        ∃ x, lb.dlookup x = some c ∧ ∃ q, merkleQ .v6Batch x = some q := by
    intro kk hk
    obtain ⟨v₁, hv₁⟩ := exists_ne_digest pb.batch.proofs[kk].stage1Commit
    obtain ⟨v₂, hv₂⟩ := exists_ne_digest pb.batch.proofs[kk].stage2Commit
    refine ⟨answer_of_isHashOutput hv₁
        (commitOutputs_of_verifyBatchPinned_any (multiArity := P.multiArity) (sys := sys) hqn
          (hout v₁) hk).1,
      answer_of_isHashOutput hv₂
        (commitOutputs_of_verifyBatchPinned_any (multiArity := P.multiArity) (sys := sys) hqn
          (hout v₂) hk).2.1, fun c hc => ?_⟩
    obtain ⟨v₃, hv₃⟩ := exists_ne_digest c
    exact answer_of_isHashOutput hv₃
      ((commitOutputs_of_verifyBatchPinned_any (multiArity := P.multiArity) (sys := sys) hqn
        (hout v₃) hk).2.2.2 c hc)
  set comB := rowsKey sys lb
  set comL := starkModel.baseRows (spongeCommittedRow L'')
  have hpair : ∀ q ∈ shardPairs pb.batch.preamble,
      comB q.2.1.stage1Commit = comL q.2.1.stage1Commit ∧
        comB (stage2Of pb.batch.proofs q.1) = comL (stage2Of pb.batch.proofs q.1) ∧
        ∀ root, sys.preprocessedCommit = some root → comB root = comL root := by
    intro q hq
    have hh := (mem_shardPairs_iff.mp hq).1
    have hk : q.1 < pb.batch.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
    have hp : pb.batch.proofs[q.1]? = some pb.batch.proofs[q.1] := Array.getElem?_eq_getElem hk
    rw [hst1 _ _ _ hh hp]
    have hs2 : stage2Of pb.batch.proofs q.1 = pb.batch.proofs[q.1].stage2Commit := by
      simp [stage2Of, hp]
    rw [hs2]
    obtain ⟨a₁, a₂, a₃⟩ := hans _ hk
    exact ⟨baseRows_congr _ (hrows _ a₁).symm, baseRows_congr _ (hrows _ a₂).symm,
      fun root hroot => baseRows_congr _ (hrows _ (a₃ root hroot)).symm⟩
  have hiff : ∀ q ∈ shardPairs pb.batch.preamble, ∀ v,
      PinnedCand starkModel sys comB θ pb.batch.proofs pb.pinned
          (byteChalsKey k sys lb pb).1 (byteChalsKey k sys lb pb).2.1
          (byteChalsKey k sys lb pb).2.2 q v ↔
        PinnedCand starkModel sys comL θ pb.batch.proofs pb.pinned
          (pinnedChalsOf s₀ starkModel sys f pb).1 (pinnedChalsOf s₀ starkModel sys f pb).2.1
          (pinnedChalsOf s₀ starkModel sys f pb).2.2 q v := by
    intro q hq v
    rw [hch]
    exact pinnedCand_congr (hpair q hq).1 (hpair q hq).2.1 (hpair q hq).2.2 v
  have hw : ∀ q ∈ shardPairs pb.batch.preamble,
      PinnedCand starkModel sys comL θ pb.batch.proofs pb.pinned
        (pinnedChalsOf s₀ starkModel sys f pb).1 (pinnedChalsOf s₀ starkModel sys f pb).2.1
        (pinnedChalsOf s₀ starkModel sys f pb).2.2 q (selKey k sys θ lb pb q.1 q.2.2) := by
    intro q hq
    obtain ⟨v, hv⟩ := hcand q hq
    exact (hiff q hq _).mp (pinnedSelect_spec hq ⟨v, (hiff q hq v).mpr hv⟩)
  obtain ⟨hW, hU⟩ := hvalid _ hw
  refine ⟨hW, fun q hq v hv hy => hU q hq v ?_ ?_⟩
  · exact (inBall1_congr (hpair q hq).1 (hpair q hq).2.2).mp hv
  · intro i
    rw [← hch]
    exact hy i

end Core

/-! ### Knowledge soundness -/

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key
without fixed traces, from the field-level bound**, for any grammar `Gr` whose transcript
simulator is sound and whose walk gives the challenges read off the byte-level log
(`hsound`). The key `k` fits the wire format, passes `Key.check` and describes a pinned system
`sys`. The bound is that of `verifyBytesPinned_soundness_v6_569_noFixed_field` whenever the
field-level verifier for `sys` has the bound `(Qs + SQ) · (3 / 4) / 2 ^ 128 + 3 (Q + SQ) ^ 2 /
(2 |D|)` for the event that it accepts while the final log is not `GoodValidFieldNF` at `θ`
(`hideal`, needed only when the FRI parameters of the key are those of the profile). -/
theorem verifyBytesPinnedKey_knowledgeField_of_ideal {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {θ : ℝ} {Gr : Grammar}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hGr : Gr.maxDigests + 10 = P.bounds.shards + 11) (s₀ : Digest)
    (hsound : ∀ l st l' L pb,
      Reach DigestWords.digestWords .v6Batch Gr s₀ l st l' →
      CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l' →
      ¬ HybridBad (prefixDigest Gr.initBytes) l → ¬ SpongeBad s₀ L →
      StrictAccepts P k sys l pb →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb = true ∧
          byteChalsKey k sys l pb = pinnedChalsOf s₀ starkModel sys f pb)
    (hideal : sys.fri = P.fri → 0 < sys.fri.numQueries ∧ ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f
                  (attempt out.1) = true) ∧
              BatchCoveredPinned sys P.bounds.toBounds (attempt out.1) ∧
              ¬ GoodValidFieldNF s₀ starkModel sys (emptyTrace sys) θ P.bounds P.multiArity l
                (attempt out.1))
          (batchExperimentPinnedSponge s₀ starkModel sys P.bounds.toBounds P.multiArity adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds θ l (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithful P k sys
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  let attempt : A → PinnedBatch := fun a => pinnedBatchOf (output a).2.2
  have hred : ∀ out l, Outcome (byteExperiment verifyM (adv (encodeKey k)) attempt) [] out l →
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
          (output out.1).2.2 = true) → sys.fri = P.fri ∧ out.2 = true := by
    intro out l hout ⟨G, hG, hacc⟩
    obtain ⟨-, -, key', sys', -, -, pb, hk', hs', hf', -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesPinnedOf_accepts hacc
    rw [hdec] at hk'
    cases hk'
    rw [hks] at hs'
    cases hs'
    have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
    refine ⟨hf', ?_⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    show P.pinnedBatchCheckOf k sys G (pinnedBatchOf (output out.1).2.2) = true
    rw [hbo]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE.1).1).trans ?_
    rw [prob_false, add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity)) (hybridLoss_nonneg c N Q)
  obtain ⟨hqn0, hideal⟩ := hideal hf
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch Gr s₀ (prefixDigest Gr.initBytes)
    (fun f pb => batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb)
    (StrictAccepts P k sys)
    (fun l st l' L pb hr hco hb hb' hacc f hf => (hsound l st l' L pb hr hco hb hb' hacc f hf).1)
  let E : Log ByteAns → PinnedBatch → Prop := fun l pb =>
    ¬ ExtractedValidBytesKeyField k sys P.bounds θ l pb
  let attemptL : A × Log ByteAns → PinnedBatch := fun p => attempt p.1
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        ((A × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedSponge s₀ starkModel sys P.bounds.toBounds P.multiArity (.pure a)
      attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    exact outcome_bind_pure_fst h₂
  have hmain := prob_byteExperiment_le_hybridLoss_log S hv hfaith (adv (encodeKey k)) (hadv (encodeKey k))
    attempt E cont hcont
  have hQ := S.queryBound_adversaryLog hv.queryBound (hadv (encodeKey k)) attempt
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch Gr s₀ s x)
    hv.queryBound (hadv (encodeKey k)) attempt
  have hQ' := hQ.mono (le_of_eq (congrArg (· * _) hGr))
  replace hmain := hmain.trans (le_of_eq (congrArg (fun x => _ + hybridLoss x _ Q) hGr))
  have hideal' := hideal hQ' hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (adv (encodeKey k)) attempt).bind cont =
      batchExperimentPinnedSponge s₀ starkModel sys P.bounds.toBounds P.multiArity
        (S.adversaryLog verifyM (adv (encodeKey k)) attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE =>
    ⟨(hred out l hout hE.1).2, hE.2⟩).trans (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
    have hcov : BatchCoveredPinned sys P.bounds.toBounds (attemptL out.1) := by
      obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
      exact batchCoveredPinned_of_pinnedBatchCheckOf (hV G0 hG0)
    refine ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot ?_⟩
    have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y h =>
      hf' x y (dlookup_of_prefix h hpre)
    exact extractedValidBytesKeyField_of_goodValid hqn0 s₀ hr hco hkeys hpre hAcc f hf' hfacc
      (hsound _ _ _ _ _ hr hco hb hb' hAcc f hfL).2 hg
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (Q + N) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **From validity to the plain forms.** For a key without fixed traces whose constraints pass
`Admissible.constraintsPlainOk`, on an accepted batch, a valid extracted family is a
`FieldWitness` whose stage-1 projections satisfy `FieldWitnessPlain`: the extracted main traces
satisfy every constraint of their circuit on every row. -/
theorem plain_of_extractedValid {P : Profile} {k : Key} {sys : System Goldilocks Digest} {θ : ℝ}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) {G : DomainSep.KeyedInput → Digest}
    {cl ms proofBytes : ByteArray} {l : Log ByteAns}
    (hacc : P.verifyBytesPinnedOf G (encodeKey k) cl ms proofBytes = true)
    (hv : ExtractedValidBytesKeyField k sys P.bounds θ l (pinnedBatchOf proofBytes)) :
    FieldWitness starkModel sys (emptyTrace sys) P.bounds
        (pinnedBatchOf proofBytes).batch.preamble (extractBytesKey k sys θ l proofBytes) ∧
      FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
        (pinnedBatchOf proofBytes).batch.preamble
        (fun h p => projTuple1 _ (extractBytesKey k sys θ l proofBytes h p)) := by
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := fixedTraceOk_emptyTrace_of_key hw hks hnf
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf proofBytes = pb := by simp [pinnedBatchOf, hb]
  refine ⟨hv.1, hv.1.plain hplainC hT ?_⟩
  rw [hbo]
  exact heights_of_pinnedBatchCheckOf hchk


/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key
without fixed traces, with the stage-1 tuples determined by the byte-level log, binary, at `v6`
(`logBlowup 2`, at least `128` queries, query proof of work `20`).** The key
`k` fits the wire format, passes `Key.check` and describes a pinned system `sys` without
preprocessed indices passing the checks of an admissible key; neither `balanceKeyOk` nor the
statement checks are assumed. For every byte-level adversary with at most `Q` queries on the
bytes of every key: the probability that `verifyBytesPinnedOf` accepts `k` with the adversary's
output while the family extracted at `θ = 569 / 1024` from the final byte-level log and the proof
(`ExtractedValidBytesKeyField`) is not a `FieldWitness` for the empty fixed traces, or its
stage-1 tuples are not the only pinned members of their stage-1 balls, is at most the bound of
`verifyBytesPinned_soundness_v6_569_noFixed_field`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_unique {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedKey_knowledgeField_of_ideal (Gr := PinnedWalk.pinnedGrammar P k sys) hw hck
    hks rfl s₀ (soundChals_binary hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
    fun hf => ⟨by rw [hf]; omega, fun hadv hadvS attempt => by
      rw [hma]
      exact GoldilocksExt3.knowledge_pinnedFieldNF_v6_569_all_sq P.bounds s₀ sys (emptyTrace sys)
        (preprocessedIndices_getD_eq_none hnf) (hf ▸ hbl) (hf ▸ hqn) (hf ▸ hqpow) hadm hpinOk
        hmainOk le_rfl le_rfl (hf ▸ hcpow) (by rw [hf, hqpow]; norm_num) (by norm_num) hadv
        hadvS attempt⟩

/-- **Knowledge soundness with balance in the field for a key without fixed traces, binary, at `v6`
(`logBlowup 2`, at least `128` queries, query proof of work `20`)**:
under the hypotheses of `verifyBytesPinned_knowledgeField_v6_569_noFixed_unique`, the family
extracted from the final byte-level log and the proof bytes (`extractBytesKey` at `θ = 569 / 1024`)
is a `FieldWitness` of the decoded preamble for the empty fixed traces, except with probability
the bound of `verifyBytesPinned_soundness_v6_569_noFixed_field`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitness starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (extractBytesKey k sys (569 / 1024) l (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_unique
    hw hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

/-- **The extracted main traces satisfy every constraint on every row, for a key without fixed
traces, binary, at `v6` (`logBlowup 2`, at least `128` queries, query proof of work `20`)**: for a
key whose constraints pass `Admissible.constraintsPlainOk`, the stage-1
projections of the family extracted at `θ = 569 / 1024` satisfy `FieldWitnessPlain` for the empty
fixed traces (degrees, every zero vanishing on every row of the main columns, the sender bound,
lookup balance in the field), except with probability the bound of
`verifyBytesPinned_soundness_v6_569_noFixed_plain_field`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_plain {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (fun h p =>
                  projTuple1 _ (extractBytesKey k sys (569 / 1024) l (output out.1).2.2 h p)))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_unique
    hw hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨⟨G, hG, hacc⟩, hnot⟩ =>
    ⟨⟨G, hG, hacc⟩, fun hv' => hnot (plain_of_extractedValid hw hck hks hnf hplainC hacc hv').2⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key
without fixed traces, with the stage-1 tuples determined by the byte-level log, at the FRI
parameters of the `EP1` preset `FriParams.compact400KBBalanced`, variable arity.** The key
`k` fits the wire format, passes `Key.check` and describes a pinned system `sys` without
preprocessed indices passing the checks of an admissible key; neither `balanceKeyOk` nor the
statement checks are assumed. For every byte-level adversary with at most `Q` queries on the
bytes of every key: the probability that `verifyBytesPinnedOf` accepts `k` with the adversary's
output while the family extracted at `θ = 77 / 256` from the final byte-level log and the proof
(`ExtractedValidBytesKeyField`) is not a `FieldWitness` for the empty fixed traces, or its
stage-1 tuples are not the only pinned members of their stage-1 balls, is at most the bound of
`verifyBytesPinned_soundness_v6_569_noFixed_field`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedKey_knowledgeField_of_ideal (Gr := PinnedWalkMulti.pinnedGrammarM P k sys) hw hck
    hks rfl s₀
    (soundChals_multi (VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced hfri) hadm hpinOk
      hmainOk le_rfl le_rfl s₀)
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.compact400KBBalanced]; omega,
      fun hadv hadvS attempt => by
        rw [VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced hfri]
        exact GoldilocksExt3.knowledge_pinnedFieldNF_compact400KBBalanced_all_sq P.bounds s₀ sys
          (emptyTrace sys) (preprocessedIndices_getD_eq_none hnf) (hf.trans hfri) hadm hpinOk
          hmainOk le_rfl
          le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **Knowledge soundness with balance in the field for a key without fixed traces, at the FRI
parameters of the `EP1` preset `FriParams.compact400KBBalanced`, variable arity**:
under the hypotheses of `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique`, the family
extracted from the final byte-level log and the proof bytes (`extractBytesKey` at `θ = 77 / 256`)
is a `FieldWitness` of the decoded preamble for the empty fixed traces, except with probability
the bound of `verifyBytesPinned_soundness_v6_569_noFixed_field`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitness starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (extractBytesKey k sys (77 / 256) l (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

/-- **The extracted main traces satisfy every constraint on every row, for a key without fixed
traces, at the FRI parameters of the `EP1` preset `FriParams.compact400KBBalanced`, variable
arity**: for a key whose constraints pass `Admissible.constraintsPlainOk`, the stage-1
projections of the family extracted at `θ = 77 / 256` satisfy `FieldWitnessPlain` for the empty
fixed traces (degrees, every zero vanishing on every row of the main columns, the sender bound,
lookup balance in the field), except with probability the bound of
`verifyBytesPinned_soundness_v6_569_noFixed_plain_field`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (fun h p =>
                  projTuple1 _ (extractBytesKey k sys (77 / 256) l (output out.1).2.2 h p)))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨⟨G, hG, hacc⟩, hnot⟩ =>
    ⟨⟨G, hG, hacc⟩, fun hv' => hnot (plain_of_extractedValid hw hck hks hnf hplainC hacc hv').2⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key
without fixed traces, with the stage-1 tuples determined by the byte-level log, at the FRI
parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`, variable arity.** The key
`k` fits the wire format, passes `Key.check` and describes a pinned system `sys` without
preprocessed indices passing the checks of an admissible key; neither `balanceKeyOk` nor the
statement checks are assumed. For every byte-level adversary with at most `Q` queries on the
bytes of every key: the probability that `verifyBytesPinnedOf` accepts `k` with the adversary's
output while the family extracted at `θ = 37 / 128` from the final byte-level log and the proof
(`ExtractedValidBytesKeyField`) is not a `FieldWitness` for the empty fixed traces, or its
stage-1 tuples are not the only pinned members of their stage-1 balls, is at most the bound of
`verifyBytesPinned_soundness_v6_569_noFixed_field`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedKey_knowledgeField_of_ideal (Gr := PinnedWalkMulti.pinnedGrammarM P k sys) hw hck
    hks rfl s₀
    (soundChals_multi (VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfri) hadm hpinOk
      hmainOk le_rfl le_rfl s₀)
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega,
      fun hadv hadvS attempt => by
        rw [VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfri]
        exact GoldilocksExt3.knowledge_pinnedFieldNF_ultraCompact400KBZk_all_sq P.bounds s₀ sys
          (emptyTrace sys) (preprocessedIndices_getD_eq_none hnf) (hf.trans hfri) hadm hpinOk
          hmainOk le_rfl
          le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **Knowledge soundness with balance in the field for a key without fixed traces, at the FRI
parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`, variable arity**:
under the hypotheses of `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique`, the family
extracted from the final byte-level log and the proof bytes (`extractBytesKey` at `θ = 37 / 128`)
is a `FieldWitness` of the decoded preamble for the empty fixed traces, except with probability
the bound of `verifyBytesPinned_soundness_v6_569_noFixed_field`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitness starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (extractBytesKey k sys (37 / 128) l (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

/-- **The extracted main traces satisfy every constraint on every row, for a key without fixed
traces, at the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`, variable arity**:
for a key whose constraints pass `Admissible.constraintsPlainOk`, the stage-1
projections of the family extracted at `θ = 37 / 128` satisfy `FieldWitnessPlain` for the empty
fixed traces (degrees, every zero vanishing on every row of the main columns, the sender bound,
lookup balance in the field), except with probability the bound of
`verifyBytesPinned_soundness_v6_569_noFixed_plain_field`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (fun h p =>
                  projTuple1 _ (extractBytesKey k sys (37 / 128) l (output out.1).2.2 h p)))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨⟨G, hG, hacc⟩, hnot⟩ =>
    ⟨⟨G, hG, hacc⟩, fun hv' => hnot (plain_of_extractedValid hw hck hks hnf hplainC hacc hv').2⟩)
      _ _).trans (h A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed

import CryptixProofs.CertiFRI.P3.ByteLinkPinnedCost
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedSound
import CryptixProofs.CertiFRI.P3.ByteLinkUnpinnedFixedMulti

/-!
# The transcript simulators of the unpinned byte-level checks, with a weighted count

The counterpart of `P3/ByteLinkPinnedCost.lean` for the batch verifier without stage-1 pinning.
The grammars of the unpinned verifier (`unpinnedGrammarWith T`, binary and variable-arity, and the
family grammar `unpinnedGrammarFam T` of generated keys) read each message from its own bytes,
and carry at most `S + 1` digests per message. With `queryBound_simStep_load`
(`P3/TranscriptSimCost.lean`) their transcript simulators answer a byte-level query `x` with at
most `transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries.

## Main results

* `unpinnedGrammarWith_parsesBytes`, `unpinnedGrammarFam_parsesBytes`: the unpinned grammars
  read each message from its own bytes.
* `queryBound_simulator_load`: the step of the simulator of `P3/TranscriptSim.lean` for a grammar
  that reads each message from its own bytes costs `transcriptLoad sep G.maxDigests x + 9`.
* `BatchTranscriptSimulationCost`: `BatchTranscriptSimulationSq` with a per-query bound `κ x`.
* `batchTranscriptSimulationCost`, `batchTranscriptSimulationCostM`: the simulators of the binary
  and variable-arity batch checks, with `κ x = transcriptLoad .v6Batch (S + 1) x + 9`.
* `fixedBatchTranscriptSimulationCost`, `fixedBatchTranscriptSimulationCostM`: the simulators of
  the checks of a generated key, with the same `κ`.
-/

namespace Cryptix.CertiFRI.P3.TranscriptSim

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle IdealCoords Cryptix.CertiFRI.P3.Wire UnpinnedWalk

/-- **The grammar of the batch verifier without stage-1 pinning reads each message from its own
bytes**, for any opening rounds `T`. -/
theorem unpinnedGrammarWith_parsesBytes (T : FriTail) (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) : ParsesBytes (unpinnedGrammarWith T P key sys) :=
  fun _ _ _ h => (unpinnedGrammarWith_parse_spec key h).2

/-- **The grammar of the binary unpinned verifier reads each message from its own bytes.** -/
theorem unpinnedGrammar_parsesBytes (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ParsesBytes (unpinnedGrammar P key sys) :=
  unpinnedGrammarWith_parsesBytes binaryTail P key sys

/-- **The grammar of the variable-arity unpinned verifier reads each message from its own
bytes.** -/
theorem unpinnedGrammarM_parsesBytes (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ParsesBytes (unpinnedGrammarM P key sys) :=
  unpinnedGrammarWith_parsesBytes multiTail P key sys

/-- **The family grammar of the unpinned verifier reads each message from its own bytes.** -/
theorem unpinnedGrammarFam_parsesBytes (T : FriTail) (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) : ParsesBytes (unpinnedGrammarFam T P key sys) := by
  intro hist b m h
  by_cases hnil : hist = []
  · subst hnil
    exact (unpinnedGrammarFam_parse_nil_spec key h).2
  · rw [unpinnedGrammarFam_parse_cons key _ hnil] at h
    exact (unpinnedGrammarWith_parse_spec key h).2

theorem unpinnedGrammar_maxDigests (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    (unpinnedGrammar P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

theorem unpinnedGrammarM_maxDigests (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    (unpinnedGrammarM P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- **The step of the transcript simulator costs `transcriptLoad sep G.maxDigests x + 9`
coordinate queries** on the byte-level query `x`, for a grammar that reads each message from its
own bytes. -/
theorem queryBound_simulator_load (W : Digest ≃ (Fin 4 → UInt64)) (sep : DomainSep) (G : Grammar)
    (hG : ParsesBytes G) (s₀ z₀ : Digest) {Att : Type}
    (accepts : (∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) → Att → Bool)
    (Accepts : Log ByteAns → Att → Prop)
    (hsound : ∀ l st l' L a, Reach W sep G s₀ l st l' →
      CoordsOf (IdealCoords.idealCoords fslots slots 64) L l' →
      ¬ ByteLinkHybrid.HybridBad z₀ l → ¬ ByteLinkHybrid.SpongeBad s₀ L → Accepts l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) → accepts f a = true) :
    ∀ s l x, ((simulator W sep G s₀ z₀ accepts Accepts hsound).step s l x).QueryBound
      (transcriptLoad sep G.maxDigests x + 9) :=
  fun s _ x => queryBound_simStep_load W sep G hG s₀ s x

end Cryptix.CertiFRI.P3.TranscriptSim

namespace Cryptix.CertiFRI.P3.UnpinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim ByteFaithful ChainCoupling

/-- **The transcript simulator of the batch check, with a weighted count**:
`BatchTranscriptSimulationSq`, with a simulator that answers the byte-level query `x` with at most
`κ x` coordinate queries. -/
def BatchTranscriptSimulationCost (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N c csq : ℕ) (κ : DomainSep.KeyedInput → ℕ) : Prop :=
  ∃ (verifyM : Batch → OracleComp ByteAns Bool) (Accepts : Log ByteAns → Batch → Prop)
    (z₀ : Digest),
    ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    ∃ S : IdealSimulator fslots slots width s₀ z₀
      (fun f b => if P.multiArity then batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f b
        else batchTensorPrunedSpongeAccepts s₀ starkModel sys f b) Accepts c,
      (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq) ∧
      ∀ s l x, (S.step s l x).QueryBound (κ x)

/-- **The transcript simulator of the binary batch check, with a weighted count**: at most
`S + 11` coordinate queries, at most `5` of them coordinates of squeeze queries, and at most
`transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries on the byte-level query `x`. -/
theorem batchTranscriptSimulationCost {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = false) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    BatchTranscriptSimulationCost P key sys s₀ fslots slots 64
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11) 5
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props binaryTail P key sys
  have hcoup := PinnedSim.coupling_of (fslots := fslots) (slots := slots) (s₀ := s₀) h₁ h₂ h₃
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatch P key sys
  refine ⟨verifyM, StrictAcceptsBatch P key sys,
    prefixDigest (unpinnedGrammar P key sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Batch (unpinnedGrammar P key sys) s₀
      (prefixDigest (unpinnedGrammar P key sys).initBytes) _ _ ?_,
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x,
    fun s _ x => queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (unpinnedGrammar_parsesBytes P key sys) s₀ s x⟩
  intro l st l' L b hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  simp only [hma, Bool.false_eq_true, ↓reduceIte]
  unfold batchTensorPrunedSpongeAccepts batchTensorPrunedAccepts
  exact unpinned_walk hNp hfslots hslots s₀ (hcoup l st l' L f hr hco hb hb' hf) b hs.1 _ _ hs.2

/-- **The transcript simulator of the variable-arity batch check, with a weighted count**: at
most `S + 11` coordinate queries, at most `5` of them coordinates of squeeze queries, and at most
`transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries on the byte-level query `x`. -/
theorem batchTranscriptSimulationCostM {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    BatchTranscriptSimulationCost P key sys s₀ fslots slots 64
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11) 5
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props multiTail P key sys
  have hcoup := PinnedSim.coupling_of (fslots := fslots) (slots := slots) (s₀ := s₀) h₁ h₂ h₃
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatch P key sys
  refine ⟨verifyM, StrictAcceptsBatch P key sys,
    prefixDigest (unpinnedGrammarM P key sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Batch (unpinnedGrammarM P key sys) s₀
      (prefixDigest (unpinnedGrammarM P key sys).initBytes) _ _ ?_,
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x,
    fun s _ x => queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (unpinnedGrammarM_parsesBytes P key sys) s₀ s x⟩
  intro l st l' L b hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [↓reduceIte] at hs
  simp only [hma, ↓reduceIte]
  unfold batchTensorMultiArityPrunedSpongeAccepts batchTensorMultiArityPrunedAccepts
  exact unpinnedM_walk hNp hfslots hslots s₀ (hcoup l st l' L f hr hco hb hb' hf) b hs.1 _ _ hs.2

/-- `BatchTranscriptSimulationCost` gives `BatchTranscriptSimulationSq`. -/
theorem BatchTranscriptSimulationCost.toSq {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {s₀ : Digest} {fslots slots width N c csq : ℕ}
    {κ : DomainSep.KeyedInput → ℕ}
    (h : BatchTranscriptSimulationCost P key sys s₀ fslots slots width N c csq κ) :
    BatchTranscriptSimulationSq P key sys s₀ fslots slots width N c csq := by
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq, _⟩ := h
  exact ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩

end Cryptix.CertiFRI.P3.UnpinnedWalk

namespace Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness IdealCoords TranscriptSim
  ByteFaithful ChainCoupling Cryptix.CertiFRI.P3.Wire GoldilocksExt3 ByteLinkPinnedFixed UnpinnedWalk

variable (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- `fixedBatchTranscriptSimulationCost`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedBatchTranscriptSimulationCostWith {qlog : Stark.Circuit Goldilocks → ℕ} (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × Batch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × Batch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => tensorFixedAcceptsWith (qlog := qlog) s₀ starkModel sys T f a) Accepts
        (P.bounds.shards + 11),
        (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5) ∧
        ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) := by
  obtain ⟨verifyM, hv, hfaith⟩ := (exists_fixedFaithfulBatchWith (qlog := qlog)) P k₀ sys T
  exact ⟨verifyM, FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T,
    prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀ _ _ _
      ((fixedBatchSoundWith (qlog := qlog)) P k₀ sys T hma hNp hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x,
    fun s _ x => queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (unpinnedGrammarFam_parsesBytes binaryTail P k₀ sys) s₀ s x⟩

/-- **The transcript simulator of the byte-level check of a generated key, with a weighted
count**: `fixedBatchTranscriptSimulationSq`, with at most `transcriptLoad .v6Batch (S + 1) x + 9`
coordinate queries on the byte-level query `x`. -/
theorem fixedBatchTranscriptSimulationCost (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × Batch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × Batch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => tensorFixedAccepts s₀ starkModel sys T f a) Accepts
        (P.bounds.shards + 11),
        (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5) ∧
        ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) :=
  fixedBatchTranscriptSimulationCostWith (qlog := Stark.quotientLog) (hma := hma) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (P := P) (k₀ := k₀) (sys := sys) (T := T)

/-- `fixedBatchTranscriptSimulationCostM`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedBatchTranscriptSimulationCostMWith {qlog : Stark.Circuit Goldilocks → ℕ} (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × Batch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × Batch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f a) Accepts
        (P.bounds.shards + 11),
        (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5) ∧
        ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) := by
  obtain ⟨verifyM, hv, hfaith⟩ := (exists_fixedFaithfulBatchWith (qlog := qlog)) P k₀ sys T
  exact ⟨verifyM, FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T,
    prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀ _ _ _
      ((fixedBatchSoundMWith (qlog := qlog)) P k₀ sys T hma hNp hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x,
    fun s _ x => queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (unpinnedGrammarFam_parsesBytes multiTail P k₀ sys) s₀ s x⟩

/-- **The transcript simulator of the byte-level check of a generated key, variable arity, with a
weighted count**: `fixedBatchTranscriptSimulationSqM`, with at most
`transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries on the byte-level query `x`. -/
theorem fixedBatchTranscriptSimulationCostM (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × Batch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × Batch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => tensorFixedMultiAccepts s₀ starkModel sys T f a) Accepts
        (P.bounds.shards + 11),
        (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5) ∧
        ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) :=
  fixedBatchTranscriptSimulationCostMWith (qlog := Stark.quotientLog) (hma := hma) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (P := P) (k₀ := k₀) (sys := sys) (T := T)

end Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed

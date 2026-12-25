import CryptixProofs.CertiFRI.P3.UnpinnedWalkMulti
import CryptixProofs.CertiFRI.P3.ByteLinkUnpinnedFixed
import CryptixProofs.CertiFRI.Exec.Stark.OneShardFamilyMulti

/-!
# The byte-level batch check of a variable-arity profile for a key generated from fixed traces

The counterpart of `P3/ByteLinkUnpinnedFixed.lean` for profiles that fold with variable arity
(`Profile.multiArity`), whose batch check runs `Stark.verifyBatchTensorMultiArity`. The byte-level
check `fixedBatchCheckOf`, its computation `exists_fixedFaithfulBatch` and the predicate
`FixedAcceptsBatch` are those of `P3/ByteLinkUnpinnedFixed.lean`; the transcript is read by the
family grammar with the variable-arity opening rounds (`unpinnedGrammarFam multiTail`).

## Main results

* `fixedBatchSoundM`: the transcript simulator of the family grammar is sound for
  `FixedAcceptsBatch` and the ideal variable-arity verifier for generated keys
  `tensorFixedMultiAccepts` (`Exec/Stark/OneShardFamilyMulti.lean`).
* `fixedBatchTranscriptSimulationSqM`: a computation of `fixedBatchCheckOf` with at most
  `fixedRootQueries + byteBatchQueries q S` queries and a simulator with at most `S + 11`
  coordinate queries, at most `5` of them squeeze coordinates, per byte-level query.
-/

namespace Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness IdealCoords TranscriptSim
  ByteFaithful ChainCoupling Cryptix.CertiFRI.P3.Wire GoldilocksExt3 ByteLinkPinnedFixed UnpinnedWalk

variable (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)

section Simulation

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- `fixedBatchSoundM`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedBatchSoundMWith {qlog : Stark.Circuit Goldilocks → ℕ} (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, Reach DigestWords.digestWords .v6Batch
        (unpinnedGrammarFam multiTail P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f a = true := by
  intro l st l' L a hr hco hb hb' hacc f hf
  obtain ⟨hroot, hs⟩ := hacc
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hR := hroot (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁] at hR
  have hs' := hs (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs'
  simp only [↓reduceIte] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := unpinnedGrammarFam_props multiTail P k₀ sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) p₁ p₂ p₃
    l st l' L f hr hco hb hb' hf
  unfold tensorFixedMultiAcceptsWith
  rw [hR, beq_self_eq_true, Bool.true_and]
  unfold batchTensorMultiArityPrunedSpongeAcceptsWith batchTensorMultiArityPrunedAcceptsWith
  exact unpinnedGrammarFamM_walkWith (qlog := qlog) (key := k₀) (key' := keyWith k₀ a.1) rfl hNp hfslots hslots s₀
    a.1 hc a.2 hs'.1 _ _ hs'.2

/-- **The transcript simulator of the variable-arity family grammar is sound for a generated
key.** -/
theorem fixedBatchSoundM (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, Reach DigestWords.digestWords .v6Batch
        (unpinnedGrammarFam multiTail P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      FixedAcceptsBatch P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        tensorFixedMultiAccepts s₀ starkModel sys T f a = true :=
  fixedBatchSoundMWith (qlog := Stark.quotientLog) (hma := hma) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (P := P) (k₀ := k₀) (sys := sys) (T := T)

/-- `fixedBatchTranscriptSimulationSqM`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedBatchTranscriptSimulationSqMWith {qlog : Stark.Circuit Goldilocks → ℕ} (hma : P.multiArity = true)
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
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 := by
  obtain ⟨verifyM, hv, hfaith⟩ := (exists_fixedFaithfulBatchWith (qlog := qlog)) P k₀ sys T
  exact ⟨verifyM, FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T,
    prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀ _ _ _
      ((fixedBatchSoundMWith (qlog := qlog)) P k₀ sys T hma hNp hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x⟩

/-- **The transcript simulator of the byte-level check of a generated key, variable arity**: a
computation of `fixedBatchCheckOf` with at most `fixedRootQueries + byteBatchQueries q S` queries,
and a simulator for `tensorFixedMultiAccepts` with at most `S + 11` coordinate queries, at most
`5` of them coordinates of squeeze queries, per byte-level query. -/
theorem fixedBatchTranscriptSimulationSqM (hma : P.multiArity = true)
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
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
  fixedBatchTranscriptSimulationSqMWith (qlog := Stark.quotientLog) (hma := hma) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (P := P) (k₀ := k₀) (sys := sys) (T := T)

end Simulation

end Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed

import CryptixProofs.CertiFRI.P3.PinnedWalkMultiFamily
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixed

/-!
# The variable-arity pinned byte-level verifier for a key generated from fixed traces

The transcript simulator of `P3/TranscriptSim.lean` with the family grammar of the variable-arity
pinned verifier (`PinnedWalkMulti.pinnedGrammarFamM`) is sound for the byte-level check of a
generated key (`ByteLinkPinnedFixed.fixedCheckOf`, whose computation and query count are those of
`ByteLinkPinnedFixed.exists_fixedFaithful`, for either arity) and the field-level verifier
`pinnedFixedAccepts` with variable arity, for profiles that fold with variable arity.

## Main results

* `fixedSoundM`: the soundness statement of the simulator, from the coupling of the family
  grammar and its walk at the member `d`.
* `pinnedFixedTranscriptSimulationSqM`: a computation of `fixedCheckOf` with at most
  `fixedRootQueries + pinnedBatchQueries q S` queries, and a simulator for `pinnedFixedAccepts`
  with at most `S + 11` coordinate queries, at most `5` of them coordinates of squeeze queries,
  per byte-level query.
-/

namespace Cryptix.CertiFRI.P3.ByteLinkPinnedFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned IdealCoords TranscriptSim
  ByteFaithful ChainCoupling Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalkMulti

variable (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- **The transcript simulator of the variable-arity family grammar is sound for a generated
key.** -/
theorem fixedSoundM (hma : P.multiArity = true) {L : ℕ} (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L' a, Reach DigestWords.digestWords .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L' l' →
      ¬ HybridBad (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes) l → ¬ SpongeBad s₀ L' →
      FixedAccepts P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L'.dlookup x = some y → f x = y) →
        pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a = true := by
  intro l st l' L' a hr hco hb hb' hacc f hf
  obtain ⟨hroot, hs⟩ := hacc
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hR := hroot (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁] at hR
  have hs' := hs (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := pinnedGrammarFamM_props P k₀ sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) p₁ p₂ p₃
    l st l' L' f hr hco hb hb' hf
  unfold pinnedFixedAccepts
  rw [hR, beq_self_eq_true, Bool.true_and]
  unfold batchPinnedPrunedSpongeAccepts
  rw [hma]
  exact pinnedGrammarFamM_walk k₀ (key' := keyWith k₀ a.1) rfl hadm hpinOk hmainOk hfslots hslots
    s₀ a.1 l f hc a.2 hs'.1 _ _ hs'.2

/-- **The transcript simulator of the byte-level check of a generated key, variable arity**: a
computation of `fixedCheckOf` with at most `fixedRootQueries + pinnedBatchQueries q S` queries, and
a simulator for `pinnedFixedAccepts` with at most `S + 11` coordinate queries, at most `5` of them
coordinates of squeeze queries, per byte-level query. -/
theorem pinnedFixedTranscriptSimulationSqM (hma : P.multiArity = true) {L : ℕ}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × PinnedBatch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a) Accepts
        (P.bounds.shards + 11),
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  exact ⟨verifyM, FixedAccepts P k₀ sys T, prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes, hv,
    hfaith, simulator DigestWords.digestWords .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ _ _ _
      (fixedSoundM P k₀ sys T hma hadm hpinOk hmainOk hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x⟩

end Cryptix.CertiFRI.P3.ByteLinkPinnedFixed

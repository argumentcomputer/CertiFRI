import CryptixProofs.CertiFRI.P3.ByteLinkPinnedCost
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixedMulti
import CryptixProofs.CertiFRI.P3.TightBoundDefs

/-!
# The transcript simulators of the variable-arity pinned byte-level checks, with a weighted count

The counterpart of `P3/ByteLinkPinnedCost.lean` for profiles that fold with variable arity. The
grammars of the variable-arity pinned verifier (`PinnedWalkMulti.pinnedGrammarM` for a key, and
the family grammar `PinnedWalkMulti.pinnedGrammarFamM` of generated keys) read each message from
its own bytes and carry at most `S + 1` digests per message. With `queryBound_simStep_load`
(`P3/TranscriptSimCost.lean`) their transcript simulators answer a byte-level query `x` with at
most `transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries.

For a key without fixed traces there is no key generation (`N_T = 0`), and at the largest
transcript load `Q (S + 1)` the tight bound `tightBound S 0 N SQ Q W` is at most the bound with
`c = S + 11` and `M₀ = Q + N` (`TightBound.tightBound_noFixed_le_c`).

## Main results

* `pinnedGrammarM_parsesBytes`, `pinnedGrammarFamM_parsesBytes`: the variable-arity pinned
  grammars read each message from its own bytes.
* `PinnedWalkMulti.pinnedTranscriptSimulationCost_ofM`,
  `PinnedWalkMulti.pinnedTranscriptSimulationCostM`: the simulator of the variable-arity pinned
  check, with `κ x = transcriptLoad .v6Batch (S + 1) x + 9`.
* `ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCostM`: the simulator of the variable-arity
  check of a generated key, with the same `κ`.
* `TightBound.tightBound_noFixed_le_c`.
-/

namespace Cryptix.CertiFRI.P3.TranscriptSim

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire

/-- **The grammar of the variable-arity pinned verifier reads each message from its own
bytes.** -/
theorem pinnedGrammarM_parsesBytes (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ParsesBytes (PinnedWalkMulti.pinnedGrammarM P key sys) :=
  fun _ _ _ h => (PinnedWalkMulti.pinnedGrammarM_parse_spec key h).2

/-- **The variable-arity family grammar reads each message from its own bytes.** -/
theorem pinnedGrammarFamM_parsesBytes (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) : ParsesBytes (PinnedWalkMulti.pinnedGrammarFamM P key sys) := by
  intro hist b m h
  by_cases hnil : hist = []
  · subst hnil
    rw [PinnedWalkMulti.pinnedGrammarFamM_parse_nil_eq] at h
    exact (PinnedWalkFamily.pinnedGrammarFam_parse_nil_spec key h).2
  · rw [PinnedWalkMulti.pinnedGrammarFamM_parse_cons key _ hnil] at h
    exact (PinnedWalkMulti.pinnedGrammarM_parse_spec key h).2

end Cryptix.CertiFRI.P3.TranscriptSim

namespace Cryptix.CertiFRI.P3.PinnedWalkMulti

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteLinkPinned
open Cryptix.CertiFRI.P3.Wire

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- **`PinnedTranscriptSimulationCost` from the coupling and the walk, variable arity**, for a
grammar that reads each message from its own bytes: at most
`transcriptLoad .v6Batch G.maxDigests x + 9` coordinate queries on the byte-level query `x`, at
most `5` of them coordinates of squeeze queries. -/
theorem pinnedTranscriptSimulationCost_ofM {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = true) {G : Grammar} {s₀ : Digest}
    (hG : ParsesBytes G) (hcoup : PinnedSim.Coupling G s₀ fslots slots)
    (hwalk : WalkM P key sys G s₀ fslots slots) :
    PinnedTranscriptSimulationCost P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun x => transcriptLoad .v6Batch G.maxDigests x + 9) 5 := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithful P key sys
  refine ⟨verifyM, StrictAccepts P key sys, prefixDigest G.initBytes, hv, hfaith, _,
    simulator DigestWords.digestWords .v6Batch G s₀ (prefixDigest G.initBytes) _ _ ?_,
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch G s₀ s x,
    fun s _ x => queryBound_simStep_load DigestWords.digestWords .v6Batch G hG s₀ s x⟩
  intro l st l' L pb hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs
  unfold batchPinnedPrunedSpongeAccepts
  rw [hma]
  exact hwalk l f (hcoup l st l' L f hr hco hb hb' hf) pb hs.1 _ _ hs.2

/-- **The transcript simulator of the variable-arity pinned byte-level check, with a weighted
count**: at most `transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries on the byte-level
query `x`, at most `5` of them coordinates of squeeze queries. -/
theorem pinnedTranscriptSimulationCostM {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {L : ℕ} (hma : P.multiArity = true)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    PinnedTranscriptSimulationCost P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) 5 := by
  obtain ⟨h₁, h₂, h₃⟩ := pinnedGrammarM_props P key sys
  have h := pinnedTranscriptSimulationCost_ofM hma (pinnedGrammarM_parsesBytes P key sys)
    (PinnedSim.coupling_of (s₀ := s₀) h₁ h₂ h₃)
    (pinnedWalkM_walk hadm hpinOk hmainOk hfslots hslots s₀)
  rwa [pinnedGrammarM_maxDigests] at h

end Cryptix.CertiFRI.P3.PinnedWalkMulti

namespace Cryptix.CertiFRI.P3.ByteLinkPinnedFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned IdealCoords TranscriptSim
  ByteFaithful ChainCoupling Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalkMulti

variable (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- **The transcript simulator of the byte-level check of a generated key, variable arity, with a
weighted count**: `pinnedFixedTranscriptSimulationSqM`, with at most
`transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries on the byte-level query `x`. -/
theorem pinnedFixedTranscriptSimulationCostM (hma : P.multiArity = true) {L : ℕ}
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
        (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5) ∧
        ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  exact ⟨verifyM, FixedAccepts P k₀ sys T, prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes, hv,
    hfaith, simulator DigestWords.digestWords .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ _ _ _
      (fixedSoundM P k₀ sys T hma hadm hpinOk hmainOk hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x,
    fun s _ x => by
      have h := queryBound_simStep_load DigestWords.digestWords .v6Batch _
        (pinnedGrammarFamM_parsesBytes P k₀ sys) s₀ s x
      rwa [pinnedGrammarFamM_maxDigests] at h⟩

end Cryptix.CertiFRI.P3.ByteLinkPinnedFixed

namespace Cryptix.CertiFRI.P3.TightBound

/-- **Without fixed traces, at the largest transcript load, the tight bound is at most the bound
with `c = S + 11`**: `tightBound S 0 N SQ Q (Q (S + 1))` is at most the bound of the byte-level
theorems for keys without fixed traces, with `M₀ = Q + N`. -/
theorem tightBound_noFixed_le_c (S N SQ Q : ℕ) :
    tightBound S 0 N SQ Q (Q * (S + 1)) ≤
      ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
        3 * (((S + 11) * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
          1 / 2 ^ 256 * (((S + 11) * (Q + N) : ℕ) : ℝ) *
            ((((S + 11) * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  have h := tightBound_le_c S 0 N SQ Q
  simp only [Nat.zero_add, Nat.add_zero] at h
  exact h

end Cryptix.CertiFRI.P3.TightBound

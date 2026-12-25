import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleEp1
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiTight

/-!
# Random-oracle soundness of the compact single-proof verifier at the tight bound

The theorems of `P3/VerifyBytesCompactSingleEp1.lean`, with their hypotheses and events, for every
adversary with at most `Q` queries and every `W` bounding its transcript load on every key in the
single-proof domain (`QueryCost (transcriptLoad .v6Single 2) W`), at the bound
`tightBound 1 N_T N SQ Q W` (`P3/TightBoundDefs.lean`):

`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = 11 (2 N_T + N) + W + 9 Q`,

with `N_T = 0` for keys without fixed traces. The single-proof grammars read each message from its
own bytes and carry at most two digests per message, so their transcript simulators answer a
byte-level query `x` with at most `transcriptLoad .v6Single 2 x + 9` coordinate queries
(`TranscriptSim.queryBound_simStep_load`), and the transcript hybrid is charged at the weighted
cost `M` of the byte-level experiment. The counterpart of `P3/VerifyBytesUnpinnedMultiTight.lean`.

## Main results

* `singleTranscriptSimulationCost`, `fixedSingleTranscriptSimulationCostM`: the simulators of
  `P3/VerifyBytesCompactSingleSound.lean` and `P3/VerifyBytesCompactSingleKeyed.lean` with the
  weighted count.
* `verifyCompactSingleBytes_keyed_of_ideal_tight`,
  `verifyCompactSingleBytes_keyed_field_of_ideal_tight`,
  `verifyCompactSingleBytes_noFixed_field_of_ideal_tight`: from the field-level bound.
* At `ep1Balanced`, `ep1UltraZk`, `ep1Fast`:
  `verifyCompactSingleBytes_soundness_<preset>_keyed_tight`, `..._keyed_field_tight`,
  `..._keyed_plain_field_tight`, `..._noFixed_field_tight`, `..._noFixed_plain_field_tight`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesCompactSingle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed
  TightBound

/-! ## The simulators with a weighted count -/

section Cost

/-- **The single-proof grammar reads each message from its own bytes.** -/
theorem singleGrammar_parsesBytes (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ParsesBytes (singleGrammar P key sys) :=
  fun _ _ _ h => (singleGrammar_parse_spec key h).2

/-- **The family grammar of the single-proof verifier reads each message from its own bytes.** -/
theorem singleGrammarFam_parsesBytes (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ParsesBytes (singleGrammarFam P key sys) := by
  intro hist b m h
  by_cases hnil : hist = []
  · subst hnil
    exact (singleGrammarFam_parse_nil_spec h).2
  · rw [singleGrammarFam_parse_cons _ hnil] at h
    exact (singleGrammar_parse_spec key h).2

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- `singleSound`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem singleSoundWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, Reach DigestWords.digestWords .v6Single (singleGrammar P key sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (singleGrammar P key sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      StrictAcceptsSingleWith (qlog := qlog) P key sys l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f a = true := by
  obtain ⟨h₁, h₂, h₃⟩ := singleGrammar_props P key sys
  intro l st l' L a hr hco hb hb' hacc f hf
  have hc : CouplingFacts .v6Single l (singleGrammar P key sys) s₀ f :=
    SimCoupling.couplingFacts_of_reach .v6Single (singleGrammar P key sys) s₀ h₁ h₂ h₃ hr hco
      hb hb' hf
  have hs := hacc (mergedOracle (sep := .v6Single) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, Bool.and_eq_true] at hs
  unfold verifyTensorMultiArityPrunedSpongeAcceptsWith verifyTensorMultiArityPrunedAcceptsWith
  exact (single_walkWith (qlog := qlog)) hNp hfslots hslots s₀ hc
    (prunedMmcs (inputHasher GoldilocksExt3.starkModel.toFieldModel (hasherOf (spongeToFS s₀ f))))
    (prunedMmcs (friHasher GoldilocksExt3.starkModel.toFieldModel (hasherOf (spongeToFS s₀ f))))
    a.claims a.proof (preambleCoveredOk_of_preambleChecks hs.1) hs.2

/-- **The transcript simulator of the single-proof grammar is sound** for the single check and the
ideal single-proof verifier. -/
theorem singleSound {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, Reach DigestWords.digestWords .v6Single (singleGrammar P key sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (singleGrammar P key sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      StrictAcceptsSingle P key sys l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f a = true :=
  singleSoundWith (qlog := Stark.quotientLog) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀)

/-- `singleTranscriptSimulationCost`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem singleTranscriptSimulationCostWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
      (z₀ : Digest),
      ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G key sys a.claims a.proof)
        (ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f a) Accepts 12,
        (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5) ∧
        ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Single 2 x + 9) := by
  obtain ⟨verifyM, hv, hfaith⟩ := (exists_faithfulSingleWith (qlog := qlog)) hma key sys
  exact ⟨verifyM, StrictAcceptsSingleWith (qlog := qlog) P key sys,
    prefixDigest (singleGrammar P key sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Single (singleGrammar P key sys) s₀
      (prefixDigest (singleGrammar P key sys).initBytes) _ _
      ((singleSoundWith (qlog := qlog)) hNp hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Single _ s₀ s x,
    fun s _ x => queryBound_simStep_load DigestWords.digestWords .v6Single _
      (singleGrammar_parsesBytes P key sys) s₀ s x⟩

/-- **The transcript simulator of the single check, with a weighted count**: the simulator of
`singleTranscriptSimulationSq`, with at most `transcriptLoad .v6Single 2 x + 9` coordinate queries
on the byte-level query `x`. -/
theorem singleTranscriptSimulationCost {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
      (z₀ : Digest),
      ComputesByteVerifier (fun G a => P.singleCheckOf G key sys a.claims a.proof)
        (ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f a) Accepts 12,
        (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5) ∧
        ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Single 2 x + 9) :=
  singleTranscriptSimulationCostWith (qlog := Stark.quotientLog) (hma := hma) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀)

/-- `fixedSingleTranscriptSimulationCostM`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedSingleTranscriptSimulationCostMWith {qlog : Stark.Circuit Goldilocks → ℕ} (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
      (z₀ : Digest),
      ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f a) Accepts 12,
        (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5) ∧
        ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Single 2 x + 9) := by
  obtain ⟨verifyM, hv, hfaith⟩ := (exists_fixedFaithfulSingleWith (qlog := qlog)) P k₀ sys T hma
  exact ⟨verifyM, FixedAcceptsSingleWith (qlog := qlog) P k₀ sys T,
    prefixDigest (singleGrammarFam P k₀ sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Single (singleGrammarFam P k₀ sys) s₀ _ _ _
      ((fixedSingleSoundMWith (qlog := qlog)) P k₀ sys T hNp hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Single _ s₀ s x,
    fun s _ x => queryBound_simStep_load DigestWords.digestWords .v6Single _
      (singleGrammarFam_parsesBytes P k₀ sys) s₀ s x⟩

/-- **The transcript simulator of the byte-level check of a generated key on a single proof,
with a weighted count**: the simulator of `fixedSingleTranscriptSimulationSqM`, with at most
`transcriptLoad .v6Single 2 x + 9` coordinate queries on the byte-level query `x`. -/
theorem fixedSingleTranscriptSimulationCostM (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
      (z₀ : Digest),
      ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => singleTensorFixedMultiAccepts s₀ starkModel sys T f a) Accepts 12,
        (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5) ∧
        ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Single 2 x + 9) :=
  fixedSingleTranscriptSimulationCostMWith (qlog := Stark.quotientLog) (P := P) (k₀ := k₀) (sys := sys) (T := T) (hma := hma) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀)

/-- **The weighted cost of key generation and the adversary, in the single-proof domain**: eleven
per query of key generation, nine per query of the adversary, and its transcript load. -/
theorem queryCost_keyedAdversaryS (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) {A : Type} {adv : ByteArray → OracleComp ByteAns A}
    {Q W : ℕ} (hadv : ∀ vk, (adv vk).QueryBound Q)
    (hload : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) :
    (keyedAdversary k₀ sys T adv).QueryCost (fun x => transcriptLoad .v6Single 2 x + 9)
      (fixedRootQueries starkModel sys T * (1 + 10) + (W + Q * 9)) :=
  ((queryBound_keygenRootComp .v6Batch sys T).queryCost
    (wt := fun x => transcriptLoad .v6Single 2 x + 9) (k := 1 + 10)
    (fun x => by have := transcriptLoad_le .v6Single 2 x; omega)).bind fun _ =>
    (((hload _).add_const (hadv _) 9).bind fun _ => queryCost_pure _ 0).mono (by omega)

end Cost

/-! ## The byte-level experiment with a weighted count -/

/-- `prob_byteExperimentSingle_le_cost`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem prob_byteExperimentSingle_le_costWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {s₀ z₀ : Digest} {fslots slots N c csq : ℕ}
    (hcap : 0 < sys.fri.maxLogArity)
    {verifyM : SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    {Accepts : Log ByteAns → SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop}
    (hv : ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G key sys a.claims a.proof) N
      verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots 64 s₀ z₀
      (fun f a => verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f a) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    (E : SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop) (ε : ℕ → ℕ → ℝ)
    (hideal : ∀ {A : Type} {adv : OracleComp (ByteLinkHybrid.IdealAns fslots slots 64) A}
      {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l => ∃ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) =
                true ∧
              CoveredPruned P.bounds.toBounds (attempt out.1) ∧ E (attempt out.1))
          (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap P.bounds.toBounds adv
            attempt) [] ≤ ε Q Qs)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) {M : ℕ}
    (hM : (byteExperiment verifyM adv attempt).QueryCost κ M) :
    prob (fun out _ => out.2 = true ∧ E (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ε M (csq * (Q + N)) + hybridLossCost M (Q + N) := by
  have hlink := prob_byteExperiment_le_hybridLossCost S hcost hv hfaith adv hadv attempt hM E
      (fun a => CoveredPruned P.bounds.toBounds a ∧ E a)
      (fun _ _ hacc hbad => ⟨(singleCovered_of_singleCheckOfWith (qlog := qlog)) hacc, hbad⟩)
      (fun a => experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap P.bounds.toBounds
        (.pure a) attempt)
      (fun a l out l'' h => by
        obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
        obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
        exact outcome_bind_pure_fst h₂)
  have hid := hideal (S.queryBound_adversary_of_cost hcost attempt hM)
    (S.queryBoundOn_adversary hsq hv.queryBound hadv attempt) attempt
  refine hlink.trans (add_le_add (le_trans (prob_mono ?_ _ _) hid) le_rfl)
  intro out l hE
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad⟩

/-- **The byte-level experiment against the single check, from an ideal bound, with a weighted
count**: `prob_byteExperimentSingle_le` with the ideal bound taken at the `κ`-cost `M` of the
byte-level experiment and the loss `hybridLossCost M (Q + N)`. -/
theorem prob_byteExperimentSingle_le_cost {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {s₀ z₀ : Digest} {fslots slots N c csq : ℕ}
    (hcap : 0 < sys.fri.maxLogArity)
    {verifyM : SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    {Accepts : Log ByteAns → SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop}
    (hv : ComputesByteVerifier (fun G a => P.singleCheckOf G key sys a.claims a.proof) N
      verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots 64 s₀ z₀
      (fun f a => verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f a) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    (E : SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop) (ε : ℕ → ℕ → ℝ)
    (hideal : ∀ {A : Type} {adv : OracleComp (ByteLinkHybrid.IdealAns fslots slots 64) A}
      {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l => ∃ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                true ∧
              CoveredPruned P.bounds.toBounds (attempt out.1) ∧ E (attempt out.1))
          (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap P.bounds.toBounds adv
            attempt) [] ≤ ε Q Qs)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) {M : ℕ}
    (hM : (byteExperiment verifyM adv attempt).QueryCost κ M) :
    prob (fun out _ => out.2 = true ∧ E (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ε M (csq * (Q + N)) + hybridLossCost M (Q + N) :=
  prob_byteExperimentSingle_le_costWith (qlog := Stark.quotientLog) (hcap := hcap) (hv := hv) (hfaith := hfaith) (S := S) (hsq := hsq) (hcost := hcost) (E := E) (ε := ε) (hideal := hideal) (adv := adv) (hadv := hadv) (attempt := attempt) (hM := hM)

/-! ## From the ideal-model bounds -/

/-- **One-shard byte-level soundness of the compact single-proof verifier for generated keys, from
the ideal-model bound, at the tight bound**: the hypotheses of
`verifyCompactSingleBytes_keyed_of_ideal`, for an adversary with at most `Q` queries and
transcript load at most `W` on every key, at the bound `tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_keyed_of_ideal_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
                CoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                Model.statementOk sys (Model.preambleClaims (attempt out.1).2.preamble)
                  (attempt out.1).2.preamble.messages = true ∧
                ¬ OneShardStatementHolds starkModel sys T P.bounds (attempt out.1).2.preamble)
          (experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
            adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  have hN1 : N = ByteQueries.byteBatchQueries sys.fri.numQueries 1 := by
    simp only [N, hshards1]
  have hSQ1 : SQ = shardQueriesPrunedSponge sys P.bounds.toBounds 32 := by
    simp only [SQ, hshards1, one_mul]
  rw [hN1, hSQ1]
  clear hN1 hSQ1
  set N₁ := ByteQueries.byteBatchQueries sys.fri.numQueries 1
  set SQ₁ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq, hcost⟩ :=
    fixedSingleTranscriptSimulationCostM (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
      (output p.2).2)
  have hκ : ∀ x, transcriptLoad .v6Single 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Single 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Single 2 x + 9) (tightQueries 1 NT N₁ Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Single 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryS k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let E : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop := fun a =>
    Model.statementOk sys (Model.preambleClaims a.2.preamble) a.2.preamble.messages = true ∧
      ¬ OneShardStatementHolds starkModel sys T P.bounds a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2 = true) ∧
        ¬ OneShardStatementHolds starkModel sys T P.bounds
          (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
            (output out.1.2).2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, hadmit⟩ :=
      fixedSingleCheckOf_of_verifyCompactSingleBytesOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [statementOk_withFixedCommit] at h
      show Model.statementOk sys (Model.preambleClaims (attempt out.1).2.preamble) #[] = true
      rw [preambleClaims_single]
      exact h
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    exact tightBound_nonneg _ _ _ _ _ _
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
      (sys.fri.numQueries + 1) 64) ((Digest × A) × Bool) := fun a =>
    experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLossCost S hcost hv hfaith
    (keyedAdversary k₀ sys T adv) hadvK attempt hM E
    (fun a => CoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedSingleCheckOf, Bool.and_eq_true] at h
      exact ⟨singleCovered_of_singleCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary_of_cost hcost attempt hM)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine le_tightBound_of_le ((prob_mono_of_outcome fun out l hout hE =>
    (hred out l hout hE).2).trans (hmain.trans
      (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal') le_rfl)))
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hst, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hst, hbad⟩

/-- **One-shard byte-level soundness of the compact single-proof verifier for generated keys,
with balance in the field, from the ideal-model bound, at the tight bound**: the hypotheses of
`verifyCompactSingleBytes_keyed_field_of_ideal`, at the bound `tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_keyed_field_of_ideal_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
                CoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                  (attempt out.1).2.preamble)
          (experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
            adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  have hN1 : N = ByteQueries.byteBatchQueries sys.fri.numQueries 1 := by
    simp only [N, hshards1]
  have hSQ1 : SQ = shardQueriesPrunedSponge sys P.bounds.toBounds 32 := by
    simp only [SQ, hshards1, one_mul]
  rw [hN1, hSQ1]
  clear hN1 hSQ1
  set N₁ := ByteQueries.byteBatchQueries sys.fri.numQueries 1
  set SQ₁ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq, hcost⟩ :=
    fixedSingleTranscriptSimulationCostM (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
      (output p.2).2)
  have hκ : ∀ x, transcriptLoad .v6Single 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Single 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Single 2 x + 9) (tightQueries 1 NT N₁ Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Single 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryS k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let E : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop := fun a =>
    ¬ OneShardStatementHoldsField starkModel sys T P.bounds a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2 = true) ∧
        ¬ OneShardStatementHoldsField starkModel sys T P.bounds
          (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
            (output out.1.2).2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, -⟩ :=
      fixedSingleCheckOf_of_verifyCompactSingleBytesOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    exact tightBound_nonneg _ _ _ _ _ _
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
      (sys.fri.numQueries + 1) 64) ((Digest × A) × Bool) := fun a =>
    experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLossCost S hcost hv hfaith
    (keyedAdversary k₀ sys T adv) hadvK attempt hM E
    (fun a => CoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedSingleCheckOf, Bool.and_eq_true] at h
      exact ⟨singleCovered_of_singleCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary_of_cost hcost attempt hM)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine le_tightBound_of_le ((prob_mono_of_outcome fun out l hout hE =>
    (hred out l hout hE).2).trans (hmain.trans
      (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal') le_rfl)))
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad⟩

/-- **One-shard byte-level soundness of the compact single-proof verifier for a key without fixed
traces, with balance in the field, from the ideal-model bound, at the tight bound**: the
hypotheses and the event of `verifyCompactSingleBytes_noFixed_field_of_ideal`, for an adversary
with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyCompactSingleBytes_noFixed_field_of_ideal_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hcapP : 0 < P.fri.maxLogArity)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A}
      {Q Qs : ℕ}, adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                  true ∧
                CoveredPruned P.bounds.toBounds (attempt out.1) ∧
                ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                  (attempt out.1).preamble)
          (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
            P.bounds.toBounds adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) ^ 2 /
              (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  have hN1 : N = ByteQueries.byteBatchQueries sys.fri.numQueries 1 := by
    simp only [N, hshards1]
  have hSQ1 : SQ = shardQueriesPrunedSponge sys P.bounds.toBounds 32 := by
    simp only [SQ, hshards1, one_mul]
  rw [hN1, hSQ1]
  clear hN1 hSQ1
  set N₁ := ByteQueries.byteBatchQueries sys.fri.numQueries 1
  set SQ₁ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq, hcost⟩ :=
    singleTranscriptSimulationCost (key := k) (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) hma hNp (le_max_left _ _) le_rfl s₀
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      exact hf (verifyCompactSingleBytesOf_singleCheck hdec hks hacc).1
    · rw [prob_false]
      exact tightBound_nonneg _ _ _ _ _ _
  have hκ : ∀ x, transcriptLoad .v6Single 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Single 2 x; omega
  have hM : (byteExperiment verifyM (adv (encodeKey k))
      fun a => compactSingleOf k.compactShape (output a).1 (output a).2).QueryCost
      (fun x => transcriptLoad .v6Single 2 x + 9) (tightQueries 1 0 N₁ Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Single 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ) ((hload _).add_const (hadv _) 9) _).mono
      (le_of_eq (by unfold tightQueries; ring))
  let E : SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop := fun a =>
    ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds a.preamble
  have hmain := prob_byteExperimentSingle_le_cost (hf ▸ hcapP) hv hfaith S hsq hcost E
    (fun Q Qs => (Qs + SQ₁ : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ₁ : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest))
    (fun hadv hadvS attempt => hideal hf hadv hadvS attempt) (adv (encodeKey k)) (hadv _)
    (fun a => compactSingleOf k.compactShape (output a).1 (output a).2) hM
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hmain
  refine le_tightBound_zero_of_le ((prob_mono_of_outcome fun out l hout hE => ?_).trans hmain)
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  refine ⟨?_, hbad⟩
  rw [byteExperiment_accepts hv _ _ hout G hG]
  exact (verifyCompactSingleBytesOf_singleCheck hdec hks hacc).2.1

/-! ## `FriParams.compact400KBBalanced` -/

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, at `FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event of
`verifyCompactSingleBytes_soundness_ep1Balanced_keyed`, for an adversary with at most `Q` queries and
transcript load at most `W` on every key, at the bound `tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyCompactSingleBytes_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMulti_compact400KBBalanced_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with lookup balance in the field, at `FriParams.compact400KBBalanced`, at the tight bound**: the
hypotheses and the event of `verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyCompactSingleBytes_keyed_field_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMultiField_compact400KBBalanced_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event of
`verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_tight hw hck hks hT hshards1 hfri hadm
      hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyCompactSingleBytesOf (multiArity_of_compact400KBBalanced hfri) hdec hsys
          hG.2))⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with lookup balance in the field, at `FriParams.compact400KBBalanced`, at the tight bound**: the
hypotheses and the event of `verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field`, for an
adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W :=
  verifyCompactSingleBytes_noFixed_field_of_ideal_tight hw hck hks hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleNoFixedField_compact400KBBalanced_checked_sq s₀ sys P.bounds (hf.trans hfri) hadm
        hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event of
`verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field`, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_tight hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck hdec hks hacc
  exact OneShardStatementHoldsField.plain hS hplainC hT
    (heights_of_singleCheckOf (multiArity_of_compact400KBBalanced hfri) hchk)

/-! ## `FriParams.ultraCompact400KBZk` -/

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, at `FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event of
`verifyCompactSingleBytes_soundness_ep1UltraZk_keyed`, for an adversary with at most `Q` queries and
transcript load at most `W` on every key, at the bound `tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyCompactSingleBytes_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMulti_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with lookup balance in the field, at `FriParams.ultraCompact400KBZk`, at the tight bound**: the
hypotheses and the event of `verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyCompactSingleBytes_keyed_field_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMultiField_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event of
`verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_tight hw hck hks hT hshards1 hfri hadm
      hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyCompactSingleBytesOf (multiArity_of_ultraCompact400KBZk hfri) hdec hsys
          hG.2))⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with lookup balance in the field, at `FriParams.ultraCompact400KBZk`, at the tight bound**: the
hypotheses and the event of `verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field`, for an
adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W :=
  verifyCompactSingleBytes_noFixed_field_of_ideal_tight hw hck hks hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleNoFixedField_ultraCompact400KBZk_checked_sq s₀ sys P.bounds (hf.trans hfri) hadm
        hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event of
`verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field`, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_tight hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck hdec hks hacc
  exact OneShardStatementHoldsField.plain hS hplainC hT
    (heights_of_singleCheckOf (multiArity_of_ultraCompact400KBZk hfri) hchk)

/-! ## `FriParams.compact400KBFast` -/

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, at `FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event of
`verifyCompactSingleBytes_soundness_ep1Fast_keyed`, for an adversary with at most `Q` queries and
transcript load at most `W` on every key, at the bound `tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyCompactSingleBytes_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMulti_compact400KBFast_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with lookup balance in the field, at `FriParams.compact400KBFast`, at the tight bound**: the
hypotheses and the event of `verifyCompactSingleBytes_soundness_ep1Fast_keyed_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyCompactSingleBytes_keyed_field_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMultiField_compact400KBFast_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event of
`verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_tight hw hck hks hT hshards1 hfri hadm
      hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyCompactSingleBytesOf (multiArity_of_compact400KBFast hfri) hdec hsys
          hG.2))⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with lookup balance in the field, at `FriParams.compact400KBFast`, at the tight bound**: the
hypotheses and the event of `verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field`, for an
adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W :=
  verifyCompactSingleBytes_noFixed_field_of_ideal_tight hw hck hks hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleNoFixedField_compact400KBFast_checked_sq s₀ sys P.bounds (hf.trans hfri) hadm
        hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event of
`verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field`, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_tight hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck hdec hks hacc
  exact OneShardStatementHoldsField.plain hS hplainC hT
    (heights_of_singleCheckOf (multiArity_of_compact400KBFast hfri) hchk)

end Cryptix.CertiFRI.P3.VerifyBytesCompactSingle

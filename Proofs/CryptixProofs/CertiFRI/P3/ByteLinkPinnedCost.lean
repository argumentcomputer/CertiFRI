import CryptixProofs.CertiFRI.P3.ByteLinkHybridCost
import CryptixProofs.CertiFRI.P3.TranscriptSimCost
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedSoundSq

/-!
# The pinned byte-level verifier with a weighted count of the byte-level queries

`prob_byteExperiment_pinned_le_sq` (`P3/ByteLinkPinnedSq.lean`) charges the collision terms at
`c · (Q + N)` field-level queries, `c = S + 11`: a transcript hash may carry up to `S + 1`
digests, and the field-level sponge absorbs them one per query. With the weighted count of
`P3/TranscriptSimCost.lean` a byte-level query `x` costs `transcriptLoad .v6Batch (S + 1) x + 9`
coordinate queries, so the collision terms are charged at the weighted cost `M` of the byte-level
experiment instead (`prob_byteExperiment_pinned_le_cost`).

## Main results

* `PinnedTranscriptSimulationCost`: `PinnedTranscriptSimulationSq` with a per-query bound `κ x` on
  the coordinate queries.
* `prob_byteExperiment_pinned_le_cost`: the pinned byte-level experiment at the bound
  `(csq (Q + N) + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (M + S · shardQ) ^ 2 / 2 ^ 257
  + hybridLossCost M (Q + N)` for a byte-level experiment of `κ`-cost `M`.
* `PinnedSim.pinnedTranscriptSimulationCost_of`: the simulator of `P3/TranscriptSim.lean` for a
  grammar that reads each message from its own bytes, with `κ x = transcriptLoad .v6Batch
  G.maxDigests x + 9` and at most five coordinate queries of squeeze queries.
* `pinnedGrammar_parsesBytes`, `pinnedGrammarFam_parsesBytes`: the pinned grammars read each
  message from its own bytes.
* `VerifyBytesPinnedSound.pinnedTranscriptSimulationCost`,
  `ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCost`: the simulators of the pinned check
  and of the check of a generated key, with `κ x = transcriptLoad .v6Batch (S + 1) x + 9`.
-/

namespace Cryptix.CertiFRI.P3.ByteLinkPinned

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Encoding ByteOracle ByteLink GoldilocksExt3 ByteLinkHybrid

/-- `PinnedTranscriptSimulationCost`, with the shape check `shapeOkWith qlog`. -/
def PinnedTranscriptSimulationCostWith (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ)
    (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N : ℕ) (κ : DomainSep.KeyedInput → ℕ) (csq : ℕ) : Prop :=
  ∃ (verifyM : PinnedBatch → OracleComp ByteAns Bool) (Accepts : Log ByteAns → PinnedBatch → Prop)
    (z₀ : Digest),
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    ∃ (c : ℕ) (S : IdealSimulator fslots slots width s₀ z₀
      (fun f pb => batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys P.multiArity f pb) Accepts c),
      (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq) ∧
      ∀ s l x, (S.step s l x).QueryBound (κ x)

/-- **The transcript simulator of the pinned byte-level check, with a weighted count**:
`PinnedTranscriptSimulationSq`, with a simulator that answers the byte-level query `x` with at
most `κ x` coordinate queries, at most `csq` of them coordinates of squeeze queries. -/
def PinnedTranscriptSimulationCost (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N : ℕ) (κ : DomainSep.KeyedInput → ℕ) (csq : ℕ) : Prop :=
  ∃ (verifyM : PinnedBatch → OracleComp ByteAns Bool) (Accepts : Log ByteAns → PinnedBatch → Prop)
    (z₀ : Digest),
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    ∃ (c : ℕ) (S : IdealSimulator fslots slots width s₀ z₀
      (fun f pb => batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb) Accepts c),
      (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq) ∧
      ∀ s l x, (S.step s l x).QueryBound (κ x)

/-- `prob_byteExperiment_pinned_le_cost`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem prob_byteExperiment_pinned_le_costWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {s₀ z₀ : Digest} {fslots slots width N c csq : ℕ}
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {verifyM : PinnedBatch → OracleComp ByteAns Bool} {Accepts : Log ByteAns → PinnedBatch → Prop}
    (hv : ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb) N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots width s₀ z₀
      (fun f pb => batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys P.multiArity f pb) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → PinnedBatch) {M : ℕ}
    (hM : (byteExperiment verifyM adv attempt).QueryCost κ M) :
    prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width))
          (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x),
          BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ((csq * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((M + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLossCost M (Q + N) := by
  have hlink : prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width))
          (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x),
          BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      prob (fun out l =>
          (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys P.multiArity f
                (attempt out.1) = true) ∧
            BatchCoveredPinned sys P.bounds.toBounds (attempt out.1) ∧
            ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                width))
              (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                width x),
              BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f (attempt out.1))
        (batchExperimentPinnedSponge s₀ starkModel sys P.bounds.toBounds P.multiArity
          (S.adversary verifyM adv attempt) attempt) [] + hybridLossCost M (Q + N) :=
    prob_byteExperiment_le_hybridLossCost S hcost hv hfaith adv hadv attempt hM _
      (fun a => BatchCoveredPinned sys P.bounds.toBounds a ∧ ∀ l f,
        BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f a)
      (fun _ _ hacc hbad => ⟨(batchCoveredPinned_of_pinnedBatchCheckOfWith (qlog := qlog)) hacc, hbad⟩) _
      fun _ _ _ _ h => outcome_bind_pure_fst h
  have hideal := soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked_sqWith (qlog := qlog) P.bounds s₀ sys hbl
    hqn hqpow hadm hpinOk hmainOk hfslots hslots hcommit hquery hwidth
    (S.queryBound_adversary_of_cost hcost attempt hM)
    (S.queryBoundOn_adversary hsq hv.queryBound hadv attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat, ← hma,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  refine hlink.trans (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal) le_rfl)
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad l f⟩

/-- **The pinned byte-level experiment with a weighted count.** For a computation `verifyM` of
the pinned byte-level check with at most `N` queries, whose accepting runs satisfy `Accepts`, and
a transcript simulator that answers the byte-level query `x` with at most `κ x` coordinate
queries, at most `csq` of them coordinates of squeeze queries: a byte-level adversary with at
most `Q` queries, in an experiment of `κ`-cost `M`, makes the check accept an attempt that is bad
for every ideal log and oracle with probability at most
`(csq (Q + N) + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (M + S · shardQ) ^ 2 / 2 ^ 257
+ hybridLossCost M (Q + N)`. -/
theorem prob_byteExperiment_pinned_le_cost {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {s₀ z₀ : Digest} {fslots slots width N c csq : ℕ}
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {verifyM : PinnedBatch → OracleComp ByteAns Bool} {Accepts : Log ByteAns → PinnedBatch → Prop}
    (hv : ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots width s₀ z₀
      (fun f pb => batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → PinnedBatch) {M : ℕ}
    (hM : (byteExperiment verifyM adv attempt).QueryCost κ M) :
    prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width))
          (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x),
          BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ((csq * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((M + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLossCost M (Q + N) :=
  prob_byteExperiment_pinned_le_costWith (qlog := Stark.quotientLog) (hma := hma) (hbl := hbl)
    (hqn := hqn) (hqpow := hqpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery)
    (hwidth := hwidth) (hv := hv) (hfaith := hfaith) (S := S) (hsq := hsq) (hcost := hcost)
    (adv := adv) (hadv := hadv) (attempt := attempt) (hM := hM) ..

end Cryptix.CertiFRI.P3.ByteLinkPinned

namespace Cryptix.CertiFRI.P3.PinnedSim

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteLinkPinned
open Cryptix.CertiFRI.P3.Wire

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- `pinnedTranscriptSimulationCost_of`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedTranscriptSimulationCost_ofWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false) {G : Grammar} {s₀ : Digest}
    (hG : ParsesBytes G) (hcoup : Coupling G s₀ fslots slots)
    (hwalk : WalkWith qlog P key sys G s₀ fslots slots) :
    PinnedTranscriptSimulationCostWith qlog P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun x => transcriptLoad .v6Batch G.maxDigests x + 9) 5 := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulWith (qlog := qlog) P key sys
  refine ⟨verifyM, StrictAcceptsWith qlog P key sys, prefixDigest G.initBytes, hv, hfaith, _,
    simulator DigestWords.digestWords .v6Batch G s₀ (prefixDigest G.initBytes) _ _ ?_,
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch G s₀ s x,
    fun s _ x => queryBound_simStep_load DigestWords.digestWords .v6Batch G hG s₀ s x⟩
  intro l st l' L pb hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs
  unfold batchPinnedPrunedSpongeAcceptsWith
  rw [hma]
  exact hwalk l f (hcoup l st l' L f hr hco hb hb' hf) pb hs.1 _ _ hs.2

/-- **`PinnedTranscriptSimulationCost` from the coupling and the walk**, for a grammar that reads
each message from its own bytes: at most `transcriptLoad .v6Batch G.maxDigests x + 9` coordinate
queries on the byte-level query `x`, at most `5` of them coordinates of squeeze queries. -/
theorem pinnedTranscriptSimulationCost_of {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false) {G : Grammar} {s₀ : Digest}
    (hG : ParsesBytes G) (hcoup : Coupling G s₀ fslots slots)
    (hwalk : Walk P key sys G s₀ fslots slots) :
    PinnedTranscriptSimulationCost P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun x => transcriptLoad .v6Batch G.maxDigests x + 9) 5 :=
  pinnedTranscriptSimulationCost_ofWith (qlog := Stark.quotientLog) (hma := hma) (hG := hG)
    (hcoup := hcoup) (hwalk := hwalk) ..

end Cryptix.CertiFRI.P3.PinnedSim

namespace Cryptix.CertiFRI.P3.TranscriptSim

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire

/-- **The grammar of the pinned verifier reads each message from its own bytes.** -/
theorem pinnedGrammar_parsesBytes (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ParsesBytes (PinnedWalk.pinnedGrammar P key sys) :=
  fun _ _ _ h => (PinnedWalk.pinnedGrammar_parse_spec key h).2

/-- **The family grammar reads each message from its own bytes.** -/
theorem pinnedGrammarFam_parsesBytes (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ParsesBytes (PinnedWalkFamily.pinnedGrammarFam P key sys) := by
  intro hist b m h
  by_cases hnil : hist = []
  · subst hnil
    exact (PinnedWalkFamily.pinnedGrammarFam_parse_nil_spec key h).2
  · rw [PinnedWalkFamily.pinnedGrammarFam_parse_cons key _ hnil] at h
    exact (PinnedWalk.pinnedGrammar_parse_spec key h).2

end Cryptix.CertiFRI.P3.TranscriptSim

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkPinned ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  TranscriptSim

/-- `pinnedTranscriptSimulationCost`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedTranscriptSimulationCostWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    PinnedTranscriptSimulationCostWith qlog P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) 5 := by
  obtain ⟨h₁, h₂, h₃⟩ := PinnedWalk.pinnedGrammar_props P key sys
  have h := PinnedSim.pinnedTranscriptSimulationCost_ofWith (qlog := qlog) hma
    (pinnedGrammar_parsesBytes P key sys)
    (PinnedSim.coupling_of (s₀ := s₀) h₁ h₂ h₃)
    (PinnedWalk.pinnedWalk_walkWith (qlog := qlog) hadm hpinOk hmainOk hfslots hslots s₀)
  rwa [PinnedWalk.pinnedGrammar_maxDigests] at h

/-- **The transcript simulator of the pinned byte-level check, with a weighted count**: at most
`transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries on the byte-level query `x`, at most
`5` of them coordinates of squeeze queries. -/
theorem pinnedTranscriptSimulationCost {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    PinnedTranscriptSimulationCost P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) 5 :=
  pinnedTranscriptSimulationCostWith (qlog := Stark.quotientLog) (hma := hma) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) ..

end Cryptix.CertiFRI.P3.VerifyBytesPinnedSound

namespace Cryptix.CertiFRI.P3.ByteLinkPinnedFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned IdealCoords TranscriptSim
  ByteFaithful ChainCoupling Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalkFamily

variable (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- `pinnedFixedTranscriptSimulationCost`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedFixedTranscriptSimulationCostWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (hma : P.multiArity = false)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × PinnedBatch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => pinnedFixedAcceptsWith qlog s₀ starkModel sys T P.multiArity f a) Accepts
        (P.bounds.shards + 11),
        (∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5) ∧
        ∀ s l x, (S.step s l x).QueryBound
        (transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulWith (qlog := qlog) P k₀ sys T
  exact ⟨verifyM, FixedAcceptsWith qlog P k₀ sys T, prefixDigest
    (pinnedGrammarFam P k₀ sys).initBytes, hv,
    hfaith, simulator DigestWords.digestWords .v6Batch (pinnedGrammarFam P k₀ sys) s₀ _ _ _
      (fixedSoundWith (qlog := qlog) P k₀ sys T hma hadm hpinOk hmainOk hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x,
    fun s _ x => by
      have h := queryBound_simStep_load DigestWords.digestWords .v6Batch _
        (pinnedGrammarFam_parsesBytes P k₀ sys) s₀ s x
      rwa [pinnedGrammarFam_maxDigests] at h⟩

/-- **The transcript simulator of the byte-level check of a generated key, with a weighted
count**: `pinnedFixedTranscriptSimulationSq`, with at most `transcriptLoad .v6Batch (S + 1) x + 9`
coordinate queries on the byte-level query `x`. -/
theorem pinnedFixedTranscriptSimulationCost (hma : P.multiArity = false)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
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
        ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) :=
  pinnedFixedTranscriptSimulationCostWith (qlog := Stark.quotientLog) (hma := hma) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) ..

end Cryptix.CertiFRI.P3.ByteLinkPinnedFixed

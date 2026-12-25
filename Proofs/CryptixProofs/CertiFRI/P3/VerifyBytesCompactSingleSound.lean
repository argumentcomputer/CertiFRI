import CryptixProofs.CertiFRI.P3.UnpinnedWalkSingle
import CryptixProofs.CertiFRI.P3.ByteFaithfulSingle
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiField
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# Random-oracle soundness of the compact single-proof verifier, keys given to the adversary

`Profile.verifyCompactSingleBytes` (`Cryptix/CertiFRI/P3/Compact.lean`), the verifier of the compact single
proofs Ix ships, with keyed BLAKE3 answered by a random oracle `G`
(`Profile.verifyCompactSingleBytesOf`, `P3/CompactOracle.lean`), for profiles that fold with
variable arity, reduced to the ideal model of the single-proof verifier
`Stark.verifyTensorMultiArity` (`experimentTensorMultiStarkPrunedSponge`). The counterpart of
`P3/VerifyBytesUnpinnedMultiField.lean` for the single-proof transcript
(`multi-stark/v6/transcript/single`, `P3/UnpinnedWalkSingle.lean`).

## The reduction

* `singleTranscriptSimulationSq`: a computation of `Profile.singleCheckOf` with at most
  `N = byteBatchQueries q 1` byte-level queries (`ByteFaithful.exists_faithfulSingle`), and a
  simulator answering each byte-level query with at most `12` coordinate queries of the ideal
  oracle (a message has at most two digests), at most `5` of them squeeze coordinates, sound for
  the ideal single-proof verifier `verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys`.
  The transcript is answered in the domain `multi-stark/v6/transcript/single`; the Merkle leaves
  and nodes as for the batch (the leaf and node keys of the two domains are the same).
* `prob_byteExperimentSingle_le`: the byte-level experiment against the single check is bounded by
  the ideal experiment of the simulated adversary plus `hybridLoss 12 N Q`.

## Main results

* `verifyCompactSingleBytes_noFixed_field_of_ideal`: for a key without preprocessed indices, given
  to the adversary, the probability that `verifyCompactSingleBytesOf` accepts the adversary's claims
  and compact proof while the decoded preamble does not satisfy `OneShardStatementHoldsField` for
  the empty fixed traces, from the ideal-model bound of the single-proof verifier. With
  `N = byteBatchQueries q 1`, `SQ = shardQueriesPrunedSponge`, `c = 12`, the bound is
  `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
  + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`, written as
  in the one-shard batch theorems (`P.bounds.shards = 1`).
* `heights_of_singleCheckOf`: an accepted single proof has the heights of the fixed traces.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesCompactSingle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle VerifyBytesPinnedNoFixed

/-! ## The transcript simulator -/

/-- `singleTranscriptSimulationSq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem singleTranscriptSimulationSqWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
      (z₀ : Digest),
      ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G key sys a.claims a.proof)
        (ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f a) Accepts 12,
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 := by
  obtain ⟨h₁, h₂, h₃⟩ := singleGrammar_props P key sys
  obtain ⟨verifyM, hv, hfaith⟩ := (exists_faithfulSingleWith (qlog := qlog)) hma key sys
  refine ⟨verifyM, StrictAcceptsSingleWith (qlog := qlog) P key sys,
    prefixDigest (singleGrammar P key sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Single (singleGrammar P key sys) s₀
      (prefixDigest (singleGrammar P key sys).initBytes) _ _ ?_,
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Single _ s₀ s x⟩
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
    a.claims a.proof
    (preambleCoveredOk_of_preambleChecks hs.1) hs.2

/-- **The transcript simulator of the single check of a variable-arity profile**: a computation of
`Profile.singleCheckOf` with at most `byteBatchQueries q 1` queries, and a simulator for the ideal
single-proof verifier with at most `12` coordinate queries, at most `5` of them coordinates of
squeeze queries, per byte-level query. -/
theorem singleTranscriptSimulationSq {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
      (z₀ : Digest),
      ComputesByteVerifier (fun G a => P.singleCheckOf G key sys a.claims a.proof)
        (ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f a) Accepts 12,
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
  singleTranscriptSimulationSqWith (qlog := Stark.quotientLog) (hma := hma) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀)

/-! ## The byte-level experiment -/

/-- `prob_byteExperimentSingle_le`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem prob_byteExperimentSingle_leWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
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
    (E : SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop) (ε : ℕ → ℕ → ℝ)
    (hideal : ∀ {A : Type} {adv : OracleComp (IdealAns fslots slots 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l => ∃ f : ∀ x, IdealAns fslots slots 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) =
                true ∧
              CoveredPruned P.bounds.toBounds (attempt out.1) ∧ E (attempt out.1))
          (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap P.bounds.toBounds adv
            attempt) [] ≤ ε Q Qs)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out _ => out.2 = true ∧ E (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ε (c * (Q + N)) (csq * (Q + N)) + hybridLoss c N Q := by
  have hlink := prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt E
      (fun a => CoveredPruned P.bounds.toBounds a ∧ E a)
      (fun _ _ hacc hbad => ⟨(singleCovered_of_singleCheckOfWith (qlog := qlog)) hacc, hbad⟩)
      (fun a => experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap P.bounds.toBounds
        (.pure a) attempt)
      (fun a l out l'' h => by
        obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
        obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
        exact outcome_bind_pure_fst h₂)
  have hid := hideal (S.queryBound_adversary hv.queryBound hadv attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadv attempt) attempt
  refine hlink.trans (add_le_add (le_trans (prob_mono ?_ _ _) hid) le_rfl)
  intro out l hE
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad⟩

/-- **The byte-level experiment against the single check, from an ideal bound.** For an event `E`
on decoded single proofs with an ideal bound `ε Q Qs` for the ideal single-proof verifier (`Q`
queries, `Qs` of them squeeze queries), the probability that the byte-level experiment accepts a
proof with `E` is at most `ε` at the `c (Q + N)` queries of the simulated adversary, plus
`hybridLoss c N Q`. -/
theorem prob_byteExperimentSingle_le {P : Profile} {key : Key}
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
    (E : SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop) (ε : ℕ → ℕ → ℝ)
    (hideal : ∀ {A : Type} {adv : OracleComp (IdealAns fslots slots 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l => ∃ f : ∀ x, IdealAns fslots slots 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                true ∧
              CoveredPruned P.bounds.toBounds (attempt out.1) ∧ E (attempt out.1))
          (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap P.bounds.toBounds adv
            attempt) [] ≤ ε Q Qs)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out _ => out.2 = true ∧ E (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ε (c * (Q + N)) (csq * (Q + N)) + hybridLoss c N Q :=
  prob_byteExperimentSingle_leWith (qlog := Stark.quotientLog) (hcap := hcap) (hv := hv) (hfaith := hfaith) (S := S) (hsq := hsq) (E := E) (ε := ε) (hideal := hideal) (adv := adv) (hadv := hadv) (attempt := attempt)

/-! ## Heights of an accepted single proof -/

/-- `heights_of_singleCheckOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem heights_of_singleCheckOfWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} (hma : P.multiArity = true)
    {G : DomainSep.KeyedInput → Digest} {key : Key} {sys : System Goldilocks Digest}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : P.singleCheckOfWith (qlog := qlog) G key sys a.claims a.proof = true) :
    ∀ q ∈ shardPairs a.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  intro q hq
  obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
  have hx : q.2.1 = ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩ := by
    simpa [SAttemptPruned.preamble] using hhdr
  simp only [Profile.singleCheckOfWith, Profile.verifySingleOfWith, hma, ↓reduceIte,
    Bool.and_eq_true] at h
  have hshape : shapeOkWith qlog sys a.proof = true := by
    have h2 := h.2
    simp only [Stark.verifyTensorMultiArityWith, Bool.and_eq_true] at h2
    exact h2.1.1
  rw [hx] at hp ⊢
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at hshape
  exact (hshape.2 _ hp).1.1.1.1.2

/-- **Every active circuit of a single proof accepted by the single check of a variable-arity
profile has the height of its fixed trace**, if it has one (`shapeOk`). -/
theorem heights_of_singleCheckOf {P : Profile} (hma : P.multiArity = true)
    {G : DomainSep.KeyedInput → Digest} {key : Key} {sys : System Goldilocks Digest}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : P.singleCheckOf G key sys a.claims a.proof = true) :
    ∀ q ∈ shardPairs a.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
  heights_of_singleCheckOfWith (qlog := Stark.quotientLog) (hma := hma) (h := h)

/-! ## Keys without fixed traces -/

/-- **One-shard byte-level soundness of the compact single-proof verifier for a key without
fixed traces, with balance in the field, from the ideal-model bound** for the fixed system. The
key `k` is given to the adversary, which outputs claims and a compact proof; the event is that
`verifyCompactSingleBytesOf` accepts them for `k`, against an oracle agreeing with the final log,
while the preamble of the decoded attempt `compactSingleOf` does not satisfy
`OneShardStatementHoldsField` for the empty fixed traces. -/
theorem verifyCompactSingleBytes_noFixed_field_of_ideal {P : Profile} {k : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  have hN1 : N = ByteQueries.byteBatchQueries sys.fri.numQueries 1 := by
    simp only [N, hshards1]
  have hSQ1 : SQ = shardQueriesPrunedSponge sys P.bounds.toBounds 32 := by
    simp only [SQ, hshards1, one_mul]
  have hc1 : c = 12 := by simp only [c]; omega
  rw [hN1, hSQ1, hc1]
  clear hN1 hSQ1 hc1
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    singleTranscriptSimulationSq (key := k) (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) hma hNp (le_max_left _ _) le_rfl s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  set N₁ := ByteQueries.byteBatchQueries sys.fri.numQueries 1
  set SQ₁ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      exact hf (verifyCompactSingleBytesOf_singleCheck hdec hks hacc).1
    · rw [prob_false, add_assoc]
      exact add_nonneg (add_nonneg (by positivity) (by positivity))
        (hybridLoss_nonneg 12 N₁ Q)
  let E : SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop := fun a =>
    ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds a.preamble
  have hmain := prob_byteExperimentSingle_le (hf ▸ hcapP) hv hfaith S hsq E
    (fun Q Qs => (Qs + SQ₁ : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ₁ : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest))
    (fun hadv hadvS attempt => hideal hf hadv hadvS attempt) (adv (encodeKey k)) (hadv _)
    fun a => compactSingleOf k.compactShape (output a).1 (output a).2
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact (verifyCompactSingleBytesOf_singleCheck hdec hks hacc).2.1
  · rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm]
    refine (add_le_add (add_le_add ?_ le_rfl) le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
    have hx : (0 : ℝ) ≤ ((5 * (Q + N₁) + SQ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

end Cryptix.CertiFRI.P3.VerifyBytesCompactSingle

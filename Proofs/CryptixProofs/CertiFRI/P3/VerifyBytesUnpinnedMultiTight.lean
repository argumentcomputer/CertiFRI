import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedTight
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiField
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast

/-!
# One-shard unpinned byte-level soundness at the tight bound, variable arity

The theorems of `P3/VerifyBytesUnpinnedMultiKeyed.lean`, `P3/VerifyBytesUnpinnedMultiField.lean`
and `P3/UnpinnedMultiFast.lean`, with their hypotheses and events, for every adversary with at
most `Q` queries and every `W` bounding its transcript load on every key
(`QueryCost (transcriptLoad .v6Batch 2) W`), at the bound `tightBound 1 N_T N SQ Q W`
(`P3/TightBoundDefs.lean`):

`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = 11 (2 N_T + N) + W + 9 Q`,

with `N_T = 0` for keys without fixed traces. As in `P3/VerifyBytesUnpinnedTight.lean`, the
transcript hybrid is charged at the weighted cost `M` of the byte-level experiment, and at the
largest transcript load `2 Q` the tight bound is at most the earlier one
(`TightBound.tightBound_one_le`, `TightBound.tightBound_noFixed_le`).

## Main results

* `verifyBytesUnpinnedMulti_keyed_of_ideal_tight`,
  `verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight`,
  `prob_byteExperiment_batchJ1_le_sqM_cost`, `verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight`,
  `verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight`: from the field-level bound.
* At `ep1Balanced`, `ep1UltraZk`, `ep1Fast`: `verifyBytes_oneShard_soundness_<preset>_keyed_tight`,
  `..._keyed_field_tight`, `..._keyed_plain_field_tight`, `..._noFixed_field_tight`,
  `..._noFixed_plain_field_tight`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk TranscriptSim
  TightBound

/-- **One-shard byte-level soundness of the variable-arity verifier for generated keys, from the
ideal-model bound, at the tight bound**: the hypotheses of
`verifyBytesUnpinnedMulti_keyed_of_ideal` and one shard, for an adversary with at most `Q` queries
and transcript load at most `W` on every key, at the bound `tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytesUnpinnedMulti_keyed_of_ideal_tight {P : Profile} {k₀ : Key}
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
      ∀ attempt : A → Digest × Batch,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
                BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                Model.statementOk sys (Model.preambleClaims (attempt out.1).2.preamble)
                  (attempt out.1).2.preamble.messages = true ∧
                ¬ OneShardStatementHolds starkModel sys T P.bounds (attempt out.1).2.preamble)
          (batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq, hcost₀⟩ :=
    fixedBatchTranscriptSimulationCostM (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hcost : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) :=
    fun s l x => (hcost₀ s l x).mono (le_of_eq (by rw [hshards1]))
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryU k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let E : Digest × Batch → Prop := fun a =>
    Model.statementOk sys (Model.preambleClaims a.2.preamble) a.2.preamble.messages = true ∧
      ¬ OneShardStatementHolds starkModel sys T P.bounds a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ OneShardStatementHolds starkModel sys T P.bounds
          (batchOf (output out.1.2).2.2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [← hcl, ← hml, batchClaims_eq, statementOk_withFixedCommit] at h
      exact h
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    exact tightBound_nonneg _ _ _ _ _ _
  let cont : Digest × A → OracleComp (IdealAns (max 32 (fslotsBound sys 3))
      (sys.fri.numQueries + 1) 64) ((Digest × A) × Bool) := fun a =>
    batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLossCost S hcost hv hfaith
    (keyedAdversary k₀ sys T adv) hadvK attempt hM E
    (fun a => BatchCoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
      exact ⟨Profile.batchCovered_of_batchCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary_of_cost hcost attempt hM)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine le_tightBound_of_le ((prob_mono_of_outcome fun out l hout hE =>
    (hred out l hout hE).2).trans (hmain.trans
      (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal') le_rfl)))
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hst, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hst, hbad⟩

/-- **One-shard byte-level soundness of the variable-arity verifier for generated keys, with
balance in the field, from the ideal-model bound, at the tight bound**: the hypotheses of
`verifyBytesUnpinnedMulti_keyed_field_of_ideal` and one shard, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × Batch,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
                BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                  (attempt out.1).2.preamble)
          (batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq, hcost₀⟩ :=
    fixedBatchTranscriptSimulationCostM (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hcost : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) :=
    fun s l x => (hcost₀ s l x).mono (le_of_eq (by rw [hshards1]))
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryU k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let E : Digest × Batch → Prop := fun a =>
    ¬ OneShardStatementHoldsField starkModel sys T P.bounds a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ OneShardStatementHoldsField starkModel sys T P.bounds
          (batchOf (output out.1.2).2.2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, -⟩ :=
      fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    exact tightBound_nonneg _ _ _ _ _ _
  let cont : Digest × A → OracleComp (IdealAns (max 32 (fslotsBound sys 3))
      (sys.fri.numQueries + 1) 64) ((Digest × A) × Bool) := fun a =>
    batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLossCost S hcost hv hfaith
    (keyedAdversary k₀ sys T adv) hadvK attempt hM E
    (fun a => BatchCoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
      exact ⟨Profile.batchCovered_of_batchCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary_of_cost hcost attempt hM)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine le_tightBound_of_le ((prob_mono_of_outcome fun out l hout hE =>
    (hred out l hout hE).2).trans (hmain.trans
      (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal') le_rfl)))
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad⟩

/-- **The one-shard byte-level batch experiment of a variable-arity profile, charging the round
error to squeeze queries, with a weighted count**: `prob_byteExperiment_batchJ1_le_sqM` with the
field-level collision terms charged at the `κ`-cost `M` of the byte-level experiment. -/
theorem prob_byteExperiment_batchJ1_le_sqM_cost {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = true) {θ : ℝ}
    (hcap : 0 < sys.fri.maxLogArity)
    {s₀ z₀ : Digest} {fslots slots width N c csq : ℕ}
    {verifyM : Batch → OracleComp ByteAns Bool} {Accepts : Log ByteAns → Batch → Prop}
    (hv : ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots width s₀ z₀
      (fun f b => if P.multiArity then batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f b
        else batchTensorPrunedSpongeAccepts s₀ starkModel sys f b) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    (hideal : ∀ {A : Type} {adv : OracleComp (IAns fslots slots width) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → Batch,
        prob (fun out l =>
            ∃ f : ∀ x, IAns fslots slots width x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                  true ∧
                BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f
                  (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest))
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Batch) {M : ℕ} (hM : (byteExperiment verifyM adv attempt).QueryCost κ M) :
    prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ((csq * (Q + N) + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((M + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLossCost M (Q + N) := by
  have hlink := prob_byteExperiment_le_hybridLossCost S hcost hv hfaith adv hadv attempt hM
      (fun a => ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
        BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f a)
      (fun a => BatchCoveredPruned P.bounds.toBounds a ∧
        ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
        BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f a)
      (fun _ _ hacc hbad => ⟨Profile.batchCovered_of_batchCheckOf hacc, hbad⟩)
      (fun a => batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap
        P.bounds.toBounds (.pure a) attempt)
      (fun a l out l'' h => by
        obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
        obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
        exact outcome_bind_pure_fst h₂)
  have hideal' := hideal (S.queryBound_adversary_of_cost hcost attempt hM)
    (S.queryBoundOn_adversary hsq hv.queryBound hadv attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  refine hlink.trans (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal') le_rfl)
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  simp only [hma, ↓reduceIte] at hacc
  exact ⟨f, hfl, hacc, hcov, hbad l f⟩

/-- **One-shard byte-level soundness of the variable-arity verifier for a key fixed in advance,
from the ideal-model bound, at the tight bound**: the hypotheses and the event of
`verifyBytesUnpinnedMulti_oneShard_sq_of_ideal` and one shard, for an adversary with at most `Q`
queries and transcript load at most `W`, at the bound `tightBound 1 0 N SQ Q W`. -/
theorem verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {θ : ℝ} {L : ℕ}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A}
      {Q Qs : ℕ}, adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → Batch,
        prob (fun out l =>
            ∃ f : ∀ x, IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                  true ∧
                BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f
                  (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
            P.bounds.toBounds adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let fslots := max 32 (fslotsBound sys 3)
    let slots := sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q W : ℕ), adv.QueryBound Q →
        adv.QueryCost (transcriptLoad .v6Batch 2) W →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (IAns fslots slots 64)) (f : ∀ x, IAns fslots slots 64 x),
                BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l' f
                  (batchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => batchOf (output a).2.2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ fslots slots
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero fslots := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq, hcost₀⟩ :=
    batchTranscriptSimulationCostM (key := key) (fslots := fslots) (slots := slots) hma hNp
      (le_max_left _ _) le_rfl s₀
  have hcost : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) :=
    fun s l x => (hcost₀ s l x).mono (le_of_eq (by rw [hshards1]))
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, key', sys', -, -, -, hk', hs', hf', -⟩ := Profile.verifyBytesOf_batchCheck hacc
      rw [hk] at hk'
      cases hk'
      rw [hs] at hs'
      cases hs'
      exact hf hf'
    · rw [prob_false]
      exact tightBound_nonneg _ _ _ _ _ _
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM adv fun a => batchOf (output a).2.2).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 0 N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ) (hload.add_const hadv 9) _).mono
      (le_of_eq (by unfold tightQueries; ring))
  have hmain := prob_byteExperiment_batchJ1_le_sqM_cost hma (hf ▸ hcapP) hv hfaith S hsq hcost
    (fun hadv hadvS attempt => hideal hf hadv hadvS attempt) adv hadv
    (fun a => batchOf (output a).2.2) hM
  refine le_tightBound_zero_of_le ((prob_mono_of_outcome fun out l hout hE => ?_).trans hmain)
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  refine ⟨?_, hbad⟩
  rw [byteExperiment_accepts hv adv _ hout G hG, hbo]
  exact hchk

/-- **One-shard byte-level soundness of the variable-arity verifier for a key without fixed
traces, with balance in the field, from the ideal-model bound, at the tight bound**: the
hypotheses and the event of `verifyBytesUnpinnedMulti_noFixed_field_of_ideal`, for an adversary
with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {θ : ℝ} {L : ℕ}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A}
      {Q Qs : ℕ}, adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → Batch,
        prob (fun out l =>
            ∃ f : ∀ x, IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                  true ∧
                BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f
                  (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
            P.bounds.toBounds adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight (P := P) hdec
    hks hshards1 hma hcapP hnum s₀ hideal
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  refine (prob_mono_of_outcome fun out l _ hE => ?_).trans
    (hbound A (adv (encodeKey k)) Q W (hadv _) (hload _) output)
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun l' f => Classical.byContradiction fun hn => hbad ?_⟩
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hn ⊢
  obtain ⟨hdr, proof, hhdr, hp, hpre⟩ := single_of_batchCheckOfM hshards1 hma hchk
  exact VerifyBytesUnpinnedNoFixed.oneShardStatementHoldsField_of_not_violates hnf hpre hhdr hp hn

/-! ## The `EP1` presets -/

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, at `FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Balanced_keyed` (integer lookup balance), for an adversary with at
most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_keyed_tight {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMulti_compact400KBBalanced_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with lookup balance in the field, at `FriParams.compact400KBBalanced`, at the tight bound**: the
hypotheses and the event of `verifyBytes_oneShard_soundness_ep1Balanced_keyed_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_tight {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMultiField_compact400KBBalanced_checked_sq s₀ sys T P.bounds (hf.trans hfri)
        hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_tight hw
    hck hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyBytesOfM (multiArity_of_compact400KBBalanced hfri) hdec hsys hG.2))⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field, at `FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and
the event of `verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field`, for an adversary with at most
`Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W :=
  verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight hw hck hks hnf hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sq s₀ sys
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field`, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_tight hw
    hck hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hS ⊢
  exact OneShardStatementHoldsField.plain hS hplainC hT
    (heights_of_batchCheckOfM (multiArity_of_compact400KBBalanced hfri) hchk)

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, at `FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1UltraZk_keyed` (integer lookup balance), for an adversary with at
most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_keyed_tight {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMulti_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with lookup balance in the field, at `FriParams.ultraCompact400KBZk`, at the tight bound**: the
hypotheses and the event of `verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_tight {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMultiField_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds (hf.trans hfri)
        hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_tight hw
    hck hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyBytesOfM (multiArity_of_ultraCompact400KBZk hfri) hdec hsys hG.2))⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field, at `FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and
the event of `verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field`, for an adversary with at most
`Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W :=
  verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight hw hck hks hnf hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sq s₀ sys
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row and lookup balance in the field, at
`FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field`, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_tight hw
    hck hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hS ⊢
  exact OneShardStatementHoldsField.plain hS hplainC hT
    (heights_of_batchCheckOfM (multiArity_of_ultraCompact400KBZk hfri) hchk)

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, at `FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Fast_keyed` (integer lookup balance), for an adversary with at
most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMulti_compact400KBFast_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with lookup balance in the field, at `FriParams.compact400KBFast`, at the tight bound**: the
hypotheses and the event of `verifyBytes_oneShard_soundness_ep1Fast_keyed_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMultiField_compact400KBFast_checked_sq s₀ sys T P.bounds (hf.trans hfri)
        hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field`, at the bound
`tightBound 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1Fast_keyed_field_tight hw
    hck hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyBytesOfM (multiArity_of_compact400KBFast hfri) hdec hsys hG.2))⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field, at `FriParams.compact400KBFast`, at the tight bound**: the hypotheses and
the event of `verifyBytes_oneShard_soundness_ep1Fast_noFixed_field`, for an adversary with at most
`Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W :=
  verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight hw hck hks hnf hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sq s₀ sys
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field`, at the bound
`tightBound 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_tight hw
    hck hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hS ⊢
  exact OneShardStatementHoldsField.plain hS hplainC hT
    (heights_of_batchCheckOfM (multiArity_of_compact400KBFast hfri) hchk)

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed

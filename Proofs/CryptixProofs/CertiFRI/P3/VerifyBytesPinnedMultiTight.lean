import CryptixProofs.CertiFRI.P3.ByteLinkPinnedMultiCost
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedTight

/-!
# Variable-arity pinned byte-level soundness at the tight bound

The theorems of `P3/VerifyBytesPinnedMultiKeyed.lean`, with their hypotheses and events, for every
adversary with at most `Q` queries and every `W` bounding its transcript load on every key
(`QueryCost (transcriptLoad .v6Batch (S + 1)) W`), at the bound `tightBound S N_T N SQ Q W`
(`P3/TightBoundDefs.lean`):

`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = (2 N_T + N)(S + 10) + W + 9 Q`.

## Proof

That of `verifyBytesPinnedMulti_keyed_of_ideal`, with the transcript hybrid charged at the
weighted cost `M` of the byte-level experiment
(`ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost`):
the simulator of the variable-arity family grammar answers the byte-level query `x` with at most
`transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries
(`ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCostM`), key generation and the adversary have
weighted cost `N_T (S + 10) + W + 9 Q` (`VerifyBytesPinnedKeyed.queryCost_keyedAdversary`), and the
verifier `S + 10` per query.

Every adversary with at most `Q` queries has transcript load at most `Q (S + 1)`, and there the
tight bound is at most the earlier one (`TightBound.tightBound_le_c`): the earlier theorems follow
(`_of_tight`).

## Main results

* `verifyBytesPinnedMulti_keyed_of_ideal_tight`: from the ideal-model bound, any variable-arity
  profile.
* `verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight`,
  `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight`: the two `EP1` instances.
* `verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_tight`,
  `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_tight`: the earlier bounds from the
  tight ones.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed TranscriptSim TightBound

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for generated keys, variable arity,
from the ideal-model bound, at the tight bound**: the hypotheses and the event of
`verifyBytesPinnedMulti_keyed_of_ideal`, for an adversary with at most `Q` queries and transcript
load at most `W` on every key, at the bound `tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinnedMulti_keyed_of_ideal_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true ∧
                BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                  (attempt out.1).2 ∧
                Model.statementOk sys (Model.preambleClaims (attempt out.1).2.batch.preamble)
                  (attempt out.1).2.batch.preamble.messages = true ∧
                ¬ BatchStatementHolds starkModel sys T P.bounds (attempt out.1).2.batch.preamble)
          (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq, hcost⟩ :=
    pinnedFixedTranscriptSimulationCostM (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys
      T hma hadm hpinOk hmainOk le_rfl le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9 ≤ P.bounds.shards + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch (P.bounds.shards + 1) x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (tightQueries P.bounds.shards NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversary k₀ sys T P.bounds.shards hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let E : Digest × PinnedBatch → Prop := fun a =>
    Model.statementOk sys (Model.preambleClaims a.2.batch.preamble) a.2.batch.preamble.messages =
      true ∧ ¬ BatchStatementHolds starkModel sys T P.bounds a.2.batch.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ BatchStatementHolds starkModel sys T P.bounds
          (pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys hroot hacc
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
  let cont : Digest × A → OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLossCost S hcost hv hfaith
    (keyedAdversary k₀ sys T adv) hadvK attempt hM E
    (fun a => BatchCoveredPinned (sys.withFixedCommit a.1) P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedCheckOf, Bool.and_eq_true] at h
      exact ⟨batchCoveredPinned_of_pinnedBatchCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary_of_cost hcost attempt hM)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal'.trans ?_)) le_rfl
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hst, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hst, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
at the `EP1` preset `FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the
event of `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`, for an adversary with at most
`Q` queries and transcript load at most `W` on every key, at the bound
`tightBound S N_T N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = (2 N_T + N)(S + 10) + W + 9 Q`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W :=
  verifyBytesPinnedMulti_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixed_compact400KBBalanced_checked_sq s₀ sys T P.bounds (hf.trans hfri) hadm
        hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
at the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`, at the tight bound**:
the hypotheses and the event of `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`, at the
bound `tightBound S N_T N SQ Q W`. `Profile.verifyBytesPinned` accepts nothing for a hiding
profile, so the statement is about the ordinary proof shape. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W :=
  verifyBytesPinnedMulti_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks
    (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixed_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds (hf.trans hfri) hadm
        hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt

/-! ## The earlier bounds from the tight bound -/

/-- `verifyBytesPinned_soundness_ep1Balanced_keyed_checked` from the tight form: every adversary
with at most `Q` queries has transcript load at most `Q (S + 1)`, and there the tight bound is at
most the bound with `c = S + 11`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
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
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight hw hck hks
    hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_le_c P.bounds.shards NT N SQ Q)⟩

/-- `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked` from the tight form, at the largest
transcript load `Q (S + 1)`. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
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
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight hw hck hks
    hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_le_c P.bounds.shards NT N SQ Q)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed

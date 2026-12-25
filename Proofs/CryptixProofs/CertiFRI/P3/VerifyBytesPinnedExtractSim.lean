import CryptixProofs.CertiFRI.P3.ByteLinkHybridLogAll
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBase

/-!
# Simultaneous knowledge soundness of the binary pinned byte-level verifier

The knowledge theorems of `P3/VerifyBytesPinnedExtractBinField.lean` and
`P3/VerifyBytesPinnedExtractBase.lean` bound, for one output of one adversary, the event that the
verifier accepts it while the witness extracted from the final log is invalid, in the experiment
that runs the verifier on that output. Here the event concerns every attempt at once, for one
profile `P`, one key template `k₀` with its system `sys` and one fixed trace `T`: for a
byte-level computation `E` (any computation, for instance an adversary after any setup),
`LogInvalidAccepted P k₀ verifyM Valid l` says that its final log `l` contains an accepted
verification of some attempt whose extracted witness is not valid:

* a digest `d` and a statement `st = (claims, messages, proof)`;
* **logged verification**: the run of the byte-level check `verifyM` on `(d, pinnedBatchOf proof)`
  from `l` makes no query that `l` does not answer and accepts
  (`Outcome (verifyM (d, pinnedBatchOf proof)) l true l`);
* the checks of `verifyBytesPinnedOf` that read no oracle beyond `fixedCheckOf` pass for the key
  bytes `encodeKey (keyWith k₀ d)` against an oracle agreeing with `l` (decoding of the key, the
  claims, the messages and the proof, the FRI parameters of the profile, the statement checks);
  `verifyM` computes `fixedCheckOf` alone, which does not decode the statement or compare the
  key's FRI parameters with the profile's, and the extraction and the base-field event
  implications read those facts;
* `¬ Valid l d (pinnedBatchOf proof)`.

An attempt counts only when its whole verification is answered by `l`. The check `verifyM`
computes `fixedCheckOf P k₀ sys T`, which accepts only when `d` is the root of the fixed matrices
of `T`, so every counted attempt is a verification under the key generated from `T`.
Verifications under other profiles, keys or fixed traces are outside the event. The selected
attempt (`pickAttempt`) and the extracted witness are classical choices, not computations.

The bound charges the queries of `E` alone, the verifications it contains included; the
experiment does not run the verifier. With `M₀ = Q` the query bound of `E`,
`N_T = fixedRootQueries`, `SQ = S · shardQueriesPinnedSponge`, `c = S + 11`:

`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`,

the expression of the keyed theorems with `M₀ = (N_T + Q) + (N_T + N)` replaced by the query bound
of `E`. At the tight bound, for `E` with transcript load at most `W`, `c M₀` becomes
`W + 9 Q`.

## Proof

The bad event is an event of the final byte-level log. The transcript hybrid for such events
(`ByteLinkHybrid.prob_le_hybridLossCost_log_all`) runs the simulated computation, which returns
its byte-level log; the continuation selects from that log an attempt witnessing the event
(`pickAttempt`) and runs the field-level experiment `batchExperimentPinnedFixed` on it, which
computes the root of the fixed traces and runs the field-level verifier on the selected attempt
(the `N_T` and `SQ` terms). On the good event of the simulation, the logged verification of the
selected attempt gives `FixedAccepts` and the verifier's acceptance on the byte-level log, hence
acceptance by the field-level verifier against every oracle agreeing with the field-level log;
the field-level theorem `knowledge_pinnedFixedField_v6_569_all_sq` and the deterministic core
`extractedValidBytesField_of_goodValidField` conclude as in the per-output proof.

## Main results

* `LogInvalidAccepted`, `pickAttempt`.
* `prob_logInvalidAccepted_field_le`: the common core, for a weight bounding the simulator.
* `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique`,
  `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tight`: the extracted family is a
  `FieldWitness` with unique stage-1 tuples (`ExtractedValidBytesField`).
* `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base`,
  `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`: base-field
  tables (`ExtractedFieldPlainBaseValidBytes`).
* `logInvalidAccepted_field_of_plain_field_base`: the event for the base-field predicate implies
  the event for the field predicate.

After a setup and the per-output form: `P3/SetupKeyedSim.lean`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteFaithful VerifyBytesPinnedKeyed IdealCoords TranscriptSim
  PinnedWalkFamily ChainCoupling TightBound VerifyBytesPinnedExtract VerifyBytesPinnedExtractField
  VerifyBytesPinnedExtractMulti
  VerifyBytesPinnedExtractBase

/-! ## The event of the final log -/

/-- `LogInvalidAccepted`, with the shape check `shapeOkWith qlog`. -/
def LogInvalidAcceptedWith (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ)
    (P : Profile) (k₀ : Key)
    (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (Valid : Log ByteAns → Digest → PinnedBatch → Prop) (l : Log ByteAns) : Prop :=
  ∃ (d : Digest) (st : ByteArray × ByteArray × ByteArray),
    Outcome (verifyM (d, pinnedBatchOf st.2.2)) l true l ∧
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
      ¬ Valid l d (pinnedBatchOf st.2.2)

/-- **The log `l` contains an accepted verification of an attempt whose extracted witness is not
valid**: a digest `d` and a statement `st = (claims, messages, proof)` such that the run of
`verifyM` on `(d, pinnedBatchOf proof)` from `l` makes no new query and accepts, the pinned
byte-level verifier accepts the statement on the key bytes `encodeKey (keyWith k₀ d)` against an
oracle agreeing with `l`, and `Valid l d (pinnedBatchOf proof)` fails. -/
def LogInvalidAccepted (P : Profile) (k₀ : Key)
    (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (Valid : Log ByteAns → Digest → PinnedBatch → Prop) (l : Log ByteAns) : Prop :=
  ∃ (d : Digest) (st : ByteArray × ByteArray × ByteArray),
    Outcome (verifyM (d, pinnedBatchOf st.2.2)) l true l ∧
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
      ¬ Valid l d (pinnedBatchOf st.2.2)

/-- `pickAttempt`, with the shape check `shapeOkWith qlog`. -/
noncomputable def pickAttemptWith (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ)
    (P : Profile) (k₀ : Key)
    (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (Valid : Log ByteAns → Digest → PinnedBatch → Prop) (l : Log ByteAns) :
    Digest × PinnedBatch :=
  @dite _ (LogInvalidAcceptedWith qlog P k₀ verifyM Valid l) (Classical.propDecidable _)
    (fun h => (h.choose, pinnedBatchOf h.choose_spec.choose.2.2))
    fun _ => (default, pinnedBatchOf ByteArray.empty)

/-- An attempt witnessing `LogInvalidAccepted` on `l`, when there is one. -/
noncomputable def pickAttempt (P : Profile) (k₀ : Key)
    (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (Valid : Log ByteAns → Digest → PinnedBatch → Prop) (l : Log ByteAns) :
    Digest × PinnedBatch :=
  @dite _ (LogInvalidAccepted P k₀ verifyM Valid l) (Classical.propDecidable _)
    (fun h => (h.choose, pinnedBatchOf h.choose_spec.choose.2.2))
    fun _ => (default, pinnedBatchOf ByteArray.empty)

/-- `LogInvalidAccepted` is `LogInvalidAcceptedWith quotientLog`. -/
theorem LogInvalidAccepted_eq_with (P : Profile) (k₀ : Key)
    (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (Valid : Log ByteAns → Digest → PinnedBatch → Prop) (l : Log ByteAns) :
    LogInvalidAccepted P k₀ verifyM Valid l =
      LogInvalidAcceptedWith Stark.quotientLog P k₀ verifyM Valid l := by
  simp only [LogInvalidAccepted, LogInvalidAcceptedWith, Profile.verifyBytesPinnedOf_eq_with]

theorem pickAttempt_specWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {Valid : Log ByteAns → Digest → PinnedBatch → Prop} {l : Log ByteAns}
    (h : LogInvalidAcceptedWith qlog P k₀ verifyM Valid l) :
    Outcome (verifyM (pickAttemptWith qlog P k₀ verifyM Valid l)) l true l ∧
      ¬ Valid l (pickAttemptWith qlog P k₀ verifyM Valid l).1
        (pickAttemptWith qlog P k₀ verifyM Valid l).2 := by
  unfold pickAttemptWith
  split
  · next h' => exact ⟨h'.choose_spec.choose_spec.1, h'.choose_spec.choose_spec.2.2⟩
  · next h' => exact absurd h h'

theorem pickAttempt_spec {P : Profile} {k₀ : Key}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {Valid : Log ByteAns → Digest → PinnedBatch → Prop} {l : Log ByteAns}
    (h : LogInvalidAccepted P k₀ verifyM Valid l) :
    Outcome (verifyM (pickAttempt P k₀ verifyM Valid l)) l true l ∧
      ¬ Valid l (pickAttempt P k₀ verifyM Valid l).1 (pickAttempt P k₀ verifyM Valid l).2 := by
  unfold pickAttempt
  split
  · next h' => exact ⟨h'.choose_spec.choose_spec.1, h'.choose_spec.choose_spec.2.2⟩
  · next h' => exact absurd h h'

theorem LogInvalidAcceptedWith.mono {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {Valid Valid' : Log ByteAns → Digest → PinnedBatch → Prop} {l : Log ByteAns}
    (hV : ∀ d (st : ByteArray × ByteArray × ByteArray) (G : DomainSep.KeyedInput → Digest),
      (∀ x y, l.dlookup x = some y → G x = y) →
      P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true →
      Valid' l d (pinnedBatchOf st.2.2) → Valid l d (pinnedBatchOf st.2.2))
    (h : LogInvalidAcceptedWith qlog P k₀ verifyM Valid l) : LogInvalidAcceptedWith qlog P k₀ verifyM Valid' l := by
  obtain ⟨d, st, hout, ⟨G, hG, hacc⟩, hbad⟩ := h
  exact ⟨d, st, hout, ⟨G, hG, hacc⟩, fun h' => hbad (hV d st G hG hacc h')⟩

theorem LogInvalidAccepted.mono {P : Profile} {k₀ : Key}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {Valid Valid' : Log ByteAns → Digest → PinnedBatch → Prop} {l : Log ByteAns}
    (hV : ∀ d (st : ByteArray × ByteArray × ByteArray) (G : DomainSep.KeyedInput → Digest),
      (∀ x y, l.dlookup x = some y → G x = y) →
      P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true →
      Valid' l d (pinnedBatchOf st.2.2) → Valid l d (pinnedBatchOf st.2.2))
    (h : LogInvalidAccepted P k₀ verifyM Valid l) : LogInvalidAccepted P k₀ verifyM Valid' l :=
  by
  rw [LogInvalidAccepted_eq_with] at h ⊢
  exact LogInvalidAcceptedWith.mono (qlog := Stark.quotientLog)
    (fun d st G hG hacc hv => hV d st G hG (by rwa [Profile.verifyBytesPinnedOf_eq_with]) hv) h

/-! ## The core -/

/-- `prob_logInvalidAccepted_field_le`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem prob_logInvalidAccepted_field_leWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool} {Nv : ℕ}
    (hv : ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) Nv verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → FixedAcceptsWith qlog P k₀ sys T l a)
    {κ : DomainSep.KeyedInput → ℕ}
    (hκ : ∀ x, transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9 ≤ κ x)
    {A : Type} (E : OracleComp ByteAns A) {Q M : ℕ} (hQ : E.QueryBound Q)
    (hM : E.QueryCost κ M) :
    prob (fun _ l => LogInvalidAcceptedWith qlog P k₀ verifyM
        (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d pb) l) E [] ≤
      ((5 * Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) /
          2 ^ 128 +
        3 * ((M + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLossCost M Q := by
  set SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
  set NT := fixedRootQueries starkModel sys T
  set Valid : Log ByteAns → Digest → PinnedBatch → Prop :=
    fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d pb
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun _ l _ hE => hf ?_).trans ?_
    · obtain ⟨d, st, hout, ⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedCheckOf_of_verifyBytesPinnedOfWith (qlog := qlog) P k₀ sys T hdec hsys
        ((hfaith _ _ hout).1 G hG) hacc).2.1
    rw [prob_false]
    exact add_nonneg (add_nonneg (by positivity) (by positivity)) (hybridLossCost_nonneg _ _)
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hqn0 : 0 < sys.fri.numQueries := by omega
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFam P k₀ sys) s₀ (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes)
    (fun f a => pinnedFixedAcceptsWith qlog s₀ starkModel sys T P.multiArity f a)
    (FixedAcceptsWith qlog P k₀ sys T)
      (fixedSoundWith (qlog := qlog) P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  have hcost : ∀ s l x, (S.step s l x).QueryBound (κ x) := fun s _ x => by
    have h := queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (pinnedGrammarFam_parsesBytes P k₀ sys) s₀ s x
    rw [pinnedGrammarFam_maxDigests] at h
    exact h.mono (hκ x)
  let pick : A × Log ByteAns → Digest × PinnedBatch := fun p =>
    pickAttemptWith qlog P k₀ verifyM Valid p.2
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        ((A × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) pick
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_le_hybridLossCost_log_all S hcost E hQ hM
    (fun _ l => LogInvalidAcceptedWith qlog P k₀ verifyM Valid l) cont hcont
  set adv' := (S.forget A).adversaryLog (fun _ => .pure true) E id
  have hQi : adv'.QueryBound M :=
    (S.forget A).queryBound_adversaryLog_of_cost hcost id (queryCost_byteExperiment_true hM)
  have hQs : adv'.QueryBoundOn IsSqueezeQ (5 * Q) := by
    have h := (S.forget A).queryBoundOn_adversaryLog (P := IsSqueezeQ)
      (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
        (pinnedGrammarFam P k₀ sys) s₀ s x) (computesByteVerifier_true A).queryBound hQ id
    exact h.mono (by rw [Nat.add_zero])
  have hideal := knowledge_pinnedFixedField_v6_569_all_sqWith (qlog := qlog) s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hpinOk hmainOk hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num) hQi hQs pick
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : adv'.bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false adv' pick :=
    bind_batchExperimentPinnedFixed s₀ sys T _ _ pick
  rw [hexp] at hmain
  refine hmain.trans (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans
    (hideal.trans ?_)) le_rfl)
  · obtain ⟨s, l2, L, hr, hco, hkeys, hb, hb', hpre, hEv⟩ := hE
    obtain ⟨hout, hnot⟩ := pickAttempt_specWith (qlog := qlog) hEv
    have hAcc := hfaith _ _ hout
    have hV := verifierAccepts_of_outcome hv _ _ hout
    let f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x :=
      L''.toFun fun _ => Classical.ofNonempty
    have hf' : ∀ x y, L''.dlookup x = some y → f x = y := fun _ _ hxy => Log.toFun_of_dlookup _ hxy
    have hfacc := S.sound _ s l2 L (pick out.1) hr hco hb hb' hAcc f fun x y hxy =>
      hf' x y (dlookup_of_prefix hxy hpre)
    have hfacc' := hfacc
    rw [hma] at hfacc'
    have hcov : BatchCoveredPinned (sys.withFixedCommit (pick out.1).1) P.bounds.toBounds
        (pick out.1).2 := by
      obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
      have h := hV G0 hG0
      simp only [fixedCheckOfWith, Bool.and_eq_true] at h
      exact batchCoveredPinned_of_pinnedBatchCheckOfWith (qlog := qlog) h.2
    refine ⟨⟨f, hf', hfacc'⟩, hcov, fun hg => hnot ?_⟩
    rw [← hma] at hg
    exact extractedValidBytesField_of_goodValidFieldWith (qlog := qlog) hma hadm hpinOk hmainOk hqn0 s₀ hr hco hkeys
      hb hb' hpre hAcc f hf' hfacc hg
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * Q + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Simultaneous knowledge soundness with balance in the field, for a weight bounding the
simulator.** Under the hypotheses of `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique`,
for a computation `verifyM` of `fixedCheckOf` whose accepting runs from a log without new queries
satisfy `FixedAccepts`, a weight `κ` at least `transcriptLoad + 9`, and a byte-level computation
`E` with at most `Q` queries and `κ`-cost at most `M`: the probability that the final log contains
an accepted verification of an attempt whose family `ExtractedValidBytesField` fails is at most
`(5 Q + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + hybridLossCost M Q`. -/
theorem prob_logInvalidAccepted_field_le {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool} {Nv : ℕ}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) Nv verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → FixedAccepts P k₀ sys T l a)
    {κ : DomainSep.KeyedInput → ℕ}
    (hκ : ∀ x, transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9 ≤ κ x)
    {A : Type} (E : OracleComp ByteAns A) {Q M : ℕ} (hQ : E.QueryBound Q)
    (hM : E.QueryCost κ M) :
    prob (fun _ l => LogInvalidAccepted P k₀ verifyM
        (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d pb) l) E [] ≤
      ((5 * Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) /
          2 ^ 128 +
        3 * ((M + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLossCost M Q := by
  simp only [LogInvalidAccepted_eq_with, fixedCheckOf_eq_with] at *
  exact prob_logInvalidAccepted_field_leWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck)
    (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hcpow := hcpow)
    (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk) (s₀ := s₀) (hv := hv) (hfaith := hfaith)
    (hκ := hκ) (E := E) (hQ := hQ) (hM := hM) ..

/-! ## Headlines -/

/-- **Simultaneous knowledge soundness with balance in the field of the binary pinned byte-level
verifier for keys of the family of `k₀`**, under the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique`: there is a computation `verifyM`
of `fixedCheckOf P k₀ sys T` with at most `N_T + N` queries such that, for every byte-level
computation `E` with at most `Q` queries, the probability that the final log of `E` contains an
accepted verification of an attempt (`LogInvalidAccepted`: the run of `verifyM` on it from the
log makes no new query and accepts, and the checks of `verifyBytesPinnedOf` that read no oracle
pass) whose family extracted at `θ = 569 / 1024` is not a `FieldWitness` with unique stage-1
tuples (`ExtractedValidBytesField`) is at most
`(5 Q + SQ) / 2 ^ 128 + 3 (c Q + SQ + N_T) ^ 2 / 2 ^ 257 + (Q (Q - 1) + Q) / 2 ^ 256
+ c Q (c Q + 1) / 2 ^ 257`, `SQ = S · shardQueriesPinnedSponge`, `c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q : ℕ), E.QueryBound Q →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((c * Q + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((Q : ℕ) : ℝ) * ((Q : ℕ) - 1) + (Q : ℕ)) / 2 ^ 256 +
              1 / 2 ^ 256 * ((c * Q : ℕ) : ℝ) * (((c * Q : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  refine ⟨verifyM, hv, fun A E Q hQ => ?_⟩
  have h := prob_logInvalidAccepted_field_le hw hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk
    hmainOk s₀ hv hfaith (κ := fun _ => c)
    (fun x => by have := transcriptLoad_le .v6Batch (P.bounds.shards + 1) x; omega) E hQ
    ((hQ.queryCost (wt := fun _ => c) (k := c) fun _ => le_rfl).mono (le_of_eq (mul_comm _ _)))
  unfold hybridLossCost at h
  exact h.trans (le_of_eq (add_assoc _ _ _).symm)

/-- `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tight`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tightWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAcceptedWith qlog P k₀ verifyM
            (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulWith (qlog := qlog) P k₀ sys T
  exact ⟨verifyM, hv, fun A E Q W hQ hW => (prob_logInvalidAccepted_field_leWith (qlog := qlog)) hw hck hks hT hma hbl
    hqn hqpow hcpow hadm hpinOk hmainOk s₀ hv hfaith (fun _ => le_rfl) E hQ
    (hW.add (hQ.queryCost (wt := fun _ => 9) (k := 9) fun _ => le_rfl))⟩

/-- **Simultaneous knowledge soundness with balance in the field, at the tight bound**: as
`verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique`, for a computation `E` with at most
`Q` queries and transcript load at most `W`, with `c Q` replaced by `W + 9 Q`:
`(5 Q + SQ) / 2 ^ 128 + 3 (W + 9 Q + SQ + N_T) ^ 2 / 2 ^ 257 + hybridLossCost (W + 9 Q) Q`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tight {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q := by
  simp only [LogInvalidAccepted_eq_with, fixedCheckOf_eq_with] at *
  exact verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tightWith (qlog := Stark.quotientLog)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (s₀ := s₀) ..

/-- `logInvalidAccepted_field_of_plain_field_base`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem logInvalidAccepted_field_of_plain_field_baseWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hbl : P.fri.logBlowup = 2) (hadm : sys.admissible = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool} {l : Log ByteAns}
    (h : LogInvalidAcceptedWith qlog P k₀ verifyM
      (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l) :
    LogInvalidAcceptedWith qlog P k₀ verifyM
      (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d pb) l := by
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact h.mono fun _ _ _ _ hacc hv' =>
    extractedFieldPlainBaseValidBytes_of_validWith (qlog := qlog) hdec hsys hfixed hplainC hT hθ hacc hv'

/-- On the logs where every extracted family that is valid with balance in the field is valid
with base-field tables, `LogInvalidAccepted` for the base-field predicate implies it for the
field predicate: the pinned byte-level verifier accepts the attempt. -/
theorem logInvalidAccepted_field_of_plain_field_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hbl : P.fri.logBlowup = 2) (hadm : sys.admissible = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool} {l : Log ByteAns}
    (h : LogInvalidAccepted P k₀ verifyM
      (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l) :
    LogInvalidAccepted P k₀ verifyM
      (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d pb) l := by
  simp only [LogInvalidAccepted_eq_with] at *
  exact logInvalidAccepted_field_of_plain_field_baseWith (qlog := Stark.quotientLog) (hw := hw)
    (hck := hck) (hks := hks) (hT := hT) (hbl := hbl) (hadm := hadm) (hplainC := hplainC) (h := h) ..

/-- **Simultaneous knowledge soundness with balance in the field and base-field tables of the
binary pinned byte-level verifier**: the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique` and constraints that pass
`Admissible.constraintsPlainOk`; the validity predicate is `ExtractedFieldPlainBaseValidBytes`
(base-field tables of the stage-1 projections of the extracted family, equal to `T` on the fixed
columns, every zero vanishing on every row in `ZMod p`, lookup messages balanced in `Fp3Model`,
stage-1 tuples the only pinned members of their stage-1 balls). Same bound. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q : ℕ), E.QueryBound Q →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((c * Q + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((Q : ℕ) : ℝ) * ((Q : ℕ) - 1) + (Q : ℕ)) / 2 ^ 256 +
              1 / 2 ^ 256 * ((c * Q : ℕ) : ℝ) * (((c * Q : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A E Q hQ => (prob_mono (fun _ l hl =>
    logInvalidAccepted_field_of_plain_field_base hw hck hks hT hbl hadm hplainC hl) _ _).trans
      (h A E Q hQ)⟩

/-- `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tightWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
   
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAcceptedWith qlog P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tightWith (qlog := qlog) hw
    hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A E Q W hQ hW => (prob_mono (fun _ l hl =>
    logInvalidAccepted_field_of_plain_field_baseWith (qlog := qlog) hw hck hks hT hbl hadm hplainC hl) _ _).trans
      (h A E Q W hQ hW)⟩

/-- **Simultaneous knowledge soundness with balance in the field and base-field tables, at the
tight bound**: `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tight` with the
validity predicate `ExtractedFieldPlainBaseValidBytes`, for constraints that pass
`Admissible.constraintsPlainOk`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q := by
  simp only [LogInvalidAccepted_eq_with, fixedCheckOf_eq_with] at *
  exact verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tightWith (qlog := Stark.quotientLog)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀) ..

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim

import CryptixProofs.CertiFRI.P3.SetupKeyedPinned
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedTight

/-!
# Soundness of the binary pinned verifier at the tight bound, after an arbitrary setup

The tight theorems of `P3/VerifyBytesPinnedKeyedTight.lean` for every byte-level adversary whose
runs determine the commitment of its key (`RootsTo`). The tight bound charges every byte-level
query `x` of the adversary `transcriptLoad .v6Batch (S + 1) x + 9` field-level queries; for an
adversary `B` with at most `M` queries and weighted cost at most `C` under that weight
(`QueryCost`), the bound is `tightBoundOf S N_T N SQ M C`:

`(5 M₀ + SQ) / 2 ^ 128 + 3 (M' + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M' (M' + 1) / 2 ^ 257`, `M₀ = M + (N_T + N)`, `M' = (N_T + N)(S + 10) + C`.

For the keyed adversary (`M = N_T + Q`, `C = N_T (S + 10) + W + 9 Q`) it is `tightBound S N_T N SQ
Q W` (`tightBoundOf_keyed`). After a setup with at most `N_S` queries and cost `C_S`, it is taken
at `M = N_T + (N_S + Q)` and `C = N_T (S + 10) + (C_S + (W + 9 Q))`; every setup with at most `N_S`
queries has `C_S ≤ N_S (S + 10)` (`queryCost_setup`).

## Results

* `PinnedFamilySoundTight`, `.keyed`, `.setup`, `.mono`.
* `verifyBytesPinned_soundness_v6_569_keyedFamily{,_checked,_plain}_field_base_tight`,
  `verifyBytesPinned_soundness_v6_569_keyedFamily{,_checked,_plain}_base_tight`, each with
  `…_of_keyedFamily`, the keyed tight theorem as its instance.
-/

namespace Cryptix.CertiFRI.P3.SetupKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed TranscriptSim TightBound

/-- **The tight bound for an adversary with at most `M` queries and weighted cost at most `C`**,
for the shard bound `S`, `N_T` queries of the root computation, `N` further queries of the
verifier and `SQ` queries of the field-level verifier. -/
noncomputable def tightBoundOf (S NT N SQ M C : ℕ) : ℝ :=
  ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
    3 * (((NT + N) * (S + 10) + C + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
    hybridLossCost ((NT + N) * (S + 10) + C) (M + (NT + N))

theorem tightBoundOf_nonneg (S NT N SQ M C : ℕ) : 0 ≤ tightBoundOf S NT N SQ M C :=
  add_nonneg (add_nonneg (by positivity) (by positivity)) (hybridLossCost_nonneg _ _)

/-- At the queries and the cost of the keyed adversary, `tightBoundOf` is `tightBound`. -/
theorem tightBoundOf_keyed (S NT N SQ Q W : ℕ) :
    tightBoundOf S NT N SQ (NT + Q) (NT * (S + 10) + (W + Q * 9)) = tightBound S NT N SQ Q W := by
  have h : (NT + N) * (S + 10) + (NT * (S + 10) + (W + Q * 9)) = tightQueries S NT N Q W := by
    unfold tightQueries
    ring
  unfold tightBoundOf tightBound
  rw [h]

/-- The weight of a byte-level query in the tight bound is at most `S + 10`. -/
theorem tightWeight_le (S : ℕ) (x : DomainSep.KeyedInput) :
    transcriptLoad .v6Batch (S + 1) x + 9 ≤ S + 10 := by
  have := transcriptLoad_le .v6Batch (S + 1) x
  omega

/-- A setup with at most `NS` queries costs at most `NS (S + 10)` under the weight of the tight
bound. -/
theorem queryCost_setup {α : Type} {setup : OracleComp ByteAns α} {NS : ℕ}
    (hS : setup.QueryBound NS) (S : ℕ) :
    setup.QueryCost (fun x => transcriptLoad .v6Batch (S + 1) x + 9) (NS * (S + 10)) :=
  hS.queryCost (tightWeight_le S)

/-- **The weighted cost of a setup, the key generation and the adversary.** -/
theorem queryCost_setupKeyedAdversary {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (S : ℕ) {σ A : Type} {setup : OracleComp ByteAns σ} {CS : ℕ}
    (hS : setup.QueryCost (fun x => transcriptLoad .v6Batch (S + 1) x + 9) CS) (k₀ : Key)
    {adv : σ → ByteArray → OracleComp ByteAns A} {Q W : ℕ}
    (hadv : ∀ s vk, (adv s vk).QueryBound Q)
    (hload : ∀ s vk, (adv s vk).QueryCost (transcriptLoad .v6Batch (S + 1)) W) :
    (setupKeyedAdversary setup k₀ sys T adv).QueryCost
      (fun x => transcriptLoad .v6Batch (S + 1) x + 9)
      (fixedRootQueries starkModel sys T * (S + 10) + (CS + (W + Q * 9))) := by
  unfold setupKeyedAdversary afterSetup pairSetup
  refine (((hS.bind fun _ => ((queryBound_keygenRootComp .v6Batch sys T).queryCost
    (wt := fun x => transcriptLoad .v6Batch (S + 1) x + 9) (tightWeight_le S)).bind
      fun _ => queryCost_pure _ 0).bind fun _ =>
        ((hload _ _).add_const (hadv _ _) 9).bind fun _ => queryCost_pure _ 0)).mono
    (le_of_eq ?_)
  ring

/-- **Soundness at the tight bound of the binary pinned byte-level verifier for every adversary
that determines the commitment of its key**, on the event that the decoded preamble of an
accepted batch fails `Pred`: for every adversary `B` with at most `M` queries and cost at most
`C` under the weight `transcriptLoad .v6Batch (S + 1) + 9`, the bound `tightBoundOf S N_T N SQ M
C`. -/
def PinnedFamilySoundTight (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (Pred : BatchPreamble Goldilocks Digest → Prop) : Prop :=
  let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
  let NT := fixedRootQueries starkModel sys T
  let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
  ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
    ∀ (K A : Type) (key : K → Digest) (B : OracleComp ByteAns (K × A)) (M C : ℕ),
      B.QueryBound M →
      B.QueryCost (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) C →
      RootsTo sys T key B → ∀ output : A → ByteArray × ByteArray × ByteArray,
        prob (fun out l =>
            (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
              P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ (key out.1.1))) (output out.1.2).1
                (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
            ¬ Pred (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
          (byteExperiment verifyM B fun p => (key p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBoundOf P.bounds.shards NT N SQ M C

namespace PinnedFamilySoundTight

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
  {Pred : BatchPreamble Goldilocks Digest → Prop}

/-- Weakening the predicate, on accepted batches. -/
theorem mono (h : PinnedFamilySoundTight P k₀ sys T Pred)
    {Pred' : BatchPreamble Goldilocks Digest → Prop}
    (hP : ∀ (d : Digest) (st : ByteArray × ByteArray × ByteArray) (G : DomainSep.KeyedInput → Digest),
      P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true →
      Pred (pinnedBatchOf st.2.2).batch.preamble → Pred' (pinnedBatchOf st.2.2).batch.preamble) :
    PinnedFamilySoundTight P k₀ sys T Pred' := by
  unfold PinnedFamilySoundTight at h ⊢
  obtain ⟨verifyM, hv, hb⟩ := h
  exact ⟨verifyM, hv, fun K A key B M C hB hC hr output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun G hG =>
      hP _ _ G hG.2 hS)⟩) _ _).trans (hb K A key B M C hB hC hr output)⟩

/-- **The keyed form**: the statement of the keyed tight theorems. -/
theorem keyed (h : PinnedFamilySoundTight P k₀ sys T Pred) :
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
              ¬ Pred (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  unfold PinnedFamilySoundTight at h
  obtain ⟨verifyM, hv, hb⟩ := h
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  rw [← tightBoundOf_keyed]
  exact hb Digest A (fun d => d) _ _ _ (queryBound_keyedAdversary k₀ sys T hadv)
    (queryCost_keyedAdversary k₀ sys T P.bounds.shards hadv hload)
    (rootsTo_keyedAdversary k₀ adv) output

/-- **After an arbitrary setup** with at most `NS` queries and cost at most `CS` under the weight
of the tight bound (at most `NS (S + 10)`, `queryCost_setup`), then the key generation from `T`,
then the adversary on the setup's output and the key's bytes. -/
theorem setup (h : PinnedFamilySoundTight P k₀ sys T Pred) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (σ A : Type) (setup : OracleComp ByteAns σ) (NS CS : ℕ), setup.QueryBound NS →
      setup.QueryCost (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) CS →
      ∀ (adv : σ → ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ s vk, (adv s vk).QueryBound Q) →
        (∀ s vk, (adv s vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1.2)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ Pred (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (setupKeyedAdversary setup k₀ sys T adv)
              fun p => (p.1.2, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBoundOf P.bounds.shards NT N SQ (NT + (NS + Q))
              (NT * (P.bounds.shards + 10) + (CS + (W + Q * 9))) := by
  unfold PinnedFamilySoundTight at h
  obtain ⟨verifyM, hv, hb⟩ := h
  exact ⟨verifyM, hv, fun σ A setup NS CS hS hSC adv Q W hadv hload output =>
    hb (σ × Digest) A (fun k => k.2) _ _ _ (queryBound_setupKeyedAdversary hS k₀ hadv)
      (queryCost_setupKeyedAdversary P.bounds.shards hSC k₀ hadv hload)
      (rootsTo_setupKeyedAdversary setup k₀ adv) output⟩

end PinnedFamilySoundTight

/-- **Soundness at the tight bound of the binary pinned byte-level verifier for every adversary
that determines the commitment of its key**, under the hypotheses of
`verifyBytesPinned_soundness_v6_569_keyed_field_base_tight`, on the event that an accepted batch
fails `BatchStatementHoldsFieldBase`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_field_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    PinnedFamilySoundTight P k₀ sys T (BatchStatementHoldsFieldBase starkModel sys T P.bounds) := by
  unfold PinnedFamilySoundTight
  intro N NT SQ
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq, hcost⟩ :=
    pinnedFixedTranscriptSimulationCost (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hadm hpinOk hmainOk le_rfl le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun K A key B M C hadvK hload hroot output => ?_⟩
  let attempt : K × A → Digest × PinnedBatch := fun p => (key p.1, pinnedBatchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9 ≤ P.bounds.shards + 10 :=
    tightWeight_le P.bounds.shards
  have hM : (byteExperiment verifyM B attempt).QueryCost
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      ((NT + N) * (P.bounds.shards + 10) + C) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (fun a => (hv.queryBound a).queryCost hκ) hload attempt).mono (le_of_eq (Nat.add_comm _ _))
  let E : Digest × PinnedBatch → Prop := fun a =>
    ¬ BatchStatementHoldsFieldBase starkModel sys T P.bounds a.2.batch.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM B attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ (key out.1.1))) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T P.bounds
          (pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := rootIs_of_byteExperiment hroot hout G hG
    obtain ⟨hchk, hf, -⟩ := fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    exact tightBoundOf_nonneg _ _ _ _ _ _
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  let cont : K × A → OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((K × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLossCost S hcost hv hfaith B hadvK attempt hM E
    (fun a => BatchCoveredPinned (sys.withFixedCommit a.1) P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedCheckOf, Bool.and_eq_true] at h
      exact ⟨batchCoveredPinned_of_pinnedBatchCheckOf h.2, hE⟩) cont hcont
  have hideal := soundness_pinnedFixedFieldBase_v6_569_checked_sq s₀ sys T P.bounds hbl' hqn'
    hqpow' hadm hpinOk hmainOk hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num)
    (S.queryBound_adversary_of_cost hcost attempt hM)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM B attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversary verifyM B attempt) attempt :=
    bind_batchExperimentPinnedFixed s₀ sys T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal.trans ?_)) le_rfl
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

theorem verifyBytesPinned_soundness_v6_569_keyedFamily_checked_field_base_tight {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    PinnedFamilySoundTight P k₀ sys T (BatchStatementHoldsFieldBase starkModel sys T P.bounds) :=
  verifyBytesPinned_soundness_v6_569_keyedFamily_field_base_tight (Key.wireOk_spec hw) hck hks hT
    hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀

/-- On the event that an accepted batch fails `BatchStatementHoldsFieldPlainBase`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_plain_field_base_tight {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    PinnedFamilySoundTight P k₀ sys T
      (BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds) := by
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact (verifyBytesPinned_soundness_v6_569_keyedFamily_checked_field_base_tight hw hck hks hT hma
    hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀).mono fun _ _ _ hG hS =>
      hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT
        (heights_of_verifyBytesPinnedOf hdec hsys hG)
        (twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed hG)

/-- On the event that an accepted batch fails `BatchStatementHoldsBase`, under the hypotheses of
`verifyBytesPinned_soundness_v6_569_keyed_base_tight`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    PinnedFamilySoundTight P k₀ sys T (BatchStatementHoldsBase starkModel sys T P.bounds) := by
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  have := fp3Model_charP
  exact (verifyBytesPinned_soundness_v6_569_keyedFamily_field_base_tight hw hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk s₀).mono fun _ _ _ hG hS =>
      hS.toInt hkey (statementOk_of_verifyBytesPinnedOf hdec hsys hstmt hG)

theorem verifyBytesPinned_soundness_v6_569_keyedFamily_checked_base_tight {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    PinnedFamilySoundTight P k₀ sys T (BatchStatementHoldsBase starkModel sys T P.bounds) :=
  verifyBytesPinned_soundness_v6_569_keyedFamily_base_tight (Key.wireOk_spec hw) hck hks hT hma
    hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀

/-- On the event that an accepted batch fails `BatchStatementHoldsPlainBase`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_plain_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    PinnedFamilySoundTight P k₀ sys T
      (BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds) := by
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact (verifyBytesPinned_soundness_v6_569_keyedFamily_checked_base_tight hw hck hks hT hma hbl
    hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀).mono fun _ _ _ hG hS =>
      hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT
        (heights_of_verifyBytesPinnedOf hdec hsys hG)
        (twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed hG)

/-! ## The keyed tight theorems are the instances at `keyedAdversary` -/

section Instances

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}

theorem verifyBytesPinned_soundness_v6_569_keyed_field_base_tight_of_keyedFamily (hw : k₀.WireOk)
    (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_field_base_tight hw hck hks hT hma hbl hqn
      hqpow hcpow hadm hpinOk hmainOk s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_field_base_tight hw hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight_of_keyedFamily
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight hw hck hks hT hma
      hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_checked_field_base_tight hw hck hks hT hma hbl
    hqn hqpow hcpow hadm hpinOk hmainOk s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight_of_keyedFamily
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight hw hck hks hT hma
      hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_plain_field_base_tight hw hck hks hT hma hbl
    hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_base_tight_of_keyedFamily (hw : k₀.WireOk)
    (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_base_tight hw hck hks hT hma hbl hqn
      hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_base_tight hw hck hks hT hma hbl hqn hqpow
    hcpow hadm hpinOk hmainOk hkey hstmt s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight_of_keyedFamily
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight hw hck hks hT hma hbl
      hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_checked_base_tight hw hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight_of_keyedFamily
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight hw hck hks hT hma hbl hqn
      hqpow hcpow hadm hpinOk hmainOk hkey hstmt hplainC s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_plain_base_tight hw hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk hkey hstmt hplainC s₀).keyed

end Instances

end Cryptix.CertiFRI.P3.SetupKeyed

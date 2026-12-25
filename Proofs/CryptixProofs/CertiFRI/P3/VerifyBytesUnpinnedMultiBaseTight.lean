import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiBase
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiTight

/-!
# One-shard byte-level soundness with base-field traces at the tight bound, variable arity

The theorems of `P3/VerifyBytesUnpinnedMultiBase.lean` at the three 8-ary presets
`compact400KBBalanced`, `ultraCompact400KBZk` and `compact400KBFast`, with their hypotheses and
events (an accepted batch fails the statement of one shard with base-field tuples,
`Exec/Stark/OneShardStatementBase.lean`), for every adversary with at most `Q` queries and every
`W` bounding its transcript load on every key (`QueryCost (transcriptLoad .v6Batch 2) W`), at the
bound `tightBound 1 N_T N SQ Q W` (`P3/TightBoundDefs.lean`):

`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = 11 (2 N_T + N) + W + 9 Q`,

with `N_T = 0` for keys without fixed traces. For generated keys the transcript hybrid is charged
at the weighted cost `M` of the byte-level experiment, as in
`P3/VerifyBytesUnpinnedMultiTight.lean`, and the field-level bound is that of the base-field
statement (`soundness_tensorFixedMultiFieldBase_<preset>_checked_sq`); for keys without fixed
traces the base-field statement fails only inside the one-shard violation event
(`violates_of_not_oneShardStatementHoldsFieldBaseM`). At the largest transcript load `2 Q` the
tight bound is at most the bound of `P3/VerifyBytesUnpinnedMultiBase.lean`
(`TightBound.tightBound_one_le`, `TightBound.tightBound_noFixed_le`).

## Main results

* `verifyBytesUnpinnedMulti_keyed_good_of_ideal_tight`: for a generated key, the byte-level bound
  of the event that an accepted batch fails a statement `Good`, from an ideal-model bound of the
  variable-arity verifier for `Good`, at the tight bound.
* `verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal_tight`: for a key without fixed traces,
  the base-field statement, from the ideal-model bound of the one-shard violation event, at the
  tight bound.
* `verifyBytes_oneShard_soundness_ep1*_keyed_field_base_tight`, `_keyed_plain_field_base_tight`,
  `_keyed_plain_base_tight`, `_noFixed_field_base_tight`, `_noFixed_plain_field_base_tight`,
  `_noFixed_plain_base_tight`, `_imported_plain_base_tight`, for `ep1Balanced`, `ep1UltraZk` and
  `ep1Fast`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk VerifyBytesUnpinnedNoFixed VerifyBytesUnpinnedMultiKeyed VerifyBytesUnpinnedBase
  TranscriptSim TightBound

/-! ## The generic forms -/

/-- `verifyBytesUnpinnedMulti_keyed_good_of_ideal_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesUnpinnedMulti_keyed_good_of_ideal_tightWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (Good : BatchPreamble Goldilocks Digest → Prop)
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
                tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
                BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                ¬ Good (attempt out.1).2.preamble)
          (batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ Good (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq, hcost₀⟩ :=
    fixedBatchTranscriptSimulationCostMWith (qlog := qlog) (fslots := max 32 (fslotsBound sys 3))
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
  let E : Digest × Batch → Prop := fun a => ¬ Good a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ Good (batchOf (output out.1.2).2.2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, -⟩ :=
      (fixedBatchCheckOf_of_verifyBytesOfWith (qlog := qlog)) P k₀ sys T hdec hsys hroot hacc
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
      simp only [fixedBatchCheckOfWith, Bool.and_eq_true] at h
      exact ⟨(Profile.batchCovered_of_batchCheckOfWith (qlog := qlog)) h.2, hE⟩) cont hcont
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

/-- **One-shard byte-level soundness of the variable-arity verifier for generated keys, from the
ideal-model bound, at the tight bound**, for any statement `Good` of the preamble: the hypotheses
of `verifyBytesUnpinnedMulti_keyed_good_of_ideal` and one shard, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound `tightBound 1 N_T N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = 11 (2 N_T + N) + W + 9 Q`. -/
theorem verifyBytesUnpinnedMulti_keyed_good_of_ideal_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (Good : BatchPreamble Goldilocks Digest → Prop)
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
                ¬ Good (attempt out.1).2.preamble)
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
              ¬ Good (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_keyed_good_of_ideal_tightWith (qlog := Stark.quotientLog) (Good := Good) (hw := hw) (hck := hck) (hks := hks) (hshards1 := hshards1) (hma := hma) (hcapP := hcapP) (hnum := hnum) (s₀ := s₀) (hideal := hideal)

/-- **One-shard byte-level soundness of the variable-arity verifier for a key without fixed
traces, with base-field tuples, from the ideal-model bound, at the tight bound**: the hypotheses
and the event of `verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal`, for an adversary with at
most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 0 N SQ Q W`: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M = 11 N + W + 9 Q`. -/
theorem verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {θ : ℝ} {L : ℕ}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hadm : sys.admissible = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hlbU : P.fri.logBlowup ≤ unpinnedMaxLogLdeHeight)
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
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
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
  exact ⟨⟨G, hG, hacc⟩, violates_of_not_oneShardStatementHoldsFieldBaseM hdec hks hnf hshards1
    hma hadm hθ hlbU hacc hbad⟩

/-! ## `FriParams.compact400KBBalanced` -/

/-- `verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  (verifyBytesUnpinnedMulti_keyed_good_of_ideal_tightWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre)
    (Key.wireOk_spec hw) hck hks hshards1 (multiArity_of_compact400KBBalanced hfri)
    (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_tensorFixedMultiFieldBase_compact400KBBalanced_checked_sqWith (qlog := qlog)) s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with lookup balance in the field and base-field tuples, at `FriParams.compact400KBBalanced`,
at the tight bound** (`logBlowup 4, 58 queries, query proof of work 28`):
the hypotheses and the event of `verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base`
(an accepted batch fails `OneShardStatementHoldsFieldBase` for `T`), for an adversary with at
most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 N_T N SQ Q W`: `(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`,
`M = 11 (2 N_T + N) + W + 9 Q`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base_tight {P : Profile} {k₀ : Key}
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
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base_tightWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (s₀ := s₀)

/-- `verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base_tightWith (qlog := qlog)) hw hck hks hT hshards1
      hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfMWith (qlog := qlog)) hshards1
        (multiArity_of_compact400KBBalanced hfri) hdec hsys hT hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and lookup balance in
the field, at `FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event
of `verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base` (an accepted batch fails
`OneShardStatementHoldsFieldPlainBase` for `T`), at the bound `tightBound 1 N_T N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base_tight {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base_tightWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hplainC := hplainC) (s₀ := s₀)

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and integer lookup
balance, at `FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_base` (an accepted batch fails
`OneShardStatementHoldsPlainBase` for `T`), at the bound `tightBound 1 N_T N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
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
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyBytesOfM hshards1
        (multiArity_of_compact400KBBalanced hfri) hdec hsys hT hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field and base-field tuples, at `FriParams.compact400KBBalanced`,
at the tight bound** (`logBlowup 4, 58 queries, query proof of work 28`):
the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base` (an accepted batch fails
`OneShardStatementHoldsFieldBase` for the empty fixed traces), for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound `tightBound 1 0 N SQ Q W`:
`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M = 11 N + W + 9 Q`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base_tight {P : Profile} {k : Key}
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
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W :=
  verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal_tight hw hck hks hnf hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) hadm
    (by rw [show P.fri.logBlowup = 4 by rw [hfri]; rfl]; norm_num)
    (by rw [show P.fri.logBlowup = 4 by rw [hfri]; rfl]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sq s₀ sys
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row of base-field tables and lookup balance in the field,
at `FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_base` (an accepted batch fails
`OneShardStatementHoldsFieldPlainBase` for the empty fixed traces), at the bound
`tightBound 1 0 N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_base_tight {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base_tight hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM_key hw hdec hks hnf hshards1
        (multiArity_of_compact400KBBalanced hfri) hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row of base-field tables and integer lookup balance, at
`FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_base` (an accepted batch fails
`OneShardStatementHoldsPlainBase` for the empty fixed traces), at the bound
`tightBound 1 0 N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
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
              ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base_tight hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyBytesOfM_key hw hdec hks hnf hshards1
        (multiArity_of_compact400KBBalanced hfri) hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **One-shard soundness for an imported key at `FriParams.compact400KBBalanced`, from runnable
checks, with base-field tables, at the tight bound.** The hypotheses and the first four
conclusions of `verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_base`: `k` is the key
that key generation from `T` produces against keyed BLAKE3, every run of the experiment whose
final log agrees with keyed BLAKE3 generates `k`, and the verifier reads `vkBytes` as the
bytes of `k`. In the experiment that generates the key from `T` and gives its bytes to an
adversary with at most `Q` queries and transcript load at most `W` on every key, the
probability that the verifier accepts the generated key with the adversary's output while the
decoded preamble fails `OneShardStatementHoldsPlainBase` is at most `tightBound 1 N_T N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = 11 (2 N_T + N) + W + 9 Q`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_base_tight {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨hkd, hrun, hgen, hcongr, -⟩ :=
    verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_base (P := P) hdec hw hck hks hT hroot
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  exact ⟨hkd, hrun, hgen, hcongr,
    verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_base_tight
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hshards1 hfri hadm hnum hkey
      hstmt hplainC s₀⟩

/-! ## `FriParams.ultraCompact400KBZk` -/

/-- `verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  (verifyBytesUnpinnedMulti_keyed_good_of_ideal_tightWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre)
    (Key.wireOk_spec hw) hck hks hshards1 (multiArity_of_ultraCompact400KBZk hfri)
    (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_tensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sqWith (qlog := qlog)) s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with lookup balance in the field and base-field tuples, at `FriParams.ultraCompact400KBZk`,
at the tight bound** (`logBlowup 4, 55 queries, query proof of work 30, non-hiding`):
the hypotheses and the event of `verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base`
(an accepted batch fails `OneShardStatementHoldsFieldBase` for `T`), for an adversary with at
most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 N_T N SQ Q W`: `(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`,
`M = 11 (2 N_T + N) + W + 9 Q`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base_tight {P : Profile} {k₀ : Key}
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
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base_tightWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (s₀ := s₀)

/-- `verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base_tightWith (qlog := qlog)) hw hck hks hT hshards1
      hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfMWith (qlog := qlog)) hshards1
        (multiArity_of_ultraCompact400KBZk hfri) hdec hsys hT hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and lookup balance in
the field, at `FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event
of `verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base` (an accepted batch fails
`OneShardStatementHoldsFieldPlainBase` for `T`), at the bound `tightBound 1 N_T N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base_tight {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base_tightWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hplainC := hplainC) (s₀ := s₀)

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and integer lookup
balance, at `FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_base` (an accepted batch fails
`OneShardStatementHoldsPlainBase` for `T`), at the bound `tightBound 1 N_T N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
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
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyBytesOfM hshards1
        (multiArity_of_ultraCompact400KBZk hfri) hdec hsys hT hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field and base-field tuples, at `FriParams.ultraCompact400KBZk`,
at the tight bound** (`logBlowup 4, 55 queries, query proof of work 30, non-hiding`):
the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base` (an accepted batch fails
`OneShardStatementHoldsFieldBase` for the empty fixed traces), for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound `tightBound 1 0 N SQ Q W`:
`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M = 11 N + W + 9 Q`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base_tight {P : Profile} {k : Key}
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
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W :=
  verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal_tight hw hck hks hnf hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) hadm
    (by rw [show P.fri.logBlowup = 4 by rw [hfri]; rfl]; norm_num)
    (by rw [show P.fri.logBlowup = 4 by rw [hfri]; rfl]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sq s₀ sys
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row of base-field tables and lookup balance in the field,
at `FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_base` (an accepted batch fails
`OneShardStatementHoldsFieldPlainBase` for the empty fixed traces), at the bound
`tightBound 1 0 N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_base_tight {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base_tight hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM_key hw hdec hks hnf hshards1
        (multiArity_of_ultraCompact400KBZk hfri) hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row of base-field tables and integer lookup balance, at
`FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_base` (an accepted batch fails
`OneShardStatementHoldsPlainBase` for the empty fixed traces), at the bound
`tightBound 1 0 N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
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
              ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base_tight hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyBytesOfM_key hw hdec hks hnf hshards1
        (multiArity_of_ultraCompact400KBZk hfri) hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **One-shard soundness for an imported key at `FriParams.ultraCompact400KBZk`, from runnable
checks, with base-field tables, at the tight bound.** The hypotheses and the first four
conclusions of `verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_base`: `k` is the key
that key generation from `T` produces against keyed BLAKE3, every run of the experiment whose
final log agrees with keyed BLAKE3 generates `k`, and the verifier reads `vkBytes` as the
bytes of `k`. In the experiment that generates the key from `T` and gives its bytes to an
adversary with at most `Q` queries and transcript load at most `W` on every key, the
probability that the verifier accepts the generated key with the adversary's output while the
decoded preamble fails `OneShardStatementHoldsPlainBase` is at most `tightBound 1 N_T N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = 11 (2 N_T + N) + W + 9 Q`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_base_tight {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨hkd, hrun, hgen, hcongr, -⟩ :=
    verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_base (P := P) hdec hw hck hks hT hroot
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  exact ⟨hkd, hrun, hgen, hcongr,
    verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_base_tight
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hshards1 hfri hadm hnum hkey
      hstmt hplainC s₀⟩

/-! ## `FriParams.compact400KBFast` -/

/-- `verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  (verifyBytesUnpinnedMulti_keyed_good_of_ideal_tightWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre)
    (Key.wireOk_spec hw) hck hks hshards1 (multiArity_of_compact400KBFast hfri)
    (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_tensorFixedMultiFieldBase_compact400KBFast_checked_sqWith (qlog := qlog)) s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with lookup balance in the field and base-field tuples, at `FriParams.compact400KBFast`,
at the tight bound** (`logBlowup 4, 62 queries, query proof of work 24`):
the hypotheses and the event of `verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base`
(an accepted batch fails `OneShardStatementHoldsFieldBase` for `T`), for an adversary with at
most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound 1 N_T N SQ Q W`: `(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`,
`M = 11 (2 N_T + N) + W + 9 Q`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base_tight {P : Profile} {k₀ : Key}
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
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base_tightWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (s₀ := s₀)

/-- `verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base_tightWith (qlog := qlog)) hw hck hks hT hshards1
      hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfMWith (qlog := qlog)) hshards1
        (multiArity_of_compact400KBFast hfri) hdec hsys hT hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and lookup balance in
the field, at `FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event
of `verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base` (an accepted batch fails
`OneShardStatementHoldsFieldPlainBase` for `T`), at the bound `tightBound 1 N_T N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base_tight {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base_tightWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hplainC := hplainC) (s₀ := s₀)

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and integer lookup
balance, at `FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_base` (an accepted batch fails
`OneShardStatementHoldsPlainBase` for `T`), at the bound `tightBound 1 N_T N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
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
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyBytesOfM hshards1
        (multiArity_of_compact400KBFast hfri) hdec hsys hT hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field and base-field tuples, at `FriParams.compact400KBFast`,
at the tight bound** (`logBlowup 4, 62 queries, query proof of work 24`):
the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base` (an accepted batch fails
`OneShardStatementHoldsFieldBase` for the empty fixed traces), for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound `tightBound 1 0 N SQ Q W`:
`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M = 11 N + W + 9 Q`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base_tight {P : Profile} {k : Key}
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
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W :=
  verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal_tight hw hck hks hnf hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hadm
    (by rw [show P.fri.logBlowup = 4 by rw [hfri]; rfl]; norm_num)
    (by rw [show P.fri.logBlowup = 4 by rw [hfri]; rfl]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sq s₀ sys
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row of base-field tables and lookup balance in the field,
at `FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_base` (an accepted batch fails
`OneShardStatementHoldsFieldPlainBase` for the empty fixed traces), at the bound
`tightBound 1 0 N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_base_tight {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base_tight hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM_key hw hdec hks hnf hshards1
        (multiArity_of_compact400KBFast hfri) hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row of base-field tables and integer lookup balance, at
`FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_base` (an accepted batch fails
`OneShardStatementHoldsPlainBase` for the empty fixed traces), at the bound
`tightBound 1 0 N SQ Q W` of
`verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base_tight`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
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
              ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base_tight hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyBytesOfM_key hw hdec hks hnf hshards1
        (multiArity_of_compact400KBFast hfri) hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **One-shard soundness for an imported key at `FriParams.compact400KBFast`, from runnable
checks, with base-field tables, at the tight bound.** The hypotheses and the first four
conclusions of `verifyBytes_oneShard_soundness_ep1Fast_imported_plain_base`: `k` is the key
that key generation from `T` produces against keyed BLAKE3, every run of the experiment whose
final log agrees with keyed BLAKE3 generates `k`, and the verifier reads `vkBytes` as the
bytes of `k`. In the experiment that generates the key from `T` and gives its bytes to an
adversary with at most `Q` queries and transcript load at most `W` on every key, the
probability that the verifier accepts the generated key with the adversary's output while the
decoded preamble fails `OneShardStatementHoldsPlainBase` is at most `tightBound 1 N_T N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = 11 (2 N_T + N) + W + 9 Q`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_imported_plain_base_tight {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨hkd, hrun, hgen, hcongr, -⟩ :=
    verifyBytes_oneShard_soundness_ep1Fast_imported_plain_base (P := P) hdec hw hck hks hT hroot
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  exact ⟨hkd, hrun, hgen, hcongr,
    verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_base_tight
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hshards1 hfri hadm hnum hkey
      hstmt hplainC s₀⟩

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase

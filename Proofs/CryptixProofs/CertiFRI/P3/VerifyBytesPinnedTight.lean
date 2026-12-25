import CryptixProofs.CertiFRI.P3.TightBoundDefs
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseNoFixed

/-!
# Pinned byte-level soundness at the tight bound, for keys without fixed traces

The theorems of `P3/VerifyBytesPinnedBaseNoFixed.lean` (and `verifyBytesPinned_soundness_v6_569_sq`
they derive from), with their hypotheses, for every adversary with at most `Q` queries and every
`W` bounding its transcript load (`QueryCost (transcriptLoad .v6Batch (S + 1)) W`, the number of
32-byte words of its transcript hashes, each counted up to `S + 1`), at the bound
`tightBound S 0 N SQ Q W` (`P3/TightBoundDefs.lean`):

`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M = N (S + 10) + W + 9 Q`.

Every adversary with at most `Q` queries has transcript load at most `Q (S + 1)`
(`TightBound.queryCost_transcriptLoad`), and at that load the bound is at most the earlier one
(`TightBound.tightBound_le_c`).

## Main results

* `VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight`: the event of
  `verifyBytesPinned_soundness_v6_569_sq`.
* `verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight`,
  `verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight`,
  `verifyBytesPinned_soundness_v6_569_noFixed_base_tight`,
  `verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkPinned ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  TranscriptSim TightBound

/-- `verifyBytesPinned_soundness_v6_569_tight`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_tightWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let slots := max P.fri.numQueries sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier
    (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q W : ℕ), adv.QueryBound Q →
        adv.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32 slots 64))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32 slots 64 x),
                BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f
                  (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2) [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ slots
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, c, S, hsq, hcost⟩ :=
    pinnedTranscriptSimulationCostWith (qlog := qlog) (key := key) (fslots := 32) (slots := slots) hma hadm hpinOk
      hmainOk le_rfl (Nat.succ_le_succ (le_max_right _ _)) s₀
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  have hκ : ∀ x, transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9 ≤ P.bounds.shards + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch (P.bounds.shards + 1) x; omega
  have hM : (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2).QueryCost
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (tightQueries P.bounds.shards 0 N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (fun a => (hv.queryBound a).queryCost hκ) (hload.add_const hadv 9) _).mono
      (le_of_eq (by unfold tightQueries; ring))
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, -, key', sys', -, -, -, hk', hs', hf', -⟩ :=
        Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
      rw [hk] at hk'
      cases hk'
      rw [hs] at hs'
      cases hs'
      exact hf hf'
    · rw [prob_false]
      exact tightBound_nonneg _ _ _ _ _ _
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hmain := prob_byteExperiment_pinned_le_costWith (qlog := qlog) hma hbl' hqn' hqpow' hadm hpinOk hmainOk
    le_rfl (Nat.succ_le_succ (le_max_right _ _)) hcpow' (by rw [hqpow']; norm_num)
    (by norm_num) hv hfaith S hsq hcost adv hadv (fun a => pinnedBatchOf (output a).2.2) hM
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
    rw [hk] at hk'
    cases hk'
    rw [hs] at hs'
    cases hs'
    have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv adv _ hout G hG, hbo]
    exact hchk
  · unfold tightBound
    simp only [Nat.zero_add, Nat.add_zero]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (Q + N) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` at the tight bound**: the hypotheses
and the event of `verifyBytesPinned_soundness_v6_569_sq`, for an adversary with at most `Q`
queries and transcript load at most `W`, at the bound `tightBound S 0 N SQ Q W`:
`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M = N (S + 10) + W + 9 Q`. -/
theorem verifyBytesPinned_soundness_v6_569_tight {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let slots := max P.fri.numQueries sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q W : ℕ), adv.QueryBound Q →
        adv.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32 slots 64))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32 slots 64 x),
                BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f
                  (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2) [] ≤
            tightBound P.bounds.shards 0 N SQ Q W :=
  verifyBytesPinned_soundness_v6_569_tightWith (qlog := Stark.quotientLog) (hk := hk) (hs := hs)
    (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (s₀ := s₀) ..

end Cryptix.CertiFRI.P3.VerifyBytesPinnedSound

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  Polynomial TranscriptSim TightBound

/-- `verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_field_base_tightWith
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier
    (fun G pb => P.pinnedBatchCheckOfWith qlog k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  obtain ⟨verifyM, hv, hbound⟩ := VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tightWith (qlog := qlog)
    (P := P) hdec hks hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  refine (prob_mono_of_outcome fun out l _ hE => ?_).trans
    (hbound A (adv (encodeKey k)) Q W (hadv _) (hload _) output)
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun l' f hex => hbad ?_⟩
  have htwo := twoAdic_of_verifyBytesPinnedOf_keyWith (qlog := qlog) hdec hks hfixed hacc
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', hf, -, -, hb, hcov, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hbo] at hex htwo ⊢
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ sys.fri.logBlowup := by
    rw [hf, hbl]; norm_num
  exact batchStatementHoldsFieldBase_of_not_violates hnf (preOk_of_pinnedBatchCheckOfWith (qlog := qlog) hchk hcov)
    hcov.rows hθ htwo fun hv => hv hex

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
lookup balance in the field and base-field tuples, at the tight bound**: the hypotheses and the
event of `verifyBytesPinned_soundness_v6_569_noFixed_field_base`, for an adversary with at most
`Q` queries and transcript load at most `W` on every key, at the bound
`tightBound S 0 N SQ Q W`:
`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M = N (S + 10) + W + 9 Q`. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W :=
  verifyBytesPinned_soundness_v6_569_noFixed_field_base_tightWith (qlog := Stark.quotientLog)
    (hw := hw) (hck := hck) (hks := hks) (hnf := hnf) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (s₀ := s₀) ..

/-- `verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tightWith
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier
    (fun G pb => P.pinnedBatchCheckOfWith qlog k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_noFixed_field_base_tightWith (qlog := qlog)
    hw hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := fixedTraceOk_emptyTrace_of_key hw hks hnf
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  have htwo := twoAdic_of_verifyBytesPinnedOf_keyWith (qlog := qlog) hdec hks hfixed hacc
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hbo] at hS htwo ⊢
  exact hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC
    hT (heights_of_pinnedBatchCheckOfWith (qlog := qlog) hchk) fun q hq => by have := htwo q hq; omega

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
every constraint enforced on every row of base-field tables and lookup balance in the field, at
the tight bound**: the hypotheses and the event of
`verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base`, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W :=
  verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tightWith (qlog := Stark.quotientLog)
    (hw := hw) (hck := hck) (hks := hks) (hnf := hnf) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀) ..

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
base-field tuples, at the tight bound**: the hypotheses and the event of
`verifyBytesPinned_soundness_v6_569_noFixed_base`, for an adversary with at most `Q` queries and
transcript load at most `W` on every key, at the bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsBase starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight
    hw hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have := fp3Model_charP
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      hS.toInt hkey (statementOk_of_verifyBytesPinnedOf_key hdec hks hstmt hG.2))⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
every constraint enforced on every row of base-field tables, at the tight bound**: the hypotheses
and the event of `verifyBytesPinned_soundness_v6_569_noFixed_plain_base`, for an adversary with
at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_noFixed_base_tight hw hck
    hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := fixedTraceOk_emptyTrace_of_key hw hks hnf
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  have htwo := twoAdic_of_verifyBytesPinnedOf_key hdec hks hfixed hacc
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hbo] at hS htwo ⊢
  exact hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC
    hT (heights_of_pinnedBatchCheckOf hchk) fun q hq => by have := htwo q hq; omega

end Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

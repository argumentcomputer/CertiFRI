import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixedMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixedMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMulti133
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMultiFast133
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMultiCompact133
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedChecked

/-!
# Random-oracle soundness of the variable-arity pinned byte-level verifier for generated keys

The statement of `VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked` for
profiles that fold with variable arity (`Profile.multiArity`, so `Stark.verifyBatchPinned true`),
at all three shipped `EP1` presets:

* `FriParams.compact400KBBalanced`: `(logBlowup 4, 58 queries, query proof of work 28)`, arity up
  to `8`, final polynomial of length `256`; 128-bit key check `Admissible.pinningOk` at `L = 8`,
  and 133-bit tightened theorem at `θ = 289 / 1024, L = 13, Dmax = 23` (`Hmax = 27`, `Kmax = 32`);
* `FriParams.compact400KBFast`: `(logBlowup 4, 62 queries, query proof of work 24)`, arity up
  to `8`, final polynomial of length `256`; 128-bit key check `Admissible.pinningOk` at `L = 7`,
  and 133-bit tightened theorem at `θ = 75 / 256, L = 9, Dmax = 23` (`Hmax = 27`, `Kmax = 32`);
* `FriParams.ultraCompact400KBZk` (`compact`): `(logBlowup 4, 55 queries, query proof of work 30)`,
  arity up to `8`, final polynomial of length `256`; 128-bit key check `Admissible.pinningOk` at
  `L = 10`, and 133-bit tightened theorem at `θ = 139 / 512, L = 18, Dmax = 21` (`Hmax = 25`,
  `Kmax ≤ 19`).

`Profile.verifyBytesPinned` rejects every hiding profile (`P.zk = true`), so a profile with the
FRI parameters of `ultraCompact400KBZk` is covered on the ordinary (non-hiding) proof shape only;
for a hiding profile the event is empty.

The key is generated in the experiment from its fixed traces `T` (`keyedAdversary`), the
statement is the caller's claims and messages with integer balance (`BatchStatementHolds`), and
the round error is charged to squeeze queries only (at most `5` per byte-level query).

## Main results

* `verifyBytesPinnedMulti_keyed_of_ideal`: the 128-bit byte-level bound for any variable-arity
  profile, from the ideal-model bound of the field-level verifier with variable arity.
* `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`,
  `verifyBytesPinned_soundness_ep1Fast_keyed_checked`,
  `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`,
  `verifyBytesPinned_soundness_ep1Compact_keyed_checked`: the 128-bit checked `EP1` instances,
  every hypothesis a runnable `Bool` check or the query bound of the model. With
  `N = pinnedBatchQueries q S`, `N_T = fixedRootQueries`, `SQ = S · shardQueriesPinnedSponge`,
  `c = S + 11`, `M₀ = (N_T + Q) + (N_T + N)`, the bound is
  `(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
  + c M₀ (c M₀ + 1) / 2 ^ 257`.
* `verifyBytesPinnedMulti_keyed_133_of_ideal`, `verifyBytesPinnedMulti_keyed_133_of_rows`, and
  `verifyBytesPinned_soundness_ep1{Balanced,Fast,Compact}_keyed_133[_bounded]`: the tightened
  133-bit keyed byte-level instances (raising the RBR term to `(5 M₀ + SQ) / 2 ^ 133`), working
  directly on decoded EP1 wire keys with `sys.maxLogDegree = 28`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Cryptix.CertiFRI.Fri (tensorNumChallenges)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for generated keys, variable arity,
from the ideal-model bound.** For a profile that folds with variable arity, a template key passing
the wire and key checks, and a system passing the admissibility checks at some list bound `L`:
the byte-level bound of `verifyBytesPinned_soundness_v6_569_keyed` holds whenever the
field-level variable-arity verifier for keys generated from `T` has, for every adversary with at
most `Q` queries of which at most `Qs` squeeze, the bound
`(Qs + SQ) · (3 / 4) / 2 ^ 128 + 3 (Q + SQ + N_T) ^ 2 / (2 |D|)` (`hideal`, needed only when the
FRI parameters of the key are those of the profile). -/
theorem verifyBytesPinnedMulti_keyed_of_ideal {P : Profile} {k₀ : Key}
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
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    pinnedFixedTranscriptSimulationSqM (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hadm hpinOk hmainOk le_rfl le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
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
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  let cont : Digest × A → OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E (fun a => BatchCoveredPinned (sys.withFixedCommit a.1) P.bounds.toBounds a.2 ∧
      E a)
    (fun G a h hE => by
      simp only [fixedCheckOf, Bool.and_eq_true] at h
      exact ⟨batchCoveredPinned_of_pinnedBatchCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hst, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hst, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

theorem multiArity_compact400KBBalanced {P : Profile}
    (hfri : P.fri = FriParams.compact400KBBalanced) : P.multiArity = true := by
  rw [Profile.multiArity, hfri]
  decide

theorem multiArity_compact400KBFast {P : Profile}
    (hfri : P.fri = FriParams.compact400KBFast) : P.multiArity = true := by
  rw [Profile.multiArity, hfri]
  decide

theorem multiArity_ultraCompact400KBZk {P : Profile}
    (hfri : P.fri = FriParams.ultraCompact400KBZk) : P.multiArity = true := by
  rw [Profile.multiArity, hfri]
  decide

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
at the `EP1` preset `FriParams.compact400KBBalanced`** (`logBlowup 4`, `58` queries, query proof
of work `28`, arity up to `8`, final polynomial of length `256`).

The key template `k₀` passes the executable wire check and the checks of a key with one
commitment root and describes a pinned system `sys` passing the checks of an admissible key at
`L = 8` and the integer balance check; `T` passes the shape check of fixed traces; the profile has
the statement checks on. For every byte-level adversary with at most `Q` queries on the bytes of
every key, outputting claims, messages and a proof: in the experiment that generates the key from
`T`, runs the adversary on its bytes and then the byte-level check, the probability that
`verifyBytesPinnedOf` accepts the generated key with the adversary's output, against an oracle
agreeing with the final log, while the decoded preamble does not satisfy `BatchStatementHolds`
for `T`, is at most
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyed_checked {P : Profile} {k₀ : Key}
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_keyed_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixed_compact400KBBalanced_checked_sq s₀ sys T P.bounds (hf.trans hfri) hadm
        hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
at the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`** (`logBlowup 4`, `55`
queries, query proof of work `30`, arity up to `8`, final polynomial of length `256`), with the
checks of an admissible key at `L = 10`; otherwise as
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`. `Profile.verifyBytesPinned` accepts
nothing for a hiding profile, so the statement is about the ordinary proof shape. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_keyed_checked {P : Profile} {k₀ : Key}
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_keyed_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixed_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds (hf.trans hfri) hadm
        hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
at the `EP1` `fast` preset `FriParams.compact400KBFast`** (`logBlowup 4`, `62` queries, query proof
of work `24`, arity up to `8`, final polynomial of length `256`), with the checks of an admissible
key at `L = 7`; otherwise as `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`. -/
theorem verifyBytesPinned_soundness_ep1Fast_keyed_checked {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 7 P.bounds sys = true)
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_keyed_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBFast hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixed_compact400KBFast_checked_sq s₀ sys T P.bounds (hf.trans hfri) hadm
        hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
at the `EP1` `compact` preset `FriParams.ultraCompact400KBZk`** (naming counterpart to
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked` and
`verifyBytesPinned_soundness_ep1Fast_keyed_checked`; delegates to
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`). -/
theorem verifyBytesPinned_soundness_ep1Compact_keyed_checked {P : Profile} {k₀ : Key}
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_soundness_ep1UltraZk_keyed_checked hw hck hks hT hfri hadm hpinOk hmainOk hkey
    hstmt s₀

/-! ## Tightened 133-Bit Keyed Byte-Level Soundness (Arbitrary `sys.maxLogDegree`) -/

/-- **Tightened `133`-bit random-oracle soundness of `Profile.verifyBytesPinned` for generated
keys, variable arity, from an ideal-model `133`-bit bound over batches with active header
`logDegrees ≤ Dmax`.** Raises the RBR term from `(5 M₀ + SQ) / 2 ^ 128` to
`(5 M₀ + SQ) / 2 ^ 133`, working directly on decoded EP1 keys (`sys.maxLogDegree = 28`). -/
theorem verifyBytesPinnedMulti_keyed_133_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {Dmax L : ℕ}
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
                (∀ hdr ∈ (attempt out.1).2.batch.preamble.headers,
                  ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) ∧
                Model.statementOk sys (Model.preambleClaims (attempt out.1).2.batch.preamble)
                  (attempt out.1).2.batch.preamble.messages = true ∧
                ¬ BatchStatementHolds starkModel sys T P.bounds (attempt out.1).2.batch.preamble)
          (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 133) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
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
              (∀ hdr ∈ (pinnedBatchOf (output out.1.2).2.2).batch.preamble.headers,
                ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) ∧
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    pinnedFixedTranscriptSimulationSqM (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hadm hpinOk hmainOk le_rfl le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
  let E : Digest × PinnedBatch → Prop := fun a =>
    (∀ hdr ∈ a.2.batch.preamble.headers,
      ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) ∧
    Model.statementOk sys (Model.preambleClaims a.2.batch.preamble) a.2.batch.preamble.messages =
      true ∧
    ¬ BatchStatementHolds starkModel sys T P.bounds a.2.batch.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        (∀ hdr ∈ (pinnedBatchOf (output out.1.2).2.2).batch.preamble.headers,
          ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) ∧
        ¬ BatchStatementHolds starkModel sys T P.bounds
          (pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hdegD, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hdegD, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [← hcl, ← hml, batchClaims_eq, statementOk_withFixedCommit] at h
      exact h
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false, add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  let cont : Digest × A → OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E (fun a => BatchCoveredPinned (sys.withFixedCommit a.1) P.bounds.toBounds a.2 ∧
      E a)
    (fun G a h hE => by
      simp only [fixedCheckOf, Bool.and_eq_true] at h
      exact ⟨batchCoveredPinned_of_pinnedBatchCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hdegD, hst, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hdegD, hst, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- Eliminates the explicit header `logDegrees ≤ Dmax` condition from a 133-bit keyed byte-level
soundness theorem whenever `P.bounds.rows ≤ 2 ^ Dmax`. -/
theorem verifyBytesPinnedMulti_keyed_133_of_rows {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {Dmax : ℕ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hrows : P.bounds.rows ≤ 2 ^ Dmax)
    (hbounded :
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
                (∀ hdr ∈ (pinnedBatchOf (output out.1.2).2.2).batch.preamble.headers,
                  ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) ∧
                ¬ BatchStatementHolds starkModel sys T P.bounds
                  (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
              (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
                3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                    ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                  1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                    (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) :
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
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hbound⟩ := hbounded
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  refine (prob_mono_of_outcome ?_).trans (hbound A adv Q hadv output)
  intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
  have hroot := root_of_keyedExperiment k₀ sys T hout G hG
  obtain ⟨hchk, -⟩ := fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys hroot hacc
  simp only [fixedCheckOf, Bool.and_eq_true] at hchk
  have hcov := batchCoveredPinned_of_pinnedBatchCheckOf hchk.2
  have hpreRows : Admissible.preambleRows (fun _ => 1) (sys.withFixedCommit out.1.1)
      (pinnedBatchOf (output out.1.2).2.2).batch.preamble ≤ 2 ^ Dmax :=
    hcov.rows.rows.trans hrows
  exact ⟨⟨G, hG, hacc⟩, activeLogDegrees_le_of_preambleRows hpreRows, hbad⟩

/-- **Tightened `133`-bit keyed byte-level soundness at `EP1` `balanced`
(`FriParams.compact400KBBalanced`, `θ = 289 / 1024`, `L = 13`) over batches with active header
`logDegrees ≤ 23`**, working directly on decoded EP1 keys (`sys.maxLogDegree = 28`). -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds * lenBound sys P.bounds.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * P.bounds.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest) :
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
              (∀ hdr ∈ (pinnedBatchOf (output out.1.2).2.2).batch.preamble.headers,
                ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 23) ∧
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hpinOk := pinningOk_of_133 13 P.bounds sys hC hZ hβ hγ
    (by rw [show Nat.choose 13 2 = 78 by decide]; exact hpin) hNp
  obtain ⟨-, -, -, -, -, hN, -⟩ := Admissible.pinningOk_sound hpinOk
  exact verifyBytesPinnedMulti_keyed_133_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixed_ep1Balanced_289_133_sq s₀ sys T P.bounds (hf.trans hfri) hadm hmainOk
        hkey hT hpreH hC hZ hβ hγ hpin hN hNp le_rfl (by rw [hf.trans hfri]; decide) (by norm_num)
        hadv hadvS attempt

/-- **Tightened `133`-bit keyed byte-level soundness at `EP1` `balanced`
(`FriParams.compact400KBBalanced`, `θ = 289 / 1024`, `L = 13`, `P.bounds.rows ≤ 2 ^ 23`)**,
working directly on decoded EP1 keys (`sys.maxLogDegree = 28`). -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyed_133 {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (hrows : P.bounds.rows ≤ 2 ^ 23)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds * lenBound sys P.bounds.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * P.bounds.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest) :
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
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_keyed_133_of_rows (Key.wireOk_spec hw) hck hks hrows
    (verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded hw hck hks hT hfri hadm hmainOk
      hkey hstmt hpreH hC hZ hβ hγ hpin hNp s₀)

/-- **Tightened `133`-bit keyed byte-level soundness at `EP1` `fast`
(`FriParams.compact400KBFast`, `θ = 75 / 256`, `L = 9`) over batches with active header
`logDegrees ≤ 23`**, working directly on decoded EP1 keys (`sys.maxLogDegree = 28`). -/
theorem verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds * lenBound sys P.bounds.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * P.bounds.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest) :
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
              (∀ hdr ∈ (pinnedBatchOf (output out.1.2).2.2).batch.preamble.headers,
                ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 23) ∧
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hpinOk := pinningOk_of_133 9 P.bounds sys hC hZ hβ hγ
    (by rw [show Nat.choose 9 2 = 36 by decide]; exact hpin) hNp
  obtain ⟨-, -, -, -, -, hN, -⟩ := Admissible.pinningOk_sound hpinOk
  exact verifyBytesPinnedMulti_keyed_133_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBFast hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixed_ep1Fast_75_133_sq s₀ sys T P.bounds (hf.trans hfri) hadm hmainOk
        hkey hT hpreH hC hZ hβ hγ hpin hN hNp le_rfl (by rw [hf.trans hfri]; decide) (by norm_num)
        hadv hadvS attempt

/-- **Tightened `133`-bit keyed byte-level soundness at `EP1` `fast`
(`FriParams.compact400KBFast`, `θ = 75 / 256`, `L = 9`, `P.bounds.rows ≤ 2 ^ 23`)**,
working directly on decoded EP1 keys (`sys.maxLogDegree = 28`). -/
theorem verifyBytesPinned_soundness_ep1Fast_keyed_133 {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (hrows : P.bounds.rows ≤ 2 ^ 23)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds * lenBound sys P.bounds.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * P.bounds.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest) :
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
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_keyed_133_of_rows (Key.wireOk_spec hw) hck hks hrows
    (verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded hw hck hks hT hfri hadm hmainOk
      hkey hstmt hpreH hC hZ hβ hγ hpin hNp s₀)

/-- **Tightened `133`-bit keyed byte-level soundness at `EP1` `compact`
(`FriParams.ultraCompact400KBZk`, `θ = 139 / 512`, `L = 18`) over batches with active header
`logDegrees ≤ 21` (`Hmax = 25`, `kCol + kOpen ≤ 19`)**, working directly on decoded EP1 keys
(`sys.maxLogDegree = 28`). -/
theorem verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 21)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 19)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds * lenBound sys P.bounds.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * P.bounds.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest) :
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
              (∀ hdr ∈ (pinnedBatchOf (output out.1.2).2.2).batch.preamble.headers,
                ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 21) ∧
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hpinOk := pinningOk_of_133 18 P.bounds sys hC hZ hβ hγ
    (by rw [show Nat.choose 18 2 = 153 by decide]; exact hpin) hNp
  obtain ⟨-, -, -, -, -, hN, -⟩ := Admissible.pinningOk_sound hpinOk
  exact verifyBytesPinnedMulti_keyed_133_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixed_ep1Compact_139_133_sq s₀ sys T P.bounds (hf.trans hfri) hadm hmainOk
        hkey hT hpreH hk hC hZ hβ hγ hpin hN hNp le_rfl (by rw [hf.trans hfri]; decide)
        (by norm_num) hadv hadvS attempt

/-- **Tightened `133`-bit keyed byte-level soundness at `EP1` `compact`
(`FriParams.ultraCompact400KBZk`, `θ = 139 / 512`, `L = 18`, `P.bounds.rows ≤ 2 ^ 21`,
`kCol + kOpen ≤ 19`)**, working directly on decoded EP1 keys (`sys.maxLogDegree = 28`). -/
theorem verifyBytesPinned_soundness_ep1Compact_keyed_133 {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (hrows : P.bounds.rows ≤ 2 ^ 21)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 21)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 19)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds * lenBound sys P.bounds.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * P.bounds.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest) :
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
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_keyed_133_of_rows (Key.wireOk_spec hw) hck hks hrows
    (verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded hw hck hks hT hfri hadm hmainOk
      hkey hstmt hpreH hk hC hZ hβ hγ hpin hNp s₀)

end Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed

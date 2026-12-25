import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixed
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-!
# Random-oracle soundness of the pinned byte-level verifier for generated keys

In the random-oracle model a verifying key fixed in advance commits to fixed traces by a digest
that no oracle answer opens, except with negligible probability; a soundness theorem for a fixed
key says nothing about the fixed columns of real keys. Here the key is generated inside the
experiment from explicit fixed traces `T`: its commitment is the Merkle root of the low-degree
extensions of `T`, computed by byte-level queries (`keygenRoot`), and the adversary is given the
bytes of the key `keyWith k₀ d` built from a template `k₀`.

## The experiment

`byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt`: key generation, then the adversary
on the bytes of the generated key, then the computation `verifyM` of the byte-level check
`fixedCheckOf` (the root check and the pinned check) on the attempt `(d, pinnedBatchOf proof)`.
Key generation and the adversary form one byte-level adversary with `fixedRootQueries + Q`
queries; the check makes at most `fixedRootQueries + pinnedBatchQueries q S`.

## Main result

`verifyBytesPinned_soundness_v6_569_keyed`: the probability that `Profile.verifyBytesPinnedOf`
accepts, against an oracle agreeing with the final log, the bytes of the generated key with the
adversary's claims, messages and proof while the decoded preamble does not satisfy
`BatchStatementHolds` (its fixed columns the interpolants of `T`), is at most
`(5 M₀ + S · shardQ) / 2 ^ 128 + 3 (c M₀ + S · shardQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`, with `N_T = fixedRootQueries`,
`N = pinnedBatchQueries q S`, `M₀ = (N_T + Q) + (N_T + N)` and `c = S + 11`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed

/-! ## Keys built from a template -/

/-- The checks of a key do not read the value of its single commitment root. -/
theorem keyWith_check (k₀ : Key) (d d' : Digest) :
    (keyWith k₀ d).check = (keyWith k₀ d').check := rfl

theorem keyWith_wireOk {k₀ : Key} (hw : k₀.WireOk) (d : Digest) : (keyWith k₀ d).WireOk :=
  ⟨hw.params, hw.circuits_size, hw.circuits,
    fun cap h => by rw [← Option.some.inj h]; simp, hw.indices_size, hw.indices⟩

/-- **Every key built from a template that fits the wire format and passes the checks of a key
with one commitment root reads back.** -/
theorem decodeKey_keyWith {k₀ : Key} (hw : k₀.WireOk) (hc : (keyWith k₀ default).check = true)
    (d : Digest) : decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d) :=
  decodeKey_encodeKey _ (keyWith_wireOk hw d) (by rw [keyWith_check k₀ d default]; exact hc)

/-- The pinned system of the template with the commitment `d` is `sys.withFixedCommit d`. -/
theorem keyWith_toPinnedSystem {k₀ : Key} {sys : System Goldilocks Digest}
    (hs : (keyWith k₀ default).toPinnedSystem = some sys) (d : Digest) :
    (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d) := by
  unfold Key.toPinnedSystem Key.buildSystem at hs ⊢
  by_cases h₁ : k₀.params.stage1Pinning = true <;> by_cases h₂ : (k₀.params.capHeight != 0) = true
  all_goals simp only [keyWith, h₁, h₂, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at hs ⊢
  cases hs
  rfl

theorem batchClaims_eq (b : Batch) : batchClaims b = Model.preambleClaims b.preamble := by
  unfold batchClaims Model.preambleClaims
  rw [Array.flatMap]
  apply Array.toList_inj.mp
  rw [← Array.foldl_toList]
  simp
  rfl

theorem statementOk_withFixedCommit (sys : System Goldilocks Digest) (d : Digest)
    (claims : Array (Array Goldilocks)) (messages : Array (BatchMessage Goldilocks)) :
    Model.statementOk (sys.withFixedCommit d) claims messages =
      Model.statementOk sys claims messages := rfl

theorem bind_batchExperimentPinnedFixed {fslots slots : ℕ} (s₀ : Digest)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : Bounds) {A : Type}
    (adv : OracleComp (IdealAns fslots slots 64) A) (attempt : A → Digest × PinnedBatch) :
    adv.bind (fun a => batchExperimentPinnedFixed s₀ starkModel sys T B false (.pure a)
      attempt) = batchExperimentPinnedFixed s₀ starkModel sys T B false adv attempt := rfl

/-! ## Soundness -/

/-- `verifyBytesPinned_soundness_v6_569_keyed`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_keyedWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key}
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
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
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
    pinnedFixedTranscriptSimulationSqWith (qlog := qlog) (fslots := 32)
    (slots := sys.fri.numQueries + 1) P k₀ sys T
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
        P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ BatchStatementHolds starkModel sys T P.bounds
          (pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedCheckOf_of_verifyBytesPinnedOfWith (qlog := qlog) P k₀ sys T hdec hsys hroot hacc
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
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  let cont : Digest × A → OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attempt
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
      simp only [fixedCheckOfWith, Bool.and_eq_true] at h
      exact ⟨(batchCoveredPinned_of_pinnedBatchCheckOfWith (qlog := qlog)) h.2, hE⟩) cont hcont
  have hideal := soundness_pinnedFixed_v6_569_checked_sqWith (qlog := qlog) s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hpinOk hmainOk hkey hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num)
    (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt :=
    bind_batchExperimentPinnedFixed s₀ sys T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hst, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hst, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed
traces**, for binary profiles at `(logBlowup 2, ≥ 128 queries, query proof of work 20)` with at
most 64 bits of commit-phase proof of work and the statement checks on.

The key template `k₀` fits the wire format, passes the checks of a key with one commitment root,
and describes a pinned system `sys` passing the checks of an admissible key and the integer
balance check; `T` passes the shape check of fixed traces. For every byte-level adversary that
makes at most `Q` queries on the bytes of every key, outputting claims, messages and a proof: in
the experiment that generates the key from `T` by oracle queries, runs the adversary on its bytes
and then the byte-level check, the probability that `verifyBytesPinnedOf` accepts the generated
key with the adversary's output, against an oracle agreeing with the final log, while the decoded
preamble does not satisfy `BatchStatementHolds` for `T`, is at most
`(5 M₀ + S · shardQ) / 2 ^ 128 + 3 (c M₀ + S · shardQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`,
`N = pinnedBatchQueries q S`, `M₀ = (N_T + Q) + (N_T + N)`, `c = S + 11`.

The key condition: the key is generated inside the experiment from `T`, and the theorem applies
to an imported key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`, which a
consumer establishes by running `FixedKeygen.fixedRoot sys T` and comparing it with the
commitment of the key (`FixedKeygenEq.fixedRoot_eq`,
`FixedKeygenEq.keyedExperiment_root_eq_fixedRoot`,
`VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base`). -/
theorem verifyBytesPinned_soundness_v6_569_keyed {P : Profile} {k₀ : Key}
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
  verifyBytesPinned_soundness_v6_569_keyedWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck)
    (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hcpow := hcpow)
    (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk) (hkey := hkey) (hstmt := hstmt)
    (s₀ := s₀) ..

end Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed

import CryptixProofs.CertiFRI.P3.GoldilocksExt3OneShardFieldBase
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedNoFixed
import CryptixProofs.CertiFRI.P3.FixedKeygenEq

/-!
# One-shard byte-level soundness with base-field traces, binary arity

The theorems of `P3/VerifyBytesUnpinnedKeyed.lean`, `P3/VerifyBytesUnpinnedKeyedField.lean` and
`P3/VerifyBytesUnpinnedNoFixed.lean` conclude with statements of one shard whose tuples are
polynomials over `Fp3Model`. The theorems of this file have the same hypotheses and bounds (plus
`Admissible.constraintsPlainOk` for the plain forms, and the integer-balance check of one shard
`oneShardBalanceKeyOk` with the statement checks of the profile for the integer forms), on the
event that an accepted batch fails the same statement with base-field tuples
(`Exec/Stark/OneShardStatementBase.lean`): every coordinate of every tuple has Goldilocks
coefficients, and in the plain forms the fixed and main traces are tables
`row → column → Goldilocks` on which every zero of every circuit vanishes in
`GoldilocksField = ZMod p`, the constants read through `Goldilocks.toZMod`.

## The bound

With `N_T = fixedRootQueries` (`0` without fixed traces), `N = byteBatchQueries q 1`,
`M₀ = (N_T + Q) + (N_T + N)`, `SQ = shardQueriesPrunedSponge` and `c = 12`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

## Main results

* `verifyBytesUnpinned_keyed_of_ideal`: for a generated key, the byte-level bound of the event that
  an accepted batch fails a statement `Good`, from an ideal-model bound of the binary verifier for
  `Good`.
* `oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf`,
  `oneShardStatementHoldsPlainBase_of_verifyBytesOf`: on an accepted batch for a generated key,
  `OneShardStatementHoldsFieldBase` gives the plain statements with base-field tables.
* `verifyBytes_oneShard_soundness_v6_569_keyed_field_base`, `_keyed_plain_field_base`,
  `_keyed_plain_base`: keys generated from fixed traces `T`.
* `oneShardStatementHoldsFieldBase_of_not_violates`,
  `violates_of_not_oneShardStatementHoldsFieldBase`: outside the one-shard violation event, a key
  without fixed traces has the base-field statement.
* `verifyBytes_oneShard_soundness_v6_569_noFixed_field_base`, `_noFixed_plain_field_base`,
  `_noFixed_plain_base`: keys without fixed traces.
* `verifyBytes_oneShard_soundness_v6_569_imported_plain_base`: for key bytes produced elsewhere,
  committing to the keyed BLAKE3 root of `T`, the keyed theorem from runnable checks.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedNoFixed UnpinnedWalk

/-! ## What acceptance gives -/

/-- **Every trace height of a preamble within the bounds of the system of a key exists in
Goldilocks**: the system of a key has `maxLogDegree = unpinnedMaxLogLdeHeight - logBlowup`. -/
theorem twoAdic_of_toSystem_preOk {k : Key} {sys : System Goldilocks Digest} {B : Bounds}
    {pre : BatchPreamble Goldilocks Digest} (hks : k.toSystem = some sys)
    (hpre : PreOk sys B pre) :
    ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
  intro q hq
  obtain ⟨hh, -⟩ := header_mem_of_mem_shardPairs hq
  refine ((hpre.header _ hh).logDegree_le _).trans ?_
  rw [Key.toSystem_maxLogDegree hks]
  exact (Nat.sub_le _ _).trans (by decide)

/-- `single_of_verifyBytesOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem single_of_verifyBytesOfWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) {G : DomainSep.KeyedInput → Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOfWith (qlog := qlog) G vkBytes claimsBytes messagesBytes proofBytes = true) :
    sys.fri = P.fri ∧ ∃ hdr proof, (batchOf proofBytes).preamble.headers = #[hdr] ∧
      (batchOf proofBytes).proofs[0]? = some proof ∧
      PreOk sys P.bounds.toBounds (batchOf proofBytes).preamble := by
  obtain ⟨-, key', sys', -, -, b, hk', hs', hf, -, -, hb, -, hchk, -⟩ :=
    (Profile.verifyBytesOf_batchCheckWith (qlog := qlog)) hacc
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  rw [hbo]
  exact ⟨hf, (single_of_batchCheckOfWith (qlog := qlog)) hshards1 hma hchk⟩

/-- **An accepted batch of a binary one-shard profile for a key `key` with system `sys`** has a
preamble with a single header, within the bounds. -/
theorem single_of_verifyBytesOf {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) {G : DomainSep.KeyedInput → Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes = true) :
    sys.fri = P.fri ∧ ∃ hdr proof, (batchOf proofBytes).preamble.headers = #[hdr] ∧
      (batchOf proofBytes).proofs[0]? = some proof ∧
      PreOk sys P.bounds.toBounds (batchOf proofBytes).preamble :=
  single_of_verifyBytesOfWith (qlog := Stark.quotientLog) (hshards1 := hshards1) (hma := hma) (hk := hk) (hs := hs) (hacc := hacc)

/-- **An accepted batch for a key `key` with system `sys`, with the statement checks of the profile
on, has claims and messages that pass `statementOk`.** -/
theorem statementOk_of_verifyBytesOf {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hstmt : P.statementChecks = true)
    {G : DomainSep.KeyedInput → Digest} {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes = true) :
    Model.statementOk sys (Model.preambleClaims (batchOf proofBytes).preamble)
      (batchOf proofBytes).preamble.messages = true := by
  obtain ⟨-, key', sys', expected, msgs, b, hk', hs', -, -, -, hb, -, -, hcl, hml, hadmit⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  rw [hbo]
  have h := Profile.statementAdmitted_spec hadmit hstmt
  rw [← hcl, ← hml, batchClaims_eq] at h
  exact h

/-! ## The plain statements from the field statement, on an accepted batch -/

/-- `oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = false)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hT : fixedTraceOk sys T = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys T P.bounds (batchOf proofBytes).preamble) :
    OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (batchOf proofBytes).preamble := by
  obtain ⟨-, -, -, -, -, hpre⟩ := (single_of_verifyBytesOfWith (qlog := qlog)) hshards1 hma (hdec d) (hsys d) hacc
  exact BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl) h hplainC hT
    ((heights_of_verifyBytesOfWith (qlog := qlog)) hma hdec hsys hacc) (twoAdic_of_toSystem_preOk (hsys d) hpre)

/-- **On an accepted batch for a generated key, the base-field statement gives the plain
base-field statement**: for a key whose constraints pass `Admissible.constraintsPlainOk`, an
accepted batch whose preamble satisfies `OneShardStatementHoldsFieldBase` satisfies
`OneShardStatementHoldsFieldPlainBase` (base-field tables, constraints on every row in
`ZMod p`). The heights of the fixed traces and the two-adic heights are read off the
verifier. -/
theorem oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = false)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hT : fixedTraceOk sys T = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys T P.bounds (batchOf proofBytes).preamble) :
    OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (batchOf proofBytes).preamble :=
  oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfWith (qlog := Stark.quotientLog) (hshards1 := hshards1) (hma := hma) (hdec := hdec) (hsys := hsys) (hT := hT) (hplainC := hplainC) (hacc := hacc) (h := h)

/-- **On an accepted batch for a generated key, with the integer-balance check of one shard and
the statement checks of the profile, the base-field statement gives the plain base-field
statement with integer balance** (`OneShardStatementHoldsPlainBase`). -/
theorem oneShardStatementHoldsPlainBase_of_verifyBytesOf {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = false)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hT : fixedTraceOk sys T = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys T P.bounds (batchOf proofBytes).preamble) :
    OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (batchOf proofBytes).preamble := by
  have := fp3Model_charP
  obtain ⟨-, -, -, -, -, hpre⟩ := single_of_verifyBytesOf hshards1 hma (hdec d) (hsys d) hacc
  have hst := statementOk_of_verifyBytesOf (hdec d) (hsys d) hstmt hacc
  rw [statementOk_withFixedCommit] at hst
  exact BatchStatementHoldsBase.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl)
    (BatchStatementHoldsFieldBase.toInt h hkey hst) hplainC hT
    (heights_of_verifyBytesOf hma hdec hsys hacc) (twoAdic_of_toSystem_preOk (hsys d) hpre)

/-! ## Generated keys -/

/-- `verifyBytesUnpinned_keyed_of_ideal`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesUnpinned_keyed_of_idealWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (Good : BatchPreamble Goldilocks Digest → Prop)
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hma : P.multiArity = false)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (_ : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × Batch,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                tensorFixedAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
                BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                ¬ Good (attempt out.1).2.preamble)
          (batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ Good (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedBatchTranscriptSimulationSqWith (qlog := qlog) (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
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
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  let cont : Digest × A → OracleComp (IdealAns (max 32 (fslotsBound sys 3))
      (sys.fri.numQueries + 1) 64) ((Digest × A) × Bool) := fun a =>
    batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E (fun a => BatchCoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedBatchCheckOfWith, Bool.and_eq_true] at h
      exact ⟨(Profile.batchCovered_of_batchCheckOfWith (qlog := qlog)) h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt :=
    bind_batchExperimentTensorFixed s₀ sys T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
    exact ⟨f, hfl, hacc, hcov, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **One-shard byte-level soundness of the binary verifier for generated keys, from the
ideal-model bound**, for any statement `Good` of the preamble: the bound of the event that
`verifyBytesOf` accepts the generated key with the adversary's output while the decoded preamble
fails `Good`, from the bound `hideal` of the event that the ideal one-shard verifier for the key
generated from `T` accepts an attempt within the bounds failing `Good`. -/
theorem verifyBytesUnpinned_keyed_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (Good : BatchPreamble Goldilocks Digest → Prop)
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hma : P.multiArity = false)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (_ : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × Batch,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                tensorFixedAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
                BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                ¬ Good (attempt out.1).2.preamble)
          (batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ Good (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinned_keyed_of_idealWith (qlog := Stark.quotientLog) (Good := Good) (hw := hw) (hck := hck) (hks := hks) (hma := hma) (hnum := hnum) (s₀ := s₀) (hideal := hideal)

/-- `verifyBytes_oneShard_soundness_v6_569_keyed_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytes_oneShard_soundness_v6_569_keyed_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  (verifyBytesUnpinned_keyed_of_idealWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre)
    (Key.wireOk_spec hw) hck hks hma hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_tensorFixedFieldBase_v6_569_checked_sqWith (qlog := qlog)) s₀ sys T P.bounds
        (by rw [hf]; exact hbl) (by rw [hf]; exact hqn) (by rw [hf]; exact hqpow) hadm hnum hT
        hshards1 (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide) (le_max_right _ _)
        le_rfl (by rw [hf]; exact hcpow) (by rw [hf, hqpow]; norm_num) (by norm_num) hadv hadvS
        attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with lookup balance in the field and base-field tuples.** The hypotheses and the bound of
`verifyBytes_oneShard_soundness_v6_569_keyed_field`: binary profiles of one shard at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)` with at most 64 bits of commit-phase proof
of work; the template key `k₀` fits the wire format, passes the checks of a key with one
commitment root and describes a system `sys` without stage-1 pinning passing `System.admissible`
and the numeric check at `L = 5`; `T` passes the shape check of fixed traces. No integer-balance
check of the key and no statement check of the profile. The event is that `verifyBytesOf` accepts
the generated key with the adversary's output, against an oracle agreeing with the final log,
while the decoded preamble does not satisfy `OneShardStatementHoldsFieldBase` for `T`: every
coordinate (fixed, main and stage-2) of every tuple of the field statement of one shard has
Goldilocks coefficients. The bound, with `N_T = fixedRootQueries`, `N = byteBatchQueries q 1`,
`M₀ = (N_T + Q) + (N_T + N)`, `SQ = shardQueriesPrunedSponge`, `c = 12`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`. -/
theorem verifyBytes_oneShard_soundness_v6_569_keyed_field_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytes_oneShard_soundness_v6_569_keyed_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hnum := hnum) (s₀ := s₀)

/-- `verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := (verifyBytes_oneShard_soundness_v6_569_keyed_field_baseWith (qlog := qlog)) hw hck
    hks hT hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfWith (qlog := qlog)) hshards1 hma hdec hsys hT hplainC
        hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and lookup balance in
the field**, for a template key whose constraints pass `Admissible.constraintsPlainOk`: the
hypotheses and the bound of `verifyBytes_oneShard_soundness_v6_569_keyed_plain_field`, on the
event that an accepted batch fails `OneShardStatementHoldsFieldPlainBase` for `T`. Outside that
event there are, for every active circuit, a table `row → column → Goldilocks` of its fixed and
main columns, equal to `T` on the fixed columns, on every row of which every zero of the circuit
vanishes in `ZMod p`, and stage-1 tuples of Goldilocks coefficients taking the values of the
tables on the rows, whose lookup messages are balanced in the field. Same bound as
`verifyBytes_oneShard_soundness_v6_569_keyed_field_base`. -/
theorem verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hnum := hnum) (hplainC := hplainC) (s₀ := s₀)

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and integer lookup
balance**, for a template key whose constraints pass `Admissible.constraintsPlainOk`: the
hypotheses and the bound of `verifyBytes_oneShard_soundness_v6_569_keyed_plain` (with the
integer-balance check of one shard `oneShardBalanceKeyOk` and the statement checks of the
profile), on the event that an accepted batch fails `OneShardStatementHoldsPlainBase` for `T`:
the tables of `verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_base`, whose lookup
messages are balanced message by message over the integers. Same bound as
`verifyBytes_oneShard_soundness_v6_569_keyed_field_base`. -/
theorem verifyBytes_oneShard_soundness_v6_569_keyed_plain_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_v6_569_keyed_field_base hw hck
    hks hT hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyBytesOf hshards1 hma hdec hsys hT hkey hstmt
        hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-! ## Keys without fixed traces -/

/-- **Outside the one-shard violation event, the base-field statement holds**, for a system
without preprocessed indices: a tuple of the Johnson ball of the shard, under the base-field rows
of the log, satisfying the constraints and balance in the field gives
`OneShardStatementHoldsFieldBase` for the empty fixed traces, when the top height exists in the
field and `1 < θ · 2 ^ lb`. -/
theorem oneShardStatementHoldsFieldBase_of_not_violates {B : BatchBounds}
    {sys : System Goldilocks Digest}
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    {θ : ℝ} (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) {b : Batch}
    {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hpre : PreOk sys B.toBounds b.preamble) (hhdr : b.preamble.headers = #[hdr])
    (hp : b.proofs[0]? = some proof)
    {s₀ : Digest} {fslots slots width : ℕ}
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)}
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x}
    (h : ¬ BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f b) :
    OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) B b.preamble := by
  have hh0 : b.preamble.headers[0]? = some hdr := by rw [hhdr]; rfl
  refine Classical.byContradiction fun hnot => h ⟨hdr, proof, hh0, hp, fun hS => hnot ?_⟩
  exact oneShardStatementHoldsFieldBase_of_shardSound hheightOk htwo hθ hpre hhdr hS
    fun _ _ i hfix => by
      rw [preprocessedIndices_getD_eq_none hnf] at hfix
      exact absurd hfix (by simp)

/-- **On an accepted batch for a key without fixed traces, failing the base-field statement is
the one-shard violation event**, for every ideal log and oracle: the batch is accepted by a binary
one-shard profile for the key `k` of system `sys` without preprocessed indices, passing
`System.admissible`; `θ · 2 ^ lb > 1` and `lb ≤ unpinnedMaxLogLdeHeight` for the blowup `lb` of
the profile. -/
theorem violates_of_not_oneShardStatementHoldsFieldBase {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} (hdec : decodeKey (encodeKey k) = some k)
    (hks : k.toSystem = some sys) (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = false)
    (hadm : sys.admissible = true) {θ : ℝ} (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hlbU : P.fri.logBlowup ≤ unpinnedMaxLogLdeHeight)
    {G : DomainSep.KeyedInput → Digest} {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOf G (encodeKey k) claimsBytes messagesBytes proofBytes = true)
    (hbad : ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
      (batchOf proofBytes).preamble)
    {s₀ : Digest} {fslots slots width : ℕ}
    (l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width))
    (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x) :
    BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f (batchOf proofBytes) := by
  obtain ⟨hf, hdr, proof, hhdr, hp, hpre⟩ := single_of_verifyBytesOf hshards1 hma hdec hks hacc
  obtain ⟨-, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hU : unpinnedMaxLogLdeHeight ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by decide
  have htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    rw [Key.toSystem_maxLogDegree hks, hf]
    omega
  exact Classical.byContradiction fun hn => hbad
    (oneShardStatementHoldsFieldBase_of_not_violates hnf hheightOk htwo (by rw [hf]; exact hθ)
      hpre hhdr hp hn)

/-- **On an accepted batch for a key without fixed traces, the base-field statement gives the
plain base-field statement** with lookup balance in the field, for a key whose constraints pass
`Admissible.constraintsPlainOk`. -/
theorem oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf_key {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} (hw : k.wireOk = true)
    (hdec : decodeKey (encodeKey k) = some k) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = false)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOf G (encodeKey k) claimsBytes messagesBytes proofBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
      (batchOf proofBytes).preamble) :
    OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
      P.bounds (batchOf proofBytes).preamble := by
  obtain ⟨-, -, -, -, -, hpre⟩ := single_of_verifyBytesOf hshards1 hma hdec hks hacc
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  simp only [Profile.batchCheckOf, hma, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    verifyBatchOf] at hchk
  exact BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl) h hplainC
    (fixedTraceOk_emptyTrace_of_toSystem hw hks hnf)
    (by rw [hbo]; exact heights_of_verifyBatchTensor hchk.2)
    (twoAdic_of_toSystem_preOk hks hpre)

/-- **On an accepted batch for a key without fixed traces, with the integer-balance check of one
shard and the statement checks of the profile, the base-field statement gives the plain
base-field statement with integer balance.** -/
theorem oneShardStatementHoldsPlainBase_of_verifyBytesOf_key {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} (hw : k.wireOk = true)
    (hdec : decodeKey (encodeKey k) = some k) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = false)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOf G (encodeKey k) claimsBytes messagesBytes proofBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
      (batchOf proofBytes).preamble) :
    OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
      P.bounds (batchOf proofBytes).preamble := by
  have := fp3Model_charP
  obtain ⟨-, -, -, -, -, hpre⟩ := single_of_verifyBytesOf hshards1 hma hdec hks hacc
  have hst := statementOk_of_verifyBytesOf hdec hks hstmt hacc
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  simp only [Profile.batchCheckOf, hma, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    verifyBatchOf] at hchk
  exact BatchStatementHoldsBase.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl)
    (BatchStatementHoldsFieldBase.toInt h hkey hst) hplainC
    (fixedTraceOk_emptyTrace_of_toSystem hw hks hnf)
    (by rw [hbo]; exact heights_of_verifyBatchTensor hchk.2)
    (twoAdic_of_toSystem_preOk hks hpre)

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field and base-field tuples.** The hypotheses and the bound of
`verifyBytes_oneShard_soundness_v6_569_noFixed_field`: the key `k`, given to the adversary, fits
the wire format, passes the checks of a key, and describes a system `sys` without preprocessed
indices passing `System.admissible` and the numeric check at `L = 5`; binary profiles of one
shard at `(logBlowup 2, ≥ 128 queries, query proof of work 20)` with at most 64 bits of
commit-phase proof of work. The event is that `verifyBytesOf` accepts `k` with the adversary's
output while the decoded preamble does not satisfy `OneShardStatementHoldsFieldBase` for the empty
fixed traces. The bound, with `N = byteBatchQueries q 1`, `SQ = shardQueriesPrunedSponge`,
`c = 12`: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`. -/
theorem verifyBytes_oneShard_soundness_v6_569_noFixed_field_base {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytes_oneShard_soundness_v6_569_sq (P := P) hdec hks hma
    hbl hqn hqpow hcpow hadm hnum hshards1 s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  refine (prob_mono_of_outcome fun out l _ hE => ?_).trans
    ((hbound A (adv (encodeKey k)) Q (hadv _) output).trans (le_of_eq (add_assoc _ _ _).symm))
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  exact ⟨⟨G, hG, hacc⟩, violates_of_not_oneShardStatementHoldsFieldBase hdec hks hnf hshards1 hma
    hadm (by rw [hbl]; norm_num) (by rw [hbl]; decide) hacc hbad⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row of base-field tables and lookup balance in the
field**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the hypotheses and the
bound of `verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field`, on the event that an
accepted batch fails `OneShardStatementHoldsFieldPlainBase` for the empty fixed traces. Same bound
as `verifyBytes_oneShard_soundness_v6_569_noFixed_field_base`. -/
theorem verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_base {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_v6_569_noFixed_field_base hw
    hck hks hnf hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf_key hw hdec hks hnf hshards1 hma
        hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row of base-field tables and integer lookup balance**,
for a key whose constraints pass `Admissible.constraintsPlainOk`: the hypotheses and the bound of
`verifyBytes_oneShard_soundness_v6_569_noFixed_plain` (with the integer-balance check of one shard
and the statement checks of the profile), on the event that an accepted batch fails
`OneShardStatementHoldsPlainBase` for the empty fixed traces. Same bound as
`verifyBytes_oneShard_soundness_v6_569_noFixed_field_base`. -/
theorem verifyBytes_oneShard_soundness_v6_569_noFixed_plain_base {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_v6_569_noFixed_field_base hw
    hck hks hnf hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyBytesOf_key hw hdec hks hnf hshards1 hma hkey
        hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-! ## Imported keys -/

/-- `verifyBytesOf_congr_key`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesOf_congr_keyWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {a b : ByteArray} (h : decodeKey a = decodeKey b)
    (claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesOfWith (qlog := qlog) G a claimsBytes messagesBytes proofBytes =
      P.verifyBytesOfWith (qlog := qlog) G b claimsBytes messagesBytes proofBytes := by
  unfold Profile.verifyBytesOfWith
  rw [h]

/-- The byte-level verifier reads the key bytes only through `decodeKey`. -/
theorem verifyBytesOf_congr_key {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {a b : ByteArray} (h : decodeKey a = decodeKey b)
    (claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesOf G a claimsBytes messagesBytes proofBytes =
      P.verifyBytesOf G b claimsBytes messagesBytes proofBytes :=
  verifyBytesOf_congr_keyWith (qlog := Stark.quotientLog) (h := h) (claimsBytes := claimsBytes) (messagesBytes := messagesBytes) (proofBytes := proofBytes)

/-- A key whose commitment is the single root `d` is `keyWith k d`. -/
theorem keyWith_eq_self {k : Key} {d : Digest} (hc : k.preprocessedCommit = some #[d]) :
    keyWith k d = k := by
  cases k
  simp_all [keyWith]

/-- A key with the single root `d` and system `sys`: the key with any root `d'` has the system
`sys.withFixedCommit d'`. -/
theorem toSystem_keyWith {k : Key} {sys : System Goldilocks Digest} {d : Digest}
    (hks : k.toSystem = some sys) (hc : k.preprocessedCommit = some #[d]) (d' : Digest) :
    (keyWith k d').toSystem = some (sys.withFixedCommit d') := by
  unfold Key.toSystem Key.buildSystem at hks ⊢
  by_cases h₁ : k.params.stage1Pinning = true <;> by_cases h₂ : (k.params.capHeight != 0) = true
  all_goals simp only [keyWith, h₁, h₂, hc, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at hks ⊢
  cases hks
  rfl

/-- **One-shard soundness for an imported key, from runnable checks, with base-field tables.**

Let `vkBytes` decode to a key `k` that fits the wire format, passes its checks and describes the
system `sys` without stage-1 pinning, let the fixed traces `T` pass the shape check, and let the
commitment of `k` be the single root `FixedKeygen.fixedRoot sys T`, the keyed BLAKE3 root of the
low-degree extensions of `T`. Let `sys` and the profile pass the checks of
`verifyBytes_oneShard_soundness_v6_569_keyed_plain_base`. Then:

1. `k` is the key that key generation from `T` produces against keyed BLAKE3, and
   `keyWith k (FixedKeygen.fixedRoot sys T) = k`;
2. on every run of the experiment `byteExperiment _ (keyedAdversary k sys T adv) _` whose final
   log agrees with keyed BLAKE3, the generated key is `k`;
3. the byte-level verifier reads `vkBytes` as the bytes of `k`;
4. in the experiment that generates the key from `T` and gives its bytes to an adversary with at
   most `Q` queries, the probability that the verifier accepts the generated key with the
   adversary's claims, messages and proof while the decoded preamble fails
   `OneShardStatementHoldsPlainBase` (base-field tables, constraints on every row in `ZMod p`,
   the fixed columns equal to `T`, integer lookup balance) is at most
   `(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
   + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`, `N = byteBatchQueries q 1`,
   `M₀ = (N_T + Q) + (N_T + N)`, `SQ = shardQueriesPrunedSponge`, `c = 12`. -/
theorem verifyBytes_oneShard_soundness_v6_569_imported_plain_base {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨hkd, ?_, fun verifyM adv attempt out l hout hG => ?_, fun G c m p =>
    verifyBytesOf_congr_key (hdec.trans hdec'.symm) c m p, ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · exact verifyBytes_oneShard_soundness_v6_569_keyed_plain_base (sys := sys.withFixedCommit default)
      hw hck' (hsys default) hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt hplainC s₀

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase

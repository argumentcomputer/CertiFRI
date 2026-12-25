import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedNoFixed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3OneShardFieldMulti
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# One-shard byte-level soundness of the variable-arity verifier, with balance in the field

The counterparts for variable arity (`Profile.multiArity`, `Stark.verifyBatchTensorMultiArity`) of
`P3/VerifyBytesUnpinnedKeyedField.lean` and `P3/VerifyBytesUnpinnedNoFixed.lean`, at the three
8-ary presets `compact400KBBalanced`, `ultraCompact400KBZk` (non-hiding: `Profile.verifyBytes`
rejects hiding profiles) and `compact400KBFast`. Neither the integer-balance check of the key
(`oneShardBalanceKeyOk`) nor the statement checks of the profile (`P.statementChecks`) are
assumed. Every key that passes its checks and describes a system without pinning is covered by
the keyed or the no-fixed theorems (`VerifyBytesUnpinnedNoFixed.Key.unpinned_cases`).

## Main results

* `verifyBytes_oneShard_soundness_ep1*_keyed_field`: for a key generated from fixed traces `T`,
  the event that `verifyBytesOf` accepts while the decoded preamble does not satisfy
  `OneShardStatementHoldsField` for `T`; `_keyed_plain_field`: for a key whose constraints pass
  `Admissible.constraintsPlainOk`, with `OneShardStatementHoldsFieldPlain`.
* `verifyBytes_oneShard_soundness_ep1*_noFixed_field`, `_noFixed_plain_field`: for a key without
  preprocessed indices, given to the adversary, the same events at the empty fixed traces.
* the generic forms `*_of_ideal`, from the field-level bound of the variable-arity verifier.

With `N = byteBatchQueries q 1`, `N_T = fixedRootQueries` (`0` without fixed traces),
`SQ = shardQueriesPrunedSponge`, `c = 12`, `M₀ = (N_T + Q) + (N_T + N)`, the bound is
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk

/-! ## Heights of an accepted batch -/

/-- `heights_of_verifyBatchTensorMultiArity`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem heights_of_verifyBatchTensorMultiArityWith {qlog : Stark.Circuit Goldilocks → ℕ} {σ : Type} {inputMmcs : Mmcs Goldilocks Digest}
    {friMmcs : Mmcs GoldilocksExt3 Digest}
    {chal : Challenger σ Goldilocks GoldilocksExt3 Digest} {init : σ}
    {sys : System Goldilocks Digest}
    {b : BatchProof Goldilocks GoldilocksExt3 Digest inputMmcs.MultiProof friMmcs.MultiProof}
    (hacc : verifyBatchTensorMultiArityWith qlog inputMmcs friMmcs chal init sys b = true) :
    ∀ q ∈ shardPairs b.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  intro q hq
  obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
  obtain ⟨i, hh⟩ := Array.mem_iff_getElem?.mp hhdr
  simp only [verifyBatchTensorMultiArityWith, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    ne_eq] at hacc
  obtain ⟨⟨-, hszb⟩, ⟨-, hall⟩, -⟩ := hacc
  have hsz : b.preamble.headers.size = b.proofs.size := beq_iff_eq.mp hszb
  have hi : i < b.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
  have h := hall ((q.2.1, b.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
  simp only [shardOkTensorMultiArityWith, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -⟩ := h
  rw [hactive] at hp
  rw [hlogs]
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at hshape
  exact (hshape.2 _ hp).1.1.1.1.2

/-- **Every active circuit of every header of a batch accepted by the variable-arity verifier has
the height of its fixed trace**, if it has one (`shapeOk`). -/
theorem heights_of_verifyBatchTensorMultiArity {σ : Type} {inputMmcs : Mmcs Goldilocks Digest}
    {friMmcs : Mmcs GoldilocksExt3 Digest}
    {chal : Challenger σ Goldilocks GoldilocksExt3 Digest} {init : σ}
    {sys : System Goldilocks Digest}
    {b : BatchProof Goldilocks GoldilocksExt3 Digest inputMmcs.MultiProof friMmcs.MultiProof}
    (hacc : verifyBatchTensorMultiArity inputMmcs friMmcs chal init sys b = true) :
    ∀ q ∈ shardPairs b.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
  heights_of_verifyBatchTensorMultiArityWith (qlog := Stark.quotientLog) (hacc := hacc)

/-- `heights_of_batchCheckOfM`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem heights_of_batchCheckOfMWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) {G : DomainSep.KeyedInput → Digest} {b : Batch}
    (hchk : P.batchCheckOfWith (qlog := qlog) key sys G b = true) :
    ∀ q ∈ shardPairs b.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  simp only [Profile.batchCheckOfWith, hma, ↓reduceIte, Bool.and_eq_true,
    verifyBatchMultiArityOfWith] at hchk
  exact (heights_of_verifyBatchTensorMultiArityWith (qlog := qlog)) hchk.2

/-- **The batch check of a variable-arity profile accepts only batches with the heights of the
fixed traces.** -/
theorem heights_of_batchCheckOfM {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) {G : DomainSep.KeyedInput → Digest} {b : Batch}
    (hchk : P.batchCheckOf key sys G b = true) :
    ∀ q ∈ shardPairs b.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
  heights_of_batchCheckOfMWith (qlog := Stark.quotientLog) (hma := hma) (hchk := hchk)

/-- `heights_of_verifyBytesOfM`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem heights_of_verifyBytesOfMWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ q ∈ shardPairs (batchOf proofBytes).preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  obtain ⟨-, key, sys', expected, msgs, b, hk, hs, -, -, -, hb, -, hchk, -, -, -⟩ :=
    (Profile.verifyBytesOf_batchCheckWith (qlog := qlog)) hacc
  rw [hdec] at hk
  cases hk
  rw [hsys] at hs
  cases hs
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  rw [hbo]
  exact heights_of_batchCheckOfMWith (qlog := qlog) (sys := sys.withFixedCommit d) hma hchk

/-- **An accepted batch for a generated key has the heights of the fixed traces**, variable
arity. -/
theorem heights_of_verifyBytesOfM {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ q ∈ shardPairs (batchOf proofBytes).preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
  heights_of_verifyBytesOfMWith (qlog := Stark.quotientLog) (hma := hma) (hdec := hdec) (hsys := hsys) (hacc := hacc)

/-! ## Generated keys -/

/-- **One-shard byte-level soundness of the variable-arity verifier for generated keys, with
balance in the field, from the ideal-model bound.** -/
theorem verifyBytesUnpinnedMulti_keyed_field_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys)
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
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
    fixedBatchTranscriptSimulationSqM (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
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
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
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
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E (fun a => BatchCoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
      exact ⟨Profile.batchCovered_of_batchCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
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

/-! ## Keys fixed in advance -/

/-- **The one-shard byte-level batch experiment of a variable-arity profile, charging the round
error to squeeze queries**, from the field-level bound `hideal` of the variable-arity verifier for
a fixed system. -/
theorem prob_byteExperiment_batchJ1_le_sqM {P : Profile} {key : Key}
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
    (attempt : A → Batch) :
    prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ((csq * (Q + N) + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((c * (Q + N) + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLoss c N Q := by
  have hlink := prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt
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
  have hideal' := hideal (S.queryBound_adversary hv.queryBound hadv attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadv attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  refine hlink.trans (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal') le_rfl)
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  simp only [hma, ↓reduceIte] at hacc
  exact ⟨f, hfl, hacc, hcov, hbad l f⟩

/-- `single_of_batchCheckOfM`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem single_of_batchCheckOfMWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {b : Batch} (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hchk : P.batchCheckOfWith (qlog := qlog) key sys G b = true) :
    ∃ hdr proof, b.preamble.headers = #[hdr] ∧ b.proofs[0]? = some proof ∧
      PreOk sys P.bounds.toBounds b.preamble := by
  have hcov := (Profile.batchCovered_of_batchCheckOfWith (qlog := qlog)) hchk
  simp only [Profile.batchCheckOfWith, hma, ↓reduceIte, Bool.and_eq_true,
    verifyBatchMultiArityOfWith] at hchk
  have hv := hchk.2
  simp only [verifyBatchTensorMultiArityWith, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    ne_eq] at hv
  obtain ⟨⟨hne, hszb⟩, ⟨-, hall⟩, -⟩ := hv
  have hsz : b.preamble.headers.size = b.proofs.size := beq_iff_eq.mp hszb
  have hs1 : b.preamble.headers.size = 1 := by
    have := hcov.shards
    simp only [BatchBounds.toBounds, hshards1] at this
    omega
  have h0 : 0 < b.preamble.headers.size := by omega
  have hp0 : 0 < b.proofs.size := by omega
  refine ⟨b.preamble.headers[0], b.proofs[0], VerifyBytesUnpinnedNoFixed.array_eq_singleton hs1 h0,
    Array.getElem?_eq_getElem hp0, hcov.shards, fun hdr hh => ?_, hcov.messages,
    hcov.message_len⟩
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hh
  have hlt : i < b.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hi).1
  have hs := hall ((hdr, b.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hi, Array.getElem?_eq_getElem hlt⟩)
  simp only [shardOkTensorMultiArityWith, Bool.and_eq_true, beq_iff_eq] at hs
  exact (headerOk_of_shardOkSWith (qlog := qlog)) sys _ hs.1.1.1.1 hs.1.1.1.2 hs.1.2 (hcov.claims hdr hh).1
    (hcov.claims hdr hh).2

/-- **A batch accepted by the batch check of a one-shard variable-arity profile** has one header
and one proof, and its preamble is within the size bounds. -/
theorem single_of_batchCheckOfM {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {b : Batch} (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hchk : P.batchCheckOf key sys G b = true) :
    ∃ hdr proof, b.preamble.headers = #[hdr] ∧ b.proofs[0]? = some proof ∧
      PreOk sys P.bounds.toBounds b.preamble :=
  single_of_batchCheckOfMWith (qlog := Stark.quotientLog) (hshards1 := hshards1) (hma := hma) (hchk := hchk)

/-- **One-shard byte-level soundness of the variable-arity verifier for a key fixed in advance,
constraints and balance in the field, from the ideal-model bound** for the fixed system: the
event that `verifyBytesOf` accepts while, for every ideal log and oracle, no tuple of the Johnson
ball of the shard satisfies both the constraints and balance in the field. -/
theorem verifyBytesUnpinnedMulti_oneShard_sq_of_ideal {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {θ : ℝ} {L : ℕ}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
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
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let fslots := max 32 (fslotsBound sys 3)
    let slots := sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (IAns fslots slots 64)) (f : ∀ x, IAns fslots slots 64 x),
                BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l' f
                  (batchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => batchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  intro N c SQ fslots slots
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero fslots := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    batchTranscriptSimulationSqM (key := key) (fslots := fslots) (slots := slots) hma hNp
      (le_max_left _ _) le_rfl s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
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
      exact add_nonneg (by positivity) (hybridLoss_nonneg c N Q)
  have hmain := prob_byteExperiment_batchJ1_le_sqM hma (hf ▸ hcapP) hv hfaith S hsq
    (fun hadv hadvS attempt => hideal hf hadv hadvS attempt) adv hadv
    fun a => batchOf (output a).2.2
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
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
  · refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (Q + N) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **One-shard byte-level soundness of the variable-arity verifier for a key without fixed
traces, with balance in the field, from the ideal-model bound** for the fixed system. The key `k`
is given to the adversary; the event is that `verifyBytesOf` accepts `k` while the decoded
preamble does not satisfy `OneShardStatementHoldsField` for the empty fixed traces. -/
theorem verifyBytesUnpinnedMulti_noFixed_field_of_ideal {P : Profile} {k : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesUnpinnedMulti_oneShard_sq_of_ideal (P := P) hdec hks
    hma hcapP hnum s₀ hideal
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  refine (prob_mono_of_outcome fun out l _ hE => ?_).trans
    ((hbound A (adv (encodeKey k)) Q (hadv _) output).trans (le_of_eq (add_assoc _ _ _).symm))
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

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with lookup balance in the field, at `FriParams.compact400KBBalanced`** (`logBlowup 4, 58 queries, query proof of work 28`). The key template
`k₀` fits the wire format, passes the checks of a key with one commitment root and describes a
system `sys` without stage-1 pinning passing `System.admissible`, the numeric check at `L = 8`
(traces of at most `2 ^ 27` rows, `Key.toSystem_maxLogDegree`); `T` passes the shape check of fixed traces; the
profile has one shard. No integer-balance check of the key and no statement check of the profile.
The event is that `verifyBytesOf` accepts the generated key with the adversary's output, against
an oracle agreeing with the final log, while the decoded preamble does not satisfy
`OneShardStatementHoldsField` for `T`. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_keyed_field {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=

  verifyBytesUnpinnedMulti_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMultiField_compact400KBBalanced_checked_sq s₀ sys T P.bounds (hf.trans hfri) hadm
        hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBBalanced`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the event of
`verifyBytes_oneShard_soundness_ep1Balanced_keyed_field` with `OneShardStatementHoldsFieldPlain`.
Same bound. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1Balanced_keyed_field hw hck
    hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyBytesOfM (multiArity_of_compact400KBBalanced hfri) hdec hsys hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field, at `FriParams.compact400KBBalanced`** (`logBlowup 4, 58 queries, query proof of work 28`). The key `k` fits the wire
format, passes the checks of a key, and describes a system `sys` without preprocessed indices
passing `System.admissible`, the numeric check at `L = 8` (traces of at most `2 ^ 27` rows); the
profile has one shard. The event is that `verifyBytesOf` accepts `k`, given to the adversary,
with the adversary's output while the decoded preamble does not satisfy
`OneShardStatementHoldsField` for the empty fixed traces. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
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
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=

  verifyBytesUnpinnedMulti_noFixed_field_of_ideal hw hck hks hnf hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sq s₀ sys P.bounds
        (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBBalanced`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
event of `verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field` with
`OneShardStatementHoldsFieldPlain`. Same bound. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field hw hck
    hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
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
traces, with lookup balance in the field, at `FriParams.ultraCompact400KBZk`** (`logBlowup 4, 55 queries, query proof of work 30, non-hiding`). The key template
`k₀` fits the wire format, passes the checks of a key with one commitment root and describes a
system `sys` without stage-1 pinning passing `System.admissible`, the numeric check at `L = 10`
(traces of at most `2 ^ 27` rows, `Key.toSystem_maxLogDegree`); `T` passes the shape check of fixed traces; the
profile has one shard. No integer-balance check of the key and no statement check of the profile.
The event is that `verifyBytesOf` accepts the generated key with the adversary's output, against
an oracle agreeing with the final log, while the decoded preamble does not satisfy
`OneShardStatementHoldsField` for `T`. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=

  verifyBytesUnpinnedMulti_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMultiField_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds (hf.trans hfri) hadm
        hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.ultraCompact400KBZk`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the event of
`verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field` with `OneShardStatementHoldsFieldPlain`.
Same bound. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field hw hck
    hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyBytesOfM (multiArity_of_ultraCompact400KBZk hfri) hdec hsys hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field, at `FriParams.ultraCompact400KBZk`** (`logBlowup 4, 55 queries, query proof of work 30, non-hiding`). The key `k` fits the wire
format, passes the checks of a key, and describes a system `sys` without preprocessed indices
passing `System.admissible`, the numeric check at `L = 10` (traces of at most `2 ^ 27` rows); the
profile has one shard. The event is that `verifyBytesOf` accepts `k`, given to the adversary,
with the adversary's output while the decoded preamble does not satisfy
`OneShardStatementHoldsField` for the empty fixed traces. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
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
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=

  verifyBytesUnpinnedMulti_noFixed_field_of_ideal hw hck hks hnf hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sq s₀ sys P.bounds
        (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row and lookup balance in the field, at
`FriParams.ultraCompact400KBZk`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
event of `verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field` with
`OneShardStatementHoldsFieldPlain`. Same bound. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field hw hck
    hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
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
traces, with lookup balance in the field, at `FriParams.compact400KBFast`** (`logBlowup 4, 62 queries, query proof of work 24`). The key template
`k₀` fits the wire format, passes the checks of a key with one commitment root and describes a
system `sys` without stage-1 pinning passing `System.admissible`, the numeric check at `L = 8`
(traces of at most `2 ^ 27` rows, `Key.toSystem_maxLogDegree`); `T` passes the shape check of fixed traces; the
profile has one shard. No integer-balance check of the key and no statement check of the profile.
The event is that `verifyBytesOf` accepts the generated key with the adversary's output, against
an oracle agreeing with the final log, while the decoded preamble does not satisfy
`OneShardStatementHoldsField` for `T`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed_field {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=

  verifyBytesUnpinnedMulti_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMultiField_compact400KBFast_checked_sq s₀ sys T P.bounds (hf.trans hfri) hadm
        hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBFast`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the event of
`verifyBytes_oneShard_soundness_ep1Fast_keyed_field` with `OneShardStatementHoldsFieldPlain`.
Same bound. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1Fast_keyed_field hw hck
    hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyBytesOfM (multiArity_of_compact400KBFast hfri) hdec hsys hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field, at `FriParams.compact400KBFast`** (`logBlowup 4, 62 queries, query proof of work 24`). The key `k` fits the wire
format, passes the checks of a key, and describes a system `sys` without preprocessed indices
passing `System.admissible`, the numeric check at `L = 8` (traces of at most `2 ^ 27` rows); the
profile has one shard. The event is that `verifyBytesOf` accepts `k`, given to the adversary,
with the adversary's output while the decoded preamble does not satisfy
`OneShardStatementHoldsField` for the empty fixed traces. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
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
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=

  verifyBytesUnpinnedMulti_noFixed_field_of_ideal hw hck hks hnf hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sq s₀ sys P.bounds
        (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBFast`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
event of `verifyBytes_oneShard_soundness_ep1Fast_noFixed_field` with
`OneShardStatementHoldsFieldPlain`. Same bound. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_ep1Fast_noFixed_field hw hck
    hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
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

import CryptixProofs.CertiFRI.P3.ByteQueries
import CryptixProofs.CertiFRI.P3.ChallengerUniformCore

/-!
# Sampling failures make the whole verifier reject

The byte challenger samples a field element by rejection with bounded fuel
(`ChallengerState.sampleBaseWith`). When the fuel runs out, `sampleExt3`
returns zero and sets the flag `exhausted`, and `Challenger.ok` is false. The
flag is cleared again by the next hash of the challenger
(`sampleByte_exhausted_of_hash`), so whether a failure makes the verifier
reject depends on the order of the verifier's operations.

This file proves that it does, for the whole verifier, by comparing the
challenger with `strictChallenger`, in which a failure is absorbing: its state
is `Option ChallengerState`, a failed sample leads to `none`, every operation
keeps `none`, and `ok none = false`.

* `verifyBatchTensor_strict`, `verifyBatchTensorMultiArity_strict`: from a
  state that is not exhausted, the verifiers (binary and multi-arity, any
  commitment schemes) give the same verdict with either challenger; so do
  `verifyBatchOf` and `verifyBatchMultiArityOf` (`verifyBatchOf_eq_strict`,
  `verifyBatchMultiArityOf_eq_strict`).
* With the strict challenger a failure is never forgotten: once the state is
  `none` it stays `none` (`strict_observe_none`, `strict_sampleExt_none`,
  `strict_sampleBits_none`, `strict_checkWitness_none`), and the proof-of-work
  check of the query phase then fails, so the opening proof is rejected
  (`tailAfterSchedule_strict_powOk`, `verifyWithTensor_of_powOk_false`).

The comparison is a simulation: the two challengers give the same values as
long as the state is not exhausted, and agree on every result the verdict
depends on. The only operation that reads an exhausted state differently is
`sampleBits`, which the verifier runs from a state that just passed `ok`
(inside `checkWitness`) or after the query witness check, whose failure already
makes the verdict false.
-/

namespace Cryptix.CertiFRI.P3.FailClosed

open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark ByteOracle

variable (hash : ByteArray → ByteArray)

/-- The byte challenger with sampling failures absorbing: a failed sample
leads to the state `none`, which every operation keeps, and in which `ok` is
false. -/
def strictChallenger : Challenger (Option ChallengerState) Goldilocks GoldilocksExt3 Digest where
  observe s o := s.map fun s => s.observe3 o
  sampleExt s := match s with
    | none => (0, none)
    | some s => match ChallengerState.sampleExt3? hash s with
      | some r => (r.1, some r.2)
      | none => (0, none)
  sampleBits s bits := match s with
    | none => (0, none)
    | some s => ((ChallengerState.sampleBits hash s bits).1,
      some (ChallengerState.sampleBits hash s bits).2)
  ok s := s.isSome

/-! ## The strict challenger never forgets a failure -/

@[simp] theorem strict_observe_none (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (strictChallenger hash).observe none o = none := rfl

@[simp] theorem strict_sampleExt_none : (strictChallenger hash).sampleExt none = (0, none) := rfl

@[simp] theorem strict_sampleBits_none (bits : ℕ) :
    (strictChallenger hash).sampleBits none bits = (0, none) := rfl

@[simp] theorem strict_checkWitness_none (bits : ℕ) (w : Goldilocks) :
    (strictChallenger hash).checkWitness none bits w = (false, none) := rfl

/-- A failed sample leads to `none`. -/
theorem strict_sampleExt_fail {s : ChallengerState}
    (h : ChallengerState.sampleExt3? hash s = none) :
    (strictChallenger hash).sampleExt (some s) = (0, none) := by
  show (match ChallengerState.sampleExt3? hash s with
    | some r => (r.1, some r.2)
    | none => (0, none)) = _
  rw [h]

theorem strict_observeAll_none (l : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    (strictChallenger hash).observeAll none l = none := by
  induction l with
  | nil => rfl
  | cons o l ih => exact ih

/-! ## The flag along successful samples -/

theorem sampleBaseWith_exhausted :
    ∀ (n : ℕ) {s s' : ChallengerState} {a : Goldilocks},
      ChallengerState.sampleBaseWith hash n s = some (a, s') → s'.exhausted = false
  | 0, _, _, _, h => by cases h
  | n + 1, s, s', a, h => by
    rw [ChallengerState.sampleBaseWith] at h
    by_cases hs : s.exhausted = true
    · simp [hs] at h
    · have hs' : s.exhausted = false := by simpa using hs
      simp only [hs', Bool.false_eq_true, ↓reduceIte] at h
      have hw := ChallengerUniform.sampleWord_exhausted hash hs'
      split at h
      · cases h
        exact hw
      · exact sampleBaseWith_exhausted n h

theorem sampleExt3?_exhausted {s s' : ChallengerState} {e : GoldilocksExt3}
    (h : ChallengerState.sampleExt3? hash s = some (e, s')) : s'.exhausted = false := by
  unfold ChallengerState.sampleExt3? at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · next c2 s3 h3 =>
        cases h
        exact sampleBaseWith_exhausted hash _ h3

theorem sampleExt3?_of_exhausted {s : ChallengerState} (hs : s.exhausted = true) :
    ChallengerState.sampleExt3? hash s = none := by
  unfold ChallengerState.sampleExt3? ChallengerState.sampleBase
  rw [ChallengerUniform.sampleBaseWith_of_exhausted hash _ hs]

theorem sampleBits_exhausted {s : ChallengerState} (hs : s.exhausted = false) (bits : ℕ) :
    (ChallengerState.sampleBits hash s bits).2.exhausted = false :=
  ChallengerUniform.sampleWord_exhausted hash hs

/-! ## The simulation -/

/-- The relation between the states of the two challengers: equal and not
exhausted, or exhausted and `none`. -/
def Sim (s : ChallengerState) : Option ChallengerState → Prop
  | some s' => s' = s ∧ s.exhausted = false
  | none => s.exhausted = true

theorem Sim.observe {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s')
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    Sim ((challenger3With hash).observe s o) ((strictChallenger hash).observe s' o) := by
  rcases s' with _ | s'
  · show (s.observe3 o).exhausted = true
    have h : s.exhausted = true := h
    cases o <;> exact h
  · obtain ⟨rfl, h⟩ := h
    refine ⟨rfl, ?_⟩
    show (s'.observe3 o).exhausted = false
    cases o <;> exact h

theorem Sim.observeAll {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s') :
    ∀ l : List (Observation Goldilocks GoldilocksExt3 Digest),
      Sim ((challenger3With hash).observeAll s l) ((strictChallenger hash).observeAll s' l)
  | [] => h
  | o :: l => Sim.observeAll (h.observe hash o) l

theorem Sim.sampleExt {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s') :
    ((challenger3With hash).sampleExt s).1 = ((strictChallenger hash).sampleExt s').1 ∧
      Sim ((challenger3With hash).sampleExt s).2 ((strictChallenger hash).sampleExt s').2 := by
  rcases s' with _ | s'
  · have hn := sampleExt3?_of_exhausted hash (s := s) h
    show (ChallengerState.sampleExt3 hash s).1 = 0 ∧ Sim (ChallengerState.sampleExt3 hash s).2 none
    unfold ChallengerState.sampleExt3
    rw [hn]
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, hs⟩ := h
    show (ChallengerState.sampleExt3 hash s').1 = (match ChallengerState.sampleExt3? hash s' with
        | some r => (r.1, some r.2)
        | none => (0, none)).1 ∧
      Sim (ChallengerState.sampleExt3 hash s').2 (match ChallengerState.sampleExt3? hash s' with
        | some r => (r.1, some r.2)
        | none => (0, none)).2
    unfold ChallengerState.sampleExt3
    rcases he : ChallengerState.sampleExt3? hash s' with _ | ⟨e, s''⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, sampleExt3?_exhausted hash he⟩

theorem Sim.eq_some {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s')
    (hs : s.exhausted = false) : s' = some s := by
  rcases s' with _ | s'
  · have h : s.exhausted = true := h
    simp [hs] at h
  · rw [h.1]

theorem Sim.sampleBits {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s')
    (hs : s.exhausted = false) (bits : ℕ) :
    ((challenger3With hash).sampleBits s bits).1 = ((strictChallenger hash).sampleBits s' bits).1 ∧
      Sim ((challenger3With hash).sampleBits s bits).2
        ((strictChallenger hash).sampleBits s' bits).2 := by
  rw [h.eq_some hs]
  exact ⟨rfl, rfl, sampleBits_exhausted hash hs bits⟩

theorem Sim.checkWitness {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s')
    (bits : ℕ) (w : Goldilocks) :
    ((challenger3With hash).checkWitness s bits w).1 =
        ((strictChallenger hash).checkWitness s' bits w).1 ∧
      Sim ((challenger3With hash).checkWitness s bits w).2
        ((strictChallenger hash).checkWitness s' bits w).2 := by
  rcases s' with _ | s'
  · have hs : s.exhausted = true := h
    simp [Challenger.checkWitness, challenger3With, hs, strictChallenger]
    exact hs
  · obtain ⟨rfl, hs⟩ := h
    by_cases hb : bits = 0
    · simp [Challenger.checkWitness, challenger3With, hs, strictChallenger, hb, Sim]
    · have hs₁ : (s'.observe3 (.base w)).exhausted = false := hs
      have he := sampleBits_exhausted hash hs₁ bits
      simp [Challenger.checkWitness, challenger3With, hs, strictChallenger, hb, Sim, he]

/-- A passed witness check leaves a state that is not exhausted. -/
theorem checkWitness_exhausted {s : ChallengerState} {bits : ℕ} {w : Goldilocks}
    (h : ((challenger3With hash).checkWitness s bits w).1 = true) :
    ((challenger3With hash).checkWitness s bits w).2.exhausted = false := by
  by_cases hs : s.exhausted = true
  · simp [Challenger.checkWitness, challenger3With, hs] at h
  · have hs' : s.exhausted = false := by simpa using hs
    by_cases hb : bits = 0
    · simp [Challenger.checkWitness, challenger3With, hs', hb]
    · simp [Challenger.checkWitness, challenger3With, hs', hb] at h ⊢
      exact h.1

theorem Sim.sampleIndices {s : ChallengerState} {s' : Option ChallengerState} (bits : ℕ) :
    ∀ (count : ℕ), Sim s s' → s.exhausted = false →
      (challenger3With hash).sampleIndices bits count s =
        (strictChallenger hash).sampleIndices bits count s'
  | 0, _, _ => rfl
  | count + 1, h, hs => by
    obtain ⟨h₁, h₂⟩ := h.sampleBits hash hs bits
    simp only [Challenger.sampleIndices]
    rw [h₁, Sim.sampleIndices bits count h₂ (sampleBits_exhausted hash hs bits)]

theorem sampleExtMany_succ {σ F EF D : Type} (chal : Challenger σ F EF D) (n : ℕ) (s : σ) :
    sampleExtMany chal (n + 1) s =
      ((chal.sampleExt s).1 :: (sampleExtMany chal n (chal.sampleExt s).2).1,
        (sampleExtMany chal n (chal.sampleExt s).2).2) := rfl

theorem tensorScheduleSample_eq {σ : Type} (chal : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (s : σ) (mw mo : ℕ) :
    TensorSchedule.sample chal s mw mo =
      (({ colChallenges := (sampleExtMany chal (tensorNumChallenges mw) s).1.toArray
          openChallenges := (sampleExtMany chal (tensorNumChallenges mo)
            (sampleExtMany chal (tensorNumChallenges mw) s).2).1.toArray
          colWeights := tensorWeights (sampleExtMany chal (tensorNumChallenges mw) s).1.toArray mw
          openWeights := tensorWeights (sampleExtMany chal (tensorNumChallenges mo)
            (sampleExtMany chal (tensorNumChallenges mw) s).2).1.toArray mo } :
          TensorSchedule GoldilocksExt3),
        (sampleExtMany chal (tensorNumChallenges mo)
          (sampleExtMany chal (tensorNumChallenges mw) s).2).2) := rfl

theorem Sim.sampleExtMany :
    ∀ (k : ℕ) {s : ChallengerState} {s' : Option ChallengerState}, Sim s s' →
      (sampleExtMany (challenger3With hash) k s).1 =
          (sampleExtMany (strictChallenger hash) k s').1 ∧
        Sim (sampleExtMany (challenger3With hash) k s).2
          (sampleExtMany (strictChallenger hash) k s').2
  | 0, _, _, h => ⟨rfl, h⟩
  | k + 1, s, s', h => by
    obtain ⟨h₁, h₂⟩ := h.sampleExt hash
    obtain ⟨h₃, h₄⟩ := Sim.sampleExtMany k h₂
    rw [sampleExtMany_succ, sampleExtMany_succ]
    exact ⟨by rw [h₁, h₃], h₄⟩

theorem Sim.tensorScheduleSample {s : ChallengerState} {s' : Option ChallengerState}
    (h : Sim s s') (mw mo : ℕ) :
    (TensorSchedule.sample (challenger3With hash) s mw mo).1 =
        (TensorSchedule.sample (strictChallenger hash) s' mw mo).1 ∧
      Sim (TensorSchedule.sample (challenger3With hash) s mw mo).2
        (TensorSchedule.sample (strictChallenger hash) s' mw mo).2 := by
  obtain ⟨h₁, h₂⟩ := Sim.sampleExtMany hash (tensorNumChallenges mw) h
  obtain ⟨h₃, h₄⟩ := Sim.sampleExtMany hash (tensorNumChallenges mo) h₂
  rw [tensorScheduleSample_eq, tensorScheduleSample_eq, h₁, h₃]
  exact ⟨rfl, h₄⟩

theorem Sim.commitPhase (bits : ℕ) (commits : Array Digest) (wits : Array Goldilocks) :
    ∀ (rounds : ℕ) {s : ChallengerState} {s' : Option ChallengerState}, Sim s s' →
      (commitPhase (challenger3With hash) bits commits wits rounds s).1 =
          (commitPhase (strictChallenger hash) bits commits wits rounds s').1 ∧
        (commitPhase (challenger3With hash) bits commits wits rounds s).2.1 =
          (commitPhase (strictChallenger hash) bits commits wits rounds s').2.1 ∧
        Sim (commitPhase (challenger3With hash) bits commits wits rounds s).2.2
          (commitPhase (strictChallenger hash) bits commits wits rounds s').2.2
  | 0, _, _, h => ⟨rfl, rfl, h⟩
  | i + 1, s, s', h => by
    obtain ⟨h₁, h₂, h₃⟩ := Sim.commitPhase bits commits wits i h
    obtain ⟨h₄, h₅⟩ := (h₃.observe hash (.digest (commits.getD i default))).checkWitness hash
      bits (wits.getD i 0)
    obtain ⟨h₆, h₇⟩ := h₅.sampleExt hash
    simp only [Fri.commitPhase]
    exact ⟨by rw [h₁, h₆], by rw [h₂, h₄], h₇⟩

/-- Tensor challenges agree: the same schedule, folding challenges and
witness verdict, and the same query indices when the witnesses pass. -/
def ChalAgree (ch ch' : TensorChallenges GoldilocksExt3) : Prop :=
  ch.powOk = ch'.powOk ∧ (ch.powOk = true → ch = ch')

variable {InputProof CommitProof : Type}

theorem Sim.tailAfterSchedule (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) (rounds : ℕ)
    (finalMsg : List (Observation Goldilocks GoldilocksExt3 Digest))
    {sched : TensorSchedule GoldilocksExt3 × ChallengerState}
    {sched' : TensorSchedule GoldilocksExt3 × Option ChallengerState}
    (h₀ : sched.1 = sched'.1) (h : Sim sched.2 sched'.2) :
    ChalAgree
      (ByteQueries.tailAfterSchedule (challenger3With hash) params shape proof rounds finalMsg
        sched)
      (ByteQueries.tailAfterSchedule (strictChallenger hash) params shape proof rounds finalMsg
        sched') := by
  obtain ⟨h₁, h₂, h₃⟩ := Sim.commitPhase hash params.commitPowBits proof.commitPhaseCommits
    proof.commitPowWitnesses rounds h
  obtain ⟨h₄, h₅⟩ := (h₃.observeAll hash finalMsg).checkWitness hash params.queryPowBits
    proof.queryPowWitness
  refine ⟨?_, fun hok => ?_⟩
  · simp only [ByteQueries.tailAfterSchedule]
    rw [h₂, h₄]
  · simp only [ByteQueries.tailAfterSchedule, Bool.and_eq_true] at hok ⊢
    have hx := checkWitness_exhausted hash hok.2
    rw [h₀, h₁, h₂, h₄, Sim.sampleIndices hash _ _ h₅ hx]

theorem tailAfterSchedule_strict_powOk (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) (rounds : ℕ)
    (finalMsg : List (Observation Goldilocks GoldilocksExt3 Digest))
    (sched : TensorSchedule GoldilocksExt3 × Option ChallengerState)
    (h : (ByteQueries.tailAfterSchedule (strictChallenger hash) params shape proof rounds finalMsg
      sched).powOk = true) :
    (commitPhase (strictChallenger hash) params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses rounds sched.2).2.2 ≠ none := by
  intro hn
  simp only [ByteQueries.tailAfterSchedule, hn, strict_observeAll_none, strict_checkWitness_none,
    Bool.and_false] at h
  exact Bool.false_ne_true h

/-! ## The verifiers give the same verdict -/

section Verdict

variable (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)

theorem verifyWithTensor_of_powOk_false (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    {ch : TensorChallenges GoldilocksExt3} (h : ch.powOk = false) :
    verifyWithTensor iM fM params shape commitments points values proof ch = false := by
  unfold verifyWithTensor
  simp [h]

theorem verifyWithTensorMulti_of_powOk_false (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    {ch : TensorChallenges GoldilocksExt3} (h : ch.powOk = false) :
    verifyWithTensorMulti iM fM params shape arities commitments points values proof ch = false := by
  unfold verifyWithTensorMulti
  simp [h]

theorem ChalAgree.verifyWithTensor {ch ch' : TensorChallenges GoldilocksExt3} (h : ChalAgree ch ch')
    (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    Fri.verifyWithTensor iM fM params shape commitments points values proof ch =
      Fri.verifyWithTensor iM fM params shape commitments points values proof ch' := by
  cases hp : ch.powOk
  · rw [verifyWithTensor_of_powOk_false iM fM _ _ _ _ _ _ hp,
      verifyWithTensor_of_powOk_false iM fM _ _ _ _ _ _ (h.1 ▸ hp)]
  · rw [h.2 hp]

theorem ChalAgree.verifyWithTensorMulti {ch ch' : TensorChallenges GoldilocksExt3}
    (h : ChalAgree ch ch') (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    Fri.verifyWithTensorMulti iM fM params shape arities commitments points values proof ch =
      Fri.verifyWithTensorMulti iM fM params shape arities commitments points values proof ch' := by
  cases hp : ch.powOk
  · rw [verifyWithTensorMulti_of_powOk_false iM fM _ _ _ _ _ _ _ hp,
      verifyWithTensorMulti_of_powOk_false iM fM _ _ _ _ _ _ _ (h.1 ▸ hp)]
  · rw [h.2 hp]

theorem verifyFromTensor_strict {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s')
    (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyFromTensor iM fM (challenger3With hash) s params shape commitments points values proof =
      verifyFromTensor iM fM (strictChallenger hash) s' params shape commitments points values
        proof := by
  unfold verifyFromTensor transcriptFromTensor
  rw [ByteQueries.transcriptTailTensor_eq, ByteQueries.transcriptTailTensor_eq]
  obtain ⟨h₁, h₂⟩ := (h.observeAll hash (values.toList.map Observation.ext)).tensorScheduleSample
    hash (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
  rw [(Sim.tailAfterSchedule hash params shape proof _ _ h₁ h₂).verifyWithTensor]

theorem verifyFromTensorMultiArity_strict {s : ChallengerState} {s' : Option ChallengerState}
    (h : Sim s s') (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyFromTensorMultiArity iM fM (challenger3With hash) s params shape commitments points values
        proof =
      verifyFromTensorMultiArity iM fM (strictChallenger hash) s' params shape commitments points
        values proof := by
  unfold verifyFromTensorMultiArity verifyFromTensorWithSchedule transcriptFromTensorMulti
  rw [ByteQueries.transcriptTailTensorMulti_eq, ByteQueries.transcriptTailTensorMulti_eq]
  obtain ⟨h₁, h₂⟩ := (h.observeAll hash (values.toList.map Observation.ext)).tensorScheduleSample
    hash (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
  rw [(Sim.tailAfterSchedule hash params shape proof _ _ h₁ h₂).verifyWithTensorMulti]

theorem Sim.mainChallenges {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s')
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    (Stark.mainChallenges (challenger3With hash) s proof).alpha =
        (Stark.mainChallenges (strictChallenger hash) s' proof).alpha ∧
      (Stark.mainChallenges (challenger3With hash) s proof).zeta =
        (Stark.mainChallenges (strictChallenger hash) s' proof).zeta ∧
      Sim (Stark.mainChallenges (challenger3With hash) s proof).state
        (Stark.mainChallenges (strictChallenger hash) s' proof).state := by
  obtain ⟨h₁, h₂⟩ := (h.observeAll hash (secondMessage proof)).sampleExt hash
  obtain ⟨h₃, h₄⟩ := (h₂.observe hash (.digest proof.quotientCommit)).sampleExt hash
  exact ⟨h₁, h₃, h₄⟩

theorem Sim.lookupChallenges {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s') :
    (Stark.lookupChallenges (challenger3With hash) s).1 =
        (Stark.lookupChallenges (strictChallenger hash) s').1 ∧
      (Stark.lookupChallenges (challenger3With hash) s).2.1 =
        (Stark.lookupChallenges (strictChallenger hash) s').2.1 ∧
      Sim (Stark.lookupChallenges (challenger3With hash) s).2.2
        (Stark.lookupChallenges (strictChallenger hash) s').2.2 := by
  unfold Stark.lookupChallenges
  dsimp only
  obtain ⟨h₁, h₂⟩ := h.sampleExt hash
  rw [h₁]
  obtain ⟨h₃, h₄⟩ := (h₂.observe hash (.ext ((strictChallenger hash).sampleExt s').1)).sampleExt
    hash
  rw [h₃]
  exact ⟨rfl, rfl, h₄.observe hash _⟩

theorem checkAfterChallengesTensor_strict (sys : Stark.System Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s')
    (beta gamma acc : GoldilocksExt3) :
    checkAfterChallengesTensor iM fM (challenger3With hash) sys proof s beta gamma acc =
      checkAfterChallengesTensor iM fM (strictChallenger hash) sys proof s' beta gamma acc := by
  obtain ⟨h₁, h₂, h₃⟩ := h.mainChallenges hash iM fM proof
  unfold checkAfterChallengesTensor verifyClaimsFromTensor
  dsimp only
  rw [verifyFromTensor_strict hash iM fM h₃, h₁, h₂]

theorem checkAfterChallengesTensorMultiArity_strict (sys : Stark.System Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    {s : ChallengerState} {s' : Option ChallengerState} (h : Sim s s')
    (beta gamma acc : GoldilocksExt3) :
    checkAfterChallengesTensorMultiArity iM fM (challenger3With hash) sys proof s beta gamma acc =
      checkAfterChallengesTensorMultiArity iM fM (strictChallenger hash) sys proof s' beta gamma
        acc := by
  obtain ⟨h₁, h₂, h₃⟩ := h.mainChallenges hash iM fM proof
  unfold checkAfterChallengesTensorMultiArity verifyClaimsFromTensorMultiArity
  dsimp only
  rw [verifyFromTensorMultiArity_strict hash iM fM h₃, h₁, h₂]

theorem shardOkTensor_strict (sys : Stark.System Goldilocks Digest) {s : ChallengerState}
    {s' : Option ChallengerState} (h : Sim s s') (beta gamma : GoldilocksExt3) (shard : ℕ)
    (header : ShardHeader Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    shardOkTensor iM fM (challenger3With hash) sys s beta gamma shard header proof =
      shardOkTensor iM fM (strictChallenger hash) sys s' beta gamma shard header proof := by
  unfold shardOkTensor
  dsimp only
  rw [checkAfterChallengesTensor_strict hash iM fM sys proof (h.observe hash _)]

theorem shardOkTensorMultiArity_strict (sys : Stark.System Goldilocks Digest) {s : ChallengerState}
    {s' : Option ChallengerState} (h : Sim s s') (beta gamma : GoldilocksExt3) (shard : ℕ)
    (header : ShardHeader Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    shardOkTensorMultiArity iM fM (challenger3With hash) sys s beta gamma shard header proof =
      shardOkTensorMultiArity iM fM (strictChallenger hash) sys s' beta gamma shard header
        proof := by
  unfold shardOkTensorMultiArity
  dsimp only
  rw [checkAfterChallengesTensorMultiArity_strict hash iM fM sys proof (h.observe hash _)]

/-- **Fail-closed, binary verifier.** From a state that is not exhausted, the
tensor-batched verifier gives the same verdict with the byte challenger as with
the challenger in which a sampling failure is absorbing and makes `ok` false. -/
theorem verifyBatchTensor_strict (init : ChallengerState) (hinit : init.exhausted = false)
    (sys : Stark.System Goldilocks Digest)
    (batch : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyBatchTensor iM fM (challenger3With hash) init sys batch =
      verifyBatchTensor iM fM (strictChallenger hash) (some init) sys batch := by
  have h₀ : Sim init (some init) := ⟨rfl, hinit⟩
  obtain ⟨h₁, h₂, h₃⟩ := (h₀.observeAll hash (batchFirstMessage sys batch.preamble)).lookupChallenges
    hash
  unfold verifyBatchTensor
  dsimp only
  simp only [shardOkTensor_strict hash iM fM sys h₃]
  rw [h₁, h₂]

/-- **Fail-closed, multi-arity verifier.** -/
theorem verifyBatchTensorMultiArity_strict (init : ChallengerState) (hinit : init.exhausted = false)
    (sys : Stark.System Goldilocks Digest)
    (batch : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyBatchTensorMultiArity iM fM (challenger3With hash) init sys batch =
      verifyBatchTensorMultiArity iM fM (strictChallenger hash) (some init) sys batch := by
  have h₀ : Sim init (some init) := ⟨rfl, hinit⟩
  obtain ⟨h₁, h₂, h₃⟩ := (h₀.observeAll hash (batchFirstMessage sys batch.preamble)).lookupChallenges
    hash
  unfold verifyBatchTensorMultiArity
  dsimp only
  simp only [shardOkTensorMultiArity_strict hash iM fM sys h₃]
  rw [h₁, h₂]

end Verdict

theorem verifyBatchOf_eq_strict (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (init : ChallengerState) (hinit : init.exhausted = false) (sys : Stark.System Goldilocks Digest)
    (batch : BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    verifyBatchOf sep G init sys batch =
      verifyBatchTensor (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
        (strictChallenger (transcriptOf sep G)) (some init) sys batch := by
  unfold verifyBatchOf challengerOf
  exact verifyBatchTensor_strict (transcriptOf sep G) (prunedMmcs (baseHasherOf sep G))
    (prunedMmcs (ext3HasherOf sep G)) init hinit sys batch

theorem verifyBatchMultiArityOf_eq_strict (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (init : ChallengerState) (hinit : init.exhausted = false) (sys : Stark.System Goldilocks Digest)
    (batch : BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    verifyBatchMultiArityOf sep G init sys batch =
      verifyBatchTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictChallenger (transcriptOf sep G)) (some init) sys
        batch := by
  unfold verifyBatchMultiArityOf challengerOf
  exact verifyBatchTensorMultiArity_strict (transcriptOf sep G) (prunedMmcs (baseHasherOf sep G))
    (prunedMmcs (ext3HasherOf sep G)) init hinit sys batch

/-! ## With the strict challenger, every failure rejects -/

section Rejects

variable (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)

theorem strict_sampleExtMany_none :
    ∀ k : ℕ, (sampleExtMany (strictChallenger hash) k none).2 = none
  | 0 => rfl
  | k + 1 => strict_sampleExtMany_none k

theorem strict_commitPhase_none (bits : ℕ) (commits : Array Digest) (wits : Array Goldilocks) :
    ∀ rounds : ℕ, (commitPhase (strictChallenger hash) bits commits wits rounds none).2.2 = none
  | 0 => rfl
  | i + 1 => by
    show ((strictChallenger hash).sampleExt ((strictChallenger hash).checkWitness
      ((strictChallenger hash).observe (commitPhase (strictChallenger hash) bits commits wits i
        none).2.2 _) bits _).2).2 = none
    rw [strict_commitPhase_none bits commits wits i]
    rfl

/-- A failure in a folding round is carried to the end of the commit phase. -/
theorem strict_commitPhase_of_none (bits : ℕ) (commits : Array Digest) (wits : Array Goldilocks)
    (s : Option ChallengerState) {i : ℕ}
    (hi : (commitPhase (strictChallenger hash) bits commits wits i s).2.2 = none) :
    ∀ j, i ≤ j → (commitPhase (strictChallenger hash) bits commits wits j s).2.2 = none := by
  intro j hj
  induction hj with
  | refl => exact hi
  | step _ ih =>
    show ((strictChallenger hash).sampleExt ((strictChallenger hash).checkWitness
      ((strictChallenger hash).observe (commitPhase (strictChallenger hash) bits commits wits _
        s).2.2 _) bits _).2).2 = none
    rw [ih]
    rfl

/-- The opening proof is rejected when the challenger state it starts from
records a failure. -/
theorem verifyFromTensor_strict_none (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyFromTensor iM fM (strictChallenger hash) none params shape commitments points values
      proof = false := by
  unfold verifyFromTensor transcriptFromTensor
  rw [ByteQueries.transcriptTailTensor_eq, strict_observeAll_none, verifyWithTensor_of_powOk_false]
  · exact Bool.and_false _
  simp only [ByteQueries.tailAfterSchedule, tensorScheduleSample_eq, strict_sampleExtMany_none,
    strict_commitPhase_none, strict_observeAll_none, strict_checkWitness_none, Bool.and_false]

theorem verifyFromTensorMultiArity_strict_none (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyFromTensorMultiArity iM fM (strictChallenger hash) none params shape commitments points
      values proof = false := by
  unfold verifyFromTensorMultiArity verifyFromTensorWithSchedule transcriptFromTensorMulti
  rw [ByteQueries.transcriptTailTensorMulti_eq, strict_observeAll_none,
    verifyWithTensorMulti_of_powOk_false]
  · exact Bool.and_false _
  simp only [ByteQueries.tailAfterSchedule, tensorScheduleSample_eq, strict_sampleExtMany_none,
    strict_commitPhase_none, strict_observeAll_none, strict_checkWitness_none, Bool.and_false]

/-- A failure while sampling the batching or folding challenges makes the
opening proof's witness checks fail. -/
theorem tailAfterSchedule_strict_of_none (params : FriParams) (shape : ClaimShape)
    {InputProof CommitProof : Type}
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) (rounds : ℕ)
    (finalMsg : List (Observation Goldilocks GoldilocksExt3 Digest))
    (sched : TensorSchedule GoldilocksExt3 × Option ChallengerState) {i : ℕ} (hi : i ≤ rounds)
    (hfail : (commitPhase (strictChallenger hash) params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses i sched.2).2.2 = none) :
    (ByteQueries.tailAfterSchedule (strictChallenger hash) params shape proof rounds finalMsg
      sched).powOk = false := by
  have h := strict_commitPhase_of_none hash _ _ _ _ hfail rounds hi
  simp only [ByteQueries.tailAfterSchedule, h, strict_observeAll_none, strict_checkWitness_none,
    Bool.and_false]

/-- A failure while sampling the constraint challenge or the out-of-domain
point makes the shard reject. -/
theorem checkAfterChallengesTensor_strict_none (sys : Stark.System Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (s : Option ChallengerState) (beta gamma acc : GoldilocksExt3)
    (hfail : (Stark.mainChallenges (strictChallenger hash) s proof).state = none) :
    checkAfterChallengesTensor iM fM (strictChallenger hash) sys proof s beta gamma acc = false := by
  unfold checkAfterChallengesTensor verifyClaimsFromTensor
  dsimp only
  rw [hfail, verifyFromTensor_strict_none]
  simp

theorem checkAfterChallengesTensorMultiArity_strict_none (sys : Stark.System Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (s : Option ChallengerState) (beta gamma acc : GoldilocksExt3)
    (hfail : (Stark.mainChallenges (strictChallenger hash) s proof).state = none) :
    checkAfterChallengesTensorMultiArity iM fM (strictChallenger hash) sys proof s beta gamma acc =
      false := by
  unfold checkAfterChallengesTensorMultiArity verifyClaimsFromTensorMultiArity
  dsimp only
  rw [hfail, verifyFromTensorMultiArity_strict_none]
  simp

theorem strict_mainChallenges_none
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    (Stark.mainChallenges (strictChallenger hash) none proof).state = none := by
  unfold Stark.mainChallenges
  rw [strict_observeAll_none]
  rfl

/-- A failure while sampling the lookup challenges makes the batch reject. -/
theorem verifyBatchTensor_strict_lookup_none (init : Option ChallengerState)
    (sys : Stark.System Goldilocks Digest)
    (batch : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (Stark.lookupChallenges (strictChallenger hash)
      ((strictChallenger hash).observeAll init (batchFirstMessage sys batch.preamble))).2.2 =
        none) :
    verifyBatchTensor iM fM (strictChallenger hash) init sys batch = false := by
  unfold verifyBatchTensor
  dsimp only
  rw [hfail]
  have hshard : ∀ (beta gamma : GoldilocksExt3) (shard : ℕ) (header : ShardHeader Goldilocks Digest)
      (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof),
      shardOkTensor iM fM (strictChallenger hash) sys none beta gamma shard header proof = false := by
    intro beta gamma shard header proof
    unfold shardOkTensor
    dsimp only
    rw [strict_observe_none, checkAfterChallengesTensor_strict_none hash iM fM sys proof _ _ _ _
      (strict_mainChallenges_none hash iM fM proof)]
    simp
  simp only [hshard]
  cases hh : batch.preamble.headers.size with
  | zero => simp
  | succ n =>
    cases hp : batch.proofs.size with
    | zero => simp
    | succ m =>
      have hl : (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx ≠ [] := by
        rw [Ne, ← List.length_eq_zero_iff, List.length_zipIdx, List.length_zip,
          Array.length_toList, Array.length_toList, hh, hp]
        omega
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hl
      rw [hx]
      simp

theorem verifyBatchTensorMultiArity_strict_lookup_none (init : Option ChallengerState)
    (sys : Stark.System Goldilocks Digest)
    (batch : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (Stark.lookupChallenges (strictChallenger hash)
      ((strictChallenger hash).observeAll init (batchFirstMessage sys batch.preamble))).2.2 =
        none) :
    verifyBatchTensorMultiArity iM fM (strictChallenger hash) init sys batch = false := by
  unfold verifyBatchTensorMultiArity
  dsimp only
  rw [hfail]
  have hshard : ∀ (beta gamma : GoldilocksExt3) (shard : ℕ) (header : ShardHeader Goldilocks Digest)
      (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof),
      shardOkTensorMultiArity iM fM (strictChallenger hash) sys none beta gamma shard header proof =
        false := by
    intro beta gamma shard header proof
    unfold shardOkTensorMultiArity
    dsimp only
    rw [strict_observe_none,
      checkAfterChallengesTensorMultiArity_strict_none hash iM fM sys proof _ _ _ _
      (strict_mainChallenges_none hash iM fM proof)]
    simp
  simp only [hshard]
  cases hh : batch.preamble.headers.size with
  | zero => simp
  | succ n =>
    cases hp : batch.proofs.size with
    | zero => simp
    | succ m =>
      have hl : (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx ≠ [] := by
        rw [Ne, ← List.length_eq_zero_iff, List.length_zipIdx, List.length_zip,
          Array.length_toList, Array.length_toList, hh, hp]
        omega
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hl
      rw [hx]
      simp

end Rejects

end Cryptix.CertiFRI.P3.FailClosed

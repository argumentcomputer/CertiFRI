import CryptixProofs.CertiFRI.P3.ByteZkSingle

/-!
# The verifier's challenger as oracle computations, with their runs

`P3/ByteZk.lean` gives the sampling of the `v6-zk` challenger against the byte oracle
(`sampleBitsO`, `sampleBaseWithO`, `sampleExt3O`, `grindO`, `powO`). This file adds the
remaining operations a prover performs (several extension samples, the tensor batching schedule,
the proof-of-work check, the query indices) and the runs of all of them against a fixed oracle
`G`: each is the corresponding operation of the challenger `zkChallengerOf sep G`, the challenger
the byte-level verifier runs against `G`.

* `run_sampleExt3O`, `run_sampleExtManyO`, `run_scheduleO`, `run_checkWitnessO`,
  `run_sampleIndicesO`.
* `run_lookupChallengesO`: `β`, `γ` and the state after them, as `Stark.lookupChallenges`.
-/

namespace Cryptix.CertiFRI.Zk.HidingProver

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk

variable (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)

/-- The challenger the byte-level verifier runs against `G`, in the domain `sep`. -/
abbrev chalOf : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest :=
  zkChallengerOf sep G

/-! ## Extension samples -/

theorem run_sampleExt3O (s : ChallengerState) :
    (sampleExt3O sep s).run G = (chalOf sep G).sampleExt s := by
  show _ = ChallengerState.sampleExt3 (zkTranscriptOf sep G) s
  unfold sampleExt3O ChallengerState.sampleExt3 ChallengerState.sampleExt3?
    ChallengerState.sampleBase
  simp only [OracleComp.run_bind, run_sampleBaseWithO]
  cases ChallengerState.sampleBaseWith (zkTranscriptOf sep G) ChallengerState.rejectionFuel s with
  | none => rfl
  | some p =>
    obtain ⟨c0, s₁⟩ := p
    simp only [OracleComp.run_bind, run_sampleBaseWithO]
    cases ChallengerState.sampleBaseWith (zkTranscriptOf sep G) ChallengerState.rejectionFuel
      s₁ with
    | none => rfl
    | some q =>
      obtain ⟨c1, s₂⟩ := q
      simp only [OracleComp.run_bind, run_sampleBaseWithO]
      cases ChallengerState.sampleBaseWith (zkTranscriptOf sep G)
        ChallengerState.rejectionFuel s₂ with
      | none => rfl
      | some r => rfl

/-- `count` extension samples, `Fri.sampleExtMany`, through the oracle. -/
def sampleExtManyO : ℕ → ChallengerState →
    OracleComp ByteAns (List GoldilocksExt3 × ChallengerState)
  | 0, s => .pure ([], s)
  | n + 1, s => (sampleExt3O sep s).bind fun p =>
      (sampleExtManyO n p.2).bind fun q => .pure (p.1 :: q.1, q.2)

theorem run_sampleExtManyO :
    ∀ (n : ℕ) (s : ChallengerState),
      (sampleExtManyO sep n s).run G = sampleExtMany (chalOf sep G) n s
  | 0, _ => rfl
  | n + 1, s => by
    simp only [sampleExtManyO, OracleComp.run_bind, run_sampleExt3O, run_sampleExtManyO n,
      OracleComp.run_pure, sampleExtMany]

/-- The tensor batching schedule, `TensorSchedule.sample`, through the oracle. -/
def scheduleO (s : ChallengerState) (maxWidth maxOpenings : ℕ) :
    OracleComp ByteAns (TensorSchedule GoldilocksExt3 × ChallengerState) :=
  (sampleExtManyO sep (tensorNumChallenges maxWidth) s).bind fun p =>
    (sampleExtManyO sep (tensorNumChallenges maxOpenings) p.2).bind fun q =>
      .pure ({ colChallenges := p.1.toArray
               openChallenges := q.1.toArray
               colWeights := tensorWeights p.1.toArray maxWidth
               openWeights := tensorWeights q.1.toArray maxOpenings }, q.2)

theorem run_scheduleO (s : ChallengerState) (maxWidth maxOpenings : ℕ) :
    (scheduleO sep s maxWidth maxOpenings).run G =
      TensorSchedule.sample (chalOf sep G) s maxWidth maxOpenings := by
  simp only [scheduleO, OracleComp.run_bind, run_sampleExtManyO, OracleComp.run_pure,
    TensorSchedule.sample]

/-! ## The lookup challenges -/

/-- `β` and `γ`, each absorbed after it is squeezed (`Stark.lookupChallenges`), through the
oracle. -/
def lookupChallengesO (s : ChallengerState) :
    OracleComp ByteAns (GoldilocksExt3 × GoldilocksExt3 × ChallengerState) :=
  (sampleExt3O sep s).bind fun b =>
    (sampleExt3O sep (b.2.observe3 (.ext b.1))).bind fun g =>
      .pure (b.1, g.1, g.2.observe3 (.ext g.1))

theorem run_lookupChallengesO (s : ChallengerState) :
    (lookupChallengesO sep s).run G = lookupChallenges (chalOf sep G) s := by
  simp only [lookupChallengesO, OracleComp.run_bind, run_sampleExt3O, OracleComp.run_pure,
    lookupChallenges]
  rfl

/-! ## Proof of work and query indices -/

/-- `Challenger.checkWitness`, through the oracle. -/
def checkWitnessO (s : ChallengerState) (bits : ℕ) (w : Goldilocks) :
    OracleComp ByteAns (Bool × ChallengerState) :=
  if s.exhausted then .pure (false, s)
  else if bits = 0 then .pure (true, s)
  else (sampleBitsO sep (s.observe3 (.base w)) bits).bind fun p =>
    .pure (!p.2.exhausted && (p.1 == 0), p.2)

theorem run_checkWitnessO (s : ChallengerState) (bits : ℕ) (w : Goldilocks) :
    (checkWitnessO sep s bits w).run G = (chalOf sep G).checkWitness s bits w := by
  obtain ⟨input, output, ex⟩ := s
  unfold checkWitnessO Challenger.checkWitness
  cases ex
  · by_cases hb : bits = 0
    · subst hb
      rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, OracleComp.run_bind, run_sampleBitsO,
        OracleComp.run_pure]
      rfl
  · rfl

/-- `Challenger.sampleIndices`, through the oracle. -/
def sampleIndicesO (bits : ℕ) : ℕ → ChallengerState → OracleComp ByteAns (List ℕ)
  | 0, _ => .pure []
  | count + 1, s => (sampleBitsO sep s bits).bind fun p =>
      (sampleIndicesO bits count p.2).bind fun l => .pure (p.1 :: l)

theorem run_sampleIndicesO (bits : ℕ) :
    ∀ (count : ℕ) (s : ChallengerState),
      (sampleIndicesO sep bits count s).run G = (chalOf sep G).sampleIndices bits count s
  | 0, _ => rfl
  | count + 1, s => by
    simp only [sampleIndicesO, OracleComp.run_bind, run_sampleBitsO, run_sampleIndicesO bits count,
      OracleComp.run_pure, Challenger.sampleIndices]
    rfl

/-- **A proof-of-work witness and its check**, through the oracle: the witness `powO` finds,
then the verifier's check of it, which gives the state the transcript continues from. -/
def powCheckO (bits fuel : ℕ) (s : ChallengerState) :
    OracleComp ByteAns (Goldilocks × Bool × ChallengerState) :=
  (powO sep bits fuel s).bind fun w =>
    (checkWitnessO sep s bits w.1).bind fun c => .pure (w.1, c.1, c.2)

theorem run_powCheckO (bits fuel : ℕ) (s : ChallengerState) :
    (powCheckO sep bits fuel s).run G =
      ((powO sep bits fuel s).run G |>.1,
        (chalOf sep G).checkWitness s bits ((powO sep bits fuel s).run G).1) := by
  simp only [powCheckO, OracleComp.run_bind, run_checkWitnessO, OracleComp.run_pure]

end Cryptix.CertiFRI.Zk.HidingProver

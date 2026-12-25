import CryptixProofs.CertiFRI.P3.ByteLinkHybridLogCost

/-!
# The transcript hybrid for an event of the final byte-level log

`prob_byteExperiment_le_of_simulator_log` (`P3/ByteLinkHybridLog.lean`) bounds an event of the
byte-level experiment, which runs the verifier on the adversary's attempt, by an event of the
field-level experiment of the simulated adversary returning the byte-level log. Here the
byte-level side is any computation `adv`, with no verifier run, and the event `Ev` is an
arbitrary event of its result and its final log. The simulation is the same: a simulator for the
trivial verifier (`TranscriptSimulator.forget`) has the state, invariant and step of the given
one, so the field-level event still carries the invariant for the byte-level log, a good
field-level prefix with exactly the coordinates of the coordinate log, and good logs. The loss is
charged at the queries of `adv` alone: `β Q + δ (c · Q)`, `hybridLoss c 0 Q` at 32-byte digests,
and `β Q + δ M` for a weighted count `M` of `adv`.

An event of the final log such as "some attempt whose verification the log answers is accepted
while its extracted witness is invalid" is of this form; the continuation `cont` may read the
byte-level log, so it may select such an attempt from it and run the field-level verifier on it.

## Main results

* `TranscriptSimulator.forget`: the simulator with the trivial verifier and acceptance predicate.
* `prob_le_of_simulator_log_all`: the hybrid for an event of the final byte-level log.
* `prob_le_of_simulator_log_all_cost`: the same, with the field-level bad event charged at a
  weighted count of `adv`.
* `prob_le_hybridLoss_log_all`, `prob_le_hybridLossCost_log_all`: at 32-byte digests.
-/

namespace Cryptix.CertiFRI.P3.ByteLinkHybrid

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle ByteLink ByteTranscript

section Simulator

variable {X' : Type} [DecidableEq X'] {Y' : X' → Type} [∀ x, Fintype (Y' x)]
  [∀ x, Nonempty (Y' x)] {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}
  [∀ x i, Fintype (B x i)] [∀ x i, Nonempty (B x i)]
  {e : ∀ x, Y' x ≃ ∀ i, B x i} {Att : Type} {accepts : (∀ x, Y' x) → Att → Bool}
  {Accepts : Log ByteAns → Att → Prop} {ByteBad : Log ByteAns → Prop} {IdealBad : Log Y' → Prop}
  {c : ℕ}

/-- The simulator `S` for the verifier that accepts every attempt of type `Att'`: the state,
step and invariant of `S`, the acceptance predicate `True`. -/
def TranscriptSimulator.forget (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c)
    (Att' : Type) :
    TranscriptSimulator e (fun _ (_ : Att') => true) (fun _ _ => True) ByteBad IdealBad c where
  σ := S.σ
  init := S.init
  step := S.step
  Inv := S.Inv
  inv_init := S.inv_init
  queryBound := S.queryBound
  fresh := S.fresh
  uniform := S.uniform
  sound _ _ _ _ _ _ _ _ _ _ _ _ := rfl

theorem computesByteVerifier_true (Att' : Type) :
    ComputesByteVerifier (fun _ (_ : Att') => true) 0 fun _ => .pure true :=
  ⟨fun _ _ => rfl, fun _ => queryBound_pure _ 0⟩

theorem queryCost_byteExperiment_true {A : Type} {κ : DomainSep.KeyedInput → ℕ}
    {adv : OracleComp ByteAns A} {M : ℕ} (hM : adv.QueryCost κ M) :
    (byteExperiment (fun _ => .pure true) adv id).QueryCost κ M := by
  unfold byteExperiment
  simp only [pure_bind]
  exact (hM.bind fun _ => queryCost_pure _ 0).mono (by rw [Nat.add_zero])

/-- An event of the result and the log of `adv` is the event "accepted and `Ev`" of the
byte-level experiment of the trivial verifier on the identity attempt. -/
theorem prob_eq_byteExperiment_true {A : Type} (adv : OracleComp ByteAns A)
    (Ev : A → Log ByteAns → Prop) :
    prob (fun a l => Ev a l) adv [] =
      prob (fun out l => out.2 = true ∧ Ev out.1 l)
        (byteExperiment (fun _ => .pure true) adv id) [] := by
  unfold byteExperiment
  simp only [pure_bind]
  rw [prob_bind_pure]
  simp

/-- **The transcript hybrid for an event of the final byte-level log.** For a byte-level
computation `adv` with at most `Q` queries and an event `Ev` of its result and its final log, the
probability of `Ev` is at most the probability that, after the simulated computation returning
the byte-level log, a continuation `cont` that keeps that output ends with a log `L''` such that
the simulation is good on the byte-level log (a state and a coordinate log with the invariant, a
good field-level prefix `L` of `L''` carrying exactly the coordinates of the coordinate log, a
good byte-level log) and `Ev` holds, plus `β Q + δ (c · Q)`. -/
theorem prob_le_of_simulator_log_all
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c) {δ β : ℕ → ℝ}
    (hIdeal : ∀ {γ : Type} (comp : OracleComp Y' γ) (m : ℕ), comp.QueryBound m →
      prob (fun _ l => IdealBad l) comp [] ≤ δ m)
    (hByte : ∀ {γ : Type} (comp : OracleComp ByteAns γ) (m : ℕ), comp.QueryBound m →
      prob (fun _ l => ByteBad l) comp [] ≤ β m)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (Ev : A → Log ByteAns → Prop)
    (cont : A × Log ByteAns → OracleComp Y' ((A × Log ByteAns) × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun a l => Ev a l) adv [] ≤
      prob (fun out L'' =>
          ∃ s l2 L, S.Inv out.1.2 s l2 ∧ CoordsOf e L l2 ∧ KeysIn L l2 ∧ ¬ ByteBad out.1.2 ∧
            ¬ IdealBad L ∧ L <+: L'' ∧ Ev out.1.1 out.1.2)
        (((S.forget A).adversaryLog (fun _ => .pure true) adv id).bind cont) [] +
        (β Q + δ (c * Q)) := by
  have h := prob_byteExperiment_le_of_simulator_log (S.forget A) hIdeal hByte
    (computesByteVerifier_true A) (fun _ _ _ => trivial) adv hadv id (fun l a => Ev a l) cont
    hcont
  rw [Nat.add_zero] at h
  rw [prob_eq_byteExperiment_true]
  refine h.trans (add_le_add (prob_mono (fun out L'' hE => ?_) _ _) le_rfl)
  obtain ⟨-, s, l2, L, hinv, hco, hkeys, hb, hb', hpre, -, -, hEv⟩ := hE
  exact ⟨s, l2, L, hinv, hco, hkeys, hb, hb', hpre, hEv⟩

/-- **The transcript hybrid for an event of the final byte-level log, with a weighted count.**
`prob_le_of_simulator_log_all`, with the field-level bad event charged at a `κ`-cost `M` of
`adv`, for a simulator that answers the byte-level query `x` with at most `κ x` coordinate
queries. -/
theorem prob_le_of_simulator_log_all_cost
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    {δ β : ℕ → ℝ}
    (hIdeal : ∀ {γ : Type} (comp : OracleComp Y' γ) (m : ℕ), comp.QueryBound m →
      prob (fun _ l => IdealBad l) comp [] ≤ δ m)
    (hByte : ∀ {γ : Type} (comp : OracleComp ByteAns γ) (m : ℕ), comp.QueryBound m →
      prob (fun _ l => ByteBad l) comp [] ≤ β m)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    {M : ℕ} (hM : adv.QueryCost κ M)
    (Ev : A → Log ByteAns → Prop)
    (cont : A × Log ByteAns → OracleComp Y' ((A × Log ByteAns) × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun a l => Ev a l) adv [] ≤
      prob (fun out L'' =>
          ∃ s l2 L, S.Inv out.1.2 s l2 ∧ CoordsOf e L l2 ∧ KeysIn L l2 ∧ ¬ ByteBad out.1.2 ∧
            ¬ IdealBad L ∧ L <+: L'' ∧ Ev out.1.1 out.1.2)
        (((S.forget A).adversaryLog (fun _ => .pure true) adv id).bind cont) [] +
        (β Q + δ M) := by
  have h := prob_byteExperiment_le_of_simulator_log_cost (S.forget A) hcost hIdeal hByte
    (computesByteVerifier_true A) (fun _ _ _ => trivial) adv hadv id
    (queryCost_byteExperiment_true hM) (fun l a => Ev a l) cont
    hcont
  rw [Nat.add_zero] at h
  rw [prob_eq_byteExperiment_true]
  refine h.trans (add_le_add (prob_mono (fun out L'' hE => ?_) _ _) le_rfl)
  obtain ⟨-, s, l2, L, hinv, hco, hkeys, hb, hb', hpre, -, -, hEv⟩ := hE
  exact ⟨s, l2, L, hinv, hco, hkeys, hb, hb', hpre, hEv⟩

end Simulator

/-! ## At 32-byte digests -/

section Digest32

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark ByteQueries GoldilocksExt3 IdealCoords

variable {fslots slots width : ℕ}

/-- The transcript hybrid for an event of the final byte-level log at 32-byte digests, with the
loss `hybridLoss c 0 Q`. -/
theorem prob_le_hybridLoss_log_all {Att : Type} {s₀ z₀ : Digest}
    {accepts : (∀ x, IdealAns fslots slots width x) → Att → Bool}
    {Accepts : Log ByteAns → Att → Prop} {c : ℕ}
    (S : IdealSimulator fslots slots width s₀ z₀ accepts Accepts c)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (Ev : A → Log ByteAns → Prop)
    (cont : A × Log ByteAns →
      OracleComp (IdealAns fslots slots width) ((A × Log ByteAns) × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun a l => Ev a l) adv [] ≤
      prob (fun out L'' =>
          ∃ s l2 L, S.Inv out.1.2 s l2 ∧ CoordsOf (idealCoords fslots slots width) L l2 ∧
            KeysIn L l2 ∧ ¬ HybridBad z₀ out.1.2 ∧ ¬ SpongeBad s₀ L ∧ L <+: L'' ∧
            Ev out.1.1 out.1.2)
        (((S.forget A).adversaryLog (fun _ => .pure true) adv id).bind cont) [] +
        hybridLoss c 0 Q := by
  have h := prob_le_of_simulator_log_all S
    (δ := fun n => 1 / 2 ^ 256 * (n : ℝ) * (n + 1) / 2)
    (β := fun n => ((n : ℝ) * (n - 1) + n) / 2 ^ 256)
    (fun comp n hc => prob_spongeBad_le_digest32 s₀ comp n hc)
    (fun comp n hc => prob_hybridBad_le z₀ hc) adv hadv Ev cont hcont
  exact h

/-- The transcript hybrid for an event of the final byte-level log at 32-byte digests, with a
weighted count: the loss `hybridLossCost M Q` for a computation of `κ`-cost `M`. -/
theorem prob_le_hybridLossCost_log_all {Att : Type} {s₀ z₀ : Digest}
    {accepts : (∀ x, IdealAns fslots slots width x) → Att → Bool}
    {Accepts : Log ByteAns → Att → Prop} {c : ℕ}
    (S : IdealSimulator fslots slots width s₀ z₀ accepts Accepts c)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    {M : ℕ} (hM : adv.QueryCost κ M) (Ev : A → Log ByteAns → Prop)
    (cont : A × Log ByteAns →
      OracleComp (IdealAns fslots slots width) ((A × Log ByteAns) × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun a l => Ev a l) adv [] ≤
      prob (fun out L'' =>
          ∃ s l2 L, S.Inv out.1.2 s l2 ∧ CoordsOf (idealCoords fslots slots width) L l2 ∧
            KeysIn L l2 ∧ ¬ HybridBad z₀ out.1.2 ∧ ¬ SpongeBad s₀ L ∧ L <+: L'' ∧
            Ev out.1.1 out.1.2)
        (((S.forget A).adversaryLog (fun _ => .pure true) adv id).bind cont) [] +
        hybridLossCost M Q := by
  have h := prob_le_of_simulator_log_all_cost S hcost
    (δ := fun n => 1 / 2 ^ 256 * (n : ℝ) * (n + 1) / 2)
    (β := fun n => ((n : ℝ) * (n - 1) + n) / 2 ^ 256)
    (fun comp n hc => prob_spongeBad_le_digest32 s₀ comp n hc)
    (fun comp n hc => prob_hybridBad_le z₀ hc) adv hadv hM Ev cont hcont
  exact h

end Digest32

end Cryptix.CertiFRI.P3.ByteLinkHybrid

import CryptixProofs.CertiFRI.P3.ByteLinkHybrid
import CryptixProofs.CertiFRI.Theory.Oracle.QueryCount
import CryptixProofs.CertiFRI.Theory.Oracle.SplitKeys

/-!
# The transcript hybrid with the byte-level log

`prob_byteExperiment_le_of_simulator` (`P3/ByteLinkHybrid.lean`) bounds an event of the attempt
of the byte-level experiment by an event of the attempt of the field-level one. Here the
simulated adversary also returns the byte-level log of the simulated experiment
(`TranscriptSimulator.adversaryLog`), so that both events may depend on it, and the field-level
event exposes what the simulation knows about the run:

* a state `s` and a coordinate log `l2` with the invariant `S.Inv` for the byte-level log;
* a field-level log `L`, a prefix of the final one, from which every coordinate answer of `l2`
  is read off (`CoordsOf`) and every query of which has a coordinate in `l2` (`KeysIn`);
* neither log bad, and the byte-level check (`Accepts`) and the byte-level verifier
  (`VerifierAccepts`) accept the attempt on the byte-level log.

The loss is the same: `β (Q + N) + δ (c · (Q + N))`, and `hybridLoss c N Q` at 32-byte digests
(`prob_byteExperiment_le_hybridLoss_log`).
-/

namespace Cryptix.CertiFRI.P3.ByteLinkHybrid

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle ByteLink ByteTranscript

section Simulator

variable {X' : Type} [DecidableEq X'] {Y' : X' → Type} [∀ x, Fintype (Y' x)]
  [∀ x, Nonempty (Y' x)] {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}
  [∀ x i, Fintype (B x i)] [∀ x i, Nonempty (B x i)]

variable {e : ∀ x, Y' x ≃ ∀ i, B x i} {Att : Type} {accepts : (∀ x, Y' x) → Att → Bool}
  {Accepts : Log ByteAns → Att → Prop} {ByteBad : Log ByteAns → Prop} {IdealBad : Log Y' → Prop}
  {c : ℕ}

/-- The field-level adversary of a transcript simulator that also returns the byte-level log:
the byte-level experiment, simulated on the coordinate oracle and run on the field-level oracle
(`merge`), returning the byte-level adversary's output and the simulated byte-level log. -/
def TranscriptSimulator.adversaryLog
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c)
    {A : Type} (verifyM : Att → OracleComp ByteAns Bool) (adv : OracleComp ByteAns A)
    (attempt : A → Att) : OracleComp Y' (A × Log ByteAns) :=
  (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))).bind
    fun p => .pure (p.1.1, p.2.2)

omit [∀ x, Nonempty (Y' x)] [∀ x, Fintype (Y' x)] [∀ x i, Nonempty (B x i)] in
theorem TranscriptSimulator.queryBound_adversaryLog
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c)
    {A : Type} {verifyM : Att → OracleComp ByteAns Bool} {N : ℕ}
    (hv : ∀ a, (verifyM a).QueryBound N) {adv : OracleComp ByteAns A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → Att) :
    (S.adversaryLog verifyM adv attempt).QueryBound (c * (Q + N)) := by
  have h := queryBound_simulate (queryBound_memo S.queryBound) _ _ (S.init, [])
    (queryBound_byteExperiment hv hadv attempt)
  rw [Nat.mul_comm] at h
  exact ((queryBound_merge e _ _ h).bind fun _ => queryBound_pure _ 0).mono (by rw [Nat.add_zero])

omit [∀ x, Nonempty (Y' x)] [∀ x, Fintype (Y' x)] [∀ x i, Nonempty (B x i)] in
/-- **The queries of a kind of the simulated adversary returning the log**: at most `c_sq` per
query of the byte-level experiment, when the step of the simulator makes at most `c_sq`
coordinate queries of queries of that kind. -/
theorem TranscriptSimulator.queryBoundOn_adversaryLog
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c) {P : X' → Prop} {csq : ℕ}
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => P p.1) csq)
    {A : Type} {verifyM : Att → OracleComp ByteAns Bool} {N : ℕ}
    (hv : ∀ a, (verifyM a).QueryBound N) {adv : OracleComp ByteAns A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → Att) :
    (S.adversaryLog verifyM adv attempt).QueryBoundOn P (csq * (Q + N)) := by
  have h := queryBoundOn_simulate (queryBoundOn_memo hsq) _ _ (S.init, [])
    (queryBound_byteExperiment hv hadv attempt)
  rw [Nat.mul_comm] at h
  exact ((queryBoundOn_merge e _ _ h).bind fun _ => queryBoundOn_pure _ 0).mono
    (by rw [Nat.add_zero])

/-- **The transcript hybrid, with the byte-level log.** For a byte-level adversary with at most
`Q` queries and a computation `verifyM` of the byte-level verifier `V` with at most `N`, whose
accepting runs from a log without new queries satisfy `Accepts` (`hfaith`), the event that the
byte-level verifier accepts an attempt with property `E` of the byte-level log and the attempt
has at most the probability that, after the simulated adversary returning the byte-level log, a
continuation `cont` that keeps that output ends with a log that some oracle agreeing with it
makes the field-level verifier accept the attempt, and the simulation is good on that byte-level
log: a state and a coordinate log with the invariant, a good field-level prefix `L` of the final
log carrying exactly the coordinates of the coordinate log (`CoordsOf`, `KeysIn`), a good
byte-level log, acceptance by `Accepts` and by `V`, and `E`. The loss is `β (Q + N)` and
`δ (c · (Q + N))`, bounds on `ByteBad` and `IdealBad`. -/
theorem prob_byteExperiment_le_of_simulator_log
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c) {δ β : ℕ → ℝ}
    (hIdeal : ∀ {γ : Type} (comp : OracleComp Y' γ) (m : ℕ), comp.QueryBound m →
      prob (fun _ l => IdealBad l) comp [] ≤ δ m)
    (hByte : ∀ {γ : Type} (comp : OracleComp ByteAns γ) (m : ℕ), comp.QueryBound m →
      prob (fun _ l => ByteBad l) comp [] ≤ β m)
    {V : (DomainSep.KeyedInput → Digest) → Att → Bool} {verifyM : Att → OracleComp ByteAns Bool}
    {N : ℕ} (hv : ComputesByteVerifier V N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Att) (E : Log ByteAns → Att → Prop)
    (cont : A × Log ByteAns → OracleComp Y' ((A × Log ByteAns) × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun out l => out.2 = true ∧ E l (attempt out.1)) (byteExperiment verifyM adv attempt) [] ≤
      prob (fun out L'' =>
          (∃ f : ∀ x, Y' x, (∀ x y, L''.dlookup x = some y → f x = y) ∧
            accepts f (attempt out.1.1) = true) ∧
          ∃ s l2 L, S.Inv out.1.2 s l2 ∧ CoordsOf e L l2 ∧ KeysIn L l2 ∧ ¬ ByteBad out.1.2 ∧
            ¬ IdealBad L ∧ L <+: L'' ∧ Accepts out.1.2 (attempt out.1.1) ∧
            VerifierAccepts V out.1.2 (attempt out.1.1) ∧ E out.1.2 (attempt out.1.1))
        ((S.adversaryLog verifyM adv attempt).bind cont) [] +
        (β (Q + N) + δ (c * (Q + N))) := by
  classical
  have hexpQ := queryBound_byteExperiment hv.queryBound hadv attempt
  have hS := S.simInv
  have hsimQ : (simulate (memo S.step) (byteExperiment verifyM adv attempt)
      (S.init, [])).QueryBound (c * (Q + N)) := by
    have := queryBound_simulate (queryBound_memo S.queryBound) _ _ (S.init, []) hexpQ
    rwa [Nat.mul_comm] at this
  have hMQ := queryBound_merge e _ _ hsimQ
  have h1 := prob_le_prob_and_not_add (fun out (l : Log ByteAns) => out.2 = true ∧
    E l (attempt out.1)) (fun _ l => ByteBad l) (byteExperiment verifyM adv attempt) []
  have h2 : prob (fun out l => (out.2 = true ∧ E l (attempt out.1)) ∧ ¬ ByteBad l)
      (byteExperiment verifyM adv attempt) [] =
      prob (fun p _ => (p.1.2 = true ∧ E p.2.2 (attempt p.1.1)) ∧ ¬ ByteBad p.2.2)
        (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, [])) [] :=
    (prob_simulate hS _ _ (fun a l s l' h => by rw [h.1]) _ [] (S.init, []) []
      ⟨rfl, S.inv_init⟩).symm
  have h3 := prob_merge e (fun p => (p.1.2 = true ∧ E p.2.2 (attempt p.1.1)) ∧ ¬ ByteBad p.2.2)
    (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))
  have h4 := prob_le_prob_and_not_add
    (fun p (_ : Log Y') => (p.1.2 = true ∧ E p.2.2 (attempt p.1.1)) ∧ ¬ ByteBad p.2.2)
    (fun _ L => IdealBad L)
    (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))) []
  have h5 : prob (fun p L => ((p.1.2 = true ∧ E p.2.2 (attempt p.1.1)) ∧ ¬ ByteBad p.2.2) ∧
        ¬ IdealBad L)
      (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))) [] ≤
      prob (fun out L'' =>
          (∃ f : ∀ x, Y' x, (∀ x y, L''.dlookup x = some y → f x = y) ∧
            accepts f (attempt out.1.1) = true) ∧
          ∃ s l2 L, S.Inv out.1.2 s l2 ∧ CoordsOf e L l2 ∧ KeysIn L l2 ∧ ¬ ByteBad out.1.2 ∧
            ¬ IdealBad L ∧ L <+: L'' ∧ Accepts out.1.2 (attempt out.1.1) ∧
            VerifierAccepts V out.1.2 (attempt out.1.1) ∧ E out.1.2 (attempt out.1.1))
        ((S.adversaryLog verifyM adv attempt).bind cont) [] := by
    have hexp : (S.adversaryLog verifyM adv attempt).bind cont =
        (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt)
          (S.init, []))).bind fun p => cont (p.1.1, p.2.2) := by
      unfold TranscriptSimulator.adversaryLog
      rw [bind_assoc]
      rfl
    rw [hexp, prob_bind]
    refine expect_mono_of_outcome fun p L hp => ?_
    split_ifs with hG
    · obtain ⟨⟨hEv, hbB⟩, hbI⟩ := hG
      obtain ⟨l2, hl2, hco, hkeys⟩ :=
        Outcome.of_merge_keys e _ [] [] p L (coordsOf_nil e) keysIn_nil hp
      obtain ⟨l, hl, hl', hinv⟩ := Outcome.of_simulate hS _ [] (S.init, []) [] p.1 p.2 l2
        ⟨rfl, S.inv_init⟩ hl2
      subst hl'
      have hver := byteExperiment_verify_outcome hl
      rw [hEv.1] at hver
      have hacc := hfaith _ _ hver
      have hVA := verifierAccepts_of_outcome hv _ _ hver
      refine (prob_eq_one_of_outcome fun b L'' hb => ?_).ge
      rw [hcont _ _ _ _ hb]
      refine ⟨⟨L''.toFun fun _ => Classical.ofNonempty, fun x y hxy => Log.toFun_of_dlookup _ hxy,
        S.sound _ p.2.1 l2 L (attempt p.1.1) hinv hco hbB hbI hacc _ fun x y hxy => ?_⟩,
        p.2.1, l2, L, ?_⟩
      · exact Log.toFun_of_dlookup _ (dlookup_of_prefix hxy hb.prefix)
      · exact ⟨hinv, hco, hkeys, hbB, hbI, hb.prefix, hacc, hVA, hEv.2⟩
    · exact prob_nonneg _ _ _
  have h6 := hIdeal _ _ hMQ
  have h7 := hByte _ _ hexpQ
  rw [h2, ← h3] at h1
  linarith

end Simulator

/-! ## At 32-byte digests -/

section Links

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark ByteQueries GoldilocksExt3 IdealCoords

variable {fslots slots width : ℕ}

/-- The transcript hybrid with the byte-level log at 32-byte digests, with the loss
`hybridLoss`. -/
theorem prob_byteExperiment_le_hybridLoss_log {Att : Type} {s₀ z₀ : Digest}
    {accepts : (∀ x, IdealAns fslots slots width x) → Att → Bool}
    {Accepts : Log ByteAns → Att → Prop} {c : ℕ}
    (S : IdealSimulator fslots slots width s₀ z₀ accepts Accepts c)
    {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
    {verifyM : Att → OracleComp ByteAns Bool} {N : ℕ} (hv : ComputesByteVerifier V N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Att) (E : Log ByteAns → Att → Prop)
    (cont : A × Log ByteAns →
      OracleComp (IdealAns fslots slots width) ((A × Log ByteAns) × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun out l => out.2 = true ∧ E l (attempt out.1)) (byteExperiment verifyM adv attempt) [] ≤
      prob (fun out L'' =>
          (∃ f : ∀ x, IdealAns fslots slots width x,
            (∀ x y, L''.dlookup x = some y → f x = y) ∧ accepts f (attempt out.1.1) = true) ∧
          ∃ s l2 L, S.Inv out.1.2 s l2 ∧ CoordsOf (idealCoords fslots slots width) L l2 ∧
            KeysIn L l2 ∧ ¬ HybridBad z₀ out.1.2 ∧ ¬ SpongeBad s₀ L ∧ L <+: L'' ∧
            Accepts out.1.2 (attempt out.1.1) ∧ VerifierAccepts V out.1.2 (attempt out.1.1) ∧
            E out.1.2 (attempt out.1.1))
        ((S.adversaryLog verifyM adv attempt).bind cont) [] + hybridLoss c N Q := by
  have h := prob_byteExperiment_le_of_simulator_log S
    (δ := fun n => 1 / 2 ^ 256 * (n : ℝ) * (n + 1) / 2)
    (β := fun n => ((n : ℝ) * (n - 1) + n) / 2 ^ 256)
    (fun comp n hc => prob_spongeBad_le_digest32 s₀ comp n hc)
    (fun comp n hc => prob_hybridBad_le z₀ hc) hv hfaith adv hadv attempt E cont hcont
  exact h

end Links

end Cryptix.CertiFRI.P3.ByteLinkHybrid

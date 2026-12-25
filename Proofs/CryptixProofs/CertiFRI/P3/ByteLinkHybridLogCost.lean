import CryptixProofs.CertiFRI.P3.ByteLinkHybridLog
import CryptixProofs.CertiFRI.P3.ByteLinkHybridCost

/-!
# The transcript hybrid with the byte-level log, with a weighted count

`prob_byteExperiment_le_of_simulator_log` (`P3/ByteLinkHybridLog.lean`) charges the field-level
bad event at `c · (Q + N)` field-level queries. As in `P3/ByteLinkHybridCost.lean`, a weight `κ`
with `(S.step s l x).QueryBound (κ x)` and a `κ`-cost `M` of the byte-level experiment bound the
field-level queries of the simulated adversary returning the log by `M`
(`TranscriptSimulator.queryBound_adversaryLog_of_cost`), and the field-level bad event is charged
at `M` (`prob_byteExperiment_le_of_simulator_log_cost`). The byte-level bad event is still charged
at the `Q + N` byte-level queries. The counts of queries of a kind
(`TranscriptSimulator.queryBoundOn_adversaryLog`) concern the same simulated adversary and are
unchanged.

## Main results

* `TranscriptSimulator.queryBound_adversaryLog_of_cost`: the simulated adversary returning the
  log makes at most `M` field-level queries.
* `prob_byteExperiment_le_of_simulator_log_cost`: the hybrid with the log, with the field-level bad
  event charged at `M`.
* `prob_byteExperiment_le_hybridLossCost_log`: the hybrid with the log at 32-byte digests, with
  the loss `hybridLossCost M (Q + N)`.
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

omit [∀ x, Nonempty (Y' x)] [∀ x, Fintype (Y' x)] [∀ x i, Nonempty (B x i)] in
/-- **The field-level queries of the simulated adversary returning the log, from a weighted
count**: when the simulator answers the byte-level query `x` with at most `κ x` coordinate
queries, a byte-level experiment of `κ`-cost `M` is simulated with at most `M` field-level
queries. -/
theorem TranscriptSimulator.queryBound_adversaryLog_of_cost
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    {A : Type} {verifyM : Att → OracleComp ByteAns Bool} {adv : OracleComp ByteAns A}
    (attempt : A → Att) {M : ℕ} (hM : (byteExperiment verifyM adv attempt).QueryCost κ M) :
    (S.adversaryLog verifyM adv attempt).QueryBound M := by
  have h := queryBound_simulate_of_cost (queryBound_memo_of_cost hcost) _ _ (S.init, []) hM
  exact ((queryBound_merge e _ _ h).bind fun _ => queryBound_pure _ 0).mono (by rw [Nat.add_zero])

/-- **The transcript hybrid with the byte-level log, with a weighted count.**
`prob_byteExperiment_le_of_simulator_log`, with the field-level bad event charged at the `κ`-cost
`M` of the byte-level experiment, for a simulator that answers the byte-level query `x` with at
most `κ x` coordinate queries. -/
theorem prob_byteExperiment_le_of_simulator_log_cost
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    {δ β : ℕ → ℝ}
    (hIdeal : ∀ {γ : Type} (comp : OracleComp Y' γ) (m : ℕ), comp.QueryBound m →
      prob (fun _ l => IdealBad l) comp [] ≤ δ m)
    (hByte : ∀ {γ : Type} (comp : OracleComp ByteAns γ) (m : ℕ), comp.QueryBound m →
      prob (fun _ l => ByteBad l) comp [] ≤ β m)
    {V : (DomainSep.KeyedInput → Digest) → Att → Bool} {verifyM : Att → OracleComp ByteAns Bool}
    {N : ℕ} (hv : ComputesByteVerifier V N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Att) {M : ℕ} (hM : (byteExperiment verifyM adv attempt).QueryCost κ M)
    (E : Log ByteAns → Att → Prop)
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
        (β (Q + N) + δ M) := by
  classical
  have hexpQ := queryBound_byteExperiment hv.queryBound hadv attempt
  have hS := S.simInv
  have hsimQ : (simulate (memo S.step) (byteExperiment verifyM adv attempt)
      (S.init, [])).QueryBound M :=
    queryBound_simulate_of_cost (queryBound_memo_of_cost hcost) _ _ (S.init, []) hM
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

section Digest32

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark ByteQueries GoldilocksExt3 IdealCoords

variable {fslots slots width : ℕ}

/-- **The transcript hybrid with the byte-level log at 32-byte digests, with a weighted count**:
the loss `hybridLossCost M (Q + N)` for a byte-level experiment of `κ`-cost `M`. -/
theorem prob_byteExperiment_le_hybridLossCost_log {Att : Type} {s₀ z₀ : Digest}
    {accepts : (∀ x, IdealAns fslots slots width x) → Att → Bool}
    {Accepts : Log ByteAns → Att → Prop} {c : ℕ}
    (S : IdealSimulator fslots slots width s₀ z₀ accepts Accepts c)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
    {verifyM : Att → OracleComp ByteAns Bool} {N : ℕ} (hv : ComputesByteVerifier V N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Att) {M : ℕ} (hM : (byteExperiment verifyM adv attempt).QueryCost κ M)
    (E : Log ByteAns → Att → Prop)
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
        ((S.adversaryLog verifyM adv attempt).bind cont) [] + hybridLossCost M (Q + N) := by
  have h := prob_byteExperiment_le_of_simulator_log_cost S hcost
    (δ := fun n => 1 / 2 ^ 256 * (n : ℝ) * (n + 1) / 2)
    (β := fun n => ((n : ℝ) * (n - 1) + n) / 2 ^ 256)
    (fun comp n hc => prob_spongeBad_le_digest32 s₀ comp n hc)
    (fun comp n hc => prob_hybridBad_le z₀ hc) hv hfaith adv hadv attempt hM E cont hcont
  exact h

end Digest32

end Cryptix.CertiFRI.P3.ByteLinkHybrid

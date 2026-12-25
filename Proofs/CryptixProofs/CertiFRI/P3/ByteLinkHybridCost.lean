import CryptixProofs.CertiFRI.P3.ByteLinkHybrid
import CryptixProofs.CertiFRI.Theory.Oracle.QueryCost

/-!
# The transcript hybrid with a weighted count of the byte-level queries

`prob_byteExperiment_le_of_simulator` (`P3/ByteLinkHybrid.lean`) charges the field-level bad
event at `c · (Q + N)` field-level queries, `c` the largest number of coordinate queries the
simulator spends on one byte-level query. When that number varies from query to query, a weight
`κ` with `(S.step s l x).QueryBound (κ x)` and a `κ`-cost `M` of the byte-level experiment
(`Theory/Oracle/QueryCost.lean`) bound the field-level queries of the simulated adversary by `M`
(`TranscriptSimulator.queryBound_adversary_of_cost`), and the field-level bad event is charged at
`M` (`prob_byteExperiment_le_of_simulator_cost`). Nothing else changes: the simulation is the
same, and the byte-level bad event is still charged at the `Q + N` byte-level queries.

These statements are generic in the simulator, the verifier and the oracle; any byte-level link
built on `TranscriptSimulator` obtains its weighted form by replacing
`TranscriptSimulator.queryBound_adversary` with `TranscriptSimulator.queryBound_adversary_of_cost`
and `prob_byteExperiment_le_hybridLoss` with `prob_byteExperiment_le_hybridLossCost`.

## Main results

* `queryCost_byteExperiment`: costs add over the adversary and the verifier.
* `TranscriptSimulator.queryBound_adversary_of_cost`: the simulated adversary makes at most `M`
  field-level queries.
* `prob_byteExperiment_le_of_simulator_cost`: the hybrid, with the field-level bad event charged
  at `M`.
* `hybridLossCost M n`: `(n (n - 1) + n) / 2 ^ 256 + M (M + 1) / 2 ^ 257`;
  `hybridLoss c N Q = hybridLossCost (c (Q + N)) (Q + N)` (`hybridLoss_eq_cost`).
* `prob_byteExperiment_le_hybridLossCost`: the hybrid at 32-byte digests with the loss
  `hybridLossCost M (Q + N)`.
-/

namespace Cryptix.CertiFRI.P3.ByteLinkHybrid

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle ByteLink ByteTranscript

/-- **Costs add over the byte-level experiment**: the adversary, then the verifier. -/
theorem queryCost_byteExperiment {A Att : Type} {κ : DomainSep.KeyedInput → ℕ}
    {verifyM : Att → OracleComp ByteAns Bool} {Mv Ma : ℕ}
    (hv : ∀ a, (verifyM a).QueryCost κ Mv) {adv : OracleComp ByteAns A}
    (hadv : adv.QueryCost κ Ma) (attempt : A → Att) :
    (byteExperiment verifyM adv attempt).QueryCost κ (Ma + Mv) :=
  (hadv.bind fun a => (hv (attempt a)).bind fun _ => queryCost_pure _ 0).mono (by omega)

section Simulator

variable {X' : Type} [DecidableEq X'] {Y' : X' → Type} [∀ x, Fintype (Y' x)]
  [∀ x, Nonempty (Y' x)] {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}
  [∀ x i, Fintype (B x i)] [∀ x i, Nonempty (B x i)]
  {e : ∀ x, Y' x ≃ ∀ i, B x i} {Att : Type} {accepts : (∀ x, Y' x) → Att → Bool}
  {Accepts : Log ByteAns → Att → Prop} {ByteBad : Log ByteAns → Prop} {IdealBad : Log Y' → Prop}
  {c : ℕ}

omit [∀ x, Nonempty (Y' x)] [∀ x, Fintype (Y' x)] [∀ x i, Nonempty (B x i)] in
/-- **The field-level queries of the simulated adversary, from a weighted count**: when the
simulator answers the byte-level query `x` with at most `κ x` coordinate queries, a byte-level
experiment of `κ`-cost `M` is simulated with at most `M` field-level queries. -/
theorem TranscriptSimulator.queryBound_adversary_of_cost
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    {A : Type} {verifyM : Att → OracleComp ByteAns Bool} {adv : OracleComp ByteAns A}
    (attempt : A → Att) {M : ℕ} (hM : (byteExperiment verifyM adv attempt).QueryCost κ M) :
    (S.adversary verifyM adv attempt).QueryBound M := by
  have h := queryBound_simulate_of_cost (queryBound_memo_of_cost hcost) _ _ (S.init, []) hM
  exact ((queryBound_merge e _ _ h).bind fun _ => queryBound_pure _ 0).mono (by rw [Nat.add_zero])

/-- **The transcript hybrid, with a weighted count.** `prob_byteExperiment_le_of_simulator`, with
the field-level bad event charged at the `κ`-cost `M` of the byte-level experiment, for a
simulator that answers the byte-level query `x` with at most `κ x` coordinate queries. -/
theorem prob_byteExperiment_le_of_simulator_cost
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
    (E E' : Att → Prop) (hE : ∀ G a, V G a = true → E a → E' a)
    (cont : A → OracleComp Y' (A × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun out _ => out.2 = true ∧ E (attempt out.1)) (byteExperiment verifyM adv attempt) [] ≤
      prob (fun out L => (∃ f : ∀ x, Y' x, (∀ x y, L.dlookup x = some y → f x = y) ∧
            accepts f (attempt out.1) = true) ∧ E' (attempt out.1))
          ((S.adversary verifyM adv attempt).bind cont) [] +
        (β (Q + N) + δ M) := by
  classical
  have hexpQ := queryBound_byteExperiment hv.queryBound hadv attempt
  have hS := S.simInv
  have hsimQ : (simulate (memo S.step) (byteExperiment verifyM adv attempt)
      (S.init, [])).QueryBound M :=
    queryBound_simulate_of_cost (queryBound_memo_of_cost hcost) _ _ (S.init, []) hM
  have hMQ := queryBound_merge e _ _ hsimQ
  have h1 := prob_le_prob_and_not_add (fun out (_ : Log ByteAns) => out.2 = true ∧
    E (attempt out.1)) (fun _ l => ByteBad l) (byteExperiment verifyM adv attempt) []
  have h2 : prob (fun out l => (out.2 = true ∧ E (attempt out.1)) ∧ ¬ ByteBad l)
      (byteExperiment verifyM adv attempt) [] =
      prob (fun p _ => (p.1.2 = true ∧ E (attempt p.1.1)) ∧ ¬ ByteBad p.2.2)
        (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, [])) [] :=
    (prob_simulate hS _ _ (fun a l s l' h => by rw [h.1]) _ [] (S.init, []) []
      ⟨rfl, S.inv_init⟩).symm
  have h3 := prob_merge e (fun p => (p.1.2 = true ∧ E (attempt p.1.1)) ∧ ¬ ByteBad p.2.2)
    (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))
  have h4 := prob_le_prob_and_not_add
    (fun p (_ : Log Y') => (p.1.2 = true ∧ E (attempt p.1.1)) ∧ ¬ ByteBad p.2.2)
    (fun _ L => IdealBad L)
    (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))) []
  have h5 : prob (fun p L => ((p.1.2 = true ∧ E (attempt p.1.1)) ∧ ¬ ByteBad p.2.2) ∧
        ¬ IdealBad L)
      (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))) [] ≤
      prob (fun out L => (∃ f : ∀ x, Y' x, (∀ x y, L.dlookup x = some y → f x = y) ∧
            accepts f (attempt out.1) = true) ∧ E' (attempt out.1))
          ((S.adversary verifyM adv attempt).bind cont) [] := by
    have hexp : (S.adversary verifyM adv attempt).bind cont =
        (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt)
          (S.init, []))).bind fun p => cont p.1.1 := by
      unfold TranscriptSimulator.adversary
      rw [bind_assoc]
      rfl
    rw [hexp, prob_bind]
    refine expect_mono_of_outcome fun p L hp => ?_
    split_ifs with hG
    · obtain ⟨⟨hEv, hbB⟩, hbI⟩ := hG
      obtain ⟨l2, hl2, hco⟩ := Outcome.of_merge e _ [] [] p L (coordsOf_nil e) hp
      obtain ⟨l, hl, hl', hinv⟩ := Outcome.of_simulate hS _ [] (S.init, []) [] p.1 p.2 l2
        ⟨rfl, S.inv_init⟩ hl2
      rw [hl'] at hbB
      have hver := byteExperiment_verify_outcome hl
      rw [hEv.1] at hver
      have hacc := hfaith _ _ hver
      have hV : V (l.toFun keyedDigest) (attempt p.1.1) = true := by
        rw [← byteExperiment_accepts hv adv attempt hl _ fun x y hxy =>
          Log.toFun_of_dlookup _ hxy]
        exact hEv.1
      refine (prob_eq_one_of_outcome fun b L'' hb => ?_).ge
      rw [hcont _ _ _ _ hb]
      refine ⟨⟨L''.toFun fun _ => Classical.ofNonempty, fun x y hxy => Log.toFun_of_dlookup _ hxy,
        S.sound l p.2.1 l2 L (attempt p.1.1) hinv hco hbB hbI hacc _ fun x y hxy => ?_⟩,
        hE _ _ hV hEv.2⟩
      exact Log.toFun_of_dlookup _ (dlookup_of_prefix hxy hb.prefix)
    · exact prob_nonneg _ _ _
  have h6 := hIdeal _ _ hMQ
  have h7 := hByte _ _ hexpQ
  rw [h2, ← h3] at h1
  linarith

end Simulator

/-! ## At 32-byte digests -/

section Digest32

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark ByteQueries GoldilocksExt3 IdealCoords

/-- The loss of the transcript hybrid with 32-byte digests, for `n` byte-level queries and `M`
field-level queries: a bad byte-level log, at most `(n (n - 1) + n) / 2 ^ 256`, and a bad
field-level log, at most `M (M + 1) / 2 ^ 257`. -/
noncomputable def hybridLossCost (M n : ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1) + n) / 2 ^ 256 + 1 / 2 ^ 256 * (M : ℝ) * ((M : ℝ) + 1) / 2

theorem hybridLoss_eq_cost (c N Q : ℕ) :
    hybridLoss c N Q = hybridLossCost (hybridQueries c N Q) (Q + N) := rfl

theorem hybridLossCost_nonneg (M n : ℕ) : 0 ≤ hybridLossCost M n := by
  unfold hybridLossCost
  have h₁ : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) + n := by
    rcases n with _ | n
    · simp
    · push_cast
      nlinarith
  exact add_nonneg (div_nonneg h₁ (by positivity)) (by positivity)

/-- `hybridLossCost` is monotone in the field-level count. -/
theorem hybridLossCost_mono {M M' : ℕ} (h : M ≤ M') (n : ℕ) :
    hybridLossCost M n ≤ hybridLossCost M' n := by
  unfold hybridLossCost
  have hM : (M : ℝ) ≤ M' := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  gcongr

variable {fslots slots width : ℕ}

/-- **The transcript hybrid at 32-byte digests, with a weighted count**: the loss
`hybridLossCost M (Q + N)` for a byte-level experiment of `κ`-cost `M`. -/
theorem prob_byteExperiment_le_hybridLossCost {Att : Type} {s₀ z₀ : Digest}
    {accepts : (∀ x, IdealAns fslots slots width x) → Att → Bool}
    {Accepts : Log ByteAns → Att → Prop} {c : ℕ}
    (S : IdealSimulator fslots slots width s₀ z₀ accepts Accepts c)
    {κ : DomainSep.KeyedInput → ℕ} (hcost : ∀ s l x, (S.step s l x).QueryBound (κ x))
    {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
    {verifyM : Att → OracleComp ByteAns Bool} {N : ℕ} (hv : ComputesByteVerifier V N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Att) {M : ℕ} (hM : (byteExperiment verifyM adv attempt).QueryCost κ M)
    (E E' : Att → Prop) (hE : ∀ G a, V G a = true → E a → E' a)
    (cont : A → OracleComp (IdealAns fslots slots width) (A × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun out _ => out.2 = true ∧ E (attempt out.1)) (byteExperiment verifyM adv attempt) [] ≤
      prob (fun out l => (∃ f : ∀ x, IdealAns fslots slots width x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧ accepts f (attempt out.1) = true) ∧
            E' (attempt out.1))
          ((S.adversary verifyM adv attempt).bind cont) [] + hybridLossCost M (Q + N) := by
  have h := prob_byteExperiment_le_of_simulator_cost S hcost
    (δ := fun n => 1 / 2 ^ 256 * (n : ℝ) * (n + 1) / 2)
    (β := fun n => ((n : ℝ) * (n - 1) + n) / 2 ^ 256)
    (fun comp n hc => prob_spongeBad_le_digest32 s₀ comp n hc)
    (fun comp n hc => prob_hybridBad_le z₀ hc) hv hfaith adv hadv attempt hM E E' hE cont hcont
  exact h

end Digest32

end Cryptix.CertiFRI.P3.ByteLinkHybrid

import CryptixProofs.CertiFRI.Theory.Oracle.Program

/-!
# Privacy after an adaptively chosen setup

The setup and first adversarial phase share a random-oracle log. A digest sampled
in that phase can select the relation, prover, simulator and their randomness
types. The bound is uniform over its outcomes and charges the prefix once.
-/

namespace Cryptix.CertiFRI.Oracle.Program

open OracleComp

variable {X : Type*} {Y : X → Type*} [DecidableEq X] [∀ x, Fintype (Y x)]
  [∀ x, Nonempty (Y x)]

section Local

variable {S Wt Pf R R' : Type*} [Fintype R] [Fintype R']

/-- Privacy for a verifier continuing from any known prefix of at most `M` entries.
The real prover uses that prefix; the simulator programs the same oracle after it. -/
def PrivateAfter (Rel : S → Wt → Prop) (prove : S → Wt → R → OracleComp Y Pf)
    (sim : S → R' → Pf × Log Y) (M Q2 : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ s w, Rel s w → ∀ l : Log Y, l.keys.length ≤ M →
    ∀ A : Pf → OracleComp Y Bool, (∀ π, (A π).QueryBound Q2) →
      |avg (fun r => expect accept ((prove s w r).bind A) l) -
        avg (fun r' => expect accept (A (sim s r').1) (l ++ (sim s r').2))| ≤ ε

/-- A prefix contributes its length times the probabilities of hitting a real or
programmed entry, even when the distinguisher already knows the prefix. -/
theorem privateAfter_of_hvzkRom (Rel : S → Wt → Prop)
    (prove : S → Wt → R → OracleComp Y Pf) (sim : S → R' → Pf × Log Y)
    (M Q2 : ℕ) {εhvzk δP δS : ℝ} (hzk : HvzkRom Rel prove sim Q2 εhvzk)
    (hP : ProverUnpredictable Rel prove δP) (hS : SimUnpredictable Rel sim δS)
    (hε : 0 ≤ εhvzk) (hδP : 0 ≤ δP) (hδS : 0 ≤ δS) :
    PrivateAfter Rel prove sim M Q2 (εhvzk + M * (δP + δS)) := by
  refine ⟨by positivity, ?_⟩
  intro s w hR l hlen A hA
  let D : Pf → OracleComp Y Bool := fun π => absorb l (A π)
  have hD : ∀ π, (D π).QueryBound Q2 := fun π => queryBound_absorb l (hA π)
  -- The honest side: real run versus honest view followed by `D`.
  have hreal : |avg (fun r => expect accept ((prove s w r).bind A) l) -
      avg (fun r => expect (fun π P => expect accept (D π) P) (prove s w r) [])| ≤ M * δP := by
    refine (abs_avg_sub_le_avg _ _).trans ?_
    have hpt : ∀ r, |expect accept ((prove s w r).bind A) l -
        expect (fun π P => expect accept (D π) P) (prove s w r) []| ≤
        (l.keys.map fun x => prob (fun _ P => x ∈ P.keys) (prove s w r) []).sum := by
      intro r
      rw [expect_bind]
      have h := abs_expect_append_sub_le (f := fun π L => expect accept (A π) L)
        (g := fun π P => expect accept (D π) P)
        (fun _ _ => expect_nonneg_of accept_nonneg _ _)
        (fun _ _ => expect_le_one_of accept_le_one _ _)
        (fun _ _ => expect_nonneg_of accept_nonneg _ _)
        (fun _ _ => expect_le_one_of accept_le_one _ _) l
        (fun π P hP => (expect_absorb accept l (A π) P hP).symm) (prove s w r) []
        (by simp)
      rw [List.append_nil] at h
      refine h.trans ((prob_mono (fun _ P hP => ?_) _ _).trans
        (prob_exists_mem_le l.keys (fun x _ P => x ∈ P.keys) _ _))
      obtain ⟨x, hx, hx1⟩ := hP
      exact ⟨x, hx1, hx⟩
    refine (avg_mono hpt).trans ?_
    rw [avg_listSum]
    refine (listSum_le _ _ fun x _ => hP s w hR x).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hδP
  -- The simulated side: `D` from the programmed log versus `A2` from `l` and the programmed log.
  have hsim : |avg (fun r' => expect accept (D (sim s r').1) (sim s r').2) -
      avg (fun r' => expect accept (A (sim s r').1) (l ++ (sim s r').2))| ≤ M * δS := by
    refine (abs_avg_sub_le_avg _ _).trans ?_
    have hpt : ∀ r', |expect accept (D (sim s r').1) (sim s r').2 -
        expect accept (A (sim s r').1) (l ++ (sim s r').2)| ≤
        if ∃ x ∈ l.keys, x ∈ (sim s r').2.keys then (1 : ℝ) else 0 := by
      intro r'
      by_cases hE : ∃ x ∈ l.keys, x ∈ (sim s r').2.keys
      · rw [ite_eq_left hE, abs_le]
        have := expect_nonneg_of accept_nonneg (D (sim s r').1) (sim s r').2
        have := expect_le_one_of accept_le_one (D (sim s r').1) (sim s r').2
        have := expect_nonneg_of accept_nonneg (A (sim s r').1) (l ++ (sim s r').2)
        have := expect_le_one_of accept_le_one (A (sim s r').1) (l ++ (sim s r').2)
        constructor <;> linarith
      · rw [ite_eq_right hE]
        have hdisj : ∀ x ∈ (sim s r').2.keys, x ∉ l.keys := fun x hx hx1 => hE ⟨x, hx1, hx⟩
        have h := expect_absorb accept l (A (sim s r').1) _ hdisj
        rw [show expect accept (A (sim s r').1) (l ++ (sim s r').2) =
          expect accept (D (sim s r').1) (sim s r').2 from h, sub_self, abs_zero]
    refine (avg_mono hpt).trans ((avg_ind_exists_le l.keys
      (fun x r' => x ∈ (sim s r').2.keys) fun x _ => hS s w hR x).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hδS))
  have hmid := hzk s w hR D hD
  calc _ ≤ |avg (fun r => expect accept ((prove s w r).bind A) l) -
          avg (fun r => expect (fun π P => expect accept (D π) P) (prove s w r) [])| +
        |avg (fun r => expect (fun π P => expect accept (D π) P) (prove s w r) []) -
          avg (fun r' => expect accept (A (sim s r').1) (l ++ (sim s r').2))| :=
        abs_sub_le _ _ _
    _ ≤ M * δP + (εhvzk + M * δS) := by
        refine add_le_add hreal ((abs_sub_le _ _ _).trans (add_le_add hmid hsim))
    _ = εhvzk + M * (δP + δS) := by ring

/-- Specialization to the ordinary two-phase game for a fixed relation. -/
theorem PrivateAfter.games {Rel : S → Wt → Prop} [DecidableRel Rel]
    {prove : S → Wt → R → OracleComp Y Pf} {sim : S → R' → Pf × Log Y}
    {M Q2 : ℕ} {ε : ℝ} (h : PrivateAfter Rel prove sim M Q2 ε)
    {St : Type*} (A1 : OracleComp Y (S × Wt × St)) (A2 : St → Pf → OracleComp Y Bool)
    (hA1 : A1.QueryBound M) (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame Rel A1 A2 prove - simGame Rel A1 A2 sim| ≤ ε := by
  unfold realGame simGame
  refine abs_expect_sub_le_of_outcome fun z l hout => ?_
  obtain ⟨s, w, st⟩ := z
  dsimp only
  split_ifs with hr
  · exact h.2 s w hr l (by simpa [List.keys] using hout.length_le hA1) (A2 st) (hA2 st)
  · simpa only [sub_self, abs_zero] using h.1

end Local

section Adaptive

variable {I St Pf : Type*} {S Wt R R' : I → Type*}
  [∀ i, Fintype (R i)] [∀ i, Fintype (R' i)]
  (Rel : ∀ i, S i → Wt i → Prop) [∀ i, DecidableRel (Rel i)]

/-- The transcript of the first phase chooses which prover runs. -/
noncomputable def setupRealGame (A1 : OracleComp Y (Σ i, S i × Wt i × St))
    (A2 : St → Pf → OracleComp Y Bool)
    (prove : ∀ i, S i → Wt i → R i → OracleComp Y Pf) : ℝ :=
  expect (fun z l => if Rel z.1 z.2.1 z.2.2.1 then
      avg (fun r => expect accept ((prove z.1 z.2.1 z.2.2.1 r).bind (A2 z.2.2.2)) l) else 0) A1 []

/-- The simulator receives the identical setup outcome and programs after the
identical prefix. Its inputs exclude the witness. -/
noncomputable def setupSimGame (A1 : OracleComp Y (Σ i, S i × Wt i × St))
    (A2 : St → Pf → OracleComp Y Bool)
    (sim : ∀ i, S i → R' i → Pf × Log Y) : ℝ :=
  expect (fun z l => if Rel z.1 z.2.1 z.2.2.1 then
      avg (fun r => expect accept (A2 z.2.2.2 (sim z.1 z.2.1 r).1)
        (l ++ (sim z.1 z.2.1 r).2)) else 0) A1 []

/-- Uniform privacy after a prefix suffices for adaptive selection by that prefix;
there is no factor for the number of possible setup outcomes. -/
theorem setupGames_le (A1 : OracleComp Y (Σ i, S i × Wt i × St))
    (A2 : St → Pf → OracleComp Y Bool) (prove : ∀ i, S i → Wt i → R i → OracleComp Y Pf)
    (sim : ∀ i, S i → R' i → Pf × Log Y) {M Q2 : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA1 : A1.QueryBound M) (hA2 : ∀ st π, (A2 st π).QueryBound Q2)
    (h : ∀ i, PrivateAfter (Rel i) (prove i) (sim i) M Q2 ε) :
    |setupRealGame Rel A1 A2 prove - setupSimGame Rel A1 A2 sim| ≤ ε := by
  unfold setupRealGame setupSimGame
  refine abs_expect_sub_le_of_outcome fun z l hout => ?_
  obtain ⟨i, s, w, st⟩ := z
  dsimp only
  split_ifs with hr
  · exact (h i).2 s w hr l (by simpa [List.keys] using hout.length_le hA1) (A2 st) (hA2 st)
  · simpa only [sub_self, abs_zero] using hε

end Adaptive

end Cryptix.CertiFRI.Oracle.Program

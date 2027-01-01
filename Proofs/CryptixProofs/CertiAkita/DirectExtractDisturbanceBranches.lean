import CryptixProofs.CertiAkita.DirectExtractDisturbanceSuffix

/-!
# Exact joint branch law of the two-copy procedure

Measure the retained labels after the whole computation. Their
joint probability is exactly the unnormalized squared norm from
two successive projector tests on the original system. There is no
division by the first label's mass. This also expresses the second
prediction error directly on those original-system branches.
-/
noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
open scoped Classical
open Cryptix.CertiFRI.Qrom (QState sqNorm normQ proj measProb IsUnitState IsUnitary
  permUnitary stdOraclePerm isUnitary_permUnitary)
open QuadField (F)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)


variable {W L K : Type} [Fintype W] [Fintype L] [Fintype K]
    (A : Prover Space Digest64 W) (r : Read W L) (s : Read (W × L) K)
    (H : Hash)

def evolve (start : ℕ) (ψ : QState (Basis W)) : ℕ → QState (Basis W)
  | 0 => ψ
  | n+1 => gate A H (start+n) (evolve start ψ n)

theorem branch (l : L) (n : ℕ) :
    slice (state (record r A) (r.round+n) H) l =
      evolve A H r.round (proj (fun i => r.label i = l) (state A r.round H)) n := by
  induction n with
  | zero => exact after_copy A r H l
  | succ n ih =>
    rw [Nat.add_succ,slice_succ _ _ _ _ (by omega),ih]
    rfl

def firstBranch (l : L) :=
  evolve A H r.round (proj (fun i => r.label i = l) (state A r.round H)) (s.round-r.round)

omit [Fintype K] in
theorem first_branch (order : r.round ≤ s.round) (l : L) :
    slice (state (record r A) s.round H) l = firstBranch A r s H l := by
  have e := branch A r H l (s.round-r.round)
  rw [Nat.add_sub_of_le order] at e
  exact e

theorem last_mass (Q : ℕ) (time : r.round ≤ Q) (l : L) :
    sqNorm (slice (state (record r A) Q H) l) =
      measProb (fun i => r.label i = l) (state A r.round H) := by
  induction Q, time using Nat.le_induction with
  | base => rw [after_copy];rfl
  | succ n h ih =>
    rw [slice_succ _ _ _ _ h,(A.unitary _).preserve_sqNorm,
      (query_unitary H).preserve_sqNorm]
    exact ih

theorem slices_prob (ψ : QState (Basis (W × L))) (P : Basis (W × L) → Prop) [DecidablePred P] :
    measProb P ψ = ∑ l, measProb (fun i => P ((layout W L).symm (i,l))) (slice ψ l) := by
  rw [measProb,slices]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold measProb
  have same : slice (proj P ψ) l =
      proj (fun i => P ((layout W L).symm (i,l))) (slice ψ l) := rfl
  rw [same]

theorem slices_label (ψ : QState (Basis (W × L))) (l : L)
    (P : Basis W → Prop) [DecidablePred P] :
    measProb (fun v => (layout W L v).2 = l ∧ P (layout W L v).1) ψ =
      measProb P (slice ψ l) := by
  rw [slices_prob,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · simp only [Equiv.apply_symm_apply,true_and]
  · intro x _ ne
    simp only [Equiv.apply_symm_apply,ne,false_and,measProb,sqNorm,proj,
      ite_false,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]

/-- The two outcomes are recorded in order, with their joint mass
preserved by every subsequent prover step and standard oracle call. -/
theorem joint_probability (Q : ℕ) (order : r.round ≤ s.round) (time : s.round ≤ Q)
    (l : L) (k : K) :
    measProb (fun i => i.2.2.2 = k ∧ i.2.2.1.2 = l)
      (state (record s (record r A)) Q H) =
      measProb (fun i => s.label ((layout W L).symm (i,l)) = k)
        (firstBranch A r s H l) := by
  refine (slices_label (state (record s (record r A)) Q H) k
    (fun i => i.2.2.2 = l)).trans ?_
  have eq (n : ℕ) (after : s.round ≤ n) :
      measProb (fun i => i.2.2.2 = l) (slice (state (record s (record r A)) n H) k) =
      measProb (fun i => s.label ((layout W L).symm (i,l)) = k) (firstBranch A r s H l) := by
    induction n, after using Nat.le_induction with
    | base =>
      rw [after_copy]
      have both : proj (fun i => i.2.2.2 = l)
          (proj (fun i => s.label i = k) (state (record r A) s.round H)) =
          proj (fun i => (layout W L i).2 = l ∧ s.label i = k)
            (state (record r A) s.round H) := by
        funext i
        change (if i.2.2.2 = l then (if s.label i = k then _ else 0) else 0) =
          (if i.2.2.2 = l ∧ s.label i = k then _ else 0)
        split_ifs <;> simp_all
      rw [measProb,both,← measProb,slices_prob,
        Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
      · simp only [Equiv.apply_symm_apply,true_and,first_branch A r s H order]
      · intro x _ ne
        simp only [Equiv.apply_symm_apply,ne,false_and,measProb,sqNorm,proj,
          ite_false,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
    | succ n after ih =>
      rw [slice_succ _ _ _ _ after]
      have step : (record r A).step (n+1) = liftStep (A.step (n+1)) :=
        ite_eq_right (by omega : n+1 ≠ r.round)
      rw [step]
      have keep (ψ : QState (Basis (W × L))) :
          measProb (fun i => i.2.2.2 = l) ψ = sqNorm (slice ψ l) := by
        have ans := slices_label ψ l (fun _ => True)
        refine Eq.trans ?_ (ans.trans ?_)
        · unfold measProb
          apply congrArg sqNorm
          funext i
          by_cases test : i.2.2.2 = l <;> simp [proj,test,layout]
        · unfold measProb
          apply congrArg sqNorm
          funext i
          simp [proj]
      rw [keep,slice_lift,slice_query,(A.unitary _).preserve_sqNorm,
        (query_unitary _).preserve_sqNorm,← keep,ih]
  exact eq Q time

omit [Fintype K] in
theorem conditional_miss (order : r.round ≤ s.round) (g : L → K) :
    conditionalMiss A r s H g =
      ∑ l, measProb (fun i => s.label ((layout W L).symm (i,l)) ≠ g l)
        (firstBranch A r s H l) := by
  rw [conditionalMiss,slices_prob]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [first_branch A r s H order]
  rfl


open Cryptix.CertiAkita.Direct.Sequential (Public Packet concrete execute)

theorem Plan.branch_recovery (P : Plan W L K) (Q : ℕ) (pin : Public) (front : Front)
    (input : W → Packet) (later : W → Hash → TraceLine.Claim → Prop)
    (after : P.second.round ≤ Q) (room : 2*(2*P.radius) < QuadField.p)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (g : Hash → L) (k : Hash → L → K) {ε₁ ε₂ : ℝ}
    (firstTail : omission (fun G => miss A P.first G (g G)) ≤ ε₁)
    (secondTail : omission (fun G => ∑ l,
      measProb (fun i => P.second.label ((layout W L).symm (i,l)) ≠ k G l)
        (firstBranch A P.first P.second G l)) ≤ ε₂) :
    let T := P.trial A Q pin front input later
    probability A xor Q (fun w H => ∃ c, execute (concrete front) (input w) H = some c ∧
      pin.input = some (input w).x ∧ later w H c) ≤
      mass T.prover T.queries T.recovered + T.overhead a b +
        (2 * Real.sqrt ε₁ + 2 * Real.sqrt ε₂) := by
  apply P.native_recovery A Q pin front input later after room a b ha hb g k firstTail
  simpa only [conditional_miss A P.first P.second _ P.order] using secondTail

end Cryptix.CertiAkita.Direct.ExtractRegistry.Observation

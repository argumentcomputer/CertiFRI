import CryptixProofs.CertiAkita.ReprogramBound

/-!
# Normalization and timing of the selected-key measurement

The state producing x is independent of the new answer y. For a
measured call, the suffix uses the state projected onto that address,
so the acceptance probability includes the probability of that
measurement outcome. At the final slot the output determines x.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Reprogram

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle.Program
open scoped Classical

private theorem split_mass {Z X : Type} [Fintype Z] [Fintype X] [DecidableEq X]
    (read : Z → X) (ψ : QState Z) (unit : IsUnitState ψ) :
    ∑ x : X, measProb (fun t => read t = x) ψ = 1 := by
  unfold measProb sqNorm
  rw [Finset.sum_comm]
  refine Eq.trans ?_ unit
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single_of_mem (read t) (Finset.mem_univ _)]
  · simp [proj]
  · intro a _ ne
    simp [proj,Ne.symm ne]

variable {X Y W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W]
  (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (key : W → X) (P : W → (X → Y) → Prop)
  (H : X → Y) (y : Y)

omit [DecidableEq X] in
theorem before_unit (i : ℕ) : IsUnitState (A.step i (before A op H i)) := by
  induction i with
  | zero => exact (A.unitary 0).preserve_unit A.norm
  | succ i ih =>
    rw [before_step]
    exact (A.unitary (i+1)).preserve_unit ((ask_unitary op H).preserve_unit ih)

def mass (slot : Slot Q) (x : X) :=
  match slot with
  | none => measProb (fun t : Space X Y W => key t.2.2 = x) (A.step Q (before A op H Q))
  | some (j,_) => sqNorm (measure A op H j.val x)

theorem total (slot : Slot Q) : ∑ x, mass A op Q key H slot x = 1 := by
  cases slot with
  | none =>
    simp only [mass]
    exact split_mass (fun t : Space X Y W => key t.2.2) _ (before_unit A op H Q)
  | some slot =>
    obtain ⟨j,b⟩ := slot
    simp only [mass,measure]
    exact split_mass (fun t : Space X Y W => t.1) _ (before_unit A op H j.val)

theorem no_postselection (slot : Slot Q) (x : X) :
    measProb (accept key P x (Function.update H x y)) (trial A op Q H x y slot) ≤
      mass A op Q key H slot x := by
  cases slot with
  | none =>
    simp only [trial,mass]
    exact measProb_mono (fun _ h => h.1) _
  | some slot =>
    obtain ⟨j,b⟩ := slot
    unfold measProb
    refine (sqNorm_proj_le _ _).trans_eq ?_
    rw [trial,branch,(finish_unitary ..).preserve_sqNorm,(ask_unitary ..).preserve_sqNorm]
    rfl

theorem outcome_bounds (slot : Slot Q) :
    0 ≤ outcome A op Q key P H y slot ∧ outcome A op Q key P H y slot ≤ 1 :=
  ⟨Finset.sum_nonneg fun _ _ => measProb_nonneg ..,
    (Finset.sum_le_sum (fun x _ => no_postselection A op Q key P H y slot x)).trans_eq
      (total A op Q key H slot)⟩

private theorem avg_bounds {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ}
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ avg f ∧ avg f ≤ 1 :=
  ⟨(avg_const 0).symm.le.trans (avg_mono fun i => (h i).1),
    (avg_mono fun i => (h i).2).trans (avg_const 1).le⟩

theorem game_bounds [Nonempty Y] :
    0 ≤ game A op Q key P ∧ game A op Q key P ≤ 1 :=
  avg_bounds fun h => avg_bounds fun d => avg_bounds (outcome_bounds A op Q key P h d)

def calls (s : Slot Q) : ℕ :=
  match s with
  | none => Q
  | some (i,_) => i.val + 1 + (Q-1-i.val)

theorem calls_exact (slot : Slot Q) : calls Q slot = Q := by
  rcases slot with _|⟨i,b⟩
  · rfl
  · simp only [calls]
    omega

end Cryptix.CertiAkita.Qrom.Reprogram

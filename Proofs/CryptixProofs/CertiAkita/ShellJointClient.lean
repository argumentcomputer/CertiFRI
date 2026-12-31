import CryptixProofs.CertiAkita.ShellJointScript

/-!
# Joint signed-shell extraction on the physical script outputs

A single packet in the original experiment must select one fixed
site and pass the original bounded check there at each requested
index. Records come from fresh preparations on one common table.
The cost of obtaining these records and the remaining probability
of incompatible or unbounded openings are explicit. In particular,
the small sampling term alone gives no total soundness guarantee.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellJoint.Machine

open Fp128.UnitShell.Bind (boundedCheck)
open ShellTicket (keys factor rate)
open ShellCost (predicate)

variable {p : Plan} {B W : Type} [Fintype W] (M : Machine p B W) (v : Site p)

/-- Exact description of the event on the original packet. Each
measurement uses its actual address. All row checks use one window. -/
theorem event_iff (w : W) (H : ShellTicket.Table p) :
    M.event v w H ↔ ∀ i : Fin (M.rows v).m,
      let x := M.target v i
      let s := M.rows v
      M.choose x.2 (M.packet w) = x ∧
        predicate M.extra (M.packet w) (keys p H) ∧
        boundedCheck (atSite p v) s.h (M.limits v) s.A s.images (M.base H v)
          (M.value x (M.packet w)) = true := by
  refine forall_congr' fun i => ?_
  dsimp only
  refine and_congr_right fun selected => ?_
  rw [test,ShellCost.restricted_eq]
  unfold ShellCost.restricted ShellTicket.checked
  dsimp only
  rw [selected]
  simp only [ShellTicket.checks,target,ShellTicket.lane,Fin.val_castLE,i.isLt,true_and,
    boundedCheck,Bool.and_eq_true,and_assoc]
  rfl

variable (L : Layout (M.rows v)) (R : ℕ)

def sourceMass :=
  M.score v R fun H a => ((M.process v L a).run (keys p H)).1.isSome

def badMass :=
  M.score v R fun H a => ((M.process v L a).run (keys p H)).2.1.isSome

def witnessMass :=
  M.score v R fun H a => ((M.process v L a).run (keys p H)).2.2.isSome

variable (cost : M.Budget)
include cost

theorem split :
    M.total v R = M.sourceMass v L R + M.badMass v L R + M.witnessMass v L R := by
  have good := M.output_flags v L
  simp only [sourceMass,badMass,witnessMass,fun H a => (good a H).1,
    fun H a => (good a H).2.1,fun H a => (good a H).2.2]
  exact M.total_split v L cost R

theorem single {η g : ℝ} (pos : 0 < η) (ng : 0 ≤ g) :
    (g^3)^(M.rows v).m * (M.acceptance v - ((M.rows v).m *
      (factor M.Q * (rate + g + η)) + M.evidence v / η^2)) ≤
      M.sourceMass v L 1 + M.badMass v L 1 + M.witnessMass v L 1 := by
  rw [←M.split v L 1 cost,total_one]
  exact M.joint_lower v cost pos ng

theorem multiple {η g : ℝ} (pos : 0 < η) (ng : 0 ≤ g) (sg : g ≤ 1)
    (enough : 2*(M.rows v).m ≤ (R:ℝ)*g^3) :
    M.acceptance v ≤ (M.rows v).m * (factor M.Q * (rate + g + η)) +
      M.evidence v / η^2 +
      2 * (M.sourceMass v L R + M.badMass v L R + M.witnessMass v L R) := by
  rw [←M.split v L R cost]
  exact M.amplified v cost ng sg R enough pos

omit cost in
private theorem rate_pos : 0 < rate := by unfold rate; positivity

attribute [local irreducible] ShellTicket.rate

/-- One trial per coordinate with both cutoffs at the shell sampling
rate. The exponentially small factor is retained, as is the measured
conflict term. No computational assumption is discharged here. -/
theorem scaled :
    (rate^3)^(M.rows v).m * (M.acceptance v -
      ((3:ℝ)*(M.rows v).m / 128 * (((M.Q+1:ℕ):ℝ) / 2^128)^2 + M.evidence v / rate^2)) ≤
      M.sourceMass v L 1 + M.badMass v L 1 + M.witnessMass v L 1 := by
  have pos := rate_pos
  refine le_trans ?_ (M.single v L cost (η := rate) (g := rate) pos (le_of_lt pos))
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (add_le_add ?_ le_rfl) _) (by positivity)
  have scale := ShellTicket.slot_budget M.Q
  have step : factor M.Q * (rate + rate + rate) ≤
      3/128 * (((M.Q+1:ℕ):ℝ) / 2^128)^2 := by linarith only [scale]
  refine (mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (M.rows v).m)).trans_eq ?_
  ring

end Cryptix.CertiAkita.Shallow.ShellJoint.Machine

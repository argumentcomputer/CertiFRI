import CryptixProofs.CertiAkita.ShellJointMass

/-!
# A common final-packet event and its one-entry averages

An original success requires one packet to select the given parent
and pass at every coordinate. In a refreshed run, even a single
coordinate of this event is enough for the one-lane measurement
bound. Keeping the initial oracle fixed is essential for assembling
the different coordinates.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellJoint

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Qrom (measProb measProb_mono measProb_nonneg measProb_le_one)
open Fp128.UnitShell.Bind (zeros)
open ShellTicket ShellCost
open Qrom.Reprogram (Slot before accept trial)
open scoped Classical

variable {p : Plan} {B W : Type} [Fintype W]

def fiber {X Y : Type} [DecidableEq X] [Fintype Y]
    (f : (X → Y) → ℝ) (x : X) (H : X → Y) :=
  avg fun d => f (Function.update H x d)

private theorem interchange {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,←Finset.sum_div,div_div]
  rw [Finset.sum_comm,mul_comm]

namespace Fixed

variable (packet : W → B) (choose : B → Lane p) (test : B → ScalarProgram p Bool)
  (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)
  (H : ShellTicket.Table p) (x : Lane p)

theorem one (E : W → ShellTicket.Table p → Prop)
    (subset : ∀ w G, E w G → choose (packet w) = x ∧ predicate test (packet w) (keys p G)) :
    fiber (fun G => measProb (fun t => E t.2.2 G)
        (A.step Q (before A Qrom.xor G Q))) x H ≤
      factor Q * measured packet choose A Q H x (shot p choose (predicate test)) := by
  let P := ShellTicket.event p packet (predicate test)
  let paths := fun d j =>
    measProb (accept (choose ∘ packet) P x (Function.update H x d))
      (trial A Qrom.xor Q H x d j)
  have bound (d : Digest64) :
      measProb (fun t => E t.2.2 (Function.update H x d))
        (A.step Q (before A Qrom.xor (Function.update H x d) Q)) ≤
      factor Q * avg (paths d) := by
    refine (measProb_mono (Q := accept (choose ∘ packet) P x (Function.update H x d))
      (fun t h => subset t.2.2 _ h) _).trans ?_
    have h := Qrom.Reprogram.pointwise A Qrom.xor H x d
      (accept (choose ∘ packet) P x (Function.update H x d)) Q
    rw [factor,avg,Qrom.Reprogram.slot_count,sq,mul_assoc,mul_div_cancel₀ _ (by positivity)]
    exact h
  refine (avg_mono bound).trans_eq ?_
  rw [avg_scale,interchange paths]
  refine congrArg (_ * ·) (congrArg avg (funext fun j => ?_))
  simp only [paths,P,branch_eq,avg_scale,shot]

end Fixed
namespace Machine

variable (M : Machine p B W) (v : Site p)

def event (w : W) (H : ShellTicket.Table p) : Prop :=
  ∀ i : Fin (M.rows v).m,
    let x := M.target v i
    M.choose x.2 (M.packet w) = x ∧ predicate (M.test x.2) (M.packet w) (keys p H)

def acceptAt (H : ShellTicket.Table p) :=
  measProb (fun t => M.event v t.2.2 H)
    (M.prover.step M.Q (before M.prover Qrom.xor H M.Q))

def acceptance := Qrom.probability M.prover Qrom.xor M.Q (M.event v)

theorem accept_law : M.acceptance v = avg (M.acceptAt v) := by
  rw [acceptance,Qrom.probability,one_div_mul_eq_div,avg]
  rfl

theorem accept_bounds (H : ShellTicket.Table p) :
    0 ≤ M.acceptAt v H ∧ M.acceptAt v H ≤ 1 :=
  ⟨measProb_nonneg ..,measProb_le_one _ (Qrom.Reprogram.before_unit ..)⟩

theorem low (cost : M.Budget) (H : ShellTicket.Table p) (i : Fin (M.rows v).m)
    {η g : ℝ} (nη : 0 ≤ η) (ng : 0 ≤ g)
    (paid : M.collision H v i ≤ η^2)
    (scarce : M.marginal H v i ≤ g^3) :
    fiber (M.acceptAt v) (M.target v i) H ≤ factor M.Q * (rate + g + η) := by
  let x := M.target v i
  let _ : ∀ x : Lane p, Nonempty (M.rows x.1).Value := fun _ => ⟨zeros _ _⟩
  rw [M.marginal_eq H v i cost] at scarce
  rw [M.collision_eq H v i cost] at paid
  have fixed := Fixed.one M.packet (M.choose x.2) (M.test x.2) M.prover M.Q H x
    (M.event v) (fun _ _ yes => yes i)
  exact fixed.trans (mul_le_mul_of_nonneg_left
    (Fixed.small M.packet (M.choose x.2) (M.test x.2) M.value M.prover M.Q M.Nv H x
      (cost x.2) nη ng paid scarce) (sq_nonneg _))

end Machine
end Cryptix.CertiAkita.Shallow.ShellJoint

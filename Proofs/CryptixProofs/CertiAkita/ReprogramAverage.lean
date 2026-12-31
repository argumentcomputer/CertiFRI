import CryptixProofs.CertiAkita.Reprogram
import CryptixProofs.CertiFRI.Theory.Oracle.Program

/-!
# Averaging over the measured output key

Partition the Born measurement by the output key before refreshing
an oracle entry. For each fixed key, exchanging its oracle value with
a uniform auxiliary value preserves the joint distribution. The event
and the entire query circuit use the same refreshed oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Reprogram

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle.Program
open scoped Classical

variable {X Y W : Type}

def accept (key : W → X) (P : W → (X → Y) → Prop) (x : X) (H : X → Y) (t : Space X Y W) :=
  key t.2.2 = x ∧ P t.2.2 H

private theorem avg_sum {S T : Type} [Fintype S] [Fintype T] (f : S → T → ℝ) :
    avg (fun s => ∑ t, f s t) = ∑ t, avg (fun s => f s t) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

private def swap [DecidableEq X] (x : X) (p : (X → Y) × Y) : (X → Y) × Y :=
  (Function.update p.1 x p.2,p.1 x)

private theorem swap_twice [DecidableEq X] (x : X) :
    Function.Involutive (swap (Y := Y) x) := by
  rintro ⟨H,y⟩
  simp [swap]

variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype W]

private theorem refresh (x : X) (f : (X → Y) → ℝ) :
    avg f = avg (fun H : X → Y => avg fun y : Y => f (Function.update H x y)) := by
  let e : Equiv.Perm ((X → Y) × Y) := ⟨swap x,swap x,swap_twice x,swap_twice x⟩
  let g := fun p : (X → Y) × Y => f p.1
  calc
    _ = avg g := by rw [avg_prod]; simp only [g,avg_const]
    _ = avg (fun p => g (e p)) := by unfold avg;rw [Equiv.sum_comp e g]
    _ = _ := by rw [avg_prod]; rfl

omit [DecidableEq X] [Nonempty Y] in
private theorem partition (key : W → X) (P : W → (X → Y) → Prop)
    (H : X → Y) (ψ : QState (Space X Y W)) :
    measProb (fun t => P t.2.2 H) ψ = ∑ x : X, measProb (accept key P x H) ψ := by
  unfold measProb sqNorm
  rw [Finset.sum_comm (f := fun (x : X) t => ‖proj (accept key P x H) ψ t‖^2)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single_of_mem (key t.2.2) (Finset.mem_univ _)]
  · simp [proj,accept]
  · intro x _ ne
    simp [proj,accept,Ne.symm ne]

theorem probability_eq (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
    (key : W → X) (P : W → (X → Y) → Prop) :
    Qrom.probability A op Q P =
      avg fun H : X → Y => avg fun y : Y => ∑ x : X,
        measProb (accept key P x (Function.update H x y))
          (A.step Q (before A op (Function.update H x y) Q)) := by
  let f := fun (H : X → Y) (x : X) =>
    measProb (accept key P x H) (A.step Q (before A op H Q))
  calc
    _ = avg (fun H => ∑ x, f H x) := by
      rw [Qrom.probability,one_div_mul_eq_div,avg]
      exact congrArg (· / (Fintype.card (X → Y) : ℝ))
        (Finset.sum_congr rfl fun H _ => partition key P H _)
    _ = ∑ x, avg (fun H : X → Y => avg fun y : Y => f (Function.update H x y) x) := by
      rw [avg_sum f]
      exact Finset.sum_congr rfl fun x _ => refresh x (fun H => f H x)
    _ = _ := by
      rw [← avg_sum]
      exact congrArg avg (funext fun H =>
        (avg_sum (fun y x => f (Function.update H x y) x)).symm)

end Cryptix.CertiAkita.Qrom.Reprogram

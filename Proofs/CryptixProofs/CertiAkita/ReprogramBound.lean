import CryptixProofs.CertiAkita.ReprogramAverage
import CryptixProofs.CertiAkita.ReprogramPath

/-!
# Standard quantum oracle reduction for a selected key

The measured strategy uses one uniformly sampled slot. Its answer
challenge is uniform and independent of the state from which the key
is measured. Only the unmeasured continuation and the final predicate
use the updated oracle. The event is allowed to inspect the whole
updated function, including all the verifier's later draws.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Reprogram

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle.Program
open scoped Classical

variable {X Y W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype W]
  (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (key : W → X) (P : W → (X → Y) → Prop)

def outcome (H : X → Y) (y : Y) (slot : Slot Q) : ℝ :=
  ∑ x : X, measProb (accept key P x (Function.update H x y)) (trial A op Q H x y slot)

def game : ℝ := avg fun H => avg fun y => avg (outcome A op Q key P H y)

omit [Nonempty Y] in
theorem fixed_bound (H : X → Y) (y : Y) :
    (∑ x, measProb (accept key P x (Function.update H x y))
        (A.step Q (before A op (Function.update H x y) Q))) ≤
      ((2*Q+1:ℕ):ℝ)^2 * avg (outcome A op Q key P H y) := by
  refine (Finset.sum_le_sum (fun x _ =>
    pointwise A op H x y (accept key P x (Function.update H x y)) Q)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_comm,avg,slot_count]
  unfold outcome
  rw [sq,mul_assoc, mul_div_cancel₀ _ (by positivity)]

private theorem average_scale {S : Type} [Fintype S] (c : ℝ) (f : S → ℝ) :
    avg (fun s => c * f s) = c * avg f := by
  rw [avg,avg,←Finset.mul_sum,mul_div_assoc]

theorem bound :
    Qrom.probability A op Q P ≤ ((2*Q+1:ℕ):ℝ)^2 * game A op Q key P := by
  rw [probability_eq A op Q key P,game,←average_scale]
  apply avg_mono
  intro H
  rw [←average_scale]
  exact avg_mono (fixed_bound A op Q key P H)

end Cryptix.CertiAkita.Qrom.Reprogram

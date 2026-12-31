import CryptixProofs.CertiAkita.ReprogramStrategy

/-!
# The branch measurement as a response measurement

All quantum amplitudes retain the mass of the measured key. The
selector for an accepted trial already enforces equality of the final
key, so projecting onto this key at the output slot loses no mass.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Reprogram

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Y W Seed Reply : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W]
  (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (key : W → X) (P : W → (X → Y) → Prop)
  (H : X → Y) (slot : Slot Q) (x : X)
  (answer : Seed → Y) (read : Seed → Space X Y W → Reply) (f : Seed → Reply → Prop)
  (seed : Seed)

theorem strategy_accept_sq :
    ‖(strategy A op Q H slot x answer read).accept f seed (state A op Q key H slot x)‖ ^ 2 =
      measProb (fun t => f seed (read seed t)) (post A op Q key H slot x (answer seed)) := by
  rw [Quantum.Strategy.accept_sq,action,measProb,sqNorm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : f seed (read seed t) <;> simp [strategy,proj,euclidean,h]

private theorem retained {S : Type} [Fintype S]
    (p b : S → Prop) [DecidablePred p] [DecidablePred b]
    (ψ : QState S) (imp : ∀ t, p t → b t) :
    measProb p ψ = measProb p (proj b ψ) := by
  unfold measProb
  have same : proj p (proj b ψ) = proj p ψ := by
    funext t
    by_cases h : p t
    · simp [proj,h,imp t h]
    · simp [proj,h]
  rw [same]

attribute [local irreducible] measProb proj before

theorem trial_accept_eq (y : Y) :
    measProb (accept key P x (Function.update H x y)) (trial A op Q H x y slot) =
      measProb (accept key P x (Function.update H x y)) (post A op Q key H slot x y) := by
  rcases slot with _ | k
  · simp only [trial,post,selected]
    exact retained (accept key P x (Function.update H x y))
      (fun t : Space X Y W => key t.2.2 = x) (A.step Q (before A op H Q)) (fun _ ok => ok.1)
  · rfl

theorem trial_le_accept (covers : ∀ t,
    accept key P x (Function.update H x (answer seed)) t → f seed (read seed t)) :
    measProb (accept key P x (Function.update H x (answer seed)))
      (trial A op Q H x (answer seed) slot) ≤
      ‖(strategy A op Q H slot x answer read).accept f seed (state A op Q key H slot x)‖ ^ 2 := by
  rw [strategy_accept_sq,trial_accept_eq A op Q key P H slot x]
  exact measProb_mono covers _

end Cryptix.CertiAkita.Qrom.Reprogram

import CryptixProofs.CertiAkita.ReprogramMass
import CryptixProofs.CertiAkita.Measurement
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A reversible response strategy for each measured oracle branch

The vector before the first updated call includes the probability of
observing the selected address. At the output slot there is no call
left, so the address projection acts on the final work register and
the response operation is the identity. The selected vector is fixed
before the seed supplies a fresh oracle answer.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Reprogram

open Cryptix.CertiFRI.Qrom
open scoped Classical

section Lift

variable {Z : Type} [Fintype Z]

def euclidean (ψ : QState Z) : Quantum.State Z := WithLp.toLp 2 ψ

theorem euclidean_sq (ψ : QState Z) : ‖euclidean ψ‖ ^ 2 = sqNorm ψ :=
  EuclideanSpace.norm_sq_eq _

/-- A norm-preserving complex-linear operation on one finite space
is surjective, so the quantum readout can run its inverse. -/
def reversible (U : QState Z → QState Z) (unit : IsUnitary U) :
    Quantum.State Z ≃ₗᵢ[ℂ] Quantum.State Z :=
  let f : Quantum.State Z →ₗᵢ[ℂ] Quantum.State Z := {
    toFun := fun v => euclidean (U v.ofLp)
    map_add' := fun u v => by
      change euclidean (U (u.ofLp + v.ofLp)) = _
      rw [unit.map_add]
      rfl
    map_smul' := fun c v => by
      change euclidean (U (c • v.ofLp)) = _
      rw [unit.map_smul]
      rfl
    norm_map' := fun v => by
      change ‖euclidean (U v.ofLp)‖ = ‖v‖
      have squared : ‖euclidean (U v.ofLp)‖^2 = ‖v‖^2 := by
        rw [euclidean_sq,unit.preserve_sqNorm,EuclideanSpace.norm_sq_eq]
        rfl
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp squared }
  f.toLinearIsometryEquiv rfl

theorem reversible_apply (U : QState Z → QState Z) (unit : IsUnitary U) (ψ : QState Z) :
    reversible U unit (euclidean ψ) = euclidean (U ψ) := rfl

end Lift

variable {X Y W Seed Reply : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W]
  (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X)
  (H : X → Y) (slot : Slot Q) (x : X)

def selected : QState (Space X Y W) :=
  match slot with
  | none => proj (fun t : Space X Y W => key t.2.2 = x) (A.step Q (before A op H Q))
  | some (j,_) => measure A op H j.val x

def state := euclidean (selected A op Q key H slot x)

theorem state_mass : ‖state A op Q key H slot x‖ ^ 2 = mass A op Q key H slot x := by
  rw [state,euclidean_sq]
  rcases slot with _ | ⟨j,b⟩ <;> rfl

def suffix (y : Y) : QState (Space X Y W) → QState (Space X Y W) :=
  match slot with
  | none => id
  | some (j,b) =>
    let G := Function.update H x y
    finish A op G (j.val+1) (Q-1-j.val) ∘ ask op (if b then G else H)

theorem suffix_unitary (y : Y) : IsUnitary (suffix A op Q H slot x y) := by
  rcases slot with _ | ⟨j,b⟩
  · exact IsUnitary.id
  · exact (finish_unitary ..).comp (ask_unitary ..)

def strategy (answer : Seed → Y) (read : Seed → Space X Y W → Reply) :
    Quantum.Strategy (Space X Y W) Seed Reply where
  act c := reversible _ (suffix_unitary A op Q H slot x (answer c))
  read := read

/-- The final-output branch must use the address-projected vector.
For an earlier slot the ordinary trial already includes that projection. -/
def post (y : Y) : QState (Space X Y W) :=
  match slot with
  | none => selected A op Q key H none x
  | some k => trial A op Q H x y (some k)

theorem action (answer : Seed → Y) (read : Seed → Space X Y W → Reply) (seed : Seed) :
    (strategy A op Q H slot x answer read).act seed (state A op Q key H slot x) =
      euclidean (post A op Q key H slot x (answer seed)) := by
  rcases slot with _ | ⟨j,b⟩ <;> rfl

end Cryptix.CertiAkita.Qrom.Reprogram

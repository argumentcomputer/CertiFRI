import CryptixProofs.CertiAkita.ReprogramMass
import CryptixProofs.CertiAkita.JointSum
import CryptixProofs.CertiAkita.VectorOracle

/-!
# Reprogram all lanes of one selected ticket

The prover queries either a prefix address or a lane of any ticket in
superposition. First simulate a pair of domains and condition on the
prefix function. The second simulation emulates indexed access by
reading and erasing a vector. This preserves arbitrary joint predicates
of the output and both functions. Only then is a ticket measured.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Reprogram.Indexed

open Cryptix.CertiFRI.Oracle.Program
open scoped Classical

abbrev Domain (L X : Type) (k : ℕ) := L ⊕ (X × Fin k)
abbrev Work (L X Y W : Type) (k : ℕ) :=
  Fin k × Y × L × Y × Domain L X k × Y × W

variable {L X Y W : Type} {k : ℕ}

def read (w : Work L X Y W k) : W := w.2.2.2.2.2.2

def join (H : L → Y) (G : X → Fin k → Y) : Domain L X k → Y :=
  Sum.elim H (Function.uncurry G)

def calls (Q : ℕ) := 2 * (2 * Q)

variable [Fintype L] [Fintype X] [Fintype Y] [Fintype W] [DecidableEq Y]
  (A : Prover (Domain L X k) Y W) (op : Y → Equiv.Perm Y) (l₀ : L)
  (t₀ : X × Fin k) (y₀ : Y) (Q : ℕ)

def simulator (H : L → Y) : Prover X (Fin k → Y) (Work L X Y W k) :=
  let joint := JointSum.simulator A op l₀ t₀ y₀ Q
  VectorOracle.simulator (joint.right op (2*Q) H) op y₀

def event (P : W → (Domain L X k → Y) → Prop) (H : L → Y)
    (w : Work L X Y W k) (G : X → Fin k → Y) := P (read w) (join H G)

variable [DecidableEq L] [DecidableEq X] [Nonempty Y]
  (key : (L → Y) → W → X) (P : W → (Domain L X k → Y) → Prop)

def experiment :=
  avg fun H => game (simulator A op l₀ t₀ y₀ Q H) (VectorOracle.operation op)
    (calls Q) (key H ∘ read) (event P H)

attribute [local irreducible] probability JointSum.simulator VectorOracle.simulator Joint.right
omit [Nonempty Y] in
theorem exact_probability (zero : ∀ u, op u y₀ = u) (inv : ∀ u, Function.Involutive (op u)) :
    probability A op Q P =
      avg fun H => probability (simulator A op l₀ t₀ y₀ Q H) (VectorOracle.operation op)
        (calls Q) (event P H) := by
  rw [JointSum.probability_eq A op l₀ t₀ y₀ zero inv Q P, Joint.exchange,one_div_mul_eq_div,avg]
  refine congrArg (· / (Fintype.card (L → Y) : ℝ)) (Finset.sum_congr rfl fun H _ => ?_)
  let joint := JointSum.simulator A op l₀ t₀ y₀ Q
  have h := VectorOracle.probability_eq (joint.right op (2*Q) H) op y₀ zero inv (2*Q)
    (fun w G => P w.2.2.2.2 (join H G))
  simp only [join,Function.uncurry_curry] at h
  exact h

theorem bound (zero : ∀ u, op u y₀ = u) (inv : ∀ u, Function.Involutive (op u)) :
    probability A op Q P ≤ ((8*Q+1:ℕ):ℝ)^2 * experiment A op l₀ t₀ y₀ Q key P := by
  rw [exact_probability A op l₀ t₀ y₀ Q P zero inv,experiment]
  have eq : 2*calls Q + 1 = 8*Q+1 := by unfold calls; omega
  have h := avg_mono fun H =>
    Reprogram.bound (simulator A op l₀ t₀ y₀ Q H) (VectorOracle.operation op)
      (calls Q) (key H ∘ read) (event P H)
  rw [eq] at h
  refine h.trans_eq ?_
  rw [avg,avg,←Finset.mul_sum,mul_div_assoc]

theorem normalized :
    0 ≤ experiment A op l₀ t₀ y₀ Q key P ∧ experiment A op l₀ t₀ y₀ Q key P ≤ 1 := by
  have h (H : L → Y) := game_bounds (simulator A op l₀ t₀ y₀ Q H) (VectorOracle.operation op)
    (calls Q) (key H ∘ read) (event P H)
  exact ⟨(avg_const 0).symm.le.trans (avg_mono fun H => (h H).1),
    (avg_mono fun H => (h H).2).trans (avg_const 1).le⟩

end Cryptix.CertiAkita.Qrom.Reprogram.Indexed

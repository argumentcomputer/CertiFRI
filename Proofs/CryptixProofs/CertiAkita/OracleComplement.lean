import CryptixProofs.CertiAkita.OracleRestriction

/-!
# Freeze all unselected oracle entries in a query bound

Both the verifier and an adaptive strategy may depend on the entire
table. For each fixed assignment of the complement there must be an
estimate valid for every prover on the selected keys. The simulation
preserves query count. It makes no circuit-cost claim about the
unitaries that have the fixed assignment built in.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Restriction

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X D Y W : Type} (e : X ↪ D)

def merge (G : Extra e → Y) (F : X → Y) : D → Y :=
  Sum.elim F G ∘ (partition e).symm

theorem merge_on (G : Extra e → Y) (F : X → Y) (x : X) :
    merge e G F (e x) = F x := by
  rw [merge,Function.comp_apply,recover]
  rfl

theorem merge_off (G : Extra e → Y) (F : X → Y) (z : Extra e) :
    merge e G F z.val = G z := by
  change Sum.elim F G ((partition e).symm (partition e (.inr z))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem merge_unique (G : Extra e → Y) (F F' : X → Y)
    {z : D} (off : z ∉ Set.range e) : merge e G F z = merge e G F' z :=
  (merge_off e G F ⟨z,off⟩).trans (merge_off e G F' ⟨z,off⟩).symm

def outside (H : D → Y) : Extra e → Y := fun z => H z.val

theorem outside_merge (G : Extra e → Y) (F : X → Y) : outside e (merge e G F) = G :=
  funext (merge_off e G F)

variable [Fintype X] [Fintype D] [Fintype Y] [Fintype W]
  [DecidableEq X] [DecidableEq D] [Nonempty Y]
  (A : Prover D Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (P : W → (D → Y) → Prop) (c : ℝ)

/-- The event keeps both sides of the table, including the outcomes
available to the verifier. The output map can forget the simulator's
additional registers. -/
theorem conditioned (x : X) (z : Extra e)
    (each : ∀ (G : Extra e → Y) (U : Type) [Fintype U] (read : U → W) (M : Prover X Y U),
      probability M op Q (fun u F => P (read u) (merge e G F)) ≤ c) :
    probability A op Q P ≤ c := by
  let _ : Fintype (Extra e) := inferInstanceAs (Fintype ↥((Set.range e)ᶜ : Set D))
  let B := InputEquiv.simulator (partition e).symm A
  rw [InputEquiv.probability_eq (partition e).symm,JointSingle.probability_eq _ _ x z]
  refine Joint.left_bound _ _ _ _ fun G => ?_
  exact each G (Extra e × Y × JointSingle.Work X (Extra e) Y W) (fun u => u.2.2.2.2)
    ((JointSingle.simulator B x z).left op G)

end Cryptix.CertiAkita.Qrom.Restriction

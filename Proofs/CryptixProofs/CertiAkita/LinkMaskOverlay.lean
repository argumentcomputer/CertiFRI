import CryptixProofs.CertiAkita.LinkedReplay
import CryptixProofs.CertiAkita.InputEmbed
import CryptixProofs.CertiAkita.JointSingle
import CryptixProofs.CertiAkita.JointBounds

/-!
# Coherent masking of terminal challenge rows

A coloring selects all absorption queries and all counters of red
terminal digests for the active oracle. Every other terminal row
comes from a disjoint oracle. The controlled change of address is an
embedding, and the joint simulator makes exactly one call per domain
per original query. The construction never measures a query tag.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical


abbrev Color := Digest64 → Fin 64
abbrev TerminalKey (k : ℕ) := Digest64 × Fin (k+1)
abbrev Frozen (k : ℕ) := TerminalKey k → Digest64

variable {M W : Type} {k : ℕ}

def selectKey (color : Color) : Address M k → Address M k ⊕ TerminalKey k
  | .inl m => .inl (.inl m)
  | .inr ((u,d),i) =>
    if color d = 0 then .inl (.inr ((u,d),i)) else .inr (d,i)

def restoreKey : Address M k ⊕ TerminalKey k → Address M k
  | .inl x => x
  | .inr (d,i) => .inr (((),d),i)

theorem restore_select (color : Color) :
    Function.LeftInverse (restoreKey (M := M) (k := k)) (selectKey color) := by
  rintro (m|⟨⟨u,d⟩,i⟩)
  · rfl
  · cases u
    by_cases red : color d = 0 <;> simp [selectKey,restoreKey,red]

def maskInput (color : Color) : Address M k ↪ Address M k ⊕ TerminalKey k :=
  ⟨selectKey color,(restore_select color).injective⟩

def overlay (color : Color) (H : Oracle M k) (G : Frozen k) : Oracle M k :=
  Sum.elim H G ∘ maskInput color

theorem overlay_step (color : Color) (H : Oracle M k) (G : Frozen k) (m : M) :
    overlay color H G (.inl m) = H (.inl m) := rfl

theorem overlay_red {color : Color} (H : Oracle M k) (G : Frozen k)
    {d : Digest64} (red : color d = 0) (i : Fin (k+1)) :
    overlay color H G (.inr (((),d),i)) = H (.inr (((),d),i)) := by
  simp [overlay,maskInput,selectKey,red]

theorem overlay_frozen {color : Color} (H : Oracle M k) (G : Frozen k)
    {d : Digest64} (other : color d ≠ 0) (i : Fin (k+1)) :
    overlay color H G (.inr (((),d),i)) = G (d,i) := by
  simp [overlay,maskInput,selectKey,other]

variable [Fintype M] [DecidableEq M] [Fintype W]

/-- Conditioning on the unselected rows leaves an ordinary Q-query
experiment on the entire active domain. This includes queries made
before any absorption step or in superposition across domains. -/
theorem overlay_bound (color : Color) (A : Prover (Address M k) Digest64 W)
    (Q : ℕ) (P : W → Oracle M k → Prop) (B : ℝ)
    (fixed : ∀ (G : Frozen k) (U : Type) [Fintype U]
      (C : Prover (Address M k) Digest64 U) (read : U → W),
      probability C xor Q (fun u H => P (read u) (overlay color H G)) ≤ B) :
    probability A xor Q P ≤ B := by
  let e := maskInput (M := M) (k := k) color
  let D := InputEmbed.simulator e A
  let x₀ : Address M k := .inr (((),Digest64.zero),0)
  let z₀ : TerminalKey k := (Digest64.zero,0)
  let S := JointSingle.simulator D x₀ z₀
  let event := fun (u : JointSingle.Work (Address M k) (TerminalKey k) Digest64 W)
      (H : Oracle M k) (G : Frozen k) => P u.2.2 (overlay color H G)
  have first := InputEmbed.probability_eq e A xor Q P
  have second := JointSingle.probability_eq D xor x₀ z₀ Q (fun w T => P w (T ∘ e))
  have bound : S.probability₂ xor Q event ≤ B := by
    apply Joint.left_bound
    intro G
    exact fixed G _ (S.left xor G) (fun u => u.2.2.2.2)
  exact first.trans_le (second.trans_le bound)

end Cryptix.CertiAkita.Qrom.Chain

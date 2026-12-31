import CryptixProofs.CertiAkita.V7DrawPins

/-!
# Pinning uniqueness and the lookup balance consequence

Fix any interpretation of committed rows. The selected stage-one
tuples are unique only at the active pairs of the actual preamble.
The conclusion about lookup multiplicities is conditional on the
aggregate rational identity, and does not assert existence of a
selection or satisfaction of the underlying circuit constraints.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.DrawPins

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open Polynomial

abbrev Rows := Compiled.Committed Fp5Model Digest64
abbrev Choice (sys : System5) := Selection (K := Fp5Model) sys
abbrev values (a : Sponge.Attempt) := batchPinVals starkModel a.pinned

def Safe (sys : System5) (com : Rows) (θ : ℝ) (a : Sponge.Attempt) (z β γ : Fp5Model) :=
  PinnedDoomed starkModel sys com θ a.batch.preamble (values a) [z,β,γ]

def Selected (sys : System5) (com : Rows) (θ : ℝ) (a : Sponge.Attempt)
    (z : Fp5Model) (w : Choice sys) :=
  SelInBall1 starkModel sys com θ a.batch.preamble w ∧
    SelPinned sys a.batch.preamble z (values a) w

abbrev items (sys : System5) (a : Sponge.Attempt) (w : Choice sys) :=
  batchItemsJ starkModel sys a.batch.preamble w

variable {sys : System5} {com : Rows} {θ : ℝ} {a : Sponge.Attempt}
    {z β γ : Fp5Model} {u v : Choice sys}

theorem safe_iff :
    Safe sys com θ a z β γ ↔
      ¬ PinFailBatch starkModel sys com θ a.batch.preamble z ∧
      ¬ PinBetaFail starkModel sys com θ a.batch.preamble z (values a) β ∧
      ¬ PinGammaFail starkModel sys com θ a.batch.preamble z (values a) β γ := by
  rw [Safe,PinnedDoomed]

theorem unique_at
    (good : ¬ PinFailBatch starkModel sys com θ a.batch.preamble z)
    (left : Selected sys com θ a z u) (right : Selected sys com θ a z v) :
    (∀ q ∈ shardPairs a.batch.preamble, u q.1 q.2.2 = v q.1 q.2.2) ∧
      items sys a u = items sys a v := by
  have pointwise := sel_eq_of_not_pinFailBatch good left.1 right.1 left.2 right.2
  exact ⟨pointwise,batchItemsJ_congr pointwise⟩

theorem Safe.unique (h : Safe sys com θ a z β γ)
    (left : Selected sys com θ a z u) (right : Selected sys com θ a z v) :
    (∀ q ∈ shardPairs a.batch.preamble, u q.1 q.2.2 = v q.1 q.2.2) ∧
      items sys a u = items sys a v :=
  unique_at (safe_iff.mp h).1 left right

/-- An unbalanced pinned selection has every denominator nonzero
and a nonzero aggregate. No pole hypothesis is needed. -/
theorem Safe.detect (h : Safe sys com θ a z β γ)
    (selected : Selected sys com θ a z u) (bad : ¬ Balanced (items sys a u)) :
    (∀ it ∈ items sys a u, β + (fpPoly it.2).eval γ ≠ 0) ∧
      lookupSum β γ (items sys a u) ≠ 0 := by
  obtain ⟨_,hb,hg⟩ := safe_iff.mp h
  have first : (balPoly (items sys a u)).eval (C β) ≠ 0 :=
    fun hit => hb ⟨u,selected.1,selected.2,bad,hit⟩
  exact of_eval_balPoly_ne_zero (fun hit => hg ⟨u,selected.1,selected.2,bad,first,hit⟩)

theorem Safe.balanced (h : Safe sys com θ a z β γ)
    (selected : Selected sys com θ a z u)
    (zero : (∀ it ∈ items sys a u, β + (fpPoly it.2).eval γ ≠ 0) →
      lookupSum β γ (items sys a u) = 0) :
    Balanced (items sys a u) := by
  by_contra bad
  obtain ⟨clear,nonzero⟩ := h.detect selected bad
  exact nonzero (zero clear)

theorem Safe.of_zero (h : Safe sys com θ a z β γ)
    (selected : Selected sys com θ a z u) (zero : lookupSum β γ (items sys a u) = 0) :
    Balanced (items sys a u) :=
  h.balanced selected (fun _ => zero)

theorem Safe.all_balanced (h : Safe sys com θ a z β γ)
    (selected : Selected sys com θ a z u)
    (zero : (∀ it ∈ items sys a u, β + (fpPoly it.2).eval γ ≠ 0) →
      lookupSum β γ (items sys a u) = 0) :
    ∀ v : Choice sys, Selected sys com θ a z v →
      (∀ q ∈ shardPairs a.batch.preamble, u q.1 q.2.2 = v q.1 q.2.2) ∧
      Balanced (items sys a v) := by
  intro v other
  obtain ⟨atPairs,equal⟩ := h.unique selected other
  exact ⟨atPairs,equal ▸ h.balanced selected zero⟩

end Cryptix.CertiAkita.V7.DrawPins

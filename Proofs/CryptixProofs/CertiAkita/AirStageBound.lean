import Cryptix.CertiAkita.DisclosureBudget
import CryptixProofs.CertiAkita.CommitBinding
import CryptixProofs.CertiAkita.AirBudget

/-!
# An exact partition of the disclosed verifier's computational term

There is one measured output. The deterministic selector attributes an
alternate disclosure to at most one layer of the actual commitment.
The probability identity below needs no independence of layers, columns,
matrix views, oracle queries, or the prover output.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir.Disclosure

open Fp128
open Fp128.CommitBinding (Stage Evidence)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Qrom (measProb sqNorm proj measProb_mono)
open scoped Classical

variable {W : Type} [Fintype W] (A : Qrom.Prover (Key 9) Digest64 W) (Q : ℕ)

/-- A four-way partition measured on the final state of the same prover. -/
private theorem partition (event : W → Oracle 9 → Prop) (pick : W → Option Stage) :
    Qrom.probability A Qrom.xor Q (fun w H => event w H ∧ (pick w).isSome = true) =
    Qrom.probability A Qrom.xor Q (fun w H => event w H ∧ pick w = some .a) +
    Qrom.probability A Qrom.xor Q (fun w H => event w H ∧ pick w = some .b) +
    Qrom.probability A Qrom.xor Q (fun w H => event w H ∧ pick w = some .first) +
    Qrom.probability A Qrom.xor Q (fun w H => event w H ∧ pick w = some .last) := by
  simp only [Qrom.probability, ← mul_add]
  congr 1
  simp only [measProb, sqNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun s _ => ?_
  cases e : pick s.2.2 with
  | none => simp [proj, e]
  | some j => cases j <;> simp [proj, e]

theorem monotone (P R : W → Oracle 9 → Prop) (h : ∀ w H, P w H → R w H) :
    Qrom.probability A Qrom.xor Q P ≤ Qrom.probability A Qrom.xor Q R := by
  unfold Qrom.probability
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun H _ => ?_
  apply measProb_mono
  exact fun s => h s.2.2 H

variable (s : Setup) (g : Grid) (input : W → ByteArray)

def layer (event : W → Oracle 9 → Prop) (j : Stage) :=
  Qrom.probability A Qrom.xor Q (fun w H => event w H ∧ MapEvent s g (input w) j)

def layers (event : W → Oracle 9 → Prop) :=
  layer A Q s g input event .a + layer A Q s g input event .b +
    layer A Q s g input event .first + layer A Q s g input event .last

private theorem stage_some (s : Setup) (g : Grid) (b : ByteArray) :
    (stage? s g b).isSome = true ↔ OtherGrid s g b := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨j,h⟩
    exact mapEvent_otherGrid _ _ _ ((stage_iff _ _ _ _).mp h)
  · intro h
    obtain ⟨j,m⟩ := otherGrid_maps _ _ _ h
    exact ⟨j,(stage_iff _ _ _ _).mpr m⟩

theorem layer_partition (event : W → Oracle 9 → Prop) :
    Qrom.probability A Qrom.xor Q (fun w H => event w H ∧ OtherGrid s g (input w)) =
      layers A Q s g input event := by
  simpa only [stage_some, stage_iff, layers, layer] using
    partition A Q event (fun w => stage? s g (input w))

/-- This evidence check uses only the measured bytes and the public
parameters. It does not consult the verifier or make another oracle query. -/
def supplies (s : Setup) (g : Grid) (b : ByteArray) (j : Stage) :=
  ∃ e, evidence? s g b j = some e ∧ Evidence.check s e = true

theorem supplies_iff (s : Setup) (g : Grid) (b : ByteArray) (j : Stage) :
    supplies s g b j ↔ MapEvent s g b j := by
  constructor
  · rintro ⟨e,h,_⟩
    exact (evidence_checked s g b j e h).1
  · exact mapEvent_evidence s g b j

/-- Explicit per-adversary computational premises. No circuit-cost
restriction on a quantum prover follows from its query count alone. -/
def Within (l : Limits) : Prop :=
  ∀ j, Qrom.probability A Qrom.xor Q (fun w _ => supplies s g (input w) j) ≤
    AirBudget.amount (l.atStage j)

theorem bound_layers (event : W → Oracle 9 → Prop) (l : Limits)
    (paid : Within A Q s g input l) :
    layers A Q s g input event ≤ AirBudget.amount l.total := by
  have each (j : Stage) :
      layer A Q s g input event j ≤ AirBudget.amount (l.atStage j) := by
    refine le_trans ?_ (paid j)
    apply monotone
    exact fun w _ h => (supplies_iff ..).mpr h.2
  simp only [Limits.total, AirBudget.amount_add]
  exact add_le_add (add_le_add (add_le_add (each .a) (each .b)) (each .first)) (each .last)

end Cryptix.CertiAkita.OuterAir.Disclosure

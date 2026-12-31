import CryptixProofs.CertiAkita.MutableProgress
import CryptixProofs.CertiAkita.LinkedPathProgress

/-!
# Restrict a compressed database to its auxiliary and chain addresses

The support of either projection injects into the support of the
joint database. Updating an auxiliary key leaves the chain projection
unchanged, and updating a chain key leaves every auxiliary answer intact.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.LiveChain

open Cryptix.CertiFRI.Qrom
open Chain (Row)
open scoped Classical

abbrev Domain (A M : Type) := A ⊕ Chain.Key M
abbrev Table (A M : Type) (k : ℕ) := Domain A M → Option (Row k)
abbrev Aux (A : Type) (k : ℕ) := A → Option (Row k)

section Support

variable {X Z Y : Type} [Fintype X] [Fintype Z]

theorem size (D : Z → Option Y) {e : X → Z} (inj : Function.Injective e) :
    dbSize (D ∘ e) ≤ dbSize D := by
  unfold dbSize
  refine Finset.card_le_card_of_injOn e ?_ inj.injOn
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩

end Support

section Sides

variable {A M : Type} {k : ℕ} [Fintype A] [Fintype M] (D : Table A M k)

theorem aux_size : dbSize (D ∘ Sum.inl) ≤ dbSize D :=
  size D Sum.inl_injective

theorem chain_size : dbSize (D ∘ Sum.inr) ≤ dbSize D :=
  size D Sum.inr_injective

end Sides

section Updates

variable {A B Y : Type} [DecidableEq A] [DecidableEq B]
    (D : A ⊕ B → Option Y) (a : A) (b : B) (y : Y)

theorem left_left :
    Function.update D (.inl a) (some y) ∘ Sum.inl =
      Function.update (D ∘ Sum.inl) a (some y) := by
  funext x
  by_cases h : x = a
  · subst x
    rw [Function.comp_apply,Function.update_self,Function.update_self]
  · have ne : (Sum.inl x : A ⊕ B) ≠ Sum.inl a := fun e => h (Sum.inl.inj e)
    rw [Function.comp_apply,Function.update_of_ne ne,Function.update_of_ne h,Function.comp_apply]

theorem left_right :
    Function.update D (.inl a) (some y) ∘ Sum.inr = D ∘ Sum.inr := by
  funext x
  have ne : (Sum.inr x : A ⊕ B) ≠ Sum.inl a := by simp
  rw [Function.comp_apply,Function.update_of_ne ne,Function.comp_apply]

theorem right_left :
    Function.update D (.inr b) (some y) ∘ Sum.inl = D ∘ Sum.inl := by
  funext x
  have ne : (Sum.inl x : A ⊕ B) ≠ Sum.inr b := by simp
  rw [Function.comp_apply,Function.update_of_ne ne,Function.comp_apply]

theorem right_right :
    Function.update D (.inr b) (some y) ∘ Sum.inr =
      Function.update (D ∘ Sum.inr) b (some y) := by
  funext x
  by_cases h : x = b
  · subst x
    rw [Function.comp_apply,Function.update_self,Function.update_self]
  · have ne : (Sum.inr x : A ⊕ B) ≠ Sum.inr b := fun e => h (Sum.inr.inj e)
    rw [Function.comp_apply,Function.update_of_ne ne,Function.update_of_ne h,Function.comp_apply]

end Updates

section Extension

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    {B : (X → Option Y) → Prop} {N : ℕ} {δ : ℝ}

/-- Adding a previously missing answer preserves a monotone event. -/
theorem preserves (progress : Progress B N δ) {D : X → Option Y} {x : X}
    (absent : D x = none) (hit : B D) (y : Y) :
    B (Function.update D x (some y)) := by
  refine progress.mono ?_ hit
  intro z v old
  have ne : z ≠ x := by rintro rfl; rw [absent] at old; contradiction
  rwa [Function.update_of_ne ne]

end Extension

end Cryptix.CertiAkita.Qrom.LiveChain

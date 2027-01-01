import CryptixProofs.CertiAkita.WideMemorySound

/-!
# Two sequential LogUp tests for the wide verifier

The AIR uses α minus the tuple fingerprint at β. In the STARK
balance polynomial the corresponding coordinates are −α and β.
All interactions, including the negated public boundary, are fixed
before α. The second test allows any preceding α.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideBalance

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiAkita.WideMemory
open Oracle (FractionLE)
open Polynomial

section General
variable {K : Type} [Field K]
abbrev Bus (K : Type) := List (K × List K)

def rational (xs : Bus K) (α β : K) :=
  (xs.map fun it => it.1 / (α - (fpPoly it.2).eval β)).sum

def first (xs : Bus K) (α : K) :=
  ¬ Balanced xs ∧ (balPoly xs).eval (C (-α)) = 0

def second (xs : Bus K) (α β : K) :=
  (balPoly xs).eval (C (-α)) ≠ 0 ∧ ((balPoly xs).eval (C (-α))).eval β = 0

theorem sign (xs : Bus K) (α β : K) :
    lookupSum (-α) β xs = -rational xs α β := by
  induction xs with
  | nil => simp [lookupSum,rational]
  | cons x xs ih =>
    have e : -α + (fpPoly x.2).eval β = -(α - (fpPoly x.2).eval β) := by ring
    simp only [lookupSum, rational, List.map_cons, List.sum_cons] at ih ⊢
    rw [e,div_neg,ih]
    ring

theorem detect {xs : Bus K} {α β : K} (bad : ¬ Balanced xs)
    (h₁ : ¬ first xs α) (h₂ : ¬ second xs α β) :
    (∀ it ∈ xs, α - (fpPoly it.2).eval β ≠ 0) ∧ rational xs α β ≠ 0 := by
  have nz : (balPoly xs).eval (C (-α)) ≠ 0 := fun h => h₁ ⟨bad,h⟩
  obtain ⟨hd,hs⟩ := of_eval_balPoly_ne_zero
    (items := xs) (b := -α) (c := β) (fun eq => h₂ ⟨nz,eq⟩)
  rw [sign, neg_ne_zero] at hs
  refine ⟨fun it mem h => hd it mem ?_,hs⟩
  rw [sub_eq_zero.mp h, neg_add_cancel]

theorem balanced {xs : Bus K} {α β : K} (h₁ : ¬ first xs α) (h₂ : ¬ second xs α β)
    (zero : (∀ it ∈ xs, α - (fpPoly it.2).eval β ≠ 0) → rational xs α β = 0) :
    Balanced xs := by
  by_contra bad
  obtain ⟨nz,ne⟩ := detect bad h₁ h₂
  exact ne (zero nz)

variable [Fintype K]

theorem first_fraction (xs : Bus K) :
    FractionLE (first xs) ((2 * xs.length : ℕ) / Fintype.card K) := by
  classical
  by_cases ok : Balanced xs
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun _ h => h.1 ok
  obtain ⟨b,card,cover⟩ := fractionLE_balPoly_beta ok
  refine ⟨b.image (fun x => -x),le_trans (Nat.cast_le.mpr Finset.card_image_le) card,?_⟩
  intro x hx
  exact Finset.mem_image.mpr ⟨-x,cover _ hx.2,neg_neg x⟩

theorem second_fraction {xs : Bus K} {width : ℕ} (hw : ∀ it ∈ xs, it.2.length ≤ width)
    (α : K) :
    FractionLE (second xs α) ((2 * xs.length * width : ℕ) / Fintype.card K) := by
  by_cases h : (balPoly xs).eval (C (-α)) = 0
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun _ hit => hit.1 h
  exact (fractionLE_balPoly_gamma hw h).mono_left fun _ hit => hit.2
end General

def price : ℝ := 1 / 2 ^ 279

structure Fits (xs : Bus Fp5Model) : Prop where
  count : xs.length ≤ 2^32
  width : ∀ it ∈ xs, it.2.length ≤ 128

theorem fraction_budget {n : ℕ} (h : n ≤ 2^40) :
    (n : ℝ) / Fintype.card Fp5Model ≤ price := by
  have size : 2^319 ≤ Fintype.card Fp5Model := by
    rw [Fp5Model.card_fp5Model]
    decide +kernel
  have num : (n : ℝ) ≤ (2:ℝ)^40 := by exact_mod_cast h
  have denom : (2:ℝ)^319 ≤ (Fintype.card Fp5Model : ℝ) := by exact_mod_cast size
  calc
    _ ≤ (2:ℝ)^40 / (Fintype.card Fp5Model : ℝ) :=
      div_le_div_of_nonneg_right num (Nat.cast_nonneg _)
    _ ≤ (2:ℝ)^40 / (2:ℝ)^319 := div_le_div_of_nonneg_left (by positivity) (by positivity) denom
    _ = price := by unfold price; rw [show 319 = 40+279 from rfl,pow_add]; field_simp

theorem rates {xs : Bus Fp5Model} (fit : Fits xs) :
    FractionLE (first xs) price ∧ ∀ α, FractionLE (second xs α) price := by
  have bound := fit.count
  exact ⟨(first_fraction xs).mono_right (fraction_budget (by omega)),
    fun α => (second_fraction fit.width α).mono_right (fraction_budget (by omega))⟩

theorem sound {trace : List Row} {size : ℕ} {other : List WideSupply.Triple}
    {rest all : List Item} {α β : Fp5Model}
    (layout : Layout trace size other rest all)
    (rows : trace.length ≤ 2^32) (extra : other.length ≤ 32 * trace.length)
    (fit : size ≤ 2^24)
    (h₁ : ¬ first all α) (h₂ : ¬ second all α β)
    (zero : (∀ it ∈ all, α - (fpPoly it.2).eval β ≠ 0) → rational all α β = 0) :
    Sound trace size :=
  sound_of_global layout (balanced h₁ h₂ zero) rows extra fit

end Cryptix.CertiAkita.WideBalance

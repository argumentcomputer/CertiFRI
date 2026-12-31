import CryptixProofs.CertiAkita.BlindedSaltCoupling

/-!
# Tighter privacy for position-separated salted inputs

If the location identifies both the position and the salt, a fixed
query can match at most one position. The query amplitude bound then
has no dependence on the total number of unopened positions.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Salt

open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiWHIR.WhirZk Observer

variable {X W Y I B : Type*}

theorem numeric_indexed {q : ℕ} (queries : q ≤ 2^64) :
    2 * q * Real.sqrt (1 / (Fintype.card Salt64 : ℝ)) ≤ 1 / (2:ℝ)^191 := by
  have qr : (q : ℝ) ≤ 2^64 := by exact_mod_cast queries
  have root : Real.sqrt (1 / (Fintype.card Salt64 : ℝ)) ≤ 1 / (2:ℝ)^256 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [card_salt64, Nat.cast_pow, Nat.cast_ofNat, show 512 = 256*2 by decide,
      pow_mul, div_pow, one_pow]
  calc
    _ ≤ 2 * (2:ℝ)^64 * (1 / (2:ℝ)^256) :=
      mul_le_mul (mul_le_mul_of_nonneg_left qr (by norm_num)) root
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by norm_num

private theorem mono {p r : Prop} (h : p → r) : indicator p ≤ indicator r := by
  by_cases hp : p
  · simp [indicator, hp, h hp]
  · rw [indicator, ite_eq_right hp, indicator]
    split <;> norm_num

variable [DecidableEq I] (location : I → Salt64 → X)
  (index : ∀ σ : I → Salt64, Function.Injective (fun i => location i (σ i)))
  (salt : ∀ i, Function.Injective (location i))
include index salt

/-- Distinctness within every vector plus rowwise injectivity implies
joint injectivity, even for entries taken from different vectors. -/
theorem identify {i j : I} {s t : Salt64} (h : location i s = location j t) :
    i = j ∧ s = t := by
  by_cases ij : i = j
  · subst j
    exact ⟨rfl, salt i h⟩
  · let σ : I → Salt64 := Function.update (fun _ => t) i s
    have eq : location i (σ i) = location j (σ j) := by
      simpa only [σ, Function.update_self, Function.update_of_ne (Ne.symm ij)] using h
    exact False.elim (ij (index σ eq))

variable [Fintype I]

theorem indexed_rare :
    Rare (fun (σ : I → Salt64) x => ∃ i, x = location i (σ i))
      (1 / (Fintype.card Salt64 : ℝ)) := by
  intro x
  by_cases any : ∃ (i : I) (s : Salt64), x = location i s
  · obtain ⟨i,s,rfl⟩ := any
    refine le_trans (avg_mono ?_) (coordinate i (some s))
    intro σ
    apply mono
    rintro ⟨j,e⟩
    obtain ⟨rfl,matchSalt⟩ := identify location index salt e
    exact congrArg some matchSalt
  · have miss (σ : I → Salt64) : ¬∃ i, x = location i (σ i) :=
      fun ⟨i,e⟩ => any ⟨i,σ i,e⟩
    simp only [indicator, ite_eq_right (miss _), avg_zero]
    positivity

variable [Fintype X] [Fintype W]

theorem indexed_gap (obs : Strategy X W Y) (aux : Aux X W) (q : ℕ)
    (H : X → Y) (G : (I → Salt64) → X → Y) (queries : q ≤ 2^64)
    (off : ∀ σ x, (∀ i, x ≠ location i (σ i)) → G σ x = H x) :
    |avg (fun σ => accept obs aux q (G σ)) - accept obs aux q H| ≤ 1 / (2:ℝ)^191 :=
  (gap obs aux q H G _ (fun σ x miss => off σ x fun i e => miss ⟨i,e⟩)
    (indexed_rare location index salt)).trans (numeric_indexed queries)

omit index salt

variable [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- Indexed version of the real-to-ideal random-oracle comparison. -/
theorem indexed64 (view : (X → Y) → (I → Y) → B) (obs : B → Strategy X W Y)
    (aux : B → Aux X W) (q : B → ℕ) (queries : ∀ b, q b ≤ 2^64)
    (index : ∀ σ : I → Salt64, Function.Injective (fun i => location i (σ i)))
    (salt : ∀ i, Function.Injective (location i))
    (off : ∀ (σ : I → Salt64) (G H : X → Y) (d : I → Y),
      (∀ x, (∀ i, x ≠ location i (σ i)) → G x = H x) → view G d = view H d) :
    |real64 location view obs aux q - ideal64 view obs aux q| ≤ 1 / (2:ℝ)^191 := by
  rw [real_programmed location view obs aux q index, ideal64]
  refine abs_avg_sub_le fun H => abs_avg_sub_le fun d => ?_
  have same (σ : I → Salt64) : view (programmed location H d σ) d = view H d :=
    off σ _ _ _ (programmed_off location H d σ)
  simp only [run, same]
  exact indexed_gap location index salt _ _ _ H (programmed location H d)
    (queries (view H d)) (programmed_off location H d)

end Cryptix.CertiAkita.BlindedHop.Salt

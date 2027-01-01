import CryptixProofs.CertiAkita.LinkPathColor

/-!
# QROM price of a false-to-true transition at any of 32 rounds

The adversary queries one scalar address space for seed, report,
step and draw inputs. It may use arbitrarily ordered superpositions.
The comparison policy is fixed before the experiment. The measured
output can select all public input and proof bytes.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Key Full FullAddr)
open Qrom.Chain (Color Frozen overlay)
open Qrom (probability xor Prover)
open scoped Classical
set_option exponentiation.threshold 512

variable {W : Type} [Fintype W] (L : Policy) (select : W → Input)
    (A : Prover FullAddr Digest64 W) (Q : ℕ)

def roundCost (Q : ℕ) :=
  128 * Qrom.Chain.price Q 35 density

def cost (Q : ℕ) := 32 * roundCost Q

private theorem price_mono (Q : ℕ) {i : ℕ} (bound : i < 32) :
    Qrom.Chain.price Q ((i+1+2)+1) density ≤ Qrom.Chain.price Q 35 density := by
  have a : (((i+1+2+1 : ℕ) : ℝ)) ≤ (35 : ℕ) := by exact_mod_cast (by omega : i+1+2+1 ≤ 35)
  have b : ((Q+1+(i+1+2+1) : ℕ) : ℝ) ≤ ((Q+1+35 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Q+1+(i+1+2+1) ≤ Q+1+35)
  unfold Qrom.Chain.price
  dsimp only
  refine add_le_add ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity))
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 2) (by positivity))
    (max_le_max le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)))
    (density_pos.le.trans (le_max_left _ _)) (by positivity)

theorem fixed_price (i : ℕ) (bound : i < 32) (color : Color) (G : Frozen 15) :
    probability A xor Q (fun w H =>
      event L (select w) (overlay color H G) i ∧
        Good (select w) (overlay color H G) i color) ≤
    Qrom.Chain.price Q (i+1+2+1) density := by
  refine Qrom.Chain.selected_bound Key.prev (i+1+2) (test L (frozen G))
    (fun w => steps (select w) (i+1)) (fun w => (select w).seed.root)
    _ A Q density_pos.le (fun ms _ => test_rate L _ ms)
    (fun w => layout _ _) (fun w => steps_size _ _) ?_
  intro w H hit
  dsimp only
  rw [path_eq]
  exact fun _ path clean => separated bound hit.1 hit.2 path clean

theorem round_bound (i : ℕ) (bound : i < 32) :
    probability A xor Q (fun w H => event L (select w) H i) ≤ roundCost Q := by
  apply Qrom.Chain.mask_bound 15 A Q _ (fun color w H => Good (select w) H i color)
    (Qrom.Chain.price Q 35 density) (fun w H _ => good_plenty _ _ _ bound)
  intro color G U inst B who
  exact (fixed_price L (select ∘ who) B Q i bound color G).trans (price_mono Q bound)

def Marked (L : Policy) (p : Input) (H : Full) := ∃ i, i < 32 ∧ event L p H i

theorem marked_bound :
    probability A xor Q (fun w H => Marked L (select w) H) ≤ cost Q := by
  have h := Qrom.Chain.probability_union A Q (fun i w H => event L (select w) H i)
    32 (roundCost Q) (round_bound L select A Q)
  simpa only [Nat.cast_ofNat,Marked,cost] using h

end Cryptix.CertiAkita.LinkPath

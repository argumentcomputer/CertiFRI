import CryptixProofs.CertiAkita.DirectControlLoopHit

/-!
# The fixed-query serial waiting law

One step may depend on the external input and the live lane. Only
the current input and oracle need to satisfy the rate equations.
The hit identity is exact for each requested family. Unused
preparations contribute factor one after the final success.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open TraceLine (Hash)
open scoped Classical

namespace Loop

theorem hit {I Y : Type} [Fintype Y] {m q : ℕ}
    (step : Law (I × Fin (m+1)) (Option Y)) (has : Can q step) (R : ℕ)
    (i : I) (H : Hash) (miss : Fin (m+1) → ℝ) (take : Fin (m+1) → Y → ℝ)
    (rates : ∀ j f, step (i,j) H f = miss j * f none + ∑ y, take j y * f (some y))
    (ys : Fin (m+1) → Y) :
    program step R i H (fun out => if out = some ys then 1 else 0) =
      wait miss (fun j => take j (ys j)) R := by
  have valid : Rates step i H [] miss take := by
    intro j slot atSlot
    have same : slot = j := Fin.ext (by simpa using atSlot)
    rw [same]
    exact rates j
  have test : ((fun out => if out = some ys then (1:ℝ) else 0) ∘ finish (m+1)) =
      indicator (List.ofFn ys) := by
    funext acc
    simp only [Function.comp_apply,finish_iff,indicator]
  rw [program,test]
  exact suffix_hit step i H has R [] miss take (Nat.zero_add _) valid ys

end Loop

theorem can_wait {I Y : Type} [Fintype Y] {m q : ℕ}
    (step : Law (I × Fin (m+1)) (Option Y)) (has : Can q step) (R : ℕ) :
    ∃ p : Law I (Option (Fin (m+1) → Y)), Can (R*q) p ∧
      ∀ i H (miss : Fin (m+1) → ℝ) (take : Fin (m+1) → Y → ℝ),
        (∀ j f, step (i,j) H f = miss j * f none + ∑ y, take j y * f (some y)) →
        ∀ ys, p i H (fun out => if out = some ys then 1 else 0) =
          wait miss (fun j => take j (ys j)) R :=
  ⟨Loop.program step R,Loop.can_program step has R,Loop.hit step has R⟩

/-- The same construction indexed by a positive profile width. -/
theorem can_wait_pos {I Y : Type} [Fintype Y] {m q : ℕ} (pos : 0 < m)
    (step : Law (I × Fin m) (Option Y)) (has : Can q step) (R : ℕ) :
    ∃ p : Law I (Option (Fin m → Y)), Can (R*q) p ∧
      ∀ i H (miss : Fin m → ℝ) (take : Fin m → Y → ℝ),
        (∀ j f, step (i,j) H f = miss j * f none + ∑ y, take j y * f (some y)) →
        ∀ ys, p i H (fun out => if out = some ys then 1 else 0) =
          wait miss (fun j => take j (ys j)) R := by
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ n => exact can_wait step has R

end Cryptix.CertiAkita.Direct.Control

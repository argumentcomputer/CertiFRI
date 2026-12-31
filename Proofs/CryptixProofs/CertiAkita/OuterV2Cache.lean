import Cryptix.CertiAkita.OuterV2Cache
import CryptixProofs.CertiAkita.OuterGkr

/-!
# Correctness of the prover's incremental child-table fold

For each child column, binding its next low parent bit agrees with
interpolating the corresponding entries before evaluation. On complete
pairs of rows the equality holds at every index, including lookups past
the end of the table, so the remaining point need not have a fixed length.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Cache

open Fp128 OuterLogUp

variable (fan : Fan) (table : Array Node) (r : Ext)

theorem shrink_size : (shrink fan table r).size = table.size / 2 := by
  simp [shrink]

theorem shrink_size_pow {n : ℕ} (size : table.size = 2^(n+1+fan.bits)) :
    (shrink fan table r).size = 2^(n+fan.bits) := by
  rw [shrink_size, size, show n+1+fan.bits = n+fan.bits+1 by omega, Nat.pow_succ,
    Nat.mul_div_cancel _ (by decide)]

private theorem past (xs : Array Node) (i : ℕ) (h : xs.size ≤ i) :
    lookup xs i = emptyLeaf := by
  rw [lookup, Array.getD, dite_eq_right (not_lt.mpr h)]

/-- Reindex a single materialized column, preserving empty-leaf padding. -/
theorem lookup_shrink (aligned : 2 * 2^fan.bits ∣ table.size)
    (i j : ℕ) (col : j < 2^fan.bits) :
    lookup (shrink fan table r) (2^fan.bits * i + j) =
      foldPair r (lookup table (2^fan.bits * (2*i) + j))
        (lookup table (2^fan.bits * (2*i+1) + j)) := by
  by_cases h : 2^fan.bits * i + j < (shrink fan table r).size
  · rw [lookup, Array.getD, dite_eq_left h]
    change (shrink fan table r)[2^fan.bits * i + j]'h = _
    simp only [shrink, Array.getElem_ofFn, Nat.mul_add_div (Nat.two_pow_pos fan.bits),
      Nat.div_eq_of_lt col, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt col]
    rw [Nat.mul_succ, Nat.add_right_comm]
  · rw [past _ _ (le_of_not_gt h)]
    rw [shrink_size] at h
    obtain ⟨n,size⟩ := aligned
    have bound : table.size ≤ 2^fan.bits * (2*i) + j ∧
        table.size ≤ 2^fan.bits * (2*i+1) + j := by
      cases fan <;> simp only [Fan.bits, Nat.reducePow] at * <;> omega
    rw [past _ _ bound.1, past _ _ bound.2]
    simp [foldPair, emptyLeaf]

theorem shrink_eval_aligned (xs : List Ext) (aligned : 2 * 2^fan.bits ∣ table.size) :
    atChildren fan xs (lookup (shrink fan table r)) =
      atChildren fan (r :: xs) (lookup table) := by
  have column (j : ℕ) (col : j < 2^fan.bits) :
      evaluate xs (fun i => lookup (shrink fan table r) (2^fan.bits * i + j)) =
        evaluate (r :: xs) (fun i => lookup table (2^fan.bits * i + j)) := by
    rw [evaluate]
    exact congrArg (evaluate xs) (funext fun i => lookup_shrink fan table r aligned i j col)
  cases fan with
  | two =>
    exact congrArg₂ Children.two (column 0 (by decide)) (column 1 (by decide))
  | four =>
    simp only [atChildren]
    congr 1
    · exact column 0 (by decide)
    · exact column 1 (by decide)
    · exact column 2 (by decide)
    · exact column 3 (by decide)

/-- The scheduled case, with the remaining evaluation point unrestricted. -/
theorem shrink_eval (xs : List Ext) {n : ℕ} (size : table.size = 2^(n+1+fan.bits)) :
    atChildren fan xs (lookup (shrink fan table r)) =
      atChildren fan (r :: xs) (lookup table) := by
  apply shrink_eval_aligned
  rw [size, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
  exact Nat.dvd_mul_left _ _

end Cryptix.CertiAkita.OuterGkr.V2.Cache

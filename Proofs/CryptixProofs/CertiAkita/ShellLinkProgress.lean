import CryptixProofs.CertiAkita.ShellLink
import CryptixProofs.CertiAkita.LinkedProgress

/-!
# Compressed database progress for linked shell tests

Each shell level is a class in the linked-digest argument. The row
contains one digest per UInt64 lane.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellLink

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

variable {M : Type} {p : Plan} {level : M → Level p} {test : M → Stream → Prop}

-- The generic argument reserves lane zero. The remaining lane count
-- is 2^64 − 1, written as a numeral for definitional reduction.
theorem unique_parent {D : DB p M} (clean : ¬clash p level D)
    {m n : M} {u v : Stream} (hm : D (.inl m) = some u) (hn : D (.inl n) = some v)
    (same : child p level m u = child p level n v) : m = n :=
  Qrom.Linked.unique_parent (nlanes := 18446744073709551615) (level := level) (D := D) clean hm hn same

variable [DecidableEq M] [Fintype M] (p : Plan) (level : M → Level p) (test : M → Stream → Prop)

theorem progress_max {ε : ℝ} (nonneg : 0 ≤ ε) (rate : ∀ m, FractionLE (test m) ε) (N : ℕ) :
    Qrom.Progress (bad p level test) N (max ε ((N:ℝ) / 2^512)) :=
  Qrom.Linked.progress_max (nlanes := 18446744073709551615) level test nonneg rate N

/-- Up to this call count even a late parent insertion costs no more
than the original single-test rate. -/
theorem progress_small (rate : ∀ m, FractionLE (test m) (1 / 2^265))
    (N : ℕ) (hn : N ≤ 2^247) :
    Qrom.Progress (bad p level test) N (1 / 2^265) := by
  have le : (N:ℝ) / 2^512 ≤ 1 / 2^265 := by
    have hN : (N:ℝ) ≤ 2^247 := by exact_mod_cast hn
    refine (div_le_div_of_nonneg_right hN (by positivity : (0:ℝ) ≤ 2^512)).trans_eq ?_
    rw [show 512 = 247 + 265 by decide, pow_add, ← div_div, div_self (by positivity)]
  have bound := progress_max p level test (by positivity) rate N
  rwa [max_eq_left le] at bound

end Cryptix.CertiAkita.Shallow.ShellLink

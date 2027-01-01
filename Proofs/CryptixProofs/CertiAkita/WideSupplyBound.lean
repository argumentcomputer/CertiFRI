import CryptixProofs.CertiAkita.WideSupply

/-!
# A no-wrap bound for the explicit XOR interaction list

The size estimate counts all possible groups even if their selectors
were to overlap. The bound on the other positive terms remains an
explicit premise until the full uncompressed trace is connected.
-/

namespace Cryptix.CertiAkita.WideSupply

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Stark.Model (Balanced)

theorem requests_length (w : Row) : (requests w).length ≤ 15 := by
  unfold requests
  split_ifs <;> simp [limbs24,limbs32]

theorem slots_length (p : Row × ℕ) : (slotsAt p).length ≤ 16 := by
  unfold slotsAt
  split <;> simp

private theorem flat_bound {α β : Type} {f : α → List β} {k : ℕ}
    (bound : ∀ a, (f a).length ≤ k) (xs : List α) :
    (xs.flatMap f).length ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (bound a)

theorem bus_length (trace : List Row) (other : List Triple) :
    (bus trace other).length ≤ 31 * trace.length + other.length := by
  have demand := flat_bound requests_length trace
  have supply := flat_bound slots_length trace.zipIdx
  rw [List.length_zipIdx] at supply
  simp only [bus,items,List.length_append,List.length_map]
  omega

variable {trace : List Row} {other : List Triple}

theorem small (rows : trace.length ≤ 2^32) (extra : other.length ≤ 32 * trace.length) :
    (bus trace other).length < Goldilocks.order := by
  have limit : 63 * 2^32 < Goldilocks.order := by decide
  exact (bus_length trace other).trans_lt (by omega)

theorem of_balance (balanced : Balanced (bus trace other))
    (rows : trace.length ≤ 2^32) (extra : other.length ≤ 32 * trace.length) :
    Exact trace other :=
  ⟨balanced,small rows extra⟩

end Cryptix.CertiAkita.WideSupply

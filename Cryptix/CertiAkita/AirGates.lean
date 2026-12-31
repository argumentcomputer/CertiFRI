import Cryptix.CertiAkita.AirMle
import Cryptix.CertiAkita.OuterGoldilocks

/-!
# Quadratic AIR gates for a Goldilocks multiplication row

Columns 0 through 25 are the 16-bit lookup cells in the native row
order. Columns 26 through 29 hold the four overflow flags. The last
two slots pad the column dimension to a power of two. Gates read
the original cells directly at a Boolean row, and their multilinear
extensions at a challenge point.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGoldilocks

def cells (r : Row) : List F :=
  r.cells ++ [r.x.overflow, r.y.overflow, r.quotient.overflow, r.remainder.overflow, 0, 0]

def values (r : Row) : Values := fun j => Ext.embed ((cells r)[j]?.getD 0)

theorem cells_length (r : Row) : (cells r).length = 32 := by
  rw [cells, List.length_append, r.shape.1]
  rfl

/-- The evaluator and the degree proof use the same expressions. -/
inductive Gate where
  | cell (j : Nat)
  | const (a : F)
  | add (a b : Gate)
  | sub (a b : Gate)
  | mul (a b : Gate)

namespace Gate

instance : Add Gate := ⟨add⟩
instance : Sub Gate := ⟨sub⟩
instance : Mul Gate := ⟨mul⟩

def run (v : Values) : Gate → Ext
  | .cell j => v j
  | .const c => Ext.embed c
  | .add a b => run v a + run v b
  | .sub a b => run v a - run v b
  | .mul a b => run v a * run v b

def degree : Gate → Nat
  | .cell _ => 1
  | .const _ => 0
  | .add a b | .sub a b => max a.degree b.degree
  | .mul a b => a.degree + b.degree

/-- Exclusive upper bound on every column index used by this gate. -/
def width : Gate → Nat
  | .cell j => j+1
  | .const _ => 0
  | .add a b | .sub a b | .mul a b => max a.width b.width

private def limb (j : Nat) : Gate := cell j + const (fp chunk) * cell (j+1)

private def pack (j : Nat) : Gate := limb j + const (fp radix) * limb (j+2)

private def word (j flag : Nat) : List Gate :=
  [cell flag * (cell flag - const 1),
   cell flag * limb j,
   (limb (j+2) + const 1) - (limb (j+4) + const (fp radix) * cell flag)]

/-- The four words start at 0, 6, 12 and 18. The biased carry starts
at 24 and is shared by the low and high multiplication equations. -/
def expressions : List Gate :=
  let b := const (fp radix)
  let low := (limb 0 * limb 6 + b) - (limb 12 + limb 18 + b * limb 24)
  let high := (limb 2 * pack 6 + limb 0 * limb 8 + limb 24) -
    (limb 14 + const (fp (radix-1)) * pack 12 + limb 20 + const 1)
  word 0 26 ++ word 6 27 ++ word 12 28 ++ word 18 29 ++ [low, high]

theorem shape : expressions.length = 14 ∧
    ∀ e ∈ expressions, e.degree ≤ 2 ∧ e.width ≤ 30 := by decide +kernel

end Gate

def gates (v : Values) : List Ext := Gate.expressions.map (Gate.run v)

theorem gates_length (v : Values) : (gates v).length = 14 := by
  rw [gates, List.length_map, Gate.shape.1]

private theorem run_congr (e : Gate) {v w : Values} (h : ∀ i, i < e.width → v i = w i) :
    e.run v = e.run w := by
  induction e with
  | const _ => rfl
  | cell j => exact h j (Nat.lt_succ_self j)
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    rw [Gate.width] at h
    rw [Gate.run, Gate.run, ha (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      hb (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]

/-- Columns outside the 32-slot trace cannot affect the gate values. -/
theorem gates_congr {v w : Values} (h : ∀ i, i < 32 → v i = w i) : gates v = gates w := by
  apply List.map_congr_left
  intro e he
  apply run_congr
  have := (Gate.shape.2 e he).2
  exact fun i hi => h i (by omega)

end Cryptix.CertiAkita.OuterAir

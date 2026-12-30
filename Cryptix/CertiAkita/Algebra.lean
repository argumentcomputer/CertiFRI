import Cryptix.CertiAkita.Basic

/-!
# The degree-two cyclotomic ring and quotient lift

Coefficients are in ℤ/qℤ. The ordinary product of the degree-one
representatives differs from the negacyclic product by (X² + 1) times
the product of their high coefficients. The quotient is committed before
the ring evaluation challenge is drawn.
-/

namespace Cryptix.CertiAkita

/-- The coefficient representation of (ℤ/qℤ)[X]/(X² + 1). -/
structure R (q : Nat) where
  re : Fin q
  im : Fin q
  deriving DecidableEq, Repr

namespace R

variable {q : Nat} [NeZero q]

instance : Zero (R q) := ⟨⟨0, 0⟩⟩
instance : Add (R q) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub (R q) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (R q) := ⟨fun x y =>
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

def scale (t : Fin q) (x : R q) : R q := ⟨t * x.re, t * x.im⟩

/-- The k = 1 trace contraction (97) with weights (1-r, r). -/
def trace (r : Fin q) (x : R q) : Fin q := lerp r x.re x.im

def eval (α : Fin q) (x : R q) : Fin q := x.re + α * x.im

/-- Two successive coefficients, as in setup view (35) and source packing (56). -/
def pair (w : Nat → Fin q) (i : Nat) : R q := ⟨w (2*i), w (2*i+1)⟩

omit [NeZero q] in
@[ext] theorem ext {x y : R q} (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
  cases x; cases y; congr

@[simp] theorem zero_re : (0 : R q).re = 0 := rfl
@[simp] theorem zero_im : (0 : R q).im = 0 := rfl
omit [NeZero q] in
section
@[simp] theorem add_re (x y : R q) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : R q) : (x + y).im = x.im + y.im := rfl
@[simp] theorem sub_re (x y : R q) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : R q) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : R q) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : R q) : (x * y).im = x.re * y.im + x.im * y.re := rfl

theorem add_comm (x y : R q) : x + y = y + x := by ext <;> simp <;> grind
theorem add_assoc (x y z : R q) : x + y + z = x + (y + z) := by ext <;> simp <;> grind
theorem mul_comm (x y : R q) : x * y = y * x := by ext <;> simp <;> grind
end

theorem mul_assoc (x y z : R q) : x * y * z = x * (y * z) := by ext <;> simp <;> grind
theorem mul_add (x y z : R q) : x * (y + z) = x * y + x * z := by ext <;> simp <;> grind
theorem add_mul (x y z : R q) : (x + y) * z = x * z + y * z := by ext <;> simp <;> grind

theorem negacyclic : (⟨0, 1⟩ : R q) * ⟨0, 1⟩ = ⟨-1, 0⟩ := by ext <;> simp <;> grind

theorem eval_mul (α : Fin q) (x y : R q) :
    eval α x * eval α y = eval α (x * y) + (α * α + 1) * (x.im * y.im) := by
  simp [eval]
  grind

end R

end Cryptix.CertiAkita

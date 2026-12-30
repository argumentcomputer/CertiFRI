/-!
# Boolean tables in CertiAkita

Coordinates bind low bits first, as in the Akita implementation. A table of
arity n uses addresses 0 through 2^n - 1. All operations here are polynomial
identities, so primality of the modulus is unnecessary.
-/

namespace Cryptix.CertiAkita

variable {q : Nat} [NeZero q]

def lerp (r x y : Fin q) : Fin q := (1 - r) * x + r * y

def bindBit (r : Fin q) (f : Nat → Fin q) (i : Nat) : Fin q :=
  lerp r (f (2*i)) (f (2*i+1))

/-- Multilinear evaluation by successive affine interpolation. -/
def mle : List (Fin q) → (Nat → Fin q) → Fin q
  | [], f => f 0
  | r :: rs, f => mle rs (bindBit r f)

/-- Only the entries within the Boolean cube affect the evaluation. -/
theorem mle_congr (rs : List (Fin q)) {x y : Nat → Fin q}
    (h : ∀ i, i < 2^rs.length → x i = y i) : mle rs x = mle rs y := by
  induction rs generalizing x y with
  | nil => exact h 0 (by simp)
  | cons r rs ih =>
    rw [mle, mle]
    apply ih
    intro i hi
    simp only [List.length_cons, Nat.pow_succ] at h
    rw [bindBit, bindBit, h _ (by omega), h _ (by omega)]

/-- Sum over the n-dimensional Boolean cube, binding low bits first. -/
def cubeSum : Nat → (Nat → Fin q) → Fin q
  | 0, f => f 0
  | n+1, f => cubeSum n (fun i => f (2*i) + f (2*i+1))

/-- The involution-paired range check in §6.1. Apply on the cube before MLE. -/
def mapped (x : Fin q) : Fin q := x * (x + 1)

end Cryptix.CertiAkita

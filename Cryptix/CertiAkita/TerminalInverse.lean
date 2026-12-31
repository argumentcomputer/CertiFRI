import Cryptix.CertiAkita.TerminalSolve

/-!
# Automatic hints for straight-line terminal extraction

For a unit in the quadratic ring over an odd prime field, scale its
conjugate by the inverse scalar norm. Lean's natural power on `Fin q`
uses `Nat.powMod`, which halves the exponent at each recursive call.
The solver validates both hints before using them on the disclosed rows.
-/

namespace Cryptix.CertiAkita.TerminalExtract

variable {q : Nat} [NeZero q]

/-- Product of a ring element and its conjugate, as a scalar. -/
def scalarNorm (x : R q) : Fin q := x.re * x.re + x.im * x.im

/-- Inverse candidate. For a general modulus or a nonunit the caller
must still check that this element times the input is one. -/
def inverse (x : R q) : R q :=
  R.scale (scalarNorm x ^ (q - 2)) ⟨x.re, -x.im⟩

/-- Reconstruct the source blocks from the public terminal statement alone. -/
def autoSolve? (st : Statement q) : Option (Opening st) :=
  solve? st (Fin.ofNat q ((q+1)/2)) (inverse (determinant st))

end Cryptix.CertiAkita.TerminalExtract

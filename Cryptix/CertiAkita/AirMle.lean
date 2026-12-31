import Cryptix.CertiAkita.Fp128Ext

/-!
# Multilinear trace layout for the outer AIR

The low address bits select the row within a column. The high bits
select the column. Every challenge binds the lowest remaining bit.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128

abbrev Trace := Nat → Nat → Ext
abbrev Values := Nat → Ext

def eval : List Ext → Values → Ext
  | [], f => f 0
  | r :: rs, f => eval rs (fun i => (1-r)*f (2*i) + r*f (2*i+1))

def row (xs : List Ext) (t : Trace) : Values := fun j => eval xs (t j)

def packed (n : Nat) (t : Trace) : Values := fun i => t (i / 2^n) (i % 2^n)

/-- One column scalar supplies the point `[r, r², r⁴, …]`. -/
def powers : Nat → Ext → List Ext
  | 0, _ => []
  | n+1, r => r :: powers n (r*r)

@[simp] theorem powers_length (n : Nat) (r : Ext) : (powers n r).length = n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [powers, ih]

end Cryptix.CertiAkita.OuterAir

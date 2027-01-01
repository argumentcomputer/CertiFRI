import Cryptix.CertiAkita.Gadget
import Cryptix.CertiAkita.Packed
import Cryptix.CertiAkita.QuadField

/-!
# Direct-coefficient two-stage commitment over the p275 base field

The source is the active prefix of a zero-extended block grid. Each
position holds 1024 coefficients. The second stage reinterprets each
inner row as four consecutive polynomials with 256 coefficients.
Both public matrices start at index zero in the same setup array.
The caller supplies the setup. This module performs no sampling.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.QuadMatrixCommit

open QuadField (p F)

def digit (x : F) (i : Nat) : F := Gadget.balanced 32768 8 x i

def matrix (setup : Array F) (d width : Nat) : RingMatrix p d 1 (8*width) :=
  fun _ j k => setup.getD (j.val*d + k.val) 0

/-- The polynomial offset is measured in units of d coefficients. -/
def digits (v : Array F) (d width start : Nat) : Fin (8*width) → Poly p d :=
  fun j k => digit (v.getD ((start + j.val/8)*d + k.val) 0) (j.val%8)

def row (setup v : Array F) (d width start : Nat) : Vector F d :=
  Poly.Packed.row (matrix setup d width 0) (digits v d width start)

def inner (setup cells : Array F) (m block : Nat) : Vector F 1024 :=
  row setup cells 1024 m (block*m)

def images (setup cells : Array F) (m n : Nat) : Array F :=
  (Vector.ofFn fun b : Fin n => inner setup cells m b.val).flatten.toArray

def outer (setup imgs : Array F) (n : Nat) : Vector F 256 :=
  row setup imgs 256 (4*n) 0

/-- The block index selects a row of the zero-extended source.
Only the complete commitment fixes the number of blocks. -/
def inner? (setup cells : Array F) (m block : Nat) : Option (Array F) :=
  if 0 < m ∧ 8*m*1024 ≤ setup.size then
    some (inner setup cells m block).toArray
  else none

/-- Images must contain exactly n complete inner rows. -/
def outer? (setup imgs : Array F) (n : Nat) : Option (Array F) :=
  if 0 < n ∧ 8*(4*n)*256 ≤ setup.size ∧ imgs.size = n*1024 then
    some (outer setup imgs n).toArray
  else none

/-- Reject omitted setup coefficients or active data beyond the grid.
Unused setup suffixes and inactive zero cells are permitted. -/
def commit? (setup cells : Array F) (m n : Nat) : Option (Array F) :=
  if 0 < m ∧ 0 < n ∧ 8*m*1024 ≤ setup.size ∧ 8*(4*n)*256 ≤ setup.size ∧
      cells.size ≤ n*m*1024 then
    some (outer setup (images setup cells m n) n).toArray
  else none

end Cryptix.CertiAkita.QuadMatrixCommit

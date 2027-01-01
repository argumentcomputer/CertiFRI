import Cryptix.CertiAkita.Fp128

/-!
# The direct terminal A·z product for both Ix book profiles

At revision 3bb2915 the terminal cache takes the first 4 × 256 rings
from the shared public matrix. Each ring occupies 64 consecutive field
elements, in increasing coefficient order. This exhausts exactly the
65,536-element setup prefix already used by the fp128 reader.

The executable uses packed exact negacyclic multiplication. The four
returned rings are flattened in matrix row order. The caller checks the
response norm and the folded binding to the disclosed t blocks.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookMatrix

open Fp128 (F q)

def centered : Int → F
  | .ofNat n => Fin.ofNat q n
  | .negSucc n => -Fin.ofNat q (n+1)

def matrix (s : Vector F 65536) : RingMatrix q 64 4 256 :=
  fun i j k => s.get ⟨(i.val*256 + j.val)*64 + k.val, Poly.setup_index i j k⟩

def columns (z : Vector Int 16384) (j : Fin 256) : Poly q 64 :=
  fun k => centered (z.get ⟨j.val * 64 + k.val, by omega⟩)

def product (s : Vector F 65536) (z : Vector Int 16384) : Array F :=
  let rows : Vector (Vector F 64) 4 :=
    Vector.ofFn fun i => Poly.Packed.row (matrix s i) (columns z)
  rows.flatten.toArray

def mul? (z : Array Int) : Option (Array F) :=
  if size : z.size = 16384 then
    if z.all (fun x => decide (-32768 ≤ x ∧ x ≤ 32767)) then
      (Fp128.setup? Fp128.seed).map fun s => product s ⟨z,size⟩
    else none
  else none

end Cryptix.CertiAkita.BookMatrix

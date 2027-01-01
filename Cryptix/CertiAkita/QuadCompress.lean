import Cryptix.CertiAkita.Gadget
import Cryptix.CertiAkita.QuadField

/-!
# Two negative-binary compression rows over p275

Each bit plane spans the entire incoming row. Consecutive groups
of d bits form the polynomials for a single negacyclic matrix row.
Both matrices start at coefficient zero of the same setup array.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadCompress

open QuadField (p F)

def matrix (setup : Array F) (d n : Nat) : RingMatrix p d 1 n :=
  Poly.setupMatrix (fun i => setup.getD i 0) d 1 n

variable {m : Nat} [NeZero m]

def digits (d n : Nat) (x : Vector F m) : Fin n → Poly p d :=
  fun j k =>
    let addr := j.val*d+k.val
    let slot : Fin m := ⟨addr % m,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩
    Gadget.binary 128 (x.get slot) (addr / m)

def row (setup : Array F) (d n : Nat) (x : Vector F m) : Vector F d :=
  Poly.Packed.row (matrix setup d n 0) (digits d n x)

def first (setup : Array F) (raw : Vector F 256) : Vector F 32 :=
  row setup 32 1024 raw

def second (setup : Array F) (mid : Vector F 32) : Vector F 16 :=
  row setup 16 256 mid

def compress (setup : Array F) (raw : Vector F 256) : Vector F 16 :=
  second setup (first setup raw)

/-- Require the entire 32,768-scalar first prefix. The second row
uses the first 4,096 scalars of that prefix. -/
def compress? (setup : Array F) (raw : Vector F 256) : Option (Vector F 16) :=
  if 32768 ≤ setup.size then some (compress setup raw) else none

end Cryptix.CertiAkita.QuadCompress

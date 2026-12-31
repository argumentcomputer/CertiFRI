import Cryptix.CertiAkita.ShellRecover

/-!
# Signed matrix witnesses for the unit-shell processor

The matrix dimensions remain part of the type. A witness contains
signed integer differences, before reduction. Validation checks the
coefficient height, nonzero reduction and every homogeneous image
row on the supplied matrix. The height check on an ordinary response
is explicit because the modular row check alone imposes no such limit.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Bind

open Recover (read)

abbrev Packed (d n : Nat) := Vector (Vector F d) n
abbrev Witness (d n : Nat) := Vector (Vector Int d) n

variable {d n r m : Nat}

def signed (a : F) : Int :=
  if a.val ≤ q / 2 then Int.ofNat a.val else Int.ofNat a.val - Int.ofNat q

def difference (x y : Packed d n) : Witness d n :=
  Vector.ofFn fun j => Vector.ofFn fun k => signed (read x j k) - signed (read y j k)

def residue : Int → F
  | .ofNat a => Fin.ofNat q a
  | .negSucc a => -Fin.ofNat q (a+1)

def residues (w : Witness d n) : Packed d n :=
  Vector.ofFn fun j => Vector.ofFn fun k => residue ((w.get j).get k)

def zeros (d n : Nat) : Packed d n := Vector.ofFn fun _ => Vector.ofFn fun _ => 0

def validate (A : RingMatrix q d r n) (bound : Nat) (w : Witness d n) : Bool :=
  let z := residues w
  w.all (fun col => col.all (fun a => decide (a.natAbs ≤ bound))) &&
    z != zeros d n && (Recover.image A z == zeros d r)

def fits (height : Nat) (x : Packed d n) : Bool :=
  x.all fun col => col.all fun a => decide (a.val ≤ height ∨ q ≤ a.val + height)

def boundedCheck (p : Profile) (h height : Nat) (A : RingMatrix q (h*p.d) r n)
    (images : Vector (Packed (h*p.d) r) m) (ds : Recover.Digests m)
    (z : Packed (h*p.d) n) : Bool :=
  fits height z && Recover.check p h A images ds z

def foldHeight (p : Profile) (m radius : Nat) := m * p.w * radius

end Cryptix.CertiAkita.Fp128.UnitShell.Bind

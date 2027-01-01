import Cryptix.CertiAkita.QuadField
import Cryptix.CertiAkita.ShellProfile

/-!
# Signed unit shell in dimension 256 for Prime128Offset275

Keep the existing combinatorial slot. Each signed unit is transferred
by its sign and zero is transferred to zero. This matters for negative
one, whose canonical representative depends on the target modulus.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Cryptix.CertiAkita.QuadShell

open Cryptix.CertiBlake2b (Digest64)
open QuadField (F)

abbrev Slot := Fin (2^267)
abbrev Challenge := Vector F 256

def slot (d : Digest64) : Slot := Fp128.UnitShell.slot .d256 d

def convert (x : Fp128.F) : F := if x = 1 then 1 else if x = -1 then -1 else 0

def original (x : F) : Fp128.F := if x = 1 then 1 else if x = -1 then -1 else 0

def decode (x : Slot) : Challenge :=
  (Fp128.UnitShell.decode 256 64 267 x).map convert

def draw (d : Digest64) : Challenge := decode (slot d)

/-- Recover the signed colex slot on decoded vectors. -/
def encode (v : Challenge) : Nat := Fp128.UnitShell.encode 64 (v.map original)

def isUnit (x : F) : Bool := x == 1 || x == -1
def allowed (x : F) : Bool := x == 0 || isUnit x

def Valid (v : Challenge) : Prop :=
  (v.toList.filter isUnit).length = 64 ∧ v.toList.all allowed = true

/-- Read the signs of the selected coefficients in increasing position
order. A negative unit contributes one and the first unit is bit zero. -/
def signBits : List F → Nat
  | [] => 0
  | x :: xs =>
    if isUnit x then (if x == -1 then 1 else 0) + 2 * signBits xs else signBits xs

def signWord (v : Challenge) : Fin (2^64) := Fin.ofNat _ (signBits v.toList)
def supportRank (v : Challenge) : Fin (2^203) := Fin.ofNat _ (encode v / 2^64)

end Cryptix.CertiAkita.QuadShell

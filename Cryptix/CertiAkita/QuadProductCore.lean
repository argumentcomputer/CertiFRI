import Cryptix.CertiAkita.QuadRing

/-!
# Executable quadratic ring product

The public stride n gives a ring of 4n canonical base scalars. The
right operand is evaluated at X⁻¹ and then used as the first argument
to packed multiplication so its index is the convolution sum index.
All output coefficients are materialized from one packed product.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.QuadProduct

open QuadField (p F E half)

variable {n d : Nat}

def flatten (P : QuadRing.Packed n) : Vector F (4*n) :=
  Vector.ofFn fun i =>
    have pos : 0 < n := by have := i.isLt; omega
    P ⟨i.val/n,(Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩ ⟨i.val%n,Nat.mod_lt _ pos⟩

def sigmaNeg (Q : Poly p d) : Poly p d := fun j =>
  if h : j.val = 0 then Q j else -Q ⟨d-j.val,by omega⟩

def multiply (P Q : Poly p d) : Vector F d :=
  let packed := Poly.Packed.encode Q * Poly.Packed.encode P
  Vector.ofFn (Poly.Packed.residue p d packed)

def product (P Q : Poly p d) : Vector F d := multiply P (sigmaNeg Q)

def project (hn : 0 < n) (C : Vector F (4*n)) : E :=
  ⟨C.get ⟨0,by omega⟩,(C.get ⟨n,by omega⟩ - C.get ⟨3*n,by omega⟩) * half⟩

/-- Scale the quadratic scalar embedding by D/2. -/
def scaled (n : Nat) (z : E) : Vector F (4*n) :=
  let scale := Fin.ofNat p (2*n)
  Vector.ofFn fun k =>
    scale * ((if k.val = 0 then z.re else 0) + (if k.val = n then z.im else 0) -
      (if k.val = 3*n then z.im else 0))

structure Output (n : Nat) where
  left : Vector F (4*n)
  right : Vector F (4*n)
  product : Vector F (4*n)
  raw : Vector F (4*n)
  recovered : E

def compute (V W : QuadRing.Slots n) : Output n :=
  let L := QuadRing.psi V
  let R := QuadRing.psi W
  let left := flatten L
  let right := flatten R
  let direct := QuadRing.dot V W
  ⟨left,right,product left.get right.get,scaled n direct,QuadRing.recover L R⟩

/-- Independently recompute the scalar from the projected product
and compare the inverse packing result to the ordinary slot dot. -/
def agrees (hn : 0 < n) (V W : QuadRing.Slots n) (out : Output n) : Bool :=
  out.recovered == QuadRing.dot V W && project hn out.product == out.recovered

end Cryptix.CertiAkita.QuadProduct

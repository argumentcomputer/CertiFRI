import Cryptix.CertiAkita.Fp128

/-!
# Quadratic opening field for the Jolt TwoNr basis

This is the registered Prime128Offset275 base and the canonical basis
1,u with u²=2. The current v8 singleton rows use another modulus. This
module supplies arithmetic only and never selects a commitment catalog.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadField

abbrev p := 340282366920938463463374607431768211181
abbrev F := Fin p

theorem offset : p = 2^128 - 275 := by decide +kernel
theorem mod_eight : p % 8 = 5 := by decide +kernel
theorem distinct : p ≠ Fp128.q := by decide +kernel

structure E where
  re : F
  im : F
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

def embed (x : F) : E := ⟨x,0⟩
def u : E := ⟨0,1⟩

instance : Zero E := ⟨embed 0⟩
instance : One E := ⟨embed 1⟩
instance : Add E := ⟨fun x y => ⟨x.re+y.re,x.im+y.im⟩⟩
instance : Sub E := ⟨fun x y => ⟨x.re-y.re,x.im-y.im⟩⟩
instance : Neg E := ⟨fun x => ⟨-x.re,-x.im⟩⟩
instance : Mul E := ⟨fun x y =>
  ⟨x.re*y.re + 2*x.im*y.im,x.re*y.im+x.im*y.re⟩⟩

def E.norm (x : E) := x.re*x.re - 2*x.im*x.im
def E.conj (x : E) : E := ⟨x.re,-x.im⟩

instance : Inv E := ⟨fun x =>
  let k := x.norm ^ (p-2)
  ⟨k*x.re,k*(-x.im)⟩⟩

def half : F := Fin.ofNat p ((p+1)/2)
theorem twice_half : 2*half = 1 := by decide +kernel
theorem u_square : u * u = embed 2 := by decide +kernel
theorem u_square_ne_seven : u * u ≠ embed 7 := by decide +kernel

def encode (x : E) := Fp128.le 16 x.re.val ++ Fp128.le 16 x.im.val

end Cryptix.CertiAkita.QuadField

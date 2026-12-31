import Cryptix.CertiAkita.Fp128

/-!
# Quadratic challenge arithmetic over the Akita fp128 field

The two coordinates of `a + b u` are canonical base-field residues.
This candidate basis satisfies `u² = 7`. The proof package checks
primality, the choice of non-square and correspondence to the field.
-/

namespace Cryptix.CertiAkita.Fp128

structure Ext where
  re : F
  im : F
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

namespace Ext

/-- Include a base-field coefficient in the constant coordinate. -/
def embed (a : F) : Ext := ⟨a, 0⟩

def u : Ext := ⟨0, 1⟩

instance : Zero Ext := ⟨embed 0⟩
instance : One Ext := ⟨embed 1⟩
instance : Add Ext := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub Ext := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Neg Ext := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul Ext := ⟨fun x y =>
  ⟨x.re * y.re + 7 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

def conj (x : Ext) : Ext := ⟨x.re, -x.im⟩

def norm (x : Ext) : F := x.re * x.re - 7 * x.im * x.im

/-- Invert the norm by modular powering and scale the conjugate.
The total field operation maps zero to zero. -/
def inv (x : Ext) : Ext :=
  let s := x.norm ^ (q - 2)
  ⟨s * x.re, s * (-x.im)⟩

instance : Inv Ext := ⟨inv⟩
instance : Div Ext := ⟨fun x y => x * y.inv⟩

/-- Use for verifier checks that require a nonzero denominator. -/
def inv? (x : Ext) : Option Ext := if x = 0 then none else some x.inv

@[ext] theorem ext {x y : Ext} (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
  cases x; cases y; congr

@[simp] theorem embed_re (x : F) : (embed x).re = x := rfl
@[simp] theorem embed_im (x : F) : (embed x).im = 0 := rfl
@[simp] theorem zero_re : (0 : Ext).re = 0 := rfl
@[simp] theorem zero_im : (0 : Ext).im = 0 := rfl
@[simp] theorem one_re : (1 : Ext).re = 1 := rfl
@[simp] theorem one_im : (1 : Ext).im = 0 := rfl
@[simp] theorem add_re (x y : Ext) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : Ext) : (x + y).im = x.im + y.im := rfl
@[simp] theorem sub_re (x y : Ext) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : Ext) : (x - y).im = x.im - y.im := rfl
@[simp] theorem neg_re (x : Ext) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : Ext) : (-x).im = -x.im := rfl
@[simp] theorem mul_re (x y : Ext) : (x * y).re = x.re * y.re + 7 * x.im * y.im := rfl
@[simp] theorem mul_im (x y : Ext) : (x * y).im = x.re * y.im + x.im * y.re := rfl

theorem embed_injective {x y : F} (h : embed x = embed y) : x = y := congrArg re h
theorem u_square : u * u = embed 7 := by decide +kernel

end Ext
end Cryptix.CertiAkita.Fp128

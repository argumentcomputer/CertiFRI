import Cryptix.CertiAkita.Fp128
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Integer diagonals for the fp128 and Goldilocks opening link

The five components use the power basis of X⁵ = 3. Each component is
expanded using the 64 bits of its canonical Goldilocks representative.
Integer convolution has exponents from zero through 126. Component
addition wraps at five and contributes a factor of three on a wrap.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkLift

open Cryptix.CertiFRI.P3

abbrev K := ZMod Fp128.q
abbrev Diagonals := Fin 5 → Fin 127 → ℤ

def component (x : Fp5Model) (a : Fin 5) : GoldilocksField :=
  match a.val with
  | 0 => x.c0
  | 1 => x.c1
  | 2 => x.c2
  | 3 => x.c3
  | _ => x.c4

def digit (x : Fp5Model) (a : Fin 5) (u : Fin 64) : ℤ :=
  ((component x a).val / 2^u.val % 2 : ℕ)

theorem digit_eq (x : Fp5Model) (a : Fin 5) (u : Fin 64) :
    digit x a u = if (component x a).val.testBit u.val then 1 else 0 := by
  simp only [digit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  split <;> omega

def slot (a b : Fin 5) : Fin 5 := ⟨(a.val+b.val)%5,by omega⟩

def factor (a b : Fin 5) : ℤ := if 5 ≤ a.val+b.val then 3 else 1

def degree (u v : Fin 64) : Fin 127 := ⟨u.val+v.val,by omega⟩

def convolution (x y : Fp5Model) (a b : Fin 5) (t : Fin 127) : ℤ :=
  ∑ u : Fin 64, ∑ v : Fin 64,
    if degree u v = t then digit x a u * digit y b v else 0

def block (x y : Fp5Model) (a b : Fin 5) : Diagonals :=
  fun k t => if slot a b = k then factor a b * convolution x y a b t else 0

def kernel (x y : Fp5Model) : Diagonals :=
  fun k t => ∑ a : Fin 5, ∑ b : Fin 5, block x y a b k t

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The signed entries represent four times the committed cell. -/
def D (Y : I → J → ℤ) (A : I → Fp5Model) (B : J → Fp5Model) : Diagonals :=
  fun k t => ∑ i, ∑ j, Y i j * kernel (A i) (B j) k t

def cap : ℕ := 2^85 * 2^32 * 13 * 64

variable {R : Type*} [CommRing R]

/-- The first challenge is the bit exponent variable. The second is
the reduced component exponent variable. -/
def evalAt (d : Diagonals) (r s : R) : R :=
  ∑ k, ∑ t, (d k t : R) * r^t.val * s^k.val

def eval (d : Diagonals) (r s : K) : K := evalAt d r s

def reduce (d : Diagonals) : Fp5Model :=
  evalAt d (2 : Fp5Model) Fp5Model.xElem / 4

def left (x : Fp5Model) (r : R) (a : Fin 5) : R :=
  ∑ u : Fin 64, (digit x a u : R) * r^u.val

/-- Each term uses one fixed left component, so both coefficients
remain separable across the two index sets even when s⁵ differs from 3. -/
def right (y : Fp5Model) (r s : R) (a : Fin 5) : R :=
  ∑ b : Fin 5, (factor a b : R) * left y r b * s^(slot a b).val

def separated (X : I → J → K) (A : I → Fp5Model) (B : J → Fp5Model) (r s : K) : K :=
  ∑ a : Fin 5, ∑ i, ∑ j, X i j * left (A i) r a * right (B j) r s a

end Cryptix.CertiAkita.LinkLift

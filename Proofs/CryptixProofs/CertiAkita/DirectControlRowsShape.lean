import CryptixProofs.CertiAkita.DirectControlController
import CryptixProofs.CertiAkita.DirectTailSignMachine
import CryptixProofs.CertiAkita.DirectTailSignRows

/-!
# Scoring normalized differences of two measured tail paths

Both observations carry the same public energy cap, for both paths.
The two main matrix widths differ. The two compression widths are
shared, leaving four admissible shapes. The bound here is the sum
of two measured radii for every shape.
-/

namespace Cryptix.CertiAkita.Direct.Control.Rows

open QuadField (F scalar)
open QuadSuccessor (Columns)
open DigitCheck (shape)
open Product.Physical
open Tail (blocks)
open Tail.Sign (OneScore OneProgram)
open Tail.Rows (pathF pathH PathDisagreement HConflict)
open Fork.Tail (Index Changed)
open TraceLine (Hash)

def limit (a : Profile) := Tail.Sign.R a + Tail.Sign.R a

inductive Shape (a : Profile) : ℕ → ℕ → ℕ → Prop
  | image : Shape a 256 (8*(16*blocks a)) (limit a)
  | opening : Shape a 256 (8*(2*blocks a)) (limit a)
  | first : Shape a 32 1024 (limit a)
  | second : Shape a 16 256 (limit a)

variable {a : Profile} {s : Array F} {d n b : ℕ}

theorem Shape.room (ok : Shape a d n b) : n*d ≤ a.capacity := by
  cases ok <;> cases a <;> decide +kernel

theorem Shape.fits (ok : Shape a d n b) : Pair.Wire.RowFits d n b := by
  cases ok <;> cases a <;> decide +kernel

def Raw (a : Profile) (s : Array F) : Pair.Output → Prop
  | .digest _ _ _ => False
  | .row wide d n b x y =>
    wide = (shape .second a).wide ∧ QuadSetup.Receipt a.capacity s ∧
      Shape a d n b ∧ Pair.SharedRow s x y b

def Kernel (a : Profile) (s : Array F) (wide : Bool) (b : ℕ) (v : Columns d n) :=
  let M := Poly.setupMatrix (fun i => s.getD i 0) d 1 n
  wide = (shape .second a).wide ∧ QuadSetup.Receipt a.capacity s ∧ Shape a d n b ∧
    (∀ (i : Fin n) (k : Fin d), s[i.val*d+k.val]? = some (M 0 i k)) ∧
    v ≠ 0 ∧ Poly.action M v 0 = 0 ∧
    (∀ i k, (scalar (v i k)).valMinAbs.natAbs ≤ b) ∧ Pair.energy v ≤ n*d*b^2

def result (a : Profile) (s : Array F) : Option Pair.Output → Prop
  | some (.row wide _ _ b v zero) => zero = 0 ∧ Kernel a s wide b v
  | _ => False

def score (a : Profile) (s : Array F) : OneScore := fun _ => result a s

variable {wide : Bool} {x y : Columns d n}

theorem kernel_iff :
    Kernel a s wide b (Pair.delta x y) ↔ Raw a s (.row wide d n b x y) := by
  constructor
  · rintro ⟨flag,pin,ok,reads,distinct,zero,short,_⟩
    refine ⟨flag,pin,ok,reads,?_,?_,short⟩
    · intro eq
      apply distinct
      subst y
      funext i k
      apply QuadField.scalar_injective
      rw [Pair.delta,QuadField.scalar_sub,sub_self]
      rfl
    · funext k
      apply QuadField.scalar_injective
      rw [← sub_eq_zero,← Pair.delta_action,zero]
      rfl
  · rintro ⟨flag,pin,ok,reads,distinct,same,short⟩
    have small : ∀ i k, (scalar (Pair.delta x y i k)).valMinAbs.natAbs ≤ b := short
    refine ⟨flag,pin,ok,reads,Pair.delta_ne distinct,?_,small,Pair.energy_bound _ _ small⟩
    funext k
    apply QuadField.scalar_injective
    rw [Pair.delta_action,same,sub_self]
    rfl

theorem normalize_iff (a : Profile) (s : Array F) (item : Pair.Output) :
    result a s (Pair.normalize (some item)) ↔ Raw a s item := by
  cases item with
  | digest => rfl
  | row => exact ⟨fun hit => kernel_iff.mp hit.2,fun hit => ⟨rfl,kernel_iff.mpr hit⟩⟩

theorem result_fits {out : Option Pair.Output} (hit : result a s out) :
    Pair.Wire.Fits out := by
  rcases out with _|(_|_)
  · exact False.elim hit
  · exact False.elim hit
  · exact hit.2.2.2.1.fits

end Cryptix.CertiAkita.Direct.Control.Rows

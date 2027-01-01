import CryptixProofs.CertiAkita.QuadPost
import CryptixProofs.CertiAkita.LinkLiftRate
import CryptixProofs.CertiAkita.LinkSignPower

/-!
# Integer coefficients of the quadratic post-report evaluation

The new base modulus is odd and the diagonal cap lies strictly
below its halfway point. Casting into the extension preserves every
coefficient in these signed ranges. The reported probe coefficients
occupy powers one through 704, leaving the constant term for the
two-variable diagonal evaluation.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadBatch

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open QuadField (p K E L model)
open QuadDraw (Limited)
open LinkLift (Diagonals evalAt row)
open scoped Classical


abbrev Reports := Fin 704 → ℤ

def Bounded (v : Reports) := ∀ i, (v i).natAbs ≤ p / 2

def centered (z : Fin 704 → K) : Reports := fun i => (z i).valMinAbs

def eval (d : Diagonals) (v : Reports) (r s w : L) : L :=
  evalAt d r s + ∑ i, w^(i.val+1) * (v i : L)

theorem cap_le : LinkLift.cap ≤ p / 2 := by decide +kernel

theorem centered_bounded (z : Fin 704 → K) : Bounded (centered z) :=
  fun i => ZMod.natAbs_valMinAbs_le (z i)

theorem centered_cast (z : Fin 704 → K) (i : Fin 704) :
    (centered z i : L) = algebraMap K L (z i) := by
  rw [centered,← map_intCast (algebraMap K L),ZMod.coe_valMinAbs]

theorem eval_centered (d : Diagonals) (z : Fin 704 → K) (r s w : L) :
    eval d (centered z) r s w =
      LinkSign.mix (evalAt d r s) (fun i => algebraMap K L (z i)) w := by
  simp only [eval,LinkSign.mix,centered_cast]

theorem center_self {x : ℤ} (h : x.natAbs ≤ p / 2) : (x : K).valMinAbs = x := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  have odd : (p/2 : ℕ) * 2 < p := by decide +kernel
  exact ⟨rfl,by constructor <;> omega⟩

theorem cast_injective {x y : ℤ} (hx : x.natAbs ≤ p / 2) (hy : y.natAbs ≤ p / 2)
    (eq : (x : L) = (y : L)) : x = y := by
  have base : (x : K) = (y : K) := by
    apply (algebraMap K L).injective
    rw [map_intCast,map_intCast,eq]
  exact (center_self hx).symm.trans
    ((congrArg ZMod.valMinAbs base).trans (center_self hy))

theorem reports_eq {v v' : Reports} (hv : Bounded v) (hv' : Bounded v') :
    (∀ i, (v i : L) = (v' i : L)) ↔ v = v' :=
  ⟨fun eq => funext fun i => cast_injective (hv i) (hv' i) (eq i),by rintro rfl _; rfl⟩

theorem diagonals_eq {d d' : Diagonals} (hd : LinkLift.Bounded d) (hd' : LinkLift.Bounded d') :
    (∀ k t, (d k t : L) = (d' k t : L)) ↔ d = d' := by
  constructor
  · intro eq
    funext k t
    exact cast_injective ((hd k t).trans cap_le) ((hd' k t).trans cap_le) (eq k t)
  · rintro rfl _ _
    rfl

end Cryptix.CertiAkita.QuadBatch

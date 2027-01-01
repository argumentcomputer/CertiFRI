import CryptixProofs.CertiAkita.QuadPartialDirect
import CryptixProofs.CertiAkita.QuadCompress

/-!
# Deterministic alternatives for a compressed partial opening

The D digit array recovers both coordinates of every partial. If
two different partials have the same 16-coefficient image, a differing
digit lies in the D row or one of the two compression rows with equal
matrix action. Every row uses the same setup array.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadRoot (Profile)
open QuadField (p F L)
open QuadProduct (encodeRow)
open QuadMatrixCommit (digits digits_value matrix row row_eq encodeRow_injective)

def dInput (a : Profile) (T : Partial a) : Fin (8*(2*a.width)) → Poly p 256 :=
  digits (planes a T) 256 (2*a.width) 0

def dRow (setup : Array F) (a : Profile) (T : Partial a) : Vector F 256 :=
  row setup (planes a T) 256 (2*a.width) 0

def opening (setup : Array F) (a : Profile) (T : Partial a) : Vector F 16 :=
  QuadCompress.compress setup (dRow setup a T)

def DDisagreement (setup : Array F) (a : Profile) (T U : Partial a) : Prop :=
  (∃ b t i j, dDigit a T b t i j ≠ dDigit a U b t i j) ∧
    Poly.action (matrix setup 256 (2*a.width)) (dInput a T) 0 =
    Poly.action (matrix setup 256 (2*a.width)) (dInput a U) 0

def Collision (setup : Array F) (a : Profile) (T U : Partial a) : Prop :=
  DDisagreement setup a T U ∨ QuadCompress.Collision setup (dRow setup a T) (dRow setup a U)

theorem dInput_injective (a : Profile) : Function.Injective (dInput a) := by
  intro T U eq
  unfold dInput at eq
  funext b j
  rw [← coordinates (T b j),← coordinates (U b j)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have same := digits_value eq (planeSlot b t) j
  rw [Nat.zero_add] at same
  change (planes a T).getD ((2*b.val+t.val)*256+j.val) 0 =
    (planes a U).getD ((2*b.val+t.val)*256+j.val) 0 at same
  rw [planes_at,planes_at] at same
  rw [same]

theorem dRow_action (setup : Array F) (a : Profile) (T : Partial a) (k : Fin 256) :
    (dRow setup a T)[k.val] =
      Poly.action (matrix setup 256 (2*a.width)) (dInput a T) 0 k :=
  row_eq (w := 2*a.width) setup (planes a T) 0 k

theorem dInput_at (a : Profile) (T : Partial a) (b : Fin a.width) (t : Fin 2)
    (i : Fin 8) (j : Fin 256) :
    dInput a T (dColumns a.width ((b,t),i)) j = dDigit a T b t i j := rfl

variable {a : Profile} {T U : Partial a} {setup cells : Array F} {point : List L}

attribute [local irreducible] dRow dInput Poly.action QuadCompress.compress

theorem d_disagreement (ne : T ≠ U) (same : dRow setup a T = dRow setup a U) :
    DDisagreement setup a T U := by
  constructor
  · by_contra none
    apply ne
    apply dInput_injective a
    funext col j
    obtain ⟨⟨⟨b,t⟩,i⟩,rfl⟩ := (dColumns a.width).surjective col
    rw [dInput_at,dInput_at]
    exact Classical.byContradiction fun diff => none ⟨b,t,i,j,diff⟩
  · funext k
    rw [← dRow_action,← dRow_action,same]

theorem binding (ne : T ≠ U) (same : opening setup a T = opening setup a U) :
    Collision setup a T U := by
  by_cases eq : dRow setup a T = dRow setup a U
  · exact .inl (d_disagreement ne eq)
  · exact .inr (QuadCompress.binding eq same)

theorem identical_or_collision (same : opening setup a T = opening setup a U) :
    T = U ∨ Collision setup a T U := by
  by_cases eq : T = U
  · exact .inl eq
  · exact .inr (binding eq same)

theorem binding_bytes (ne : T ≠ U)
    (same : encodeRow (opening setup a T) = encodeRow (opening setup a U)) :
    Collision setup a T U :=
  binding ne (encodeRow_injective same)

theorem direct_or_collision (size : point.length = a.nv)
    (same : opening setup a T = opening setup a (e a cells point)) :
    dEval a point T = QuadCube.evaluate a.nv (QuadDot.embedded (grid a cells)) point ∨
      Collision setup a T (e a cells point) := by
  rcases identical_or_collision same with eq | hit
  · rw [eq]
    exact .inl (direct a cells point size)
  · exact .inr hit

theorem direct_or_collision_bytes (size : point.length = a.nv)
    (same : encodeRow (opening setup a T) = encodeRow (opening setup a (e a cells point))) :
    dEval a point T = QuadCube.evaluate a.nv (QuadDot.embedded (grid a cells)) point ∨
      Collision setup a T (e a cells point) :=
  direct_or_collision size (encodeRow_injective same)

end Cryptix.CertiAkita.QuadPartial

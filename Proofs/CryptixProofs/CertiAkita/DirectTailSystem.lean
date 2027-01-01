import CryptixProofs.CertiAkita.DirectTailZ
import CryptixProofs.CertiAkita.DirectTailMixed
import CryptixProofs.CertiAkita.DirectTailPathTotal

/-!
# Five families of constraints on the same physical successor

The first two groups are compression paths. The evaluation group
is a single entry. The two final groups compare the 1,024 output
coefficients and the 256 quadratic partial coefficients.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable Grid grid powers rowDot rotate scalar scale sum)
open Product (bank cell corner)
open Product.Fold (Row Pick selectRow unpack assembleT)
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open Product.Fold (binary Probe available public_at want separates responseMap responseImage imageLift)

variable (h : Header) (s : Array F) (ch : ℕ → QuadShell.Challenge) (u : Array F)

structure System : Prop where
  source : (pathF h.a u).Equations s h.prev.cm
  opening : (pathH h.a u).Equations s h.opening
  direct : model h.prev.value = reconstruct h.a h.prev (decodedE u)
  image : ∀ j : Fin 1024, responseImage s (rawZ u) j =
    ∑ b : Fin (blocks h.a), convolution (imageLift (ch b.val)) (decodedT h.a u b.val) j
  partials : ∀ j : Fin 256, contract h.prev (rawZ u) j =
    ∑ b : Fin (blocks h.a), convolution (liftCarrier (laneValues h.a ch b)) (decodedE u b.val) j

def side (r : Row) :=
  responseMap s 256 (fun i => (eqTable ((h.prev.point.drop 8).take 8))[i]!)
    (eqTable (h.prev.point.take 2)) r (rawZ u) +
  mixed h ch u r + pathSide h.a s u r

private theorem vanish (x y : L) : x + -y + 0 = 0 ↔ x = y := by
  rw [add_zero,← sub_eq_add_neg,sub_eq_zero]

theorem side_iff : (∀ r, side h s ch u r = want h.prev.value h.prev.cm h.opening r) ↔
    System h s ch u := by
  have first (j : QuadSuccessor.Radix16.Fusion.PathIndex) :
      side h s ch u (.inl j) = pathValue s (pathF h.a u) j := by
    simp only [side,responseMap,Sum.elim_inl,LinearMap.zero_apply,mixed,pathSide,zero_add]
  have second (j : QuadSuccessor.Radix16.Fusion.PathIndex) :
      side h s ch u (.inr (.inl j)) = pathValue s (pathH h.a u) j := by
    simp only [side,responseMap,Sum.elim_inr,Sum.elim_inl,LinearMap.zero_apply,mixed,pathSide,zero_add]
  have point (i : Fin 1) :
      side h s ch u (.inr (.inr (.inl i))) = reconstruct h.a h.prev (decodedE u) := by
    simp only [side,responseMap,Sum.elim_inr,Sum.elim_inl,LinearMap.zero_apply,
      mixed,pathSide,zero_add,add_zero]
  constructor
  · intro rows
    refine ⟨(pathValue_iff _ _ _).mp (fun j => (first j).symm.trans (rows _)),
      (pathValue_iff _ _ _).mp (fun j => (second j).symm.trans (rows _)),
      (rows _).symm.trans (point 0),?_,?_⟩
    · exact fun j => (vanish ..).mp (rows (.inr (.inr (.inr (.inl j)))))
    · exact fun j => (vanish ..).mp (rows (.inr (.inr (.inr (.inr j)))))
  · intro eq r
    rcases r with j|j|j|j|j
    · exact (first j).trans ((pathValue_iff _ _ _).mpr eq.source j)
    · exact (second j).trans ((pathValue_iff _ _ _).mpr eq.opening j)
    · exact (point j).trans eq.direct.symm
    · exact (vanish ..).mpr (eq.image j)
    · exact (vanish ..).mpr (eq.partials j)

end Cryptix.CertiAkita.Direct.Tail.Rows

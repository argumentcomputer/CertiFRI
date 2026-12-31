import CryptixProofs.CertiAkita.CoordinateRecover
import Cryptix.CertiAkita.PairedFold

/-!
# Special soundness of the first-fold equations at one coordinate

The two checks have the same request, challenge-independent inputs,
message and claimed partials. Only the response may change. The
executable extractor recovers the exact matrix image and each
quadratic projection, without receiving a reference grid.
-/

namespace Cryptix.CertiAkita.Fp128.Coordinate

open QuadraticRoot (Point Side carrier Partials)
open QuadraticResponse (Challenges Response polys)
open OuterAir OuterAir.FirstFold

def AtBlock (s : Setup) (p : Point) (o : Opening) (i : Fin 8) (y : Response) :=
  directImage (Poly.read s.get) (zCols y) = o.inputs.get i ∧
  ∀ (side : Side) (k : Fin 64), carrier side p (zCols y) k =
    side.pick (o.partials.get ⟨i.val * 64 + k.val,by omega⟩)

theorem accepted {s : Setup} {p : Point} {o : Opening} {i : Fin 8}
    {a b : Challenges} {w : Response} {cm : Commitment} {r : Request}
    (ha : Sparse.Valid (a.get i)) (hb : Sparse.Valid (b.get i))
    (different : ∀ j : Fin 8, (a.get j ≠ b.get j) ↔ j = i)
    (first : checkRows s cm r p o a = true)
    (second : checkRows s cm r p (Paired.again o w) b = true) :
    ∃ y, block? i a b o.z w = some y ∧ AtBlock s p o i y := by
  obtain ⟨_,_,_,_,_,car₁,img₁⟩ := (rows_iff ..).mp first
  obtain ⟨_,_,_,_,_,car₂,img₂⟩ := (rows_iff ..).mp second
  let t := fun j : ℕ => if hj : j < 8 then
    decodedInner (slices o.inputs ⟨j,hj⟩) else fun _ => 0
  refine ⟨_,(block_iff ..).mpr ⟨different,rfl⟩,?_,?_⟩
  · have image := inner_image ha hb different (Poly.read s.get) o.z w t img₁ img₂
    rw [image]
    simp only [t,i.isLt,↓reduceDIte,Fin.eta,slices,decodedInner_outer]
    exact Vector.ext fun j hj => get_ofFn _ ⟨j,hj⟩
  · intro side k
    let u := fun j : ℕ => fun l : Fin 64 =>
      side.pick (QuadraticRoot.decoded (QuadraticRoot.digits o.partials) j l.val)
    exact (congrFun (projection ha hb different o.z w p side u (car₁ side) (car₂ side)) k).trans
      (congrArg side.pick (QuadraticRoot.decoded_digits o.partials i k))

end Cryptix.CertiAkita.Fp128.Coordinate

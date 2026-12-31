import CryptixProofs.CertiAkita.CoordinateLinear

/-!
# Opening a single response coordinate

Two accepted transcripts must share the public inputs, the B inputs
and the partial table, and differ at one challenge slot. The returned
52 columns have exactly the claimed inner image and both projections.
This proof establishes modular equations. Canonical bounded source
digits and the availability of these two transcripts are separate.
-/

namespace Cryptix.CertiAkita.Fp128.Coordinate

open QuadraticRoot (Point Side carrier)
open QuadraticResponse (Challenges Response polys)
open OuterAir OuterAir.FirstFold
open scoped Fin.CommRing

variable {a b : Challenges} {i : Fin 8}
  (ha : Sparse.Valid (a.get i)) (hb : Sparse.Valid (b.get i))
  (different : ∀ j : Fin 8, (a.get j ≠ b.get j) ↔ j = i)

include different in
theorem neighbor (j : Fin 8) (ne : j ≠ i) :
    Poly.column (polys a) j.val = Poly.column (polys b) j.val := by
  have h : a.get j = b.get j := Classical.byContradiction (fun e => ne ((different j).mp e))
  simp only [Poly.column,j.isLt,↓reduceDIte,Fin.eta,polys,h]

theorem recovered_columns (u v : Word) (z w : Response) :
    zCols (recover u v z w) = scaled (inverse (sub u v)).get (difference (zCols z) (zCols w)) := by
  funext j
  exact (recover_get u v z w j).trans (by rw [sub_eq]; rfl)

def combine (c : Challenges) (t : ℕ → Poly q 64) : Poly q 64 :=
  Poly.addRows 8 fun j => Poly.mul (Poly.column (polys c) j) (t j)

def combineWide (c : Challenges) (t : ℕ → Poly q 512) : Poly q 512 :=
  Poly.addRows 8 fun j => Poly.mul (Poly.embed 8 (Poly.column (polys c) j)) (t j)

include ha hb different

theorem divide (t : ℕ → Poly q 64) :
    Poly.mul (inverse (sub (a.get i) (b.get i))).get
      (delta (combine a t) (combine b t)) = t i.val := by
  have ne := (different i).mpr rfl
  rw [combine,combine,isolate _ _ i (fun j h => by rw [neighbor different j h]),delta_mul]
  simp only [Poly.column,polys,i.isLt,↓reduceDIte,Fin.eta]
  rw [←sub_eq,←Poly.mul_assoc,Separation.invert ha hb ne,Poly.one_mul]

theorem divideWide (t : ℕ → Poly q 512) :
    Poly.mul (Poly.embed 8 (inverse (sub (a.get i) (b.get i))).get)
      (delta (combineWide a t) (combineWide b t)) = t i.val := by
  have ne := (different i).mpr rfl
  rw [combineWide,combineWide,isolate _ _ i (fun j h => by rw [neighbor different j h]),
    delta_mul,delta_embed]
  simp only [Poly.column,polys,i.isLt,↓reduceDIte,Fin.eta]
  rw [←sub_eq,←Poly.mul_assoc,Separation.invert_embedded ha hb ne,Poly.one_mul]

theorem projection (z w : Response) (p : Point) (side : Side) (t : ℕ → Poly q 64)
    (hz : carrier side p (zCols z) = combine a t)
    (hw : carrier side p (zCols w) = combine b t) :
    carrier side p (zCols (recover (a.get i) (b.get i) z w)) = t i.val := by
  rw [recovered_columns,carrier_scaled,carrier_difference,hz,hw,divide ha hb different]

theorem inner_image (src : ℕ → F) (z w : Response) (t : ℕ → Poly q 512)
    (hz : directImage src (zCols z) = Vector.ofFn (combineWide a t))
    (hw : directImage src (zCols w) = Vector.ofFn (combineWide b t)) :
    directImage src (zCols (recover (a.get i) (b.get i) z w)) = Vector.ofFn (t i.val) := by
  have inj {x y : Poly q 512} (e : Vector.ofFn x = Vector.ofFn y) : x = y :=
    funext fun k => (get_ofFn x k).symm.trans ((congrArg (fun r => Vector.get r k) e).trans
      (get_ofFn y k))
  rw [directImage] at hz hw
  rw [directImage,recovered_columns]
  unfold scaled difference delta
  rw [Poly.action_mul,Poly.action_mix,inj hz,inj hw]
  exact congrArg Vector.ofFn (divideWide ha hb different t)

end Cryptix.CertiAkita.Fp128.Coordinate

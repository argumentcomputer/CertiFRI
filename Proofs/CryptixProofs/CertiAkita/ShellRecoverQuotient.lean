import CryptixProofs.CertiAkita.ShellRecover

/-!
# Isolating a single embedded shell coordinate

The unaffected terms cancel because their sampled slots agree.
At the selected index the multiplier is the embedded difference of
the decoder outputs. Its checked inverse recovers one coordinate of
an arbitrary public row sum or one coordinate of a source column.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Recover

open Cryptix.CertiBlake2b (Digest64)
open Coordinate (delta delta_apply delta_mul sub_eq)
open scoped Fin.CommRing

variable {d m n : ℕ}

theorem delta_embed (h : ℕ) (x y : Poly q d) :
    delta (Poly.embed h x) (Poly.embed h y) = Poly.embed h (delta x y) := by
  funext k
  rw [delta_apply]
  unfold Poly.embed
  split
  · simp only [Poly.read]
    split
    · rw [delta_apply]
    · rw [sub_self]
  · rw [sub_self]

theorem isolate (x y : ℕ → Poly q d) (i : Fin m)
    (same : ∀ j : Fin m, j ≠ i → x j.val = y j.val) :
    delta (Poly.addRows m x) (Poly.addRows m y) = delta (x i.val) (y i.val) := by
  funext k
  rw [delta,delta,Poly.mix,Poly.mix,Poly.addRows,Poly.addRows,←Poly.sum_scale,←Poly.sum_add]
  apply Poly.sum_single _ i.isLt
  intro j hj ne
  have eq := same ⟨j,hj⟩ (fun h => ne (congrArg Fin.val h))
  rw [eq,neg_one_mul,neg_add_cancel]

theorem read_quotient (p : Profile) (h : ℕ) (a b : Digest64) (z w : Columns p h n) :
    read (quotient p h a b z w) = fun j =>
      Poly.mul (Poly.embed h (Power.inverse p (Power.delta p a b)).get)
        (delta (read z j) (read w j)) := by
  funext j
  let u := Poly.embed h (Power.inverse p (Power.delta p a b)).get
  have coefficients : (Vector.ofFn u).get = u := funext (get_ofFn _)
  rw [read,quotient,get_ofFn,Coordinate.product_get,sub_eq]
  exact congrArg (fun f => Poly.mul f (delta (read z j) (read w j))) coefficients

variable {p : Profile} {i : Fin m} {ds es : Digests m}

theorem off_axis (adj : neighbors p i ds es = true) (h : ℕ) (j : Fin m) (ne : j ≠ i) :
    Poly.column (read (challenges p h ds)) j.val =
      Poly.column (read (challenges p h es)) j.val := by
  have same : slot p (ds.get j) = slot p (es.get j) :=
    Classical.byContradiction (fun bad => ne (((neighbors_iff ..).mp adj j).mp bad))
  simp only [Poly.column,j.isLt,↓reduceDIte,Fin.eta,read_challenge,draw,same]

theorem divide {h : ℕ} (positive : 0 < h) (adj : neighbors p i ds es = true)
    (t : Fin m → Poly q (h*p.d)) :
    Poly.mul (Poly.embed h (Power.inverse p (Power.delta p (ds.get i) (es.get i))).get)
      (delta (combine p h ds t) (combine p h es t)) = t i := by
  have ne := ((neighbors_iff ..).mp adj i).mpr rfl
  rw [combine,combine,isolate _ _ i (fun j hj => by rw [off_axis adj h j hj]),delta_mul]
  simp only [Poly.column,i.isLt,↓reduceDIte,Fin.eta,read_challenge]
  rw [delta_embed,←sub_eq,←Poly.mul_assoc]
  rw [show Coordinate.sub (draw p (ds.get i)) (draw p (es.get i)) =
    Power.delta p (ds.get i) (es.get i) from rfl]
  rw [Separation.Shell.invert_embedded p _ _ ne h positive,Poly.one_mul]

theorem recover_fold {h : ℕ} (positive : 0 < h) (adj : neighbors p i ds es = true)
    (xs : Vector (Columns p h n) m) :
    quotient p h (ds.get i) (es.get i) (fold p h ds xs) (fold p h es xs) = xs.get i := by
  apply read_injective
  funext j
  simp only [read_quotient,read_fold]
  exact divide positive adj (fun l => read (xs.get l) j)

end Cryptix.CertiAkita.Fp128.UnitShell.Recover

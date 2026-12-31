import Cryptix.CertiAkita.ShellRecover
import CryptixProofs.CertiAkita.ShellPowerInverse
import CryptixProofs.CertiAkita.CoordinateLinear

/-!
# Packed responses and their public image equations

The fold arity, matrix width, matrix height and embedding stride are
independent parameters. The algebraic equations describe exactly the
executable packed checks. Their completeness uses matrix linearity
for an arbitrary family of packed input blocks.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Recover

variable {d m n r : ℕ}

theorem read_injective : Function.Injective (read (d := d) (n := n)) := by
  intro x y eq
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro k hk
  exact congrFun (congrFun eq ⟨j,hj⟩) ⟨k,hk⟩

theorem read_image (A : RingMatrix q d r n) (z : Vector (Vector F d) n) :
    read (image A z) = Poly.action A (read z) := by
  funext j k
  rw [read,image,get_ofFn]
  exact Poly.Packed.row_correct A _ j k

theorem read_challenge (p : Profile) (h : ℕ) (ds : Digests m) (j : Fin m) :
    read (challenges p h ds) j = Poly.embed h (draw p (ds.get j)).get := by
  rw [read,challenges,get_ofFn]
  exact funext (get_ofFn _)

def combine (p : Profile) (h : ℕ) (ds : Digests m)
    (t : Fin m → Poly q (h*p.d)) : Poly q (h*p.d) :=
  Poly.addRows m fun j =>
    Poly.mul (Poly.column (read (challenges p h ds)) j) (Poly.column t j)

theorem read_fold (p : Profile) (h : ℕ) (ds : Digests m)
    (xs : Vector (Columns p h n) m) (j : Fin n) :
    read (fold p h ds xs) j = combine p h ds (fun i => read (xs.get i) j) := by
  let C : RingMatrix q (h*p.d) 1 m := fun _ => read (challenges p h ds)
  funext k
  rw [read,fold,get_ofFn]
  exact Poly.Packed.row_correct C (fun i => read (xs.get i) j) 0 k

def Equations (p : Profile) (h : ℕ) (A : RingMatrix q (h*p.d) r n)
    (images : Vector (Columns p h r) m) (ds : Digests m) (z : Columns p h n) :=
  ∀ j, Poly.action A (read z) j = combine p h ds (fun i => read (images.get i) j)

theorem check_iff (p : Profile) (h : ℕ) (A : RingMatrix q (h*p.d) r n)
    (images : Vector (Columns p h r) m) (ds : Digests m) (z : Columns p h n) :
    check p h A images ds z = true ↔ Equations p h A images ds z := by
  rw [check,beq_iff_eq,←read_injective.eq_iff,read_image,funext_iff]
  simp only [read_fold,Equations]

theorem honest_rows (p : Profile) (h : ℕ) (A : RingMatrix q (h*p.d) r n)
    (xs : Vector (Columns p h n) m) (ds : Digests m) :
    check p h A (publicImages A xs) ds (fold p h ds xs) = true := by
  apply (check_iff ..).mpr
  intro j
  let t := fun k l => Poly.column (fun i => read (xs.get i) l) k
  let c := Poly.column (read (challenges p h ds))
  have folded : read (fold p h ds xs) = fun l =>
      Poly.addRows m (fun k => Poly.mul (c k) (t k l)) :=
    funext (read_fold p h ds xs)
  rw [folded,Poly.action_exchange]
  funext v
  apply Poly.sum_congr
  intro k hk
  have source : t k = read (xs.get ⟨k,hk⟩) := by
    funext l
    simp only [t,Poly.column,hk,↓reduceDIte]
  simp only [source,Poly.column,hk,↓reduceDIte,publicImages,get_ofFn,read_image,c]

end Cryptix.CertiAkita.Fp128.UnitShell.Recover

import Cryptix.CertiAkita.CommitBindingEvidence
import CryptixProofs.CertiAkita.FirstFoldBinding
import Mathlib.Algebra.Ring.Fin

/-!
# A single bounded module relation for paired first-fold binding

The output chooses a stage of one public setup. Each stage reads a
prefix of that same scalar vector in row-major order. The equation
uses the verifier's ordinary negacyclic action over Fin q. A compares
two signed responses with both endpoints allowed. B and the two
compression stages compare digits in half-open intervals.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

open Fp128
open Fp128.CommitBinding (Stage Input)
open FirstFold (Setup)
open scoped Fin.CommRing

/-- The coefficient bound for the difference, in the infinity norm. -/
def limit : Stage → ℕ
  | .a => 2 * QuadraticResponse.cap
  | .b => 7
  | .first | .last => 1

def shape (t : Stage) := (t.width, t.dimension, limit t, t.width * t.dimension)

theorem shapes :
    shape .a = (52,512,417792,26624) ∧ shape .b = (344,64,7,22016) ∧
    shape .first = (2048,32,1,65536) ∧ shape .last = (256,16,1,4096) :=
  ⟨rfl,rfl,rfl,rfl⟩

def view (s : Setup) (t : Stage) : RingMatrix q t.dimension 1 t.width :=
  Poly.setupMatrix (Poly.read s.get) t.dimension 1 t.width

theorem address (t : Stage) (j : Fin t.width) (k : Fin t.dimension) :
    j.val * t.dimension + k.val < 65536 := by
  have lt := Poly.setup_index (0 : Fin 1) j k
  simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at lt
  exact lt.trans_le t.fits

theorem view_at (s : Setup) (t : Stage) (j : Fin t.width) (k : Fin t.dimension) :
    view s t 0 j k = s.get ⟨j.val * t.dimension + k.val, address t j k⟩ := by
  simp [view, Poly.setupMatrix, Poly.read, address]

theorem overlap (s : Setup) (t u : Stage) (j : Fin t.width) (k : Fin t.dimension)
    (a : Fin u.width) (b : Fin u.dimension)
    (same : j.val * t.dimension + k.val = a.val * u.dimension + b.val) :
    view s t 0 j k = view s u 0 a b := by
  rw [view_at, view_at]
  exact congrArg s.get (Fin.ext same)

structure Witness where
  stage : Stage
  coeff : Fin stage.width → Fin stage.dimension → ℤ

/-- The signed representative of a verifier coefficient. -/
def signed (x : F) : ℤ := if x.val ≤ q / 2 then x.val else (x.val : ℤ) - q

theorem signed_mod (x : F) : ((signed x : ℤ) : F) = x := by
  unfold signed
  split <;> simp [Fin.cast_val_eq_self]

def difference (t : Stage) (x y : Input t) : Witness :=
  ⟨t, fun j k => signed (x j k) - signed (y j k)⟩

def residues (w : Witness) : Input w.stage := fun j k => (w.coeff j k : F)

/-- A bounded nonzero integer vector with nonzero reduction and a
homogeneous equation in the declared stage of the original setup. -/
def Relation (s : Setup) (w : Witness) : Prop :=
  (∃ j k, w.coeff j k ≠ 0) ∧
  (∀ j k, (w.coeff j k).natAbs ≤ limit w.stage) ∧
  residues w ≠ (fun _ _ => 0) ∧
  Poly.action (view s w.stage) (residues w) 0 = fun _ => 0

def Success (s : Setup) (out : Option Witness) :=
  ∃ w, out = some w ∧ Relation s w

theorem reduction (t : Stage) (x y : Input t) :
    residues (difference t x y) = fun j => Poly.mix (-1) (y j) (x j) := by
  funext j k
  change ((signed (x j k) - signed (y j k) : ℤ) : F) = -1 * y j k + x j k
  rw [Int.cast_sub, signed_mod, signed_mod, neg_one_mul, add_comm, sub_eq_add_neg]

theorem homogeneous (s : Setup) (t : Stage) (x y : Input t)
    (eq : directImage (Poly.read s.get) x = directImage (Poly.read s.get) y) :
    Poly.action (view s t) (residues (difference t x y)) 0 = fun _ => 0 := by
  have same : Poly.action (view s t) x 0 = Poly.action (view s t) y 0 := by
    funext k
    have e := congrArg (fun z => z.get k) eq
    rw [directImage, directImage, get_ofFn, get_ofFn] at e
    exact e
  rw [reduction, Poly.action_mix, same]
  funext k
  simp [Poly.mix]

theorem of_images (s : Setup) (t : Stage) (x y : Input t) (ne : x ≠ y)
    (eq : directImage (Poly.read s.get) x = directImage (Poly.read s.get) y)
    (small : ∀ j k, (signed (x j k) - signed (y j k)).natAbs ≤ limit t) :
    Relation s (difference t x y) := by
  have nz : residues (difference t x y) ≠ fun _ _ => 0 := by
    intro h
    apply ne
    funext j k
    have e := congrFun (congrFun h j) k
    change ((signed (x j k) - signed (y j k) : ℤ) : F) = 0 at e
    rw [Int.cast_sub, signed_mod, signed_mod] at e
    exact sub_eq_zero.mp e
  refine ⟨?_, small, nz, homogeneous s t x y eq⟩
  by_contra! all
  apply nz
  funext j k
  rw [residues, all, Int.cast_zero]

end Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

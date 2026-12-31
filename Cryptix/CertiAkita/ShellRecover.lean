import Cryptix.CertiAkita.ShellPower

/-!
# Packed matrix responses for signed unit-shell challenges

Each digest selects one shell element. The stride embeds it into the
carrier ring shared by all columns and rows. The checked extractor takes
two measured responses and the public matrix and block images. It
requires a positive stride and a difference in exactly one sampled slot.
Unused digest bits can differ at every unchanged slot.

These are modular matrix equations. Source-digit recoding, carrier
projections and producing the pair of responses are separate tasks.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Recover

open Cryptix.CertiBlake2b (Digest64)

abbrev Digests (m : Nat) := Vector Digest64 m
abbrev Columns (p : Profile) (h n : Nat) := Vector (Vector F (h*p.d)) n

variable {d m n r : Nat}

def read (z : Vector (Vector F d) n) (j : Fin n) : Poly q d := (z.get j).get

def challenges (p : Profile) (h : Nat) (ds : Digests m) : Columns p h m :=
  Vector.ofFn fun i =>
    let c := draw p (ds.get i)
    Vector.ofFn (Poly.embed h c.get)

/-- Share the sampled and embedded coefficient vectors across columns. -/
def fold (p : Profile) (h : Nat) (ds : Digests m)
    (xs : Vector (Columns p h n) m) : Columns p h n :=
  let c := challenges p h ds
  Vector.ofFn fun j => Poly.Packed.row (read c) (fun i => read (xs.get i) j)

def image (A : RingMatrix q d r n) (z : Vector (Vector F d) n) : Vector (Vector F d) r :=
  Vector.ofFn fun j => Poly.Packed.row (A j) (read z)

def publicImages (A : RingMatrix q d r n) (xs : Vector (Vector (Vector F d) n) m) :=
  Vector.ofFn fun i => image A (xs.get i)

def check (p : Profile) (h : Nat) (A : RingMatrix q (h*p.d) r n)
    (images : Vector (Columns p h r) m) (ds : Digests m) (z : Columns p h n) : Bool :=
  image A z == fold p h ds images

def neighbors (p : Profile) (i : Fin m) (ds es : Digests m) : Bool :=
  decide (∀ j : Fin m, slot p (ds.get j) ≠ slot p (es.get j) ↔ j = i)

/-- One shared inverse, followed by one carrier product per column. -/
def quotient (p : Profile) (h : Nat) (d e : Digest64)
    (z w : Columns p h n) : Columns p h n :=
  let inv := Power.inverse p (Power.delta p d e)
  let coeff := Vector.ofFn (Poly.embed h inv.get)
  Vector.ofFn fun j =>
    Coordinate.product coeff (Coordinate.sub (z.get j) (w.get j))

def block? (p : Profile) (h : Nat) (i : Fin m) (ds es : Digests m)
    (z w : Columns p h n) : Option (Columns p h n) :=
  if 0 < h ∧ neighbors p i ds es = true then
    some (quotient p h (ds.get i) (es.get i) z w)
  else none

def extract? (p : Profile) (h : Nat) (A : RingMatrix q (h*p.d) r n)
    (images : Vector (Columns p h r) m) (i : Fin m) (ds es : Digests m)
    (z w : Columns p h n) : Option (Columns p h n) :=
  if check p h A images ds z && check p h A images es w then
    block? p h i ds es z w
  else none

theorem neighbors_iff (p : Profile) (i : Fin m) (ds es : Digests m) :
    neighbors p i ds es = true ↔
      ∀ j : Fin m, slot p (ds.get j) ≠ slot p (es.get j) ↔ j = i :=
  decide_eq_true_iff

theorem block_iff (p : Profile) (h : Nat) (i : Fin m) (ds es : Digests m)
    (z w y : Columns p h n) :
    block? p h i ds es z w = some y ↔
      0 < h ∧ neighbors p i ds es = true ∧ quotient p h (ds.get i) (es.get i) z w = y := by
  rw [block?,Option.ite_none_right_eq_some,Option.some.injEq,and_assoc]

theorem extract_iff (p : Profile) (h : Nat) (A : RingMatrix q (h*p.d) r n)
    (images : Vector (Columns p h r) m) (i : Fin m) (ds es : Digests m)
    (z w y : Columns p h n) :
    extract? p h A images i ds es z w = some y ↔
      check p h A images ds z = true ∧ check p h A images es w = true ∧
      block? p h i ds es z w = some y := by
  rw [extract?,Option.ite_none_right_eq_some,Bool.and_eq_true_iff,and_assoc]

end Cryptix.CertiAkita.Fp128.UnitShell.Recover

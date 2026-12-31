import Cryptix.CertiAkita.FirstFold

/-!
# Coordinate recovery for the fp128 paired fold

The two responses must correspond to challenges differing at one block.
Multiply their difference by the inverse of that challenge difference,
embedded in the dimension-512 ring. The exponent is fixed by the
dimension-64 challenge ring. This routine is used on paired transcripts
by the extractor. It is outside the verifier.
-/

namespace Cryptix.CertiAkita.Fp128.Coordinate

open QuadraticResponse (Response Challenges)

abbrev Word := Vector F 64

def sub {n : Nat} (a b : Vector F n) : Vector F n :=
  Vector.ofFn fun i => a.get i - b.get i

def product {n : Nat} (a b : Vector F n) : Vector F n :=
  let xy := Poly.Packed.encode a.get * Poly.Packed.encode b.get
  Vector.ofFn (Poly.Packed.residue q n xy)

def unit : Word := Vector.ofFn (Poly.one : Poly q 64)

/-- Square and multiply in at most 512 nonzero exponent steps. -/
def power (x : Word) : Nat → Word
  | 0 => unit
  | n+1 =>
    let y := power x ((n+1)/2)
    let z := product y y
    if (n+1)%2 = 0 then z else product z x
termination_by n => n

def exponent := q^4 - 2

def inverse (x : Word) := power x exponent

def recover (a b : Word) (z w : Response) : Response :=
  let u := Vector.ofFn (Poly.embed 8 (inverse (sub a b)).get)
  Vector.ofFn fun j => product u (sub (z.get j) (w.get j))

def block? (i : Fin 8) (a b : Challenges) (z w : Response) : Option Response :=
  if ∀ j : Fin 8, (a.get j ≠ b.get j) ↔ j = i then
    some (recover (a.get i) (b.get i) z w)
  else none

theorem sub_get {n : Nat} (a b : Vector F n) (i : Fin n) :
    (sub a b).get i = a.get i - b.get i := get_ofFn ..

theorem product_get {n : Nat} (a b : Vector F n) :
    (product a b).get = Poly.mul a.get b.get := by
  dsimp only [product]
  rw [Poly.Packed.residue_correct]
  exact funext (get_ofFn _)

theorem unit_get : unit.get = (Poly.one : Poly q 64) := funext (get_ofFn _)

theorem recover_get (a b : Word) (z w : Response) (j : Fin 52) :
    ((recover a b z w).get j).get =
      Poly.mul (Poly.embed 8 (inverse (sub a b)).get) (sub (z.get j) (w.get j)).get := by
  simp only [recover,get_ofFn,product_get]
  rw [show (Vector.ofFn (Poly.embed 8 (inverse (sub a b)).get)).get =
      Poly.embed 8 (inverse (sub a b)).get from funext (get_ofFn _)]

theorem block_iff (i : Fin 8) (a b : Challenges) (z w y : Response) :
    block? i a b z w = some y ↔
      (∀ j : Fin 8, (a.get j ≠ b.get j) ↔ j = i) ∧ recover (a.get i) (b.get i) z w = y := by
  unfold block?
  split
  · next h => rw [Option.some.injEq,and_iff_right h]
  · next h => exact iff_of_false (by intro e; cases e) (fun e => h e.1)

end Cryptix.CertiAkita.Fp128.Coordinate

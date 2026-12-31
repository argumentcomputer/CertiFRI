import Cryptix.CertiAkita.FirstFoldKey

/-!
# Direct verifier for the first fp128² root fold

The only transmitted witnesses are the B inputs, D partial evaluations
and one bounded folded response. They are untrusted. Recompute both
public payloads, the scalar, the A equation and both carrier equations.
The response and all eight challenges are common to all three rows.
-/

namespace Cryptix.CertiAkita.OuterAir.FirstFold

open Fp128
open Fp128.QuadraticRoot (Point Message Partials Side)
open Fp128.QuadraticResponse (Response Challenges polys)

structure Opening where
  msg : Message
  inputs : Blocks
  partials : Partials
  z : Response

/-- Each B image has 64 output coefficients. Materialize it once before
the first compression consumes the coefficients in stack order. -/
def inputPayload (s : Setup) (xs : Blocks) : Commitment :=
  let ys := Vector.ofFn fun i => outer s (xs.get i)
  CommitBinding.last s (CommitBinding.first s (stackSlices ys.get))

theorem input_eq (s : Setup) (xs : Blocks) :
    inputPayload s xs =
      CommitBinding.last s (CommitBinding.first s (CommitBinding.stack s xs)) := by
  have store {α : Type} (f : Fin 8 → α) : (Vector.ofFn f).get = f :=
    funext (get_ofFn f)
  simp only [inputPayload,store,CommitBinding.stack]

def zCols (z : Response) (i : Fin 52) := (z.get i).get

def foldImages (xs : Blocks) (c : Challenges) : Vector F 512 :=
  Poly.Packed.row (fun i => Poly.embed 8 (polys c i)) (fun i => (xs.get i).get)

def foldPartials (es : Partials) (c : Challenges) (side : Side) : Vector F 64 :=
  Poly.Packed.row (polys c)
    (fun i k => side.pick (es.get ⟨i.val*64+k.val,by omega⟩))

def project (z : Response) (p : Point) (side : Side) : Vector F 64 :=
  Vector.ofFn (QuadraticRoot.carrier side p (zCols z))

def same {α : Type} [BEq α] {n : Nat} (x y : Vector α n) : Bool := x == y

theorem same_iff {α : Type} [BEq α] [LawfulBEq α] {n : Nat} (x y : Vector α n) :
    same x y = true ↔ x = y := by simp [same]

def checkRows (s : Setup) (cm : Commitment) (r : Request) (p : Point)
    (o : Opening) (c : Challenges) : Bool :=
  let ds := QuadraticRoot.digits o.partials
  QuadraticResponse.check o.z &&
  (r.point == p.coords) &&
  (QuadraticRoot.scalar p ds == r.value) &&
  same (project o.z p .real) (foldPartials o.partials c .real) &&
  same (project o.z p .imag) (foldPartials o.partials c .imag) &&
  same (image s (zCols o.z) (by decide)) (foldImages o.inputs c) &&
  same (QuadraticRoot.message s ds) o.msg &&
  same (inputPayload s o.inputs) cm

def checkWith (G : Coins) (s : Setup) (cm : Commitment) (r : Request) (o : Opening) :=
  (Point.ofCoords? r.point).any fun p =>
    checkRows s cm r p o (draws G cm r p o.msg)

/-- The honest prover computes the same B and D data as the original
commitment and the quadratic first-message generator. -/
def openAt (G : Coins) (s : Setup) (g : Grid) (cm : Commitment) (r : Request)
    (p : Point) : Opening :=
  let es := QuadraticRoot.partials g p
  let msg := QuadraticRoot.message s (QuadraticRoot.digits es)
  let c := draws G cm r p msg
  ⟨msg,CommitBinding.blocks s g,es,QuadraticResponse.response g c⟩

end Cryptix.CertiAkita.OuterAir.FirstFold

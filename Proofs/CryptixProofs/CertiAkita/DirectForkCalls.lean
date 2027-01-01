import CryptixProofs.CertiAkita.DirectForkThird
import CryptixProofs.CertiAkita.DirectForkTailTrace

/-!
# Exact tapes of the retained measured outputs

Only the anchor's PLane03 digests and one replacement digest per
block enter the executable decoder. A supported family supplies
all off-axis answers from the anchor for free, even when the proof
after a substituted query is different.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)
open Direct.Tail (Header blocks imageTerms laneValues tape seedFrom)
open Direct.Tail.Rows (pathF pathH decodedT decodedE rawZ)
open Reduction.Projection (eqTable)
open Product.Fold (signedAction responseImage responseImage_base imageConvolution_base)
open TraceLine (Claim Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)

variable {W : Type} {a : Profile} {d : Digest64} {P : W → Hash → Prop}
    {H : Hash} {w : W} {zs : Replies W a}

def physical (a : Profile) (d : Digest64) (H : Hash) (u : Array F) : Response a :=
  sample₃ a (fun i => QuadShell.draw (H (addr d i))) u

def others (d : Digest64) (H : Hash) (read : W → Array F) (zs : Replies W a) :=
  fun i : Index a => physical a d (replace H d i (zs i).1) (read (zs i).2)

def run (a : Profile) (read : W → Array F) (d : Digest64) (H : Hash) (w : W)
    (zs : Replies W a) : Option (Array F) :=
  bank a (fun i => H (addr d i)) (read w) (fun i => ((zs i).1,read (zs i).2))

theorem physical_eq (d : Digest64) (H : Hash) (i : Index a) (y : Digest64) (v : Array F) :
    sample₃ a (substitute (fun b => QuadShell.draw (H (addr (a:=a) d b))) i y) v =
      physical a d (replace H d i y) v := by
  apply congrArg (fun ch => sample₃ a ch v)
  funext j
  by_cases eq : j = i
  · subst j
    rw [substitute,ite_eq_left rfl,replace_at]
  · rw [substitute,ite_eq_right eq,untouched H d i j eq y]

theorem draws_eq (d : Digest64) (H : Hash) :
    (Vector.ofFn (fun i : Index a => QuadShell.draw (H (addr d i)))).get =
      fun i => QuadShell.draw (H (addr d i)) :=
  funext fun i => Vector.getElem_ofFn i.isLt

theorem run_eq (a : Profile) (read : W → Array F) (d : Digest64) (H : Hash) (w : W)
    (zs : Replies W a) :
    run a read d H w zs = third? a (physical a d H (read w)) (others d H read zs) := by
  simp only [run,bank,draws_eq,physical_eq]
  rfl

theorem Supported.neighbors (ok : Supported a d P H w zs) (read : W → Array F) :
    Neighbors (physical a d H (read w)) (others d H read zs) := by
  intro i
  refine ⟨⟨Ne.symm (ok.2 i).2.1,?_⟩,QuadShell.draw_valid _,QuadShell.draw_valid _⟩
  intro j ne
  exact congrArg QuadShell.draw ((ok.2 i).2.2 j ne).symm

theorem Supported.reject (ok : Supported a d P H w zs) (read : W → Array F) :
    run a read d H w zs = none ↔
      ∃ t, collect? (physical a d H (read w)) (others d H read zs) = some t ∧
        let z := flatten (width a) 256 (Second.active a) t
        (¬ExtractRegistry.Bounded 8 z ∨ t ≠ row z) := by
  rw [run_eq]
  exact unavailable_iff (ok.neighbors read)

end Cryptix.CertiAkita.Direct.Fork.Tail

import CryptixProofs.CertiAkita.DirectForkRecover
import CryptixProofs.CertiAkita.DirectForkTailAddress
import CryptixProofs.CertiAkita.DirectTailEquations

/-!
# Instantiating the two recovery equations on the actual third response

Both tables come from the column selected by the energy product.
Neither the incoming block coefficients nor the prior partials
are inputs to these projections.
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

abbrev Response (a : Profile) := Sample (width a) 256

def weights (c : Claim) : Weights 256 := fun i r =>
  model (eqTable (c.point.take 2))[r.val]! *
    model (eqTable ((c.point.drop 8).take 8))[i.val]!

def images (a : Profile) (u : Array F) : Index a → Fin 1024 → K :=
  fun b j => scalar (imageValue a u (b.val*1024+j.val))

def evals (a : Profile) (u : Array F) : Index a → Fin 256 → L :=
  fun b => decodedE u b.val

def Validated (a : Profile) (s : Array F) (c : Claim) (u : Array F) (x : Response a) :=
  Images s x (images a u) ∧ Partials (weights c) x (evals a u)

def sampled (a : Profile) (ch : ℕ → Challenge) (u : Array F) :=
  sample₃ a (fun b => ch b.val) u

theorem project_eq (a : Profile) (c : Claim) (ch : ℕ → Challenge) (u : Array F) :
    project (weights c) (sampled a ch u).output = Direct.Tail.contract c (rawZ u) := rfl

theorem image_eq (a : Profile) (s u : Array F) (ch : ℕ → Challenge) (j : Fin 1024) :
    responseImage s (rawZ u) j =
      algebraMap K L (image s (sampled a ch u).output j) :=
  responseImage_base s (values (sampled a ch u).output) (rawZ u) (fun _ _ => rfl) j

theorem equations {h : Header} {s u : Array F} {ch : ℕ → Challenge}
    (ok : Direct.Tail.Rows.System h s ch u) :
    Validated h.a s h.prev u (sampled h.a ch u) := by
  constructor
  · intro j
    apply (algebraMap K L).injective
    rw [← image_eq,ok.image,map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact imageConvolution_base (ch b.val) (decodedT h.a u b.val) (images h.a u b)
      (fun k => (imageValue_eq h.a u b k).symm) j
  · intro j
    rw [project_eq]
    exact ok.partials j

theorem on_block (s v : Array F) {a : Profile} (b : Index a) (j : Fin 1024) :
    image s (row (m:=256) v b) j = scalar (Direct.Tail.blockProduct s v b.val j) :=
  congrFun (Direct.Tail.action_block s v b.val) j

theorem on_partial (v : Array F) (c : Claim) (wide : 16 ≤ c.point.length)
    {a : Profile} (b : Index a) :
    project (weights c) (row (m:=256) v b) = Direct.Tail.partials v c b.val :=
  Direct.Tail.contract_cells v c wide b.val

end Cryptix.CertiAkita.Direct.Fork.Tail

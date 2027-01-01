import CryptixProofs.CertiAkita.DirectTailScalarHeight
import CryptixProofs.CertiAkita.DirectTailDegreeBounds
import CryptixProofs.CertiAkita.DirectSignedImage

/-!
# Addressing the third fold equations

These projections use one zero-extended successor vector. The two
sides of the image expression share a grid but have different radix
and row counts. The offset of the first binary path is measured in cells.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable Grid grid powers rowDot rotate scalar scale sum)
open Product (bank cell corner)
open Product.Fold (Row Pick selectRow unpack assembleT)
open QuadTrace (convolution)
open QuadPartial (liftCarrier)

def total (a : Profile) (u : Array F) (f : List E → L) :=
  ∑ i : Fin (2^Tail.variables a), f (corner (Tail.variables a) i.val) * cell u i.val

def rawZ (u : Array F) (i : Fin 256) (k : Fin 1024) := cell u (1024*i.val+k.val)

def decodedE (u : Array F) (b : ℕ) (j : Fin 256) :=
  unpack 8 1024 (powers (scalar 65536) 8) (fun r t => cell u (r*256+t.val)) b j

def decodedT (a : Profile) (u : Array F) (b : ℕ) :=
  assembleT 32 (1024+16*blocks a) (powers (scalar 16) 32) b
    (fun r t => cell u (r*256+t.val))

def offset (a : Profile) := 262144 + 36864 * blocks a
def bits (a : Profile) (xs : List E) (i : ℕ) := (grid xs).get (offset a+i)

def paths (a : Profile) (s : Array F) (l : Array E) (g : Grid) :=
  let n := blocks a
  let e0 := 1024
  let t0 := e0 + 16*n
  let weights := rotate l 256 fun i => g.lo[i]!
  sum (128*n) fun i =>
    let f := g.hi[t0+i]!
    let p := if i < 16*n then g.hi[e0+i]! * l[304]! else 0
    (f+p) * rowDot s (256*i) weights

def mix (h : Header) (ch : ℕ → QuadShell.Challenge) (l : Array E) (g : Grid) :=
  let n := blocks h.a
  let e0 := 1024
  let t0 := e0 + 16*n
  let weights := rotate l 256 fun i => g.lo[i]!
  let atBlock := eqTable (h.prev.point.drop 16)
  let basis := basisWeights h.prev
  let y := l[608]! * sum 256 fun j => basis[j]! * g.lo[j]!
  let slices := (Array.range 4).map fun k =>
    rotate l 1024 fun i => if i/256 = k then g.lo[i%256]! else 0
  let baseE := powers (scalar 65536) 8
  let baseT := powers (scalar 16) 32
  let rowE := fun i => sum 8 fun j => baseE[j]! * g.hi[i+j]!
  let rowT := fun i => sum 32 fun j => baseT[j]! * g.hi[i+j]!
  sum n fun b =>
    let v := ch b
    let ep := l[1633]! * sum 256 fun j => scale v[j]! weights[j]!
    let e := e0 + 16*b
    let partials := (y * atBlock[b]! - ep) * (rowE e + QuadField.u * rowE (e+8))
    let images := sum 4 fun k =>
      let tp := sum 256 fun j => scale v[j]! (slices[k]!)[4*j]!
      tp * rowT (t0 + 128*b + 32*k)
    partials - l[609]! * images

theorem split_images (h : Header) (s : Array F) (ch : ℕ → QuadShell.Challenge)
    (l : Array E) (g : Grid) : imageTerms h s ch l g = mix h ch l g - paths h.a s l g := rfl

def mixed (h : Header) (ch : ℕ → QuadShell.Challenge) (u : Array F) : Row → L
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => reconstruct h.a h.prev (decodedE u)
  | .inr (.inr (.inr (.inl i))) =>
    -(∑ b : Fin (blocks h.a),
      convolution (Product.Fold.imageLift (ch b.val)) (decodedT h.a u b.val) i)
  | .inr (.inr (.inr (.inr i))) =>
    -(∑ b : Fin (blocks h.a),
      convolution (liftCarrier (laneValues h.a ch b)) (decodedE u b.val) i)

end Cryptix.CertiAkita.Direct.Tail.Rows

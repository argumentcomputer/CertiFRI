import Cryptix.CertiAkita.DirectTailBase

/-!
# Public projection for the packed tail

The first 262,144 cells are the signed response in coefficient
order. Each partial block contributes sixteen radix-65536 rows,
then the image region has 128 radix-16 rows per block. Both
matrix actions reuse the same setup prefix. The final 73,728
binary cells occupy consecutive addresses.

Only the right-hand side includes the energy scalar. The product
endpoint combines the linear projection with its quadratic term.
-/

namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F)
open Reduction.Projection (eqTable grid Grid powers rotate rowDot scalar scale suffix sum)

/-- The response carries one signed coefficient per cell. Its four
residues use the low two coordinates of the incoming trace point. -/
def response (h : Header) (setup : Array F) (l : Array E) (xs : List E) : E :=
  let pos := eqTable ((h.prev.point.drop 8).take 8)
  let source := eqTable (h.prev.point.take 2)
  let low := eqTable (xs.take 10)
  let high := eqTable (xs.drop 10)
  let shifted := rotate l 1024 fun k => low[k]!
  let contract := sum 1024 fun k => low[k]! * source[k%4]! * l[1633+k/4]!
  sum 256 fun i =>
    let image := l[609]! * rowDot setup (1024*i) shifted
    (image + pos[i]! * contract) * high[i]!

/-- Both partial and image rows use the same signed lane in each
block. The image action lifts its argument by the stride four. -/
def imageTerms (h : Header) (setup : Array F) (ch : Nat → QuadShell.Challenge)
    (l : Array E) (g : Grid) : E :=
  let n := blocks h.a
  let e0 := 1024
  let t0 := e0 + 16*n
  let weights := rotate l 256 fun i => g.lo[i]!
  let paths := sum (128*n) fun i =>
    let f := g.hi[t0+i]!
    let p := if i < 16*n then g.hi[e0+i]! * l[304]! else 0
    (f+p) * rowDot setup (256*i) weights
  let atBlock := eqTable (h.prev.point.drop 16)
  let basis := basisWeights h.prev
  let y := l[608]! * sum 256 fun j => basis[j]! * g.lo[j]!
  let slices := (Array.range 4).map fun k =>
    rotate l 1024 fun i => if i/256 = k then g.lo[i%256]! else 0
  let baseE := powers (scalar 65536) 8
  let baseT := powers (scalar 16) 32
  let rowE := fun i => sum 8 fun j => baseE[j]! * g.hi[i+j]!
  let rowT := fun i => sum 32 fun j => baseT[j]! * g.hi[i+j]!
  let folded := sum n fun b =>
    let v := ch b
    let ep := l[1633]! * sum 256 fun j => scale v[j]! weights[j]!
    let e := e0 + 16*b
    let partials := (y * atBlock[b]! - ep) * (rowE e + QuadField.u * rowE (e+8))
    let images := sum 4 fun k =>
      let tp := sum 256 fun j => scale v[j]! (slices[k]!)[4*j]!
      tp * rowT (t0 + 128*b + 32*k)
    partials - l[609]! * images
  folded - paths

/-- The projection reads powers 0 through 1888 from the same
power table as the first two direct folds. -/
def evaluateWith (h : Header) (setup : Array F) (ch : Nat → QuadShell.Challenge)
    (alpha : E) (xs : List E) : E :=
  let l := powers alpha 1894
  let g := grid xs
  let offset := 262144 + 36864 * blocks h.a
  let bits := suffix l setup (fun i => g.get (offset+i))
  response h setup l xs + imageTerms h setup ch l g + bits

def evaluate (h : Header) (setup : Array F) (alpha : E) (xs : List E) : E :=
  evaluateWith h setup (lane (seed h)) alpha xs

def target (h : Header) (alpha : E) : E :=
  let l := powers alpha 1894
  let publicRows := sum 16 fun i =>
    scale h.prev.cm[i]! l[288+i]! + scale h.opening[i]! l[592+i]!
  l[608]! * h.prev.value + publicRows + l[1889]! * scalar h.energy

end Cryptix.CertiAkita.Direct.Tail

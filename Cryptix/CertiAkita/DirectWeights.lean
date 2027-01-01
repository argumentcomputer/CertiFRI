import Cryptix.CertiAkita.DirectRange

/-!
# Public coefficients for the direct p275 product check

Evaluate the 1,894 batched affine equations at the product point.
The producer expands each coefficient over four adjacent nibbles.
Here the two low bits and the inner ring coordinate are contracted
first. No private cells, input image tables or external weights enter.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct.Reduction

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)


open QuadField (F E)
open QuadProduct (encodeRow)

namespace Projection

def scalar (n : Nat) := QuadField.embed (Fin.ofNat QuadField.p n)

def powers (x : E) (n : Nat) : Array E := Id.run do
  let mut acc := Array.mkEmpty n
  let mut z : E := 1
  for _ in [:n] do
    acc := acc.push z
    z := z*x
  return acc

def eqTable (xs : List E) : Array E := Id.run do
  let mut t : Array E := #[1]
  for x in xs do
    let n := t.size
    for i in [:n] do
      let z := t[i]!
      let hi := z*x
      t := (t.set! i (z-hi)).push hi
  return t

def sum (n : Nat) (term : Nat → E) : E := Id.run do
  let mut acc : E := 0
  for i in [:n] do acc := acc + term i
  return acc

def scale (a : F) (x : E) : E := ⟨x.re*a,x.im*a⟩

/-- Weights split after eight bits. Using ones in every slot computes
the constant contribution of the signed digit translation. -/
structure Grid where
  lo : Array E
  hi : Array E

def grid (xs : List E) : Grid :=
  ⟨eqTable (xs.take 8),eqTable (xs.drop 8)⟩

def ones (a : Profile) : Grid :=
  ⟨Array.replicate 256 1,Array.replicate (2^(dimension a-8)) 1⟩

def Grid.get (g : Grid) (i : Nat) := g.lo[i%256]! * g.hi[i/256]!

/-- All output positions of one negacyclic shift against powers of α.
The wrap term has opposite sign, including at the last coordinate. -/
def rotate (l : Array E) (d : Nat) (v : Nat → E) : Array E := Id.run do
  let mut c := sum d fun i => l[i]! * v i
  let mut out := Array.mkEmpty d
  let k := 1+l[d]!
  for i in [:d] do
    out := out.push c
    c := c*l[1]! - k*v (d-1-i)
  return out

def rowDot (setup : Array F) (start : Nat) (w : Array E) :=
  sum w.size fun i => scale setup[start+i]! w[i]!

structure Public where
  h : Header
  claims : Claims
  setup : Array F
  l : Array E
  radix : Array E
  lanes : Array QuadShell.Challenge

def publicData (h : Header) (claims : Claims) (setup : Array F) (alpha : E) : Public :=
  let s := seed h.x h.q h.opening
  ⟨h,claims,setup,powers alpha 1894,powers (scalar 65536) 8,
    (Array.range h.x.profile.width).map (lane s)⟩

/-- Z, in original plane, signed limb, ring coordinate order. -/
def response (c : Public) (low high : Array E) : E :=
  let xs := c.h.q.point
  let pos := eqTable ((xs.drop 10).take c.h.x.profile.width.log2)
  let source := eqTable (xs.take 2)
  let v := rotate c.l 1024 fun k => low[k]!
  let contract := sum 1024 fun k => low[k]! * source[k%4]! * c.l[1633+k/4]!
  sum (8*c.h.x.profile.width) fun i =>
    let image := c.l[609]! * rowDot c.setup (1024*i) v
    let mul := pos[i/8]! * c.radix[i%8]!
    let limbs := sum 3 fun j => c.radix[j]! * high[3*i+j]!
    (image + mul*contract)*limbs

/-- Main H and F contributions from the B matrix. Both paths use
the very same prefix. -/
def pathMain (c : Public) (g : Grid) : E :=
  let w := c.h.x.profile.width
  let weights := rotate c.l 256 fun i => g.lo[i]!
  sum (32*w) fun i =>
    let f := g.hi[112*w+i]!
    let h := if i < 16*w then g.hi[96*w+i]! * c.l[304]! else 0
    (f+h) * rowDot c.setup (256*i) weights

def pathFold (c : Public) (g : Grid) : E :=
  let a := c.h.x.profile
  let xs := c.h.q.point
  let blocks := eqTable (xs.drop (10+a.width.log2))
  let basis := eqTable ((xs.drop 2).take 8)
  let y := c.l[608]! * sum 256 fun j => basis[j]! * g.lo[j]!
  let h := rotate c.l 256 fun j => g.lo[j]!
  let f := (Array.range 4).map fun s =>
    rotate c.l 1024 fun i => if i/256 = s then g.lo[i%256]! else 0
  let row := fun i => sum 8 fun j => c.radix[j]! * g.hi[i+j]!
  sum a.width fun b =>
    let v := c.lanes[b]!
    let ep := c.l[1633]! * sum 256 fun j => scale v[j]! h[j]!
    let e := 96*a.width + 16*b
    let partials := (y*blocks[b]! - ep) * (row e + QuadField.u * row (e+8))
    let images := sum 4 fun s =>
      let tp := sum 256 fun j => scale v[j]! f[s]![4*j]!
      tp * row (112*a.width+32*b+8*s)
    partials - c.l[609]! * images

def main (c : Public) (g : Grid) (low high : Array E) :=
  response c low high + pathFold c g - pathMain c g

def target (c : Public) : E :=
  let offset := main c (ones c.h.x.profile) (Array.replicate 1024 1)
    (Array.replicate (24*c.h.x.profile.width) 1)
  let publicRows := sum 16 fun i =>
    scale c.h.cm[i]! c.l[288+i]! + scale c.h.opening[i]! c.l[592+i]!
  let pending := sum 5 fun i => c.l[1889+i]! * c.claims.values (Fin.ofNat 5 i)
  c.l[608]! * c.h.q.value + publicRows - scalar 2184 * offset - pending

/-- Both pairs of compression rows in the unchanged binary suffix. -/
def suffix (l : Array E) (setup : Array F) (chi : Nat → E) : E :=
  let binary := powers (scalar 2) 128
  let level := fun (d n off : Nat) => sum n fun i =>
    let j := d*i
    let a := rotate l d fun k => QuadField.embed setup[j+k]!
    sum d fun k =>
      let slot := j+k
      let raw := if d = 32 then
          l[slot%256]! * binary[slot/256]! - l[256]! * a[k]!
        else
          l[256+slot%32]! * binary[slot/32]! + l[288]! * a[k]!
      raw * (chi (off+slot) + l[304]! * chi (off+n*d+slot))
  level 32 1024 0 + level 16 256 65536

def evaluate (c : Public) (xs : List E) : E :=
  let n := 36864*c.h.x.profile.width
  let lo := eqTable (xs.take 2)
  let rest := xs.drop 2
  let g := grid rest
  let rho := grid c.claims.point
  let rowWeight := sum 4 fun j => lo[j]! * scalar (16^j)
  let laneWeight := sum 4 fun j => lo[j]! * c.l[1890+j]!
  let kernel := weight (rest.take 8) (c.claims.point.take 8)
  let agree := kernel * sum (n/256) fun i => g.hi[i]! * rho.hi[i]!
  let atBit := fun i => lo[i%4]! * g.get (n+i/4)
  let bits := suffix c.l c.setup atBit
  let bitEval := sum 73728 fun i => atBit i * rho.get (n+i)
  rowWeight * main c g (eqTable (rest.take 10)) (eqTable (rest.drop 10)) - laneWeight * agree +
    bits - c.l[1889]! * bitEval

end Projection
end Cryptix.CertiAkita.Direct.Reduction

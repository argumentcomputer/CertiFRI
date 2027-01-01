import Cryptix.CertiAkita.DirectReduction

/-!
# Second direct reduction over the committed signed nibbles

The previous commitment has one digit per input rather than eight.
There are 1024 positions per block and either 128 or 256 blocks.
The carried vector consists of five response digits per coefficient,
32 radix-16 planes for each image and the same two binary paths.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct.Second

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)

open QuadField (F E)
open QuadProduct (encodeRow)
open Reduction (Pending Claims RangeContext version draw? productDraw productRounds sumSize)
open Reduction.Projection (grid eqTable powers scalar rotate rowDot sum scale)

def blocks (a : Profile) := a.width / 4
def variables (a : Profile) := a.width.log2+13
def mainCount (a : Profile) := 5*1024*1024 + 32*1536*blocks a
def active (a : Profile) := mainCount a + 73728
def headerBytes (a : Profile) := 264 + 4*variables a
def productBytes (a : Profile) := 36 + 68*(variables a+2)
def proofBytes (a : Profile) := 256 + headerBytes a + sumSize (variables a) + productBytes a

structure Header where
  a : Profile
  previous : Pending
  opening : Image
  next : Image
  nonces : ByteArray

def Header.prior (h : Header) :=
  ["IX.Akita.Dir1602".toUTF8,encodeRow h.previous.cm,h.previous.bytes,encodeRow h.opening]

def Header.rangeContext (h : Header) : RangeContext :=
  ⟨Reduction.axes h.a,variables h.a,h.prior,h.next,h.nonces⟩

def header? (a : Profile) (previous : Pending) (op raw : ByteArray) : Option Header := do
  guard (previous.point.length = Reduction.axes a ∧ raw.size = headerBytes a)
  let opening ← readImage? op
  let next ← readImage? (raw.extract 8 264)
  let h : Header := ⟨a,previous,opening,next,raw.extract 264 raw.size⟩
  guard (h.rangeContext.bytes = raw)
  return h

def seed (h : Header) :=
  hashWithPersonal "IX.Akita.PFold02".toUTF8
    (framed [h.previous.bytes,encodeRow h.opening,le 4 1])

def lane (d : Digest64) (i : Nat) :=
  QuadShell.draw (hashWithPersonal "IX.Akita.PLane02".toUTF8 (framed [d.toBytes,le 8 i]))

structure Public where
  h : Header
  claims : Claims
  setup : Array F
  l : Array E
  radix : Array E

def publicData (h : Header) (claims : Claims) (setup : Array F) (alpha : E) : Public :=
  ⟨h,claims,setup,powers alpha 1894,powers (scalar 16) 32⟩

def target (c : Public) :=
  let publicRows := sum 16 fun i =>
    scale c.h.previous.cm[i]! c.l[288+i]! + scale c.h.opening[i]! c.l[592+i]!
  let pending := sum 5 fun i => c.l[1889+i]! * c.claims.values (Fin.ofNat 5 i)
  c.l[608]! * c.h.previous.value + publicRows - pending

def response (c : Public) (point : List E) :=
  let xs := c.h.previous.point
  let pos := eqTable ((xs.drop 10).take 10)
  let source := eqTable (xs.take 2)
  let low := eqTable (point.take 10)
  let high := eqTable (point.drop 10)
  let v := rotate c.l 1024 fun k => low[k]!
  let contract := sum 1024 fun k => low[k]! * source[k%4]! * c.l[1633+k/4]!
  sum 1024 fun i =>
    let image := c.l[609]! * rowDot c.setup (1024*i) v
    let limbs := sum 5 fun j => c.radix[j]! * high[5*i+j]!
    (image + pos[i]!*contract)*limbs

def imageTerms (c : Public) (point : List E) :=
  let n := blocks c.h.a
  let xs := c.h.previous.point
  let g := grid point
  let e0 := 5*1024*4
  let t0 := e0+64*n
  let weights := rotate c.l 256 fun i => g.lo[i]!
  let paths := sum (128*n) fun i =>
    let f := g.hi[t0+i]!
    let h := if i < 64*n then g.hi[e0+i]! * c.l[304]! else 0
    (f+h) * rowDot c.setup (256*i) weights
  let atBlock := eqTable (xs.drop 20)
  let basis := eqTable ((xs.drop 2).take 8)
  let y := c.l[608]! * sum 256 fun j => basis[j]! * g.lo[j]!
  let f := (Array.range 4).map fun s =>
    rotate c.l 1024 fun i => if i/256 = s then g.lo[i%256]! else 0
  let row := fun i => sum 32 fun j => c.radix[j]! * g.hi[i+j]!
  let s := seed c.h
  let folded := sum n fun b =>
    let v := lane s b
    let ep := c.l[1633]! * sum 256 fun j => scale v[j]! weights[j]!
    let e := e0 + 64*b
    let partials := (y*atBlock[b]! - ep) * (row e + QuadField.u * row (e+32))
    let images := sum 4 fun k =>
      let tp := sum 256 fun j => scale v[j]! f[k]![4*j]!
      tp * row (t0+128*b+32*k)
    partials - c.l[609]! * images
  folded - paths

def evaluate (c : Public) (xs : List E) :=
  let count := mainCount c.h.a / 4
  let lo := eqTable (xs.take 2)
  let rest := xs.drop 2
  let g := grid rest
  let rho := grid c.claims.point
  let laneWeight := sum 4 fun j => lo[j]! * c.l[1890+j]!
  let kernel := Reduction.weight (rest.take 8) (c.claims.point.take 8)
  let agree := kernel * sum (count/256) fun i => g.hi[i]! * rho.hi[i]!
  let atBit := fun i => lo[i%4]! * g.get (count+i/4)
  let bits := Reduction.Projection.suffix c.l c.setup atBit
  let bitEval := sum 73728 fun i => atBit i * rho.get (count+i)
  response c xs + imageTerms c xs - laneWeight * agree + bits - c.l[1889]! * bitEval

def endpoint? (setup : Array F) (h : Header) (claims : Claims) (sc prod : ByteArray) :
    Option (List E × E) := do
  guard (setup.size = h.a.capacity ∧ h.previous.point.length = Reduction.axes h.a ∧
    claims.point.length = variables h.a ∧ prod.size = productBytes h.a)
  let prior := framed (h.prior ++ [h.rangeContext.bytes,sc,le 8 (Reduction.axes h.a)])
  let alpha ← productDraw prior 0 ⟨[],0⟩ 0 0 true (prod.extract 0 4)
  let pub := publicData h claims setup alpha
  let n := variables h.a+2
  let last ← productRounds prior prod alpha n 4 ⟨[],target pub⟩
  let y ← QuadField.read? prod (4+68*n)
  guard (last.point.length = n ∧ last.claim = evaluate pub last.point * y)
  return (last.point,y)

def nextSession (h : Header) (proof : ByteArray) (xs : List E) (y : E) :=
  hashWithPersonal "IX.Akita.PNext02".toUTF8 (framed
    [h.previous.bytes,encodeRow h.previous.cm,proof,points xs ++ QuadField.encode y])

def replay? (a : Profile) (previous : Pending) (proof : ByteArray) : Option Pending := do
  guard (proof.size = proofBytes a)
  let i := 256+headerBytes a
  let j := i+sumSize (variables a)
  let h ← header? a previous (proof.extract 0 256) (proof.extract 256 i)
  let sc := proof.extract i j
  let claims ← Reduction.reduce? h.rangeContext sc
  let setup ← QuadSetup.derive? a.capacity
  let (xs,y) ← endpoint? setup h claims sc (proof.extract j proof.size)
  return ⟨h.next,xs,y,nextSession h proof xs y⟩

/-- The outer caller supplies neither pending tuple. Both are replayed. -/
def derivePending? (front : Front) (x : Input) (cm arithmetic first second : ByteArray) :
    Option Pending := do
  guard (256+x.profile.heights+x.arithmeticSize+first.size+second.size < 100000)
  let previous ← Reduction.derivePending? front x cm arithmetic first
  replay? x.profile previous second

end Cryptix.CertiAkita.Direct.Second

import Cryptix.CertiAkita.QuadWire

/-!
# Public quadratic link calculation

Use a byte table for all 64 powers of the bit challenge. The signs
are handled by one histogram per byte, with quadratic weights. The
two marginals are computed independently. Their contraction gives
the public factor at the point required by the residual PCS claim.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadKernel

open Cryptix.CertiFRI.P3 (Digest64 GoldilocksExt5)
open Cryptix.CertiWHIR (powersExt5 buildEqTable)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open QuadWire (Channel Header Progress Request)
open QuadField (E embed)
open LinkWire (reportCount)

def axes? (h : Header) (o : OuterAirTransparentResult) : Option LinkAxis.Axes := do
  guard (LinkAxis.nv? o.zWhir.size = some h.nv)
  guard (o.targets.size == 20 && h.gold.size == 5 && h.nonce < 16 &&
    h.moments.size == 635 && h.reports.size == reportCount)
  let powers := powersExt5 (GoldilocksExt5.ofBasis h.gold) 20
  guard (LinkAxis.momentValue h.moments = LinkAxis.fourTarget o.targets powers)
  return LinkAxis.factors (h.nv/2) o.zWhir powers

def expand (v : Array E) (x : E) : Array E :=
  (v.map (· * (1-x))) ++ (v.map (· * x))

def eqs (p : Array E) := p.foldl expand #[1]

def powers (x : E) (n : Nat) : Array E :=
  (List.range n).foldl (fun a i => a.push (a.getD i 0 * x)) #[1]

def byteValue (p : Array E) (j b : Nat) : E :=
  (List.range 8).foldl (fun x i => if b.testBit i then x + p.getD (8*j+i) 0 else x) 0

def table (r : E) :=
  let p := powers r 63
  Array.ofFn (n := 2048) fun i => byteValue p (i.val/256) (i.val%256)

def bits (tab : Array E) (v : Nat) :=
  (List.range 8).foldl (fun x i => x + tab.getD (i*256+(v >>> (8*i))%256) 0) 0

def selected (counts : Array E) (j : Nat) :=
  (List.range 256).foldl (fun x i =>
    if i.testBit (j%8) then x + counts.getD (256*(j/8)+i) 0 else x) 0

structure Marginal where
  limbs : Array E
  signs : Array E

def marginal (H : Channel) (seed : Digest64) (side : Nat) (tab ws : Array E)
    (axis : Array GoldilocksExt5) : Marginal := Id.run do
  let mut counts : Array E := Array.replicate (256*88) 0
  let mut limbs : Array E := Array.replicate 5 0
  let mut total : E := 0
  for i in [:axis.size] do
    let w := ws.getD i 0
    let row := (axis.getD i GoldilocksExt5.zero).toBasis
    for j in [:5] do
      let u := bits tab (row.getD j .zero).toNat
      limbs := limbs.modify j (· + w*u)
    let signs := H.signs seed side i
    for j in [:88] do
      counts := counts.modify (256*j + (signs[j]?.getD 0).toNat) (· + w)
    total := total + w
  let values := Array.ofFn (n := reportCount) fun k =>
    let v := selected counts k.val
    v + v - total
  return ⟨limbs,values⟩

def weight (s w : E) (l h : Marginal) : E :=
  let z := powers s 4
  let term := fun i j =>
    let f := if 5 ≤ i+j then embed 3 else embed 1
    f * (l.limbs.getD i 0 * h.limbs.getD j 0) * z.getD ((i+j)%5) 0
  let product := (List.range 5).foldl (fun x i =>
    (List.range 5).foldl (fun y j => y + term i j) x) 0
  let signs := (List.range reportCount).foldr (fun j y =>
    (l.signs.getD j 0 * h.signs.getD j 0 + y)*w) 0
  embed 4 * product + signs

def factor? (H : Channel) (h : Header) (axes : LinkAxis.Axes) (point : Array E) :
    Option E := do
  guard (point.size == h.nv && (h.nv == 30 || h.nv == 32))
  let k := h.nv / 2
  guard (axes.a.size == 2^k && axes.b.size == 2^k)
  let tab := table h.r
  let lo := marginal H h.seed 0 tab (eqs (point.extract 0 k)) axes.a
  let hi := marginal H h.seed 1 tab (eqs (point.extract k h.nv)) axes.b
  return weight h.s h.w lo hi

structure Checked where
  header : Header
  endState : Progress
  factor : E
  request : Request

/-- The value is supplied by the prover. The request still requires
an opening of the matching polynomial at this exact point and session. -/
def reduce? (H : Channel) (ctx air wire : ByteArray) (o : OuterAirTransparentResult)
    (value : E) : Option Checked := do
  let n ← LinkAxis.nv? o.zWhir.size
  let h ← QuadWire.header? H n ctx o.root0 air wire
  let final ← QuadWire.rounds? H h wire
  let axes ← axes? h o
  let k ← factor? H h axes final.point
  guard (final.claim = value * k)
  return ⟨h,final,k,⟨final.point,H.session o.root0 final.state,value⟩⟩

end Cryptix.CertiAkita.QuadKernel

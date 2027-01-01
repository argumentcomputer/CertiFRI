import Cryptix.CertiAkita.LinkAxis
import Cryptix.CertiAkita.BookScan

/-!
# Sumcheck for the public cross-field weights

The public kernel is a sum of products of low and high factors. Compute
each marginal using the Boolean equality weights of the opening point.
A sign is a bit in a BLAKE2b output. Grouping by the value of each
byte lets eight probes share the same equality weight accumulation.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.LinkKernel

open Cryptix.CertiFRI.P3 (Digest64 GoldilocksExt5)
open Fp128 (q F)
open LinkWire (Transcript reportCount momentCount signBytes)

def signed : Int → F
  | .ofNat n => Fin.ofNat q n
  | .negSucc n => -(Fin.ofNat q (n+1))

def horner (r : F) (values : Array Int) : F :=
  values.foldr (fun v acc => signed v + r * acc) 0

def initial (t : Transcript) : F :=
  let rows := Array.ofFn (n := 5) fun k =>
    horner t.r (t.moments.extract (k.val * momentCount) ((k.val+1) * momentCount))
  rows.foldr (fun v acc => v + t.s * acc) 0 + t.w * horner t.w t.reports

def final? (t : Transcript) :=
  BookSum.replay? t.nv 2 (initial t) none t.bodies t.point

/-- Each entry is the evaluation of one byte at its original bit positions. -/
def byteValues (r : F) : Array F := Id.run do
  let mut out := Array.mkEmpty 2048
  let mut pow : F := 1
  for j in [:8] do
    out := out.push 0
    for b in [:8] do
      for i in [:2^b] do
        out := out.push (out.getD (j*256+i) 0 + pow)
      pow := pow*r
  return out

def bits (table : Array F) (word : Nat) : F := Id.run do
  let mut acc : F := 0
  for i in [:8] do
    acc := acc + table.getD (256*i + ((word >>> (i*8)) % 256)) 0
  return acc

def byteCount := reportCount/8

def readSigns (counts : Array Nat) (total : F) : Array F :=
  Array.ofFn (n := reportCount) fun i => Id.run do
    let mut sum := 0
    for b in [:256] do
      if b.testBit (i.val%8) then
        sum := sum + counts.getD (256*(i.val/8) + b) 0
    return Fin.ofNat q (sum+sum) - total

structure Partial where
  coeffs : Array F
  signs : Array F
  deriving DecidableEq

def marginal (seed : Digest64) (side : Nat) (table weights : Array F)
    (axis : Array GoldilocksExt5) : Partial := Id.run do
  let mut counts : Array Nat := Array.replicate (256*byteCount) 0
  let mut coeffs : Array F := Array.replicate 5 0
  let mut total : F := 0
  for i in [:axis.size] do
    let v := weights.getD i 0
    let vec := (axis.getD i GoldilocksExt5.zero).toBasis
    for k in [:5] do
      let x := bits table (vec.getD k .zero).toNat
      coeffs := coeffs.modify k (· + v*x)
    let bytes := signBytes seed side i
    for j in [:byteCount] do
      let b := bytes[j]?.getD 0
      counts := counts.modify (256*j+b.toNat) (· + v.val)
    total := total + v
  return ⟨coeffs,readSigns counts total⟩

/-- Component products reduce by θ⁵ = 3 before evaluation at s. -/
def weighted (s w : F) (l h : Partial) : F := Id.run do
  let mut acc : F := 0
  for a in [:5] do
    for b in [:5] do
      let mul : F := if 5 ≤ a+b then 3 else 1
      acc := acc + mul * (l.coeffs.getD a 0) * (h.coeffs.getD b 0) * s ^ ((a+b)%5)
  let mut signs : F := 0
  for j in [:reportCount] do
    let i := reportCount-1-j
    signs := (signs + (l.signs.getD i 0)*(h.signs.getD i 0))*w
  return 4*acc + signs

def weight? (t : Transcript) (axes : LinkAxis.Axes) : Option F := do
  guard ((t.nv == 30 || t.nv == 32) && t.point.size == t.nv)
  let k := t.nv / 2
  guard (axes.a.size == 2^k && axes.b.size == 2^k)
  let table := byteValues t.r
  let l := marginal t.seed 0 table (BookScan.eqs (t.point.extract 0 k)) axes.a
  let h := marginal t.seed 1 table (BookScan.eqs (t.point.extract k t.nv)) axes.b
  return weighted t.s t.w l h

def check (t : Transcript) (axes : LinkAxis.Axes) (value : F) : Bool :=
  match final? t, weight? t axes with
  | some claim, some weight => decide (claim = value * weight)
  | _, _ => false

theorem check_iff (t : Transcript) (axes : LinkAxis.Axes) (value : F) :
    check t axes value = true ↔ ∃ claim weight, final? t = some claim ∧
      weight? t axes = some weight ∧ claim = value * weight := by
  cases hf : final? t <;> cases hw : weight? t axes <;> simp [check,hf,hw]

end Cryptix.CertiAkita.LinkKernel

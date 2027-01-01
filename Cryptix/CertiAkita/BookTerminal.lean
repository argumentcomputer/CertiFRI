import Cryptix.CertiAkita.BookReplay
import Cryptix.CertiAkita.BookRing
import Cryptix.CertiAkita.BookMatrix
import Cryptix.CertiAkita.BookSparseLevelSpec

/-!
# Direct terminal of the two selected fp128_dense schedules

The five transmitted blocks leave one missing ring of partial
evaluations and four missing rings of matrix images. Recover them
under the final fold challenge, check the prior SHA3 digests, and
take the Lagrange inner product of the complete partials. Every
coefficient and every challenge comes from the parsed opening or
the fixed public matrix seed.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.BookTerminal

open BookRing (table mul add inverse? recover?)
open BookSparse (Challenge)
open Fp128 (F)

def ring (v : Array F) (i : Nat) := v.extract (i*64) (i*64+64)

/-- The six live blocks use the first six weights of the last
three point coordinates. The adjacent 64 ring coefficients vary
fastest, followed by 256 positions. -/
def position (point : Array F) (z : Array Int) : Array F :=
  let p := point.extract 6 14
  let weights := table 256 fun i => BookRhs.weight p i.val
  table 64 fun k => Poly.sum 256 fun i =>
    weights.getD i 0 * BookMatrix.centered (z.getD (i*64+k.val) 0)

def trace (point es : Array F) : F :=
  let low := point.extract 0 6
  let high := point.extract 14 17
  let inner := table 64 fun i => BookRhs.weight low i.val
  Poly.sum 6 fun i =>
    BookRhs.weight high i * Poly.sum 64 fun j => es.getD (i*64+j) 0 * inner.getD j 0

def digest (xs : Array F) :=
  let tag := "akita-pcs/field-digest/v8".toUTF8
  Sha3.sha3_256 (tag ++ Fp128.le (32-tag.size) 0 ++ Book.encode xs)

def partialSum (cs : Array Challenge) (v : Array F) (width row : Nat) : Array F :=
  (List.range 5).foldl (fun acc i =>
    let c := ((cs[i]?).map Challenge.row).getD #[]
    add acc (mul 64 c (ring v (i*width+row)))) (Array.replicate 64 0)

def solveRows? (cs : Array Challenge) (t c inv az : Array F) : Option (Array F) := do
  let mut out := #[]
  for i in [:4] do
    let row ← recover? c inv (partialSum cs t 4 i) (ring az i)
    out := out ++ row
  return out

structure Last where
  matrix : Array F
  inverse : Array F
  e : Array F
  t : Array F
  deriving DecidableEq

def shape (v : Book.Terminal) (cs : Array Challenge) : Bool :=
  v.input.point.size == 17 && v.data.e.size == 320 && v.data.t.size == 1280 &&
  v.data.z.size == 16384 && cs.size == 6 && cs.all fun c => c.row.size == 64

def reconstruct? (v : Book.Terminal) (cs : Array Challenge) : Option Last := do
  guard (shape v cs)
  let c ← cs[5]?
  let inv ← inverse? c.row
  let e ← recover? c.row inv (partialSum cs v.data.e 1 0) (position v.input.point v.data.z)
  let matrix ← BookMatrix.mul? v.data.z
  let t ← solveRows? cs v.data.t c.row inv matrix
  return ⟨matrix,inv,e,t⟩

def authentic (v : Book.Terminal) (last : Last) : Bool :=
  decide (digest last.e = v.data.eDigest ∧ digest last.t = v.data.tDigest ∧
    trace v.input.point (v.data.e ++ last.e) = v.input.value)

def checked? (v : Book.Terminal) (cs : Array Challenge) : Option Last :=
  (reconstruct? v cs).filter (authentic v)

theorem checked_iff (v : Book.Terminal) (cs : Array Challenge) (last : Last) :
    checked? v cs = some last ↔
    reconstruct? v cs = some last ∧ digest last.e = v.data.eDigest ∧
    digest last.t = v.data.tDigest ∧
    trace v.input.point (v.data.e ++ last.e) = v.input.value := by
  rw [checked?,Option.filter_eq_some_iff,authentic,decide_eq_true_eq]

def challenges? (p : BookWire.Profile) (t : Book.Terminal) :=
  BookSparse.decodeLevel? p.nv (Book.formats p).size t.tape

def verify? (o : Book.Obligations) : Option Last := do
  let cs ← challenges? o.profile o.terminal
  checked? o.terminal cs

end Cryptix.CertiAkita.BookTerminal

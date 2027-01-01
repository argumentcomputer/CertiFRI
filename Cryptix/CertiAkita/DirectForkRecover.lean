import Cryptix.CertiAkita.DirectForkBlock
import Cryptix.CertiAkita.DirectForkDecode
import Cryptix.CertiAkita.DirectForkPaths

/-!
# Reassembling private columns after the three p275 folds

A source block consists of balanced planes. A carried block already
has one signed coefficient per position. A candidate for a carried
column is usable only if its entire omitted suffix is zero and its
centered live coefficients fit the requested radius. These checks
take place inside the recovery experiment.
-/

namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (p F)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open Cryptix.CertiBlake2b (Digest64)

variable {n m : Nat}

def row (v : Array F) (b : Fin n) : Columns 1024 m :=
  fun i k => v.getD ((b.val*m+i.val)*1024+k.val) 0

def agrees (t : Fin n → Columns 1024 m) (v : Array F) :=
  (List.finRange n).all fun b => sameColumns (t b) (row v b)

def fit (radius : Nat) (v : Array F) :=
  v.all fun x => decide (min x.val (p-x.val) ≤ radius)

def accept (len radius : Nat) (t : Fin n → Columns 1024 m) : Option (Array F) := do
  guard (len ≤ n*m*1024)
  let v := flatten n m len t
  guard (fit radius v && agrees t v)
  return v

def carried? (len radius : Nat) (x : Sample n m)
    (y : Fin n → Sample n m) : Option (Array F) :=
  (collect? x y).bind (accept len radius)

def initial? (a : Profile) (live : Nat) (x : Sample a.width (8*a.width))
    (y : Fin a.width → Sample a.width (8*a.width)) : Option (Array F) := do
  guard (live ≤ 2^a.nv)
  let blocks ← collect? x y
  return reassemble a live blocks

def sample₁ (a : Profile) (ch : Fin a.width → Challenge) (u : Array F) :
    Sample a.width (8*a.width) :=
  ⟨ch,response₁ a u⟩

def sample₂ (a : Profile) (ch : Fin (Second.blocks a) → Challenge) (v : Array F) :
    Sample (Second.blocks a) 1024 :=
  ⟨ch,response₂ v⟩

def sample₃ (a : Profile) (ch : Fin (Direct.Tail.blocks a) → Challenge) (u : Array F) :
    Sample (Direct.Tail.blocks a) 256 :=
  ⟨ch,fun i k => u.getD (1024*i.val+k.val) 0⟩

def firstSize (a : Profile) := 4*36864*a.width+73728

def second? (a : Profile) (x : Sample (Second.blocks a) 1024)
    (ys : Fin (Second.blocks a) → Sample (Second.blocks a) 1024) :=
  carried? (firstSize a) 8 x ys

def third? (a : Profile) (x : Sample (Direct.Tail.blocks a) 256)
    (ys : Fin (Direct.Tail.blocks a) → Sample (Direct.Tail.blocks a) 256) :=
  carried? (Second.active a) 8 x ys

/-- The replacement transcript uses the anchor tape everywhere
except the single digest selected by its coordinate. -/
def substitute (ch : Fin n → Challenge) (i : Fin n) (d : Digest64) : Fin n → Challenge :=
  fun j => if j = i then QuadShell.draw d else ch j

/-- Materialize one sample per changed lane, with no access to a
claimed predecessor. Sizes and path compatibility are checked by
the caller at the level of the observed transcripts. -/
def bank (a : Profile) (d : Fin (Direct.Tail.blocks a) → Digest64) (u : Array F)
    (ys : Fin (Direct.Tail.blocks a) → Digest64 × Array F) : Option (Array F) :=
  let ch := Vector.ofFn fun i => QuadShell.draw (d i)
  third? a (sample₃ a ch.get u)
    (fun i => sample₃ a (substitute ch.get i (ys i).1) (ys i).2)

end Cryptix.CertiAkita.Direct.Fork

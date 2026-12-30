import Cryptix.CertiAkita.Commit

/-!
# The packing fold, quotient columns and verifier rows

The private witness has order Z, E, T, four ordinary quotients, then two
stages of F digits, H digits and their respective quotients (76).
The public row functions read scalar addresses of a putative witness.
They only need setup, geometry, the point and the challenges. Evaluating
on a basis vector returns a public matrix entry for the fused sum-check.
-/

namespace Cryptix.CertiAkita.Params

variable {q : Nat} [NeZero q] (p : Params q)

/-- The quotient of a single compression row is constant for d = 2. -/
def compressionCarry (u : R q) : Fin q :=
  R.carry p.m (R.pair p.setup) (R.bits p.m u)

/-- Ordinary product high coefficients, in the ring row order of Fig. 5.
The orientation of the A equation is A z minus the folded images (114). -/
def quotient (f : Nat → Fin q) (r : Point q) (c : Nat → R q) : Nat → Fin q
  | 0 => R.carry p.count c (p.partials f r)
  | 1 => R.carry p.width (R.pair p.setup) (p.response f c) - R.carry p.count c (p.inner f)
  | 2 => R.carry (p.count*p.n) (R.pair p.setup) (p.planes (p.inner f))
  | 3 => R.carry (p.count*p.n) (R.pair p.setup) (p.planes (p.partials f r))
  | 4 => p.compressionCarry (p.raw (p.inner f))
  | 5 => p.compressionCarry (p.raw (p.partials f r))
  | 6 => p.compressionCarry (p.compress (p.raw (p.inner f)))
  | 7 => p.compressionCarry (p.compress (p.raw (p.partials f r)))
  | _ => 0

/-- Insert two binary values ahead of each pair of compression quotients. -/
def qPos (i : Nat) := if i < 4 then i else if i < 6 then i+2 else i+4

def suffix (f : Nat → Fin q) (r : Point q) (c : Nat → R q) (i : Nat) : R q :=
  if i < 4 then ⟨p.quotient f r c i, 0⟩
  else if i = 4 then p.raw (p.inner f)
  else if i = 5 then p.raw (p.partials f r)
  else if i < 8 then ⟨p.quotient f r c (i-2), 0⟩
  else if i = 8 then p.compress (p.raw (p.inner f))
  else if i = 9 then p.compress (p.raw (p.partials f r))
  else ⟨p.quotient f r c (i-4), 0⟩

/-- Logical ring values before digit decomposition and alignment. -/
def values (f : Nat → Fin q) (r : Point q) (c : Nat → R q) (j : Nat) : R q :=
  if j < p.width then p.response f c j
  else if j < p.width + p.count then p.partials f r (j - p.width)
  else if j < p.aux then p.inner f (j - (p.width + p.count))
  else p.suffix f r c (j - p.aux)

/-- This private table is fixed before α, τ₀ or τ₁. -/
def witness (f : Nat → Fin q) (r : Point q) (c : Nat → R q) : Nat → Fin q :=
  p.layout.encode (p.values f r c)

/-! ## Public row computations -/

def readFour (w : Nat → Fin q) (i : Nat) : R q :=
  R.decode 4 p.n (p.layout.get w i)

def readBits (w : Nat → Fin q) (j : Nat) : R q :=
  R.decode 2 p.m (p.layout.get w (p.aux + j))

/-- Linear left side of a relation with the public target moved to the right.
B and D use the original digits, without recomposition and re-decomposition. -/
def lhs (r : Point q) (c : Nat → R q) (α : Fin q) (w : Nat → Fin q) : Nat → Fin q
  | 0 => R.scan α p.count c (fun i => p.readFour w (p.width + i)) -
      R.eval α (Source.project p.n r.pos (p.readFour w))
  | 1 => R.scan α p.width (R.pair p.setup) (p.readFour w) -
      R.scan α p.count c (fun i => p.readFour w (p.width + p.count + i))
  | 2 => R.scan α (p.count*p.n) (R.pair p.setup)
      (fun i => p.layout.get w (p.width + p.count + i/p.n) (i%p.n)) - R.eval α (p.readBits w 4)
  | 3 => R.scan α (p.count*p.n) (R.pair p.setup)
      (fun i => p.layout.get w (p.width + i/p.n) (i%p.n)) - R.eval α (p.readBits w 5)
  | 4 => R.scan α p.m (R.pair p.setup) (p.layout.get w (p.aux+4)) - R.eval α (p.readBits w 8)
  | 5 => R.scan α p.m (R.pair p.setup) (p.layout.get w (p.aux+5)) - R.eval α (p.readBits w 9)
  | 6 => R.scan α p.m (R.pair p.setup) (p.layout.get w (p.aux+8))
  | 7 => R.scan α p.m (R.pair p.setup) (p.layout.get w (p.aux+9))
  | 8 => Source.eval r (fun i => p.readFour w (p.width + i))
  | _ => 0

/-- The scalar equation has no quotient and no α weight. -/
def row (r : Point q) (c : Nat → R q) (α : Fin q) (i : Nat) (w : Nat → Fin q) : Fin q :=
  if i < 8 then
    p.lhs r c α w i - (α*α+1) * R.eval α (p.readFour w (p.aux + qPos i))
  else p.lhs r c α w i

/-- Only the final F and H rows and the scalar row have nonzero targets. -/
def target (cm op : R q) (v α : Fin q) : Nat → Fin q
  | 6 => R.eval α cm
  | 7 => R.eval α op
  | 8 => v
  | _ => 0

/-- Combine nine rows on a four-bit domain, zero-extending the unused rows. -/
def batch (r : Point q) (c : Nat → R q) (α : Fin q) (tau : List (Fin q))
    (w : Nat → Fin q) : Fin q := mle tau (fun i => p.row r c α i w)

end Cryptix.CertiAkita.Params

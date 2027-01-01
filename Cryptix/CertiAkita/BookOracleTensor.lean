import Cryptix.CertiAkita.BookReplay
import Cryptix.CertiAkita.BookSparseLevel

/-!
# Stage 2 tensor contractions for the two fp128_dense profiles

All points are in physical digit-table order with the low coefficient
bits first. The single trace opening has claim coefficient one. Each
physical L2 level in these profiles has a single Z segment starting
at zero and one virtual table batched by eta.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookOracle

open Fp128 (F q)
open BookWire (Profile)

def sum (n : Nat) (f : Nat → F) : F := ((List.range n).map f).sum

def low (p : Array F) (bits : Nat) := p.extract 0 bits
def high (p : Array F) (bits : Nat) := p.extract bits p.size

def eq (p r : Array F) := BookSum.equality p.toList r.toList

/-- The support consists of complete aligned D16 cells. This is
the joint extension of two Boolean equality tables on that support. -/
def restricted (p r : Array F) (start len : Nat) : F :=
  let a := high p 4
  let b := high r 4
  eq (low p 4) (low r 4) *
    sum (len / 16) (fun i =>
      BookRhs.weight a (start/16+i) * BookRhs.weight b (start/16+i))

def digits (point : Array F) (start count basis : Nat) : F :=
  sum count (fun i => Fin.ofNat q basis ^ i * BookRhs.weight point (start+i))

/-- Direct physical response virtualization. The two high-coordinate
addresses are the witness digit and the corresponding physical row. -/
def physical (p r : Array F) (eta : F) (rows depth basis : Nat) : F :=
  let a := high p 6
  let b := high r 6
  eta * eq (low p 6) (low r 6) *
    sum rows (fun i => BookRhs.weight a i * digits b (i*depth) depth basis)

/-- Lagrange evaluation of the E cells. The low six coordinates of
the input contribute the packed inner point. The position bits are
skipped before evaluating the live block prefix. -/
def trace (input r : Array F) (positionBits blocks depth count basis : Nat) : F :=
  let selector := high input (6+positionBits)
  let point := high r 6
  let start := (2^positionBits)*depth
  eq (low input 6) (low r 6) *
    sum blocks (fun i =>
      BookRhs.weight selector i * digits point (start+i*count) count basis)

end Cryptix.CertiAkita.BookOracle

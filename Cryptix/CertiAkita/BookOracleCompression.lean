import Cryptix.CertiAkita.BookOracleShape

/-!
# Stage 2 compressed-payload oracle

The four map rows are F1, H1, F2, H2. Each takes a rank-one prefix of
the same setup in its own ring dimension. The quotient route evaluates
the product before reduction and subtracts the (X^d + 1) quotient
rows. The reduced route evaluates each monomial after negacyclic
reduction. Both routes subtract the binary recompositions from the
corresponding source rows.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookOracle

open Fp128 (F q)

abbrev Setup := Vector F 65536

/-- Value of X^(i+j) in a product of two degree-below-d polynomials. -/
def monomial (lifted : Bool) (alpha : F) (d i j : Nat) : F :=
  if lifted || decide (i+j < d) then alpha^(i+j) else -(alpha^(i+j-d))

/-- Contract the witness coefficient axis of one setup column.
The same vector applies to all columns of the map. -/
def kernel (lifted : Bool) (alpha : F) (bits : Nat) (r : Array F) : Array F :=
  let point := low r bits
  let d := 2^bits
  Array.ofFn (n := d) fun i =>
    sum d (fun j => BookRhs.weight point j * monomial lifted alpha d i.val j)

def mapWeight (setup : Setup) (lifted : Bool) (alpha : F) (r : Array F) (s : Span) : F :=
  let d := 2^s.bits
  let ks := kernel lifted alpha s.bits r
  let point := high r s.bits
  sum (s.len/d) (fun i =>
    BookRhs.weight point (s.start/d+i) *
      sum d (fun j => setup.toArray.getD (i*d+j) 0 * ks.getD j 0))

def alphaWindow (alpha : F) (r : Array F) (bits : Nat) : F :=
  let point := low r bits
  sum (2^bits) (fun i => BookRhs.weight point i * alpha^i)

/-- One source ring occupies a contiguous block inside every bit plane. -/
def recompose (alpha : F) (tau r : Array F) (s : Span) : F :=
  let coeff := alphaWindow alpha r s.sourceBits
  let point := high r s.sourceBits
  let start := s.start / (2^s.sourceBits)
  coeff * sum s.sourceRows (fun i =>
    BookRhs.weight tau (s.sourceRow+i) *
      sum 128 (fun bit =>
        (2 : F)^bit * BookRhs.weight point (start + bit*s.sourceRows + i)))

def quotient (p : Plan) (alpha : F) (r : Array F) (s : Span) : F :=
  let d := 2^s.bits
  let point := high r s.bits
  (alpha^d+1) * alphaWindow alpha r s.bits *
    digits point (s.quotient/d) p.quotientDepth p.level.basis

def layer (p : Plan) (setup : Setup) (alpha : F) (tau r : Array F) (s : Span) : F :=
  BookRhs.weight tau s.row *
    (mapWeight setup p.level.packing alpha r s - quotient p alpha r s) -
    recompose alpha tau r s

def compressionWeight (p : Plan) (setup : Setup) (alpha : F) (tau r : Array F) : F :=
  (p.spans.map (layer p setup alpha tau r)).sum

/-- No quotient or alignment coordinates belong to this support. -/
def binaryWeight (p : Plan) (stage1 stage2 : Array F) : F :=
  (p.spans.map (fun s => restricted stage1 stage2 s.start s.len)).sum

end Cryptix.CertiAkita.BookOracle

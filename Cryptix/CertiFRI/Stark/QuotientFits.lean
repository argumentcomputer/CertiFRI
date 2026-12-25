import Cryptix.CertiFRI.Stark.Admissible

/-!
# The quotient of a circuit fits in its chunks

A circuit is proved with `quotientDegree` chunks of its quotient, each of
degree below the trace height `n`. The quotient is the folded constraints
divided by the vanishing polynomial `X ^ n - 1`, so it fits when every folded
constraint, as a polynomial, has degree below `(quotientDegree + 1) * n`.

The degree a key records for a circuit (`maxConstraintDegree`, from which
`quotientDegree` is derived) counts the transition selector as degree zero, as
Plonky3's degree multiples do. On the trace domain the transition selector is
the polynomial `X - g⁻¹`, of degree one: a zero with two transition-selector
factors, such as `isTransition * isTransition * x * y` with
`maxConstraintDegree = 2`, has degree `2 n`, and its quotient does not fit in
one chunk. `Graph.quotientFitsAt` is the check with the true degrees: the
columns and the first-row and last-row selectors of degree `n - 1`, the
transition selector of degree one (`Admissible.sweepDeg`), and the lookup
constraints group by group.

Nothing is proved here. That the check makes the honest quotient fit is
`Proofs/CryptixProofs/CertiFRI/Theory/Stark/QuotientHonest.lean`.
-/

namespace Cryptix.CertiFRI.Stark.Model

variable {F : Type}

/-- A bound on the degree of the message of a lookup: the largest bound of its
arguments, given the bounds `degs` of the nodes. -/
def lookupArgDeg (degs : Array Nat) (l : Lookup) : Nat :=
  l.args.foldl (fun acc a => max acc (degs.getD a 0)) 0

/-- The degree check of one group of lookups, for a trace domain of order `n`:
with `s` the sum of the bounds of the messages of the group, the product of all
messages and a difference of the lookup trace (degree `n - 1`) has degree below
`cap`, and so has, for each lookup, the product of the other messages and its
multiplicity. -/
def lookupGroupFits (degs : Array Nat) (n cap : Nat) (group : Array Lookup) : Bool :=
  let s := ((List.range group.size).map fun j => lookupArgDeg degs (group.getD j default)).sum
  decide (s + (n - 1) < cap) &&
    (List.range group.size).all fun j =>
      decide (degs.getD (group.getD j default).multiplicity 0
        + (s - lookupArgDeg degs (group.getD j default)) < cap)

/-- **The degree check of a graph** with `quotientDegree` chunks and lookup
group size `groupSize`, for a trace domain of order `n = 2 ^ k`: every zero,
and every lookup constraint, has degree below `(quotientDegree + 1) * n`. -/
def _root_.Cryptix.CertiFRI.Stark.Graph.quotientFitsAt (g : Graph F) (quotientDegree groupSize k : Nat) :
    Bool :=
  let n := 2 ^ k
  let degs := Admissible.sweepDeg (n - 1) (n - 1) g.nodes
  let cap := (quotientDegree + 1) * n
  let size := max groupSize 1
  g.zeros.all (fun z => decide (degs.getD z 0 < cap)) &&
    (List.range (lookupGroups g.lookups.size groupSize)).all fun j =>
      lookupGroupFits degs n cap (g.lookups.extract (j * size) ((j + 1) * size))

/-- The degree check of a circuit for a trace domain of order `2 ^ k`. -/
def _root_.Cryptix.CertiFRI.Stark.Circuit.quotientFitsOk (c : Circuit F) (k : Nat) : Bool :=
  c.graph.quotientFitsAt c.quotientDegree c.lookupGroupSize k

/-- The degree check of a graph for every trace domain of order `2 ^ k`,
`k ≤ maxLog`. -/
def _root_.Cryptix.CertiFRI.Stark.Graph.quotientFits (g : Graph F) (quotientDegree groupSize maxLog : Nat) :
    Bool :=
  (List.range (maxLog + 1)).all fun k => g.quotientFitsAt quotientDegree groupSize k

end Cryptix.CertiFRI.Stark.Model

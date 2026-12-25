import Cryptix.CertiFRI.P3.ZkConcreteChecks
import CryptixTest.CertiFRI.Stark.V6ZkSingle

/-!
# The honest numerators fit the key's quotient slices

A hiding prover commits columns `t + (X ^ N - 1) b` with `deg b < N`, so of degree at most
`2 N - 1`; the selectors have degree at most `N - 1` and the boundary mask `U`, committed on the
smallest trace domain `N_m` and blinded the same way, degree at most `2 N_m - 1`. The quotient of a
circuit is split into `zkSlices` slices of length `N`, so it fits when the numerator has degree
below `(zkSlices + 1) · N`.

`numBound` bounds that degree constraint by constraint: a zero has the degree of its node (columns
`2 N - 1`, first-row and last-row selectors `N - 1`, transition selector `1`); a lookup group of
at most `G = min (max groupSize 1) lookups` messages, each of degree at most `Em` (the largest
argument node), is at most `G · Em + max Dd Mm`, with `Dd = max (2 N - 1) (N - 1 + 2 N_m - 1)` the
degree of the accumulator difference (the boundary term is a selector times the mask) and `Mm`
the largest multiplicity node.

On the three hiding fixtures every circuit has `numBound < (zkSlices + 1) · N`, while the bound of
the key check (`circB`), `(max groupSize 1 + 1) · max (maxNodeDeg) Dd`, does not fit at `zkSlices`
on any circuit. The circuit of the smallest layer with one lookup has
`numBound = (2 N - 1) + (3 N - 2) = 5 N - 3`, three below `5 N`: the polynomial mask raises the
degree of its boundary term by `N - 1` over a constant boundary term, and the slack
`(2 q + 1) N - (a (2 N - 1) + 3 N - 2)` with `q ≥ a + 1` (`a` the message degree multiple)
absorbs it.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkSlicesFit

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkConcreteChecks
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture threeCircuit threeCircuit8ary ultraCompact)

/-- The degree bound of the numerator of `ci` with trace height `N` and mask height `Nm`. -/
def numBound (ci : Circuit Goldilocks) (N Nm : Nat) : Nat :=
  let dg := Admissible.sweepDeg (2 * N - 1) (N - 1) ci.graph.nodes
  let roots := ci.graph.zeros.foldl (fun m z => max m (dg.getD z 0)) 0
  let G := min (max ci.lookupGroupSize 1) ci.graph.lookups.size
  let Em := ci.graph.lookups.foldl
    (fun m l => l.args.foldl (fun a x => max a (dg.getD x 0)) m) 0
  let Mm := ci.graph.lookups.foldl (fun m l => max m (dg.getD l.multiplicity 0)) 0
  let Dd := max (2 * N - 1) (N - 1 + (2 * Nm - 1))
  max roots (G * Em + max Dd Mm)

/-- The bound of the key check `circB`. -/
def keyBound (ci : Circuit Goldilocks) (N Nm : Nat) : Nat :=
  (max ci.lookupGroupSize 1 + 1) *
    max (Admissible.maxNodeDeg (2 * N - 1) (N - 1) ci.graph.nodes)
      (max (2 * N - 1) (N - 1 + (2 * Nm - 1)))

/-- For each active circuit: log height, `zkSlices`, `numBound`, `keyBound`, `N`. -/
def rows (f : Fixture) : List (Nat × Nat × Nat × Nat × Nat) :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys =>
      let ld := p.logDegrees
      let Nm := 2 ^ ld.foldl min 64
      (List.range (activeIndices p.active).length).map fun c =>
        let ci := circAt sys p.active c
        let N := 2 ^ ld.getD c 0
        (ld.getD c 0, ci.zkSlices, numBound ci N Nm, keyBound ci N Nm, N)
    | none => []
  | _, _ => []

def fixtures : List Fixture := [threeCircuit, threeCircuit8ary, ultraCompact]

#guard fixtures.map rows =
  [[(6, 8, 381, 762, 64), (5, 4, 157, 252, 32), (7, 4, 510, 1020, 128)],
   [(8, 8, 1533, 3066, 256), (7, 4, 637, 1020, 128), (9, 4, 2046, 4092, 512)],
   [(9, 8, 3580, 6138, 512), (9, 4, 2557, 4092, 512), (10, 4, 4094, 8188, 1024)]]

-- Every honest numerator fits its circuit's `zkSlices`.
#guard fixtures.all fun f => !(rows f).isEmpty &&
  (rows f).all fun (_, s, b, _, N) => b < (s + 1) * N

-- The key check's bound fits `zkSlices` on no circuit.
#guard fixtures.all fun f => (rows f).all fun (_, s, _, kb, N) => !(kb < (s + 1) * N)

-- One common `S`: the largest `zkSlices`, `8`, fits `numBound` on every circuit.
#guard fixtures.all fun f => (rows f).all fun (_, _, b, _, N) => b < (8 + 1) * N

end CryptixTest.CertiFRI.Stark.V6ZkSlicesFit

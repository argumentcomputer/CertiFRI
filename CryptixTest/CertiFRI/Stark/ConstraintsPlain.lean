import Cryptix.CertiFRI.Stark.ConstraintsPlain

/-!
# The check that every zero of a key is plain

`Admissible.constraintsPlainOk` accepts a system exactly when every zero of every circuit lies in
the longest prefix of nodes that read neither the lookup trace nor a public value. Small
synthetic circuits with one main column:

* `plainCircuit`: the zero `x * (x - 1)` on the main column `x`; accepted.
* `pubCircuit`: the zero `x - pub 0`; rejected, the zero reads a public value.
* `stage2Circuit`: the zero `x - s`, `s` a lookup-trace column; rejected.
* `lateZeroCircuit`: a plain zero placed after a public-value node is rejected too: the plain
  prefix stops at the first node that is not plain.
-/

namespace CryptixTest.CertiFRI.Stark.ConstraintsPlain

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark

/-- A circuit with the given graph, one main column and one lookup-trace column. -/
def circuitOf (nodes : Array (Node Nat)) (zeros : Array Nat) : Circuit Nat where
  graph := { nodes, zeros, lookups := #[] }
  mainWidth := 1
  preprocessedWidth := 0
  preprocessedHeight := 0
  stage2Width := 1
  lookupGroupSize := 1
  constraintCount := zeros.size
  maxConstraintDegree := 2

/-- A system of the given circuits, without fixed traces. -/
def systemOf (circuits : Array (Circuit Nat)) : System Nat Nat where
  circuits
  preprocessedCommit := none
  preprocessedIndices := circuits.map fun _ => none
  fri := default
  maxLogDegree := 20

/-- The main column `x` on the current row. -/
def mainX : Node Nat := .var { source := .main, next := false, index := 0 }

/-- The lookup-trace column `s` on the current row. -/
def stage2S : Node Nat := .var { source := .stage2, next := false, index := 0 }

/-- `x * (x - 1)`: nodes `x`, `1`, `x - 1`, `x * (x - 1)`. -/
def plainCircuit : Circuit Nat :=
  circuitOf #[mainX, .const 1, .sub 0 1, .mul 0 2] #[3]

/-- `x - pub 0`. -/
def pubCircuit : Circuit Nat :=
  circuitOf #[mainX, .pub 0, .sub 0 1] #[2]

/-- `x - s`, `s` a lookup-trace column. -/
def stage2Circuit : Circuit Nat :=
  circuitOf #[mainX, stage2S, .sub 0 1] #[2]

/-- The zero `x * x` after an unused public-value node. -/
def lateZeroCircuit : Circuit Nat :=
  circuitOf #[mainX, .pub 0, .mul 0 0] #[2]

#guard Admissible.circuitZerosPlainOk plainCircuit
#guard Admissible.constraintsPlainOk (systemOf #[plainCircuit])
#guard Admissible.constraintsPlainOk (systemOf #[])

#guard !Admissible.circuitZerosPlainOk pubCircuit
#guard !Admissible.constraintsPlainOk (systemOf #[pubCircuit])
#guard !Admissible.constraintsPlainOk (systemOf #[plainCircuit, pubCircuit])

#guard !Admissible.circuitZerosPlainOk stage2Circuit
#guard !Admissible.constraintsPlainOk (systemOf #[stage2Circuit])
#guard !Admissible.constraintsPlainOk (systemOf #[stage2Circuit, plainCircuit])

#guard !Admissible.constraintsPlainOk (systemOf #[lateZeroCircuit])

/-- A zero in the plain prefix before a public-value node is accepted. -/
def earlyZeroCircuit : Circuit Nat :=
  circuitOf #[mainX, .mul 0 0, .pub 0] #[1]

#guard Admissible.constraintsPlainOk (systemOf #[earlyZeroCircuit])

end CryptixTest.CertiFRI.Stark.ConstraintsPlain

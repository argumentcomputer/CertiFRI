import Cryptix.CertiFRI.P3.VerifyBytes
import Cryptix.CertiFRI.Stark.ConstraintsPlain
import Cryptix.CertiFRI.Stark.QuotientFits

/-!
# The key-level hypotheses of completeness, on key files

Run from the repository root with
`lake env lean --run scripts/CompletenessKeyChecks.lean <name> <key.bin> [<name> <key.bin> …]`.

For each key it prints the runnable checks the completeness theorems take of a key: the
quotient-fit check `Graph.quotientFits` of every circuit (traces up to `2 ^ 32` rows), the rank
check of the fixed-trace positions, `Admissible.fixedOk` (`System.FixedOk`),
`Admissible.lookupsPlainOk` and `Admissible.constraintsPlainOk` (`LookupsPlain`, `ZerosPlain`),
and the stage-2 width `stage2Width = lookupGroups · 3`. It also prints `Key.check`, which now
includes the quotient-fit check.

A key file written with the version number `6` and the pinning flag (the layout of this
repository before the version number became `7`) is read with the version number `7`.
-/

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The position of a fixed trace counted among the circuits before it that have one. -/
def rankOf (sys : System Goldilocks Digest) (ci : Nat) : Nat :=
  ((List.range ci).filter fun c => (sys.preprocessedIndices.getD c none).isSome).length

def rankOk (sys : System Goldilocks Digest) : Bool :=
  (List.range sys.preprocessedIndices.size).all fun ci =>
    match sys.preprocessedIndices.getD ci none with
    | some v => v == rankOf sys ci
    | none => true

/-- A key written with the version number `6` and the pinning flag, with the version number `7`. -/
def upgrade (kb : ByteArray) : ByteArray :=
  let bs := kb.toList
  if bs.take 2 == [6, 0] then
    ⟨(encU16 keyVersion ++ bs.drop 2).toArray⟩
  else kb

def report (name : String) (kb : ByteArray) : IO Unit := do
  let kb := upgrade kb
  let some k := Decoder.run Wire.key kb | IO.println s!"{name}: does not parse"
  let some sys := k.buildSystem | IO.println s!"{name}: buildSystem = none"
  let fits := k.circuits.toList.zipIdx.filter fun (c, _) =>
    !c.graph.quotientFits c.quotientDegree c.lookupGroupSize twoAdicity
  let widths := sys.circuits.all fun c =>
    c.stage2Width == lookupGroups c.graph.lookups.size c.lookupGroupSize * 3
  IO.println s!"{name}: circuits {sys.circuits.size}"
  IO.println s!"  quotientFits {fits.isEmpty} (failing circuits {fits.map (·.2)})"
  IO.println s!"  rankOk {rankOk sys}, fixedOk {Admissible.fixedOk sys}, lookupsPlainOk {Admissible.lookupsPlainOk sys}, constraintsPlainOk {Admissible.constraintsPlainOk sys}, stage2Width {widths}"
  IO.println s!"  Key.check {k.check}"

def main (args : List String) : IO Unit := do
  let rec go : List String → IO Unit
    | name :: key :: rest => do report name (← IO.FS.readBinFile key); go rest
    | _ => pure ()
  go args

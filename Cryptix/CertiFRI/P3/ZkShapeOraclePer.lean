import Cryptix.CertiFRI.P3.ZkShapeOracle

/-!
# The model's shape record with `n` published sums and per-circuit widths

`modelRecPerOf` is `modelRecOf` with two of the model's sizes replaced by the sizes of the
concrete layer that fixes them:

* the published sums: `n` of them, the `P = n - 1` masked sums followed by the public last sum
  `0` (`HidingAlgOfAccs.lean`: `honestValsN`, `algHonest3N`); the second absorbed message is the
  lookup commitment and these `n` sums;
* the columns of the reduced openings: circuit `c` batches its own `wc c` main and lookup
  columns at `ζ` and at `g ζ` (`wPer`), not `keyW` columns, and `sl c` quotient slices, where
  `sl` is a parameter (the uniform `S` of the model, or the per-circuit slice counts of the
  per-circuit model).

The definitions mirror those of `Proofs/CryptixProofs/CertiFRI/Exec/Zk/HidingAlgOfAccs.lean` and
`Proofs/CryptixProofs/CertiFRI/Exec/Zk/HidingAlgOfWidthsPer.lean`. Nothing is proved here.
-/

namespace Cryptix.CertiFRI.P3.ZkShapeOracle

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.ZkConcreteChecks

section Model

variable (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)

/-- The width of the `c`-th active circuit: its main and lookup columns. -/
def wPer (c : Nat) : Nat :=
  (circAt sys active c).mainWidth + (circAt sys active c).stage2Width

/-- The published sums of the honest content: the `n - 1` masked sums and the public last. -/
def accsPer : Nat := (nAct active - 1) + 1

/-- The fixed columns of the `c`-th active circuit, opened at `ζ` and `g ζ`: its fixed width
when it has a fixed trace. -/
def fixPer (c : Nat) : Nat :=
  let ci := (activeIndices active).getD c 0
  if (sys.preprocessedIndices.getD ci none).isSome then
    (sys.circuits.getD ci default).preprocessedWidth
  else 0

/-- **The reduced opening of layer `h`** with per-circuit widths `wPer` and slice counts `sl`:
columns at `ζ` and at `g ζ`; with `fix`, also the fixed columns of the layer's circuits (the
public fixed-trace DEEP term). -/
def layerColsPer (sl : Nat → Nat) (fix : Bool) (WR h : Nat) : Nat × Nat :=
  let n := nAct active
  let R := (layers active ld).length - 1
  let cs := (List.range n).filter fun c => layOf active ld c == h
  let fw (c : Nat) : Nat := if fix then fixPer sys active c else 0
  ((cs.map fun c => wPer sys active c + fw c + 3 * sl c).sum +
      (if h = R then (n - 1) * 3 else 0) + (if h = 0 then WR else 0),
    (cs.map fun c => wPer sys active c + fw c).sum)

/-- The model's roll-ins with per-circuit widths. -/
def modelRollInsPer (sl : Nat → Nat) (fix : Bool) (WR : Nat) : List (Nat × Nat × Nat) :=
  let ar := sched sys active ld
  let R := (layers active ld).length - 1
  (List.range (ar.length + 1)).map fun r =>
    if r ≤ R then (keyLvl sys active ld r, layerColsPer sys active ld sl fix WR r)
    else (cumLogArity ar r, (0, 0))

/-- **The model's record with `n` published sums and per-circuit widths.** -/
def modelRecPerOf (sl : Nat → Nat) (fix : Bool) (S WR D : Nat) (cs : Array (Array Goldilocks))
    (idx : Array Nat) : ShapeRec :=
  let r := modelRecOf sys active ld S WR D cs idx
  { r with
    accs := accsPer active
    absorb := r.absorb.set 1 (1 + accsPer active)
    rollIns := modelRollInsPer sys active ld sl fix WR }

/-- The record for key and proof bytes, with the slice counts `sl` read off the key's circuits
(`sl c = zkSlices` of the `c`-th active circuit) when `perSlices`, else the uniform `S`. -/
def modelRecPer (vk claims proof : ByteArray) (perSlices fix : Bool) (S WR D : Nat)
    (idx : Array Nat) : Option ShapeRec := do
  let k ← decodeZkKey vk
  let sys ← k.toSystem
  let cs ← decodeClaims claims
  let p ← decodeZkSingle proof
  let sl : Nat → Nat := fun c =>
    if perSlices then (circAt sys p.active c).zkSlices else S
  pure (modelRecPerOf sys p.active p.logDegrees sl fix S WR D cs idx)

end Model

end Cryptix.CertiFRI.P3.ZkShapeOracle

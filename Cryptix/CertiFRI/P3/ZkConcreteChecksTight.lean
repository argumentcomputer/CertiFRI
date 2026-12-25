import Cryptix.CertiFRI.P3.ZkConcreteChecks

/-!
# Runnable key conditions with the constraint-by-constraint degree bound and per-circuit slices

`keyOkBTight sys active logDegrees S P fuel nF` is `keyOkB` with two changes: the number of
quotient slices `S c` is per active circuit, and the degree bound of the numerators is
`numBoundB`, the bound `numBoundDeg` of
`Proofs/CryptixProofs/CertiFRI/Exec/Zk/HidingAlgOfHonestDegTight.lean` on the executable degree bounds
of the nodes (`Admissible.sweepDeg`, the same definition as the model's `sweepDeg`).

For a circuit of trace height `N`, with columns of degree `dcol = 2 N - 1`, selectors of degree
`dsel = N - 1` and masks of degree `dm = 2 N_m - 1`:

* a zero has the degree bound of its node, at most `rootDegB`;
* a lookup group of at most `G = min (max groupSize 1) lookups` messages has degree at most
  `G · argDegB + max (max dcol (dsel + dm)) multDegB`.

The numerator of circuit `c` fits `S c` slices when `numBoundB < (S c + 1) · N`.
`keyOkTightBytes` runs the check with `S c` the circuit's own `zkSlices`, the number of slices the
verifier opens. Nothing is proved here.
-/

namespace Cryptix.CertiFRI.P3.ZkConcreteChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

section Bound

variable {F : Type}

/-- The largest degree bound of a zero of the circuit. -/
def rootDegB (dcol dsel : Nat) (c : Circuit F) : Nat :=
  (c.graph.zeros.toList.map fun z =>
    (Admissible.sweepDeg dcol dsel c.graph.nodes).getD z 0).foldl max 0

/-- The largest degree bound of an argument node of a lookup. -/
def argDegB (dcol dsel : Nat) (c : Circuit F) : Nat :=
  (c.graph.lookups.toList.map fun l =>
    (l.args.toList.map fun a =>
      (Admissible.sweepDeg dcol dsel c.graph.nodes).getD a 0).foldl max 0).foldl max 0

/-- The largest degree bound of a multiplicity node of a lookup. -/
def multDegB (dcol dsel : Nat) (c : Circuit F) : Nat :=
  (c.graph.lookups.toList.map fun l =>
    (Admissible.sweepDeg dcol dsel c.graph.nodes).getD l.multiplicity 0).foldl max 0

/-- The degree bound of a numerator, constraint by constraint. -/
def numBoundB (dcol dsel dm : Nat) (c : Circuit F) : Nat :=
  max (rootDegB dcol dsel c)
    (min (max c.lookupGroupSize 1) c.graph.lookups.size * argDegB dcol dsel c +
      max (max dcol (dsel + dm)) (multDegB dcol dsel c))

end Bound

variable (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)

/-- The conditions on circuit `c`, of log height `k`, with `S c` quotient slices. -/
def circBTight (S : Nat → Nat) (c : Nat) : Bool :=
  let ci := circAt sys active c
  let k := ld.getD c 0
  let km := (layers active ld).getD ((layers active ld).length - 1) 0
  Admissible.circuitZerosPlainOk ci && Admissible.circuitLookupsPlainOk ci &&
    decide (lookupGroups ci.graph.lookups.size ci.lookupGroupSize * 3 ≤ ci.stage2Width) &&
    decide (1 ≤ S c) &&
    decide (numBoundB (2 * 2 ^ k - 1) (2 ^ k - 1) (2 * 2 ^ km - 1) ci < (S c + 1) * 2 ^ k)

/-- **The runnable key conditions**, with per-circuit slices and the tight degree bound. -/
def keyOkBTight (S : Nat → Nat) (P fuel nF : Nat) : Bool :=
  shapeB active ld &&
    (levelsB sys active ld &&
    (decide (0 < (layers active ld).length - 1) &&
    (decide (P + 1 = nAct active) &&
    (decide (logMax sys active ld ≤ 32) &&
    (decide ((sched sys active ld).sum ≤ logMax sys active ld) &&
    ((sched sys active ld).all (fun a => decide (0 < a)) &&
    (decide (1 ≤ (sched sys active ld).length) &&
    (decide ((sched sys active ld).length ≤ nF) &&
    (!((logDegs sys active ld).getD 0 []).isEmpty &&
    (!((logDegs sys active ld).getD 1 []).isEmpty &&
    (!((logDegs sys active ld).getD 2 []).isEmpty &&
    (decide (fuel < Goldilocks.order) &&
    (List.range (nAct active)).all (circBTight sys active ld S)))))))))))))

/-- The `zkSlices` of each active circuit. -/
def zkSlicesAt (c : Nat) : Nat := (circAt sys active c).zkSlices

/-- `keyOkBTight` on a hiding key and a single proof, if both decode, with `S c` given from the
system, the bitmap and the circuit. -/
def keyOkTightBytesWith (vk proof : ByteArray)
    (S : System Goldilocks Digest → Array Bool → Nat → Nat) (P fuel nF : Nat) : Bool :=
  match decodeZkKey vk, decodeZkSingle proof with
  | some k, some p =>
    match k.toSystem with
    | some sys => keyOkBTight sys p.active p.logDegrees (S sys p.active) P fuel nF
    | none => false
  | _, _ => false

/-- `keyOkBTight` with every circuit at its own `zkSlices`. -/
def keyOkTightBytes (vk proof : ByteArray) (P fuel nF : Nat) : Bool :=
  keyOkTightBytesWith vk proof zkSlicesAt P fuel nF

end Cryptix.CertiFRI.P3.ZkConcreteChecks

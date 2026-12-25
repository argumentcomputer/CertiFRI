import Cryptix.CertiFRI.P3.ZkSizeChecksPer

namespace Cryptix.CertiFRI.P3.ZkSizeChecks

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.ZkConcreteChecks

/-- Public dimensions for the compact whole-proof privacy bound. The fixed-tree height
budget must separately cover the generated matrices. -/
def compactLossShapeB (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)
    (slices : Nat → Nat) (wr nF hfix : Nat) : Bool :=
  decide (sys.fri.commitPowBits = 0 ∧ logMax sys active ld ≤ 31 ∧ sys.fri.numQueries ≤ 62 ∧
    (sched sys active ld).length ≤ 19 ∧ tsPer sys active ld slices wr ≤ 64 ∧
    c1Per sys active ld slices wr ≤ 64 ∧ kOpenPer sys active ld slices wr ≤ 64 ∧
    nF ≤ 19 ∧ hfix ≤ 31)

theorem compactLossShapeB_iff (sys : System Goldilocks Digest) (active : Array Bool)
    (ld : Array Nat) (slices : Nat → Nat) (wr nF hfix : Nat) :
    compactLossShapeB sys active ld slices wr nF hfix = true ↔
      sys.fri.commitPowBits = 0 ∧ logMax sys active ld ≤ 31 ∧ sys.fri.numQueries ≤ 62 ∧
    (sched sys active ld).length ≤ 19 ∧ tsPer sys active ld slices wr ≤ 64 ∧
    c1Per sys active ld slices wr ≤ 64 ∧ kOpenPer sys active ld slices wr ≤ 64 ∧
    nF ≤ 19 ∧ hfix ≤ 31 := decide_eq_true_iff

/-- Inspect the dimensions of a decoded hiding single proof with its key's quotient slices. -/
def compactLossShapeBytes (vk proof : ByteArray) (nF hfix : Nat) : Bool :=
  match Wire.decodeZkKey vk, Wire.decodeZkSingle proof with
  | some k, some p =>
    match k.toSystem with
    | some sys =>
      compactLossShapeB sys p.active p.logDegrees (zkSlicesAt sys p.active) k.randomizerWidth nF hfix
    | none => false
  | _, _ => false

end Cryptix.CertiFRI.P3.ZkSizeChecks

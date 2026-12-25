import Cryptix.CertiFRI.P3.ZkShapeOraclePerRows
import Cryptix.CertiFRI.P3.ZkConcreteChecksTight

/-!
# Runnable size conditions of the per-circuit zero-knowledge model

The zero-knowledge theorem of the per-circuit model reads the sizes of the opened values of zeros
of the layout's columns (`zeroRef`) only through the claim shape of their claims at the reference
run, and the fixed tree only through its largest log height. The claim shape depends only on the
sizes of the opened values, which `zeroSizesPer` lists: it is `shapePer`, the claim shape of
`modelClaimsPer`.

* `shapePer`: the claim shape of the per-circuit zeros, with `sl c` slices per circuit and `WR`
  randomizer columns;
* `mwPer`, `moPer`: the widest matrix and the most opening groups at one height of that shape;
  `c1Per`, `kOpenPer`, `tsPer`: the column and opening challenges and the tensor size;
* `sizeB`: `4 ≤ WR ≤ mwPer`, at least two column challenges, and a claimed value;
* `oRB`: the randomizer group `oR` is an opening group of some height;
* `fixedHB`: the fixed tree fits the first domain;
* `sizeBytes`: `sizeB` on key and proof bytes, with every circuit at its own `zkSlices` and the
  key's randomizer width.

Nothing is proved here; the soundness is in
`Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofZkSizeChecksPer.lean`.
-/

namespace Cryptix.CertiFRI.P3.ZkSizeChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.ZkConcreteChecks Cryptix.CertiFRI.P3.ZkShapeOracle

variable (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)

/-- The claim shape of the per-circuit zeros at the slice counts `sl`. -/
def shapePer (sl : Nat → Nat) (WR : Nat) : ClaimShape :=
  claimShape (modelClaimsPer sys active ld sl WR)

/-- The width of the widest matrix of `shapePer`. -/
def mwPer (sl : Nat → Nat) (WR : Nat) : Nat := maxWidth (shapePer sys active ld sl WR)

/-- The largest number of opening groups at one height of `shapePer`. -/
def moPer (sl : Nat → Nat) (WR : Nat) : Nat :=
  maxOpeningsPerHeight sys.fri.logBlowup (shapePer sys active ld sl WR)

/-- The number of column challenges. -/
def c1Per (sl : Nat → Nat) (WR : Nat) : Nat := tensorNumChallenges (mwPer sys active ld sl WR)

/-- The number of opening challenges. -/
def kOpenPer (sl : Nat → Nat) (WR : Nat) : Nat := tensorNumChallenges (moPer sys active ld sl WR)

/-- The size of the tensor schedule. -/
def tsPer (sl : Nat → Nat) (WR : Nat) : Nat :=
  c1Per sys active ld sl WR + kOpenPer sys active ld sl WR

/-- **The size conditions**: at least four randomizer columns, within the widest matrix, at
least two column challenges, and a claimed value. -/
def sizeB (sl : Nat → Nat) (WR : Nat) : Bool :=
  decide (4 ≤ WR) && decide (WR ≤ mwPer sys active ld sl WR) &&
    decide (2 ≤ c1Per sys active ld sl WR) &&
    !(claimValues (modelClaimsPer sys active ld sl WR)).isEmpty

/-- The randomizer group `oR` is below the number of opening groups of some height. -/
def oRB (sl : Nat → Nat) (WR oR : Nat) : Bool := decide (oR < moPer sys active ld sl WR)

/-- **The fixed tree fits the first domain**: its matrices of dimensions `ds`. -/
def fixedHB (ds : List Dimensions) : Bool :=
  decide (Merkle.maxLogHeight ds ≤ logMax sys active ld)

/-- `sizeB` on a hiding key and a single proof, if both decode, with every circuit at its own
`zkSlices` and the key's randomizer width. -/
def sizeBytes (vk proof : ByteArray) : Bool :=
  match decodeZkKey vk, decodeZkSingle proof with
  | some k, some p =>
    match k.toSystem with
    | some sys => sizeB sys p.active p.logDegrees (zkSlicesAt sys p.active) k.randomizerWidth
    | none => false
  | _, _ => false

end Cryptix.CertiFRI.P3.ZkSizeChecks

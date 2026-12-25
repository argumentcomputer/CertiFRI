import Cryptix.CertiFRI.P3.KeygenZk
import Cryptix.CertiFRI.P3.WireZk
import Cryptix.CertiFRI.Stark.VerifierZk

/-!
# Runnable checks of two conditions of zero-knowledge freshness

* `dimsFitB H L hs`: every height group `h` of `hs` has `h < H` and at most `L` rows, so a salted
  tree with these height groups reads every leaf salt inside a table of `H` heights and `L` rows.
* `fixedSaltsDistinctB hs`: the public salts `KeygenZk.preprocessedSalt h j` of the fixed tree, over
  the leaves `j < 2 ^ h` of the height groups `hs` (`fixedSalts`), are pairwise distinct: read as
  numbers (`saltKey`) and sorted, they strictly increase (`strictAsc`).
* `fixedHeights vk T`: the height groups of the salted tree of the fixed traces `T` of the hiding
  key `vk`, as key generation builds it; `freshChecks vk T H L`: both checks on them.

The soundness of the checks is in `Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofFresh.lean`. Nothing is
proved here.
-/

namespace Cryptix.CertiFRI.P3.ZkFreshChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.FixedKeygen

/-- The check that every height group `h` of `hs` has `h < H` and `2 ^ h ≤ L`. -/
def dimsFitB (H L : Nat) (hs : List Nat) : Bool :=
  hs.all fun h => decide (h < H) && decide (2 ^ h ≤ L)

/-- The leaf positions `(h, j)`, `j < 2 ^ h`, of the height groups `hs`. -/
def saltPositions (hs : List Nat) : List (Nat × Nat) :=
  hs.flatMap fun h => (List.range (2 ^ h)).map fun j => (h, j)

/-- The public salts of the fixed tree at the leaves of the height groups `hs`. -/
def fixedSalts (hs : List Nat) : List DomainSep.Salt :=
  (saltPositions hs).map fun p => KeygenZk.preprocessedSalt p.1 p.2

/-- A salt read as a number: its bytes in base `256`, least significant first. -/
def saltKey (s : DomainSep.Salt) : Nat :=
  s.bytes.toList.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- A list strictly increasing. -/
def strictAsc : List Nat → Bool
  | a :: b :: t => decide (a < b) && strictAsc (b :: t)
  | _ => true

/-- The check that the public salts of the fixed tree are pairwise distinct: read as numbers and
sorted, they strictly increase. -/
def fixedSaltsDistinctB (hs : List Nat) : Bool :=
  strictAsc (((fixedSalts hs).map saltKey).mergeSort (fun a b => decide (a ≤ b)))

/-- The height groups of the salted tree of the fixed traces `T` of the hiding key `vk`, if it
decodes. -/
def fixedHeights (vk : ByteArray) (T : FixedTrace Goldilocks) : Option (List Nat) :=
  match decodeZkKey vk with
  | none => none
  | some k =>
    match k.toSystem with
    | none => none
    | some sys => some (saltGroups (FixedKeygen.dims (KeygenZk.fixedMatsZk sys T)))

/-- Both checks on a key: the fixed tree has a height group, its public salts are pairwise
distinct, and its height groups fit a salt table of `H` heights and `L` rows. -/
def freshChecks (vk : ByteArray) (T : FixedTrace Goldilocks) (H L : Nat) : Bool :=
  match fixedHeights vk T with
  | none => false
  | some hs => !hs.isEmpty && fixedSaltsDistinctB hs && dimsFitB H L hs

end Cryptix.CertiFRI.P3.ZkFreshChecks

import CertiFriP3.KeygenZk
import CertiFriP3.WireZk
import CertiFri.Stark.VerifierZk

/-!
# Runnable checks of two conditions of zero-knowledge freshness

* `dimsFitB H L hs`: every height group `h` of `hs` has `h < H` and at most `L` rows, so a salted
  tree with these height groups reads every leaf salt inside a table of `H` heights and `L` rows.
* `fixedSaltsDistinctB hs`: the public salts `KeygenZk.preprocessedSalt h j` of the fixed tree, over
  the leaves `j < 2 ^ h` of the height groups `hs` (`fixedSalts`), are pairwise distinct: read as
  numbers (`saltKey`) and sorted, they strictly increase (`strictAsc`).
* `fixedHeights vk T`: the height groups of the salted tree of the fixed traces `T` of the hiding
  key `vk`, as key generation builds it; `freshChecks vk T H L`: both checks on them.

The soundness of the checks is in `Proofs/CertiFriProofs/Exec/Zk/WholeProofFresh.lean`. Nothing is
proved here.
-/

namespace CertiFri.P3.ZkFreshChecks

open CertiFri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.FixedKeygen

/-- The check that every height group `h` of `hs` has `h < H` and `2 ^ h ≤ L`. -/
def dimsFitB (H L : Nat) (hs : List Nat) : Bool :=
  hs.all fun h => decide (h < H) && decide (2 ^ h ≤ L)

/-- The leaf positions `(h, j)`, `j < 2 ^ h`, of the height groups `hs`. -/
def saltPositions (hs : List Nat) : List (Nat × Nat) :=
  hs.flatMap fun h => (List.range (2 ^ h)).map fun j => (h, j)

/-- The public salts of the fixed tree at the leaves of the height groups `hs`. -/
def fixedSalts (hs : List Nat) : List DomainSep.Salt16 :=
  (saltPositions hs).map fun p => KeygenZk.preprocessedSalt p.1 p.2

/-- A salt read as a number. -/
def saltKey (s : DomainSep.Salt16) : Nat :=
  s.w0.toNat + 2 ^ 32 * (s.w1.toNat + 2 ^ 32 * (s.w2.toNat + 2 ^ 32 * s.w3.toNat))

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

end CertiFri.P3.ZkFreshChecks

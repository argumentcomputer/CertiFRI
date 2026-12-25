import CryptixProofs.CertiFRI.P3.FixedKeygenEq
import CryptixProofs.CertiFRI.P3.VerifyBytesZkKeyed

/-!
# The executable commitment of a hiding key to its fixed traces is the modelled one

The soundness theorems for hiding keys generated from fixed traces (`P3/VerifyBytesZkKeyed.lean`,
`P3/VerifyBytesZkSingleKeyed.lean`) commit to the fixed traces `T` by
`Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T)`: the salted tree of the
base-field preimages of the field-level low-degree extensions at twice the height of the traces,
with the public salts of `v6-zk`, which is noncomputable. This file proves that the executable root
`KeygenZk.fixedRootZkWith` (`Cryptix/CertiFRI/P3/KeygenZk.lean`, the extensions of
`FixedKeygen.fixedMatrix` at blowup `2 ^ (lb + 1)`) is that root, for every oracle.

## Main results

* `toMatrix_fixedMatrixZk`: an executable matrix of the salted tree is the field-level matrix,
  read in the base field and injected into the salted entries.
* `map_toMatrix_fixedTreeZk`: the executable salted tree is `fixedTreeZkB`.
* `fixedRootZkWith_eq` (**main result**): `KeygenZk.fixedRootZkWith G sys T =
  Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T)` for every `G`; hence
  `fixedRootZkAgrees`: the residual `VerifyBytesZkKeyed.FixedRootZkAgrees sys T` holds for every
  system and fixed traces.
* `run_keygenRootZk`, `keyedExperimentZk_root_eq_fixedRootZk`: key generation against keyed BLAKE3
  returns `KeygenZk.fixedRootZk sys T`, and in the keyed experiment the generated root is
  `KeygenZk.fixedRootZk sys T` whenever the final log agrees with keyed BLAKE3.

Nothing is assumed of the fixed traces, the system or the oracle.
-/

namespace Cryptix.CertiFRI.P3.KeygenZkEq

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Merkle Polynomial
open GoldilocksExt3 ByteOracle ByteLink Encoding ByteLinkPinnedFixed Oracle OracleComp
  FixedKeygenEq VerifyBytesZkKeyed

/-! ## The matrices -/

/-- The field-level matrix of a hiding key is the field-level matrix of a plain key at twice the
blowup. -/
theorem fixedMatrixZk_eq_fixedMatrix {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] (M : StarkModel F EF K) (lb : ℕ) (T : FixedTrace F)
    (ci width : ℕ) :
    fixedMatrixZk M lb T ci width = fixedMatrix M (lb + 1) T ci width := by
  have h : fixedLog T ci + 1 + lb = fixedLog T ci + (lb + 1) := by omega
  unfold fixedMatrixZk fixedMatrix
  rw [h]

/-- The base-field value of a field-level value of the base field. -/
theorem baseOf_toModel (x : Goldilocks) : baseOf starkModel (starkModel.base.toModel x) = x :=
  starkModel_base_injective
    (@Function.invFun_eq Goldilocks Fp3Model ⟨0⟩ starkModel.base.toModel
      (starkModel.base.toModel x) ⟨x, rfl⟩)

/-- **An executable matrix of the salted tree is the field-level matrix**, read in the base field
and injected into the salted entries. -/
theorem toMatrix_fixedMatrixZk (lb : ℕ) (T : FixedTrace Goldilocks) (ci width : ℕ) :
    toMatrix (KeygenZk.fixedMatrixZk lb T ci width) =
      matrixMap Sum.inl (matrixMap (baseOf starkModel) (fixedMatrixZk starkModel lb T ci width)) := by
  have hE := matrixMap_toMatrix_fixedMatrix starkModel (lb + 1) T ci width
  rw [← fixedMatrixZk_eq_fixedMatrix] at hE
  have hh : (FixedKeygen.fixedMatrix (lb + 1) T ci width).logHeight =
      fixedLog T ci + 1 + lb := congrArg Merkle.Matrix.logHeight hE
  have hw : (FixedKeygen.fixedMatrix (lb + 1) T ci width).width = width :=
    congrArg Merkle.Matrix.width hE
  rw [← hE, matrixMap_matrixMap fun _ x _ => baseOf_toModel x]
  unfold toMatrix matrixMap KeygenZk.fixedMatrixZk
  dsimp only
  rw [hh, hw]
  rfl

/-- **The executable real matrices of the salted tree are the base-field ones**, injected into the
salted entries. -/
theorem map_toMatrix_fixedMatsZk {D : Type} (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) :
    (KeygenZk.fixedMatsZk sys T).map toMatrix =
      (fixedMatsZkF starkModel sys T).map (matrixMap Sum.inl) := by
  rw [fixedMatsZkF, List.map_map, KeygenZk.fixedMatsZk, fixedMatsZk, List.map_filterMap,
    List.map_filterMap]
  refine List.filterMap_congr rfl fun ci _ => ?_
  by_cases h : (sys.preprocessedIndices.getD ci none).isNone = true
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true h), Option.map_none]
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact congrArg some (toMatrix_fixedMatrixZk _ T ci _)

/-- The dimensions of the executable real matrices are those of the base-field ones. -/
theorem dims_fixedMatsZk {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks) :
    FixedKeygen.dims (KeygenZk.fixedMatsZk sys T) =
      (dimsOf (fixedMatsZkF starkModel sys T)).toList := by
  have hd : (dimsOf ((KeygenZk.fixedMatsZk sys T).map toMatrix)).toList =
      FixedKeygen.dims (KeygenZk.fixedMatsZk sys T) := by
    rw [toList_dimsOf, List.map_map]
    rfl
  rw [← hd, map_toMatrix_fixedMatsZk, dimsOf_map_matrixMap]

/-- **The executable salted tree of the fixed traces is `fixedTreeZkB`.** -/
theorem map_toMatrix_fixedTreeZk (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    (KeygenZk.fixedTreeZk sys T).map toMatrix = fixedTreeZkB sys T := by
  unfold KeygenZk.fixedTreeZk fixedTreeZkB fixedTreeZkS
  rw [List.map_append, map_toMatrix_fixedMatsZk, dims_fixedMatsZk]
  congr 1
  unfold KeygenZk.saltMatsZk saltMatsS
  rw [List.map_map]
  rfl

/-! ## The root -/

/-- **The executable root of the salted tree of the fixed traces is the root of `fixedTreeZkB`**,
under the byte-level hasher of every oracle `G`. -/
theorem fixedRootZkWith_eq (G : DomainSep.KeyedInput → Digest) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) :
    KeygenZk.fixedRootZkWith G sys T =
      Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T) := by
  rw [KeygenZk.fixedRootZkWith, ← map_toMatrix_fixedTreeZk, root_map_toMatrix]

/-- **The residual of the executable hiding key generation holds**: for every system and fixed
traces, `KeygenZk.fixedRootZkWith G sys T` is the root of `fixedTreeZkB sys T` under the
byte-level hasher of every oracle `G`. -/
theorem fixedRootZkAgrees (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    FixedRootZkAgrees sys T :=
  fun G => fixedRootZkWith_eq G sys T

/-- **Under keyed BLAKE3, the commitment of the hiding soundness theorems is
`KeygenZk.fixedRootZk`.** -/
theorem fixedRootZk_eq (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    KeygenZk.fixedRootZk sys T =
      Merkle.root (zkBaseHasherOf .v6ZkBatch keyedBlake3) (fixedTreeZkB sys T) :=
  fixedRootZkWith_eq keyedBlake3 sys T

/-- Key generation against keyed BLAKE3 returns `KeygenZk.fixedRootZk`. -/
theorem run_keygenRootZk (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    (keygenRootZk sys T).run keyedBlake3 = KeygenZk.fixedRootZk sys T := by
  rw [keygenRootZk, run_merkleRootComp, funHasher_byteIfaceZ, fixedRootZk_eq]

/-- **In the keyed experiment, the generated root is `KeygenZk.fixedRootZk sys T`** whenever the
final log agrees with keyed BLAKE3: the key the adversary is given is
`KeygenZk.zkKeyWith k₀ (KeygenZk.fixedRootZk sys T)`. -/
theorem keyedExperimentZk_root_eq_fixedRootZk {A Att : Type} (k₀ : Wire.ZkKey)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    {verifyM : Att → OracleComp ByteAns Bool} {adv : ByteArray → OracleComp ByteAns A}
    {attempt : Digest × A → Att} {out : (Digest × A) × Bool} {l : Log ByteAns}
    (h : Outcome (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv) attempt) [] out l)
    (hG : ∀ x y, l.dlookup x = some y → keyedBlake3 x = y) :
    out.1.1 = KeygenZk.fixedRootZk sys T := by
  rw [fixedRootZk_eq]
  exact (root_of_keyedExperimentZk k₀ sys T h keyedBlake3 hG).symm

end Cryptix.CertiFRI.P3.KeygenZkEq

import CryptixProofs.CertiAkita.V7WireSpace
import CryptixProofs.CertiAkita.V7PhysicalBatch

/-!
# The physical v7 verifier with oracle calls labeled by BLAKE2b inputs

Both commitment backends and the stateful batch challenger use the
same function. Specializing to actual BLAKE2b recovers the original
verifier on every attempt. This is an execution identity, without a
random-oracle assumption.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Oracle
open Cryptix.Merkle.Blake2b8Way Cryptix.CertiWHIR.Hop3Air

def trees (H : Table) : MerkleHasher Fp5Model Digest64 where
  hashRows xs := merklePart H (.rows xs)
  compress a b := merklePart H (.node a b)

theorem actual_trees : trees concrete = Merkle.hasher := by
  unfold trees
  rw [merkle_eq]
  rfl

theorem row_base (H : Table) (xs : Array Goldilocks) :
    (inputHasher starkModel.toFieldModel (trees H)).hashRows xs =
      toP3Digest (H (Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleLeaf.initState,baseRowBytes xs)) := by
  change toP3Digest (H (Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleLeaf.initState,Merkle.rowBytes (xs.map Merkle.base))) = _
  rw [Merkle.row_base]

theorem row_ext (H : Table) (xs : Array GoldilocksExt5) :
    (friHasher starkModel.toFieldModel (trees H)).hashRows xs =
      toP3Digest (H (Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleLeaf.initState,ext5RowBytes xs)) := by
  change toP3Digest (H (Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleLeaf.initState,Merkle.rowBytes
    ((xs.flatMap (ExtensionOps.toBasis (F := Goldilocks))).map Merkle.base))) = _
  rw [Merkle.row_fri]

theorem node (H : Table) (l r : Digest64) :
    (trees H).compress l r =
      toP3Digest (H (Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleCompress.initState,l.toBytes ++ r.toBytes)) := rfl

variable (sys : System5) (vk : Digest64) (pb : Sponge.Attempt)

def execute (H : Table) :=
  verifyBatchPinned true
    (prunedMmcs (inputHasher starkModel.toFieldModel (trees H)))
    (prunedMmcs (friHasher starkModel.toFieldModel (trees H)))
    (Physical.challenger (transcriptPart H)) (Physical.start (transcriptPart H) sys vk) sys pb

attribute [local irreducible] verifyBatchPinned Physical.start Physical.challenger

theorem execute_concrete :
    execute sys vk pb concrete =
    verifyBatchPinned true v7InputMmcs v7FriMmcs v7BatchChallenger
      (V7Duplex.start sys vk) sys pb := by
  rw [execute,actual_trees,transcript_eq,← Merkle.agrees.input,← Merkle.agrees.fri]
  exact Physical.verify_eq v7InputMmcs v7FriMmcs sys vk pb

end Cryptix.CertiAkita.V7.WireHash

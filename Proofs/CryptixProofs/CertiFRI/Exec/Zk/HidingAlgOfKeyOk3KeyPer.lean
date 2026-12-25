import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfKeyOk3Key
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfRollIns3Per
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMainPer

/-!
# The key-level facts with fixed traces for the key's circuit, per-circuit widths

`keyOk3_of` of `HidingAlgOfKeyOk3Key.lean` for the model `HCircuitPer`: the facts read the
layers, the generators and the fixed batch, none of which depends on the widths or the slice
counts.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof

variable {P : ℕ} (pk : ProvingKey)

/-- **The key-level facts with fixed traces for the key's circuit**, the opened fixed traces
`keyPre2` and the fixed polynomials of the fixed traces `T`: from the layer heights, a fixed
commitment, slots at the ranks, and the key's fixed matrices `ms` passing `fixLayB`. -/
theorem keyOk3_of {w S : Fin (nOf pk) → ℕ} (D : NumDataPer (nOf pk) w)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (ms : List (FixedKeygen.RowsMatrix Goldilocks)) (hsh : (keyShape pk.pub).Ok)
    (hfix : pk.pub.sys.preprocessedCommit.isSome = true)
    (hs : ZkFixedChecks.slotsB pk.pub.sys = true)
    (hB : ZkFixedChecks.fixLayB pk.pub.sys pk.pub.active pk.pub.logDegrees T ms = true)
    (hms : pk.fixed = ms.map FixedKeygenEq.toMatrix) :
    KeyOk3 (circK (S := S) (P := P) pk D) pk (keyPre2 pk (fvT pk T) (fviT T))
      (fpOf pk (fvT pk T) (fviT T)) where
  fixed := hfix
  act := rfl
  gen cc := by
    show _ = twoAdicGen ((keyShape pk.pub).logN ((keyShape pk.pub).lay cc))
    rw [keyShape_logN_lay]
    rfl
  gne h := (goldilocks_twoAdicGenerator_isPrimitiveRoot _ (hsh h).2).ne_zero (by positivity)
  fixClaims := fixClaims_keyPre2 pk _ _ hsh hs
  fixLay := fixLay_of_fixLayB pk T ms hB hms

end Cryptix.CertiFRI.Zk.WholeProofPer

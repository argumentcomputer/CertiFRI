import CryptixProofs.CertiFRI.Exec.Zk.HidingRootSetup
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfKeyOk3KeyPer

/-! # Fixed openings of a generated hiding key -/

namespace Cryptix.CertiFRI.Zk.RootSetup

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Zk.WholeProof Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.P3.GoldilocksExt3 (starkModel)
open Cryptix.CertiFRI.P3.FixedKeygenEq (starkModel_base_injective)

/-- The executable fixed LDE matrices for a hiding key. Each trace domain is doubled before
applying the FRI blowup. The salt columns are separate from these opened data columns. -/
def fixedOpeningMats {D : Type} (sys : System Goldilocks D) (T : FixedKeygen.FixedTrace Goldilocks) :
    List (FixedKeygen.RowsMatrix Goldilocks) :=
  FixedKeygen.fixedMats {sys with fri := {sys.fri with logBlowup := sys.fri.logBlowup + 1}} T

theorem fixedMatsZkF_eq_fixedOpeningMats {D : Type} (sys : System Goldilocks D)
    (T : FixedKeygen.FixedTrace Goldilocks) :
    fixedMatsZkF starkModel sys T = (fixedOpeningMats sys T).map FixedKeygenEq.toMatrix := by
  unfold fixedOpeningMats
  rw [← FixedKeygenEq.fixedMatsF_eq starkModel starkModel_base_injective]
  simp only [fixedMatsZkF, fixedMatsF, fixedMatsZk, fixedMats, KeygenZkEq.fixedMatrixZk_eq_fixedMatrix]

variable (pub : SinglePublic) (T : FixedKeygen.FixedTrace Goldilocks) (d : Digest)

theorem generatedKey_fixedOpeningMats :
    (generatedKey pub T d).fixed = (fixedOpeningMats pub.sys T).map FixedKeygenEq.toMatrix :=
  fixedMatsZkF_eq_fixedOpeningMats pub.sys T

/-- The fixed-layout check depends on the presence of the fixed commitment and all matrix rows.
Its result is independent of the setup-sampled digest installed in that commitment. -/
theorem fixLayB_withFixedCommit (d' : Digest) :
    ZkFixedChecks.fixLayB (pub.sys.withFixedCommit d) pub.active pub.logDegrees T
        (fixedOpeningMats pub.sys T) =
      ZkFixedChecks.fixLayB (pub.sys.withFixedCommit d') pub.active pub.logDegrees T
        (fixedOpeningMats pub.sys T) := rfl

/-- Every row of an actual matrix of the generated key evaluates the fixed polynomials
assigned to that slot. The height in the conclusion is the committed matrix's own height. -/
theorem generatedKey_fixedRows
    (hB : ZkFixedChecks.fixLayB (pub.sys.withFixedCommit default) pub.active pub.logDegrees T
      (fixedOpeningMats pub.sys T) = true) (j : ℕ) (m : Merkle.Matrix Goldilocks)
    (hm : (generatedKey pub T d).fixed[j]? = some m) :
    let pk := generatedKey pub T d
    m.logHeight = hgtOf pk.pub 3 j ∧ ∀ r < 2 ^ m.logHeight,
      m.row r = ldeRow (pubLogMaxHeight pk.pub) m.logHeight (fpOf pk (fvT pk T) (fviT T) j) r := by
  let pk := generatedKey pub T d
  change pk.fixed[j]? = some m at hm
  change m.logHeight = hgtOf pk.pub 3 j ∧ _
  obtain ⟨wd, rows, hfix, hrows⟩ :=
    fixLay_of_fixLayB pk T _ ((fixLayB_withFixedCommit pub T d default).trans hB)
      (generatedKey_fixedOpeningMats pub T d)
  rw [hfix] at hm
  have hj : j < ((pubLogDegrees pk.pub).getD 3 []).length := by
    simpa [layBatch] using (List.getElem?_eq_some_iff.mp hm).1
  simp only [layBatch, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hm
  subst m
  exact ⟨rfl, hrows j hj⟩

/-- For the per-circuit prover, the fixed claims and the committed rows both evaluate the
same polynomials, with each matrix assigned to its checked preprocessing slot. -/
theorem generatedKey_keyOk3 {P : ℕ} {w S : Fin (nOf (generatedKey pub T d)) → ℕ}
    (D : NumDataPer (nOf (generatedKey pub T d)) w)
    (hsh : ZkConcreteChecks.shapeB pub.active pub.logDegrees = true)
    (hs : ZkFixedChecks.slotsB pub.sys = true)
    (hB : ZkFixedChecks.fixLayB (pub.sys.withFixedCommit default) pub.active pub.logDegrees T
      (fixedOpeningMats pub.sys T) = true) :
    let pk := generatedKey pub T d
    WholeProofPer.KeyOk3 (WholeProofPer.circK (S := S) (P := P) pk D) pk
      (keyPre2 pk (fvT pk T) (fviT T)) (fpOf pk (fvT pk T) (fviT T)) :=
  WholeProofPer.keyOk3_of (P := P) (generatedKey pub T d) D T _
    (keyShape_ok (pub := (generatedKey pub T d).pub) hsh) rfl hs
    ((fixLayB_withFixedCommit pub T d default).trans hB)
    (generatedKey_fixedOpeningMats pub T d)

end Cryptix.CertiFRI.Zk.RootSetup

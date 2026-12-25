import CryptixProofs.CertiFRI.Exec.Zk.HidingRootSetup
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkLocalPerN

/-!
# Hiding single-proof privacy for a key generated in the shared oracle

Both participants use the key installed by setup, its fixed LDE matrices and its
node table. The public fixed values, including those of inactive circuits, come
from the same traces. The relation and per-circuit algebraic engines are those
of `privacyAfter_hidingSingle_concreteN`.

The result covers the public activation bitmap and heights, a supplied layout,
widths, final degree and claims projection, uniform algebraic and salt tapes,
finite grinding fuel, and the bincode proof.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.HidingHeightsPer hiding accs assemble colCore cols colView coreAcc coreCols coreHyb
  coreHyb_uniform coreMask corePre corePre_coreHyb coreSlices coreSlices_coreHyb FriRest HChal
  HCore HGood HHonest HRand HShapeOk HView hyb1 hyb1_eq_hyb2 hyb2 hyb2_eq_assemble lift1
  lift1_agree lift1_spec lift2 lift2_agree lift2_spec maskAcc_uniform maskCore mask_eval_uniform
  masks maskView mem_MPts_c mem_MPts_lm mem_ptSetL_gx mem_ptSetL_x MPts natDegree_realW_lt
  natDegree_simW_lt natDegree_witW_lt Opn pow_ne_one_of_mem_ptSetL Pre ptSetL ptView quot
  quot_mul_den Rand real_eq_hyb1 realPre realView realW roll_agree rollDeg rollPts simFri simW
  slices sliceView tailCore top_residue tvCol_uniform UVec witW xAcc xCols xMasks XRand xSlices zg
open Cryptix.CertiFRI.Zk.HidingHeightsPerMask hiding assembleM coreAccM coreColsM coreHybM coreHyb_uniformM
  coreMaskAt coreMaskM corePre_coreHybM corePreM coreSlices_coreHybM coreSlicesM HCoreM HGoodM
  hyb1_eq_hyb2M hyb2_eq_assembleM lift1_agreeM lift2_agreeM maskAcc_uniformM maskCoreM
  mask_eval_uniformM mem_MPtsP_c mem_MPtsP_lm MPtsP MPtsP_subset numAtM_coreMaskAt
  pow_ne_one_of_mem_ptSetLM ReadsOnly real_eq_hyb1M roll_agreeM top_residueM tvCol_uniformM
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingHeightsPerMask
open Cryptix.CertiFRI.P3.ZkConcreteChecks Cryptix.CertiFRI.P3.ZkSizeChecks
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial
open RootSetup (generatedKey)
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed (fixedTreeZkB)

namespace Generated

/-- Replacing the fixed-tree digest preserves every opening shape and opened value. -/
private theorem root_shape (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array ℕ)
    (Sn : ℕ → ℕ) (WR : ℕ) (d d' : Digest) :
    shapePer (sys.withFixedCommit d) active ld Sn WR =
      shapePer (sys.withFixedCommit d') active ld Sn WR := by
  rfl

private theorem root_values (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array ℕ)
    (Sn : ℕ → ℕ) (WR : ℕ) (d d' : Digest) :
    claimValues (ZkShapeOracle.modelClaimsPer (sys.withFixedCommit d) active ld Sn WR) =
      claimValues (ZkShapeOracle.modelClaimsPer (sys.withFixedCommit d') active ld Sn WR) := by
  rfl

private theorem root_mo (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array ℕ)
    (Sn : ℕ → ℕ) (WR : ℕ) (d d' : Digest) :
    moPer (sys.withFixedCommit d) active ld Sn WR = moPer (sys.withFixedCommit d') active ld Sn WR := by
  unfold moPer
  exact congrArg (maxOpeningsPerHeight sys.fri.logBlowup) (root_shape sys active ld Sn WR d d')

private theorem root_mw (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array ℕ)
    (Sn : ℕ → ℕ) (WR : ℕ) (d d' : Digest) :
    mwPer (sys.withFixedCommit d) active ld Sn WR = mwPer (sys.withFixedCommit d') active ld Sn WR :=
  congrArg maxWidth (root_shape sys active ld Sn WR d d')

variable (pub : SinglePublic) (T : FixedKeygen.FixedTrace Goldilocks)

variable (Sn : ℕ → ℕ) {P : ℕ}
  (Num₀ : NumFam (nOf (generatedKey pub T default)) (keyWPer (generatedKey pub T default)) P)
  (L : DecodeZkPer.Layout (nOf (generatedKey pub T default)) (keyWPer (generatedKey pub T default)) (fun c => Sn c.val) P (rOf (generatedKey pub T default)))
  (W : AlgWidths) (Dfin : ℕ)
  (claimsOf : WitBG (nOf (generatedKey pub T default)) (keyWPer (generatedKey pub T default)) P → ByteZk.Claims)
  (fuel nF : ℕ)

/-- Honest rows and claims for the key selected by the setup root. -/
noncomputable abbrev relation (d : Digest) : KStmt → WitBG (nOf (generatedKey pub T d)) (keyWPer (generatedKey pub T d)) P → Prop :=
  let pk := generatedKey pub T d
  let D := keyDataPer pk (fvT pk T)
  concreteRel (S := fun c => Sn c.val) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn)
    (mo := moK pk Sn) (nR := nRK pk) (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)

/-- The memoized prover publishes one accumulator per active circuit, and opens
the fixed columns committed by the key generation. -/
noncomputable abbrev prover (d : Digest) :=
  let pk := generatedKey pub T d
  let fv := fvT pk T
  let fvi := fviT T
  let D := keyDataPer pk fv
  let C := circK (S := fun c => Sn c.val) (P := P) pk D
  let pre := keyPre2 pk fv fvi
  let fx := fixDeep (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk D.cl pre (fpOf pk fv fvi)
  wholeProve C pk fuel
    (algHonest3N (WR := wrK pk) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn) (mo := moK pk Sn)
      (nR := nRK pk) pk C (numAtOf D) D.cl pre L W (recSc pk.pub (rOf pk)) Dfin fx claimsOf)
    nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)

/-- The simulator uses the same generated key, fixed columns and stream bound. -/
noncomputable abbrev simulator (d : Digest) :=
  let pk := generatedKey pub T d
  let fv := fvT pk T
  let fvi := fviT T
  let D := keyDataPer pk fv
  let C := circK (S := fun c => Sn c.val) (P := P) pk D
  let pre := keyPre2 pk fv fvi
  let fx := fixDeep (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk D.cl pre (fpOf pk fv fvi)
  wholeProofSim C (numOfRec (numAtOf D)) MaskFloor.rdAdj pk fuel
    (algDummyN pk (nOf pk) (fun c => Sn c.val) P (wrK pk) D.cl pre W Dfin) (toCRec pk)
    (decOf (WR := wrK pk) C (numAtOf D) L)
    (viewMap3 (R := rOf pk) pk (recSc pk.pub (rOf pk))
      (pqK (kOpen := kOpenK pk Sn) (mw := mwK pk Sn) (mo := moK pk Sn) (nR := nRK pk) pk.pub) fx)
    (algLay2N pk C (numAtOf D) D.cl pre L W Dfin) nF
    (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) (hidingStreamBudget pk Sn fuel)

/-- The numeric loss is fixed by the shape, including the real fixed-tree height budget. -/
noncomputable abbrev loss (hfix Q1 Q2 : ℕ) (d : Digest) : ℝ :=
  let pk := generatedKey pub T d
  zkLossD (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
    (tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk))
    (c1Per pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk))
    (kOpenK pk Sn) fuel pk.pub.sys.fri.commitPowBits nF (hidingStreamBudget pk Sn fuel)
    hfix Q1 Q2 (lookupLoss (keyDataPer pk (fvT pk T)))

private theorem privacyAt (d : Digest) (hL : L.lvl = keyLvl (generatedKey pub T d).pub)
    (hkey : keyOkBTight (generatedKey pub T d).pub.sys (generatedKey pub T d).pub.active (generatedKey pub T d).pub.logDegrees Sn P fuel nF = true)
    (hlr : layersAtRoundsB (generatedKey pub T d).pub = true)
    (hsk : streamKeyB (generatedKey pub T d).pub.sys (generatedKey pub T d).pub.active (generatedKey pub T d).pub.logDegrees = true)
    (hsz : sizeB (generatedKey pub T d).pub.sys (generatedKey pub T d).pub.active (generatedKey pub T d).pub.logDegrees Sn (wrK (generatedKey pub T d)) = true)
    (hoR : oRB (generatedKey pub T d).pub.sys (generatedKey pub T d).pub.active (generatedKey pub T d).pub.logDegrees Sn (wrK (generatedKey pub T d)) L.oR = true)
    (hfx : fixedHB (generatedKey pub T d).pub.sys (generatedKey pub T d).pub.active (generatedKey pub T d).pub.logDegrees (dimsOf (generatedKey pub T d).fixed).toList = true)
    {hfix Q1 Q2 : ℕ} :
    PrivateAfter (relation pub T Sn Num₀ claimsOf d) (prover pub T Sn L W Dfin claimsOf fuel nF d)
      (simulator pub T Sn L W Dfin fuel nF d) (treeQ hfix + Q1) Q2 (loss pub T Sn fuel nF hfix Q1 Q2 d) :=
  privacyAfter_hidingSingle_concreteN (hfix := hfix) (Q1 := Q1) (Q2 := Q2)
    (generatedKey pub T d) (fvT (generatedKey pub T d) T) (fviT T)
    Sn Num₀ L hL W Dfin claimsOf fuel nF hkey hlr hsk hsz hoR hfx

open Classical in
/-- Privacy for the actual setup-selected key in the classical byte random oracle.
The checks are on the template's shape and fixed traces. Both games run one setup
and the first adversary in the same oracle. The simulator programs only after
that prefix. -/
theorem privacy (hL : L.lvl = keyLvl (generatedKey pub T default).pub)
    (hkey : keyOkBTight (generatedKey pub T default).pub.sys (generatedKey pub T default).pub.active (generatedKey pub T default).pub.logDegrees Sn P fuel nF = true)
    (hlr : layersAtRoundsB (generatedKey pub T default).pub = true)
    (hsk : streamKeyB (generatedKey pub T default).pub.sys (generatedKey pub T default).pub.active (generatedKey pub T default).pub.logDegrees = true)
    (hsz : sizeB (generatedKey pub T default).pub.sys (generatedKey pub T default).pub.active (generatedKey pub T default).pub.logDegrees Sn (wrK (generatedKey pub T default)) = true)
    (hoR : oRB (generatedKey pub T default).pub.sys (generatedKey pub T default).pub.active (generatedKey pub T default).pub.logDegrees Sn (wrK (generatedKey pub T default)) L.oR = true)
    (hfx : fixedHB (generatedKey pub T default).pub.sys (generatedKey pub T default).pub.active (generatedKey pub T default).pub.logDegrees (dimsOf (generatedKey pub T default).fixed).toList = true)
    {hfix Q1 Q2 : ℕ} (hh : Merkle.maxLogHeight (dimsOf (fixedTreeZkB pub.sys T)).toList ≤ hfix)
    {St : Type} (A1 : ByteArray → OracleComp ByteAns (Claims × WitBG (nOf (generatedKey pub T default)) (keyWPer (generatedKey pub T default)) P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ vk, (A1 vk).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |setupRealGame (relation pub T Sn Num₀ claimsOf) (RootSetup.setupPhase pub T (fun _ => A1)) A2
        (prover pub T Sn L W Dfin claimsOf fuel nF) -
      setupSimGame (relation pub T Sn Num₀ claimsOf) (RootSetup.setupPhase pub T (fun _ => A1)) A2
        (simulator pub T Sn L W Dfin fuel nF)| ≤ loss pub T Sn fuel nF hfix Q1 Q2 default := by
  apply RootSetup.setupPrivacy pub T (relation pub T Sn Num₀ claimsOf)
    (prover pub T Sn L W Dfin claimsOf fuel nF) (simulator pub T Sn L W Dfin fuel nF)
    (fun _ => A1) A2 hh (fun _ => hA1) hA2
  intro d
  suffices hloss : loss pub T Sn fuel nF hfix Q1 Q2 d = loss pub T Sn fuel nF hfix Q1 Q2 default by
    rw [← hloss]
    apply privacyAt pub T Sn Num₀ L W Dfin claimsOf fuel nF d hL hkey hlr hsk
    · change sizeB (pub.sys.withFixedCommit d) pub.active pub.logDegrees Sn pub.key.randomizerWidth = true
      change sizeB (pub.sys.withFixedCommit default) pub.active pub.logDegrees Sn pub.key.randomizerWidth = true at hsz
      simp only [sizeB, c1Per, root_mw _ _ _ _ _ d default, root_values _ _ _ _ _ d default]
      exact hsz
    · change decide (L.oR < moPer (pub.sys.withFixedCommit d) pub.active pub.logDegrees Sn pub.key.randomizerWidth) = true
      rw [root_mo _ _ _ _ _ d default]
      exact hoR
    · exact hfx
  simp only [loss, hidingStreamBudget, tsPer, kOpenK, kOpenPer, c1Per, wrK, RootSetup.generatedKey,
    root_mw _ _ _ _ _ d default, root_mo _ _ _ _ _ d default]
  rfl

end Generated
end Cryptix.CertiFRI.Zk.WholeProofPer

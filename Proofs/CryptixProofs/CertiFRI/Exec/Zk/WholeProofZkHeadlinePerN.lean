import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkLocalPerN

/-!
# Per-circuit hiding privacy after fixed-tree setup

The fixed-parameter games are corollaries of the corresponding bounds after any
shared oracle prefix of the permitted length.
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


variable {P WR kOpen mw mo nR : ℕ}

open Classical in
/-- Privacy of the single-proof encoding for the honest, dummy and layout engines,
with the tightened stream budget and fixed-trace DEEP contribution. -/
theorem nizk_hidingSingle_concreteLN (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (fp : ℕ → List GoldilocksField[X])
    (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (fuel nF B : ℕ) {keyBudget : ℕ}
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF keyBudget)
    (hmemo : memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits
      (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre) ≤ B)
    (hprover : proverQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits
      (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre) ≤ B)
    (hlr : layersAtRoundsB pk.pub = true)
    (oR : Fin (2 ^ kOpen))
    (hgood : HGoodStreamTN (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W
      Dfin Pq fuel nF B oR)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {hfix Q1 Q2 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG (nOf pk) w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)) (keyedA1 ms A1) A2
        (wholeProve (circK (S := S) (P := P) pk D) pk fuel
          (algHonest3N (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk
            (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W (recSc pk.pub (rOf pk))
            Dfin (fixDeep (S := S) (P := P) (WR := WR) pk D.cl pre fp) claimsOf)
          nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)) -
      simGame (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)) (keyedA1 ms A1) A2
        (wholeProofSim (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) MaskFloor.rdAdj pk
          fuel (algDummyN pk (nOf pk) S P WR D.cl pre W Dfin) (toCRec pk)
          (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L)
          (viewMap3 (R := rOf pk) pk (recSc pk.pub (rOf pk)) Pq
            (fixDeep (S := S) (P := P) (WR := WR) pk D.cl pre fp))
          (algLay2N pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin) nF
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) B)|
      ≤ zkLossD (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre)
          (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) kOpen fuel pk.pub.sys.fri.commitPowBits nF B hfix Q1 Q2
          (lookupLoss D) := by
  exact (privacyAfter_hidingSingle_concreteLN (Q1 := Q1) (Q2 := Q2) (hfix := hfix)
    pk D Num₀ pre fp L W Dfin Pq claimsOf fuel nF B hok hmemo hprover hlr oR hgood
    ).games (keyedA1 ms A1) A2 (qb_keyedA1 ms A1 hh hA1) hA2

open Classical in
/-- The concrete fixed-parameter game under the executable key and layout checks. -/
theorem nizk_hidingSingle_concreteN (pk : ProvingKey)
    (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (fvi : ℕ → ℕ → ℕ → GoldilocksField)
    (Sn : ℕ → ℕ) {P : ℕ}
    (Num₀ : NumFam (nOf pk) (keyWPer pk) P)
    (L : DecodeZkPer.Layout (nOf pk) (keyWPer pk) (fun c => Sn c.val) P (rOf pk))
    (hL : L.lvl = keyLvl pk.pub) (W : AlgWidths) (Dfin : ℕ)
    (claimsOf : WitBG (nOf pk) (keyWPer pk) P → ByteZk.Claims) (fuel nF : ℕ)
    (hkey : keyOkBTight pk.pub.sys pk.pub.active pk.pub.logDegrees Sn P fuel nF = true)
    (hlr : layersAtRoundsB pk.pub = true)
    (hsk : streamKeyB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hsz : sizeB pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk) = true)
    (hoR : oRB pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk) L.oR = true)
    (hfx : fixedHB pk.pub.sys pk.pub.active pk.pub.logDegrees (dimsOf pk.fixed).toList = true)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {hfix Q1 Q2 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG (nOf pk) (keyWPer pk) P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (concreteRel (S := fun c => Sn c.val) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn)
          (mo := moK pk Sn) (nR := nRK pk) (keyShape pk.pub) Num₀ (keyDataPer pk fv) claimsOf pk
          (lookupLoss (keyDataPer pk fv))) (keyedA1 ms A1) A2
        (wholeProve (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv)) pk fuel
          (algHonest3N (WR := wrK pk) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn) (mo := moK pk Sn)
            (nR := nRK pk) pk (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
            (numAtOf (keyDataPer pk fv)) (keyDataPer pk fv).cl (keyPre2 pk fv fvi) L W
            (recSc pk.pub (rOf pk)) Dfin
            (fixDeep (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
              (keyPre2 pk fv fvi) (fpOf pk fv fvi)) claimsOf)
          nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)) -
      simGame (concreteRel (S := fun c => Sn c.val) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn)
          (mo := moK pk Sn) (nR := nRK pk) (keyShape pk.pub) Num₀ (keyDataPer pk fv) claimsOf pk
          (lookupLoss (keyDataPer pk fv))) (keyedA1 ms A1) A2
        (wholeProofSim (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
          (numOfRec (numAtOf (keyDataPer pk fv))) MaskFloor.rdAdj pk fuel
          (algDummyN pk (nOf pk) (fun c => Sn c.val) P (wrK pk) (keyDataPer pk fv).cl
            (keyPre2 pk fv fvi) W Dfin) (toCRec pk)
          (decOf (WR := wrK pk) (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
            (numAtOf (keyDataPer pk fv)) L)
          (viewMap3 (R := rOf pk) pk (recSc pk.pub (rOf pk))
            (pqK (kOpen := kOpenK pk Sn) (mw := mwK pk Sn) (mo := moK pk Sn) (nR := nRK pk)
              pk.pub)
            (fixDeep (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
              (keyPre2 pk fv fvi) (fpOf pk fv fvi)))
          (algLay2N pk (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
            (numAtOf (keyDataPer pk fv)) (keyDataPer pk fv).cl (keyPre2 pk fv fvi) L W Dfin) nF
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) (hidingStreamBudget pk Sn fuel))|
      ≤ zkLossD (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk))
          (c1Per pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk))
          (kOpenK pk Sn) fuel pk.pub.sys.fri.commitPowBits nF (hidingStreamBudget pk Sn fuel) hfix Q1 Q2 (lookupLoss (keyDataPer pk fv)) := by
  exact (privacyAfter_hidingSingle_concreteN (Q1 := Q1) (Q2 := Q2) (hfix := hfix)
    pk fv fvi Sn Num₀ L hL W Dfin claimsOf fuel nF hkey hlr hsk hsz hoR hfx
    ).games (keyedA1 ms A1) A2 (qb_keyedA1 ms A1 hh hA1) hA2

end Cryptix.CertiFRI.Zk.WholeProofPer

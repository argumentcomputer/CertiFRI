import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMainPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMainD
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkSubPerD

/-!
# Zero knowledge of the hiding single proof at the concrete maps, per-circuit, tightened loss

`nizk_hidingSingle_concrete` of the per-circuit model through `nizk_hidingSingle_subD`, at the
loss `zkLossD`: the layout freshness at `epsLayD` and the query counts `memoQD`, `proverQD`. The
conditions `KeyOkPer` are taken at any `B'` (their fields `memoB`, `proverB` are not used); the
stream length `B` covers `memoQD` and `proverQD` (`hBm`, `hBp`).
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
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

variable {P WR kOpen mw mo nR : ℕ}

open Classical in
/-- **Zero knowledge of the hiding single proof at the concrete maps of the key**: under
`KeyOkPer` and `HGoodStream`, against an adversary whose phases make at most `Q1` and `Q2` queries,
the real game of the memoized prover on the shifted honest engine and the simulated game of the
per-mask simulator, for the relation `concreteRel`, differ by at most `zkLossD`. -/
theorem nizk_hidingSingle_concreteD (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (fuel nF B B' : ℕ)
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B')
    (hBm : memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits
      (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre) ≤ B)
    (hBp : proverQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits
      (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre) ≤ B)
    (oR : Fin (2 ^ kOpen))
    (hgood : HGoodStream (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin
      Pq fuel nF B oR)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {hfix Q1 Q2 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG (nOf pk) w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)) (keyedA1 ms A1) A2
        (wholeProve (circK (S := S) (P := P) pk D) pk fuel
          (algHonest2 (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk
            (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W (recSc pk.pub (rOf pk))
            Dfin claimsOf)
          nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)) -
      simGame (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)) (keyedA1 ms A1) A2
        (wholeProofSim (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) MaskFloor.rdAdj pk
          fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) (toCRec pk)
          (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L) (viewK pk Pq)
          (algLay2 pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin) nF
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) B)|
      ≤ zkLossD (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre)
          (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) kOpen fuel
          pk.pub.sys.fri.commitPowBits nF B hfix Q1 Q2
          (lookupLoss D) := by
  have hS := hok.slices
  have hsh := keyShape_ok hok.shape
  have hLv : LevelsOk pk.pub (circK (S := S) (P := P) pk D) L :=
    levelsOk_of_check pk.pub (keyShape pk.pub) _ L hok.levels
  have hsub : ∀ s wt, concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D) s wt →
      wholeRel (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) claimsOf pk
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk) (lookupLoss D) s wt :=
    fun _ _ h => h.1
  have hsw : 2 ≤ c1Of (S := S) (P := P) (WR := WR) pk D.cl pre ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) D.cl pre))).toList ≠ [] := hok.width
  unfold zkLossD
  exact nizk_hidingSingle_subD (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D))
    (hShapeOk_circuit (keyShape pk.pub) hsh hS _) hok.layers MaskFloor.rdAdj
    (fun x => readsOnly_numOf (keyShape pk.pub) D.circ D.k D.cl D.fixed x.beta x.gamma x.alpha
      x.acc0)
    claimsOf (by unfold lookupLoss; positivity) pk _ fuel _ _ (toCRec pk) _ hsub
    (recRs2 pk.pub) (recCw pk.pub) (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
    (erRec2 pk.pub Pq) (algLay2 pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin)
    ms oR (toAlgK pk) (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ)
    (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ + extQ)
    (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ + extQ +
      (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre + kOpen) * extQ +
      treeQ (pubLogMaxHeight pk.pub))
    (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) (treeQ (pubLogMaxHeight pk.pub))
    (fun wt r => dimsLe_honest2 pk _ (numAtOf D) D.cl pre L W _ Dfin claimsOf hok.preFixed
      hok.fixedH wt r)
    (dimsLe_dummy pk D.cl pre W Dfin hok.preFixed hok.fixedH)
    (fun cls c v => dimsLe_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed hok.fixedH cls c v)
    hBm hBp hok.fuelLt (Nat.succ_pos _) (Nat.two_pow_pos _) hok.roundsF
    (fun wt r => memoShape_honest2 pk _ (numAtOf D) D.cl pre L W _ Dfin claimsOf hok.preFixed
      hok.deg0 hok.deg1 hok.deg2 hok.fixedH hsw wt r)
    (memoShape_dummy pk D.cl pre W Dfin hok.preFixed hok.deg0 hok.deg1 hok.deg2 hok.fixedH hsw)
    (fun cls c v => memoShape_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed hok.deg0
      hok.deg1 hok.deg2 hok.fixedH hsw cls c v)
    hgood (recT_ne_zero pk.pub 0) (fun _ _ => rfl)
    (hM_dummy pk D.cl pre W Dfin) le_rfl le_rfl
    (hshD_dummy pk D.cl pre W Dfin hok.preFixed ⟨hsw.1, le_rfl, hok.kOpenEq, hsw.2⟩)
    (hround_dummy pk D.cl pre W Dfin hok.rounds)
    (hQc_dummy pk D.cl pre W Dfin)
    (fun st wt h => by
      rw [← h.1.1]
      exact layReproduces2 pk _ (numAtOf D) D.cl pre L hLv W _ Dfin Pq claimsOf wt
        h.2.mainFixed)
    (fun wt r cls c v => claimShapeEq_honest_lay2 pk _ (numAtOf D) D.cl pre L W _ Dfin claimsOf
      hok.preFixed wt r cls c v)
    (fun cls c v => claimShapeEq_dummy_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed
      cls c v)
    (fun wt r cls c v => obsEmptyEq_honest_lay2 pk _ (numAtOf D) D.cl pre L W _ Dfin claimsOf
      hok.preFixed wt r cls c v)
    (fun cls c v => obsEmptyEq_dummy_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed
      cls c v)
    (fun st wt h r c => genOk_honest_lay2 pk _ (numAtOf D) D.cl pre L W _ Dfin claimsOf
      hok.roundsF hok.fixedH wt r st.1 c _ c _)
    (fun st wt h r c => by
      rw [← h.1.1]
      exact roundRowsAgree_honest_lay2 pk _ (numAtOf D) D.cl pre L W _ Dfin Pq claimsOf wt c r)
    hh A1 A2 hA1 hA2

end Cryptix.CertiFRI.Zk.WholeProofPer

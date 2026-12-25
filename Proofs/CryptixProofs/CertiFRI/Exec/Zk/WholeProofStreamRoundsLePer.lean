import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamRoundsLe
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMainPer

/-!
# The concrete theorem with truncated rounds and the layers at rounds, per-circuit widths

`nizk_hidingSingle_concreteT` and `nizk_hidingSingle_concreteL` of `WholeProofStreamKeyT.lean`
and `WholeProofStreamRoundsLe.lean` for the per-circuit model: circuit `c` of the key's circuit
`circK pk D` has its own `w c` columns and `S c` quotient slices, and opens only its own columns.

`HGoodStreamT` is the good-record condition at the stream run at the truncated rounds
`recRsT pk.pub (rOf pk)`. The view map of the truncated rounds with the reader `erRecT` is the
key's view map `viewK` (`friV_recRsT`, for `rOf pk ≤ |pubSchedule|`), so `nizk_hidingSingle_sub`
applies at the truncated rounds; the layers at rounds (`layersAtRoundsB`) give the round count
(`rOf_le_of_layersAtRounds`). The loss is `zkLoss`, the same closed formula as for the uniform
model, at the tensor size and widths of the per-circuit zeros of the layout.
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

/-- **The good-record condition at the stream run, at the truncated rounds** `recRsT`. -/
def HGoodStreamT (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ} (D : NumDataPer (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk))
    (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (fuel nF B : ℕ) (oR : Fin (2 ^ kOpen)) : Prop :=
  ∀ (cl : ByteZk.Claims)
    (σ : SaltRnd nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub))
    (ω : Fin B → Digest),
    ¬ (DecodeZk.AlgBad oR (toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          pk cl (streamChal pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) cl σ
            ω))) ∨
      DecodeZk.BetaBad (toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          pk cl (streamChal pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) cl σ
            ω)))) →
    FriGoodAt (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) MaskFloor.rdAdj
      (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L) (recRsT pk.pub (rOf pk))
      (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
      (toCRec pk cl (streamChal pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) cl
        σ ω))

open Classical in
/-- **Zero knowledge of the hiding single proof at the concrete maps of the key, with the
folding rounds truncated at the last roll-in**: `nizk_hidingSingle_concrete` with `HGoodStreamT`
in place of `HGoodStream`, for a schedule of at least `rOf pk` rounds. -/
theorem nizk_hidingSingle_concreteT (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (fuel nF B : ℕ)
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (hle : rOf pk ≤ (pubSchedule pk.pub).length)
    (oR : Fin (2 ^ kOpen))
    (hgood : HGoodStreamT (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin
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
      ≤ zkLoss (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre)
          (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) kOpen fuel nF B hfix Q1 Q2
          (lookupLoss D) := by
  have hV := friV_recRsT (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
    (q := pk.pub.sys.fri.numQueries) pk.pub (rOf pk) Pq (recSc pk.pub (rOf pk)) hle
  rw [show viewK pk Pq = friV (recRsT pk.pub (rOf pk)) (recCw pk.pub) (recQ pk.pub) Pq
      (fun _ => recSc pk.pub (rOf pk)) (erRecT pk.pub (rOf pk) Pq) from hV.symm]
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
  unfold zkLoss
  exact nizk_hidingSingle_sub (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D))
    (hShapeOk_circuit (keyShape pk.pub) hsh hS _) hok.layers MaskFloor.rdAdj
    (fun x => readsOnly_numOf (keyShape pk.pub) D.circ D.k D.cl D.fixed x.beta x.gamma x.alpha
      x.acc0)
    claimsOf (by unfold lookupLoss; positivity) pk _ fuel _ _ (toCRec pk) _ hsub
    (recRsT pk.pub (rOf pk)) (recCw pk.pub) (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
    (erRecT pk.pub (rOf pk) Pq)
    (algLay2 pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin)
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
    hok.memoB hok.proverB hok.fuelLt (Nat.succ_pos _) (Nat.two_pow_pos _) hok.roundsF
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
      rw [hV, ← h.1.1]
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
      rw [hV, ← h.1.1]
      exact roundRowsAgree_honest_lay2 pk _ (numAtOf D) D.cl pre L W _ Dfin Pq claimsOf wt c r)
    hh A1 A2 hA1 hA2

open Classical in
/-- **Zero knowledge of the hiding single proof at the concrete maps of the key, with the layers
at rounds**: `nizk_hidingSingle_concreteT` with `layersAtRoundsB` in place of the round count. -/
theorem nizk_hidingSingle_concreteL (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (fuel nF B : ℕ)
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (hlr : layersAtRoundsB pk.pub = true)
    (oR : Fin (2 ^ kOpen))
    (hgood : HGoodStreamT (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin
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
      ≤ zkLoss (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre)
          (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) kOpen fuel nF B hfix Q1 Q2
          (lookupLoss D) :=
  nizk_hidingSingle_concreteT pk D Num₀ pre L W Dfin Pq claimsOf fuel nF B hok
    (rOf_le_of_layersAtRounds pk hlr hok.rounds hok.arities) oR hgood ms hh A1 A2 hA1 hA2

end Cryptix.CertiFRI.Zk.WholeProofPer

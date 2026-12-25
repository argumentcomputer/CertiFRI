import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamPqPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamRoundsLePer

/-!
# The concrete theorem from the key, without the good-record condition, per-circuit widths

`StreamKeyOkT` and `hGoodStreamT_of_keyOk` of `WholeProofStreamKeyT.lean` for the per-circuit
model: the good-record condition at the truncated rounds `HGoodStreamT` follows from `KeyOkPer`
and `StreamKeyOkT`, by `friGoodAt_runChalOfT` at the oracle of the stream run's log.

`streamKeyOkT_of_checks` gives `StreamKeyOkT` at the point sets `pqK` of the roll-ins, the
randomizer group `oR = L.oR` and the first log arity `a = a_0`, from

* the runnable check `streamKeyB` on the key (queries, floor, roll-in degrees);
* the layers at rounds (`layersAtRoundsB`) and a layout at the levels of the key's layers
  (`L.lvl = keyLvl pk.pub`), so that layer `h` sits on the level `e_h` of round `h`;
* the record bounds `4 ≤ W_R ≤ mw`, `L.oR < mo`, `0 < nR`;
* the randomizer group and columns within the claims of the zeros of the layout (`claimW`,
  `claimO`), conditions on the sizes of the zeros of the layout like `kOpenEq` and `width` of
  `KeyOkPer`.

`nizk_hidingSingle_concreteK` is `nizk_hidingSingle_concreteL` with these in place of the
good-record condition, at the simulator of the view map `viewK pk (pqK pk.pub)`.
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

/-- **What the good-record condition at the truncated rounds needs beyond `KeyOkPer`.** -/
structure StreamKeyOkT (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ} (D : NumDataPer (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk))
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (oR : Fin (2 ^ kOpen)) (a : ℕ) : Prop where
  /-- The randomizer group of the algebraic sample is that of the layout. -/
  oR_eq : oR.val = L.oR
  /-- At least four randomizer columns. -/
  wr : 4 ≤ WR
  /-- The randomizer group and columns lie within the bounds of the record. -/
  recW : WR ≤ mw
  recO : L.oR < mo
  /-- The record holds the first folding challenge. -/
  recR : 0 < nR
  /-- The randomizer group and columns lie within the claims. -/
  claimW : WR ≤ maxWidth (shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre)
  claimO : L.oR < maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
    (shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre)
  /-- The floor at every layer. -/
  floor : ∀ h, pk.pub.sys.fri.numQueries * 2 ^ max a 1 + 2 * 3 ≤ 2 ^ (keyShape pk.pub).logN h
  /-- At least two queries. -/
  queries : 2 ≤ pk.pub.sys.fri.numQueries
  /-- The first log arity is at most `max a 1`. -/
  arity0 : (pubSchedule pk.pub).getD 0 1 ≤ max a 1
  /-- The randomizer layer is on the first level. -/
  lvl0 : L.lvl 0 = 0
  /-- The conditions of `FriShapeOk` on `Pq` at the records of runs. -/
  qp : ∀ cl c j i, j < i → i ≤ rOf pk → ∀ y ∈ recQ pk.pub
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c) j,
    y ^ mrSeg (recRs2 pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c))
      j i ∈ Pq (toCRec pk cl c) i
  pq1 : ∀ cl c, (Pq (toCRec pk cl c) 1).card ≤ pk.pub.sys.fri.numQueries
  pqBase : ∀ cl c, ∀ y ∈ Pq (toCRec pk cl c) 1, y ∈ (algebraMap GoldilocksField Fp3Model).range
  pt : ∀ cl c (k : Fin (rOf pk)), ∀ y ∈ Pq (toCRec pk cl c) ((k : ℕ) + 1),
    recSc pk.pub (rOf pk) k * y ∈ rollPts (decOf (WR := WR) (circK (S := S) (P := P) pk D)
      (numAtOf D) L (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c)) k
  nW : ∀ cl c (k : Fin (rOf pk)), (rollDeg (circK (S := S) (P := P) pk D) k - 1) *
    mrSeg (recRs2 pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c)) 0
      ((k : ℕ) + 1) < 2 * (circK (S := S) (P := P) pk D).N 0 - 1

/-- **The good-record condition at the truncated rounds** from `KeyOkPer` and
`StreamKeyOkT`. -/
theorem hGoodStreamT_of_keyOk (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk))
    (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (fuel nF B : ℕ) (oR : Fin (2 ^ kOpen)) {a : ℕ}
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (hs : StreamKeyOkT (S := S) (P := P) (WR := WR) pk D pre L Pq oR a) :
    HGoodStreamT (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin Pq fuel
      nF B oR := by
  intro cl σ ω hb
  have hsh := keyShape_ok hok.shape
  have h0 : 0 < (pubSchedule pk.pub).length := hok.rounds
  have ha0 : 1 ≤ (pubSchedule pk.pub).getD 0 1 := by
    rw [List.getD_eq_getElem _ _ h0]
    exact hok.arities _ (List.getElem_mem h0)
  have hcs : ∀ x z, claimShape (clOf pk (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) x z) =
      shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre := fun x z =>
    claimShape_clOf_dummy pk D.cl pre W Dfin hok.preFixed x z
  have hmwD : ∀ x z, WR ≤ mwOf pk (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) x z :=
    fun x z => by unfold mwOf; rw [hcs]; exact hs.claimW
  have hmoD : ∀ x z, L.oR < moOf pk (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) x z :=
    fun x z => by unfold moOf; rw [hcs]; exact hs.claimO
  have hkD : ∀ x z,
      tensorNumChallenges (moOf pk (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) x z) =
        kOpen :=
    fun x z => by unfold moOf; rw [hcs]; exact hok.kOpenEq
  have hN : ∀ h, (circK (S := S) (P := P) pk D).N h = 2 ^ (keyShape pk.pub).logN h :=
    fun _ => rfl
  have hDen : ∀ i, (circK (S := S) (P := P) pk D).Den i =
      X ^ (circK (S := S) (P := P) pk D).N ((circK (S := S) (P := P) pk D).lay i) - 1 :=
    fun i => by simp only [circK, HShape.circuitPer, map_one]
  have htoAlg : ∀ cl c, toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      pk cl c) = scaleβ (recT pk.pub 0) (algSampleRC kOpen c) := fun _ _ => rfl
  have hG := friGoodAt_runChalOfT pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin)
    (circK (S := S) (P := P) pk D) (numAtOf D) L Pq oR (toAlgK pk) htoAlg hs.oR_eq
    hs.wr hs.recW hs.recO hs.recR hmwD hmoD hkD (keyShape pk.pub).logN hN (fun h => (hsh h).2)
    hok.logMax hDen hs.floor hs.queries h0 hok.layers ha0 hs.arity0 hs.lvl0 hs.qp hs.pq1
    hs.pqBase hs.pt hs.nW
  exact hG _ (saltsOf σ) cl hb

/-- **Layer `h` sits on the level `e_h` of round `h`**, for a layout at the levels of the key's
layers, when the layers sit at the rounds. -/
theorem lvl_eq_cum (pk : ProvingKey) (hB : layersAtRoundsB pk.pub = true)
    (h : Fin ((pubLayers pk.pub).length - 1 + 1)) (hne : 1 ≤ (pubLayers pk.pub).length) :
    keyLvl pk.pub h = cumLogArity (pubSchedule pk.pub) h.val := by
  have := List.all_eq_true.mp hB h.val (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at this
  exact this

/-- **`StreamKeyOkT` from the runnable checks**, at the point sets `pqK`, the randomizer group
`oR = L.oR` and the first log arity. -/
theorem streamKeyOkT_of_checks (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk))
    (fuel nF B : ℕ)
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (hlr : layersAtRoundsB pk.pub = true) (hL : L.lvl = keyLvl pk.pub)
    (hsk : ZkConcreteChecks.streamKeyB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hWR : 4 ≤ WR) (hmw : WR ≤ mw) (hmo : L.oR < mo) (hnR : 0 < nR)
    (hcW : WR ≤ maxWidth (shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre))
    (hcO : L.oR < maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre))
    (hoR : L.oR < 2 ^ kOpen) :
    StreamKeyOkT (S := S) (P := P) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L
      (pqK pk.pub) ⟨L.oR, hoR⟩ ((pubSchedule pk.pub).getD 0 1) := by
  obtain ⟨hq, hfl, hrd⟩ := streamKeyB_parts pk.pub hsk
  have hRl : rOf pk ≤ (pubSchedule pk.pub).length :=
    rOf_le_of_layersAtRounds pk hlr hok.rounds hok.arities
  have hne : 1 ≤ (pubLayers pk.pub).length := by
    have := hok.layers
    unfold rOf at this
    omega
  have hlv : ∀ h, L.lvl h = cumLogArity (pubSchedule pk.pub) h.val := fun h => by
    rw [hL]
    exact lvl_eq_cum pk hlr h hne
  have hlg := hok.logMax
  exact
    { oR_eq := rfl
      wr := hWR
      recW := hmw
      recO := hmo
      recR := hnR
      claimW := hcW
      claimO := hcO
      floor := floor_of_floorB pk.pub hfl
      queries := hq
      arity0 := le_max_left _ _
      lvl0 := by rw [hlv]; rfl
      qp := fun _ _ _ _ hji hi => pqK_qp pk.pub hlg _ hji (hi.trans hRl)
      pq1 := fun _ _ => card_pqK_le pk.pub _ 1
      pqBase := fun _ _ => pqK_base pk.pub _ 1
      pt := fun _ _ k => pqK_pt pk.pub _ (numAtOf D) L _ k (hlv k.succ)
      nW := fun _ _ k => by
        show (2 * 2 ^ (keyShape pk.pub).logN k.succ - 1 - 1) * _ <
          2 * 2 ^ (keyShape pk.pub).logN 0 - 1
        rw [mrSeg_recRs2 pk.pub _ (k.val + 1) (Nat.zero_le _)
          (by have := k.isLt; omega), cumLogArity_zero,
          Nat.sub_zero]
        exact nW_of_rollDegB pk.pub hrd k }

open Classical in
/-- **Zero knowledge of the hiding single proof at the concrete maps of the key, from the key
checks**: `nizk_hidingSingle_concreteL` at the point sets `pqK` of the roll-ins, with the
runnable check `streamKeyB`, a layout at the levels of the key's layers, the record bounds and
the randomizer within the claims of the zeros of the layout in place of the good-record
condition. -/
theorem nizk_hidingSingle_concreteK (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (fuel nF B : ℕ)
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (hlr : layersAtRoundsB pk.pub = true) (hL : L.lvl = keyLvl pk.pub)
    (hsk : ZkConcreteChecks.streamKeyB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hWR : 4 ≤ WR) (hmw : WR ≤ mw) (hmo : L.oR < mo) (hnR : 0 < nR)
    (hcW : WR ≤ maxWidth (shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre))
    (hcO : L.oR < maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre))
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
          (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L)
          (viewK pk (pqK (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk.pub))
          (algLay2 pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin) nF
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) B)|
      ≤ zkLoss (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre)
          (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) kOpen fuel nF B hfix Q1 Q2
          (lookupLoss D) := by
  have hoR : L.oR < 2 ^ kOpen := by
    rw [← hok.kOpenEq]
    exact lt_two_pow_tensorNumChallenges hcO
  exact nizk_hidingSingle_concreteL pk D Num₀ pre L W Dfin (pqK pk.pub) claimsOf fuel nF B hok
    hlr ⟨L.oR, hoR⟩
    (hGoodStreamT_of_keyOk pk D pre L W Dfin (pqK pk.pub) fuel nF B ⟨L.oR, hoR⟩ hok
      (streamKeyOkT_of_checks pk D pre L fuel nF B hok hlr hL hsk hWR hmw hmo hnR hcW hcO hoR))
    ms hh A1 A2 hA1 hA2

end Cryptix.CertiFRI.Zk.WholeProofPer

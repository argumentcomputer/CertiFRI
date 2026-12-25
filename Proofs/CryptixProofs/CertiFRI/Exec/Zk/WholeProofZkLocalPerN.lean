import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHeadlinePerC
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMainD
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkLocalPerD
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfAccsPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFixDeepPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamRoundsLe3

/-!
# Zero knowledge of the hiding single proof in the verifier's format, per-circuit widths

The verifier of a hiding proof reads `n` published sums, the last one the public zero, absorbed
in the second message before `α`, and the DEEP terms of every opened column, the fixed columns
included. The engines of this file produce exactly these bytes:

* the honest engine `algHonest3N` publishes the `P = n - 1` masked sums followed by the public
  zero (`pubLast`) and folds the DEEP quotients of the fixed traces as the public addition
  `fixDeep` of the fixed polynomials `fpOf pk fv fvi`, at the opened fixed traces `keyPre2`,
  where an inactive fixed circuit opens its interpolant at `ζ`;
* the dummy `algDummyN` publishes `n` zero sums;
* the layout of a view `algLay2N` appends the public zero to the sums of the view;
* the simulator reads the view map with the public addition `viewMap3` (through `erRecT3` at the
  truncated rounds).

`privacyAfter_hidingSingle_concreteLN` bounds the two continuations on each shared oracle prefix for these engines, from
`KeyOkPer`, the layers at rounds and the good-record condition at the stream run of the dummy
`algDummyN` (`HGoodStreamTN`). `HGoodStreamTN` follows from `KeyOkPer` and `StreamKeyOkT`
(`hGoodStreamTN_of_keyOk`), whatever the dummy publishes, since the good-record condition reads
only the claim shape of the dummy.

`privacyAfter_hidingSingle_concreteN` has the hypotheses of `nizk_hidingSingle_concreteC`: the opened
fixed traces `keyPre2` have the sizes of `keyPre` (`sizes_keyPre2`), so every condition on the
sizes of the zeros of the layout is the same (`keyOkPer_of_sizes`).

`accs_algHonest3N`: a proof whose algebraic part is that of the honest engine carries `P + 1`
published sums, the verifier's `n`, and residual `0`.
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

/-! ## Bounds that do not read the published sums -/

section WithAccs

variable {pk : ProvingKey} {a : HidingAlg}

theorem dimsLe_withAccs {h nR T : ℕ} (f : Ext → Ext → Array Ext) (hd : DimsLe pk a h nR T) :
    DimsLe pk { a with accs := f } h nR T :=
  ⟨hd.stage1, hd.stage2, hd.quotient, hd.fri, hd.fixed, hd.rounds, hd.tensor⟩

theorem memoShape_withAccs {H L h LS NN hF LSF NNF nR TS : ℕ} (f : Ext → Ext → Array Ext)
    (hd : MemoShape pk a H L h LS NN hF LSF NNF nR TS) :
    MemoShape pk { a with accs := f } H L h LS NN hF LSF NNF nR TS :=
  ⟨⟨hd.stark.stage1, hd.stark.stage2, hd.stark.quotient⟩, hd.fri, hd.shape, hd.sh, hd.inputs,
    hd.rounds⟩

theorem dimsLe_pubLast {h nR T : ℕ} (hd : DimsLe pk a h nR T) : DimsLe pk a.pubLast h nR T :=
  dimsLe_withAccs _ hd

theorem memoShape_pubLast {H L h LS NN hF LSF NNF nR TS : ℕ}
    (hd : MemoShape pk a H L h LS NN hF LSF NNF nR TS) :
    MemoShape pk a.pubLast H L h LS NN hF LSF NNF nR TS :=
  memoShape_withAccs _ hd

end WithAccs

/-! ## The dummy with `n` sums -/

section DummyN

variable {n : ℕ} {w S : Fin n → ℕ} {P WR kOpen : ℕ} (pk : ProvingKey)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (W : AlgWidths) (D : ℕ)

theorem algDummyN_eq : algDummyN pk n S P WR cl pre W D =
    { algDummy pk n S P WR cl pre W D with accs := fun _ _ => Array.replicate n 0 } := rfl

/-- **`DimsLe` of the dummy with `n` sums.** -/
theorem dimsLe_dummyN (hpre : PreFixed pre)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub) :
    DimsLe pk (algDummyN pk n S P WR cl pre W D) (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length
      (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) := by
  rw [algDummyN_eq]
  exact dimsLe_withAccs _ (dimsLe_dummy pk cl pre W D hpre hfixed)

/-- **`MemoShape` of the dummy with `n` sums.** -/
theorem memoShape_dummyN (hpre : PreFixed pre)
    (h0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []) (h1 : (pubLogDegrees pk.pub).getD 1 [] ≠ [])
    (h2 : (pubLogDegrees pk.pub).getD 2 [] ≠ [])
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (hsh : 2 ≤ tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) cl pre))).toList ≠ []) :
    MemoShape pk (algDummyN pk n S P WR cl pre W D)
      (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length
      (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) := by
  rw [algDummyN_eq]
  exact memoShape_withAccs _ (memoShape_dummy pk cl pre W D hpre h0 h1 h2 hfixed hsh)

/-- **The condition `hQc`** for the dummy with `n` sums. -/
theorem hQc_dummyN :
    ∀ (salts : HidingSalts) x z (t : TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [(algDummyN pk n S P WR cl pre W D).friRound
          (mkSR (algDummyN pk n S P WR cl pre W D) x z).ch t #[] 0] (salts.fri 0)).QueryBound
        (treeQ (pubLogMaxHeight pk.pub)) := by
  intro salts x z t
  refine qb_saltedCommitO .v6ZkSingle saltedExt3EntriesBytes _ _ ?_
  rw [maxLogHeight_singleton]
  exact roundLogHeight_le pk.pub 0

theorem claimShape_clOf_dummyN (hpre : PreFixed pre) (x : PreZ) (z : Ext × ChallengerState) :
    claimShape (clOf pk (algDummyN pk n S P WR cl pre W D) x z) =
      claimShape (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  claimShape_of_sizes pk (sizes_dummy cl pre W D hpre _) _ _

/-- **The condition `hshD` on the claims of the dummy with `n` sums.** -/
theorem hshD_dummyN (hpre : PreFixed pre) {C1 : ℕ}
    (h0 : 2 ≤ tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ∧
      tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ≤ C1 ∧
      tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) = kOpen ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) cl pre))).toList ≠ []) :
    ∀ x z, 2 ≤ tensorNumChallenges (mwOf pk (algDummyN pk n S P WR cl pre W D) x z) ∧
      tensorNumChallenges (mwOf pk (algDummyN pk n S P WR cl pre W D) x z) ≤ C1 ∧
      tensorNumChallenges (moOf pk (algDummyN pk n S P WR cl pre W D) x z) = kOpen ∧
      (claimValues (clOf pk (algDummyN pk n S P WR cl pre W D) x z)).toList ≠ [] := by
  intro x z
  unfold mwOf moOf
  rw [claimShape_clOf_dummyN pk cl pre W D hpre x z]
  exact ⟨h0.1, h0.2.1, h0.2.2.1, fun he =>
    h0.2.2.2 ((claimValues_of_sizes pk (sizes_dummy cl pre W D hpre _) _ refRun).mp he)⟩

/-- **The condition `hround`** for the dummy with `n` sums. -/
theorem hround_dummyN (h1 : 1 ≤ (pubSchedule pk.pub).length) :
    ∀ x z, 1 ≤ (scheduleOfShape pk.pub.sys.fri
      (claimShape (clOf pk (algDummyN pk n S P WR cl pre W D) x z))).length := by
  intro x z
  unfold clOf
  rw [scheduleOfShape_claimsOfRun]
  exact h1

end DummyN

/-! ## The good-record condition at the stream run of the dummy with `n` sums -/

variable {P WR kOpen mw mo nR : ℕ}

/-- **The good-record condition at the stream run of `algDummyN`, at the truncated rounds.** -/
def HGoodStreamTN (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ} (D : NumDataPer (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk))
    (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (fuel nF B : ℕ) (oR : Fin (2 ^ kOpen)) : Prop :=
  ∀ (cl : ByteZk.Claims)
    (σ : SaltRnd nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub))
    (ω : Fin B → Digest),
    ¬ (DecodeZk.AlgBad oR (toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          pk cl (streamChal pk fuel (algDummyN pk (nOf pk) S P WR D.cl pre W Dfin) cl σ ω))) ∨
      DecodeZk.BetaBad (toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          pk cl (streamChal pk fuel (algDummyN pk (nOf pk) S P WR D.cl pre W Dfin) cl σ ω)))) →
    FriGoodAt (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) MaskFloor.rdAdj
      (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L) (recRsT pk.pub (rOf pk))
      (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
      (toCRec pk cl (streamChal pk fuel (algDummyN pk (nOf pk) S P WR D.cl pre W Dfin) cl σ ω))

/-- **The good-record condition at the stream run of `algDummyN`** from `KeyOkPer` and
`StreamKeyOkT`. -/
theorem hGoodStreamTN_of_keyOk (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk))
    (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (fuel nF B : ℕ) (oR : Fin (2 ^ kOpen)) {a keyBudget : ℕ}
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF keyBudget)
    (hs : StreamKeyOkT (S := S) (P := P) (WR := WR) pk D pre L Pq oR a) :
    HGoodStreamTN (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin Pq fuel
      nF B oR := by
  intro cl σ ω hb
  have hsh := keyShape_ok hok.shape
  have h0 : 0 < (pubSchedule pk.pub).length := hok.rounds
  have ha0 : 1 ≤ (pubSchedule pk.pub).getD 0 1 := by
    rw [List.getD_eq_getElem _ _ h0]
    exact hok.arities _ (List.getElem_mem h0)
  have hcs : ∀ x z, claimShape (clOf pk (algDummyN pk (nOf pk) S P WR D.cl pre W Dfin) x z) =
      shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre := fun x z =>
    claimShape_clOf_dummyN pk D.cl pre W Dfin hok.preFixed x z
  have hmwD : ∀ x z, WR ≤ mwOf pk (algDummyN pk (nOf pk) S P WR D.cl pre W Dfin) x z :=
    fun x z => by unfold mwOf; rw [hcs]; exact hs.claimW
  have hmoD : ∀ x z, L.oR < moOf pk (algDummyN pk (nOf pk) S P WR D.cl pre W Dfin) x z :=
    fun x z => by unfold moOf; rw [hcs]; exact hs.claimO
  have hkD : ∀ x z,
      tensorNumChallenges (moOf pk (algDummyN pk (nOf pk) S P WR D.cl pre W Dfin) x z) = kOpen :=
    fun x z => by unfold moOf; rw [hcs]; exact hok.kOpenEq
  have hN : ∀ h, (circK (S := S) (P := P) pk D).N h = 2 ^ (keyShape pk.pub).logN h :=
    fun _ => rfl
  have hDen : ∀ i, (circK (S := S) (P := P) pk D).Den i =
      X ^ (circK (S := S) (P := P) pk D).N ((circK (S := S) (P := P) pk D).lay i) - 1 :=
    fun i => by simp only [circK, HShape.circuitPer, map_one]
  have htoAlg : ∀ cl c, toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      pk cl c) = scaleβ (recT pk.pub 0) (algSampleRC kOpen c) := fun _ _ => rfl
  have hG := friGoodAt_runChalOfT pk fuel (algDummyN pk (nOf pk) S P WR D.cl pre W Dfin)
    (circK (S := S) (P := P) pk D) (numAtOf D) L Pq oR (toAlgK pk) htoAlg hs.oR_eq
    hs.wr hs.recW hs.recO hs.recR hmwD hmoD hkD (keyShape pk.pub).logN hN (fun h => (hsh h).2)
    hok.logMax hDen hs.floor hs.queries h0 hok.layers ha0 hs.arity0 hs.lvl0 hs.qp hs.pq1
    hs.pqBase hs.pt hs.nW
  exact hG _ (saltsOf σ) cl hb

/-! ## The concrete theorem for the engines in the verifier's format -/

open Classical in
/-- **Zero knowledge of the hiding single proof in the verifier's format**, at the concrete maps
of the key: the honest engine `algHonest3N` with the public addition `fixDeep` of the fixed
polynomials `fp`, the dummy `algDummyN`, the layout `algLay2N`, and the view map with the public
addition `viewMap3`. -/
theorem privacyAfter_hidingSingle_concreteLN (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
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
     {hfix Q1 Q2 : ℕ} :
    PrivateAfter (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D))
        (wholeProve (circK (S := S) (P := P) pk D) pk fuel
          (algHonest3N (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk
            (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W (recSc pk.pub (rOf pk))
            Dfin (fixDeep (S := S) (P := P) (WR := WR) pk D.cl pre fp) claimsOf)
          nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub))
        (wholeProofSim (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) MaskFloor.rdAdj pk
          fuel (algDummyN pk (nOf pk) S P WR D.cl pre W Dfin) (toCRec pk)
          (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L)
          (viewMap3 (R := rOf pk) pk (recSc pk.pub (rOf pk)) Pq
            (fixDeep (S := S) (P := P) (WR := WR) pk D.cl pre fp))
          (algLay2N pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin) nF
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) B) (treeQ hfix + Q1) Q2
      (zkLossD (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre)
          (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) kOpen fuel pk.pub.sys.fri.commitPowBits nF B hfix Q1 Q2
          (lookupLoss D)) := by
  have hle := rOf_le_of_layersAtRounds pk hlr hok.rounds hok.arities
  have hV := viewMap3_recRsT pk (rOf pk) (recSc pk.pub (rOf pk)) Pq
    (fixDeep (S := S) (P := P) (WR := WR) pk D.cl pre fp) hle
  rw [hV]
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
  exact privacyAfter_hidingSingle_subD (Q1 := Q1) (Q2 := Q2) (hfix := hfix) (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D))
    (hShapeOk_circuit (keyShape pk.pub) hsh hS _) hok.layers MaskFloor.rdAdj
    (fun x => readsOnly_numOf (keyShape pk.pub) D.circ D.k D.cl D.fixed x.beta x.gamma x.alpha
      x.acc0)
    claimsOf (by unfold lookupLoss; positivity) pk _ fuel _ _ (toCRec pk) _ hsub
    (recRsT pk.pub (rOf pk)) (recCw pk.pub) (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
    (erRecT3 pk (rOf pk) (recSc pk.pub (rOf pk)) Pq
      (fixDeep (S := S) (P := P) (WR := WR) pk D.cl pre fp))
    (algLay2N pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin)
    oR (toAlgK pk) (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ)
    (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ + extQ)
    (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ + extQ +
      (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre + kOpen) * extQ +
      treeQ (pubLogMaxHeight pk.pub))
    (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) (treeQ (pubLogMaxHeight pk.pub))
    (fun wt r => dimsLe_pubLast (dimsLe_honest3 pk _ (numAtOf D) D.cl pre L W _ Dfin _ claimsOf
      hok.preFixed hok.fixedH wt r))
    (dimsLe_dummyN pk D.cl pre W Dfin hok.preFixed hok.fixedH)
    (fun cls c v => dimsLe_pubLast (dimsLe_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed
      hok.fixedH cls c v))
    hmemo hprover hok.fuelLt (Nat.succ_pos _) (Nat.two_pow_pos _) hok.roundsF
    (fun wt r => memoShape_pubLast (memoShape_honest3 pk _ (numAtOf D) D.cl pre L W _ Dfin _
      claimsOf hok.preFixed hok.deg0 hok.deg1 hok.deg2 hok.fixedH hsw wt r))
    (memoShape_dummyN pk D.cl pre W Dfin hok.preFixed hok.deg0 hok.deg1 hok.deg2 hok.fixedH hsw)
    (fun cls c v => memoShape_pubLast (memoShape_lay2 pk _ (numAtOf D) D.cl pre L W Dfin
      hok.preFixed hok.deg0 hok.deg1 hok.deg2 hok.fixedH hsw cls c v))
    hgood (recT_ne_zero pk.pub 0) (fun _ _ => rfl)
    (hM_dummyN pk D.cl pre W Dfin) le_rfl le_rfl
    (hshD_dummyN pk D.cl pre W Dfin hok.preFixed ⟨hsw.1, le_rfl, hok.kOpenEq, hsw.2⟩)
    (hround_dummyN pk D.cl pre W Dfin hok.rounds)
    (hQc_dummyN pk D.cl pre W Dfin)
    (fun st wt h => by
      rw [← hV, ← h.1.1]
      exact layReproduces3N pk _ (numAtOf D) D.cl pre L hLv W _ Dfin Pq _ claimsOf wt
        h.2.mainFixed)
    (fun wt r cls c v => claimShapeEq_honest_lay3N pk _ (numAtOf D) D.cl pre L W _ Dfin _
      claimsOf hok.preFixed wt r cls c v)
    (fun cls c v => claimShapeEq_dummyN_lay2N pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed
      cls c v)
    (fun wt r cls c v => obsEmptyEq_honest_lay3N pk _ (numAtOf D) D.cl pre L W _ Dfin _ claimsOf
      hok.preFixed wt r cls c v)
    (fun cls c v => obsEmptyEq_dummyN_lay2N pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed
      cls c v)
    (fun st wt h r c => genOk_honest_lay3N pk _ (numAtOf D) D.cl pre L W _ Dfin _ claimsOf
      hok.roundsF hok.fixedH wt r st.1 c _ c _)
    (fun st wt h r c => by
      rw [← hV, ← h.1.1]
      exact roundRowsAgree_honest_lay3 pk _ (numAtOf D) D.cl pre L W _ Dfin Pq _ claimsOf wt c
        r)

/-! ## The opened fixed traces with inactive interpolants have the sizes of `keyPre` -/

section Sizes

/-- **`keyPre2` has the sizes of `keyPre`**: an inactive fixed circuit opens one row of its
`preprocessedWidth` columns in both. -/
theorem sizes_keyPre2 (pk : ProvingKey) (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField)
    (fvi : ℕ → ℕ → ℕ → GoldilocksField) (ch : StarkChal) :
    (keyPre2 pk fv fvi ch).map (·.map Array.size) = (keyPre pk fv ch).map (·.map Array.size) := by
  simp only [keyPre2, keyPre, List.map_toArray, List.map_map]
  congr 1
  refine List.map_congr_left fun ci _ => ?_
  simp only [Function.comp_apply]
  by_cases h : (activeIndices pk.pub.active).idxOf ci < nOf pk ∧
      pk.pub.active.getD ci false = true
  · rw [preRows2_active pk fv fvi h]
  · unfold preRows2 preRows
    simp only [h, ite_false, dite_false]
    simp

variable {n : ℕ} {w S : Fin n → ℕ} {P WR : ℕ} (pk : ProvingKey)
  (cl : (c : Fin n) → ColLayout (w c)) {pre pre' : StarkChal → Array (Array (Array Ext))}

theorem openedSizes_zeroRef_of
    (h : (pre' refRun.ch).map (·.map Array.size) = (pre refRun.ch).map (·.map Array.size)) :
    openedSizes (zeroRef (S := S) (P := P) (WR := WR) cl pre') =
      openedSizes (zeroRef (S := S) (P := P) (WR := WR) cl pre) := by
  unfold openedSizes
  rw [show (zeroRef (S := S) (P := P) (WR := WR) cl pre').preprocessed = pre' refRun.ch from rfl,
    show (zeroRef (S := S) (P := P) (WR := WR) cl pre).preprocessed = pre refRun.ch from rfl, h]
  rfl

end Sizes

variable {pre pre' : StarkChal → Array (Array (Array Ext))}

/-- **`KeyOkPer` depends on the opened fixed traces only through their sizes.** -/
theorem keyOkPer_of_sizes (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ} (D : NumDataPer (nOf pk) w)
    (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk)) {fuel nF B : ℕ} (hpre' : PreFixed pre')
    (hs : (pre' refRun.ch).map (·.map Array.size) = (pre refRun.ch).map (·.map Array.size))
    (h : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B) :
    KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre' L fuel nF B := by
  have hO := openedSizes_zeroRef_of (S := S) (P := P) (WR := WR) D.cl hs
  have hsh : shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre' =
      shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre := claimShape_of_sizes pk hO _ _
  have hts : tsOf (S := S) (P := P) (WR := WR) pk D.cl pre' =
      tsOf (S := S) (P := P) (WR := WR) pk D.cl pre :=
    tensorSizeOf_of_sizes pk ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ _
      (V := openedVals fun _ => zeroRef (S := S) (P := P) (WR := WR) D.cl pre') fun _ => hO
  have hc1 : c1Of (S := S) (P := P) (WR := WR) pk D.cl pre' =
      c1Of (S := S) (P := P) (WR := WR) pk D.cl pre := by
    unfold c1Of
    rw [hsh]
  exact
    { h with
      preFixed := hpre'
      kOpenEq := by rw [hsh]; exact h.kOpenEq
      width := ⟨by rw [hc1]; exact h.width.1,
        fun he => h.width.2 ((claimValues_of_sizes pk hO refRun refRun).mp he)⟩
      memoB := by rw [hts]; exact h.memoB
      proverB := by rw [hts]; exact h.proverB }

/-! ## The headline -/

/-- The simulator's stream covers both prover computations, including only the grinding that
the profile enables in each commit round. -/
abbrev hidingStreamBudget (pk : ProvingKey) (Sn : ℕ → ℕ) (fuel : ℕ) : ℕ :=
  let q := pk.pub.sys.fri.numQueries
  let cb := pk.pub.sys.fri.commitPowBits
  let h := pubLogMaxHeight pk.pub
  let rounds := (pubSchedule pk.pub).length
  let ts := tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk)
  max (memoQD q fuel cb h rounds ts) (proverQD q fuel cb h rounds ts)


open Classical in
/-- **Zero knowledge of the hiding single proof in the verifier's format from runnable checks**:
under the hypotheses of `nizk_hidingSingle_concreteC` (the runnable key checks `keyOkBTight`,
`layersAtRoundsB`, `streamKeyB`, `sizeB`, `fixedHB`, the check `oRB` on the randomizer group of
a layout at the levels of the key's layers, and the query bounds `Q1`, `Q2` of the adversary),
the real game of the honest engine `algHonest3N` (`n` published sums ending in the public zero,
the DEEP quotients of the fixed traces of every fixed circuit folded in, at the opened fixed
traces `keyPre2`) and the simulated game of the dummy `algDummyN`, the layout `algLay2N` and
the view map with the fixed-trace addition `viewMap3` differ by at most `zkLossD` at the
executable tensor size `tsPer` and column challenges `c1Per`. -/
theorem privacyAfter_hidingSingle_concreteN (pk : ProvingKey)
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
     {hfix Q1 Q2 : ℕ} :
    PrivateAfter (concreteRel (S := fun c => Sn c.val) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn)
          (mo := moK pk Sn) (nR := nRK pk) (keyShape pk.pub) Num₀ (keyDataPer pk fv) claimsOf pk
          (lookupLoss (keyDataPer pk fv)))
        (wholeProve (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv)) pk fuel
          (algHonest3N (WR := wrK pk) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn) (mo := moK pk Sn)
            (nR := nRK pk) pk (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
            (numAtOf (keyDataPer pk fv)) (keyDataPer pk fv).cl (keyPre2 pk fv fvi) L W
            (recSc pk.pub (rOf pk)) Dfin
            (fixDeep (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
              (keyPre2 pk fv fvi) (fpOf pk fv fvi)) claimsOf)
          nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub))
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
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) (hidingStreamBudget pk Sn fuel)) (treeQ hfix + Q1) Q2
      (zkLossD (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk))
          (c1Per pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk))
          (kOpenK pk Sn) fuel pk.pub.sys.fri.commitPowBits nF (hidingStreamBudget pk Sn fuel) hfix Q1 Q2 (lookupLoss (keyDataPer pk fv))) := by
  obtain ⟨hP, hr⟩ := pubs_rounds_of_keyOkBTight hkey
  have hP' : P + 1 = nOf pk := hP
  simp only [sizeB, Bool.and_eq_true, decide_eq_true_eq] at hsz
  obtain ⟨⟨⟨h4, hw⟩, hc⟩, hne⟩ := hsz
  have hshape := shapeOf_eq pk fv Sn (WR := wrK pk) hP'
  have hts := tsOf_eq pk fv Sn (WR := wrK pk) hP'
  have hok0 := keyOk_of_keyOkBTight pk fv Sn (WR := wrK pk) (kOpen := kOpenK pk Sn) L hL fuel nF
    (bK pk Sn fuel) hkey (kOpen_eq pk fv Sn hP')
    ⟨by rw [c1Of_eq pk fv Sn hP']; exact hc,
      claimValues_ne_nil pk fv Sn hP' (by simpa using hne)⟩
    (by rw [hts]; exact le_max_left _ _) (by rw [hts]; exact le_max_right _ _)
    (fixedH_of_fixedHB pk hfx)
  have hs2 := sizes_keyPre2 pk fv fvi refRun.ch
  have hok := keyOkPer_of_sizes pk (keyDataPer pk fv) L (keyPre2_fixed pk fv fvi) hs2 hok0
  have hO := openedSizes_zeroRef_of (S := fun c => Sn c.val) (P := P) (WR := wrK pk)
    (keyDataPer pk fv).cl hs2
  have hsh2 : shapeOf (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
      (keyPre2 pk fv fvi) =
      shapeOf (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
        (keyPre pk fv) := claimShape_of_sizes pk hO _ _
  have hts2 : tsOf (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
      (keyPre2 pk fv fvi) =
      tsOf (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
        (keyPre pk fv) :=
    tensorSizeOf_of_sizes pk ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ _
      (V := openedVals fun _ => zeroRef (S := fun c => Sn c.val) (P := P) (WR := wrK pk)
        (keyDataPer pk fv).cl (keyPre2 pk fv fvi)) fun _ => hO
  have hc12 : c1Of (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
      (keyPre2 pk fv fvi) =
      c1Of (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
        (keyPre pk fv) := by
    unfold c1Of
    rw [hsh2]
  have hcW : wrK pk ≤ maxWidth (shapeOf (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk
      (keyDataPer pk fv).cl (keyPre2 pk fv fvi)) := by
    rw [hsh2]
    exact (show _ = _ from hshape) ▸ hw
  have hcO : L.oR < maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (shapeOf (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
        (keyPre2 pk fv fvi)) := by
    rw [hsh2]
    exact (show _ = _ from hshape) ▸ of_decide_eq_true hoR
  have hoR' : L.oR < 2 ^ kOpenK pk Sn := by
    rw [← hok.kOpenEq]
    exact lt_two_pow_tensorNumChallenges hcO
  have hts' : tsOf (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
      (keyPre pk fv) = tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk) := hts
  have h := privacyAfter_hidingSingle_concreteLN (Q1 := Q1) (Q2 := Q2) (hfix := hfix) pk (keyDataPer pk fv) Num₀ (keyPre2 pk fv fvi)
    (fpOf pk fv fvi) L W Dfin (pqK pk.pub) claimsOf fuel nF (hidingStreamBudget pk Sn fuel) hok
    (by rw [hts2, hts']; exact le_max_left _ _)
    (by rw [hts2, hts']; exact le_max_right _ _) hlr ⟨L.oR, hoR'⟩
    (hGoodStreamTN_of_keyOk pk (keyDataPer pk fv) (keyPre2 pk fv fvi) L W Dfin (pqK pk.pub) fuel
      nF (hidingStreamBudget pk Sn fuel) ⟨L.oR, hoR'⟩ hok
      (streamKeyOkT_of_checks pk (keyDataPer pk fv) (keyPre2 pk fv fvi) L fuel nF (bK pk Sn fuel)
        hok hlr hL hsk h4 hw (of_decide_eq_true hoR) hr hcW hcO hoR'))
  have hc1' : c1Of (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv).cl
      (keyPre pk fv) = c1Per pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk) :=
    c1Of_eq pk fv Sn hP'
  rwa [hts2, hts', hc12, hc1'] at h

/-! ## The published sums in the verifier's format -/

/-- **A proof whose algebraic part is that of the honest engine** carries `P + 1` published sums,
the verifier's `n` when `P + 1 = n`, the last one the public zero: residual `0`. -/
theorem accs_algHonest3N {n : ℕ} {w S : Fin n → ℕ} {R : ℕ} (pk : ProvingKey)
    (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZkPer.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
    (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Fp3Model[X])
    (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)
    (p : Wire.ZkShardProof)
    (h : algPartOf p = algPartAt pk
      (algHonest3N pk C₀ numAt cl pre L W sc D fx claimsOf wt r) c) :
    p.intermediateAccumulators.size = P + 1 ∧ Stark.residual p = 0 := by
  obtain ⟨h1, h2⟩ := intermediateAccumulators_of_algPart pk
    (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf wt r) c p h
  refine ⟨?_, h2⟩
  rw [h1]
  simp [algHonest3, algOf, honestVals]

end Cryptix.CertiFRI.Zk.WholeProofPer

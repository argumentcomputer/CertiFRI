import CertiFriProofs.Exec.Zk.WholeProofZkSubPer
import CertiFriProofs.Exec.Zk.WholeProofZkSubD
import CertiFriProofs.Exec.Zk.WholeProofZkLayoutFreshPerD

/-!
# Whole-proof zero knowledge for a sub-relation at the tightened loss, per-circuit widths

`nizk_hidingSingle_subD` of `WholeProofZkSubD.lean` for the model `HCircuitPer`: the layout
freshness at `epsLayD` (`layoutFresh_memoD`) and the query counts `memoQD`, `proverQD`.
-/
namespace CertiFri.Zk.WholeProofPer

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Oracle.Program CertiFri.P3
open CertiFri.P3.ByteOracle
open CertiFri.Zk.HidingProver
open CertiFri.Merkle (Matrix dimsOf)
open Polynomial
open CertiFri.Zk.WholeProof
open CertiFri.Zk.HidingHeights hiding accs assemble colCore cols colView coreAcc coreCols coreHyb
  coreHyb_uniform coreMask corePre corePre_coreHyb coreSlices coreSlices_coreHyb FriRest HChal
  HCore HGood HHonest HRand HShapeOk HView hyb1 hyb1_eq_hyb2 hyb2 hyb2_eq_assemble lift1
  lift1_agree lift1_spec lift2 lift2_agree lift2_spec maskAcc_uniform maskCore mask_eval_uniform
  masks maskView mem_MPts_c mem_MPts_lm mem_ptSetL_gx mem_ptSetL_x MPts natDegree_realW_lt
  natDegree_simW_lt natDegree_witW_lt Opn pow_ne_one_of_mem_ptSetL Pre ptSetL ptView quot
  quot_mul_den Rand real_eq_hyb1 realPre realView realW roll_agree rollDeg rollPts simFri simW
  slices sliceView tailCore top_residue tvCol_uniform UVec witW xAcc xCols xMasks XRand xSlices zg
open CertiFri.Zk.HidingHeightsMask hiding assembleM coreAccM coreColsM coreHybM coreHyb_uniformM
  coreMaskAt coreMaskM corePre_coreHybM corePreM coreSlices_coreHybM coreSlicesM HCoreM HGoodM
  hyb1_eq_hyb2M hyb2_eq_assembleM lift1_agreeM lift2_agreeM maskAcc_uniformM maskCoreM
  mask_eval_uniformM mem_MPtsP_c mem_MPtsP_lm MPtsP MPtsP_subset numAtM_coreMaskAt
  pow_ne_one_of_mem_ptSetLM ReadsOnly real_eq_hyb1M roll_agreeM top_residueM tvCol_uniformM
open CertiFri.Zk.HidingHeightsPer CertiFri.Zk.HidingHeightsPerMask

section Main

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

open Classical in
/-- **Zero knowledge of the whole hiding single proof for a relation `Rel ⊆ wholeRel`** at the
tightened loss: `nizk_hidingSingle_sub` with the layout freshness at `epsLayD` and the query
counts `memoQD`, `proverQD`, `cb` the commit-round proof-of-work bits of the key. -/
theorem nizk_hidingSingle_subD (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) {εL : ℝ} (hεL : 0 ≤ εL) (pk : ProvingKey)
    (Rel : KStmt → WitBG n w P → Prop)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (hsub : ∀ s wt, Rel s wt → wholeRel C₀ NumOf claimsOf pk toC εL s wt)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF : ℕ}
    {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Mz MS MP C1 Qc : ℕ)
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hdlL : ∀ cl c v, DimsLe pk (lay cl c v) hD nR TS)
    (hB : memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS ≤ B)
    (hBD : proverQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hmsL : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS)
    (hgoodS : ∀ (cl : ByteZk.Claims) (σ : SaltRnd nF H L) (ω : Fin B → Digest),
      ¬ (DecodeZk.AlgBad oR (toAlg (toC cl (streamChal pk fuel dummy cl σ ω))) ∨
        DecodeZk.BetaBad (toAlg (toC cl (streamChal pk fuel dummy cl σ ω)))) →
      FriGoodAt C₀ NumOf rd dec rs Q Pq sc (toC cl (streamChal pk fuel dummy cl σ ω)))
    {u : Fp3Model} (hu : u ≠ 0)
    (htoAlg : ∀ cl c, toAlg (toC cl c) = scaleβ u (algSampleRC kOpen c))
    (hM : ∀ salts cl, (preZO pk dummy salts cl).QueryBound Mz) (hMS : Mz + extQ ≤ MS)
    (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hshD : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk dummy x z) ∧
      Fri.tensorNumChallenges (mwOf pk dummy x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk dummy x z) = kOpen ∧
      (Fri.claimValues (clOf pk dummy x z)).toList ≠ [])
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk dummy x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [dummy.friRound (mkSR dummy x z).ch t #[] 0] (salts.fri 0)).QueryBound Qc)
    (hrep : ∀ st wt, Rel st wt →
      LayReproducesP C₀ NumOf pk algOf toC dec (friV rs cw Q Pq sc er) lay st.1 wt)
    (hdimR : ∀ wt r cl c v,
      ClaimShapeEq pk (algOf wt r) (lay cl c v) ∧ SameDimsK pk (algOf wt r) (lay cl c v))
    (hdimD : ∀ cl c v, ClaimShapeEq pk dummy (lay cl c v) ∧ SameDimsK pk dummy (lay cl c v))
    (hobsR : ∀ wt r cl c v, ObsEmptyEq pk (algOf wt r) (lay cl c v))
    (hobsD : ∀ cl c v, ObsEmptyEq pk dummy (lay cl c v))
    (hgen : ∀ st wt, Rel st wt → ∀ r c,
      GenOk pk (algOf wt r)
        (lay st.1 c (viewAtP C₀ NumOf toC dec (friV rs cw Q Pq sc er) st.1 wt c r)) c
        ((algOf wt r).opened c.stark) nF H L)
    (hrows : ∀ st wt, Rel st wt → ∀ r c,
      RoundRowsAgree pk (algOf wt r)
        (lay st.1 c (viewAtP C₀ NumOf toC dec (friV rs cw Q Pq sc er) st.1 wt c r)) c)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame Rel (keyedA1 ms A1) A2 (wholeProve C₀ pk fuel algOf nF H L) -
      simGame Rel (keyedA1 ms A1) A2
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsLayD nF H L B +
            epsHidD Q2 (memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD
              nR TS) nF H L B
              (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS)) +
          ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
              lawLoss fuel kOpen Mz MS MP C1) +
            (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) +
        (treeQ hfix + Q1 : ℕ) *
          ((memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS *
                (((2 : ℕ) : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) +
            (B * (((2 : ℕ) : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)))) := by
  have hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound
      (memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS) :=
    fun st wt ρ => qb_hidingSingleProveMOWithD (hdl wt ρ.1) (saltsOf ρ.2) st.1 fuel st.2
  have hqD : ∀ st (σ : SaltRnd nF H L), (codeK pk fuel st dummy (saltsOf σ)).QueryBound
      (memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS) :=
    fun st σ => qb_hidingSingleProveMOWithD hdlD (saltsOf σ) st.1 fuel st.2
  have hqL : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound
        (memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS) :=
    fun st c v σ => qb_hidingSingleProveMOWithD (hdlL st.1 c v) (saltsOf σ) st.1 fuel st.2
  have hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2 :=
    fun _ _ h => (hsub _ _ h).2.1
  have hbadG := wholeBadBound_memo_scaled (nF := nF) (H := H) (L := L) (B := B) oR pk fuel dummy
    toC toAlg (fun x => ∀ (cl : ByteZk.Claims) (σω : SaltRnd nF H L × (Fin B → Digest)),
      x = toC cl (streamChal pk fuel dummy cl σω.1 σω.2) → FriGoodAt C₀ NumOf rd dec rs Q Pq sc x)
    (fun x hx cl σω he => by subst he; exact hgoodS cl σω.1 σω.2 hx)
    Mz MS MP C1 Qc hfuel hu htoAlg
    (fun cl σ => qb_hidingSingleProofOD hdlD (saltsOf σ) cl fuel) hBD hM hMS hMP hshD hround hQc
  have hbad : WholeBadBound pk fuel dummy toC (FriGoodAt C₀ NumOf rd dec rs Q Pq sc) nF H L B
      (ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
        lawLoss fuel kOpen Mz MS MP C1) := fun cl =>
    (avg_mono fun σω => DecodeZk.ind_mono fun hn hG => hn (hG cl σω rfl)).trans (hbadG cl)
  have hBG := streamBGLaw_of (nF := nF) (H := H) (L := L) pk fuel dummy
    (fun cl σ => qb_hidingSingleProofOD hdlD (saltsOf σ) cl fuel) hBD
    (fun salts => qb_saltedCommitO .v6ZkSingle saltedEntriesBytes dummy.stage1 salts.stage1
      hdlD.stage1)
  have hfr := realFresh_of_shape Rel C₀ pk fuel algOf hq hB hfuel hH hL hms hnR hcov
  have hfd := dummyFresh_of_shape Rel pk fuel dummy hqD hB hfuel hH hL hmsD hnR hcov
  have hfl : LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec (friV rs cw Q Pq sc er) lay
      (fun cl c v => algPartAt pk (lay cl c v) c) nF H L B (epsLayD nF H L B) :=
    layoutFresh_memoD C₀ NumOf Rel pk fuel hfuel algOf dummy toC dec (friV rs cw Q Pq sc er) lay
      (fun cl c v => algPartAt pk (lay cl c v) c) hmsL hnR hcov hqL hB
  have hag := freshAgree_holds (nF := nF) (H := H) (L := L) (B := B) Rel C₀ NumOf pk fuel algOf
    dummy toC dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c)
    fun s wt _ => ⟨fun r c v => hobsR wt r s.1 c v, fun c v => hobsD s.1 c v⟩
  have hhid := hiddenUnhit_agree (B := B) C₀ NumOf Rel pk fuel algOf dummy toC dec
    (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) (Q2 := Q2) hrep
    hobsR hobsD hgen
    (fun st wt hrel r c => openedAgree_of_rows pk _ _ c (hgen st wt hrel r c)
      (hrep st wt hrel c r) (hrows st wt hrel r c))
    (fun st wt r σ => hq st wt (r, σ)) hfr hfd hfl
  have hhyb := layHybridClose_of_parts C₀ NumOf Rel pk fuel algOf dummy toC dec
    (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) _ _ _ hfr hfd hfl
    hag hhid
  have hvzk : HvzkRom Rel (wholeProve C₀ pk fuel algOf nF H L)
      (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B) Q2
      ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsLayD nF H L B +
            epsHidD Q2 (memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD
              nR TS) nF H L B
              (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS)) +
          ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
              lawLoss fuel kOpen Mz MS MP C1) +
            (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) := by
    intro st wt hRel D hD
    have hprem : CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec (friV rs cw Q Pq sc er)
        lay (fun cl c v => algPartAt pk (lay cl c v) c) st wt :=
      ⟨hRel, algRealizesRunP_of_reproduces C₀ NumOf pk fuel algOf st toC dec _ lay wt
          (hrep st wt hRel),
        layOpensP_algPartAt C₀ NumOf pk fuel st toC dec lay, fun r => hdimR wt r st.1,
        hdimD st.1⟩
    refine (hvzk_of_layHybrid C₀ NumOf Rel hC hR rd hread pk fuel algOf dummy toC dec rs cw Q Pq
      sc er lay _ hq hB hhyb st wt hprem D hD).trans ?_
    exact add_le_add le_rfl
      (avg_badAtP_le C₀ NumOf claimsOf pk fuel dummy rd toC dec rs Q Pq sc hbad hBG st wt
        (hsub st wt hRel))
  have hP := proverUnpredictable_of_keys C₀ Rel pk hcov fuel algOf
    (codeKeysFrom_memo pk fuel hnR) hms hq (fun _ x => card_Wset_le _ x)
  have hS := simUnpredictable_of_keys C₀ NumOf rd Rel pk hcov fuel dummy toC dec
    (friV rs cw Q Pq sc er) lay (codeKeysFrom_memo pk fuel hnR) hmsL hqL hB
    (fun _ x => card_Wset_le _ x)
  have hε0 := epsMemo_nonneg pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS
  have hb0 : 0 ≤ ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
      lawLoss fuel kOpen Mz MS MP C1 := by
    have h1 : 0 ≤ ByteZk.algBad kOpen := by unfold ByteZk.algBad; positivity
    have h2 : (0 : ℝ) ≤ 2 / (Goldilocks.order : ℝ) ^ 3 := by positivity
    have := lawLoss_nonneg fuel kOpen Mz MS MP C1
    linarith
  have hδBG : 0 ≤ deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD) := by
    have := hBG #[] (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
    simpa only [avg_const, zero_add] using this
  have hεh : 0 ≤ epsHidD Q2
      (memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS) nF H L B
      (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS) := by
    unfold epsHidD
    have := hiddenLoss_nonneg Q2
      (memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS)
      ((nF + 3) * H * L)
    have := epsLayD_nonneg nF H L B
    positivity
  have hεl := epsLayD_nonneg nF H L B
  exact nizk_of_hvzkRom _ (keyedA1 ms A1) A2 _ _ (qb_keyedA1 ms A1 hh hA1) hA2 hvzk hP hS
    (by linarith) (by positivity) (by positivity)

end Main

end CertiFri.Zk.WholeProofPer

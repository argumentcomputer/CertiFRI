import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybridPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkLayoutFresh

/-!
# Freshness of the layout run, per-circuit widths and slices

`layoutFresh_memo` and `layoutFresh_wholeRel` of `WholeProofZkLayoutFresh.lean` for the model
`HCircuitPer`: the counting of fresh queries does not read the circuit.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.DigestWords
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.HidingHeights hiding accs assemble colCore cols colView coreAcc coreCols coreHyb
  coreHyb_uniform coreMask corePre corePre_coreHyb coreSlices coreSlices_coreHyb FriRest HChal
  HCore HGood HHonest HRand HShapeOk HView hyb1 hyb1_eq_hyb2 hyb2 hyb2_eq_assemble lift1
  lift1_agree lift1_spec lift2 lift2_agree lift2_spec maskAcc_uniform maskCore mask_eval_uniform
  masks maskView mem_MPts_c mem_MPts_lm mem_ptSetL_gx mem_ptSetL_x MPts natDegree_realW_lt
  natDegree_simW_lt natDegree_witW_lt Opn pow_ne_one_of_mem_ptSetL Pre ptSetL ptView quot
  quot_mul_den Rand real_eq_hyb1 realPre realView realW roll_agree rollDeg rollPts simFri simW
  slices sliceView tailCore top_residue tvCol_uniform UVec witW xAcc xCols xMasks XRand xSlices zg
open Cryptix.CertiFRI.Zk.HidingHeightsMask hiding assembleM coreAccM coreColsM coreHybM coreHyb_uniformM
  coreMaskAt coreMaskM corePre_coreHybM corePreM coreSlices_coreHybM coreSlicesM HCoreM HGoodM
  hyb1_eq_hyb2M hyb2_eq_assembleM lift1_agreeM lift2_agreeM maskAcc_uniformM maskCoreM
  mask_eval_uniformM mem_MPtsP_c mem_MPtsP_lm MPtsP MPtsP_subset numAtM_coreMaskAt
  pow_ne_one_of_mem_ptSetLM ReadsOnly real_eq_hyb1M roll_agreeM top_residueM tvCol_uniformM
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingHeightsPerMask

section Layout

open Polynomial

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- **`LayoutFresh` of the memoized code** at the loss
`((nF + 3) · H · L)² / |Salt| + B² / |Digest| + B · |W0 pk| / |Digest|`, for every layout whose
algebraic parts have `MemoShape` with at most `nF` rounds and at most `N ≤ B` queries, under a
relation whose statements carry a covering table. The layout may depend on the stream: outside
the bad event `BadSO (W0 pk)` the run is fresh for every layout. -/
theorem layoutFresh_memo (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (hfuel : fuel < Goldilocks.order) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {h LS NN hF LSF NNF nR TS N : ℕ}
    (hs : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B) :
    LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B
      ((((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) +
        ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
        B * (((W0 pk).card : ℝ) / Fintype.card Digest)) := by
  intro s wt hP
  refine le_trans (avg_mono fun σω => ?_) (avg_ind_badSO_le (W0 pk))
  by_cases hb : BadSO (W0 pk) σω.1 σω.2
  · refine avg_le_of_le fun r => (ByteZk.ind_le_one _).trans (le_of_eq ?_)
    unfold DecodeZk.ind
    simp [hb]
  · simp only [BadSO, not_or, not_not, not_exists] at hb
    obtain ⟨h1, h2, h3⟩ := hb
    refine avg_le_of_le fun r => le_of_eq_of_le (DecodeZk.ind_of_not (not_not.mpr ?_))
      (DecodeZk.ind_nonneg _)
    exact progFresh_ofFn_of_FQP (W0 pk) (hq s _ _ σω.1) hNB
      (fqp_codeK pk fuel hfuel s _ σω.1 h1 (hs _ _ _) hnR (hcov s wt hP.1)) h2 h3

/-- **`LayoutFresh` for the relation of the whole proof** at the explicit loss
`((nF + 3) · H · L)² / |Salt| + B² / |Digest| + B · (1 + (2 ^ 32 - 1) ^ 4) / |Digest|`. -/
theorem layoutFresh_wholeRel (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ)
    (pk : ProvingKey) (fuel : ℕ) (hfuel : fuel < Goldilocks.order)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {h LS NN hF LSF NNF nR TS N : ℕ}
    (hs : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B) :
    LayoutFresh C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC dec V
      lay pub nF H L B
      ((((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) +
        ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
        B * (((1 + (2 ^ 32 - 1) ^ 4 : ℕ) : ℝ) / Fintype.card Digest)) := by
  intro s wt hP
  refine (layoutFresh_memo C₀ NumOf _ pk fuel hfuel algOf dummy toC dec V lay pub hs hnR
    (fun _ _ h => h.2.1) hq hNB s wt hP).trans ?_
  have hc : ((W0 pk).card : ℝ) ≤ ((1 + (2 ^ 32 - 1) ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast card_W0_le pk
  gcongr

end Layout

end Cryptix.CertiFRI.Zk.WholeProofPer

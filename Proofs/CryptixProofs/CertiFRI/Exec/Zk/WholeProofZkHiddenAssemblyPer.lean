import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoHiddenPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHiddenAssembly

/-!
# The hidden-key bound of the frozen runs, per-circuit widths and slices

`hiddenUnhit_agree` of `WholeProofZkHiddenAssembly.lean` for the model `HCircuitPer`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Cryptix.CertiFRI.Exec
open Polynomial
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

section Runs

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- **On a good table the real and the layout run are runs of the frozen engines.** The layout
engine is `b`, the layout of the honest view at the salt-free challenges `c₀`; the real and the
layout log are those of `a°`, `b°`; the layout bytes encode the proof of `b°`, whose challenge
prefix carries the STARK challenges and the query indices of `c₀`, and whose algebraic part is
`pub cl c₀ v`. -/
theorem frozen_runs (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (s : KStmt) (wt : WitBG n w P)
    (hprem : CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt)
    (hobsR : ∀ r c v, ObsEmptyEq pk (algOf wt r) (lay s.1 c v))
    (hobsD : ∀ c v, ObsEmptyEq pk dummy (lay s.1 c v))
    (hrep : LayReproducesP C₀ NumOf pk algOf toC dec V lay s.1 wt)
    (r : Rand C₀ WR) (ω : Fin B → Digest) (c₀ : RunChal) (hc₀ : chal0 pk fuel dummy s.1 ω = c₀)
    (b : HidingAlg) (hb : lay s.1 c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r) = b)
    (σ : SaltRnd nF H L) (hG : GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay s wt r σ ω) :
    (realRun C₀ pk fuel algOf s wt r σ ω).2 =
        (frzRun pk fuel s (algOf wt r) (algOf wt r) c₀ σ ω).2 ∧
      layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω =
        (Wire.encodeZkSingle (frzRun pk fuel s (algOf wt r) b c₀ σ ω).1,
          (frzRun pk fuel s (algOf wt r) b c₀ σ ω).2) ∧
      ProgFresh (frzCode pk fuel s (algOf wt r) (algOf wt r) c₀ σ) [] (List.ofFn ω) ∧
      ProgFresh (frzCode pk fuel s (algOf wt r) b c₀ σ) [] (List.ofFn ω) ∧
      (frzPre pk fuel s (algOf wt r) b c₀ σ ω).1.1.ch = c₀.stark ∧
      (frzPre pk fuel s (algOf wt r) b c₀ σ ω).2.1.indices = c₀.indices ∧
      algPartOf (frzRun pk fuel s (algOf wt r) b c₀ σ ω).1 =
        pub s.1 c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r) := by
  obtain ⟨-, -, hlayo, hab, hdb⟩ := hprem
  have fd := progFresh_proofMO_of_code pk fuel s dummy (saltsOf σ) hG.2.1
  have hsc : streamChal pk fuel dummy s.1 σ ω = c₀ :=
    (streamChal_eq_streamPrefix pk fuel dummy salts0 s.1 σ ω
      (progFresh_chalPrefix_of_proofMO pk dummy (saltsOf σ) s.1 fuel s.2 fd)).trans hc₀
  have hbl : layAlg C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω = b := by
    unfold layAlg
    rw [hsc, hb]
  have fa := progFresh_proofMO_of_code pk fuel s (algOf wt r) (saltsOf σ) hG.1
  have fb : ProgFresh (hidingSingleProofMOWith pk b (saltsOf σ) s.1 fuel s.2) []
      (List.ofFn ω) := by
    have h3 := hG.2.2
    rw [hbl] at h3
    exact progFresh_proofMO_of_code pk fuel s b (saltsOf σ) h3
  obtain ⟨hshab, hdab⟩ := hab r c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r)
  obtain ⟨hshdb, hddb⟩ := hdb c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r)
  have oa := hobsR r c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r)
  have od := hobsD c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r)
  have hrc := hrep c₀ r
  have alb := hlayo c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r)
    (logOracle (progRun (hidingSingleProofMOWith pk b (saltsOf σ) s.1 fuel s.2) []
      (List.ofFn ω)).2) (saltsOf σ)
  rw [hb] at hshab hdab hshdb hddb oa od hrc alb
  have cd := (streamChal_eq_memo pk fuel dummy s σ ω).trans hsc
  have cb := (chal_eq_of_fresh pk hddb hshdb od (saltsOf σ) s fuel _ fd fb).symm.trans cd
  have ca := (chal_eq_of_fresh pk hdab hshab oa (saltsOf σ) s fuel _ fa fb).trans cb
  have pa := (runChalOf_progRun_proofMO pk (algOf wt r) (saltsOf σ) s.1 fuel s.2 []
    (List.ofFn ω)).symm.trans ca
  have pb := (runChalOf_progRun_proofMO pk b (saltsOf σ) s.1 fuel s.2 []
    (List.ofFn ω)).symm.trans cb
  have hA : b.accs c₀.stark.beta c₀.stark.gamma =
      (algOf wt r).accs c₀.stark.beta c₀.stark.gamma := (congrArg AlgPart.accs hrc).symm
  have hO : b.opened c₀.stark = (algOf wt r).opened c₀.stark :=
    (congrArg AlgPart.opened hrc).symm
  have hF : b.finalPoly c₀.stark c₀.sched c₀.betas =
      (algOf wt r).finalPoly c₀.stark c₀.sched c₀.betas :=
    (congrArg AlgPart.finalPoly hrc).symm
  have ea := progEq_proofMO_freeze pk (algOf wt r) (saltsOf σ) s.1 fuel s.2 [] (List.ofFn ω) c₀
    _ _ _ pa rfl rfl rfl
  have eb := progEq_proofMO_freeze pk b (saltsOf σ) s.1 fuel s.2 [] (List.ofFn ω) c₀ _ _ _ pb
    hA hO hF
  have ep := progEq_chalPrefixMO_freeze pk b (saltsOf σ) s.1 fuel [] (List.ofFn ω) c₀ _ _ _ pb
    hA hO hF
  have hpre : chalOfPair ((frzPre pk fuel s (algOf wt r) b c₀ σ ω).1.1,
      (frzPre pk fuel s (algOf wt r) b c₀ σ ω).2.1) = c₀ := by
    unfold frzPre frzAlg
    rw [ep.1]
    exact pb
  refine ⟨?_, ?_, ea.2.2.2 fa, eb.2.2.2 fb, congrArg RunChal.stark hpre,
    congrArg RunChal.indices hpre, ?_⟩
  · unfold realRun frzRun frzCode frzAlg
    rw [progRun_codeK, ea.1]
  · unfold layRun frzRun frzCode frzAlg
    rw [hbl, progRun_codeK, proofK_progRun, eb.1]
  · have h7 := alb cb
    rw [proofK_progRun] at h7
    unfold frzRun frzCode frzAlg
    rw [eb.1]
    exact h7

theorem card_saltCoord_le (K : Finset (SaltCoord nF H L)) : K.card ≤ (nF + 3) * H * L := by
  refine K.card_le_univ.trans (le_of_eq ?_)
  simp only [SaltCoord, Fintype.card_prod, Fintype.card_fin, mul_assoc]

/-- **The structural half of `HiddenUnhit`** at the middle log `agreeLogP`, the hidden keys
`hidP₁`, `hidP₂` and the good event `GoodP`, with the leaf predicate `SaltLeaf` and
`U = (nF + 3) · H · L`. -/
theorem saltIdealP_agree (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (hrep : ∀ s wt, Rel s wt → LayReproducesP C₀ NumOf pk algOf toC dec V lay s.1 wt)
    (hobsR : ∀ wt r cl c v, ObsEmptyEq pk (algOf wt r) (lay cl c v))
    (hobsD : ∀ cl c v, ObsEmptyEq pk dummy (lay cl c v))
    (hgen : ∀ s wt, Rel s wt → ∀ r c,
      GenOk pk (algOf wt r) (lay s.1 c (viewAtP C₀ NumOf toC dec V s.1 wt c r)) c
        ((algOf wt r).opened c.stark) nF H L)
    (hopen : ∀ s wt, Rel s wt → ∀ r c,
      OpenedAgree pk (algOf wt r) (lay s.1 c (viewAtP C₀ NumOf toC dec V s.1 wt c r)) c nF H L) :
    SaltIdealP (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf Rel pk fuel algOf dummy toC dec V
      lay pub
      (agreeLogP C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₁ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₂ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay) ((nF + 3) * H * L) SaltLeaf := by
  classical
  intro s wt hprem r ω
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, chal0 pk fuel dummy s.1 ω = c₀ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, lay s.1 c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r) = b := ⟨_, rfl⟩
  have hgo := hgen s wt hprem.1 r c₀
  have hop := hopen s wt hprem.1 r c₀
  rw [hb] at hgo hop
  have hfr := frozen_runs (nF := nF) (H := H) (L := L) C₀ NumOf Rel pk fuel algOf dummy toC dec V
    lay pub s wt hprem (fun r' => hobsR wt r' s.1) (hobsD s.1) (hrep s wt hprem.1) r ω c₀ hc₀ b hb
  refine ⟨Finset.univ.filter fun k => treeCode (algOf wt r) c₀ k ≠ treeCode b c₀ k,
    card_saltCoord_le _, fun σ τ hg hg' => ?_⟩
  have hK : ∀ k, treeCode (algOf wt r) c₀ k = treeCode b c₀ k →
      saltAt σ k = saltAt (mixOn (Finset.univ.filter fun k =>
        treeCode (algOf wt r) c₀ k ≠ treeCode b c₀ k) σ τ) k := by
    intro k hk
    obtain ⟨t, h, j⟩ := k
    have hn : (t, h, j) ∉ Finset.univ.filter fun k =>
        treeCode (algOf wt r) c₀ k ≠ treeCode b c₀ k := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact hk
    simp only [saltAt, mixOn, hn, ↓reduceIte]
  obtain ⟨r1, l1, fa1, fb1, ch1, ix1, al1⟩ := hfr σ hg
  obtain ⟨r2, l2, fa2, fb2, -, -, al2⟩ := hfr _ hg'
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [l1, l2]
    have hres := gen_res pk fuel s (algOf wt r) b c₀ σ _ ω hgo.right fb1 fb2
    exact congrArg Wire.encodeZkSingle (hres.1 (al1.trans al2.symm)
      (hres.2.1.trans ((hop _ ch1 ix1 σ _ hK).trans hres.2.2.symm)))
  · unfold agreeLogP
    rw [r1, l1, r2, l2]
    exact agreeLog_four saltLeafKey_inj hK
      (gen_logs pk fuel s (algOf wt r) _ _ c₀ σ _ ω hgo.left fa1 fa2)
      (gen_logs pk fuel s (algOf wt r) _ _ c₀ σ _ ω hgo fa1 fb2)
      (gen_logs pk fuel s (algOf wt r) _ _ c₀ _ σ ω hgo fa2 fb1)
      (gen_logs pk fuel s (algOf wt r) _ _ c₀ σ _ ω hgo.right fb1 fb2)
  · have G5 := gen_logs pk fuel s (algOf wt r) _ _ c₀ σ σ ω hgo fa1 fb1
    have hmem : ∀ k : SaltCoord nF H L, treeCode (algOf wt r) c₀ k ≠ treeCode b c₀ k →
        k ∈ Finset.univ.filter fun k => treeCode (algOf wt r) c₀ k ≠ treeCode b c₀ k :=
      fun k hk => by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hk
    rcases hx with ⟨-, hx, hn⟩ | ⟨-, hx, hn⟩
    · unfold agreeLogP at hn
      rw [r1, l1] at hn
      rw [r1] at hx
      obtain ⟨k, hk, rfl⟩ := hidden_left G5 hx hn
      exact ⟨k, hmem k hk, saltLeaf_saltLeafKey _ _ _⟩
    · unfold agreeLogP at hn
      rw [r1, l1] at hn
      rw [l1] at hx
      obtain ⟨k, hk, rfl⟩ := hidden_right G5 hx hn
      exact ⟨k, hmem k hk, saltLeaf_saltLeafKey _ _ _⟩

/-- **`HiddenUnhit` at the form of `nizk_hidingSingle_disch`**: at the middle log `agreeLogP` and
the hidden keys `hidP₁`, `hidP₂`, with the loss `hiddenLoss Q2 Mlog ((nF + 3) · H · L)` plus
twice the freshness losses of the real, the dummy and the layout run, `Mlog` a query bound of the
real code. Besides freshness, the hypotheses are the interface of the concrete maps: the layout
reproduces the honest algebraic part (`LayReproducesP`), opened claims and final polynomials are
empty together (`ObsEmptyEq`), the frozen trees of the honest part and its layout have equal
dimensions fitting the salt table (`GenOk`), and the opened salts are read where their rows agree
(`OpenedAgree`). -/
theorem hiddenUnhit_agree (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {Q2 Mlog : ℕ} {εr εd εl : ℝ}
    (hrep : ∀ s wt, Rel s wt → LayReproducesP C₀ NumOf pk algOf toC dec V lay s.1 wt)
    (hobsR : ∀ wt r cl c v, ObsEmptyEq pk (algOf wt r) (lay cl c v))
    (hobsD : ∀ cl c v, ObsEmptyEq pk dummy (lay cl c v))
    (hgen : ∀ s wt, Rel s wt → ∀ r c,
      GenOk pk (algOf wt r) (lay s.1 c (viewAtP C₀ NumOf toC dec V s.1 wt c r)) c
        ((algOf wt r).opened c.stark) nF H L)
    (hopen : ∀ s wt, Rel s wt → ∀ r c,
      OpenedAgree pk (algOf wt r) (lay s.1 c (viewAtP C₀ NumOf toC dec V s.1 wt c r)) c nF H L)
    (hq : ∀ s wt r (σ : SaltRnd nF H L),
      (codeK pk fuel s (algOf wt r) (saltsOf σ)).QueryBound Mlog)
    (hr : RealFresh Rel C₀ pk fuel algOf nF H L B εr)
    (hd : DummyFresh Rel pk fuel dummy nF H L B εd)
    (hl : LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B εl) :
    HiddenUnhit (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf Rel pk fuel algOf dummy toC dec
      V lay pub (agreeLogP C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₁ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₂ C₀ NumOf pk fuel algOf dummy toC dec V lay) Q2
      (hiddenLoss Q2 Mlog ((nF + 3) * H * L) + 2 * (εr + εd + εl)) :=
  hiddenUnhit_agree_of_saltIdeal C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub SaltLeaf
    saltLeaf_unique (saltIdealP_agree C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub hrep
      hobsR hobsD hgen hopen) hq hr hd hl

end Runs

end Cryptix.CertiFRI.Zk.WholeProofPer

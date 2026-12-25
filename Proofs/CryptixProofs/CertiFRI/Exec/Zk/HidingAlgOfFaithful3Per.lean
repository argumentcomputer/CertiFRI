import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFaithful3
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfConcrete3Per

/-!
# The engine with a public addition is faithful to the multi-arity verifier, per-circuit widths

As for `algHonest2` (`friFaithful_honest2`): row `rr` of the codeword of round `i` of
`algHonest3` holds the values of layer `i` at the shifted points, the layers are folds plus
rescaled roll-ins, so the fold chain walks the layers (`chain_eval_gen`), given that the
verifier's reduced opening of round `j` is, at the shifted query point, the value of the level
polynomial with the public addition (`RollInsAgree3`), and that the last layer has fewer than
`D` coefficients.

* `RollInsAgree3`: the agreement of the reduced openings with the levels plus the addition;
* `chain_eval3`: the chain after round `i` is layer `i` at the shifted query point;
* `friFaithful_honest3`: **`FriFaithful`** for `algHonest3`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial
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

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR : ℕ}

section Chain

variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZkPer.Layout n w S P R) (W : AlgWidths) (D : ℕ)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

/-- The engine with the public addition, with the rescalings `recSc`. -/
noncomputable abbrev hon3 : HidingAlg :=
  algHonest3 pk C₀ numAt cl pre L W (recSc pk.pub R) D fx claimsOf wt r

/-- The levels with the public addition at the run record. -/
noncomputable abbrev top3 : Fp3Model[X] × (Fin R → Fp3Model[X]) :=
  topOf3 pk C₀ numAt L fx wt r (toCRec pk (claimsOf wt) c)

theorem frozenRound_honest3_getD (i rr s : ℕ) (hs : s < 2 ^ (pubSchedule pk.pub).getD i 1) :
    ((frozenRound (hon3 pk C₀ numAt cl pre L W D fx claimsOf wt r) c i).row rr).getD s 0 =
      eOf ((layerOf3 pk C₀ numAt L (recSc pk.pub R) fx wt r (toCRec pk (claimsOf wt) c) i).eval
          (algebraMap GoldilocksField Fp3Model
            (friPt pk.pub i (rr * 2 ^ (pubSchedule pk.pub).getD i 1 + s)))) := by
  show (honestFri3 pk C₀ numAt L (recSc pk.pub R) fx (claimsOf wt) wt r
      c.stark c.sched (betasBefore c.betas i) i rr).getD s 0 = _
  unfold honestFri3
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range (show s < 2 ^ arityAt pk.pub i from hs), Option.map_some,
    Option.getD_some]
  rw [layerOf3_betasBefore]
  rfl

theorem size_frozenRound_honest3 (i rr : ℕ) :
    ((frozenRound (hon3 pk C₀ numAt cl pre L W D fx claimsOf wt r) c i).row rr).size =
      2 ^ (pubSchedule pk.pub).getD i 1 := by
  show (honestFri3 pk C₀ numAt L (recSc pk.pub R) fx (claimsOf wt) wt r
      c.stark c.sched (betasBefore c.betas i) i rr).size = _
  simp [honestFri3, arityAt]

/-- **The verifier's reduced openings at the shifted query points are the values there of the
levels with the public addition.** -/
def RollInsAgree3 : Prop :=
  ∀ t < pk.pub.sys.fri.numQueries, ∀ j ≤ (pubSchedule pk.pub).length,
    GoldilocksExt3.toModel ((rosAt pk (hon3 pk C₀ numAt cl pre L W D fx claimsOf wt r) c t).getD
        j 0) =
      (rollAt (top3 pk C₀ numAt L fx claimsOf wt r c).2 (top3 pk C₀ numAt L fx claimsOf wt r c).1
        j).eval
        (algebraMap GoldilocksField Fp3Model (DecodeZk.ldePoint (pubLogMaxHeight pk.pub)
          (cumLogArity (pubSchedule pk.pub) j) (c.indices.getD t 0)))

/-- **The chain after round `i` is layer `i` at the shifted query point.** -/
theorem chain_eval3 (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) (hnR : (pubSchedule pk.pub).length ≤ nR)
    (hro : RollInsAgree3 pk C₀ numAt cl pre L W D fx claimsOf wt r c) {t : ℕ}
    (ht : t < pk.pub.sys.fri.numQueries) :
    ∀ i ≤ (pubSchedule pk.pub).length,
      GoldilocksExt3.toModel (chainOf pk (hon3 pk C₀ numAt cl pre L W D fx claimsOf wt r) c t
          i).1 =
        (layerOf3 pk C₀ numAt L (recSc pk.pub R) fx wt r (toCRec pk (claimsOf wt) c) i).eval
          (recT pk.pub i * ptU (pubLogMaxHeight pk.pub) (cumLogArity (pubSchedule pk.pub) i)
            (c.indices.getD t 0 >>> cumLogArity (pubSchedule pk.pub) i)) := by
  refine chain_eval_gen _ _ _ _ _ _ (recT pk.pub) _
    (Zk.mrRescale (recSc pk.pub R) (top3 pk C₀ numAt L fx claimsOf wt r c).2)
    (rollAt (top3 pk C₀ numAt L fx claimsOf wt r c).2 (top3 pk C₀ numAt L fx claimsOf wt r c).1)
    (fun i rr => (frozenRound (hon3 pk C₀ numAt cl pre L W D fx claimsOf wt r) c i).row rr)
    hn hsum hpos (recT_zero pk.pub) (fun i hi => recT_succ pk.pub hi) ?_ ?_
    (fun i hi => sibsAt_eq pk _ c ht hi) rfl ?_
    (fun i _ u => eval_mrRescale_recSc pk.pub _ _ i u) ?_
  · intro i rr s hs
    rw [frozenRound_honest3_getD pk C₀ numAt cl pre L W D fx claimsOf wt r c i rr s hs,
      toModel_eOf, friPt_alg]
  · intro i rr
    exact size_frozenRound_honest3 pk C₀ numAt cl pre L W D fx claimsOf wt r c i rr
  · intro i hi
    unfold layerOf3
    rw [Zk.mrLayer_succ]
    have hA2 : Zk.mrArity (recRs2 pk.pub
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)) i =
        2 ^ (pubSchedule pk.pub).getD i 1 := by
      unfold Zk.mrArity
      rw [recRs2_getD, ite_eq_left hi]
    have hC2 : Zk.mrChal (recRs2 pk.pub
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)) i =
        GoldilocksExt3.toModel (c.betas.getD i 0) * recT pk.pub i := by
      unfold Zk.mrChal
      rw [recRs2_getD, ite_eq_left hi, recBeta_toRec (claimsOf wt) c (by omega)]
    rw [hA2, hC2]
    unfold recCw
    rw [recBeta_toRec (claimsOf wt) c (by omega)]
  · intro j hj
    rw [hro t ht j hj, ldePoint_alg]

/-- **The engine with the public addition is faithful to the verifier** at the run challenges
`c`. -/
theorem friFaithful_honest3 (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) (hnR : (pubSchedule pk.pub).length ≤ nR)
    (hro : RollInsAgree3 pk C₀ numAt cl pre L W D fx claimsOf wt r c)
    (hdeg : (layerOf3 pk C₀ numAt L (recSc pk.pub R) fx wt r (toCRec pk (claimsOf wt) c)
      (pubSchedule pk.pub).length).natDegree < D) :
    FriFaithful pk (hon3 pk C₀ numAt cl pre L W D fx claimsOf wt r) c := by
  intro t ht
  have hch := chain_eval3 pk C₀ numAt cl pre L W D fx claimsOf wt r c hn hsum hpos hnR hro ht
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [foldChainAt_eq]
    apply PinnedWalk.goldilocksExt3_toModel_injective
    rw [hch i hi.le, frozenRound_honest3_getD pk C₀ numAt cl pre L W D fx claimsOf wt r c _ _ _
      (Nat.mod_lt _ (Nat.two_pow_pos _)), toModel_eOf, friPt_alg,
      cumLogArity_succ_getD hi, ← Exec.HonestTensor.shiftRight_eq_group]
  · rw [foldChainAt_eq]
    apply PinnedWalk.goldilocksExt3_toModel_injective
    have hQ : ((layerOf3 pk C₀ numAt L (recSc pk.pub R) fx wt r (toCRec pk (claimsOf wt) c)
        (pubSchedule pk.pub).length).comp (C (finT pk.pub) * X)).natDegree < D := by
      refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_) hdeg
      rw [coeff_comp_C_mul_X, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk), mul_zero]
    have hH : ∀ (arr : Array Ext) (e : Ext), GoldilocksExt3.toModel (horner arr e) =
        (polyOfCoeffs (arr.toList.map GoldilocksExt3.toModel)).eval
          (GoldilocksExt3.toModel e) :=
      fun arr e => Refines.horner_eq_eval goldilocksExt3_refines arr e
    have hE : ∀ d : Goldilocks, GoldilocksExt3.toModel (ExtensionOps.embed d) =
        algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod d) :=
      fun d => goldilocksExt3_fieldModel.embed d
    rw [hH, hE, hch _ le_rfl]
    show _ = (polyOfCoeffs ((honestFin3 pk C₀ numAt L (recSc pk.pub R) D fx (claimsOf wt) wt r
          c.stark c.sched c.betas).toList.map GoldilocksExt3.toModel)).eval _
    unfold honestFin3
    rw [layerOf3_recAt_betas]
    simp only [List.map_map, Function.comp_def, toModel_eOf]
    rw [polyOfCoeffs_range hQ, eval_comp, eval_mul, eval_C, eval_X, finT, cumLogArity_length]
    rfl

end Chain

end Cryptix.CertiFRI.Zk.WholeProofPer

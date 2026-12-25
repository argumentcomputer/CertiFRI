import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFixWithin
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFixDeepPer

/-!
# The levels and the weights of the fixed batch, per-circuit widths

`mem_refOps`, `fixWithin_of` and `fixCover_of` of `HidingAlgOfFixWithin.lean` for the reference
shape of the per-circuit opened values: an opening group of round `j` sits at a log degree of its
batch on level `cumLogArity sched j`; no fixed group past round `R` (`fixAtLayersB`); every fixed
group and column has a weight in the record (`fixCoverB`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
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

variable {n : ℕ} {w S : Fin n → ℕ} {P WR : ℕ} (pk : ProvingKey)
  (cl : (c : Fin n) → ColLayout (w c))
  (pre : StarkChal → Array (Array (Array Ext)))

theorem mem_refOps {j : ℕ} {o : OpeningRef}
    (ho : o ∈ refOps (S := S) (P := P) (WR := WR) pk cl pre j) :
    (∃ d ∈ (pubLogDegrees pk.pub).getD o.batch [], o.logHeight = d + pk.pub.sys.fri.logBlowup) ∧
      o.logHeight + cumLogArity (pubSchedule pk.pub) j = pubLogMaxHeight pk.pub :=
  mem_ops_of_claims pk.pub _ _ ho

/-- **No fixed opening group past round `R`**, from the layers at rounds and `fixAtLayersB`. -/
theorem fixWithin_of (hB : layersAtRoundsB pk.pub = true)
    (hfl : ZkFixedLevels.fixAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) :
    FixWithin (S := S) (P := P) (WR := WR) pk cl pre (rOf pk) := by
  intro j hj hRj o ho hb
  obtain ⟨⟨d, hd, hod⟩, hlev⟩ := mem_refOps pk cl pre ho
  rw [hb] at hd
  have hfl' : ((pubLogDegrees pk.pub).getD 3 []).all
      (fun d => (pubLayers pk.pub).any fun l => l + 1 == d) = true := hfl
  obtain ⟨l, hl, hld⟩ := List.any_eq_true.mp (List.all_eq_true.mp hfl' d hd)
  rw [beq_iff_eq] at hld
  have := le_rOf_of_layer pk hB hr hpos hj hlev hl (by omega)
  omega

/-! ## The weights of the record -/

/-- **`FixCover` from `fixCoverB`** on the reference shape. -/
theorem fixCover_of {mw mo : ℕ}
    (h : ZkFixedLevels.fixCoverB pk.pub.sys.fri.logBlowup (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub) (refShape (S := S) (P := P) (WR := WR) pk cl pre) mw mo = true) :
    FixCover (S := S) (P := P) (WR := WR) pk cl pre mw mo :=
  fun j hj oo hoo hb => cover_of_coverB h hj hoo (by rw [hb]; rfl)

end Cryptix.CertiFRI.Zk.WholeProofPer

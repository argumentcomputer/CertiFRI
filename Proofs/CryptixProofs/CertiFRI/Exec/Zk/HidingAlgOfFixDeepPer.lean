import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFixDeep
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfKeyOk3KeyPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFixSplitPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfObsPer

/-!
# The DEEP quotients of the fixed traces as a public addition, per-circuit widths

The sections `Def` and `Match` of `HidingAlgOfFixDeep.lean` for the model `HCircuitPer`: the
reference shape, opening groups and points of the per-circuit reference opened values, the
public addition `fixDeep` of the fixed traces, and its match with the fixed batch of the level
polynomial (`fixMatch`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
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

section Def

variable (pk : ProvingKey) (cl : (c : Fin n) → ColLayout (w c))
  (pre : StarkChal → Array (Array (Array Ext)))
  (fp : ℕ → List GoldilocksField[X])

/-- The claim shape of the reference opened values. -/
abbrev refShape : ClaimShape :=
  claimShape (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre))

/-- The opening groups of round `j` of the reference shape. -/
abbrev refOps (j : ℕ) : List OpeningRef :=
  levelOpenings pk.pub.sys.fri.logBlowup (refShape (S := S) (P := P) (WR := WR) pk cl pre)
    (pubLogMaxHeight pk.pub) (cumLogArity (pubSchedule pk.pub) j)

/-- The opening points of the reference opened values at `ζ = z`. -/
abbrev refPts (z : Ext) : Array Ext :=
  claimPoints (claimsOfRun pk.pub (srZ z) (zeroRef (S := S) (P := P) (WR := WR) cl pre))

/-- **The public addition of the fixed traces**: at round `j`, the sum over the fixed opening
groups of the reference shape and their columns of the batching weight of the record times the
DEEP quotient of the fixed polynomial at the opening point of `ζ`. -/
noncomputable def fixDeep (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries
    (pubLogMaxHeight pk.pub)) (j : ℕ) : Fp3Model[X] :=
  ((refOps (S := S) (P := P) (WR := WR) pk cl pre j).zipIdx.map fun oo =>
    if oo.1.batch = 3 then ∑ col ∈ Finset.range oo.1.width,
      C (x.weight oo.2 col) * deepQuot ((fp oo.1.matrix).getD col 0)
        (GoldilocksExt3.toModel
          ((refPts (S := S) (P := P) (WR := WR) pk cl pre (eOf x.zeta)).getD oo.1.pointIdx 0))
    else 0).sum

/-- **The public addition reads no folding challenge and no query index.** -/
theorem fixDeep_noFri (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries
    (pubLogMaxHeight pk.pub)) :
    fixDeep (S := S) (P := P) (WR := WR) pk cl pre fp (noFri x) =
      fixDeep (S := S) (P := P) (WR := WR) pk cl pre fp x :=
  rfl

/-- **Every fixed opening group and column of the reference shape has a weight in the record**:
the group index is below `mo` and the width at most `mw`. -/
def FixCover (mw mo : ℕ) : Prop :=
  ∀ j ≤ (pubSchedule pk.pub).length,
    ∀ oo ∈ (refOps (S := S) (P := P) (WR := WR) pk cl pre j).zipIdx, oo.1.batch = 3 →
      oo.2 < mo ∧ oo.1.width ≤ mw

/-- **No fixed opening group past round `R`.** -/
def FixWithin (R : ℕ) : Prop :=
  ∀ j ≤ (pubSchedule pk.pub).length, R < j →
    ∀ o ∈ refOps (S := S) (P := P) (WR := WR) pk cl pre j, o.batch ≠ 3

end Def

/-! ## The match of the fixed batch -/

section Match


variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (fp : ℕ → List GoldilocksField[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

theorem claimShape_hcls_ref (hpre : PreFixed pre) :
    claimShape (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c) =
      refShape (S := S) (P := P) (WR := WR) pk cl pre :=
  claimShape_of_sizes pk ((openedSizes_honestOpened C₀ numAt cl pre _ wt r _).trans
    (openedSizes_zeroOpened cl pre hpre _)) _ _

theorem claimPoints_hcls_ref (hpre : PreFixed pre) :
    claimPoints (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c) =
      refPts (S := S) (P := P) (WR := WR) pk cl pre c.stark.zeta :=
  claimPoints_of_sizes pk.pub ((openedSizes_honestOpened C₀ numAt cl pre _ wt r _).trans
    (openedSizes_zeroOpened cl pre hpre _)) rfl

/-- **The fixed batch of the level polynomial is the public addition `fixDeep`** (zero past
`R`): the hypothesis `hf` of `levelMatch3_of`. -/
theorem fixMatch (hpre : PreFixed pre)
    (hcov : FixCover (S := S) (P := P) (WR := WR) pk cl pre mw mo)
    (hR : FixWithin (S := S) (P := P) (WR := WR) pk cl pre R) :
    ∀ j ≤ (pubSchedule pk.pub).length,
      lvlPolyIf (· = 3) (colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark) c.sched
          (claimPoints (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c))
          (hops pk C₀ numAt cl pre claimsOf wt r c j) =
        if j ≤ R then fixDeep (S := S) (P := P) (WR := WR) pk cl pre fp
          (noFri (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c))
          j else 0 := by
  intro j hj
  unfold hops lvlPolyIf
  rw [claimShape_hcls_ref pk C₀ numAt cl pre claimsOf wt r c hpre,
    claimPoints_hcls_ref pk C₀ numAt cl pre claimsOf wt r c hpre]
  split_ifs with hjR
  · unfold fixDeep
    refine congrArg List.sum ?_
    refine List.map_congr_left fun oo hoo => ?_
    by_cases hb : oo.1.batch = 3
    · rw [ite_eq_left hb, ite_eq_left hb]
      obtain ⟨ho, hw⟩ := hcov j hj oo hoo hb
      refine Finset.sum_congr rfl fun col hcol => ?_
      have hc : col < mw := lt_of_lt_of_le (Finset.mem_range.mp hcol) hw
      rw [weight_toRec _ _ ho hc, colPoly3, colPolys3, ite_eq_left hb]
      show _ = _ * deepQuot _ (GoldilocksExt3.toModel ((refPts (S := S) (P := P) (WR := WR) pk
        cl pre (eOf (GoldilocksExt3.toModel c.stark.zeta))).getD oo.1.pointIdx 0))
      rw [eOf_toModel]
    · rw [ite_eq_right hb, ite_eq_right hb]
  · refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨oo, hoo, rfl⟩ := List.mem_map.mp hy
    rw [ite_eq_right (hR j hj (by omega) oo.1 (List.fst_mem_of_mem_zipIdx hoo))]

end Match

end Cryptix.CertiFRI.Zk.WholeProofPer

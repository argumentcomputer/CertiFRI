import CryptixProofs.CertiAkita.V7PhysicalCurve
import CryptixProofs.CertiAkita.V7TensorLawShape

/-!
# A single uniform fold in the physical PCS

A fold loses the distance invariant only when its new challenge
violates the joint agreement property at that fold. The bound here
is uniform over the rolled-in input and the committed word. It
concerns a fixed pre-challenge context, with no probabilistic claim
about the physical challenger.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.FoldLaw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel curveListCA_fp5)
open Oracle Oracle.MerkleRO PcsRbr
open DrawPins (Rows)
open PcsStep (Run Frame)
open TensorLaw (Geometry)
open scoped Classical

open CurveListCAProof (curveListThreshold)

variable {s : Schedule} {u : Run} {i : ℕ} {com : Rows}

/-- One arity transition of the actual two-adic input domain. -/
theorem domain (hi : i < u.P.rounds) :
    PowStep (2 ^ u.P.ldt.logArity i) (u.P.ldt.zeta i)
      (u.P.ldt.domain i) (u.P.ldt.domain (i+1)) := by
  rw [Compiled.MultiParams.ldt_logArity,Compiled.MultiParams.ldt_domain,
    Compiled.MultiParams.ldt_domain,Compiled.MultiParams.ldt_zeta,u.P.cum_succ hi]
  exact powStep_twoAdicDomain u.P.prim (u.P.logArity_pos hi)
    (u.P.cum_succ hi ▸ u.P.cum_le_n (i+1))

theorem threshold (g : Geometry u s) (hi : i < u.P.rounds) :
    (curveListThreshold (u.P.ldt.domain (i+1)).card (u.P.ldt.degree (i+1))
      ⌈s.physicalTheta * ((u.P.ldt.domain (i+1)).card : ℝ)⌉₊
      (2^u.P.ldt.logArity i+1) : ℝ) ≤ PhysicalCurve.ceiling s u.P.n := by
  have ar : u.P.logArity i = u.P.arities.getD i 1 := by
    rw [Compiled.MultiParams.logArity,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hi]
  have cast : ((2 ^ (u.P.n - u.P.cum (i+1)) : ℕ) : ℝ) =
      (2 : ℝ) ^ (u.P.n - u.P.cum (i+1)) := by push_cast; rfl
  rw [Geometry.size,Compiled.MultiParams.ldt_degree,g.degree,cast,
    Compiled.MultiParams.ldt_logArity,ar]
  exact PhysicalCurve.fold g.blowup i hi

theorem step (g : Geometry u s) (hi : i < u.P.rounds) :
    StepMCAArity (2 ^ u.P.ldt.logArity i) (u.P.ldt.zeta i)
      (u.P.ldt.domain i) (u.P.ldt.domain (i+1)) (u.P.ldt.degree (i+1))
      s.physicalTheta (RecoverPrice.foldRate s) := by
  have seed := stepMCAArity_of_curveListCA_rel curveListCA_fp5 (domain hi) _
    s.physical_range.1 s.physical_range.2 (g.rate (i+1)) s.physical_gap
    (PhysicalCurve.ceiling_nonneg s u.P.n) (threshold g hi)
  refine seed.mono_error (le_trans ?_ (PhysicalCurve.beta s _ g.height))
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Geometry.size_le u i) (sub_nonneg.mpr s.physical_range.2))
      (PhysicalCurve.lj_nonneg s))) (Nat.cast_nonneg _)

/-- The event tests one challenge. It uses no earlier or later fold
challenges, only the input at the next level and the current word. -/
def event (s : Schedule) (u : Run) (com : Rows) (i : ℕ) (x : Fp5Model) :=
  ¬ GoodChallengeArity (2 ^ u.P.ldt.logArity i) (u.P.ldt.zeta i)
    (u.P.ldt.domain i) (u.P.ldt.domain (i+1)) (u.P.ldt.degree (i+1))
    s.physicalTheta (u.input com (i+1)) (u.word com i) x

theorem rate (g : Geometry u s) (hi : i < u.P.rounds) :
    FractionLE (event s u com i) (RecoverPrice.foldRate s) := by
  unfold event
  exact fractionLE_iff_card_filter.mpr
    (MultiLdtInstance.StepMCAArityFor.card_bad_le (step g hi (u.input com (i+1))) (u.word com i))

theorem transition (old : u.pending com s.physicalTheta i) :
    ¬u.pending com s.physicalTheta (i+1) ↔ event s u com i (u.β i) := by
  change ¬u.P.ldt.Doomed _ _ _ _ (i+1) ↔ _
  rw [MultiLdtInstance.doomed_succ_iff]
  exact not_congr (and_iff_right old)

theorem occurs (bad : u.FoldMiss com s.physicalTheta) :
    ∃ i < u.P.rounds, event s u com i (u.β i) := by
  obtain ⟨j,hj,old,lost⟩ := bad
  exact ⟨j,hj,(transition old).mp lost⟩

end Cryptix.CertiAkita.V7.FoldLaw

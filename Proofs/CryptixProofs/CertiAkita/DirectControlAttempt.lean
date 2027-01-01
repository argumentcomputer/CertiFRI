import CryptixProofs.CertiAkita.DirectControlSubstitute
import CryptixProofs.CertiAkita.DirectForkBudgetLaw

/-!
# One signed retry measured on a substituted oracle

The candidate digest is uniform. A new preparation and the entire
admission reader use the corrected table. A response is retained
only when it selects the original seed and its decoded challenge
differs from the cached challenge at this position.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical
open Fork.Tail (Index width Output Replies Cache Calls Selector Accepted cacheOf cache_lane
  controllerMass pack atSeed chance fresh addr replace)
open Direct.Tail.Replay (Route)
open Fork.Tail.Budget (atom failed accepted)
open QuadField (F)

open Fork.Tail.Budget (changed_iff corrected_mass failed_sum fresh_atom)
open Fork.Tail (cache)
variable {W : Type} {a : Profile} {seed : Selector W} {P : W → Hash → Prop} {q : ℕ}
    (j : Judge a seed P q)

def keep (site : Site a) (y : Digest64) (out : Verdict a W) : Option (Reply W) :=
  match out.2 with
  | none => none
  | some v =>
    if QuadShell.draw y ≠ QuadShell.draw (site.1.2 site.2) ∧ v.1 = site.1.1 then
      some (y,out.1)
    else none

def siteAt (H : Hash) (d : Digest64) (i : Index a) : Site a := (ticket a H d,i)

theorem keep_iff (H : Hash) (d : Digest64) (i : Index a) (z : Reply W) :
    keep (siteAt H d i) z.1 (z.2,j.out z.2 (replace H d i z.1)) =
      if accepted d (atSeed seed P d) H i z then some z else none := by
  simp only [accepted,changed_iff,atSeed,Judge.out_eq]
  by_cases good : P z.2 (replace H d i z.1)
  · simp only [good,ite_true,true_and,keep,siteAt,ticket,cache]
    by_cases pass : QuadShell.draw z.1 ≠ QuadShell.draw (H (addr d i)) ∧
        seed z.2 (replace H d i z.1) = d
    · exact (ite_eq_left pass).trans (ite_eq_left pass).symm
    · exact (ite_eq_right pass).trans (ite_eq_right pass).symm
  · simp only [good,ite_false,false_and,and_false,keep]

variable [Fintype W] (C : Strategy W)

def miss (seed : Selector W) (P : W → Hash → Prop) (H : Hash) (d : Digest64) (i : Index a) :=
  1 - chance C.prover C.calls a d (atSeed seed P d) H i

def take (seed : Selector W) (P : W → Hash → Prop) (H : Hash) (d : Digest64) (i : Index a) :=
  fresh C.prover C.calls a d (atSeed seed P d) H i

theorem old_draw (H : Hash) (d : Digest64) (i : Index a) (z : Reply W)
    (f : Option (Reply W) → ℝ) :
    atom C d H i z * f (keep (siteAt H d i) z.1 (z.2,j.out z.2 (replace H d i z.1))) =
      failed C d (atSeed seed P d) H i z * f none +
      take C seed P H d i z * f (some z) := by
  rw [keep_iff,take,fresh_atom,failed]
  split <;> simp only [zero_mul,zero_add,add_zero]

theorem step_eq (H : Hash) (d : Digest64) (i : Index a) (f : Option (Reply W) → ℝ) :
    trial a (siteAt H d i) H (fun y =>
      issued j C () (replace H d i y) (f ∘ keep (siteAt H d i) y)) =
      miss C seed P H d i * f none + ∑ z, take C seed P H d i z * f (some z) := by
  have eq : (∑ z, atom C d H i z *
      f (keep (siteAt H d i) z.1 (z.2,j.out z.2 (replace H d i z.1)))) =
      miss C seed P H d i * f none + ∑ z, take C seed P H d i z * f (some z) := by
    simp only [old_draw,Finset.sum_add_distrib,← Finset.sum_mul,failed_sum,miss]
  refine Eq.trans ?_ eq
  rw [trial_run,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [issued,expect_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [atom,corrected_mass,← mul_assoc,one_div,div_eq_mul_inv,mul_comm (Fintype.card Digest64:ℝ)⁻¹]
  rfl

end Cryptix.CertiAkita.Direct.Control

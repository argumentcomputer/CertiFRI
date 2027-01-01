import CryptixProofs.CertiAkita.DirectForkAdaptive

/-!
# The anchor marginal at one signed seed

An event on the original measured work word and oracle restricts
only the anchor factor. Fresh attempts still use the original
acceptance test. Their total mass conditional on the oracle is
the same finite waiting-time sum as before the restriction.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within unrestricted delay_nonneg)
open Cryptix.CertiFRI.Oracle.Program (avg avg_mono avg_add)
open Qrom (Prover probability xor)
open scoped Classical

open Extract (anchor anchor_sum acceptAt average_accept)

open Cryptix.CertiFRI.Qrom (proj)

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P : W → Hash → Prop) (R : ℕ) (B : W → Hash → Prop)

theorem anchor_restrict (H : Hash) (w : W) :
    anchor A Q (fun v G => P v G ∧ B v G) H w =
      if B w H then anchor A Q P H w else 0 := by
  by_cases yes : B w H <;> simp [anchor,proj,yes]

theorem probability_restrict :
    probability A xor Q P =
      probability A xor Q (fun w H => P w H ∧ B w H) +
      probability A xor Q (fun w H => P w H ∧ ¬B w H) := by
  rw [← average_accept,← average_accept,← average_accept,← avg_add]
  refine congrArg avg (funext fun H => ?_)
  rw [← anchor_sum,← anchor_sum,← anchor_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [anchor_restrict,anchor_restrict]
  by_cases yes : B w H <;> simp [yes]

private theorem anchor_term (H : Hash) (t : Delays a R) (ok : count t ≤ R)
    (w : W) (zs : Replies W a) :
    (if B w H then weight A Q a d P H t w zs else 0) =
    anchor A Q (fun v G => P v G ∧ B v G) H w *
      ∏ i, ((1-chance A Q a d P H i)^(t i).val * fresh A Q a d P H i (zs i)) := by
  rw [anchor_restrict,weight,ite_eq_left ok,ite_mul,zero_mul]

theorem anchor_law :
    mass A Q a d P R (fun H w _ => B w H) =
      avg fun H => acceptAt A Q (fun w G => P w G ∧ B w G) H *
        within R (chance A Q a d P H) := by
  unfold mass within
  refine congrArg avg (funext fun H => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases fit : count t ≤ R
  · simp only [anchor_term A Q a d P R B H t fit,ite_eq_left fit]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,anchor_sum]
    unfold timeMass waitMass
    have step (i : Index a) :
        (1-chance A Q a d P H i)^(t i).val * chance A Q a d P H i =
          ∑ z, (1-chance A Q a d P H i)^(t i).val * fresh A Q a d P H i z := by
      rw [← Finset.mul_sum,fresh_sum]
    simp_rw [step]
    exact congrArg (acceptAt A Q (fun w G => P w G ∧ B w G) H * ·)
      (Fintype.prod_sum (κ:=fun _ : Index a => Digest64 × W)
        (fun i z => (1-chance A Q a d P H i)^(t i).val * fresh A Q a d P H i z)).symm
  · simp only [weight,ite_eq_right fit,ite_self,Finset.sum_const_zero,mul_zero]

private theorem wait_le (H : Hash) : within R (chance A Q a d P H) ≤ 1 := by
  let x := chance A Q a d P H
  have nn (i) : 0 ≤ x i := (chance_bounds A Q a d P H i).1
  have hi (i) : x i ≤ 1 := (chance_bounds A Q a d P H i).2
  have trim : within R x ≤ ∑ t : Delays a R, timeMass x t := by
    refine Finset.sum_le_sum fun t _ => ?_
    split
    · exact le_rfl
    · exact delay_nonneg x nn hi t
  apply trim.trans
  rw [unrestricted]
  exact Finset.prod_le_one₀ (fun i _ =>
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hi i)) (sub_le_self _ (nn i))))
    (fun i _ => sub_le_self _ (pow_nonneg (sub_nonneg.mpr (hi i)) _))

theorem anchor_upper :
    mass A Q a d P R (fun H w _ => B w H) ≤
      probability A xor Q (fun w H => P w H ∧ B w H) := by
  rw [anchor_law,← average_accept]
  exact avg_mono fun H => mul_le_of_le_one_right (Extract.bounds ..).1
    (wait_le A Q a d P R H)

end Cryptix.CertiAkita.Direct.Fork.Tail

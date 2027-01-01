import CryptixProofs.CertiAkita.DirectControlWaitLaw
import CryptixProofs.CertiAkita.DirectControlWaitTable
import CryptixProofs.CertiAkita.DirectForkOutput

/-!
# Sequential weight of a prescribed packed-tail controller output

The measured anchor selects the seed before any retries. At a
coordinate the miss factor sums all failed attempts. The take
factor is the exact mass of the specified digest and work word,
including the repeated-seed and changed-shell checks. The same
remaining budget is passed through every subsequent coordinate.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Shallow.ShellAdvantage.Shared (Delays count)

open LinkDigest (Space)
open TraceLine (Hash)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Qrom (proj)
open Qrom (Prover)
open Fork.Tail (Selector Replies atSeed chance fresh controllerMass selectedWeight)

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)
    (H : Hash) (w : W) (zs : Replies W a)

theorem anchor_selected :
    Extract.anchor A Q (atSeed seed P (seed w H)) H w = Extract.anchor A Q P H w := by
  by_cases hit : P w H
  · have both : atSeed seed P (seed w H) w H := ⟨hit,rfl⟩
    simp only [Extract.anchor,proj,ite_eq_left both,ite_eq_left hit]
  · have neither : ¬atSeed seed P (seed w H) w H := fun h => hit h.1
    simp only [Extract.anchor,proj,ite_eq_right neither,ite_eq_right hit]

theorem controller_wait :
    controllerMass A Q a seed P R H w zs =
      Extract.anchor A Q P H w *
        wait (fun i => 1 - chance A Q a (seed w H) (atSeed seed P (seed w H)) H i)
          (fun i => fresh A Q a (seed w H) (atSeed seed P (seed w H)) H i (zs i)) R := by
  rw [controllerMass,wait_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [selectedWeight,Fork.Tail.weight,anchor_selected,mul_ite,mul_zero]

theorem controller_short (short : R < Fork.Tail.width a) :
    controllerMass A Q a seed P R H w zs = 0 := by
  rw [controller_wait,wait_short _ _ short,mul_zero]

theorem controller_table :
    controllerMass A Q a seed P R H w zs =
      Extract.anchor A Q P H w *
        (waitTable (fun i => 1 - chance A Q a (seed w H) (atSeed seed P (seed w H)) H i)
          (fun i => fresh A Q a (seed w H) (atSeed seed P (seed w H)) H i (zs i)) R).get 0 := by
  rw [waitTable_eq,controller_wait]

theorem controller_exact :
    controllerMass A Q a seed P (Fork.Tail.width a) H w zs =
      Extract.anchor A Q P H w *
        ∏ i, fresh A Q a (seed w H) (atSeed seed P (seed w H)) H i (zs i) := by
  rw [controller_wait,wait_exact]

theorem controller_total :
    (∑ z : Replies W a, controllerMass A Q a seed P R H w z) =
      Extract.anchor A Q P H w *
        Shallow.ShellAdvantage.Shared.within R
          (chance A Q a (seed w H) (atSeed seed P (seed w H)) H) := by
  let d := seed w H
  let p := atSeed seed P d
  let q := chance A Q a d p H
  have law := wait_marginal (fun i => 1-q i) (fresh A Q a d p H) R
  simp only [Fork.Tail.fresh_sum] at law
  simp only [controller_wait,← Finset.mul_sum]
  exact congrArg (Extract.anchor A Q P H w * ·) (law.trans (wait_within q R))

end Cryptix.CertiAkita.Direct.Control

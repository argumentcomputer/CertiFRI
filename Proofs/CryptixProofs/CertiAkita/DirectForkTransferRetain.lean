import CryptixProofs.CertiAkita.DirectForkTransferEvent

/-!
# Exact clean-family mass under the original stopping rule

A marked retained reply removes the family. It never creates
another attempt. Thus the waiting factor uses the full acceptance
rate, and only the final reply in each lane uses the clean rate.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within exposure)
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_zero)
open Qrom (Prover probability xor)
open scoped Classical

open Shallow.ShellJoint (fiber)
open Shallow.ShellAdvantage.Shared
  (occupation average_fiber spent spent_geometric exchange_sum unrestricted delay_nonneg)
open Shallow.ShellTicket (avg_scale)
open Extract.Tree (spent_nn limited lost_mass usable)
open Extract (anchor acceptAt)

namespace Transfer

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P bad : W → Hash → Prop) (H : Hash)

variable {R : ℕ} (t : Delays a R) (w : W) (zs : Replies W a)

def retained :=
  if count t ≤ R then anchor A Q (clean P bad) H w *
    ∏ i, ((1-chance A Q a d P H i)^(t i).val * fresh A Q a d (clean P bad) H i (zs i))
  else 0

theorem retained_partition :
    (if anyBad bad d H w zs then weight A Q a d P H t w zs else 0) +
      retained A Q a d P bad H t w zs = weight A Q a d P H t w zs := by
  by_cases fit : count t ≤ R
  · rw [retained,ite_eq_left fit,anchor_clean]
    by_cases mark : anyBad bad d H w zs
    · rw [ite_eq_left mark]
      rcases mark with base|⟨i,hit⟩
      · rw [ite_eq_left base,zero_mul,add_zero]
      · have zero : (∏ j, ((1-chance A Q a d P H j)^(t j).val *
            fresh A Q a d (clean P bad) H j (zs j))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          rw [fresh_clean,ite_eq_left hit,mul_zero]
        rw [zero,mul_zero,add_zero]
    · have base : ¬bad w H := fun hit => mark (.inl hit)
      have same (i) : fresh A Q a d (clean P bad) H i (zs i) = fresh A Q a d P H i (zs i) := by
        rw [fresh_clean,ite_eq_right (fun hit => mark (.inr ⟨i,hit⟩))]
      rw [ite_eq_right mark,zero_add,ite_eq_right base,weight,ite_eq_left fit]
      simp only [same]
  · simp only [retained,weight,ite_eq_right fit,ite_self,add_zero]

theorem retained_sum (R : ℕ) :
    (∑ t : Delays a R, ∑ w, ∑ zs, retained A Q a d P bad H t w zs) =
      acceptAt A Q (clean P bad) H *
        limited (chance A Q a d P H) (chance A Q a d (clean P bad) H) R := by
  rw [limited,Finset.mul_sum]
  refine Finset.sum_congr rfl fun delay _ => ?_
  by_cases fit : count delay ≤ R
  · simp only [retained,ite_eq_left fit]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,Extract.anchor_sum]
    unfold usable
    have step (i : Index a) :
        (1-chance A Q a d P H i)^(delay i).val * chance A Q a d (clean P bad) H i =
          ∑ z, (1-chance A Q a d P H i)^(delay i).val *
            fresh A Q a d (clean P bad) H i z := by
      rw [← Finset.mul_sum,fresh_sum]
    simp_rw [step]
    exact congrArg (acceptAt A Q (clean P bad) H * ·)
      (Fintype.prod_sum (κ := fun _ : Index a => Digest64 × W)
        (fun i z => (1-chance A Q a d P H i)^(delay i).val *
          fresh A Q a d (clean P bad) H i z)).symm
  · simp only [retained,ite_eq_right fit,Finset.sum_const_zero,mul_zero]

def kept (R : ℕ) :=
  avg fun G => acceptAt A Q (clean P bad) G *
    limited (chance A Q a d P G) (chance A Q a d (clean P bad) G) R

theorem partition (R : ℕ) :
    mass A Q a d P R (anyBad bad d) + kept A Q a d P bad R = neighbors A Q a d P R := by
  rw [mass,kept,← avg_add,law]
  refine congrArg avg (funext fun G => ?_)
  rw [← retained_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun delay _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun anchorWord _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun replies _ =>
    retained_partition A Q a d P bad G delay anchorWord replies

end Transfer
end Cryptix.CertiAkita.Direct.Fork.Tail

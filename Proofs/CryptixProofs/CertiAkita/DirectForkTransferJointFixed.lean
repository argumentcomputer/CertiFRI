import CryptixProofs.CertiAkita.DirectForkTransferFixed

/-!
# A single repeated-draw allowance for retries and missing events

Compare the exact clean-family law to a stricter stopping rule
that also stops after an accepted unchanged draw. That rule uses
the full fiber hazard and permits the shared-budget swap estimate.
The resulting bound pays just once for the repeated-draw loss.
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

private theorem earlier {m : ℕ} (q f v : Fin m → ℝ)
    (nv : ∀ i, 0 ≤ v i) (le : ∀ i, q i ≤ f i) (hi : ∀ i, f i ≤ 1) (R : ℕ) :
    limited f v R ≤ limited q v R := by
  unfold limited
  refine Finset.sum_le_sum fun t _ => ?_
  split
  · unfold usable
    exact Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr (hi i)) _) (nv i))
      (fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (sub_nonneg.mpr (hi i)) (sub_le_sub_left (le i) 1) _) (nv i))
  · exact le_rfl

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P bad : W → Hash → Prop) (H : Hash)

def full (i : Index a) := fiber (acceptAt A Q P) (addr d i) H

theorem full_le (i : Index a) : full A Q a d P H i ≤ 1 :=
  (avg_mono fun y => (Extract.bounds A Q P (replace H d i y)).2).trans (avg_const 1).le

theorem le_full (i : Index a) : chance A Q a d P H i ≤ full A Q a d P H i := by
  rw [full,fiber,chance]
  refine avg_mono fun y => ?_
  split
  · exact (Extract.bounds ..).1
  · exact le_rfl

theorem good_le : acceptAt A Q (clean P bad) H ≤ acceptAt A Q P H := by
  rw [accept_partition A Q P bad H]
  exact le_add_of_nonneg_right (Extract.bounds ..).1

theorem paid_deficit :
    (avg fun G => acceptAt A Q P G - acceptAt A Q (clean P bad) G) =
      probability A xor Q (marked P bad) := by
  rw [← Extract.average_accept]
  refine congrArg avg (funext fun G => ?_)
  rw [accept_partition A Q P bad G,add_sub_cancel_left]

def stricter (R : ℕ) :=
  avg fun G => acceptAt A Q (clean P bad) G *
    limited (full A Q a d P G) (chance A Q a d (clean P bad) G) R

theorem stricter_le (R : ℕ) : stricter A Q a d P bad R ≤ kept A Q a d P bad R := by
  unfold stricter kept
  exact avg_mono fun G => mul_le_mul_of_nonneg_left
    (earlier _ _ _ (fun i => (chance_bounds A Q a d (clean P bad) G i).1)
      (le_full A Q a d P G) (full_le A Q a d P G) R) (Extract.bounds ..).1

theorem clean_kept (R : ℕ) :
    mass A Q a d P R (fun H w zs => ¬anyBad bad d H w zs) = kept A Q a d P bad R := by
  have eq := partition A Q a d P bad R
  rw [split_mass A Q a d P R (anyBad bad d)] at eq
  exact (add_left_cancel eq).symm

theorem joint_fixed (R : ℕ) (pos : 0 < R) :
    probability A xor Q P ≤ mass A Q a d P R (fun G w zs => ¬anyBad bad d G w zs) +
      ((width a : ℝ)+1) * probability A xor Q (marked P bad) +
      (Extract.loss + 1/(R:ℝ)) * occupied A Q a d P := by
  have event (G : Hash) := Extract.Tree.weighted_delay
    (full A Q a d P G) (chance A Q a d (clean P bad) G)
    (fun i => (chance_bounds A Q a d (clean P bad) G i).1)
    (fun i => (chance_good_le A Q a d P bad G i).trans (le_full A Q a d P G i))
    (full_le A Q a d P G) R (acceptAt A Q P G) (acceptAt A Q (clean P bad) G)
    (Extract.bounds ..).1 (good_le A Q P bad G) pos
  have part := avg_mono event
  rw [avg_add,avg_add,exchange_sum,Extract.average_accept,paid_deficit] at part
  have each := Finset.sum_le_sum (s:=Finset.univ) fun i : Index a => fun _ =>
    Extract.Tree.swap (acceptAt A Q P) (acceptAt A Q (clean P bad))
      (fun G => chance A Q a d (clean P bad) G i) (addr d i) R
      (fun G => (Extract.bounds ..).1) (good_le A Q P bad) (fun G => (Extract.bounds ..).2)
      (fun G => discard A Q a d (clean P bad) G i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,paid_deficit,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at each
  rw [clean_kept]
  have combine (k b c m : ℝ) :
      k+b+(c+m*b) = k+(m+1)*b+c := by ring
  refine part.trans ?_
  rw [← combine]
  exact add_le_add (add_le_add (stricter_le A Q a d P bad R) le_rfl) each

end Transfer
end Cryptix.CertiAkita.Direct.Fork.Tail

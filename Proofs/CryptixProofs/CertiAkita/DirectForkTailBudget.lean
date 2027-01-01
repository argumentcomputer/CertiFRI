import CryptixProofs.CertiAkita.DirectForkTailAddress

/-!
# One total retry budget for the PLane03 neighbor family

Fix a profile, a 64-byte seed and an acceptance predicate. Each
attempt changes one digest and starts another copy of the prover.
The loss for drawing the anchor's decoded shell again is charged
at the proved 267-bit rate. The active-coordinate charge can be
used directly or bounded by the exact number of live blocks.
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
open Shallow.ShellAdvantage.Shared (joint_lower exposure_le unrestricted delay_nonneg)

theorem loss_eq : Extract.loss = (1:ℝ)/2^267 := rfl

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P : W → Hash → Prop)

def chance (H : Hash) (i : Index a) :=
  avg fun y : Digest64 =>
    if QuadShell.draw y = QuadShell.draw (H (addr d i)) then 0
    else Extract.acceptAt A Q P (replace H d i y)

theorem chance_bounds (H : Hash) (i : Index a) :
    0 ≤ chance A Q a d P H i ∧ chance A Q a d P H i ≤ 1 := by
  unfold chance
  constructor
  · refine avg_zero.symm.le.trans (avg_mono fun y => ?_)
    split
    · exact le_rfl
    · exact (Extract.bounds ..).1
  · refine (avg_mono fun y => ?_).trans (avg_const 1).le
    split
    · exact zero_le_one
    · exact (Extract.bounds ..).2

theorem discard (H : Hash) (i : Index a) :
    fiber (Extract.acceptAt A Q P) (addr d i) H ≤ chance A Q a d P H i + Extract.loss := by
  refine le_trans ?_ (add_le_add le_rfl (Extract.rare (H (addr d i))))
  rw [fiber,chance,← avg_add]
  refine avg_mono fun y => ?_
  split
  · rw [zero_add]
    exact (Extract.bounds ..).2
  · rw [add_zero]
    exact le_rfl

def occupied := exposure (Extract.acceptAt A Q P) (addr (a:=a) d)

def neighbors (R : ℕ) :=
  avg fun H => Extract.acceptAt A Q P H * within R (chance A Q a d P H)

theorem shared (R : ℕ) :
    (R:ℝ) * probability A xor Q P ≤
      R * neighbors A Q a d P R + (1 + R * Extract.loss) * occupied A Q a d P := by
  rw [← Extract.average_accept]
  refine joint_lower (Extract.acceptAt A Q P) (addr (a:=a) d) (chance A Q a d P)
    Extract.loss R ?_ ?_ ?_ ?_
  · exact fun H => (Extract.bounds A Q P H).1
  · exact chance_bounds A Q a d P
  · exact discard A Q a d P
  · unfold Extract.loss
    positivity

theorem upper : occupied A Q a d P ≤ width a := exposure_le _ _

theorem finite (R : ℕ) (pos : 0 < R) :
    probability A xor Q P ≤ neighbors A Q a d P R +
      (Extract.loss + 1/(R:ℝ)) * occupied A Q a d P := by
  have rp : (0:ℝ) < R := Nat.cast_pos.mpr pos
  have div : (R:ℝ) * (1/R) = 1 := by field_simp
  apply le_of_mul_le_mul_left _ rp
  rw [mul_add,← mul_assoc (R:ℝ) (Extract.loss + 1/R),mul_add (R:ℝ) Extract.loss,
    div,add_comm _ (1:ℝ)]
  exact shared A Q a d P R

theorem finite_width (R : ℕ) (pos : 0 < R) :
    probability A xor Q P ≤ neighbors A Q a d P R + (1/2^267 + 1/(R:ℝ)) * width a := by
  rw [← loss_eq]
  exact (finite A Q a d P R pos).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (upper A Q a d P) (add_nonneg Extract.loss_pos.le (by positivity))))

theorem neighbors_le (R : ℕ) : neighbors A Q a d P R ≤ probability A xor Q P := by
  rw [← Extract.average_accept,neighbors]
  refine avg_mono fun H => ?_
  let x := chance A Q a d P H
  have nn (i) : 0 ≤ x i := (chance_bounds A Q a d P H i).1
  have hi (i) : x i ≤ 1 := (chance_bounds A Q a d P H i).2
  refine mul_le_of_le_one_right (Extract.bounds ..).1 ?_
  have trim : within R x ≤ ∑ w : Delays a R, timeMass x w := by
    refine Finset.sum_le_sum fun w _ => ?_
    split
    · exact le_rfl
    · exact delay_nonneg x nn hi w
  apply trim.trans
  rw [unrestricted]
  exact Finset.prod_le_one₀ (fun i _ =>
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hi i)) (sub_le_self _ (nn i))))
    (fun i _ => sub_le_self _ (pow_nonneg (sub_nonneg.mpr (hi i)) _))

end Cryptix.CertiAkita.Direct.Fork.Tail

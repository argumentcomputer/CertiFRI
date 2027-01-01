import CryptixProofs.CertiAkita.DirectTailSignBound
import CryptixProofs.CertiAkita.DirectPairSound

/-!
# Choosing the tail carrier table from measured outcomes

The visible key retains the complement of PLane03 and the selected
seed. An eligible outcome either disagrees with the mode at that
key or uses the same problem as the single-lane prediction bound.
Only disagreement enters the two-sample term. No implementation
of a decoder or of conditional sampling is presumed here.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open QuadShell (Challenge)
open SignedMask (Problem Register)
open scoped Classical

open ExtractRegistry (World Samples born mass marginal born_nonneg)
open Product.Physical

structure Selection (W : Type) where
  seed : W → Hash → Digest64
  read : World W → Problem
  eligible : World W → Prop

namespace Selection

variable {W : Type} (S : Selection W)

def key (ω : World W) := (rest ω.1,S.seed ω.2.2.2 (rest ω.1))

def Charged (ω : World W) :=
  S.eligible ω ∧ (S.read ω).saved ≠ (S.read ω).actual ∧ Folded (S.read ω) (S.key ω).2 ω.1

def D (a b : World W) := S.eligible a ∧ S.eligible b ∧ S.read a ≠ S.read b

variable [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)

def samples : Samples (World W) (Hash × Digest64) Problem where
  mass ω := if S.eligible ω then born A Q ω else 0
  nonneg ω := by split <;> first | exact born_nonneg .. | exact le_rfl
  key := S.key
  read := S.read

local instance : Inhabited Problem := ⟨Product.Physical.empty⟩

def registry : Register := fun G d => (S.samples A Q).mode (G,d)

def predicted (w : W) (G : Hash) := Bad (S.registry A Q) (S.seed w (rest G)) G

theorem predicted_bound :
    probability A xor Q (S.predicted A Q) ≤ QuadLane.price Q :=
  bad_bound (S.registry A Q) S.seed A Q

theorem charge_le (ω : World W) :
    (if S.Charged ω then born A Q ω else 0) ≤
      (S.samples A Q).charge ω +
        if S.predicted A Q ω.2.2.2 ω.1 then born A Q ω else 0 := by
  let M := S.samples A Q
  have left := M.charge_nonneg ω
  have right : 0 ≤ (if S.predicted A Q ω.2.2.2 ω.1 then born A Q ω else 0) := by
    split <;> first | exact born_nonneg .. | exact le_rfl
  split
  · next ok =>
    by_cases same : M.read ω = M.mode (M.key ω)
    · have hit : S.predicted A Q ω.2.2.2 ω.1 := by
        change (M.mode (M.key ω)).saved ≠ (M.mode (M.key ω)).actual ∧
          Folded (M.mode (M.key ω)) (S.key ω).2 ω.1
        rw [← same]
        exact ok.2
      rw [ite_eq_left hit]
      exact le_add_of_nonneg_left left
    · rw [Samples.charge_ne _ _ same]
      exact (show born A Q ω = M.mass ω from (ite_eq_left ok.1).symm).le.trans
        (le_add_of_nonneg_right right)
  · exact add_nonneg left right

theorem measured :
    mass A Q S.Charged ≤ (S.samples A Q).pairLoss + QuadLane.price Q := by
  refine le_trans ?_ (add_le_add (S.samples A Q).loss_le (S.predicted_bound A Q))
  rw [marginal,Samples.loss,mass,mass,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ => S.charge_le A Q ω

theorem conditional :
    (S.samples A Q).pairLoss = Refresh.conditional (S.samples A Q) S.D := by
  unfold Samples.pairLoss Refresh.conditional
  refine Finset.sum_congr rfl fun k _ => ?_
  apply congrArg (· / (S.samples A Q).total k)
  rw [Samples.disagree,Refresh.numerator]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Samples.miss,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases left : S.eligible a <;> by_cases right : S.eligible b
  · by_cases same : S.read a = S.read b
    · simp [samples,D,left,right,same]
    · simp [samples,D,left,right,same,Ne.symm same]
  · simp [samples,D,left,right]
  · simp [samples,D,left,right]
  · simp [samples,D,left,right]

theorem aligned : Refresh.Aligned region (S.samples A Q) := fun _ => rfl

def overlap := Pair.Overlap.spread region (S.samples A Q) S.D

def fresh := Refresh.fresh region (S.samples A Q) S.D

theorem overlap_bound {rate : ℝ} (upper : S.fresh A Q ≤ rate) :
    (S.samples A Q).pairLoss ≤ Real.sqrt (S.overlap A Q * rate) := by
  rw [S.conditional]
  exact Pair.Overlap.bound region _ _ (S.aligned A Q) upper

theorem cutoff {rate t : ℝ} (positive : 0 < t) (upper : S.fresh A Q ≤ rate) :
    (S.samples A Q).pairLoss ≤ Refresh.rare region (S.samples A Q) t + rate/t := by
  rw [S.conditional]
  exact (Refresh.cap region _ _ (S.aligned A Q) t positive).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right upper positive.le))

theorem measured_overlap {rate : ℝ} (upper : S.fresh A Q ≤ rate) :
    mass A Q S.Charged ≤ Real.sqrt (S.overlap A Q * rate) + QuadLane.price Q :=
  (S.measured A Q).trans (add_le_add (S.overlap_bound A Q upper) le_rfl)

end Selection
end Cryptix.CertiAkita.Direct.Tail.Sign

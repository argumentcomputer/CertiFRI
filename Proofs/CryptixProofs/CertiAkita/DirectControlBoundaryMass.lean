import CryptixProofs.CertiAkita.DirectControlBoundaryWait

/-!
# Budget sensitivity for a retained transcript

The monotonicity is pointwise in the original oracle, anchor and
retained work words. Fresh attempts reject an unchanged challenge.
Its positive probability implies a strictly positive miss rate, so
every already positive transcript gains mass from a further attempt.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count Delays within)
open Fork.Tail (width Index Replies Selector Output Accepted pack atSeed chance chance_bounds fresh
  controllerMass selectedMass SelectedEvent by_label)
open Qrom (xor Prover probability)
open Cryptix.CertiFRI.Oracle.Program (avg avg_mono)
open scoped Classical

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop)
    (H : Hash) (w : W) (zs : Replies W a)

private theorem fresh_nn (i : Index a) :
    0 ≤ fresh A Q a (seed w H) (atSeed seed P (seed w H)) H i (zs i) := by
  unfold fresh
  split
  · exact le_rfl
  · exact div_nonneg (Extract.anchor_nn ..) (Nat.cast_nonneg _)

theorem controller_mono :
    Monotone (fun R => controllerMass A Q a seed P R H w zs) := by
  intro R T le
  dsimp only
  rw [controller_wait,controller_wait]
  let rate := chance A Q a (seed w H) (atSeed seed P (seed w H)) H
  have nm : ∀ i, 0 ≤ 1-rate i := fun i => sub_nonneg.mpr (chance_bounds ..).2
  exact mul_le_mul_of_nonneg_left
    (wait_mono (fun i => 1-rate i) _ nm (fresh_nn A Q a seed P H w zs) le)
    (Extract.anchor_nn A Q P H w)

theorem controller_positive_iff (R : ℕ) :
    0 < controllerMass A Q a seed P R H w zs ↔
      0 < Extract.anchor A Q P H w ∧ width a ≤ R ∧
      ∀ i, 0 < fresh A Q a (seed w H) (atSeed seed P (seed w H)) H i (zs i) := by
  let miss := fun i => 1 - chance A Q a (seed w H) (atSeed seed P (seed w H)) H i
  let take := fun i => fresh A Q a (seed w H) (atSeed seed P (seed w H)) H i (zs i)
  have nm : ∀ i, 0 ≤ miss i := fun i => sub_nonneg.mpr (chance_bounds ..).2
  have nt : ∀ i, 0 ≤ take i := fresh_nn A Q a seed P H w zs
  rw [controller_wait,← wait_positive_iff miss take R nm nt]
  constructor
  · intro pos
    exact ⟨lt_of_le_of_ne (Extract.anchor_nn ..) (left_ne_zero_of_mul pos.ne').symm,
      lt_of_le_of_ne (wait_nonneg miss take R nm nt) (right_ne_zero_of_mul pos.ne').symm⟩
  · exact fun h => mul_pos h.1 h.2

private theorem positive_miss (x : ℝ) (small : x < 1) : 0 < 1-x :=
  sub_pos.mpr small

theorem controller_strict (R : ℕ) (live : 0 < controllerMass A Q a seed P R H w zs) :
    controllerMass A Q a seed P R H w zs < controllerMass A Q a seed P (R+1) H w zs := by
  obtain ⟨anchor,fit,steps⟩ := (controller_positive_iff A Q a seed P H w zs R).mp live
  rw [controller_wait,controller_wait]
  let rate := chance A Q a (seed w H) (atSeed seed P (seed w H)) H
  have small (i : Index a) : rate i < 1 := by
    unfold rate
    with_reducible exact Fork.Tail.chance_lt_one A Q a (seed w H) (atSeed seed P (seed w H)) H i
  have pos (i : Index a) : 0 < 1-rate i := by
    with_reducible exact positive_miss (rate i) (small i)
  with_reducible
    exact mul_lt_mul_of_pos_left
      (wait_strict (fun i => 1-rate i)
        (fun i => fresh A Q a (seed w H) (atSeed seed P (seed w H)) H i (zs i)) R
        (Fork.Tail.live_width a).1 (fit.trans (Nat.le_succ _)) pos steps) anchor

theorem controller_total_wait (R : ℕ) :
    (∑ z : Replies W a, controllerMass A Q a seed P R H w z) =
      let rate := chance A Q a (seed w H) (atSeed seed P (seed w H)) H
      Extract.anchor A Q P H w * wait (fun i => 1-rate i) rate R := by
  rw [controller_total]
  dsimp only
  rw [wait_within]

theorem controller_total_short {R : ℕ} (short : R < width a) :
    (∑ z : Replies W a, controllerMass A Q a seed P R H w z) = 0 :=
  Finset.sum_eq_zero fun z _ => controller_short A Q a seed P R H w z short

theorem controller_total_exact :
    (∑ z : Replies W a, controllerMass A Q a seed P (width a) H w z) =
      Extract.anchor A Q P H w *
        ∏ i, chance A Q a (seed w H) (atSeed seed P (seed w H)) H i := by
  rw [controller_total_wait]
  dsimp only
  rw [wait_exact]

theorem controller_total_one_extra :
    (∑ z : Replies W a, controllerMass A Q a seed P (width a + 1) H w z) =
      let rate := chance A Q a (seed w H) (atSeed seed P (seed w H)) H
      Extract.anchor A Q P H w * ((1 + ∑ i, (1-rate i)) * ∏ i, rate i) := by
  rw [controller_total_wait]
  dsimp only
  rw [wait_one_extra]

theorem selectedMass_mono (event : SelectedEvent W a) :
    Monotone (fun R => selectedMass A Q a seed P R event) := by
  intro R T le
  dsimp only
  rw [by_label,by_label]
  refine avg_mono fun G => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun replies _ => ?_
  split
  · exact controller_mono A Q a seed P G i replies le
  · exact le_rfl

end Cryptix.CertiAkita.Direct.Control

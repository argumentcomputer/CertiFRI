import CryptixProofs.CertiAkita.ShellAdvantageDraw

/-!
# The law of a retained neighbor at every coordinate

The counts use a geometric series for the first success among fresh
preparations. Conditional on the original table and the actual
selected parent, the preparations for different coordinates are
independent. All coordinates retain the same original response.
The original packet's Born mass occurs exactly once.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint
open Cryptix.CertiFRI.Oracle.Program

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W)
  (v : Site p) (H : ShellTicket.Table p) (i : Fin (F.rows v).m)

abbrev Neighbors := Fin (F.rows v).m → Draw p W

def first (z : Draw p W) : ℕ → ℝ
  | 0 => 0
  | R+1 => kept F v H i z + (1 - chance F v H i) * first z R

def mass (R : ℕ) (w : Packet p W) (z : Neighbors F v) :=
  anchor F v H w * ∏ j, first F v H j (z j) R

def obtained (R : ℕ) := ∑ w, ∑ z, mass F v H R w z

def probability (R : ℕ) := avg fun G => obtained F v G R

theorem first_nonneg (z : Draw p W) (R : ℕ) : 0 ≤ first F v H i z R := by
  induction R with
  | zero => exact le_rfl
  | succ R ih =>
    rw [first]
    exact add_nonneg (kept_nonneg ..)
      (mul_nonneg (sub_nonneg.mpr (chance_bounds ..).2) ih)

theorem first_sum (R : ℕ) : (∑ z, first F v H i z R) = 1-(1-chance F v H i)^R := by
  induction R with
  | zero => simp only [first,Finset.sum_const_zero,pow_zero,sub_self]
  | succ R ih =>
    simp only [first,Finset.sum_add_distrib,←Finset.mul_sum,ih,pow_succ]
    change chance F v H i + _ = _
    ring

theorem first_ne {R : ℕ} {z : Draw p W} (nz : first F v H i z R ≠ 0) :
    kept F v H i z ≠ 0 := by
  intro zero
  apply nz
  clear nz
  induction R with
  | zero => rfl
  | succ R ih => rw [first,zero,ih,mul_zero,add_zero]

theorem mass_nonneg (R : ℕ) (w : Packet p W) (z : Neighbors F v) :
    0 ≤ mass F v H R w z :=
  mul_nonneg (anchor_nonneg ..) (Finset.prod_nonneg (fun _ _ => first_nonneg ..))

theorem support {R : ℕ} {w : Packet p W} {z : Neighbors F v}
    (nz : mass F v H R w z ≠ 0) :
    anchor F v H w ≠ 0 ∧ ∀ j, kept F v H j (z j) ≠ 0 :=
  ⟨left_ne_zero_of_mul nz,fun j => first_ne F v H j (R := R) fun zero =>
    right_ne_zero_of_mul nz (Finset.prod_eq_zero (Finset.mem_univ j) zero)⟩

theorem law (R : ℕ) :
    obtained F v H R = F.indexed.acceptAt v H *
      ∏ j, (1-(1-chance F v H j)^R) := by
  unfold obtained mass
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul,anchor_sum]
  congr 1
  simp_rw [←first_sum]
  exact (Fintype.prod_sum (κ := fun _ : Fin (F.rows v).m => Draw p W)
    (fun j y => first F v H j y R)).symm

theorem obtained_bounds (R : ℕ) : 0 ≤ obtained F v H R ∧
    obtained F v H R ≤ F.indexed.acceptAt v H := by
  refine ⟨Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mass_nonneg ..)),?_⟩
  rw [law]
  refine mul_le_of_le_one_right (F.indexed.accept_bounds v H).1
    (Finset.prod_le_one₀ (fun j _ => ?_) (fun j _ => ?_))
  · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (chance_bounds ..).2)
      (sub_le_self _ (chance_bounds ..).1))
  · exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr (chance_bounds ..).2) _)

theorem probability_bounds (R : ℕ) :
    0 ≤ probability F v R ∧ probability F v R ≤ F.indexed.acceptance v := by
  rw [Machine.accept_law]
  exact ⟨avg_zero.symm.le.trans (avg_mono (fun G => (obtained_bounds F v G R).1)),
    avg_mono (fun G => (obtained_bounds F v G R).2)⟩

end Cryptix.CertiAkita.Shallow.ShellAdvantage

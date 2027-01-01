import CryptixProofs.CertiAkita.DirectForkAdaptiveRecovery
import CryptixProofs.CertiAkita.DirectForkAdaptiveCharge

/-!
# Measured packed-tail recovery with an adaptive seed

Only occupied fibers are summed over seeds in the retry allowance.
A bound on that sum and a bound on incompatible-family mass give
a quantitative recovery bound. A strictly positive deficit produces
an actual supported family whose seed agrees at all its neighbors.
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

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)

theorem selected_tape (h : Direct.Tail.Header) (H : Hash) (t : Delays h.a R)
    (w : W) (zs : Replies W h.a)
    (nz : selectedWeight A Q h.a seed P R H t w zs ≠ 0)
    (key : Direct.Tail.seedFrom H h = seed w H) (i : Index h.a) :
    let G := replace H (seed w H) i (zs i).1
    Direct.Tail.seedFrom G h = seed w H ∧
    seed (zs i).2 G = seed w H ∧ P (zs i).2 G ∧
    Direct.Tail.tape G h i.val ≠ Direct.Tail.tape H h i.val ∧
    ∀ j : Index h.a, j ≠ i → Direct.Tail.tape G h j.val = Direct.Tail.tape H h j.val := by
  obtain ⟨_,ok,same⟩ := selected_support A Q h.a seed P R H t w zs nz
  have neighbor := ok.tape key i
  exact ⟨neighbor.1,same.2 i,neighbor.2⟩

theorem selected_allowance_le {k : ℝ} (cap : selectedOccupied A Q a seed P ≤ k) :
    selectedAllowance A Q a seed P R ≤ (1/2^267 + 1/(R:ℝ)) * k := by
  rw [selectedAllowance,← loss_eq]
  exact mul_le_mul_of_nonneg_left cap (add_nonneg Extract.loss_pos.le (by positivity))

theorem selected_lower (pos : 0 < R) (test : SelectedEvent W a) {loss k : ℝ}
    (miss : selectedFailure A Q a seed P R test ≤ loss)
    (cap : selectedOccupied A Q a seed P ≤ k) :
    probability A xor Q P - (1/2^267 + 1/(R:ℝ)) * k - loss ≤
      selectedMass A Q a seed P R test := by
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  exact (selected_compatible A Q a seed P R pos test loss miss).trans
    (add_le_add le_rfl (selected_allowance_le A Q a seed P R cap))

attribute [local irreducible] selectedMass selectedAllowance

theorem selected_witness (pos : 0 < R) (test : SelectedEvent W a) {loss : ℝ}
    (miss : selectedFailure A Q a seed P R test ≤ loss)
    (live : loss + selectedAllowance A Q a seed P R < probability A xor Q P) :
    width a ≤ R ∧ ∃ (d : Digest64) (H : Hash) (w : W) (zs : Replies W a),
      Supported a d P H w zs ∧ Matching a seed d H w zs ∧
      Measured A Q a d H w zs ∧ test d H w zs := by
  apply (selected_positive A Q a seed P R test).mp
  have excess (x y z r : ℝ) (first : y+z < x) (second : x ≤ r+y+z) : 0 < r := by
    linarith only [first,second]
  refine excess (probability A xor Q P) loss (selectedAllowance A Q a seed P R)
    (selectedMass A Q a seed P R test) live ?_
  unfold selectedAllowance
  exact selected_compatible A Q a seed P R pos test loss miss

end Cryptix.CertiAkita.Direct.Fork.Tail

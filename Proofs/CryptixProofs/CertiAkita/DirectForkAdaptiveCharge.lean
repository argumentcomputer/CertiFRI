import CryptixProofs.CertiAkita.DirectForkAdaptivePartition

/-!
# Bounding the adaptive occupied mass by a visible seed set

For a fixed oracle and lane index, count a seed only if some
substitution in that seed's own lane allows acceptance at that seed.
An application may bound this count by a finite list of eligible
seeds. The list can vary with the oracle. The partition of anchor
acceptance itself requires no list hypothesis.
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

open Shallow.ShellAdvantage.Shared (occupation inactive exchange_sum)

private theorem sum_cap {J : Type} [Fintype J] (f : J → ℝ) (S : Finset J)
    (off : ∀ j, j ∉ S → f j = 0) (small : ∀ j, f j ≤ 1) :
    (∑ j, f j) ≤ (S.card : ℝ) := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ ne => off j ne)]
  refine (Finset.sum_le_sum (s:=S) (fun j _ => small j)).trans_eq ?_
  simp

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)

theorem selected_charge (pool : Hash → Index a → Finset Digest64)
    (covers : ∀ (H : Hash) (d : Digest64) (i : Index a) (y : Digest64) (w : W),
      atSeed seed P d w (replace H d i y) → d ∈ pool H i) :
    selectedOccupied A Q a seed P ≤ avg fun H => ∑ i, ((pool H i).card : ℝ) := by
  unfold selectedOccupied occupied exposure
  simp_rw [← exchange_sum]
  refine avg_mono fun H => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => sum_cap _ _ ?_ ?_
  · intro d outside
    refine inactive ?_
    intro y
    rw [← Extract.anchor_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_contra nz
    exact outside (covers H d i y w (Extract.anchor_ok _ _ _ _ _ nz))
  · intro d
    unfold occupation
    split <;> first | exact le_rfl | exact zero_le_one

theorem selected_expected (pool : Hash → Finset Digest64)
    (included : ∀ w H, P w H → seed w H ∈ pool H)
    (stable : ∀ (H : Hash) (d : Digest64) (i : Index a) (y : Digest64),
      d ∈ pool (replace H d i y) → d ∈ pool H) :
    selectedOccupied A Q a seed P ≤ avg fun H => (width a : ℝ) * (pool H).card := by
  refine (selected_charge A Q a seed P (fun H _ => pool H) ?_).trans_eq ?_
  · intro H d i y w hit
    apply stable H d i y
    have yes := included w (replace H d i y) hit.1
    rw [hit.2] at yes
    exact yes
  · refine congrArg avg (funext fun H => ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem selected_cap (pool : Hash → Finset Digest64)
    (included : ∀ w H, P w H → seed w H ∈ pool H)
    (stable : ∀ (H : Hash) (d : Digest64) (i : Index a) (y : Digest64),
      d ∈ pool (replace H d i y) → d ∈ pool H)
    {k : ℕ} (cap : ∀ H, (pool H).card ≤ k) :
    selectedOccupied A Q a seed P ≤ (width a : ℝ) * k := by
  refine (selected_expected A Q a seed P pool included stable).trans ?_
  refine (avg_mono ?_).trans (avg_const _).le
  intro H
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cap H)) (Nat.cast_nonneg _)

theorem selected_single (choose : Hash → Digest64)
    (included : ∀ w H, P w H → seed w H = choose H)
    (stable : ∀ (H : Hash) (d : Digest64) (i : Index a) (y : Digest64),
      choose (replace H d i y) = choose H) :
    selectedOccupied A Q a seed P ≤ width a := by
  have cap := selected_cap A Q a seed P (fun H => {choose H})
    (fun w H hit => Finset.mem_singleton.mpr (included w H hit))
    (fun H d i y hit => by rwa [stable] at hit)
    (k:=1) (fun H => (Finset.card_singleton _).le)
  simpa only [Nat.cast_one,mul_one] using cap

end Cryptix.CertiAkita.Direct.Fork.Tail

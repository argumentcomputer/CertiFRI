import CryptixProofs.CertiAkita.DirectForkAdaptivePartition

/-!
# Adaptive transcripts without a digest enumeration factor

Once the anchor has been measured, exactly one seed can have a
nonzero summand for that work word. The single-table formula below
uses this seed directly. Both the original predicate and the seed
equality hold on every retained neighboring table.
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

open Shallow.ShellAdvantage.Shared (exchange_sum)

def Matching {W : Type} (a : Profile) (seed : Selector W) (d : Digest64)
    (H : Hash) (w : W) (zs : Replies W a) :=
  seed w H = d ∧ ∀ i, seed (zs i).2 (replace H d i (zs i).1) = d

theorem matched_iff {W : Type} (a : Profile) (seed : Selector W) (P : W → Hash → Prop)
    (d : Digest64) (H : Hash) (w : W) (zs : Replies W a) :
    Supported a d (atSeed seed P d) H w zs ↔
      Supported a d P H w zs ∧ Matching a seed d H w zs := by
  constructor
  · intro h
    exact ⟨⟨h.1.1,fun i => ⟨(h.2 i).1.1,(h.2 i).2⟩⟩,h.1.2,fun i => (h.2 i).1.2⟩
  · rintro ⟨ok,base,rest⟩
    exact ⟨⟨ok.1,base⟩,fun i => ⟨⟨(ok.2 i).1,rest i⟩,(ok.2 i).2⟩⟩

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)

def selectedWeight (H : Hash) (t : Delays a R) (w : W) (zs : Replies W a) :=
  let d := seed w H
  weight A Q a d (atSeed seed P d) H t w zs

theorem selected_support (H : Hash) (t : Delays a R) (w : W) (zs : Replies W a)
    (nz : selectedWeight A Q a seed P R H t w zs ≠ 0) :
    count t ≤ R ∧ Supported a (seed w H) P H w zs ∧
      Matching a seed (seed w H) H w zs := by
  obtain ⟨fit,ok⟩ := support A Q a (seed w H) (atSeed seed P (seed w H)) H t w zs nz
  exact ⟨fit,(matched_iff ..).mp ok⟩

theorem selected_weighted_law (cost : SelectedPayoff W a) :
    selectedWeighted A Q a seed P R cost =
      avg fun H => ∑ t : Delays a R, ∑ w, ∑ zs,
        selectedWeight A Q a seed P R H t w zs * cost (seed w H) H w zs := by
  unfold selectedWeighted weighted
  rw [← exchange_sum]
  refine congrArg avg (funext fun H => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single_of_mem (seed w H) (Finset.mem_univ _)]
  · rfl
  · intro d _ different
    refine Finset.sum_eq_zero fun zs _ => ?_
    have vanish : weight A Q a d (atSeed seed P d) H t w zs = 0 := by
      by_contra present
      have hit := (support A Q a d (atSeed seed P d) H t w zs present).2
      exact different hit.1.2.symm
    rw [vanish,zero_mul]

theorem selected_law (test : SelectedEvent W a) :
    selectedMass A Q a seed P R test =
      avg fun H => ∑ t : Delays a R, ∑ w, ∑ zs,
        if test (seed w H) H w zs then selectedWeight A Q a seed P R H t w zs else 0 := by
  let score : SelectedPayoff W a := fun d H w zs => if test d H w zs then 1 else 0
  have eq : selectedMass A Q a seed P R test = selectedWeighted A Q a seed P R score :=
    Finset.sum_congr rfl fun d _ => mass_weighted A Q a d (atSeed seed P d) R (test d)
  rw [eq,selected_weighted_law]
  simp only [score,mul_ite,mul_one,mul_zero]

private theorem le_total {J : Type} [Fintype J] (f : J → ℝ) (nn : ∀ j, 0 ≤ f j)
    (j : J) : f j ≤ ∑ i, f i :=
  Finset.single_le_sum (f:=f) (fun i _ => nn i) (Finset.mem_univ j)

theorem selected_single_le (test : SelectedEvent W a) (d : Digest64) :
    mass A Q a d (atSeed seed P d) R (test d) ≤ selectedMass A Q a seed P R test := by
  unfold selectedMass
  exact le_total (fun i => mass A Q a i (atSeed seed P i) R (test i))
    (fun i => mass_nn A Q a i (atSeed seed P i) R (test i)) d

attribute [local irreducible] selectedMass mass

theorem selected_positive (test : SelectedEvent W a) :
    0 < selectedMass A Q a seed P R test ↔
    width a ≤ R ∧ ∃ (d : Digest64) (H : Hash) (w : W) (zs : Replies W a),
      Supported a d P H w zs ∧ Matching a seed d H w zs ∧
      Measured A Q a d H w zs ∧ test d H w zs := by
  have nn (d : Digest64) := mass_nn A Q a d (atSeed seed P d) R (test d)
  constructor
  · intro hit
    by_contra missing
    apply hit.ne'
    unfold selectedMass
    refine Finset.sum_eq_zero fun d _ => ?_
    refine le_antisymm (le_of_not_gt fun live => ?_) (nn d)
    obtain ⟨fit,H,w,zs,ok,observed,pass⟩ :=
      (mass_positive A Q a d (atSeed seed P d) R (test d)).mp live
    obtain ⟨accepted,same⟩ := (matched_iff ..).mp ok
    exact missing ⟨fit,d,H,w,zs,accepted,same,observed,pass⟩
  · rintro ⟨fit,d,H,w,zs,accepted,same,observed,pass⟩
    have hit := (mass_positive A Q a d (atSeed seed P d) R (test d)).mpr
      ⟨fit,H,w,zs,(matched_iff ..).mpr ⟨accepted,same⟩,observed,pass⟩
    exact hit.trans_le (selected_single_le A Q a seed P R test d)

end Cryptix.CertiAkita.Direct.Fork.Tail

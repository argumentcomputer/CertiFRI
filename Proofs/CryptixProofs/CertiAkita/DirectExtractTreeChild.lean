import CryptixProofs.CertiAkita.DirectExtractRepeatTranscript

/-!
# Accepted second-edge descendants as a first-edge preparation

A measured packet chooses a parent index j and a child index k.
A retained second-edge attempt needs the same pair. A new first-edge
attempt needs the same j but may choose another k. The complete child
history, not just its root, is available to the outer stage.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Extract.Tree

open Shallow.ShellAdvantage.Shared
open Shallow.ShellJoint (fiber)
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Qrom (measProb sqNorm proj)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (Prover probability)
open scoped Classical

structure Plan (W J K : Type) [Fintype W] where
  prover : Prover Space Digest64 W
  queries : ℕ
  pick : W → Hash → Option (J × K)
  first : J → Site
  second : J × K → Site
  firstEdge : ∀ j, (first j).edge = .first
  secondEdge : ∀ q, (second q).edge = .second

variable {W J K : Type} [Fintype W] (C : Plan W J K)

/-- The first and second lane personalizations differ for all seeds,
including equal seeds. -/
theorem disjoint (j : J) (q : J × K) (i : Fin (C.first j).width)
    (k : Fin (C.second q).width) :
    (C.first j).addr i ≠ (C.second q).addr k := by
  intro eq
  have tag := congrArg Space.personal eq
  change label (C.first j).edge = label (C.second q).edge at tag
  rw [C.firstEdge,C.secondEdge] at tag
  exact (by decide +kernel : label .first ≠ label .second) tag

theorem child_keeps_first (H : Hash) (j : J) (q : J × K)
    (i : Fin (C.first j).width) (k : Fin (C.second q).width) (d : Digest64) :
    Function.update H ((C.second q).addr k) d ((C.first j).addr i) =
      H ((C.first j).addr i) :=
  Function.update_of_ne (disjoint C j q i k) _ _

theorem first_keeps_child (H : Hash) (j : J) (q : J × K)
    (i : Fin (C.first j).width) (k : Fin (C.second q).width) (d : Digest64) :
    Function.update H ((C.first j).addr i) d ((C.second q).addr k) =
      H ((C.second q).addr k) :=
  Function.update_of_ne (disjoint C j q i k).symm _ _

abbrev Branch (j : J) (R : ℕ) :=
  Σ k : K, Delays (C.second (j,k)).width R × W × Replies W (C.second (j,k))

variable (j : J) (R : ℕ)

def child (H : Hash) (u : Branch C j R) :=
  weight C.prover C.queries (C.second (j,u.1)) (indexed C.pick (j,u.1)) H
    u.2.1 u.2.2.1 u.2.2.2

theorem child_nn (H : Hash) (u : Branch C j R) : 0 ≤ child C j R H u :=
  weight_nn ..

private theorem one_branch (A : Prover Space Digest64 W) (Q : ℕ) (v : Site)
    (P : W → Hash → Prop) (H : Hash) (d : Delays v.width R) :
    (∑ w, ∑ zs, weight A Q v P H d w zs) =
      acceptAt A Q P H * (if count d ≤ R then timeMass (chance A Q v P H) d else 0) := by
  by_cases h : count d ≤ R
  · simp only [weight,ite_eq_left h]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul,anchor_sum]
    unfold timeMass waitMass
    have eq (i : Fin v.width) :
        (1-chance A Q v P H i)^(d i).val * chance A Q v P H i =
          ∑ z, (1-chance A Q v P H i)^(d i).val * fresh A Q v P H i z := by
      rw [←Finset.mul_sum,fresh_sum]
    simp_rw [eq]
    exact congrArg (acceptAt A Q P H * ·)
      (Fintype.prod_sum (κ := fun _ : Fin v.width => Draw W)
        (fun i z => (1-chance A Q v P H i)^(d i).val * fresh A Q v P H i z)).symm
  · simp only [weight,ite_eq_right h,Finset.sum_const_zero,mul_zero]

private theorem within_le {m : ℕ} (x : Fin m → ℝ)
    (valid : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : within R x ≤ 1 := by
  have cut : within R x ≤ ∑ d : Delays m R, timeMass x d := by
    refine Finset.sum_le_sum (fun d _ => ?_)
    split
    · exact le_rfl
    · exact delay_nonneg x (fun i => (valid i).1) (fun i => (valid i).2) d
  rw [unrestricted] at cut
  exact cut.trans (Finset.prod_le_one₀ (fun i _ =>
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (valid i).2) (sub_le_self _ (valid i).1)))
    (fun i _ => sub_le_self _ (pow_nonneg (sub_nonneg.mpr (valid i).2) _)))

variable [Fintype K]

def children (H : Hash) := ∑ u, child C j R H u

theorem children_law (H : Hash) :
    children C j R H =
    ∑ k, acceptAt C.prover C.queries (indexed C.pick (j,k)) H *
      within R (chance C.prover C.queries (C.second (j,k)) (indexed C.pick (j,k)) H) := by
  rw [children,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_prod_type,child]
  rw [within,Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => one_branch ..

def parent (j : J) (w : W) (H : Hash) := (C.pick w H).map Prod.fst = some j

theorem parent_eq (H : Hash) :
    acceptAt C.prover C.queries (parent C j) H =
      ∑ k, acceptAt C.prover C.queries (indexed C.pick (j,k)) H := by
  unfold acceptAt measProb sqNorm
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (k : K) (z : Space × Digest64 × W) =>
      ‖proj (fun a => indexed C.pick (j,k) a.2.2 H)
        (C.prover.step C.queries (Qrom.Reprogram.before C.prover Qrom.xor H C.queries)) z‖^2)]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases eq : C.pick z.2.2 H with
  | none => simp [parent,indexed,proj,eq]
  | some r =>
    obtain ⟨a,b⟩ := r
    by_cases same : a = j
    · subst a
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · simp [parent,indexed,proj,eq]
      · intro k _ ne
        simp [proj,indexed,eq,Ne.symm ne]
    · simp [parent,indexed,proj,eq,same]

theorem children_le (H : Hash) :
    children C j R H ≤ acceptAt C.prover C.queries (parent C j) H := by
  rw [children_law,parent_eq]
  refine Finset.sum_le_sum (fun k _ => ?_)
  exact mul_le_of_le_one_right (bounds ..).1 (within_le R _ (fun i => chance_bounds ..))

variable [Fintype J]

theorem all_children :
    (∑ j, avg (children C j R)) = collected C.prover C.queries C.second C.pick R := by
  rw [collected,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show children C j R = _ from funext (children_law C j R)]
  exact exchange_sum ..

end Cryptix.CertiAkita.Direct.Extract.Tree

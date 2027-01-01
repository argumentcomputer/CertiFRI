import CryptixProofs.CertiAkita.DirectExtractTreeCost

/-!
# The original measured anchor survives nested extraction

Retaining a complete tree only removes mass from a measured root
event. This holds separately for every predicate on the original
work register and oracle, even when the predicate is unavailable
to the extractor. No condition on later messages is imposed here.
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


private theorem thin {m R : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (roots : A → ℝ) (a : ∀ x, 0 ≤ roots x)
    (v : Fin m → B → ℝ) (c : Fin m → ℝ)
    (valid : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (total : ∀ i, (∑ y, v i y) = c i)
    (b : Delays m R → A → (Fin m → B) → ℝ)
    (le : ∀ d x z, b d x z ≤ roots x * ∏ i, ((1-c i)^(d i).val * v i (z i))) :
    (∑ d, ∑ x, ∑ z, b d x z) ≤ ∑ x, roots x := by
  have paid (d : Delays m R) :
      (∑ x, ∑ z, b d x z) ≤ (∑ x, roots x) * timeMass c d := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    refine (Finset.sum_le_sum fun z _ => le d x z).trans_eq ?_
    rw [←Finset.mul_sum,←Fintype.prod_sum (κ := fun _ : Fin m => B)
      (fun i y => (1-c i)^(d i).val * v i y)]
    simp only [←Finset.mul_sum,total,timeMass,waitMass]
  refine (Finset.sum_le_sum fun d _ => paid d).trans ?_
  rw [←Finset.mul_sum,unrestricted]
  exact mul_le_of_le_one_right (Finset.sum_nonneg fun x _ => a x)
    (Finset.prod_le_one₀ (fun i _ =>
       sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (valid i).2) (sub_le_self _ (valid i).1)))
       (fun i _ => sub_le_self _ (pow_nonneg (sub_nonneg.mpr (valid i).2) _)))

variable {W J K : Type} [Fintype W] [Fintype K] (C : Plan W J K)
  (R : ℕ) (D : Test C R) (j : J) (H : Hash) (E : W → Hash → Prop)

def restrict (w : W) (G : Hash) := if E w G then C.pick w G else none

theorem covered_child :
    (∑ u : Branch C j R, if E u.2.2.1 H then retain C R D j H u else 0) ≤
      ∑ k, acceptAt C.prover C.queries (indexed (restrict C E) (j,k)) H := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [←anchor_sum]
  simp only [Fintype.sum_prod_type]
  let v := C.second (j,k)
  let ok := indexed C.pick (j,k)
  let good := indexed (restrict C E) (j,k)
  refine thin (anchor C.prover C.queries good H) (fun x => anchor_nn ..)
    (Extract.fresh C.prover C.queries v ok H) (chance C.prover C.queries v ok H)
    (fun i => chance_bounds ..) (fun i => Extract.fresh_sum ..) _ ?_
  intro d w z
  have nonnegative : 0 ≤ anchor C.prover C.queries good H w *
      ∏ i, ((1-chance C.prover C.queries v ok H i)^(d i).val *
        Extract.fresh C.prover C.queries v ok H i (z i)) := by
    refine mul_nonneg (anchor_nn ..) (Finset.prod_nonneg fun i _ =>
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (chance_bounds ..).2) _) ?_)
    unfold Extract.fresh
    split
    · exact le_rfl
    · exact div_nonneg (anchor_nn ..) (Nat.cast_nonneg _)
  split
  · next selected =>
    have same : anchor C.prover C.queries ok H w = anchor C.prover C.queries good H w := by
      simp only [anchor,proj,good,ok,indexed,restrict,ite_eq_left selected]
    unfold retain
    split
    · change weight C.prover C.queries v ok H d w z ≤ _
      rw [weight]
      split
      · rw [same]
      · exact nonnegative
    · exact nonnegative
  · exact nonnegative

variable (S : ℕ) (check : Check C R S) (fast : Bool)

def filtered (i : J) (G : Hash) (r : Record C R i S) :=
  if E r.2.1.2.2.1 G then contribution C R D S check fast i G r else 0

theorem covered_site :
    (∑ r, filtered C R D E S check fast j H r) ≤
      ∑ k, acceptAt C.prover C.queries (indexed (restrict C E) (j,k)) H := by
  refine le_trans ?_ (covered_child C R D j H E)
  let roots := fun u : Branch C j R => if E u.2.2.1 H then retain C R D j H u else 0
  have nn (u) : 0 ≤ roots u := by
    unfold roots
    split
    · exact retain_nn ..
    · exact le_rfl
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine thin roots nn (fresh C R D j H) (neighbor C R D j H)
    (fun i => neighbor_bounds ..) (fun i => fresh_sum ..) _ ?_
  intro d u z
  have nonnegative : 0 ≤ roots u * ∏ i, ((1-neighbor C R D j H i)^(d i).val *
      fresh C R D j H i (z i)) :=
    mul_nonneg (nn _) (Finset.prod_nonneg fun i _ =>
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (neighbor_bounds ..).2) _) (fresh_nn ..))
  unfold filtered
  split
  · next selected =>
    unfold contribution
    split
    · have le : value C R D S fast j H (d,u,z) ≤ mass C R D j H (d,u,z) := by
        unfold value
        split
        · exact (pooled_bounds ..).2
        · exact le_rfl
      refine le.trans ?_
      rw [mass]
      split
      · simp only [roots,ite_eq_left selected,le_refl]
      · exact nonnegative
    · exact nonnegative
  · exact nonnegative

variable [Fintype J]

def anchored := ∑ i, avg fun G => ∑ r, filtered C R D E S check fast i G r

theorem domination :
    anchored C R D E S check fast ≤
      probability C.prover Qrom.xor C.queries (fun w G => accepted C.pick w G ∧ E w G) := by
  have eq : (fun w G => accepted C.pick w G ∧ E w G) = accepted (restrict C E) := by
    funext w G
    by_cases test : E w G <;> simp [accepted,restrict,test]
  rw [eq,accepted_eq,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := avg_mono fun G => covered_site C R D i G E S check fast
  rw [exchange_sum (fun G k => acceptAt C.prover C.queries (indexed (restrict C E) (i,k)) G)] at h
  exact h.trans_eq (Finset.sum_congr rfl fun k _ => average_accept ..)

end Cryptix.CertiAkita.Direct.Extract.Tree

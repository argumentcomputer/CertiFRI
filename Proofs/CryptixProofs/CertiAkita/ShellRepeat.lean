import CryptixProofs.CertiAkita.ShellMode
import CryptixProofs.CertiAkita.ShellCostRepeat

/-!
# Repeating the measured prefix without preparing a postselected state

Two runs choose the same oracle, time slot and fresh digest. Both
must measure the same address and pass. We charge every conflicting
pair of responses. A threshold leaves an explicit term for accepted
measurements on addresses with small probability at this time slot.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram (Slot euclidean)
open Quantum.DistinctProbe
open ShellTicket
open scoped Classical

private theorem conflict_bounds {R : Type} [Fintype R] (u : R → ℝ)
    (pos : ∀ a, 0 ≤ u a) (le : ∑ a, u a ≤ 1) :
    0 ≤ conflict u ∧ conflict u ≤ ∑ a, u a := by
  constructor
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (pos a) (pos b)
  · refine Finset.sum_le_sum fun a _ => ?_
    rw [line]
    exact mul_le_of_le_one_right (pos a) ((sub_le_self _ (pos a)).trans le)

variable {p : Plan} {B W : Type} [Fintype W] {R : Lane p → Type}
  (packet : W → B) (choose : B → Lane p) (test : B → ScalarProgram p Bool)
  (value : ∀ x, B → R x) (A : Qrom.Prover (Lane p) Digest64 W)
  (Q Nv : ℕ) (H : ShellTicket.Table p) (j : Slot Q) (x : Lane p)

def responseMass (d : Digest64) (a : R x) :=
  ‖(single packet choose test value A Q Nv j x d a).eval H (euclidean A.init)‖^2

variable [∀ x, Fintype (R x)]

def repeated := avg fun d => conflict (responseMass packet choose test value A Q Nv H j x d)

def matched := avg fun G => avg fun k => ∑ v,
  repeated packet choose test value A Q Nv G k v

def light (τ : ℝ) := avg fun G => avg fun k => ∑ v,
  let w := ShellTicket.weight p packet choose A Q G k v
  if w < τ then w * shot p choose (predicate test) G v
    (continuation p packet A Q G k v) (start p packet choose A Q G k v) else 0

theorem repeated_eq (budget : ∀ b, (test b).QueryBound Nv) :
    repeated packet choose test value A Q Nv H j x =
    (ShellTicket.weight p packet choose A Q H j x)^2 *
      opposing p choose (predicate test) value H x
        (continuation p packet A Q H j x) (start p packet choose A Q H j x) := by
  unfold repeated opposing different
  rw [← avg_scale]
  refine congrArg avg (funext fun d => ?_)
  rw [conflict,conflict,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · rw [mul_zero]
  · rw [sq]
    exact independent_mass packet choose test value A Q Nv j j x d a b H budget

theorem opposing_le :
    let P := predicate test
    let U := continuation p packet A Q H j x
    let ψ := start p packet choose A Q H j x
    let c := opposing p choose P value H x U ψ
    0 ≤ c ∧ c ≤ shot p choose P H x U ψ := by
  intro P U ψ c
  have h (d : Digest64) : 0 ≤ conflict (law U (pass p choose P H x) (value x) ψ d) ∧
      conflict (law U (pass p choose P H x) (value x) ψ d) ≤
        ‖U.accept (pass p choose P H x) d ψ‖^2 := by
    have eq : ∑ a, law U (pass p choose P H x) (value x) ψ d a =
        ‖U.accept (pass p choose P H x) d ψ‖^2 := select_sq ..
    have le := (U.accept_le (pass p choose P H x) d ψ).trans_eq
      (start_unit p packet choose A Q H j x)
    rw [← eq]
    exact conflict_bounds _ (fun _ => sq_nonneg _) (eq.le.trans le)
  exact ⟨avg_zero.symm.le.trans (avg_mono fun d => (h d).1),avg_mono fun d => (h d).2⟩

private theorem threshold {τ w c s : ℝ} (ht : 0 ≤ τ) (hw : 0 ≤ w)
    (hc : 0 ≤ c ∧ c ≤ s) :
    τ * (w*c) ≤ τ * (if w < τ then w*s else 0) + w^2*c := by
  split
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc.2 hw) ht)
      (mul_nonneg (sq_nonneg w) hc.1)
  · next h =>
      rw [mul_zero,zero_add,← mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_not_gt h) hw) hc.1

theorem charged (budget : ∀ b, (test b).QueryBound Nv) {τ : ℝ} (ht : 0 ≤ τ) :
    τ * mean p packet choose A Q (opposing p choose (predicate test) value) ≤
    τ * light packet choose test A Q τ + matched packet choose test value A Q Nv := by
  unfold mean light matched
  rw [← avg_scale,← avg_scale,← avg_add]
  refine avg_mono fun G => ?_
  rw [← avg_scale,← avg_scale,← avg_add]
  refine avg_mono fun k => ?_
  rw [atSlot,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [repeated_eq packet choose test value A Q Nv G k v budget]
  exact threshold ht (weight_nonneg ..) (opposing_le packet choose test value A Q G k v)

variable [∀ x, Nonempty (R x)]

theorem repeat_bound (budget : ∀ b, (test b).QueryBound Nv) {τ η g : ℝ}
    (ht : 0 < τ) (nη : 0 ≤ η) (ng : 0 ≤ g)
    (paid : τ * light packet choose test A Q τ + matched packet choose test value A Q Nv ≤ τ * η^2)
    (success : mean p packet choose A Q (answers p choose (predicate test) value) ≤ g^3) :
    Qrom.probability A Qrom.xor Q (event p packet (predicate test)) ≤
      factor Q * (rate + g + η) := by
  have h := charged packet choose test value A Q Nv budget ht.le
  exact mode_bound p packet choose _ A Q value nη ng (le_of_mul_le_mul_left (h.trans paid) ht) success

end Cryptix.CertiAkita.Shallow.ShellCost

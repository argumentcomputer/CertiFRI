import CryptixProofs.CertiAkita.ShellJointLocal

/-!
# Actual mass of the joint signed-shell experiment

The entire postselected log is summed at a fixed oracle. The product
identity is conditional on that oracle. Each factor uses the selected
address's Born weight exactly once. The conflict term instead measures
two independent preparations at the same slot, address and digest.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellJoint

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle.Program
open ShellTicket ShellCost
open Qrom.Reprogram (Slot)
open Fp128.UnitShell (slot)
open scoped Classical

variable {p : Plan} {B W : Type} [Fintype W]

namespace Fixed

theorem marginal (packet : W → B) (choose : B → Lane p) (test : B → ScalarProgram p Bool)
    {R : Lane p → Type} [∀ x, Fintype (R x)] (out : ∀ x, B → R x)
    (A : Qrom.Prover (Lane p) Digest64 W) (Q Nv : ℕ)
    (H : ShellTicket.Table p) (x : Lane p)
    (budget : ∀ b, (test b).QueryBound Nv) (restore : Bool) :
    (∑ z : Slot Q × Digest64 × Digest64 × R x × R x,
      if slot (atSite p x.1) z.2.1 = slot (atSite p x.1) z.2.2.1 then (0:ℝ)
      else result packet choose test out A Q Nv restore H z.1 x z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 /
        Fintype.card Digest64 / Fintype.card Digest64 / Fintype.card (Slot Q)) =
    measured packet choose A Q H x (answers p choose (predicate test) out) := by
  simp only [Fintype.sum_prod_type,measured,answers,Quantum.DistinctProbe.recorded,
    Quantum.DistinctProbe.both,avg,Finset.sum_div,←mul_div_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun e _ => ?_
  split
  · simp only [Finset.sum_const_zero,zero_div,mul_zero]
  · simp only [Quantum.DistinctProbe.two,Finset.mul_sum,Finset.sum_div,
      result_eq packet choose test out A Q Nv budget]

end Fixed
namespace Machine

variable (M : Machine p B W) (H : ShellTicket.Table p) (v : Site p)
  (i : Fin (M.rows v).m)

def target := lane p v (M.rows v).fit i

def marginal := ∑ z, M.mass H v i z

def collision :=
  let x := M.target v i
  avg fun j : Slot M.Q => avg fun d : Digest64 =>
    let f := responseMass M.packet (M.choose x.2) (M.test x.2) M.value M.prover M.Q M.Nv H j x d
    ∑ a, ∑ b, if validates p M.rows M.limits x a b then f a * f b else 0

theorem collision_nonneg : 0 ≤ M.collision H v i := by
  refine avg_zero.symm.le.trans (avg_mono fun j => avg_zero.symm.le.trans (avg_mono fun d => ?_))
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  dsimp only [responseMass]
  split <;> positivity

theorem marginal_nonneg : 0 ≤ M.marginal H v i :=
  Finset.sum_nonneg fun _ _ => M.mass_nonneg H v i _

theorem sum_joint :
    ∑ z : M.Log v, M.joint H v z = ∏ k, M.marginal H v k :=
  (Fintype.prod_sum (κ := fun _ : Fin (M.rows v).m => Record (M.rows v) M.Q)
    (M.mass H v)).symm

def probability := avg fun G => ∑ z : M.Log v, M.joint G v z

theorem law : M.probability v =
    avg fun G => ∏ k, M.marginal G v k := by
  simp only [probability,sum_joint]

variable (cost : M.Budget)
include cost

theorem marginal_eq :
    let x := M.target v i
    M.marginal H v i =
      Fixed.measured M.packet (M.choose x.2) M.prover M.Q H x
        (answers p (M.choose x.2) (predicate (M.test x.2)) M.value) :=
  Fixed.marginal M.packet _ _ M.value M.prover M.Q M.Nv H (M.target v i)
    (cost (M.target v i).2) M.restore

theorem collision_eq :
    let x := M.target v i
    M.collision H v i =
      Fixed.losses M.packet (M.choose x.2) (M.test x.2) M.value M.prover M.Q M.Nv H x := by
  intro x
  unfold collision Fixed.losses repeated Quantum.DistinctProbe.conflict
  refine congrArg avg (funext fun j => congrArg avg (funext fun d => ?_))
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have eq := retained p M.rows M.limits (M.choose x.2) M.extra M.value M.packet M.prover
    M.Q M.Nv H j x d a b (cost x.2)
  dsimp only at eq
  by_cases same : a = b
  · rw [ite_eq_left same] at eq ⊢
    exact eq
  · rw [ite_eq_right same] at eq ⊢
    exact eq

theorem marginal_le : M.marginal H v i ≤ 1 := by
  rw [M.marginal_eq H v i cost]
  exact (Fixed.recorded_bounds ..).2

theorem probability_bounds : 0 ≤ M.probability v ∧ M.probability v ≤ 1 := by
  rw [law]
  constructor
  · exact avg_zero.symm.le.trans (avg_mono fun G =>
      Finset.prod_nonneg fun k _ => M.marginal_nonneg G v k)
  · refine (avg_mono fun G => ?_).trans (avg_const 1).le
    exact Finset.prod_le_one₀ (fun k _ => M.marginal_nonneg G v k)
      (fun k _ => M.marginal_le G v k cost)

end Machine
end Cryptix.CertiAkita.Shallow.ShellJoint

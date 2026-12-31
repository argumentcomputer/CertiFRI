import CryptixProofs.CertiAkita.ShellJointSites

/-!
# Calibrating the measured shell experiment to excess success

A public integer d specifies a lower bound 1/d on success above the
sampling allowance. The extractor uses integer budgets computed from
that bound. The actual gap gives a mathematical choice of d. Estimating
an unknown success probability is a separate task.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint
open ShellTicket (factor rate)
open Cryptix.CertiFRI.Oracle.Program
open OracleReplay (trace)

def inverseBudget (a : ℝ) : ℕ := ⌈a⁻¹⌉₊

theorem inverse_spec {a : ℝ} (pos : 0 < a) :
    0 < inverseBudget a ∧ 1 / (inverseBudget a : ℝ) ≤ a ∧
      (inverseBudget a : ℝ) < a⁻¹ + 1 := by
  have le : a⁻¹ ≤ (inverseBudget a : ℝ) := Nat.le_ceil _
  have d := (inv_pos.mpr pos).trans_le le
  refine ⟨Nat.cast_pos.mp d,?_,Nat.ceil_lt_add_one (by positivity)⟩
  rw [one_div]
  exact (inv_le_comm₀ d pos).mpr le

def cutoff (D : ℕ) : ℝ := 1 / (D:ℝ)

theorem cut_pos {D : ℕ} (h : 0 < D) : 0 < cutoff D := by unfold cutoff; positivity

theorem cut_small {D : ℕ} (h : 0 < D) : cutoff D ≤ 1 := by
  rw [cutoff,one_div]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast h : (1:ℝ) ≤ D)

def measuredScale (d t k Q : ℕ) := 4*d*t*k*(2*Q+1)^2

def measuredRounds (d t k Q : ℕ) := 2*k*(measuredScale d t k Q)^3

theorem measured_enough {d t k : ℕ} (Q : ℕ) (hd : 0 < d) (ht : 0 < t) (hk : 0 < k) :
    2*(k:ℝ) ≤ (measuredRounds d t k Q : ℝ) * cutoff (measuredScale d t k Q)^3 := by
  have nn : (measuredScale d t k Q : ℝ) ≠ 0 := by unfold measuredScale; positivity
  rw [measuredRounds,cutoff]
  push_cast
  exact le_of_eq (by field_simp)

theorem measured_charge {d t k : ℕ} (Q : ℕ) (hd : 0 < d) (ht : 0 < t) (hk : 0 < k) :
    (t:ℝ) * k * factor Q * (2 * cutoff (measuredScale d t k Q)) = 1 / d / 2 := by
  unfold measuredScale factor cutoff
  push_cast
  field_simp
  ring

attribute [local irreducible] ShellTicket.rate

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W)
  (S : Finset (Site p)) (L : ∀ j : S, ShellJoint.Layout (F.rows j.val))

def measuredGap (k : ℕ) := F.success - (S.card:ℝ) * k * factor F.Q * rate

def source (R : ℕ) := avg fun j : S => F.indexed.sourceMass j.val (L j) R
def bad (R : ℕ) := avg fun j : S => F.indexed.badMass j.val (L j) R
def matrix (R : ℕ) := avg fun j : S => F.indexed.witnessMass j.val (L j) R

theorem split (R : ℕ) :
    F.outputs S L R = source F S L R + bad F S L R + matrix F S L R := by
  rw [Family.outputs,avg_add,avg_add]
  rfl

variable {k d : ℕ} (cost : F.indexed.Budget) (eligible : F.Eligible S)
  (ne : S.Nonempty) (live : ∀ v ∈ S, 0 < (F.rows v).m)
  (width : ∀ v ∈ S, (F.rows v).m ≤ k)

include ne live width in
theorem live_count : 0 < k := by
  obtain ⟨v,h⟩ := ne
  exact (live v h).trans_le (width v h)

include cost eligible ne live width in
theorem measured (hd : 0 < d) (known : 1 / (d:ℝ) ≤ measuredGap F S k) :
    let D := measuredScale d S.card k F.Q
    let R := measuredRounds d S.card k F.Q
    measuredGap F S k / (4 * S.card) - (D:ℝ)^2 * F.matched S / 2 -
      bad F S L R - matrix F S L R ≤ source F S L R := by
  intro D R
  have ht := Finset.card_pos.mpr ne
  have hk := live_count F S ne live width
  have hD : 0 < D := by unfold D measuredScale;positivity
  have paid := F.finite S L R cost eligible ne live width
    (cut_pos hD) (cut_pos hD).le (cut_small hD) (measured_enough F.Q hd ht hk)
  have ratio : F.matched S / cutoff D^2 = (D:ℝ)^2 * F.matched S := by
    rw [cutoff,one_div,inv_pow,div_inv_eq_mul,mul_comm]
  rw [ratio,split] at paid
  have spare : (S.card:ℝ) * k * factor F.Q * (2 * cutoff D) ≤ measuredGap F S k / 2 := by
    rw [measured_charge F.Q hd ht hk]
    exact div_le_div_of_nonneg_right known (by norm_num)
  rw [sub_le_iff_le_add,sub_le_iff_le_add,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  unfold measuredGap at *
  linarith only [paid,spare]

include width in
theorem measured_calls (d : ℕ) (j : S) (H : ShellTicket.Table p)
    (a : F.indexed.Log j.val) (logs : Fin (measuredRounds d S.card k F.Q) → F.indexed.Log j.val) :
    (∑ q, ∑ i, F.indexed.trialCalls j.val i (logs q i)) +
        (trace (ShellTicket.keys p H) (F.indexed.process j.val (L j) a)).length ≤
      measuredRounds d S.card k F.Q *
        (k * ((if F.restore then 4 else 3) * (F.Q + F.Nv))) + k :=
  F.cost_per_guess S L _ width j H a logs

end Cryptix.CertiAkita.Shallow.ShellAdvantage

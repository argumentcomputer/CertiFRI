import CryptixProofs.CertiAkita.ShellJointRow

/-!
# A packet may choose any parent in a fixed finite set

All allowed sites use the same plan, oracle, prover, predicate and
matrix family. Each packet chooses a unique parent, giving a disjoint
partition of the original success probability. A trial first guesses
one allowed site uniformly and runs only the extractor at that site.
The factor in the probability bound is exactly the set cardinality.
No bound is obtained here on the number of eligible sites of an
unrestricted prover.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellJoint.Family

open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Qrom (measProb sqNorm proj)
open ShellTicket (factor rate keys)
open OracleReplay (trace)
open scoped Classical

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W) (S : Finset (Site p))

theorem partition (eligible : F.Eligible S) (live : ∀ v ∈ S, 0 < (F.rows v).m) :
    F.success = ∑ j : S, F.indexed.acceptance j.val := by
  change Qrom.probability F.indexed.prover Qrom.xor F.indexed.Q F.accepts = _
  unfold Machine.acceptance Qrom.probability
  rw [←Finset.mul_sum,Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun H _ => ?_)
  unfold measProb sqNorm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ok : F.accepts t.2.2 H
  · have allowed := eligible _ _ ((F.ordinary_iff ..).mp ok).2.1
    let v : S := ⟨F.parent (F.packet t.2.2),allowed⟩
    have yes := (F.selected v.val (live _ v.property) t.2.2 H).mpr ⟨rfl,ok⟩
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v)]
    · simp only [proj,ite_eq_left ok,ite_eq_left yes]
    · intro w _ diff
      have no : ¬F.indexed.event w.val t.2.2 H := fun hit =>
        diff (Subtype.ext ((F.selected w.val (live _ w.property) _ _).mp hit).1.symm)
      simp only [proj,ite_eq_right no,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · have no (j : S) : ¬F.indexed.event j.val t.2.2 H :=
      fun hit => ok ((F.selected j.val (live _ j.property) _ _).mp hit).2
    simp only [proj,ite_eq_right ok,ite_eq_right (no _),norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      Finset.sum_const_zero]

/-- A concrete way to meet eligibility without asking for it as an
assumption. The membership test works for all refreshed queries. -/
theorem restricted_partition (live : ∀ v ∈ S, 0 < (F.rows v).m) :
    (F.restrict S).success = ∑ j : S, (F.restrict S).indexed.acceptance j.val :=
  (F.restrict S).partition S (F.restricted_eligible S) live

theorem two (v w : Site p) (diff : v ≠ w)
    (first : 0 < (F.rows v).m) (second : 0 < (F.rows w).m) :
    let M := (F.restrict {v,w}).indexed
    (F.restrict {v,w}).success = M.acceptance v + M.acceptance w := by
  intro M
  have live : ∀ j ∈ ({v,w} : Finset (Site p)), 0 < (F.rows j).m := by
    intro j mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact first
    · exact second
  rw [F.restricted_partition _ live]
  change ∑ j : ({v,w} : Finset (Site p)), M.acceptance j.val = _
  rw [Finset.sum_coe_sort]
  simp [diff]

def matched := avg fun j : S => F.indexed.evidence j.val

variable (L : ∀ j : S, Layout (F.rows j.val)) (R : ℕ)

def outputs := avg fun j : S =>
  F.indexed.sourceMass j.val (L j) R + F.indexed.badMass j.val (L j) R +
    F.indexed.witnessMass j.val (L j) R

theorem outputs_bound (ne : S.Nonempty) (cost : F.indexed.Budget) :
    0 ≤ F.outputs S L R ∧ F.outputs S L R ≤ 1 := by
  let _ : Nonempty S := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  have h (j : S) := F.indexed.total_bounds j.val cost R
  have eq : F.outputs S L R = avg fun j : S => F.indexed.total j.val R :=
    congrArg avg (funext fun j => (F.indexed.split j.val (L j) R cost).symm)
  rw [eq]
  exact ⟨avg_zero.symm.le.trans (avg_mono fun j => (h j).1),
    (avg_mono fun j => (h j).2).trans (avg_const 1).le⟩

variable {k : ℕ}

/-- Uniformly choosing one allowed parent costs the factor
`S.card`. Each trial uses at most `k` live coordinates. -/
theorem finite (cost : F.indexed.Budget) (eligible : F.Eligible S)
    (ne : S.Nonempty) (live : ∀ v ∈ S, 0 < (F.rows v).m)
    (width : ∀ v ∈ S, (F.rows v).m ≤ k)
    {η g : ℝ} (pos : 0 < η) (ng : 0 ≤ g) (sg : g ≤ 1) (enough : 2*k ≤ (R:ℝ)*g^3) :
    F.success ≤ (S.card:ℝ) *
      (k * (factor F.Q * (rate + g + η)) + F.matched S / η^2 + 2 * F.outputs S L R) := by
  let _ : Nonempty S := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  have per (j : S) :
      F.indexed.acceptance j.val ≤ k * (factor F.Q * (rate + g + η)) +
        F.indexed.evidence j.val / η^2 + 2 * (F.indexed.sourceMass j.val (L j) R +
          F.indexed.badMass j.val (L j) R + F.indexed.witnessMass j.val (L j) R) := by
    have bound : ((F.indexed.rows j.val).m : ℝ) ≤ k := Nat.cast_le.mpr (width _ j.property)
    have fit := (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans enough
    refine (F.indexed.multiple j.val (L j) R cost pos ng sg fit).trans ?_
    have nn : 0 ≤ factor F.Q * (rate + g + η) := by unfold factor rate;positivity
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right bound nn) le_rfl) le_rfl
  have div (f : S → ℝ) : avg (fun j => f j / η^2) = avg f / η^2 := by
    rw [avg,avg,←Finset.sum_div,div_right_comm]
  have aggregated := avg_mono per
  rw [avg_add,avg_add,avg_const,div,ShellTicket.avg_scale] at aggregated
  rw [partition F S eligible live]
  have h : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  rw [avg,Fintype.card_coe] at aggregated
  exact (div_le_iff₀' h).mp aggregated

/-- A two-parent policy permits the prover to choose either root.
There is no eligibility hypothesis. One guessed site suffices per run,
with the explicit factor two in the success bound. -/
theorem two_bound (v w : Site p) (diff : v ≠ w)
    (layouts : ∀ j : ({v,w} : Finset (Site p)), Layout (F.rows j.val))
    (cost : (F.restrict {v,w}).indexed.Budget)
    (first : 0 < (F.rows v).m) (second : 0 < (F.rows w).m)
    (size : max (F.rows v).m (F.rows w).m ≤ k)
    {η g : ℝ} (pos : 0 < η) (ng : 0 ≤ g) (sg : g ≤ 1) (enough : 2*k ≤ (R:ℝ)*g^3) :
    let G := F.restrict {v,w}
    G.success ≤ 2 * (k * (factor F.Q * (rate + g + η)) +
      G.matched {v,w} / η^2 + 2 * G.outputs {v,w} layouts R) := by
  let S : Finset (Site p) := {v,w}
  have ok (j : Site p) (h : j ∈ S) : 0 < (F.rows j).m ∧ (F.rows j).m ≤ k := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨first,(max_le_iff.mp size).1⟩
    · exact ⟨second,(max_le_iff.mp size).2⟩
  have card : (S.card:ℝ) = 2 := by simp [S,diff]
  have bound := (F.restrict S).finite S layouts R cost (F.restricted_eligible S)
    (by exact ⟨v,Finset.mem_insert_self ..⟩) (fun j h => (ok j h).1)
    (fun j h => (ok j h).2) pos ng sg enough
  rw [card] at bound
  exact bound

theorem cost_per_guess (width : ∀ v ∈ S, (F.rows v).m ≤ k) (j : S)
    (H : ShellTicket.Table p) (a : F.indexed.Log j.val)
    (logs : Fin R → F.indexed.Log j.val) :
    (∑ q : Fin R, ∑ i, F.indexed.trialCalls j.val i (logs q i)) +
      (trace (keys p H) (F.indexed.process j.val (L j) a)).length ≤
      R * (k * ((if F.restore then 4 else 3) * (F.Q + F.Nv))) + k := by
  have w := width _ j.property
  exact (F.indexed.calls j.val (L j) a H R logs).trans
    (Nat.add_le_add (Nat.mul_le_mul_left R (Nat.mul_le_mul_right _ w)) w)

end Cryptix.CertiAkita.Shallow.ShellJoint.Family

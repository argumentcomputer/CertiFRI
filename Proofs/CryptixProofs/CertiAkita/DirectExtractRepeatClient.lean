import CryptixProofs.CertiAkita.DirectExtractRepeatMass

/-!
# Shared-budget extraction and its processor outputs

Each run pays for one measured anchor, one cached challenge window
and **at most R total neighbor attempts**. The budget holds for any
realized attempt counts, including an abort halfway through a row.
No independence of verifier call counts is used.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared

open ShellJoint
open ShellTicket (rate)
open Cryptix.CertiFRI.Oracle.Program
open scoped Classical


open OracleReplay (trace)
open ShellTicket (keys)

variable {p : Plan} {B W : Type} [Fintype W]
  (F : Family p B W) (v : Site p) (H : ShellTicket.Table p) (w : Packet p W)

/-- A realized history can use a different number of attempts at
each coordinate. It may contain the failed attempts too. -/
def used (attempts : Fin (F.rows v).m → ℕ)
    (history : ∀ i, Fin (attempts i) → Draw p W) :=
  calls F H none w + (trace (keys p H) (cached F v)).length +
    ∑ i, ∑ j, calls F H (some (lane F v i,(history i j).1)) (history i j).2

theorem capped {R : ℕ} (budget : F.indexed.Budget)
    (attempts : Fin (F.rows v).m → ℕ) (fits : ∑ i, attempts i ≤ R)
    (history : ∀ i, Fin (attempts i) → Draw p W) :
    used F v H w attempts history ≤ (1+R)*(F.Q+F.Nv) + (F.rows v).m := by
  have cap : (∑ i, ∑ j, calls F H (some (lane F v i,(history i j).1)) (history i j).2)
      ≤ R*(F.Q+F.Nv) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ fits)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have each := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      calls_le F H (some (lane F v i,(history i j).1)) (history i j).2 budget
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using each
  have size : (trace (keys p H) (cached F v)).length = (F.rows v).m :=
    ShellCost.readAll_calls ..
  unfold used
  rw [size]
  refine le_trans (Nat.add_le_add (Nat.add_le_add (calls_le F H none w budget) le_rfl) cap) ?_
  exact le_of_eq (by ring)

theorem retained_calls {R : ℕ} (budget : F.indexed.Budget)
    (d : Delays (F.rows v).m R) (z : Neighbors F v) (nz : timed F v H d w z ≠ 0)
    (history : ∀ i, Fin ((d i).val+1) → Draw p W) :
    used F v H w (fun i => (d i).val+1) history ≤ (1+R)*(F.Q+F.Nv) + (F.rows v).m :=
  capped F v H w budget _ (timed_support F v H d w z nz).1 history

variable (S : Finset (Site p)) (L : ∀ j : S, ShellJoint.Layout (F.rows j.val))

def charge (F : Family p B W) (S : Finset (Site p)) := ∑ j : S, (F.rows j.val).m

def total (R : ℕ) := ∑ j : S, siteMass F j.val R

def outcome (R : ℕ) (test : ∀ j : S, ShellTicket.Table p → Packet p W →
    Neighbors F j.val → Bool) :=
  ∑ j : S, avg fun G =>
    ∑ d : Delays (F.rows j.val).m R, ∑ w, ∑ z, timed F j.val G d w z * flag (test j G w z)

def openedMass (R : ℕ) :=
  outcome F S R fun j G w z => (recorded F j.val (L j) G w z).1.isSome

def recodingMass (R : ℕ) :=
  outcome F S R fun j G w z => (recorded F j.val (L j) G w z).2.1.isSome

def conflictMass (R : ℕ) :=
  outcome F S R fun j G w z => (recorded F j.val (L j) G w z).2.2.isSome

theorem partition (R : ℕ) :
    total F S R = openedMass F S L R + recodingMass F S L R + conflictMass F S L R := by
  unfold total siteMass openedMass recodingMass conflictMass outcome successAt
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←avg_add,←avg_add]
  refine congrArg avg (funext fun G => ?_)
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [←mul_add,←mul_add]
  by_cases zero : timed F j.val G d a z = 0
  · rw [zero,zero_mul]
  have ok := (L j).checked (checked_log F j.val G d a z zero)
  obtain ⟨sourceEq,badEq,conflictEq⟩ :=
    F.indexed.output_flags j.val (L j) (log F j.val G a z) G
  have eq : flag (F.indexed.recovered j.val (L j) G (log F j.val G a z)) +
      flag (F.indexed.badDigits j.val (L j) G (log F j.val G a z)) +
      flag (F.indexed.validates j.val (L j) G (log F j.val G a z)) = 1 :=
    ShellJoint.partition ok (L j).positive (L j).room (L j).cover
  dsimp only [recorded]
  rw [sourceEq,badEq,conflictEq,eq,mul_one]

attribute [local irreducible] ShellTicket.rate

variable (eligible : F.Eligible S) (live : ∀ v ∈ S, 0 < (F.rows v).m)

include eligible live in
theorem total_lower (R : ℕ) :
    (R:ℝ)*F.success ≤ R*total F S R + (1+R*rate)*charge F S := by
  have each := Finset.sum_le_sum (s := Finset.univ) fun j : S => fun _ => site_lower F j.val R
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    ← F.partition S eligible live] at each
  rw [charge,Nat.cast_sum]
  exact each

/-- Mass left after deleting the lost-slot allowance once per
eligible coordinate. -/
def excess := F.success - (charge F S:ℝ)*rate

include eligible live

theorem shared {R : ℕ} (pos : 0 < R) :
    excess F S - (charge F S:ℝ)/R - recodingMass F S L R - conflictMass F S L R ≤
      openedMass F S L R := by
  have h := total_lower F S eligible live R
  rw [partition F S L] at h
  have rp : (0:ℝ) < R := Nat.cast_pos.mpr pos
  have paid : excess F S - (openedMass F S L R + recodingMass F S L R +
      conflictMass F S L R) ≤ (charge F S:ℝ)/R := by
    rw [le_div_iff₀ rp,excess]
    linarith only [h]
  linarith only [paid]

theorem calibrated (ne : S.Nonempty) {d : ℕ} (hd : 0 < d)
    (known : 1/(d:ℝ) ≤ excess F S) :
    let R := 2*d*charge F S
    excess F S/2 - recodingMass F S L R - conflictMass F S L R ≤ openedMass F S L R := by
  intro R
  have nc : 0 < charge F S := by
    obtain ⟨v,hv⟩ := ne
    exact Finset.sum_pos (fun j _ => live _ j.property) ⟨⟨v,hv⟩,Finset.mem_univ _⟩
  have pos : 0 < R := by unfold R;positivity
  have ratio : (charge F S:ℝ)/R = 1/(d:ℝ)/2 := by
    unfold R
    push_cast
    field_simp
  have bound := shared F S L eligible live pos
  rw [ratio] at bound
  linarith only [bound,known]

end Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared

import CryptixProofs.CertiAkita.ShellAdvantageCost

/-!
# Success-dependent extraction at a packet-selected site

The original accepted register determines the site. Its contribution
is counted once in a sum over the allowed sites. Every later reply
must be at that same site. No guess of a hidden opening enters either
the sampling rule or the checked output computation.

The public integer d certifies a promised excess at least 1/d over
the lost-slot allowance. The fresh-neighbor algorithm needs the
prover's initial state preparation on each attempt. Query counts do
not certify efficient preparation, time or circuit size.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint
open ShellTicket (rate)

attribute [local irreducible] ShellTicket.rate

def scale (d t k : ℕ) := 2*d*t*k

def repetitions (d t k : ℕ) := rounds (scale d t k) k

theorem polynomial (d t k : ℕ) :
    repetitions d t k ≤ 2*d*t*k*(k+2) := rounds_le _ _

theorem charge {d t k : ℕ} (hd : 0 < d) (ht : 0 < t) (hk : 0 < k) :
    (t:ℝ) * k * cutoff (scale d t k) = 1 / d / 2 := by
  unfold cutoff scale
  push_cast
  field_simp

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W)
  (S : Finset (Site p)) (L : ∀ j : S, ShellJoint.Layout (F.rows j.val)) (R : ℕ)

def allMass := ∑ j : S, probability F j.val R
def recovered := ∑ j : S, opened F j.val R (L j)
def noncanonical := ∑ j : S, invalid F j.val R (L j)
def inconsistent := ∑ j : S, conflict F j.val R (L j)

theorem exact_split :
    allMass F S R =
      recovered F S L R + noncanonical F S L R + inconsistent F S L R := by
  unfold allMass recovered noncanonical inconsistent
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => partition F j.val R (L j)

def gap (k : ℕ) := F.success - (S.card:ℝ)*k*rate

variable {k d : ℕ}
  (eligible : F.Eligible S) (ne : S.Nonempty) (live : ∀ v ∈ S, 0 < (F.rows v).m)
  (width : ∀ v ∈ S, (F.rows v).m ≤ k)

include eligible live in
theorem all_bounds : 0 ≤ allMass F S R ∧ allMass F S R ≤ F.success := by
  rw [F.partition S eligible live]
  exact ⟨Finset.sum_nonneg (fun _ _ => (probability_bounds ..).1),
    Finset.sum_le_sum (fun _ _ => (probability_bounds ..).2)⟩

include eligible live width in
theorem combined {g : ℝ} (ng : 0 ≤ g) (sg : g ≤ 1) :
    retainedRate k R g * (gap F S k - (S.card:ℝ)*k*g) ≤ allMass F S R := by
  have bound := Finset.sum_le_sum (s := Finset.univ) fun j : S => fun _ =>
    recovery F j.val (width _ j.property) ng sg R
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul,←F.partition S eligible live] at bound
  refine le_trans (le_of_eq ?_) bound
  unfold gap
  ring

include eligible ne live width

theorem fresh (hd : 0 < d) (known : 1 / (d:ℝ) ≤ gap F S k) :
    let R := repetitions d S.card k
    gap F S k / 4 - noncanonical F S L R - inconsistent F S L R ≤ recovered F S L R := by
  intro n
  have ht := Finset.card_pos.mpr ne
  have hk := live_count F S ne live width
  have pos : 0 < scale d S.card k := by unfold scale; positivity
  have good := combined F S n eligible live width (cut_pos pos).le (cut_small pos)
  rw [charge hd ht hk,exact_split F S L] at good
  have nn : (0:ℝ) ≤ 1/d := by positivity
  have spare := mul_le_mul_of_nonneg_right (half pos k)
    (show 0 ≤ gap F S k - 1/(d:ℝ)/2 by linarith only [known,nn])
  change 1/2 * _ ≤ retainedRate k n _ * _ at spare
  linarith only [known,spare,good]

theorem calibrated (positive : 0 < gap F S k) :
    let d := inverseBudget (gap F S k)
    let R := repetitions d S.card k
    gap F S k / 4 - noncanonical F S L R - inconsistent F S L R ≤ recovered F S L R :=
  fresh F S L eligible ne live width (inverse_spec positive).1 (inverse_spec positive).2.1

omit eligible ne live in
theorem counted (budget : F.indexed.Budget) (d : ℕ) (j : S)
    (H : ShellTicket.Table p) (w : Packet p W)
    (logs : Fin (repetitions d S.card k) → Neighbors F j.val) :
    freshCalls F j.val H w (repetitions d S.card k) logs ≤
      (1 + 2*d*S.card*k*(k+2)*k)*(F.Q + F.Nv) + k := by
  refine (cost F j.val H w (width _ j.property) budget _ logs).trans ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right k (polynomial d S.card k)) _)) _

end Cryptix.CertiAkita.Shallow.ShellAdvantage

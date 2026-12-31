import CryptixProofs.CertiAkita.ShellAdvantageRatio

/-!
# From excess bounded-row success to a compatible unknown source

One accepted anchor supplies the common parent and one reply at
every coordinate. The one-shot theorem uses one additional fresh
prover run per coordinate. The calibrated theorem uses a public
success lower bound to choose a polynomial repetition count.

The bounds deduct the actual probabilities of failed digit recoding
and checked signed differences. Neither term is assumed negligible.
The public eligibility condition must hold before sampling. The
reduction uses repeatable initial preparation and counts scalar
queries only.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint
open ShellTicket (rate)
attribute [local irreducible] ShellTicket.rate

private theorem optimize {a t δ : ℝ} {k : ℕ} {n : ℕ} (nt : 0 < (n:ℝ))
    (t_eq : t = (a - n*k*δ) / n)
    {y : ℝ}
    (ineq : (k+1:ℝ) * t^k * a ≤ y + n*(((k+1:ℝ)*t^k*δ + t^(k+1))*k)) :
    t^k * (a - n*k*δ) ≤ y := by
  have eq : t * n = a - n*k*δ := ((div_eq_iff nt.ne').mp t_eq.symm).symm
  have same := congrArg (fun z => k * t^k * z) eq
  rw [pow_succ] at ineq
  linarith only [same,ineq]

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W)
  (S : Finset (Site p)) (L : ∀ j : S, ShellJoint.Layout (F.rows j.val)) {k : ℕ}
  (eligible : F.Eligible S) (ne : S.Nonempty) (live : ∀ v ∈ S, 0 < (F.rows v).m)
  (width : ∀ v ∈ S, (F.rows v).m ≤ k)

include eligible ne live width

/-- No threshold guess and no amplification. The power loss depends
on the number of required coordinates and the allowed parent set. -/
theorem one_shot (positive : 0 < gap F S k) :
    (gap F S k / S.card)^k * gap F S k -
      noncanonical F S L 1 - inconsistent F S L 1 ≤ recovered F S L 1 := by
  have nt : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  let t := gap F S k / S.card
  have pt : 0 < t := div_pos positive nt
  have ineq := Finset.sum_le_sum (s := Finset.univ) fun j : S => fun _ =>
    one_site F j.val (width _ j.property) pt
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul,←F.partition S eligible live] at ineq
  have lower : t^k * gap F S k ≤ allMass F S 1 := optimize (a := F.success) (δ := rate) (k := k) nt rfl ineq
  rw [exact_split F S L] at lower
  change t^k * _ - _ - _ ≤ _
  linarith only [lower]

/-- If original acceptance covers twice the sampling allowance, the
guaranteed extraction mass before the two deductions is at least one
eighth of acceptance. -/
theorem above_floor (positive : 0 < F.success)
    (floor : 2*((S.card:ℝ)*k*rate) ≤ F.success) :
    let d := inverseBudget (F.success / 2)
    let R := repetitions d S.card k
    F.success / 8 - noncanonical F S L R - inconsistent F S L R ≤ recovered F S L R := by
  intro d R
  have gap_le : F.success / 2 ≤ gap F S k := by unfold gap;linarith only [floor]
  have h := inverse_spec (half_pos positive)
  have lower := fresh F S L eligible ne live width h.1 (h.2.1.trans gap_le)
  change gap F S k / 4 - noncanonical F S L R - inconsistent F S L R ≤
    recovered F S L R at lower
  linarith only [gap_le,lower]

omit eligible ne live in
theorem one_calls (budget : F.indexed.Budget) (j : S) (H : ShellTicket.Table p)
    (w : Packet p W) (logs : Fin 1 → Neighbors F j.val) :
    freshCalls F j.val H w 1 logs ≤ (1+k)*(F.Q+F.Nv) + k := by
  simpa only [one_mul] using cost F j.val H w (width _ j.property) budget 1 logs

end Cryptix.CertiAkita.Shallow.ShellAdvantage

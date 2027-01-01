import CryptixProofs.CertiAkita.LinkCombinedChecks

/-!
# Error of the interactive fixed-matrix test

The two field roots are counted conditionally on all sign pairs.
The power roots are counted conditionally on the whole prefix,
including the two field points. A bad scaled cell is charged once
using the 704 sign probes. No randomness assumption is made on
the prover's choices.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiFRI.P3 (Fp5Model)
open LinkSign (K Signs claimed observed mix Bad Good Wrong)
open LinkLift (Diagonals Bounded table evalAt)


open Cryptix.CertiFRI.Oracle

variable {I J L : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    [Field L] [Fintype L]

theorem moment_rate (φ : K →+* L) (X : I → J → K) (c : Claims I J L)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32) :
    FractionLE (MomentMiss X c) (130 / (Fintype.card L : ℝ)) := by
  apply LinkSign.conditional_rate (fun s rs => MomentMiss X c (s,rs))
  intro s
  by_cases discrepancy : ¬Bad X ∧ Bounded (c.moments s) ∧ c.moments s ≠ actual X c s
  · obtain ⟨small,bounded,wrong⟩ := discrepancy
    have real : Bounded (actual X c s) :=
      LinkLift.table_bounded (c.a s) (c.b s) cells (small_cells small)
    exact (LinkLift.mismatch_extension_rate φ bounded real wrong).mono_left fun _ h => h.2.2.2
  · refine (FractionLE.false.mono_right (by positivity :
      (0 : ℝ) ≤ 130 / (Fintype.card L : ℝ))).mono_left ?_
    intro rs h
    exact discrepancy ⟨h.1,h.2.1,h.2.2.1⟩

theorem batch_rate (φ : K →+* L) (X : I → J → K) (c : Claims I J L) :
    FractionLE (fun x : Sample I J L =>
      Wrong X x.1.1 (c.reports x.1) ∧ Equality φ X c x.1 x.2)
      (704 / (Fintype.card L : ℝ)) := by
  apply LinkSign.conditional_rate (fun (u : Prefix I J L) (w : L) =>
    Wrong X u.1 (c.reports u) ∧ Equality φ X c u w)
  intro u
  by_cases wrong : Wrong X u.1 (c.reports u)
  · have bound := LinkSign.probe_extension_rate φ X u.1 (c.reports u)
      (evalAt (c.moments u.1) u.2.1 u.2.2) (evalAt (actual X c u.1) u.2.1 u.2.2) wrong
    exact bound.mono_left fun _ h => h.2
  · refine (FractionLE.false.mono_right (by positivity :
      (0 : ℝ) ≤ 704 / (Fintype.card L : ℝ))).mono_left ?_
    intro w h
    exact wrong h.1

theorem joint_extension_rate (φ : K →+* L) (X : I → J → K) (c : Claims I J L)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32) :
    FractionLE (Miss φ X c)
      (1/2^290 + 130 / (Fintype.card L : ℝ) + 704 / (Fintype.card L : ℝ)) := by
  have signs : FractionLE (fun u : Prefix I J L => SignMiss X u.1) (1/2^290) :=
    (LinkSign.false_accept_704 X).comap Balanced.fst
  have first : FractionLE (fun x : Sample I J L =>
      SignMiss X x.1.1 ∨ MomentMiss X c x.1)
      (1/2^290 + 130 / (Fintype.card L : ℝ)) :=
    (signs.or (moment_rate φ X c cells)).comap Balanced.fst
  apply (first.or (batch_rate φ X c)).mono_left
  rintro x ⟨accepted,invalid⟩
  by_cases sign : SignMiss X x.1.1
  · exact .inl (.inl sign)
  by_cases moment : MomentMiss X c x.1
  · exact .inl (.inr moment)
  right
  refine ⟨?_,accepted.2.2⟩
  by_contra reports
  exact invalid (correct_of_checks accepted sign moment reports)

theorem compact_rate (φ : K →+* L) (X : I → J → K) (c : Claims I J L)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32) :
    FractionLE (Miss φ X c) (1/2^290 + 834 / (Fintype.card L : ℝ)) := by
  apply (joint_extension_rate φ X c cells).mono_right
  exact le_of_eq (by rw [add_assoc,← add_div]; norm_num)

end Cryptix.CertiAkita.LinkCombined

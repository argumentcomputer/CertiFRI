import CryptixProofs.CertiAkita.QuadBatchData

/-!
# Conditional discrepancy sets

A false diagonal table can first disappear at a bit point where
all five row evaluations agree, or at a component point where the
different rows combine to the same scalar. Outside these two sets,
equal probe coefficients cannot rescue the discrepancy. A differing
probe coefficient gives a nonzero polynomial in the final variable.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadBatch

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open QuadField (p K E L model)
open QuadDraw (Limited)
open LinkLift (Diagonals evalAt row)
open scoped Classical


private theorem univariate {T : Type} [Field T] [Fintype T] {n : ℕ}
    (xs ys : Fin (n+1) → T) (diff : ∃ i, xs i ≠ ys i) :
    Limited (fun x => (∑ i, xs i * x^i.val) = ∑ i, ys i * x^i.val) n := by
  obtain ⟨s,size,hit⟩ := LinkLift.univariate_rate xs ys diff
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at size
  exact ⟨s,Nat.cast_le.mp size,hit⟩

private theorem impossible {T : Type} {P : T → Prop} {n : ℕ}
    (never : ∀ x, P x → False) : Limited P n :=
  ⟨∅,by simp,fun x hx => (never x hx).elim⟩

def RowsAgree (d d' : Diagonals) (r : L) : Prop :=
  d ≠ d' ∧ ∀ k, row d r k = row d' r k

def MomentsAgree (d d' : Diagonals) (r s : L) : Prop :=
  d ≠ d' ∧ evalAt d r s = evalAt d' r s

def Collision (d d' : Diagonals) (v v' : Reports) (r s w : L) : Prop :=
  eval d v r s w = eval d' v' r s w

variable {d d' : Diagonals} {v v' : Reports}

theorem row_limit (hd : LinkLift.Bounded d) (hd' : LinkLift.Bounded d') :
    Limited (RowsAgree d d') 126 := by
  by_cases same : d = d'
  · exact impossible fun _ h => h.1 same
  have diff : ∃ k t, (d k t : L) ≠ (d' k t : L) := by
    by_contra! eq
    exact same ((diagonals_eq hd hd').mp eq)
  obtain ⟨k,t,wrong⟩ := diff
  have bound := univariate (n := 126) (fun j => (d k j : L))
    (fun j => (d' k j : L)) ⟨t,wrong⟩
  exact bound.mono fun _ h => h.2 k

theorem moment_limit (d d' : Diagonals) (r : L) (live : ¬ RowsAgree d d' r) :
    Limited (MomentsAgree d d' r) 4 := by
  by_cases same : d = d'
  · exact impossible fun _ h => h.1 same
  have diff : ∃ k, row d r k ≠ row d' r k := by
    by_contra! eq
    exact live ⟨same,eq⟩
  apply (univariate (n := 4) (row d r) (row d' r) diff).mono
  intro s h
  rw [← LinkLift.eval_rows,← LinkLift.eval_rows]
  exact h.2

theorem report_limit (hv : Bounded v) (hv' : Bounded v') (bad : d ≠ d' ∨ v ≠ v')
    (r s : L) (live : ¬ MomentsAgree d d' r s) :
    Limited (Collision d d' v v' r s) 704 := by
  by_cases same : v = v'
  · have wrong : d ≠ d' := bad.resolve_right (not_not.mpr same)
    apply impossible
    intro w equal
    unfold Collision eval at equal
    rw [same] at equal
    exact live ⟨wrong,add_right_cancel equal⟩
  · have diff : ∃ i, (v i : L) ≠ (v' i : L) := by
      by_contra! eq
      exact same ((reports_eq hv hv').mp eq)
    exact LinkSign.power_roots (evalAt d r s) (evalAt d' r s)
      (fun i => (v i : L)) (fun i => (v' i : L)) diff

end Cryptix.CertiAkita.QuadBatch

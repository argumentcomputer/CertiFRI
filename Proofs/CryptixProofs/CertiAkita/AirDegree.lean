import Cryptix.CertiAkita.AirRelation
import CryptixProofs.CertiAkita.AirLeaf
import CryptixProofs.CertiAkita.AirGates
import CryptixProofs.CertiAkita.OuterChain

/-!
# Degree of the simultaneous outer AIR sum-check

The mixed LogUp leaf is affine in the active row coordinate. The
fourteen arithmetic gates are quadratic. Multiplication by the
respective equality kernels raises these bounds by one, giving
degree at most three even after summing over a Boolean suffix.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128
open OuterGkr (D eq_degree)
open OuterLogUp (mix)

private theorem lift_degree {d e : ℕ} {f : Ext → Ext} (h : D d f) (le : d ≤ e) : D e f := by
  obtain ⟨p, bound, ev⟩ := h
  exact ⟨p, bound.trans le, ev⟩

private theorem leaf_degree (ctx : OuterGkr.Context) (col pre post : List Ext)
    (lam : Ext) (t : Trace) :
    D 1 (fun r => mix lam (leaf ctx col (row (pre ++ r :: post) t))) := by
  conv =>
    arg 2
    ext r
    rw [leaf_affine ctx col pre post t r]
  exact (D.blend _ _).add (D.left lam (D.blend _ _))

variable (ctx : OuterGkr.Context) {n : ℕ} (h : Head n) (ys : List Ext) (lam : Ext) (t : Trace)

theorem summand_degree (pre post : List Ext) :
    D 3 (fun r => summand ctx h ys lam t (pre ++ r :: post)) := by
  have tree := (eq_degree h.z pre post).mul (leaf_degree ctx h.col pre post lam t)
  have arithmetic : D 2 (fun r =>
      OuterRound.horner lam (gates (row (pre ++ r :: post) t))) :=
    gates_degree lam t pre post
  exact (lift_degree tree (by decide : 1+1 ≤ 3)).add
    ((eq_degree ys pre post).mul (D.left (lam * lam) arithmetic))

theorem partial_degree (pre post : List Ext) (j : ℕ) :
    D 3 (fun r => OuterRound.cube (summand ctx h ys lam t) j (pre ++ r :: post)) := by
  induction j generalizing post with
  | zero => exact summand_degree ctx h ys lam t pre post
  | succ j ih =>
    simp only [OuterRound.cube, List.append_assoc, List.cons_append]
    exact (ih (post ++ [0])).add (ih (post ++ [1]))

/-- In particular every round satisfies the existing degree-five
message profile, for arbitrary field inputs and partial points. -/
theorem lowDegree : OuterRound.LowDegree .air n (summand ctx h ys lam t) := by
  intro pre j _
  exact lift_degree (partial_degree ctx h ys lam t pre [] j)
    (by decide : 3 ≤ OuterRound.Stage.air.degree)

end Cryptix.CertiAkita.OuterAir

import CryptixProofs.CertiAkita.ShellCostScript

/-!
# Lowering every override to the original shell oracle

Lift fixed gates to leave one auxiliary digest untouched, and replace
each refreshed call by its single-query implementation. On an extended
input the resulting circuit implements the exact original action and
leaves the auxiliary digest clean. This also applies to inverse circuits.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Qrom
open Qrom.Reprogram
open scoped Classical

variable {p : Plan} {W : Type} [Fintype W]

def slice (ψ : QState (Register p (W × Digest64))) (d : Digest64) :
    QState (Register p W) := fun t => ψ (t.1,t.2.1,t.2.2,d)

private theorem regroup (ψ : QState (Register p (W × Digest64))) :
    sqNorm ψ = ∑ d, sqNorm (slice ψ d) := by
  let e : Digest64 × Register p W ≃ Register p (W × Digest64) :=
    ⟨fun t => (t.2.1,t.2.2.1,t.2.2.2,t.1), fun t => (t.2.2.2,t.1,t.2.1,t.2.2.1),
      fun _ => rfl,fun _ => rfl⟩
  rw [sqNorm,← Equiv.sum_comp e,Fintype.sum_prod_type]
  rfl

def liftGate (U : Iso p W) (ψ : QState (Register p (W × Digest64))) :
    QState (Register p (W × Digest64)) :=
  fun t => U (euclidean (slice ψ t.2.2.2)) (t.1,t.2.1,t.2.2.1)

theorem lift_unit (U : Iso p W) : IsUnitary (liftGate U) where
  map_add ψ φ := by
    funext ⟨k,y,w,d⟩
    exact congrArg (fun v : Vec p W => v (k,y,w))
      (U.map_add (euclidean (slice ψ d)) (euclidean (slice φ d)))
  map_smul c ψ := by
    funext ⟨k,y,w,d⟩
    exact congrArg (fun v : Vec p W => v (k,y,w)) (U.map_smul c (euclidean (slice ψ d)))
  preserve_sqNorm ψ := by
    rw [regroup,regroup]
    refine Finset.sum_congr rfl fun d _ => ?_
    change sqNorm (U (euclidean (slice ψ d))).ofLp = _
    rw [← euclidean_sq]
    change ‖U (euclidean (slice ψ d))‖^2 = _
    rw [LinearIsometryEquiv.norm_map,euclidean_sq]

theorem lift_extend (U : Iso p W) (ψ : Vec p W) :
    euclidean (liftGate U (extend ψ).ofLp) = extend (U ψ) := by
  let c : ℂ := ((Real.sqrt (Fintype.card Digest64 : ℝ) : ℝ) : ℂ)⁻¹
  have eq (d : Digest64) : euclidean (slice (extend ψ).ofLp d) = c • ψ := by
    ext t
    change ψ t / ((Real.sqrt (Fintype.card Digest64 : ℝ) : ℝ) : ℂ) = c * ψ t
    rw [div_eq_mul_inv,mul_comm]
  ext ⟨k,y,w,d⟩
  change U (euclidean (slice (extend ψ).ofLp d)) (k,y,w) = _
  rw [eq,U.map_smul]
  change c * U ψ (k,y,w) =
    U ψ (k,y,w) / ((Real.sqrt (Fintype.card Digest64 : ℝ) : ℝ) : ℂ)
  rw [div_eq_mul_inv,mul_comm]

namespace Circuit

def direct : Circuit p W → Prop
  | .fixed _ => True
  | .call c => c = none
  | .seq a b => direct a ∧ direct b

def lower : Circuit p W → Circuit p (W × Digest64)
  | .fixed U => .fixed (reversible _ (lift_unit U))
  | .call none => .call none
  | .call (some (x,d)) => physical x d
  | .seq a b => .seq a.lower b.lower

theorem lower_direct (c : Circuit p W) : c.lower.direct := by
  induction c with
  | fixed => exact True.intro
  | call a =>
    rcases a with _|⟨x,d⟩
    · rfl
    · exact ⟨trivial,rfl,trivial,trivial⟩
  | seq a b ha hb => exact ⟨ha,hb⟩

theorem lower_calls (c : Circuit p W) : c.lower.calls = c.calls := by
  induction c with
  | fixed => rfl
  | call a => rcases a with _|⟨_,_⟩ <;> rfl
  | seq a b ha hb => rw [lower,calls,calls,ha,hb]

theorem lower_eval (H : ShellTicket.Table p) (c : Circuit p W) (ψ : Vec p W) :
    c.lower.eval H (extend ψ) = extend (c.eval H ψ) := by
  induction c generalizing ψ with
  | fixed U => exact lift_extend U ψ
  | call a =>
    rcases a with _|⟨x,d⟩
    · rfl
    · exact physical_eval x d H ψ
  | seq a b ha hb =>
    simp only [lower,eval,LinearIsometryEquiv.trans_apply,ha,hb]

end Circuit

/-- Each circuit block has a realization charging only calls to the
original oracle. The witnesses are uniform over H. -/
inductive Realizes (p : Plan) : {X Y : Type} → Script p X Y → ℕ → Prop where
  | gates {X : Type} [Fintype X] (c : Circuit p X) (physical : Circuit p (X × Digest64))
      (raw : physical.direct)
      (same : ∀ H ψ, physical.eval H (extend ψ) = extend (c.eval H ψ)) :
      Realizes p (.gates c) physical.calls
  | add {X : Type} (n : ℕ) (x : Lane p) : Realizes p (.add (W := X) n x) 0
  | drop {X : Type} (n : ℕ) (x : Lane p) : Realizes p (.drop (W := X) n x) 0
  | select {X : Type} (P : Register p X → Prop) : Realizes p (.select P) 0
  | seq {X Y Z : Type} {a : Script p X Y} {b : Script p Y Z} {m n : ℕ} :
    Realizes p a m → Realizes p b n → Realizes p (a.seq b) (m+n)

omit [Fintype W] in
theorem Script.realizes {V : Type} (script : Script p W V) : Realizes p script script.calls := by
  induction script with
  | gates c =>
    rw [Script.calls,← c.lower_calls]
    exact .gates c c.lower c.lower_direct (fun H => Circuit.lower_eval H c)
  | add n x => exact .add n x
  | drop n x => exact .drop n x
  | select P => exact .select P
  | seq a b ha hb => exact .seq ha hb

end Cryptix.CertiAkita.Shallow.ShellCost

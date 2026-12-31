import CryptixProofs.CertiAkita.WeightedFoldMarkerHistory
import CryptixProofs.CertiAkita.WeightedPeel

/-!
# One event for weighted setup, sum-check and subfold reconstruction

The sum-check update and the coset-fold test read the same extension
challenge. Each is determined by the current key and prior observations
before reading its answer. The two setup keys have different round tags.
The first-round parameter inequalities therefore allow the original
setup budget to cover all five keys.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiFRI.Oracle Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open scoped Classical

/-- A failed history lookup cannot add a line event. The earlier
sum-check marker includes failures to scan the previous challenges. -/
def prior (D : Table) (k : WhirQromX) : Option (List EF) :=
  (Steps.decodeKey k).bind fun t => history D t.1.val t.2.1

/-- When two coordinates have been drawn the most recent one is at
the head of the list. The third case needs both, in chronological order. -/
def line (b : Steps.Start) : List EF → Fp5Model → Prop
  | [] => Peel.bad₀ b.active b.rho.toModel b.gamma.toModel
  | [a] => Peel.bad₁ b.active b.rho.toModel b.gamma.toModel a.toModel
  | a₁ :: a₀ :: _ => Peel.bad₂ b.active b.rho.toModel b.gamma.toModel a₀.toModel a₁.toModel

def extra (scope : Scope) (D : Table) (k : WhirQromX) (y : WhirQromY) :=
  ∃ b t xs, Steps.current scope D k = some (b,t) ∧ prior D k = some xs ∧
    Peel.lineAnswer (line b xs) y

def joint (scope : Scope) : Test := fun D k y =>
  Steps.joint scope D k y ∨ extra scope D k y

theorem step_clean {scope : Scope} {D : Table} (clean : ¬Trouble (joint scope) D) :
    ¬Trouble (Steps.joint scope) D := by
  rintro (c | ⟨k,y,stored,bad⟩)
  · exact clean (.inl c)
  · exact clean (.inr ⟨k,y,stored,.inl bad⟩)

theorem prior_stable {D : Table} {x : WhirQromX} {u : WhirQromY}
    (nc : ¬DbHasCollision whirObs D) (absent : D x = none) (fresh : u 0 ∉ touched D)
    (k : WhirQromX) (safe : u 0 ∉ keyRefDigests k) :
    prior (Function.update D x (some u)) k = prior D k := by
  unfold prior
  cases eq : Steps.decodeKey k with
  | none => rw [Option.bind_none, Option.bind_none]
  | some info =>
    unfold Steps.decodeKey at eq
    obtain ⟨⟨r,s,b⟩,key,eq⟩ := Option.bind_eq_some_iff.mp eq
    dsimp only at eq
    split at eq
    · cases eq
      rw [Option.bind_some,Option.bind_some]
      exact history_stable nc absent fresh _ _ (fun e => safe (e ▸ (Steps.key_prior key).1))
    · cases eq

theorem stable_joint (scope : Scope) : Stable (joint scope) := by
  intro D x u clean free remote k y safe
  have prev : u 0 ∉ keyRefDigests k := fun h => safe (Finset.mem_union_right _ h)
  unfold joint extra
  rw [Steps.stable_joint scope D x u clean free remote k y safe,
    Steps.current_stable scope clean free remote k prev,prior_stable clean free remote k prev]

theorem line_step_rate (b : Steps.Start) (xs : List EF) (t : StepTarget) :
    FractionLE (fun y => Peel.lineAnswer (line b xs) y ∨
      t.bad (b.active.candidates b.rho.toModel b.gamma.toModel) y)
      ((1/32:ℝ)/2^259) := by
  cases xs with
  | nil => exact Peel.joint_rate₀ _ _ _ _
  | cons a xs =>
    cases xs with
    | nil => exact Peel.joint_rate₁ _ _ _ _ _
    | cons _ _ => exact Peel.joint_rate₂ _ _ _ _ _ _

/-- No assumption of independence of the line and sum-check events.
The common challenge is sampled once, with the setup rate reserved for
the other two rounds. -/
theorem joint_rate (scope : Scope) (D : Table) (k : WhirQromX) :
    FractionLE (joint scope D k) (((3:ℝ)/4) / 2^259) := by
  cases h : Steps.current scope D k with
  | none =>
    refine (Steps.joint_rate scope D k).mono_left ?_
    rintro y (bad|⟨_,_,_,e,_⟩)
    · exact bad
    · rw [h] at e
      cases e
  | some pair =>
    obtain ⟨b,t⟩ := pair
    cases p : prior D k with
    | none =>
      refine (Steps.joint_rate scope D k).mono_left ?_
      rintro y (bad|⟨_,_,_,_,e,_⟩)
      · exact bad
      · rw [p] at e
        cases e
    | some xs =>
      refine ((line_step_rate b xs t).mono_right
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))).mono_left ?_
      rintro y ((setup|⟨base,target,e,bad⟩)|⟨base,target,zs,e,v,bad⟩)
      · exact False.elim (Steps.excludes_setup h y setup)
      · cases h.symm.trans e
        exact .inr bad
      · cases h.symm.trans e
        cases p.symm.trans v
        exact .inl bad

variable {scope : Scope} {base : Steps.Start} {D : Table} {u : Updates}
  {c : TwoCursor} {t : V7Challenger}

theorem line_actual (b : Steps.Start) (u : Updates) (j : Fin 3) :
    line b (earlier u j.castSucc) = Peel.lineBad b.active b.rho.toModel b.gamma.toModel u j := by
  fin_cases j <;> rfl

theorem no_line_bad (clean : ¬ Trouble (joint scope) D)
    (start : Steps.readStart scope D t.state = some base) (hm : ChMeta t 2 t.state .empty)
    (run : u.Replay D c t base.claim) (j : Fin 3) :
    ¬Peel.lineBad base.active base.rho.toModel base.gamma.toModel u j (u.alpha j).toModel := by
  intro bad
  have priorEq : prior D (Steps.stepKey u j) = some (earlier u j.castSucc) := by
    rw [prior,Steps.stepKey,Steps.decode_key,Option.bind_some]
    exact history_actual (step_clean clean) start hm run j.castSucc
  obtain ⟨_,scan⟩ := scan_actual (step_clean clean) start hm run j
  obtain ⟨_,_,_,_,key,_⟩ := run.2.2.2.2.1 j
  have rebuilt := Steps.rebuild (step_clean clean) start hm run j
  refine clean (.inr ⟨Steps.stepKey u j, u.block j,key,.inr
    ⟨_,_,_,rebuilt.current_eq,priorEq,?_⟩⟩)
  rw [line_actual,Peel.lineAnswer,scan]
  exact bad

theorem lines_clean (clean : ¬ Trouble (joint scope) D)
    (start : Steps.readStart scope D t.state = some base) (hm : ChMeta t 2 t.state .empty)
    (run : u.Replay D c t base.claim) :
    Peel.Clean base.active base.rho.toModel base.gamma.toModel u :=
  no_line_bad clean start hm run

end Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker

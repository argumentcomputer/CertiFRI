import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Two calls for a key-dependent change of oracle answers

Load the simulated table entry into a clean register. Recover the
original response by the inverse permutation at the queried key and
apply the original oracle action under that control. A second query
returns the scratch register to its blank state. All gates outside
these two queries are independent of the sampled oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Duplex.Recode

open Cryptix.CertiFRI.Qrom Qrom
open scoped Classical

variable {X Y W : Type} (e : X → Equiv.Perm Y) (op : Y → Equiv.Perm Y) (blank : Y)

abbrev State (X Y W : Type) := X × Y × Y × W

def layout : State X Y W ≃ (X × Y × W) × Y where
  toFun s := ((s.1,s.2.2),s.2.1)
  invFun p := (p.1.1,p.2,p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def control : Equiv.Perm (State X Y W) where
  toFun s := (s.1,s.2.1,op ((e s.1).symm s.2.1) s.2.2.1,s.2.2.2)
  invFun s := (s.1,s.2.1,(op ((e s.1).symm s.2.1)).symm s.2.2.1,s.2.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

def slice (ψ : QState (State X Y W)) (y : Y) : QState (X × Y × W) :=
  fun v => ψ (layout.symm (v,y))

def liftStep (F : QState (X × Y × W) → QState (X × Y × W))
    (ψ : QState (State X Y W)) : QState (State X Y W) :=
  fun v => F (slice ψ v.2.1) (v.1,v.2.2)

variable [Fintype X] [Fintype Y] [Fintype W]

theorem lift_unitary {F : QState (X × Y × W) → QState (X × Y × W)}
    (h : IsUnitary F) : IsUnitary (liftStep F) where
  map_add ψ φ := by
    funext v
    exact congrFun (h.map_add (slice ψ v.2.1) (slice φ v.2.1)) _
  map_smul c ψ := by
    funext v
    exact congrFun (h.map_smul c (slice ψ v.2.1)) _
  preserve_sqNorm ψ := by
    have slices (φ : QState (State X Y W)) :
        sqNorm φ = ∑ y : Y, sqNorm (slice φ y) := by
      rw [sqNorm, ← Equiv.sum_comp layout.symm, Fintype.sum_prod_type_right]
      rfl
    rw [slices, slices ψ]
    exact Finset.sum_congr rfl fun y _ => h.preserve_sqNorm (slice ψ y)

variable [DecidableEq Y]

def clean (ψ : QState (X × Y × W)) : QState (State X Y W) :=
  fun s => if s.2.1 = blank then ψ (s.1,s.2.2) else 0

def ask (u : Y) : Equiv.Perm Y := Equiv.swap blank u

omit [Fintype Y] in
theorem ask_blank (u : Y) : ask blank u blank = u := Equiv.swap_apply_left _ _

theorem clean_norm (ψ : QState (X × Y × W)) : sqNorm (clean blank ψ) = sqNorm ψ := by
  rw [sqNorm, ← Equiv.sum_comp layout.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (∑ y : Y, ‖if y = blank then ψ a else 0‖ ^ 2) = ‖ψ a‖ ^ 2
  rw [Finset.sum_eq_single blank]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

theorem lift_clean {F : QState (X × Y × W) → QState (X × Y × W)}
    (h : IsUnitary F) (ψ : QState (X × Y × W)) :
    liftStep F (clean blank ψ) = clean blank (F ψ) := by
  funext v
  have part : slice (clean blank ψ) v.2.1 = if v.2.1 = blank then ψ else 0 := by
    funext s
    change (if v.2.1 = blank then ψ s else 0) = _
    split <;> rfl
  rw [liftStep, part]
  split <;> simp only [clean, *,↓reduceIte,h.map_zero,Pi.zero_apply]

theorem measure_clean (ψ : QState (X × Y × W)) (P : W → Prop) :
    measProb (fun v => P v.2.2.2) (clean blank ψ) = measProb (fun v => P v.2.2) ψ := by
  have project : proj (fun v => P v.2.2.2) (clean blank ψ) =
      clean blank (proj (fun v => P v.2.2) ψ) := by
    funext ⟨x,y,u,w⟩
    by_cases hw : P w <;> simp [proj,clean,hw]
  rw [measProb, project, clean_norm]
  rfl

def tables : (X → Y) ≃ (X → Y) := Equiv.piCongrRight e

omit [Fintype X] [Fintype Y] [Fintype W] in
theorem two_calls (H : X → Y) (ψ : QState (X × Y × W)) :
    let call := stdOraclePerm (W_rest := Y × W) (ask blank) (tables e H)
    permUnitary call (permUnitary (control e op) (permUnitary call (clean blank ψ))) =
      clean blank (permUnitary (stdOraclePerm op H) ψ) := by
  intro call
  funext ⟨x,y,u,w⟩
  let t := Equiv.swap blank (e x (H x))
  change (if t (t y) = blank then
    ψ (x,(op ((e x).symm (t y))).symm u,w) else 0) =
    (if y = blank then ψ (x,(op (H x)).symm u,w) else 0)
  rw [show t (t y) = y from Equiv.swap_apply_self ..]
  by_cases hy : y = blank
  · rw [hy,show t blank = e x (H x) from Equiv.swap_apply_left ..,Equiv.symm_apply_apply]
  · simp only [hy,↓reduceIte]

variable (A : Prover X Y W)

def simulator : Prover X Y (Y × W) where
  init := clean blank A.init
  norm := (clean_norm blank A.init).trans A.norm
  step j := if j % 2 = 0 then liftStep (A.step (j/2)) else permUnitary (control e op)
  unitary j := by
    split
    · exact lift_unitary (A.unitary _)
    · exact isUnitary_permUnitary _

private theorem even (i : ℕ) :
    (simulator e op blank A).step (2*i) = liftStep (A.step i) := by
  simp only [simulator,show 2*i % 2 = 0 by omega,show 2*i/2 = i by omega,↓reduceIte]

private theorem odd (i : ℕ) :
    (simulator e op blank A).step (2*i+1) = permUnitary (control e op) := by
  simp only [simulator,show (2*i+1) % 2 ≠ 0 by omega,↓reduceIte]

omit [DecidableEq Y] in
private theorem succ (A : Prover X Y W) (H : X → Y) (i : ℕ) :
    runWithOracle H A.step (permOracleV op) A.init (i+1) =
      permUnitary (stdOraclePerm op H) (A.step i (runWithOracle H A.step (permOracleV op) A.init i)) :=
  rfl

theorem run (H : X → Y) (Q : ℕ) :
    runWithOracle (tables e H) (simulator e op blank A).step (permOracleV (ask blank))
      (simulator e op blank A).init (2*Q) =
    clean blank (runWithOracle H A.step (permOracleV op) A.init Q) := by
  induction Q with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega,succ,succ,odd,even,ih,lift_clean _ (A.unitary j),
      two_calls, succ]

variable [DecidableEq X]

theorem probability_eq (Q : ℕ) (P : W → (X → Y) → Prop) :
    probability A op Q (fun w H => P w (tables e H)) =
      probability (simulator e op blank A) (ask blank) (2*Q) (fun w H => P w.2 H) := by
  unfold probability
  congr 1
  symm
  rw [← Equiv.sum_comp (tables e)]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [even,run,lift_clean _ (A.unitary Q)]
  exact measure_clean blank _ (fun w => P w (tables e H))

end Cryptix.CertiAkita.V7Duplex.Recode

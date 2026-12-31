import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Simulating indexed queries by whole-vector queries

The simulator keeps the original index, scalar answer and work register
in its private workspace. Its public answer register starts blank.
One query reads the vector, a controlled permutation updates the scalar
answer at the chosen index, and a second query restores the blank.
The identity holds for arbitrary superpositions and for each oracle.
Currying then gives the same probability over a uniform oracle, even
when the measured work register chooses the marked key.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

namespace VectorOracle

variable {X Y W : Type} {k : ℕ}

private abbrev ScalarState (X Y W : Type) (k : ℕ) := (X × Fin k) × Y × W
private abbrev VectorState (X Y W : Type) (k : ℕ) := X × (Fin k → Y) × Fin k × Y × W

private def split (X Y W : Type) (k : ℕ) :
    VectorState X Y W k ≃ ScalarState X Y W k × (Fin k → Y) where
  toFun s := (((s.1, s.2.2.1), s.2.2.2), s.2.1)
  invFun p := (p.1.1.1, p.2, p.1.1.2, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The whole-vector oracle adds each lane by the same permutation
family used for an indexed query. -/
def operation (op : Y → Equiv.Perm Y) (u : Fin k → Y) : Equiv.Perm (Fin k → Y) :=
  Equiv.piCongrRight fun i => op (u i)

private def blank (k : ℕ) (y₀ : Y) : Fin k → Y := fun _ => y₀

private theorem operation_blank (op : Y → Equiv.Perm Y) (y₀ : Y)
    (hop : ∀ u, op u y₀ = u) (u : Fin k → Y) :
    operation op u (blank k y₀) = u := by
  funext i
  exact hop (u i)

private theorem operation_symm (op : Y → Equiv.Perm Y)
    (inv : ∀ u, Function.Involutive (op u)) (u b : Fin k → Y) :
    (operation op u).symm b = operation op u b := by
  apply (operation op u).injective
  rw [Equiv.apply_symm_apply]
  funext i
  exact (inv (u i) (b i)).symm

/-- Read a lane coherently. The control registers remain unchanged. -/
private def select (op : Y → Equiv.Perm Y) : Equiv.Perm (VectorState X Y W k) where
  toFun s := (s.1, s.2.1, s.2.2.1, op (s.2.1 s.2.2.1) s.2.2.2.1, s.2.2.2.2)
  invFun s := (s.1, s.2.1, s.2.2.1, (op (s.2.1 s.2.2.1)).symm s.2.2.2.1, s.2.2.2.2)
  left_inv s := by simp
  right_inv s := by simp

private def liftStep (U : QState (ScalarState X Y W k) → QState (ScalarState X Y W k))
    (ψ : QState (VectorState X Y W k)) : QState (VectorState X Y W k) :=
  fun s => U (fun a => ψ ((split X Y W k).symm (a, s.2.1))) ((split X Y W k) s).1

variable [Fintype X] [Fintype Y] [Fintype W]

private theorem lift_unitary
    {U : QState (ScalarState X Y W k) → QState (ScalarState X Y W k)}
    (h : IsUnitary U) : IsUnitary (liftStep U) where
  map_add ψ φ := by
    funext s
    exact congrFun (h.map_add (fun a => ψ ((split X Y W k).symm (a, s.2.1)))
      (fun a => φ ((split X Y W k).symm (a, s.2.1)))) _
  map_smul c ψ := by
    funext s
    exact congrFun (h.map_smul c (fun a => ψ ((split X Y W k).symm (a, s.2.1)))) _
  preserve_sqNorm ψ := by
    have slices (φ : QState (VectorState X Y W k)) :
        sqNorm φ = ∑ b : Fin k → Y, sqNorm (fun a => φ ((split X Y W k).symm (a, b))) := by
      rw [sqNorm, ← Equiv.sum_comp (split X Y W k).symm, Fintype.sum_prod_type_right]
      rfl
    rw [slices, slices ψ]
    exact Finset.sum_congr rfl fun b _ =>
      h.preserve_sqNorm (fun a => ψ ((split X Y W k).symm (a, b)))

variable [DecidableEq Y]

private def clean (y₀ : Y) (ψ : QState (ScalarState X Y W k)) :
    QState (VectorState X Y W k) :=
  fun s => if s.2.1 = blank k y₀ then ψ ((split X Y W k) s).1 else 0

private theorem clean_sq (y₀ : Y) (ψ : QState (ScalarState X Y W k)) :
    sqNorm (clean y₀ ψ) = sqNorm ψ := by
  rw [sqNorm, ← Equiv.sum_comp (split X Y W k).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (∑ b : Fin k → Y, ‖if b = blank k y₀ then ψ a else 0‖ ^ 2) = ‖ψ a‖ ^ 2
  rw [Finset.sum_eq_single (blank k y₀)]
  · simp
  · intro b _ hne
    simp [hne]
  · simp

private theorem lift_clean (y₀ : Y)
    {U : QState (ScalarState X Y W k) → QState (ScalarState X Y W k)}
    (h : IsUnitary U) (ψ : QState (ScalarState X Y W k)) :
    liftStep U (clean y₀ ψ) = clean y₀ (U ψ) := by
  funext s
  by_cases hb : s.2.1 = blank k y₀
  · simp only [liftStep, clean, split, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hb, ↓reduceIte]
  · simp only [liftStep, clean, split, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hb, ↓reduceIte]
    exact congrFun h.map_zero _

private theorem measure_clean (y₀ : Y) (ψ : QState (ScalarState X Y W k)) (P : W → Prop) :
    measProb (fun s => P s.2.2.2.2) (clean y₀ ψ) = measProb (fun a => P a.2.2) ψ := by
  have project : proj (fun s => P s.2.2.2.2) (clean y₀ ψ) =
      clean y₀ (proj (fun a => P a.2.2) ψ) := by
    funext ⟨x, b, i, y, w⟩
    by_cases hp : P w <;> simp [proj, clean, split, hp]
  rw [measProb, project, clean_sq]
  rfl

omit [Fintype X] [Fintype W] [Fintype Y] in
private theorem double_call (op : Y → Equiv.Perm Y) (y₀ : Y)
    (hop : ∀ u, op u y₀ = u) (inv : ∀ u, Function.Involutive (op u))
    (H : X × Fin k → Y) (ψ : QState (ScalarState X Y W k)) :
    let call := stdOraclePerm (W_rest := Fin k × Y × W) (operation op) (Function.curry H)
    permUnitary call (permUnitary (select op) (permUnitary call (clean y₀ ψ))) =
      clean y₀ (permUnitary (stdOraclePerm op H) ψ) := by
  intro call
  funext ⟨x, b, i, y, w⟩
  let u := Function.curry H x
  let e := operation op u
  have twice : e.symm (e.symm b) = b :=
    (operation_symm op inv u (e.symm b)).trans (e.apply_symm_apply b)
  have read : e.symm (blank k y₀) = u :=
    (operation_symm op inv u _).trans (operation_blank op y₀ hop u)
  change (if e.symm (e.symm b) = blank k y₀ then
            ψ ((x,i), (op (e.symm b i)).symm y, w) else 0) =
    (if b = blank k y₀ then ψ ((x,i), (op (u i)).symm y, w) else 0)
  rw [twice]
  by_cases hb : b = blank k y₀
  · rw [hb, read]
  · simp only [hb, ↓reduceIte]

variable (A : Prover (X × Fin k) Y W) (op : Y → Equiv.Perm Y) (y₀ : Y)

/-- At even indices run the original unitary on each vector slice.
At odd indices use the vector just read to update the scalar register.
The algorithm is defined independently of the sampled oracle. -/
def simulator : Prover X (Fin k → Y) (Fin k × Y × W) where
  init := clean y₀ A.init
  norm := (clean_sq y₀ A.init).trans A.norm
  step j := if j % 2 = 0 then liftStep (A.step (j/2)) else permUnitary (select op)
  unitary j := by
    split
    · exact lift_unitary (A.unitary _)
    · exact isUnitary_permUnitary _

private theorem even_step (j : ℕ) :
    (simulator A op y₀).step (2*j) = liftStep (A.step j) := by
  simp only [simulator, show 2*j % 2 = 0 by omega, show 2*j/2 = j by omega, ↓reduceIte]

private theorem odd_step (j : ℕ) :
    (simulator A op y₀).step (2*j+1) = permUnitary (select op) := by
  simp only [simulator, show (2*j+1) % 2 ≠ 0 by omega, ↓reduceIte]

omit [DecidableEq Y] in
private theorem run_succ (M : Prover X Y W) (act : Y → Equiv.Perm Y) (H : X → Y) (j : ℕ) :
    runWithOracle H M.step (permOracleV act) M.init (j+1) =
      permUnitary (stdOraclePerm act H)
        (M.step j (runWithOracle H M.step (permOracleV act) M.init j)) := rfl

variable (hop : ∀ u, op u y₀ = u) (inv : ∀ u, Function.Involutive (op u))

include hop inv in
private theorem run_simulator (H : X × Fin k → Y) (Q : ℕ) :
    runWithOracle (Function.curry H) (simulator A op y₀).step (permOracleV (operation op))
        (simulator A op y₀).init (2*Q) =
      clean y₀ (runWithOracle H A.step (permOracleV op) A.init Q) := by
  induction Q with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega, run_succ, run_succ, odd_step, even_step, ih,
      lift_clean _ (A.unitary j), double_call op y₀ hop inv H, run_succ]

variable [DecidableEq X]

include hop inv in
/-- Exact simulation of an arbitrary event on the measured work register
and the full oracle. The unitary at step `Q` is included in the readout. -/
theorem probability_eq (Q : ℕ) (P : W → (X → Fin k → Y) → Prop) :
    probability A op Q (fun w H => P w (Function.curry H)) =
      probability (simulator A op y₀) (operation op) (2*Q) (fun s H => P s.2.2 H) := by
  let e := Equiv.curry X (Fin k) Y
  unfold probability
  rw [Fintype.card_congr e]
  congr 1
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun H _ => ?_
  have run := run_simulator A op y₀ hop inv H Q
  change runWithOracle (e H) _ _ _ _ = _ at run
  rw [even_step, run, lift_clean _ (A.unitary Q)]
  exact measure_clean y₀ _ (fun w => P w (e H))

end VectorOracle

variable {X Y W : Type} {k : ℕ} [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y] [Nonempty Y] [Fintype W]

/-- A quantum prover with indexed access chooses one key after its
final unitary. The whole-vector mark may be any relation of that key
and its `k` answers whose uniform fraction is bounded at each key. -/
theorem vector_query_bound (key : W → X) (mark : X → (Fin k → Y) → Prop)
    {ε : ℝ} (rate : ∀ x, FractionLE (mark x) ε) (hε : 0 ≤ ε)
    (A : Prover (X × Fin k) Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)
    (hop : ∀ u, op u y₀ = u) (inv : ∀ u, Function.Involutive (op u)) (Q : ℕ) :
    probability A op Q (fun w H => mark (key w) (fun i => H (key w,i))) ≤
      16 * ((2*Q+2 : ℕ) : ℝ)^2 * ε + 2 / Fintype.card (Fin k → Y) := by
  have sim := VectorOracle.probability_eq A op y₀ hop inv Q
    (fun w H => mark (key w) (H (key w)))
  exact sim.trans_le (single_query (fun s : Fin k × Y × W => key s.2.2) mark rate hε
    (VectorOracle.simulator A op y₀) (VectorOracle.operation op) x₀ (fun _ => y₀)
    (VectorOracle.operation_blank op y₀ hop) (2*Q))

end Cryptix.CertiAkita.Qrom

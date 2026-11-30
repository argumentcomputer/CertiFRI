import CertiFriProofs.Theory.Stark.MultiplicityWeight
import CertiFriProofs.Theory.Stark.SweepNodes

/-!
# Boolean columns from the constraints of a circuit

The weight analysis (`MultiplicityWeight.lean`) takes a set of columns to be
boolean and asks, on each row, that they are `0` or `1` (`BoolCols`). A
circuit makes a column boolean with a zero constraint `c * (c - 1)` (Plonky3's
`assert_bool`), or `c * c - c`. This file finds such constraints in a graph and
proves that they give booleanity on every row on which the zeros vanish.

## Contents

* `varColAt`, `oneAt`, `minusOneCol`, `squareCol`: the shapes of the nodes of
  such a constraint: a column of the main or fixed trace, the constant one,
  `c - 1`, `c * c`.
* `boolColOf isOne nodes z`: the column the node `z` forces to be boolean when
  it is `c * (c - 1)`, `(c - 1) * c` or `c * c - c` over nodes before it.
  `getD_sweep_of_boolColOf`: the value of the node is then `x * x - x` for the
  value `x` of the column.
* `boolZeroCols isOne g`: the columns some zero of the graph forces to be
  boolean. `boolCols_boolZeroCols`: on a row on which every zero of the graph
  vanishes, in a ring without zero divisors, these columns are `0` or `1`.
  `source_ne_stage2_of_boolZeroCols`: none of them is a column of the lookup
  trace, so booleanity passes to every row with the same fixed and main
  traces (`BoolCols.of_rowAgree`).

## Assumptions

`isOne : F → Bool` recognises the constant one, with `∀ c, isOne c = true →
ι c = 1`; for a refinement of the field it is the test `c == 1`.

Only these three shapes are recognised. A booleanity constraint gated by a
selector (for instance `isTransition * c * (c - 1)`) does not give booleanity on
every row and is not recognised.
-/

namespace CertiFri.Stark.Model

open CertiFri.Stark

variable {F K : Type}

/-! ## The shapes -/

section Shapes

/-- The column of the node `i` when it is a column of the main or fixed
trace. -/
def varColAt (nodes : Array (Node F)) (i : ℕ) : Option ColRef :=
  match nodes[i]? with
  | some (.var col) => if col.source = .stage2 then none else some col
  | _ => none

/-- The node `j` is a constant that `isOne` recognises. -/
def oneAt (isOne : F → Bool) (nodes : Array (Node F)) (j : ℕ) : Bool :=
  match nodes[j]? with
  | some (.const c) => isOne c
  | _ => false

/-- The column `c` when the node `y` is `c - 1`, over nodes before it. -/
def minusOneCol (isOne : F → Bool) (nodes : Array (Node F)) (y : ℕ) : Option ColRef :=
  match nodes[y]? with
  | some (.sub i j) => if i < y ∧ j < y ∧ oneAt isOne nodes j = true then varColAt nodes i else none
  | _ => none

/-- The column `c` when the node `x` is `c` and the node `y` is `c - 1`. -/
def pairCol (isOne : F → Bool) (nodes : Array (Node F)) (x y : ℕ) : Option ColRef :=
  match varColAt nodes x, minusOneCol isOne nodes y with
  | some c, some c' => if c = c' then some c else none
  | _, _ => none

/-- The column `c` when the node `m` is `c * c`, over nodes before it. -/
def squareCol (nodes : Array (Node F)) (m : ℕ) : Option ColRef :=
  match nodes[m]? with
  | some (.mul a b) =>
    if a < m ∧ b < m then
      match varColAt nodes a, varColAt nodes b with
      | some c, some c' => if c = c' then some c else none
      | _, _ => none
    else none
  | _ => none

/-- The column the node `z` forces to be boolean when it vanishes: `c` when the
node is `c * (c - 1)`, `(c - 1) * c` or `c * c - c`, over nodes before it. -/
def boolColOf (isOne : F → Bool) (nodes : Array (Node F)) (z : ℕ) : Option ColRef :=
  match nodes[z]? with
  | some (.mul a b) =>
    if a < z ∧ b < z then
      match pairCol isOne nodes a b with
      | some c => some c
      | none => pairCol isOne nodes b a
    else none
  | some (.sub m k) =>
    if m < z ∧ k < z then
      match squareCol nodes m, varColAt nodes k with
      | some c, some c' => if c = c' then some c else none
      | _, _ => none
    else none
  | _ => none

/-- The columns some zero of the graph forces to be boolean. -/
def boolZeroCols (isOne : F → Bool) (g : Graph F) (col : ColRef) : Bool :=
  g.zeros.any fun z => decide (boolColOf isOne g.nodes z = some col)

end Shapes

/-! ## Values -/

section Values

variable [CommRing K] (ι : F → K) (isOne : F → Bool) (nodes : Array (Node F)) (v : RowValues K)

/-- A column node is a column of the main or fixed trace, and its value is
the value of the column. -/
theorem getD_sweep_of_varColAt {i : ℕ} {col : ColRef} (h : varColAt nodes i = some col) :
    col.source ≠ .stage2 ∧ (sweep ι nodes v).getD i 0 = varVal v col := by
  unfold varColAt at h
  split at h
  · next c hc =>
    split at h
    · cases h
    · next hs =>
      obtain rfl := Option.some.inj h
      exact ⟨hs, getD_sweep_var ι nodes v hc⟩
  · cases h

variable {ι isOne}

/-- A constant node recognised by `isOne` has value one. -/
theorem getD_sweep_of_oneAt (hone : ∀ c, isOne c = true → ι c = 1) {j : ℕ}
    (h : oneAt isOne nodes j = true) : (sweep ι nodes v).getD j 0 = 1 := by
  unfold oneAt at h
  split at h
  · next c hc => rw [getD_sweep_const ι nodes v hc, hone c h]
  · cases h

/-- The value of `c - 1`. -/
theorem getD_sweep_of_minusOneCol (hone : ∀ c, isOne c = true → ι c = 1) {y : ℕ}
    {col : ColRef} (h : minusOneCol isOne nodes y = some col) :
    col.source ≠ .stage2 ∧ (sweep ι nodes v).getD y 0 = varVal v col - 1 := by
  unfold minusOneCol at h
  split at h
  · next i j hy =>
    split at h
    · next hc =>
      obtain ⟨hs, hval⟩ := getD_sweep_of_varColAt ι nodes v h
      exact ⟨hs, by rw [getD_sweep_sub ι nodes v hy hc.1 hc.2.1, hval,
        getD_sweep_of_oneAt nodes v hone hc.2.2]⟩
    · cases h
  · cases h

/-- The value of the product of `c` and `c - 1`. -/
theorem getD_sweep_of_pairCol (hone : ∀ c, isOne c = true → ι c = 1) {x y : ℕ}
    {col : ColRef} (h : pairCol isOne nodes x y = some col) :
    col.source ≠ .stage2 ∧ (sweep ι nodes v).getD x 0 * (sweep ι nodes v).getD y 0 =
      varVal v col * varVal v col - varVal v col := by
  unfold pairCol at h
  split at h
  · next c c' hc hc' =>
    split at h
    · next he =>
      obtain rfl := Option.some.inj h
      subst he
      obtain ⟨hs, hx⟩ := getD_sweep_of_varColAt ι nodes v hc
      obtain ⟨-, hy⟩ := getD_sweep_of_minusOneCol nodes v hone hc'
      exact ⟨hs, by rw [hx, hy]; ring⟩
    · cases h
  · cases h

/-- The value of `c * c`. -/
theorem getD_sweep_of_squareCol {m : ℕ} {col : ColRef} (h : squareCol nodes m = some col) :
    (sweep ι nodes v).getD m 0 = varVal v col * varVal v col := by
  unfold squareCol at h
  split at h
  · next a b hm =>
    split at h
    · next hab =>
      split at h
      · next c c' hc hc' =>
        split at h
        · next he =>
          obtain rfl := Option.some.inj h
          subst he
          rw [getD_sweep_mul ι nodes v hm hab.1 hab.2,
            (getD_sweep_of_varColAt ι nodes v hc).2, (getD_sweep_of_varColAt ι nodes v hc').2]
        · cases h
      · cases h
    · cases h
  · cases h

/-- **The value of a booleanity constraint.** A node that `boolColOf`
recognises for the column `c` has value `x * x - x`, for the value `x` of the
column, and the column is one of the main or fixed trace. -/
theorem getD_sweep_of_boolColOf (hone : ∀ c, isOne c = true → ι c = 1) {z : ℕ}
    {col : ColRef} (h : boolColOf isOne nodes z = some col) :
    col.source ≠ .stage2 ∧
      (sweep ι nodes v).getD z 0 = varVal v col * varVal v col - varVal v col := by
  unfold boolColOf at h
  split at h
  · next a b hz =>
    split at h
    · next hab =>
      rw [getD_sweep_mul ι nodes v hz hab.1 hab.2]
      split at h
      · next c hc =>
        obtain rfl := Option.some.inj h
        exact getD_sweep_of_pairCol nodes v hone hc
      · obtain ⟨hs, hval⟩ := getD_sweep_of_pairCol nodes v hone h
        exact ⟨hs, by rw [mul_comm]; exact hval⟩
    · cases h
  · next m k hz =>
    split at h
    · next hmk =>
      split at h
      · next c c' hc hc' =>
        split at h
        · next he =>
          obtain rfl := Option.some.inj h
          subst he
          obtain ⟨hs, hk⟩ := getD_sweep_of_varColAt ι nodes v hc'
          exact ⟨hs, by rw [getD_sweep_sub ι nodes v hz hmk.1 hmk.2,
            getD_sweep_of_squareCol nodes v hc, hk]⟩
        · cases h
      · cases h
    · cases h
  · cases h

end Values

/-! ## Booleanity -/

section Bool

variable [CommRing K] {ι : F → K} {isOne : F → Bool}

/-- The columns `boolZeroCols` finds are columns of the main or fixed trace. -/
theorem source_ne_stage2_of_boolZeroCols {g : Graph F} {col : ColRef}
    (h : boolZeroCols isOne g col = true) : col.source ≠ .stage2 := by
  obtain ⟨z, -, hz⟩ := Array.any_eq_true'.mp h
  exact (getD_sweep_of_boolColOf (ι := fun _ => (1 : ℤ)) g.nodes
    { preprocessed := #[], preprocessedNext := #[], main := #[], mainNext := #[],
      stage2 := #[], stage2Next := #[], publics := #[], isFirstRow := 0, isLastRow := 0,
      isTransition := 0 } (fun _ _ => rfl) (of_decide_eq_true hz)).1

/-- **Booleanity from the constraints.** In a ring without zero divisors, with
`isOne` recognising only images of one, on a row on which every zero of the
graph vanishes, every column of `boolZeroCols isOne g` is `0` or `1`. -/
theorem boolCols_boolZeroCols [NoZeroDivisors K] (hone : ∀ c, isOne c = true → ι c = 1)
    {g : Graph F} {v : RowValues K} (h : ∀ z ∈ g.zeros, (sweep ι g.nodes v).getD z 0 = 0) :
    BoolCols (boolZeroCols isOne g) v := by
  intro col hcol
  obtain ⟨z, hz, hzc⟩ := Array.any_eq_true'.mp hcol
  obtain ⟨-, hval⟩ := getD_sweep_of_boolColOf g.nodes v hone (of_decide_eq_true hzc)
  have h0 : varVal v col * (varVal v col - 1) = 0 := by
    rw [mul_sub, mul_one, ← hval]
    exact h z hz
  rcases mul_eq_zero.mp h0 with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Booleanity of columns of the main and fixed traces passes to every row
with the same fixed and main traces. -/
theorem BoolCols.of_rowAgree {boolCol : ColRef → Bool}
    (hsrc : ∀ col, boolCol col = true → col.source ≠ .stage2) {v v' : RowValues K}
    (hag : RowAgree v v') (h : BoolCols boolCol v) : BoolCols boolCol v' := by
  intro col hcol
  rw [← varVal_congr_of_agree hag (hsrc col hcol)]
  exact h col hcol

end Bool

end CertiFri.Stark.Model

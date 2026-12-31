import CryptixProofs.CertiAkita.JointOracle

/-!
# A coherent sum-domain oracle implemented with two query registers

The prover can query a superposition spanning both tags. Swap the key
into the corresponding register, query both oracles, and use the tag to
apply the selected answer to the original answer register. A second
call to both oracles restores their answer registers. Swap back before
running the next prover unitary. The construction never measures a tag.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom.JointSum

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Z Y W : Type}

private abbrev Work (X Z Y W : Type) := (X ⊕ Z) × Y × W
private abbrev Aux (X Z Y : Type) := X × Y × Z × Y
private abbrev Reg (X Z Y W : Type) := JointReg X Z Y (Work X Z Y W)

private def split : Reg X Z Y W ≃ Aux X Z Y × Work X Z Y W where
  toFun s := ((s.1,s.2.1,s.2.2.1,s.2.2.2.1),s.2.2.2.2)
  invFun t := (t.1.1,t.1.2.1,t.1.2.2.1,t.1.2.2.2,t.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def clean (b : Aux X Z Y) (ψ : QState (Work X Z Y W)) : QState (Reg X Z Y W) :=
  fun s => if (split s).1 = b then ψ (split s).2 else 0

private def liftStep (U : QState (Work X Z Y W) → QState (Work X Z Y W))
    (ψ : QState (Reg X Z Y W)) : QState (Reg X Z Y W) :=
  fun s => U (fun t => ψ (split.symm ((split s).1,t))) (split s).2

private def route : Reg X Z Y W → Reg X Z Y W
  | (x,b,z,d,.inl i,r,w) => (i,b,z,d,.inl x,r,w)
  | (x,b,z,d,.inr j,r,w) => (x,b,j,d,.inr z,r,w)

private theorem invol : Function.Involutive (route (X := X) (Z := Z) (Y := Y) (W := W)) := by
  rintro ⟨x,b,z,d,(i|j),r,w⟩ <;> rfl

private def swap : Equiv.Perm (Reg X Z Y W) := invol.toPerm

private def pick (tag : X ⊕ Z) (b d : Y) :=
  match tag with
  | .inl _ => b
  | .inr _ => d

private def applyAnswer (op : Y → Equiv.Perm Y) : Equiv.Perm (Reg X Z Y W) where
  toFun
    | (x,b,z,d,t,r,w) => (x,b,z,d,t,op (pick t b d) r,w)
  invFun
    | (x,b,z,d,t,r,w) => (x,b,z,d,t,(op (pick t b d)).symm r,w)
  left_inv s := by rcases s with ⟨x,b,z,d,t,r,w⟩;simp
  right_inv s := by rcases s with ⟨x,b,z,d,t,r,w⟩;simp

/-- The two calls are successive with identity between them. -/
private def both (op : Y → Equiv.Perm Y) (H : X → Y) (G : Z → Y)
    (ψ : QState (Reg X Z Y W)) : QState (Reg X Z Y W) :=
  fun s => ψ (s.1,(op (H s.1)).symm s.2.1,s.2.2.1,(op (G s.2.2.1)).symm s.2.2.2.1,s.2.2.2.2)

/-- At the end of a complete query all four physical query registers
are clean again, for every pair of functions and every input vector. -/
private theorem two_rounds (op : Y → Equiv.Perm Y) (x₀ : X) (z₀ : Z) (y₀ : Y)
    (hop : ∀ u, op u y₀ = u) (inv : ∀ u, Function.Involutive (op u))
    (H : X → Y) (G : Z → Y) (ψ : QState (Work X Z Y W)) :
    let b := (x₀,y₀,z₀,y₀)
    permUnitary swap (both op H G (permUnitary (applyAnswer op)
      (both op H G (permUnitary swap (clean b ψ))))) =
    clean b (permUnitary (stdOraclePerm op (Sum.elim H G)) ψ) := by
  have sym (u y : Y) : (op u).symm y = op u y := by
    apply (op u).injective
    rw [Equiv.apply_symm_apply, inv u]
  have twice (u y : Y) : (op u).symm ((op u).symm y) = y :=
    (sym _ _).trans ((op u).apply_symm_apply y)
  have read (u : Y) : (op u).symm y₀ = u := (sym u y₀).trans (hop u)
  intro blank
  funext ⟨x,b,z,d,tag,r,w⟩
  cases tag with
  | inl i =>
    change (if (x,(op (H i)).symm ((op (H i)).symm b),z,(op (G z)).symm ((op (G z)).symm d)) =
        blank then ψ (.inl i,(op ((op (H i)).symm b)).symm r,w) else 0) =
      (if (x,b,z,d) = blank then ψ (.inl i,(op (H i)).symm r,w) else 0)
    rw [twice,twice]
    by_cases h : (x,b,z,d) = blank
    · have e : b = y₀ := congrArg (fun p => p.2.1) h
      rw [e,read]
    · rw [ite_eq_right h,ite_eq_right h]
  | inr j =>
    change (if (x,(op (H x)).symm ((op (H x)).symm b),z,(op (G j)).symm ((op (G j)).symm d)) =
        blank then ψ (.inr j,(op ((op (G j)).symm d)).symm r,w) else 0) =
      (if (x,b,z,d) = blank then ψ (.inr j,(op (G j)).symm r,w) else 0)
    rw [twice,twice]
    by_cases h : (x,b,z,d) = blank
    · have e : d = y₀ := congrArg (fun p => p.2.2.2) h
      rw [e,read]
    · rw [ite_eq_right h,ite_eq_right h]

variable [Fintype X] [Fintype Z] [Fintype Y] [Fintype W]

private theorem slices (ψ : QState (Reg X Z Y W)) :
    sqNorm ψ = ∑ b : Aux X Z Y, sqNorm (fun a => ψ (split.symm (b,a))) := by
  rw [sqNorm, ← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
  rfl

private theorem clean_sq (b : Aux X Z Y) (ψ : QState (Work X Z Y W)) :
    sqNorm (clean b ψ) = sqNorm ψ := by
  rw [slices, Finset.sum_eq_single b]
  · simp [clean]
  · intro a _ h
    simp [clean,h,sqNorm]
  · simp

private theorem lift_unitary {U : QState (Work X Z Y W) → QState (Work X Z Y W)}
    (h : IsUnitary U) : IsUnitary (liftStep U) where
  map_add ψ φ := by
    funext s
    exact congrFun (h.map_add (fun t => ψ (split.symm ((split s).1,t)))
      (fun t => φ (split.symm ((split s).1,t)))) _
  map_smul a ψ := by
    funext s
    exact congrFun (h.map_smul a (fun t => ψ (split.symm ((split s).1,t)))) _
  preserve_sqNorm ψ := by
    rw [slices,slices ψ]
    exact Finset.sum_congr rfl fun b _ =>
      h.preserve_sqNorm (fun a => ψ (split.symm (b,a)))

private theorem lift_clean (b : Aux X Z Y) {U : QState (Work X Z Y W) → QState (Work X Z Y W)}
    (h : IsUnitary U) (ψ : QState (Work X Z Y W)) :
    liftStep U (clean b ψ) = clean b (U ψ) := by
  funext s
  by_cases hb : (split s).1 = b
  · simp [liftStep,clean,hb]
  · simp only [liftStep,clean,Equiv.apply_symm_apply,hb,↓reduceIte]
    exact congrFun h.map_zero _

variable (A : Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y)
  (x₀ : X) (z₀ : Z) (y₀ : Y)

private def post (Q j : ℕ) (ψ : QState (Reg X Z Y W)) : QState (Reg X Z Y W) :=
  if j = Q then ψ else permUnitary swap ψ

private def unroute (j : ℕ) (ψ : QState (Reg X Z Y W)) : QState (Reg X Z Y W) :=
  if j = 0 then ψ else permUnitary swap ψ

private theorem post_unitary (Q j : ℕ) :
    IsUnitary (post (X := X) (Z := Z) (Y := Y) (W := W) Q j) := by
  unfold post
  by_cases h : j = Q
  · simp only [h,↓reduceIte]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  · simp only [h,↓reduceIte]
    exact isUnitary_permUnitary swap

private theorem unroute_unitary (j : ℕ) :
    IsUnitary (unroute (X := X) (Z := Z) (Y := Y) (W := W) j) :=
  post_unitary 0 j

/-- Run the original step on the private registers at even indices.
An odd step reads the selected response by a controlled permutation.
There is no initial unroute or final route. Neither function is
available to the simulator's unitaries. -/
def simulator (Q : ℕ) : Joint X Z Y ((X ⊕ Z) × Y × W) where
  init := clean (x₀,y₀,z₀,y₀) A.init
  norm := (clean_sq _ _).trans A.norm
  before j := if j % 2 = 0 then
      post Q (j/2) ∘ liftStep (A.step (j/2)) ∘ unroute (j/2)
    else permUnitary (applyAnswer op)
  between _ := id
  unit_before j := by
    split
    · exact (post_unitary _ _).comp ((lift_unitary (A.unitary _)).comp (unroute_unitary _))
    · exact isUnitary_permUnitary _
  unit_between _ := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

private theorem even_step (Q j : ℕ) :
    (simulator A op x₀ z₀ y₀ Q).before (2*j) =
      post Q j ∘ liftStep (A.step j) ∘ unroute j := by
  simp only [simulator,show 2*j % 2 = 0 by omega,show 2*j/2 = j by omega,↓reduceIte]

private theorem odd_step (Q j : ℕ) :
    (simulator A op x₀ z₀ y₀ Q).before (2*j+1) = permUnitary (applyAnswer op) := by
  simp only [simulator,show (2*j+1) % 2 ≠ 0 by omega,↓reduceIte]

private def output (Q : ℕ) (H : X → Y) (G : Z → Y) (j : ℕ) : QState (Reg X Z Y W) :=
  let S := (simulator A op x₀ z₀ y₀ Q).left op G
  S.step j (runWithOracle H S.step (permOracleV op) S.init j)

private theorem output_succ (Q : ℕ) (H : X → Y) (G : Z → Y) (j : ℕ) :
    output A op x₀ z₀ y₀ Q H G (j+1) =
      (simulator A op x₀ z₀ y₀ Q).before (j+1)
        (both op H G (output A op x₀ z₀ y₀ Q H G j)) := by
  rfl

variable (hop : ∀ u, op u y₀ = u) (inv : ∀ u, Function.Involutive (op u))

include hop inv in
private theorem simulation (Q : ℕ) (H : X → Y) (G : Z → Y) (j : ℕ) (hj : j ≤ Q) :
    output A op x₀ z₀ y₀ Q H G (2*j) =
      post Q j (clean (x₀,y₀,z₀,y₀)
        (A.step j (runWithOracle (Sum.elim H G) A.step (permOracleV op) A.init j))) := by
  induction j with
  | zero =>
    change (simulator A op x₀ z₀ y₀ Q).before (2*0) (clean (x₀,y₀,z₀,y₀) A.init) = _
    rw [even_step]
    exact congrArg (post Q 0) (lift_clean _ (A.unitary 0) A.init)
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega, output_succ, output_succ, odd_step,
      ih (by omega),show 2*j+1+1 = 2*(j+1) by omega, even_step]
    simp only [Function.comp_apply,unroute,post,show j ≠ Q by omega,Nat.succ_ne_zero,↓reduceIte]
    rw [two_rounds op x₀ z₀ y₀ hop inv H G, lift_clean _ (A.unitary _)]
    rfl

private theorem clean_measure (b : Aux X Z Y) (ψ : QState (Work X Z Y W)) (P : W → Prop) :
    measProb (fun s => P s.2.2.2.2.2.2) (clean b ψ) = measProb (fun a => P a.2.2) ψ := by
  have eq : proj (fun s => P s.2.2.2.2.2.2) (clean b ψ) =
      clean b (proj (fun a => P a.2.2) ψ) := by
    funext ⟨x,r,z,d,t,v,w⟩
    by_cases hb : (x,r,z,d) = b <;> by_cases h : P w <;> simp [proj,h,clean,split,hb]
  rw [measProb,eq,clean_sq]
  rfl

include hop inv in
/-- Exact event probability for each fixed pair. This also covers Q=0,
when the initial query register is arbitrary and the final unitary can
entangle both tags with the work register. -/
theorem pointwise (Q : ℕ) (H : X → Y) (G : Z → Y) (P : W → Prop) :
    let M := (simulator A op x₀ z₀ y₀ Q).left op G
    measProb (fun a => P a.2.2)
      (A.step Q (runWithOracle (Sum.elim H G) A.step (permOracleV op) A.init Q)) =
    measProb (fun s => P s.2.2.2.2.2.2)
      (M.step (2*Q) (runWithOracle H M.step (permOracleV op) M.init (2*Q))) := by
  change _ = measProb _ (output A op x₀ z₀ y₀ Q H G (2*Q))
  rw [simulation A op x₀ z₀ y₀ hop inv Q H G Q le_rfl, post, ite_eq_left rfl]
  exact (clean_measure _ _ P).symm

private def join (X Z Y : Type) : (Z → Y) × (X → Y) ≃ ((X ⊕ Z) → Y) where
  toFun p := Sum.elim p.2 p.1
  invFun H := (H ∘ Sum.inr, H ∘ Sum.inl)
  left_inv _ := rfl
  right_inv H := by funext a; cases a <;> rfl

variable [DecidableEq X] [DecidableEq Z]

include hop inv in
/-- Uniform tagged functions correspond bijectively to pairs of
uniform functions. The measured output and both full functions may
participate jointly in the event. The simulator spends 2Q queries per
domain, including uncomputation, and uses one copy of the input state. -/
theorem probability_eq (Q : ℕ) (P : W → ((X ⊕ Z) → Y) → Prop) :
    probability A op Q P =
      (simulator A op x₀ z₀ y₀ Q).probability₂ op (2*Q)
        (fun w H G => P w.2.2 (Sum.elim H G)) := by
  unfold Joint.probability₂ probability
  rw [← Equiv.sum_comp (join X Z Y), Fintype.sum_prod_type,
    ← Fintype.card_congr (join X Z Y), Fintype.card_prod, Nat.cast_mul,
    ← Finset.mul_sum,← mul_assoc, one_div, one_div, one_div, mul_inv]
  congr 1
  refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun H _ => ?_
  exact pointwise A op x₀ z₀ y₀ hop inv Q H G (fun w => P w (Sum.elim H G))

end Cryptix.CertiAkita.Qrom.JointSum

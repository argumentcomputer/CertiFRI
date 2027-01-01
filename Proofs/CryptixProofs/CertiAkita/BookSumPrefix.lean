import CryptixProofs.CertiAkita.BookSumProducts

/-!
# Full product-prefix history

The only initial claim is zero and the only initial weight is one.
Every intermediate equality point is the exact previous challenge
array. The arity product fixes the number of final quartics.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F q)
open Fp128.Ext (scalar)


def Walk (n : ℕ) : List ℕ → List Product → State → State → Prop
  | [], [], st, out => st = out
  | a :: ar, p :: ps, st, out => ∃ next, ProductStep n a st p next ∧ Walk n ar ps next out
  | _, _, _, _ => False

theorem walk_iff {n : ℕ} {ar : List ℕ} {ps : List Product} {st out : State} :
    walk? n ar ps st = some out ↔ Walk n ar ps st out := by
  induction ar generalizing ps st with
  | nil => cases ps <;> simp [walk?,Walk]
  | cons a ar ih =>
    cases ps with
    | nil => simp [walk?,Walk]
    | cons p ps => simp only [walk?,Option.bind_eq_bind,Option.bind_eq_some_iff,
        advance_iff,ih,Walk]

theorem Walk.shape {n : ℕ} {ar : List ℕ} {ps : List Product} {st out : State}
    (h : Walk n ar ps st out) (size : st.tau.size = n) :
    ps.length = ar.length ∧ out.tau.size = n ∧
      out.weights.length = ar.prod * st.weights.length := by
  induction ar generalizing ps st with
  | nil =>
    cases ps with
    | nil =>
      change st = out at h
      subst st
      simp [size]
    | cons => exact False.elim h
  | cons a ar ih =>
    cases ps with
    | nil => exact False.elim h
    | cons p ps =>
      obtain ⟨next,step,rest⟩ := h
      obtain ⟨len,point,weights⟩ := ih rest step.shape.2.1
      refine ⟨congrArg Nat.succ len,point,?_⟩
      rw [weights,step.shape.2.2,List.prod_cons,← Nat.mul_assoc,Nat.mul_comm ar.prod a]

def Prefix (level : Level) (tau0 : Array F) (nodes : Array Product) (out : State) : Prop :=
  tau0.size = level.rounds ∧
    ∃ ar, arities? level.basis = some ar ∧
      ∃ tau, point? level.lowBits tau0 = some tau ∧
        Walk level.rounds ar nodes.toList ⟨tau,0,[1]⟩ out

variable {level : Level} {tau0 : Array F} {nodes : Array Product} {out : State}

theorem initial_iff :
    initial? level tau0 nodes = some out ↔ Prefix level tau0 nodes out := by
  by_cases size : tau0.size = level.rounds
  · rw [Prefix,and_iff_right size,initial?,beq_iff_eq.mpr size]
    change ((arities? level.basis).bind fun ar =>
      (point? level.lowBits tau0).bind fun tau =>
        walk? level.rounds ar nodes.toList ⟨tau,0,[1]⟩) = some out ↔ _
    simp only [Option.bind_eq_some_iff,walk_iff]
  · simp [initial?,Prefix,size]

theorem arities_leaves {basis : ℕ} {ar : List ℕ} (h : arities? basis = some ar) :
    ar.prod * 8 = basis := by
  unfold arities? at h
  split at h <;> cases h <;> decide

theorem Prefix.shape (h : Prefix level tau0 nodes out) :
    out.tau.size = level.rounds ∧ out.weights.length * 8 = level.basis ∧
    ∃ ar, arities? level.basis = some ar ∧ nodes.size = ar.length := by
  obtain ⟨size,ar,plan,tau,read,path⟩ := h
  obtain ⟨len,point,weights⟩ := path.shape ((point_size read).trans size)
  refine ⟨point,?_,ar,plan,?_⟩
  · change out.weights.length = ar.prod * 1 at weights
    rw [weights,Nat.mul_one]
    exact arities_leaves plan
  · simpa only [Array.length_toList] using len

theorem Prefix.unique {other : State} (h : Prefix level tau0 nodes out)
    (g : Prefix level tau0 nodes other) : out = other :=
  Option.some.inj ((initial_iff.mpr h).symm.trans (initial_iff.mpr g))

end Cryptix.CertiAkita.BookSum

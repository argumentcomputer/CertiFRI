import CryptixProofs.CertiAkita.Measurement
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# The recorded experiment

One call and its inverse are used per challenge. The response label is
measured between them. Histories below contain only accepting outcomes.
Their squared norms are joint probabilities, with no division by a
postselection probability. Failure is the remaining mass.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Strategy

open scoped Classical

variable {S C A : Type} [Fintype S] (U : Strategy S C A) (V : C → A → Prop)

/-- Unnormalized final state in one observed branch of the experiment. -/
def path : {n : ℕ} → (Fin n → C) → (Fin n → A) → State S → State S
  | 0, _, _, x => x
  | n+1, c, a, x =>
    path (n := n) (fun i => c i.succ) (fun i => a i.succ) (U.record V (c 0) (a 0) x)

@[simp] theorem path_zero {n : ℕ} (c : Fin n → C) (a : Fin n → A) :
    U.path V c a 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path, record_zero, ih]

/-- Support of the observed classical answers. -/
theorem path_valid {n : ℕ} (c : Fin n → C) (a : Fin n → A) (x : State S)
    (h : U.path V c a x ≠ 0) : ∀ i, V (c i) (a i) := by
  induction n generalizing x with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [path] at h
    intro i
    refine Fin.cases ?_ (fun j => ih _ _ _ h j) i
    by_contra hv
    exact h (by rw [record_reject _ _ _ _ _ hv, path_zero])

def coherent (cs : List C) (x : State S) := sequential (U.accept V) x cs

@[simp] theorem coherent_zero (cs : List C) : U.coherent V cs 0 = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h : U.accept V c 0 = 0 := by
      simpa using U.accept_sum V (∅ : Finset Unit) c (fun _ => 0)
    exact (congrArg (U.coherent V cs) h).trans ih

theorem coherent_sum {ι : Type} (s : Finset ι) (cs : List C) (f : ι → State S) :
    U.coherent V cs (∑ a ∈ s, f a) = ∑ a ∈ s, U.coherent V cs (f a) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    change U.coherent V cs (U.accept V c _) =
      ∑ i ∈ s, U.coherent V cs (U.accept V c (f i))
    rw [accept_sum, ih]

variable [Fintype A]

def mass {n : ℕ} (c : Fin n → C) (x : State S) : ℝ :=
  ∑ a : Fin n → A, ‖U.path V c a x‖ ^ 2

theorem mass_nonneg {n : ℕ} (c : Fin n → C) (x : State S) :
    0 ≤ U.mass V c x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_nil (c : Fin 0 → C) (x : State S) : U.mass V c x = ‖x‖ ^ 2 := by
  simp [mass, path]

theorem mass_succ {n : ℕ} (c : Fin (n+1) → C) (x : State S) :
    U.mass V c x =
      ∑ a, U.mass V (fun i : Fin n => c i.succ) (U.record V (c 0) a x) := by
  unfold mass
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun as _ => ?_
  change ‖U.path V c (Fin.cons a as) x‖ ^ 2 = _
  rw [path]
  simp only [Fin.cons_succ, Fin.cons_zero]

theorem mass_one (c : Fin 1 → C) (x : State S) :
    U.mass V c x = ‖U.accept V (c 0) x‖ ^ 2 := by
  rw [mass_succ]
  simp only [mass_nil, record_sq]

theorem mass_le {n : ℕ} (c : Fin n → C) (x : State S) : U.mass V c x ≤ ‖x‖ ^ 2 := by
  induction n generalizing x with
  | zero => exact (mass_nil _ _ _ _).le
  | succ n ih =>
    rw [mass_succ]
    refine le_trans (Finset.sum_le_sum (fun a _ => ih _ _)) ?_
    rw [record_sq]
    exact accept_le _ _ _ _

/-- Total accepting mass in which the recorded answers meet a predicate. -/
def event {n : ℕ} (c : Fin n → C) (x : State S) (ok : (Fin n → A) → Prop) : ℝ :=
  ∑ a : Fin n → A, if ok a then ‖U.path V c a x‖ ^ 2 else 0

theorem event_eq_mass {n : ℕ} (c : Fin n → C) (x : State S) (ok : (Fin n → A) → Prop)
    (valid : ∀ a, (∀ i, V (c i) (a i)) → ok a) : U.event V c x ok = U.mass V c x := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : U.path V c a x = 0
  · simp [h]
  · exact ite_eq_left (valid a (U.path_valid V c a x h))

end Cryptix.CertiAkita.Quantum.Strategy

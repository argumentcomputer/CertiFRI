import CryptixProofs.CertiAkita.QuantumUnion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading a quantum response and reversing the response circuit

Start just after a fixed public prefix. The prover has one finite complex
state, including its workspace. Each challenge selects a reversible
response operation and a classical decoding of its output basis.
An accepted outcome is retained as an unnormalized vector. Reversing
the circuit on that vector leaves the disturbance in the state used
for the next challenge.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum

open scoped InnerProductSpace Classical

abbrev State (S : Type) := EuclideanSpace ℂ S

/-- The readout may ignore arbitrary private registers in the basis. -/
structure Strategy (S C A : Type) [Fintype S] where
  act : C → State S ≃ₗᵢ[ℂ] State S
  read : C → S → A

namespace Strategy

variable {S C A : Type} [Fintype S] (U : Strategy S C A) (V : C → A → Prop)

private def select (b : S → Prop) (x : State S) : State S :=
  WithLp.toLp 2 fun i => if b i then x i else 0

/-- Postselect on just the verifier bit, without learning the answer. -/
def accept (c : C) (x : State S) : State S :=
  (U.act c).symm (select (fun i => V c (U.read c i)) (U.act c x))

/-- Record the response as well as the verifier bit. Only the branch
with bit one and answer a is retained. -/
def record (c : C) (a : A) (x : State S) : State S :=
  (U.act c).symm (select (fun i => V c a ∧ U.read c i = a) (U.act c x))

theorem accept_sq (c : C) (x : State S) :
    ‖U.accept V c x‖ ^ 2 = ∑ i, if V c (U.read c i) then ‖U.act c x i‖ ^ 2 else 0 := by
  rw [accept, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : V c (U.read c i) <;> simp [select, h]

theorem accept_orthogonal (c : C) (x y : State S) :
    inner ℝ (U.accept V c x) (y - U.accept V c y) = 0 := by
  have iso (u v : State S) : inner ℝ u v = inner ℝ (U.act c u) (U.act c v) := by
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, LinearIsometryEquiv.norm_map]
  rw [iso, map_sub, accept, accept, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : V c (U.read c i) <;> simp [select, h]

theorem accept_le (c : C) (x : State S) : ‖U.accept V c x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  sub_nonneg.mp ((residual_sq _ (U.accept_orthogonal V) c x) ▸ sq_nonneg _)

/-- A classical responder in the same model. The readout function uses
the supplied challenge. No workspace is needed beyond a single basis vector. -/
def deterministic (f : C → A) : Strategy Unit C A where
  act _ := LinearIsometryEquiv.refl ℂ _
  read c _ := f c

theorem record_deterministic (f : C → A) (c : C) (a : A) (x : State Unit)
    (h : V c (f c)) :
    (deterministic f).record V c a x = if a = f c then x else 0 := by
  by_cases e : a = f c
  · subst a
    simp [record, deterministic, select, h]
    rfl
  · simp [record, deterministic, select, Ne.symm e, e]
    rfl

theorem accept_deterministic (f : C → A) (c : C) (x : State Unit)
    (h : V c (f c)) : (deterministic f).accept V c x = x := by
  simp [accept, deterministic, select, h]
  rfl

@[simp] theorem record_zero (c : C) (a : A) : U.record V c a 0 = 0 := by
  simp [record, select]
  rfl

theorem record_reject (c : C) (a : A) (x : State S) (h : ¬ V c a) :
    U.record V c a x = 0 := by
  simp [record, select, h]
  rfl

theorem accept_sum {ι : Type} (s : Finset ι) (c : C) (f : ι → State S) :
    U.accept V c (∑ i ∈ s, f i) = ∑ i ∈ s, U.accept V c (f i) := by
  simp only [accept]
  rw [← map_sum (U.act c).symm, map_sum (U.act c)]
  apply congrArg (U.act c).symm
  ext j
  by_cases h : V c (U.read c j) <;>
    simp [select, WithLp.ofLp_sum, Finset.sum_apply, h]

variable [Fintype A]

theorem record_sum (c : C) (x : State S) :
    (∑ a, U.record V c a x) = U.accept V c x := by
  simp only [accept, record, ← map_sum]
  apply congrArg (U.act c).symm
  ext j
  simp only [select, WithLp.ofLp_sum, PiLp.toLp_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single (U.read c j)]
  · simp
  · intro a _ h
    simp [Ne.symm h]
  · simp

/-- The disjoint answer weights sum to the one-shot acceptance probability. -/
theorem record_sq (c : C) (x : State S) :
    (∑ a, ‖U.record V c a x‖ ^ 2) = ‖U.accept V c x‖ ^ 2 := by
  rw [accept_sq]
  simp only [record, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (U.read c i)]
  · by_cases h : V c (U.read c i) <;> simp [select, h]
  · intro a _ h
    simp [select, Ne.symm h]
  · simp

end Strategy
end Cryptix.CertiAkita.Quantum

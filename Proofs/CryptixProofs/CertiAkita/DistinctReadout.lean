import CryptixProofs.CertiAkita.DistinctProbe

/-!
# Recording only the checked response

The strategy may return an arbitrary packet. A branch in this
instrument records the selected response after verification, leaving
the other parts of the packet unmeasured. The successful pair event
uses the same state through the two response measurements.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.DistinctProbe

open Cryptix.CertiFRI.Oracle.Program
open scoped Classical

variable {C S B R K : Type} [Fintype S]
  (U : Strategy S C B) (V : C → B → Prop) (answer : C → B → R)

def select (c : C) (a : R) (x : State S) :=
  U.accept (fun e b => V e b ∧ answer e b = a) c x

theorem select_zero (c : C) (a : R) : select U V answer c a 0 = 0 := by
  apply norm_eq_zero.mp
  have h := U.accept_le (fun e b => V e b ∧ answer e b = a) c 0
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

theorem select_witness {c : C} {a : R} {x : State S}
    (nz : select U V answer c a x ≠ 0) : ∃ b, V c b ∧ answer c b = a := by
  by_contra missing
  apply nz
  have h (s : S) : ¬ (V c (U.read c s) ∧ answer c (U.read c s) = a) :=
    fun ok => missing ⟨_,ok⟩
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  simp only [select,Strategy.accept_sq,ite_eq_right (h _),Finset.sum_const_zero]

def pair (c d : C) (x : State S) (a b : R) :=
  select U V answer d b (select U V answer c a x)

theorem pair_witness {c d : C} {a b : R} {x : State S}
    (nz : pair U V answer c d x a b ≠ 0) :
    (∃ z, V c z ∧ answer c z = a) ∧ (∃ w, V d w ∧ answer d w = b) := by
  refine ⟨select_witness U V answer (x := x) ?_,select_witness U V answer nz⟩
  intro no
  exact nz (by rw [pair,no,select_zero])

variable [Fintype R]

theorem select_sq (c : C) (x : State S) :
    (∑ a, ‖select U V answer c a x‖^2) = ‖U.accept V c x‖^2 := by
  simp only [select,Strategy.accept_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (answer c (U.read c i))]
  · simp only [and_true]
  · exact fun a _ ne => ite_eq_right (fun e => ne e.2.symm)
  · simp

def two (c d : C) (x : State S) :=
  ∑ a, ∑ b, ‖pair U V answer c d x a b‖^2

theorem two_eq (c d : C) (x : State S) :
    two U V answer c d x = ∑ a, ‖U.accept V d (select U V answer c a x)‖^2 := by
  simp only [two,pair,select_sq]

theorem two_le (c d : C) (x : State S) : two U V answer c d x ≤ ‖U.accept V c x‖^2 := by
  rw [two_eq,← select_sq U V answer c x]
  exact Finset.sum_le_sum fun _ _ => U.accept_le V d _

/-- A comparison with any prescribed response, possibly varying
with the whole fresh digest. No measurement of the remaining packet
is required. -/
theorem comparison (expected : C → R) (c d : C) (x : State S) :
    let ok := fun e b => V e b ∧ answer e b = expected e
    ‖U.accept ok d (U.accept ok c x)‖^2 ≤ two U V answer c d x := by
  intro ok
  have single (e : C) (y : State S) :
      U.accept ok e y = select U V answer e (expected e) y := by
    apply (U.act e).injective
    simp only [select,Strategy.accept,LinearIsometryEquiv.apply_symm_apply]
    ext i
    rfl
  rw [single d,single c]
  refine le_trans (Finset.single_le_sum (f := fun b => ‖pair U V answer c d x
    (expected c) b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (expected d))) ?_
  exact Finset.single_le_sum (f := fun a => ∑ b, ‖pair U V answer c d x a b‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ (expected c))

variable [Fintype C] (key : C → K)

def recorded (x : State S) :=
  both fun c d => if key c = key d then 0 else two U V answer c d x

def gap (x : State S) :=
  |coherent key (U.accept V) x - recorded U V answer key x|

theorem record_le (x : State S) [Nonempty C] :
    0 ≤ recorded U V answer key x ∧ recorded U V answer key x ≤ ‖x‖^2 := by
  have cst (t : ℝ) : both (C := C) (fun _ _ => t) = t := by rw [left,avg_const]
  constructor
  · refine (cst _).symm.le.trans (mono fun c d => ?_)
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · refine le_trans (mono ?_) (cst _).le
    intro c d
    split
    · exact sq_nonneg _
    · exact (two_le ..).trans (U.accept_le V c x)

theorem comparison_le (expected : C → R) (x : State S) :
    coherent key (U.accept fun e b => V e b ∧ answer e b = expected e) x ≤
      recorded U V answer key x := by
  refine mono fun c d => ?_
  split
  · exact le_rfl
  · exact comparison U V answer expected c d x

theorem gap_le (x : State S) :
    coherent key (U.accept V) x ≤ recorded U V answer key x + gap U V answer key x := by
  rw [gap,add_comm]
  exact sub_le_iff_le_add.mp (le_abs_self _)

end Cryptix.CertiAkita.Quantum.DistinctProbe

import CryptixProofs.CertiAkita.BlindedSaltAverage
import CryptixProofs.CertiAkita.BlindedObserverGap

/-!
# A finite quantum query hybrid with hidden changes

The reference oracle, observer and initial state stay fixed as the
hidden variable varies. The changed oracle may depend arbitrarily on
that variable, subject to agreement away from the marked inputs.
The bound uses the reference query state at every step, so it needs
no independence hypothesis about a state obtained from changed queries.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Salt

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle.Program Observer
open scoped Classical

variable {Ω X W Y : Type*} [Fintype X] [Fintype W]
  (obs : Strategy X W Y) (ψ : Aux X W) (q : ℕ)
  (H : X → Y) (G : Ω → X → Y) (bad : Ω → X → Prop)
  (agree : ∀ ω x, ¬bad ω x → G ω x = H x)

/-- Difference before the final unitary, on the joint input and work space. -/
def distance (ω : Ω) : ℝ :=
  normQ (runWithOracle (G ω) obs.steps obs.response ψ.val q -
    runWithOracle H obs.steps obs.response ψ.val q)

/-- The state presented at query number q in the reference execution. -/
def reference : QState (X × W) :=
  obs.steps q (runWithOracle H obs.steps obs.response ψ.val q)

theorem reference_unit : IsUnitState (reference obs ψ q H) :=
  (obs.steps_unitary q).preserve_unit ((run_unitary obs q H).preserve_unit ψ.property)

theorem accept_le_distance (ω : Ω) :
    |accept obs ψ q (G ω) - accept obs ψ q H| ≤ distance obs ψ q H G ω := by
  have gap := measurement_gap obs.event
    (obs.finish_unitary.preserve_unit ((run_unitary obs q (G ω)).preserve_unit ψ.property))
    (obs.finish_unitary.preserve_unit ((run_unitary obs q H).preserve_unit ψ.property))
  rw [← obs.finish_unitary.map_sub, obs.finish_unitary.preserve_normQ] at gap
  exact gap

include agree

/-- Changing a query at fixed input costs at most twice the amplitude
on the changed keys. Each such key retains its full work-register fiber. -/
theorem query_gap (a : QState (X × W)) (ω : Ω) :
    normQ (query obs (G ω) a - query obs H a) ≤ normQ (restricted bad a ω) * 2 := by
  have same : query obs (G ω) a - query obs H a =
      query obs (G ω) (restricted bad a ω) - query obs H (restricted bad a ω) := by
    funext ⟨x,w⟩
    by_cases h : bad ω x
    · simp [query, restricted, proj, h]
    · simp [query, agree ω x h]
  rw [same, sub_eq_add_neg]
  refine (normQ_add_le _ _).trans ?_
  rw [normQ_neg, (query_unitary obs (G ω)).preserve_normQ,
    (query_unitary obs H).preserve_normQ, mul_two]

theorem progress (ω : Ω) :
    distance obs ψ (q+1) H G ω ≤ distance obs ψ q H G ω +
      normQ (restricted bad (reference obs ψ q H) ω) * 2 := by
  let a := reference obs ψ q (G ω)
  let b := reference obs ψ q H
  change normQ (query obs (G ω) a - query obs H b) ≤ _
  calc
    _ = normQ ((query obs (G ω) a - query obs (G ω) b) +
          (query obs (G ω) b - query obs H b)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := by
      refine (normQ_add_le _ _).trans (add_le_add ?_ (query_gap obs H G bad agree b ω))
      rw [← (query_unitary obs (G ω)).map_sub, (query_unitary obs (G ω)).preserve_normQ]
      unfold a b reference
      rw [← (obs.steps_unitary q).map_sub, (obs.steps_unitary q).preserve_normQ]
      exact le_rfl

variable [Fintype Ω] [Nonempty Ω] {δ : ℝ} (rate : Rare bad δ)
include rate

theorem avg_distance : avg (distance obs ψ q H G) ≤ 2 * q * Real.sqrt δ := by
  induction q with
  | zero =>
    unfold distance
    simp [runWithOracle, normQ_zero, avg_zero]
  | succ q ih =>
    refine (avg_mono (progress obs ψ q H G bad agree)).trans ?_
    rw [avg_add, avg_mul, Nat.cast_succ]
    have next := avg_amplitude rate (reference_unit obs ψ q H)
    exact (add_le_add ih (mul_le_mul_of_nonneg_right next (by norm_num : (0:ℝ) ≤ 2))).trans_eq
      (by ring)

/-- Expected absolute difference of Born-rule probabilities. -/
theorem avg_gap :
    avg (fun ω => |accept obs ψ q (G ω) - accept obs ψ q H|) ≤ 2 * q * Real.sqrt δ :=
  (avg_mono (accept_le_distance obs ψ q H G)).trans (avg_distance obs ψ q H G bad agree rate)

/-- Difference of acceptance probabilities after hiding the sampled variable. -/
theorem gap :
    |avg (fun ω => accept obs ψ q (G ω)) - accept obs ψ q H| ≤ 2 * q * Real.sqrt δ := by
  have h := abs_avg_sub_le_avg (fun ω => accept obs ψ q (G ω))
    (fun _ : Ω => accept obs ψ q H)
  rw [avg_const] at h
  exact h.trans (avg_gap obs ψ q H G bad agree rate)

end Cryptix.CertiAkita.BlindedHop.Salt

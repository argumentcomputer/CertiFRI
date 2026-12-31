import CryptixProofs.CertiAkita.PairedReplay
import CryptixProofs.CertiAkita.JointSum

/-!
# Standard quantum oracle bound on the paired verifier

A single quantum query can superpose all AIR and folding keys. The
reduction pays two calls per domain for every one of those queries.
The target curve uses the original query count, 100 verifier draws and
one final unitary. The information estimate includes the full cost of
the simulation. The matrix term remains a separate event in the same
original experiment.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned

open Fp128
open FirstFold (Setup)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical
set_option exponentiation.threshold 512

def target (Q : ℕ) : ℝ := (((Q+101 : ℕ) : ℝ) / 2^128)^2

theorem standard_budget (Q : ℕ) :
    foldCost (2*Q) + airCost (2*Q) ≤ 21/256 * target Q := by
  let N : ℝ := ((Q+101 : ℕ) : ℝ)
  have hN : 1 ≤ N := by unfold N; exact_mod_cast (by omega : 1 ≤ Q+101)
  have a : ((2*(2*Q)+2 : ℕ) : ℝ) ≤ 4*N := by
    unfold N
    exact_mod_cast (by omega : 2*(2*Q)+2 ≤ 4*(Q+101))
  have b : (AirBudget.strengthened.count (2*Q) : ℝ) ≤ 2*N := by
    unfold N
    exact_mod_cast (show AirBudget.strengthened.count (2*Q) ≤ 2*(Q+101) from
      (by change 2*Q+1+83 ≤ 2*(Q+101); omega))
  have ha : (AirBudget.strengthened.verifier : ℝ) = 83 := by
    exact_mod_cast (show AirBudget.strengthened.verifier = 83 from rfl)
  have hr : (AirBudget.strengthened.rate : ℝ) = 5 := by
    exact_mod_cast (show AirBudget.strengthened.rate = 5 from rfl)
  rw [foldCost,airCost,AirBudget.information_eq,ha,hr]
  calc
    _ ≤ (16*(4*N)^2*(1/2^274) + 2/2^512) +
        (16*(2*N)^2*(5/2^268) + 2*83/2^512) := by gcongr
    _ ≤ 21/256 * (N / 2^128)^2 := by
      have ge : (1:ℝ) ≤ N^2 := by nlinarith
      linarith

variable {W : Type} [Fintype W] (packet : W → ByteArray)
  (A : Qrom.Prover Domain Digest64 W) (Q : ℕ) {s : Setup}

/-- Acceptance and failure of the fixed-table statement on the same
bytes, in the single tagged experiment. -/
def bad (s : Setup) (w : W) (H : Hash) : Prop :=
  (program (packet w)).run H = true ∧ ¬Consistent s Example.context (grid Example.rows)
    (packet w) (Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr)

def binding (s : Setup) (w : W) (H : Hash) : Prop :=
  (program (packet w)).run H = true ∧ Matrix s Example.context (grid Example.rows)
    (packet w) (Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr)

private theorem involutive (d : Digest64) : Function.Involutive (Qrom.xor d) :=
  fun v => (Qrom.xor d).symm_apply_apply v

theorem standard_reduction (pin : Example.pin? = some s) :
    Qrom.probability A Qrom.xor Q (bad packet s) ≤
      Qrom.probability A Qrom.xor Q (binding packet s) + 21/256 * target Q := by
  let S := Qrom.JointSum.simulator A Qrom.xor (Key.blank 9) (emptyTicket,0) Digest64.zero Q
  let read := fun u : Domain × Digest64 × W => packet u.2.2
  have transfer := Qrom.JointSum.probability_eq A Qrom.xor (Key.blank 9) (emptyTicket,0)
    Digest64.zero Qrom.xor_blank involutive Q
  rw [transfer,transfer]
  simp only [bad,binding,program_run,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  change S.probability₂ Qrom.xor (2*Q) (failure read s) ≤
    S.probability₂ Qrom.xor (2*Q) (matrixEvent read s) + _
  have info : S.probability₂ Qrom.xor (2*Q) (fun w H G =>
      foldHit s Example.context (grid Example.rows) read w H G ∨
      airMiss s Example.context (grid Example.rows) read w H G) ≤ 21/256 * target Q :=
    (S.probability₂_split _ _ _ _ _ (fun _ _ _ h => h)).trans
      ((add_le_add (fold_bound _ _ _ _ _ _) (air_bound _ _ _ _ _ _)).trans (standard_budget Q))
  refine le_trans ?_ (add_le_add le_rfl info)
  apply Qrom.Joint.probability₂_split
  rintro w H G ⟨ok,no⟩
  have ⟨short,yes⟩ := (specialize pin H G _).mp ok
  rcases reduce yes no with matrix|exc|rest
  · exact Or.inl ⟨ok,matrix⟩
  · exact False.elim (separates_at short yes exc)
  · exact Or.inr rest

theorem target_le (limit : Q+101 ≤ 2^64) : target Q ≤ 1/2^128 := by
  have h : ((Q+101 : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast limit
  unfold target
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 := by gcongr
    _ = _ := by norm_num

theorem standard_at_64 (pin : Example.pin? = some s) (limit : Q+101 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (bad packet s) ≤
      Qrom.probability A Qrom.xor Q (binding packet s) + 21/2^136 := by
  refine (standard_reduction packet A Q pin).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (target_le Q limit)
    (by norm_num : (0:ℝ) ≤ 21/256)).trans (by norm_num)

theorem standard_conditional (pin : Example.pin? = some s) (limit : Q+101 ≤ 2^64)
    (paid : Qrom.probability A Qrom.xor Q (binding packet s) ≤ 235/256 * target Q) :
    Qrom.probability A Qrom.xor Q (bad packet s) ≤ target Q ∧ target Q ≤ 1/2^128 :=
  ⟨(standard_reduction packet A Q pin).trans
    ((add_le_add paid le_rfl).trans (le_of_eq (by ring))),target_le Q limit⟩

end Cryptix.CertiAkita.OuterAir.Paired.Pinned

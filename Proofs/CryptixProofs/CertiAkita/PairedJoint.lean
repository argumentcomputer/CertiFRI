import CryptixProofs.CertiAkita.PairedEvents
import CryptixProofs.CertiAkita.PairedCompact

/-!
# Paired first-fold security in the two-domain quantum experiment

The work register determines the bytes. Fixing the entire AIR oracle
then fixes the opening ticket for each possible readout. The right
experiment still carries the other oracle's registers. Fixing the fold
oracle in the opposite direction preserves the original prefix estimate.
The result counts errors on the same bytes. No prover-output independence
or independent acceptance events are assumed.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128 OuterGkr
open FirstFold (Setup)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical
set_option exponentiation.threshold 512

abbrev Adversary (W : Type) [Fintype W] :=
  Qrom.Joint (Key 9) (Ticket × Fin 17) Digest64 W

private theorem involution (d : Digest64) : Function.Involutive (Qrom.xor d) :=
  fun v => (Qrom.xor d).symm_apply_apply v

/-- Q calls per domain, one final unitary, 83 AIR and 17 opening draws.
This charges both adversary calls in every joint round. -/
def count (Q : ℕ) := 2*Q + 101

def curve (Q : ℕ) : ℝ := ((count Q : ℝ) / 2^128)^2

def foldCost (Q : ℕ) : ℝ :=
  16 * ((2*Q+2 : ℕ) : ℝ)^2 * (1 / 2^274) + 2 / 2^512

def airCost (Q : ℕ) := AirBudget.amount (AirBudget.strengthened.information Q)

theorem budget (Q : ℕ) : foldCost Q + airCost Q ≤ 6/256 * curve Q := by
  let N : ℝ := count Q
  have hN : 1 ≤ N := by unfold N count; exact_mod_cast (by omega : 1 ≤ 2*Q+101)
  have a : ((2*Q+2 : ℕ) : ℝ) ≤ N := by
    unfold N count; exact_mod_cast (by omega : 2*Q+2 ≤ 2*Q+101)
  have b : (AirBudget.strengthened.count Q : ℝ) ≤ N := by
    apply Nat.cast_le.mpr
    change Q+1+83 ≤ 2*Q+101
    omega
  have ha : (AirBudget.strengthened.verifier : ℝ) = 83 := by
    exact_mod_cast (show AirBudget.strengthened.verifier = 83 from rfl)
  have hr : (AirBudget.strengthened.rate : ℝ) = 5 := by
    exact_mod_cast (show AirBudget.strengthened.rate = 5 from rfl)
  rw [foldCost,airCost,AirBudget.information_eq,ha,hr]
  calc
    _ ≤ (16*N^2*(1/2^274) + 2/2^512) + (16*N^2*(5/2^268) + 2*83/2^512) := by gcongr
    _ ≤ 6/256 * (N / 2^128)^2 := by
      have ge : (1:ℝ) ≤ N^2 := by nlinarith
      linarith

variable {W : Type} [Fintype W] (s : Setup) (ctx : Context) (g : Grid)
  (packet : W → ByteArray) (A : Adversary W) (Q : ℕ)

def foldHit (w : W) (H : Oracle 9) (G : Coins) :=
  CollisionEvent g (selected (Work.coins H) ctx (commit s g) (packet w)) G

def airMiss (w : W) (H : Oracle 9) (_ : Coins) :=
  Miss 9 ctx (commit s g) (asTrace g) (airBytes (packet w)) (Work.coins H)

theorem fold_bound :
    A.probability₂ Qrom.xor Q (foldHit s ctx g packet) ≤ foldCost Q := by
  apply A.right_bound
  intro H
  let select := fun u : Key 9 × Digest64 × W =>
    selected (Work.coins H) ctx (commit s g) (packet u.2.2)
  refine (Qrom.vector_query_bound select (hit g) (hit_rate g) (by positivity)
    (A.right Qrom.xor Q H) Qrom.xor emptyTicket Digest64.zero
    Qrom.xor_blank involution Q).trans (add_le_add le_rfl ?_)
  have hi : Function.Injective (fun d : Digest64 => fun _ : Fin 17 => d) :=
    fun _ _ h => congrFun h 0
  have card := Fintype.card_le_of_injective _ hi
  rw [Qrom.digest_card] at card
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast card)

theorem air_bound :
    A.probability₂ Qrom.xor Q (airMiss s ctx g packet) ≤ airCost Q := by
  apply A.left_bound
  intro G
  exact Work.prefix_bound ctx (commit s g) (asTrace g)
    (fun u : (Ticket × Fin 17) × Digest64 × W => airBytes (packet u.2.2)) (A.left Qrom.xor G) Q

def pass (w : W) (H : Oracle 9) (G : Coins) :=
  verifyWith (Work.coins H) G s ctx (commit s g) (packet w) = true

def failed (w : W) (H : Oracle 9) (G : Coins) :=
  pass s ctx g packet w H G ∧ ¬Consistent s ctx g (packet w) (Work.coins H) G

def residual (w : W) (H : Oracle 9) (G : Coins) :=
  pass s ctx g packet w H G ∧
    (Matrix s ctx g (packet w) (Work.coins H) G ∨
      Exceptional g (selected (Work.coins H) ctx (commit s g) (packet w)))

theorem information :
    A.probability₂ Qrom.xor Q (fun w H G =>
      foldHit s ctx g packet w H G ∨ airMiss s ctx g packet w H G) ≤ 6/256 * curve Q :=
  (A.probability₂_split _ _ _ _ _ (fun _ _ _ h => h)).trans
    ((add_le_add (fold_bound s ctx g packet A Q) (air_bound s ctx g packet A Q)).trans
      (budget Q))

/-- Fixed-table consistency reduction. Acceptance with an incorrect
decommitment is charged to the actual matrix events or to a differing
partial table without a separating block, plus the information term. -/
theorem reduction :
    A.probability₂ Qrom.xor Q (failed s ctx g packet) ≤
      A.probability₂ Qrom.xor Q (residual s ctx g packet) + 6/256 * curve Q := by
  refine le_trans ?_ (add_le_add le_rfl (information s ctx g packet A Q))
  apply Qrom.Joint.probability₂_split
  rintro w H G ⟨pass,bad⟩
  rcases reduce pass bad with mat|ex|hit
  · exact Or.inl ⟨pass,Or.inl mat⟩
  · exact Or.inl ⟨pass,Or.inr ex⟩
  · exact Or.inr hit

end Cryptix.CertiAkita.OuterAir.Paired

import CryptixProofs.CertiAkita.LinkPathReduction
import CryptixProofs.CertiAkita.LinkMaskAmbient

/-!
# Bound on accepted linked proofs with incorrect column evaluations

This reduction charges the sumcheck in the quantum random oracle model.
It leaves a separate opening event and the observed algebraic sample
event at their actual probabilities. The table source is fixed before
the four oracle families are sampled.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open LinkDigest (Full FullAddr)
open LinkCheck (Packet)
open WideAir (Public)
open Qrom (Prover probability xor)
open scoped Classical
set_option exponentiation.threshold 512

variable {W : Type} [Fintype W] (X : Source) (A : WhirHashOracle)
    (x : Public) (bytes : W → Packet) (Q : ℕ)

private theorem mono {D : Type} [Fintype D] [DecidableEq D]
    (C : Prover D Digest64 W) {P R : W → (D → Digest64) → Prop}
    (imp : ∀ w H, P w H → R w H) : probability C xor Q P ≤ probability C xor Q R := by
  unfold probability
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun H _ =>
    Cryptix.CertiFRI.Qrom.measProb_mono (fun a h => imp a.2.2 H h) _

theorem sum_bound (C : Prover FullAddr Digest64 W) :
    probability C xor Q (fun w H => SumError X A x (bytes w) H) ≤ cost Q := by
  refine le_trans ?_ (marked_bound (policy X A x) (pick A x ∘ bytes) C Q)
  exact mono Q C fun _ _ => sum_marked

theorem reduction (C : Prover FullAddr Digest64 W) :
    probability C xor Q (fun w H => Failure X A x (bytes w) H) ≤
      probability C xor Q (fun w H => Residual X A x (bytes w) H) + cost Q := by
  exact (Qrom.probability_split C xor Q _ _
    (fun w H => SumError X A x (bytes w) H) (fun _ _ => split_failure)).trans
    (add_le_add le_rfl (sum_bound X A x bytes Q C))

theorem cost_eq (small : Q + 36 ≤ 2^64) :
    cost Q = (((Q+36 : ℕ) : ℝ)^2 / 2^108 + 286720 / 2^512) := by
  have room : ((Q+1+35 : ℕ) : ℝ) ≤ 2^64 := by
    exact_mod_cast small
  have cap : (2 * ((Q+1+35 : ℕ) : ℝ) / 2^512) ≤ density := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left room (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans ?_
    unfold density
    norm_num
  unfold cost roundCost Qrom.Chain.price
  dsimp only
  rw [max_eq_left cap]
  have eq : Q+1+35 = Q+36 := by omega
  rw [eq,density,Nat.cast_ofNat]
  ring

/-- The price already exceeds one at the end of the requested range.
This rules out using this estimate to certify that budget. -/
theorem price_limit : 1 < cost (2^64 - 36) := by
  rw [cost_eq _ (by decide)]
  norm_num

/-- The auxiliary data may depend on the whole complementary oracle.
The measured adversary still queries both parts in superposition. -/
structure Side (W : Type) where
  source : Source
  air : WhirHashOracle
  statement : Public
  packet : W → Packet

variable {D : Type} [Fintype D] [DecidableEq D]
  (e : FullAddr ↪ D) (C : Prover D Digest64 W)

def outside (H : D → Digest64) (z : Qrom.Restriction.Extra e) := H z.1

def applySide (E : Source → WhirHashOracle → Public → Packet → Full → Prop)
    (data : (Qrom.Restriction.Extra e → Digest64) → Side W) (w : W) (H : D → Digest64) :=
  let s := data (outside e H)
  E s.source s.air s.statement (s.packet w) (H ∘ e)

theorem ambient_sum (data : (Qrom.Restriction.Extra e → Digest64) → Side W) :
    probability C xor Q (applySide e SumError data) ≤ cost Q := by
  apply Qrom.Restriction.ambient_bound e C Q _ _ (.inr (((),Digest64.zero),0))
  intro G U inst B read
  have on (F : Full) : Qrom.Restriction.splice e F G ∘ e = F :=
    funext (Qrom.Restriction.splice_on e F G)
  have off (F : Full) : outside e (Qrom.Restriction.splice e F G) = G :=
    funext fun z => Qrom.Restriction.splice_off e F G z.1 z.2
  simp only [applySide,on,off]
  exact sum_bound (data G).source (data G).air (data G).statement ((data G).packet ∘ read) Q B

theorem ambient_reduction (data : (Qrom.Restriction.Extra e → Digest64) → Side W) :
    probability C xor Q (applySide e Failure data) ≤
      probability C xor Q (applySide e Residual data) + cost Q :=
  (Qrom.probability_split C xor Q _ _ (applySide e SumError data)
    (fun _ _ => split_failure)).trans (add_le_add le_rfl (ambient_sum Q e C data))

end Cryptix.CertiAkita.LinkPath

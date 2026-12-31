import Cryptix.CertiAkita.BlindedBudget
import CryptixProofs.CertiAkita.AirWorkSecurity
import CryptixProofs.CertiAkita.BlindedHopQrom

/-!
# Accounting for the two component experiments

We bound a sum of two concrete probabilities, each in its own experiment.
There is no assertion that an Ix forgery reduces to this sum. The
opening residual remains on the right, and the budget leaves an explicit
allowance for that event and any other costs of a future reduction.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir.AirBudget

set_option exponentiation.threshold 512

variable {n base : ℕ} (p : AirBudget n base)

theorem whir_eq (v : ℕ) :
    amount (whir v) = (62 / 64 : ℝ) * ((v:ℝ) / 2^128)^2 := by
  unfold amount whir
  push_cast
  ring

theorem ceiling_eq (N : ℕ) :
    amount (ceiling N) = ((N : ℝ) / 2^128)^2 := by
  unfold amount ceiling
  push_cast
  ring

theorem balance {q inner N ticks : ℕ} (h : p.checkPair q inner N ticks = true) :
    amount (p.information q) + (62 / 64 : ℝ) * ((inner:ℝ) / 2^128)^2 +
      amount ticks ≤ ((N:ℝ) / 2^128)^2 ∧ ((N:ℝ) / 2^128)^2 ≤ 1 / 2^128 := by
  obtain ⟨_,_,_,cap,ok⟩ := (p.checkPair_iff ..).mp h
  constructor
  · rw [← whir_eq, ← ceiling_eq, ← amount_add, ← amount_add]
    exact amount_le ok
  · have hc : (N:ℝ) ≤ 2^64 := by exact_mod_cast cap
    calc
      _ ≤ ((2:ℝ)^64 / 2^128)^2 := by gcongr
      _ = _ := by norm_num

/-- With equal query counts the previous estimates cannot jointly fit.
This concerns the upper bounds and says nothing about their tightness. -/
theorem old_overrun {q ticks : ℕ} (p : AirBudget n 31) :
    p.checkPair q (p.count q) (p.count q) ticks = false := by
  apply Bool.eq_false_iff.mpr
  intro fits
  have h := ((p.checkPair_iff ..).mp fits).2.2.2.2
  have hi : 0 < p.count q := by unfold count; omega
  have lo : 16 * p.count q ^ 2 * 31 * 2^244 ≤ 16 * p.count q ^ 2 * p.rate * 2^244 := by
    have hrate : 31 ≤ p.rate := Nat.le_max_left _ _
    gcongr
  have pos : 0 < p.count q ^ 2 := by positivity
  unfold information whir ceiling at h
  omega

/-- Even reserving 1/128 of the common curve for other events, the
two information estimates fit for every checked row count if the
opening contributes no larger per-key marks. -/
theorem reserve (p : AirBudget n 5) {q inner N : ℕ} (small : n ≤ 252)
    (rate : p.openingRate ≤ 5) (left : p.count q ≤ N) (right : inner ≤ N) (cap : N ≤ 2^64) :
    p.checkPair q inner N (N^2 * 2^249) = true := by
  rw [checkPair_iff]
  refine ⟨small,left,right,cap,?_⟩
  have cost : p.verifier ≤ N := (Nat.le_add_left ..).trans left
  have le : p.verifier ≤ N^2 := cost.trans (by nlinarith)
  have inSq : inner^2 ≤ N^2 := Nat.pow_le_pow_left right _
  have outSq : (p.count q)^2 ≤ N^2 := Nat.pow_le_pow_left left _
  rw [information, rate_eq, whir, ceiling]
  omega
where
  rate_eq : p.rate = 5 := Nat.max_eq_left rate

end Cryptix.CertiAkita.OuterAir.AirBudget

namespace Cryptix.CertiAkita.BlindedHop

open OuterAir OuterAir.Sequence
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiFRI.Oracle
open scoped Classical
set_option exponentiation.threshold 512

variable {W : Type*} [Fintype W] (point targets : Array GoldilocksExt5)
  {advU : ℕ → QState (WhirQromX × (WhirQromY × W)) → QState (WhirQromX × (WhirQromY × W))}
  (hAdvU : ∀ k, IsUnitary (advU k))
  {ψ₀ : QState (WhirQromX × (WhirQromY × W))} (hψ : IsUnitState ψ₀)
  {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv)
  (proofOf : WhirQromX × (WhirQromY × W) → ByteArray)
  [DecidablePred (WhirForgeZkGen (context point targets)
    (fun s : VerState WhirQromX WhirQromY W Nv => proofOf (verSavedAdv s)))]

variable {X T : Type} [Fintype X] [DecidableEq X] [Fintype T] {n : ℕ}
  (B : Backend X) (ref : Reference) (other : Marks X) (f : T → Frame)
  (extract : T → Tape n X → Request → Option Trace)
  (related : T → Request → Trace → Prop) (p : AirBudget n 5)
  (cost : ∀ cm r b, (B cm r b).QueryBound p.openingQueries)
  (freq : ∀ k, FractionLE (other k) (p.openingRate / 2^268))
  (A : Qrom.Prover (Domain n X) Cryptix.CertiBlake2b.Digest64 T) (q : ℕ)

include hNv cost freq in
/-- Sum of the ordinary WHIR opening forgery probability and the AIR
recovery error. A single ceiling bounds the two query counts separately.
The extra allowance is on the left, available to cover the remaining
opening residual and other losses in an application-level proof. -/
theorem component_sum {N ticks : ℕ} (ok : p.checkPair q (Q + Nv) N ticks = true) :
    Qrom.probability A Qrom.xor q (fun w H => Failed B f extract related w (Work.gated H)) +
      measProb
        (WhirForgeZkGen (context point targets)
          (fun s : VerState WhirQromX WhirQromY W Nv => proofOf (verSavedAdv s)))
        (runVerifierInQromGen (context point targets) proofOf hAdvU hψ Q Nv) +
      AirBudget.amount ticks ≤
      Qrom.probability A Qrom.xor q (fun w H =>
        Residual B ref other f extract related w (Work.gated H)) +
      ((N:ℝ) / 2^128)^2 ∧ ((N:ℝ) / 2^128)^2 ≤ 1 / 2^128 := by
  obtain ⟨_,_,right,cap,_⟩ := (p.checkPair_iff ..).mp ok
  have hN : Q + Nv ≤ 2 ^ 128 := right.trans (cap.trans (by decide))
  have inner := qrom_bound point targets hAdvU hψ hNv proofOf hN
  have outer := Work.reduction B ref other f extract related p cost freq A q
  obtain ⟨sum,small⟩ := p.balance ok
  refine ⟨(add_le_add (add_le_add outer inner) le_rfl).trans ?_,small⟩
  rw [add_assoc, add_assoc]
  exact add_le_add le_rfl (by rwa [add_assoc] at sum)

end Cryptix.CertiAkita.BlindedHop

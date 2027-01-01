import CryptixProofs.CertiAkita.QuadSecurity

/-!
# The part of the fixed-source failure outside opening error

An accepted invalid claim with a correct opening forces one of
the four charged events. The union bound needs no independence
between these events.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadRootSplit

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space)
open LinkCoin (tagCode)
open LinkPath (Hash)
open QuadPath (channel parent drawPlace sessionPlace)
open Cryptix.CertiWHIR (WhirHashOracle)
open QuadGame (Failure OpeningError)
open QuadCheck (Packet)
open QuadColumn (Source)
open WideAir (Public)
open Qrom (Prover probability xor)
open scoped Classical

set_option exponentiation.threshold 512


variable {W : Type} [Fintype W]

private theorem union (C : Prover Space Digest64 W) (Q : ℕ)
    {P R : W → Hash → Prop} {p r : ℝ}
    (a : probability C xor Q P ≤ p) (b : probability C xor Q R ≤ r) :
    probability C xor Q (fun w H => P w H ∨ R w H) ≤ p+r :=
  (Qrom.probability_split C xor Q _ P R (fun _ _ h => h)).trans (add_le_add a b)

private theorem mono (C : Prover Space Digest64 W) (Q : ℕ)
    {P R : W → Hash → Prop} (imp : ∀ w H, P w H → R w H) :
    probability C xor Q P ≤ probability C xor Q R := by
  unfold probability
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun H _ =>
    Cryptix.CertiFRI.Qrom.measProb_mono (fun a h => imp a.2.2 H h) _

theorem fixed (X : Source) (A : WhirHashOracle) (x : Public)
    (bytes : W → Packet) (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H =>
      Failure X A x (bytes w) H ∧ ¬ OpeningError X A x (bytes w) H) ≤ QuadDraw.cost Q := by
  let choose := QuadGame.pick A x ∘ bytes
  have rounds := QuadGame.round_bound X A x choose C Q
  rw [QuadPath.cost,QuadPath.roundCost,QuadPath.density,← mul_assoc] at rounds
  have early := union C Q (QuadFault.post_bound X A x choose C Q) rounds
  have total := union C Q (union C Q early (QuadGame.gold_bound X A x C Q choose))
    (QuadSign.probes_bound X A x choose C Q)
  refine le_trans ?_ total
  apply mono C Q
  rintro w H ⟨bad,opening⟩
  exact (QuadGame.failure_cases bad).resolve_left opening

end Cryptix.CertiAkita.QuadRootSplit

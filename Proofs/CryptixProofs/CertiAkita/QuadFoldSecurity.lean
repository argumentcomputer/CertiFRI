import CryptixProofs.CertiAkita.QuadFoldCases
import CryptixProofs.CertiAkita.QuadFoldSupport

/-!
# Single-oracle reduction through the first p275 fold

For an arbitrary response reader and interpretations fixed with the
indicated oracle dependencies, an incorrect column conclusion leaves
a missing authentication or an explicit matrix disagreement, plus
the two information-theoretic terms. This is a reduction and does
not supply the hidden-response reader or a computational estimate.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadFold

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Space blake payload put put_size)
open LinkPath (Hash)
open QuadPath (channel)
open QuadRoot (Profile Packet Key Row)
open QuadProduct (encodeRow encodeRow_size)
open QuadField (F K L model)
open WideAir (Public)
open QuadShell (Challenge Valid)
open QuadLane (Pick Target rest mask draw index)
open QuadTrace (convolution)
open QuadPartial (Partial liftCarrier)
open Qrom (Prover probability xor)
open scoped Classical
open QuadMatrixCommit (padded padded_at)
open QuadPartial (Response Challenges Z A G contract T e)
open QuadRootSplit (roots)

set_option exponentiation.threshold 512

def cost (Q : ℕ) := QuadDraw.cost Q + QuadLane.price Q

theorem lane_price_le (Q : ℕ) :
    QuadLane.price Q ≤ (((Q+36 : ℕ) : ℝ)/2^128)^2/128 := by
  have mono : ((Q+2 : ℕ) : ℝ)^2 ≤ ((Q+36 : ℕ) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
  have lower : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Q+36 by omega)
  have one : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ)^2 := one_le_pow₀ lower
  rw [QuadLane.price,div_pow]
  linarith only [mono,one]

theorem cost_le (Q : ℕ) (cap : Q+36 ≤ 2^64) :
    cost Q ≤ (5/128) * (((Q+36 : ℕ) : ℝ)/2^128)^2 := by
  unfold cost
  refine (add_le_add (QuadDraw.cost_le Q cap) (lane_price_le Q)).trans ?_
  ring_nf
  exact le_rfl

variable {W : Type} [Fintype W] (P : Policy) (read : Reader W)
    (A : WhirHashOracle) (x : Public) (bytes : W → Packet)
    (C : Prover Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)

theorem reduction :
    probability C xor Q (fun w => Failure P A x (bytes w)) ≤
      probability C xor Q (fun w => Unresolved P read A x w (bytes w)) + cost Q := by
  have link : probability C xor Q (fun w => LinkFault P A x (bytes w)) ≤ QuadDraw.cost Q :=
    QuadRootSplit.joint P.source A x (fun w => (base (bytes w)).link) C Q
  have hits := predicted_bound A x P.book bytes C Q
  have both := (Qrom.probability_split C xor Q
    (fun w H => LinkFault P A x (bytes w) H ∨ Predicted P.book (selected A x (bytes w) H) H)
    _ _ (fun _ _ h => h)).trans (add_le_add link hits)
  exact (Qrom.probability_split C xor Q _ _ _ (fun w _ => split read w)).trans
    (add_le_add le_rfl both)

theorem explicit_reduction (cap : Q+36 ≤ 2^64) :
    probability C xor Q (fun w => Failure P A x (bytes w)) ≤
      probability C xor Q (fun w => Unresolved P read A x w (bytes w)) +
        (5/128) * (((Q+36 : ℕ) : ℝ)/2^128)^2 :=
  (reduction P read A x bytes C Q).trans (add_le_add le_rfl (cost_le Q cap))

end Cryptix.CertiAkita.QuadFold

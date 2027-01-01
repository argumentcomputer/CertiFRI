import CryptixProofs.CertiAkita.DirectExtractRegistryReduction

/-!
# From registered-readout disagreement to a concrete shared-setup conflict

Rewriting the conditional-pair costs with a threshold leaves explicit
rare-key mass and two unconditioned experiments. Each unconditioned
pair consists of two fresh oracle/output worlds. Successful pairs must
agree on the part of the oracle visible to the registry. No efficient
conditioning or lower bound on the probability of that agreement is
inferred. The scaled estimate can be large.
-/
noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry
open scoped Classical

open DigitCheck (Edge Shape Ticket)
open QuadField (p F scalar)
open Cryptix.CertiAkita.Direct.Sequential (Record Book Packet Ran Owed Conclusions Surround)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

namespace Trial

variable {W : Type} [Fintype W] (T : Trial W)

def disputes (e : Edge) (x y : World W) :=
  T.visible e x = T.visible e y ∧
  Conflict ⟨e,T.wide⟩ T.setup T.radius (T.read e x) (T.read e y)

def disputeCost (e : Edge) := ∑ x, ∑ y,
  if T.disputes e x y then born T.prover T.queries x * born T.prover T.queries y else 0

theorem pair_to_conflict (e : Edge) (room : 2*(2*T.radius) < p) :
    (∑ k ∈ (T.samples e).keys, (T.samples e).disagree k) ≤ T.disputeCost e := by
  unfold disputeCost
  rw [(T.samples e).regroup]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold Samples.disagree
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Samples.miss,Samples.fiber,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have nn : 0 ≤ (if T.disputes e x y then
      born T.prover T.queries x * born T.prover T.queries y else 0) := by
    split
    · exact mul_nonneg (born_nonneg ..) (born_nonneg ..)
    · exact le_rfl
  split
  · next ky =>
    split
    · next ne =>
      change (if T.active x then born T.prover T.queries x else 0) *
        (if T.active y then born T.prover T.queries y else 0) ≤ _
      split
      · next ax =>
        split
        · next ay =>
          have kx : (T.samples e).key x = k := by simpa only [Samples.fiber,
            Finset.mem_filter,Finset.mem_univ,true_and] using hx
          have eq := kx.trans ky.symm
          have dispute : T.disputes e x y := ⟨eq,T.conflict e room ax ay eq (Ne.symm ne)⟩
          rw [ite_eq_left dispute]
        · rw [mul_zero]
          exact nn
      · rw [zero_mul]
        exact nn
    · rw [mul_zero]
      exact nn
  · rw [mul_zero]
    exact nn

def rare (e : Edge) (r : ℝ) := ∑ k ∈ (T.samples e).keys,
  if (T.samples e).total k < r then (T.samples e).total k else 0

theorem threshold (e : Edge) (room : 2*(2*T.radius) < p) (r : ℝ) (positive : 0 < r) :
    (T.samples e).pairLoss ≤ T.rare e r + T.disputeCost e / r :=
  ((T.samples e).threshold r positive).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (T.pair_to_conflict e room) positive.le))

theorem disputed_reduction (room : 2*(2*T.radius) < p) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    probability T.prover xor T.queries T.wrong ≤
      mass T.prover T.queries T.localFailure +
      (T.rare .first a + T.disputeCost .first / a) +
      (T.rare .second b + T.disputeCost .second / b) + Sequential.price T.queries :=
  T.reduction.trans
    (add_le_add (add_le_add (add_le_add le_rfl (T.threshold .first room a ha))
      (T.threshold .second room b hb)) le_rfl)

end Trial

end Cryptix.CertiAkita.Direct.ExtractRegistry

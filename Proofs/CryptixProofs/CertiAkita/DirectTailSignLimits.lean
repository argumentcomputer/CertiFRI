import CryptixProofs.CertiAkita.DirectTailSignPair

/-!
# Time, width and queries in the third signed comparison

The row games use the same setup in all calls. Distinct seed frames
with equal physical digests are accounted for separately. These
limits are hypotheses at the metered costs of the actual programs.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Cryptix.CertiBlake2b (Digest64)
open QuadField (E F K L model)
open LinkDigest (Space blake)
open TraceLine (Hash Claim)
open SignedMask (Problem)
open DigitCheck (shape)
open Qrom (Prover probability xor)
open ExtractRegistry (World Basis Samples Trial born mass marginal born_nonneg)
open Replay (Route Before Done Explained)
open Rows (pathF pathH decodedE decodedT)
open scoped Classical
open Product.Physical
open ExtractMeter (Strategy)
open Meter (Cost)

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (v u : W → Array F)

variable [Fintype W] (C : Strategy W)

theorem solo_bound (pin : QuadSetup.Receipt x.profile.capacity s)
    (E : Pair.Solo W) (exec : OneComputed E (one r x s v u))
    (row : Cost → ℝ) (limit : OneLimit (oneScore x.profile s) row) :
    mass C.prover C.calls (fun ω => solo r x s v u ω.2.2.2 ω.1) ≤ row (oneCost C E 1569) := by
  rw [← marginal C.prover C.calls (solo r x s v u)]
  refine le_trans ?_ (one_bound C E _ 1569 (one_queries r x s v u) exec _ row limit)
  unfold probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    Cryptix.CertiFRI.Qrom.measProb_mono ?_ _) (by positivity)
  exact fun _ hit => solo_win r x s v u pin hit

theorem pair_bound (pin : QuadSetup.Receipt x.profile.capacity s)
    (E : Pair.Engine W) (exec : TwoComputed E (two r x s v u))
    (row digest : Cost → ℝ) (limit : TwoLimit (twoRows x.profile s) row)
    (hashes : TwoLimit twoDigest digest) :
    (select r x s v u).fresh C.prover C.calls ≤
      row (twoCost C E 2998) + digest (twoCost C E 2998) := by
  have rows := two_bound C E _ 2998 (two_queries r x s v u) exec _ row limit
  have seeds := two_bound C E _ 2998 (two_queries r x s v u) exec _ digest hashes
  refine (fresh_le r x s v u C pin).trans ?_
  exact (Pair.Games.union C router _ _ _ (fun _ _ _ hit => hit)).trans (add_le_add rows seeds)

def comparison (a b : Cost → ℝ) (E : Pair.Engine W) :=
  Real.sqrt ((select r x s v u).overlap C.prover C.calls *
    (a (twoCost C E 2998) + b (twoCost C E 2998)))

theorem priced (pin : QuadSetup.Receipt x.profile.capacity s)
    (E : Pair.Solo W) (D : Pair.Engine W)
    (oneOK : OneComputed E (one r x s v u)) (twoOK : TwoComputed D (two r x s v u))
    (oneRate twoRate digest : Cost → ℝ) (single : OneLimit (oneScore x.profile s) oneRate)
    (pairs : TwoLimit (twoRows x.profile s) twoRate) (hashes : TwoLimit twoDigest digest) :
    mass C.prover C.calls (fun ω => solo r x s v u ω.2.2.2 ω.1) +
      mass C.prover C.calls (select r x s v u).Charged ≤
    oneRate (oneCost C E 1569) + (comparison r x s v u C twoRate digest D + QuadLane.price C.calls) :=
  add_le_add (solo_bound r x s v u C pin E oneOK oneRate single)
    ((select r x s v u).measured_overlap C.prover C.calls
      (pair_bound r x s v u C pin D twoOK twoRate digest pairs hashes))

end Cryptix.CertiAkita.Direct.Tail.Sign

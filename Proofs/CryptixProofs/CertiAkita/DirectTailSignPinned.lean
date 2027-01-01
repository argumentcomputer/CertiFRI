import CryptixProofs.CertiAkita.DirectTailSignPrice

/-!
# The pinned PCS reduction through the third signed tape

The measured decoder must still explain all three commitments.
This theorem removes the separate premise of a true packed trace
evaluation. It uses the two earlier readouts and the third decoder
on the very same measured state, and charges disturbance once.
The assumption on the PFold03 domain concerns physical answers
on the primary oracle. The price of the signed lanes is explicit.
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
open ExtractRegistry (disturbance)
open ExtractRegistry.Observation (Plan forget)
open Product.Physical.Pair.Games (KernelLimit DigestLimit)
open Cryptix.CertiAkita.Direct.Sequential (Public)

def oracleBudget (Q : ℕ) := (289/16384) * (((Q+81 : ℕ) : ℝ)/2^128)^2

theorem prices (Q : ℕ) :
    Product.Physical.allowance Q + (Replay.price Q + QuadLane.price Q) ≤ oracleBudget Q := by
  refine le_trans (add_le_add (le_refl (Product.Physical.allowance Q))
    (add_le_add (Replay.price_le Q) (lane_bound Q))) ?_
  rw [Product.Physical.allowance,oracleBudget,← add_mul,← add_mul]
  exact le_of_eq (by congr 1;norm_num)

private theorem settle (a b c d e f g i j k m n : ℝ) (old : a ≤ b+c+d+e+f)
    (split : b ≤ g+i) (tail : i ≤ j+k+m) (budget : e+m ≤ n) :
    a ≤ (g+c+d)+(j+k)+n+f := by
  linarith only [old,split,tail,budget]

variable {W U V : Type} [Fintype W] [Fintype U] [Fintype V]

def previous (P : Plan W U V) (w : (W × U) × V) := P.right w.1.2 w.2

variable (r : Route W) (pin : Public) {x : Input} {P : Plan W U V}
    {A : Prover Space Digest64 W} {Q : ℕ} (live : U → V → Array F)
    (decode : ((W × U) × V) → Array F) {C : Strategy ((W × U) × V)}

theorem pinned (valid : pin.input = some x)
    (same : Pair.Aligned r.front r.input r.passed P A Q C x)
    (progs : Pair.Programs ((W × U) × V))
    (exec : progs.Implements r.front x P.setup (Pair.work r.input P live))
    (D : Replay.Comparison.Decoder x.profile ((W × U) × V))
    (E : Pair.Solo ((W × U) × V)) (M : Pair.Engine ((W × U) × V))
    (read : D.Computed decode)
    (left : OneComputed E (one (r.pull forget) x P.setup (previous P) decode))
    (right : TwoComputed M (two (r.pull forget) x P.setup (previous P) decode))
    (kernel hash binding single double digest : Cost → ℝ)
    (old : KernelLimit P.setup kernel) (hashes : DigestLimit hash)
    (third : Replay.Comparison.RowLimit x.profile P.setup binding)
    (first : OneLimit (oneScore x.profile P.setup) single)
    (pairs : TwoLimit (twoRows x.profile P.setup) double) (seeds : TwoLimit twoDigest digest) :
    let T := recorded r.front r.input r.passed P A Q
    let lifted := r.pull (forget (L:=U) (K:=V))
    probability A xor Q (r.bad pin) ≤
      (mass T.prover Q (earlier T r.front x (Pair.recover live)) +
        kernel (progs.one.cost C) +
        Pair.charge T r.front x (Pair.recover live) (Pair.rates progs C kernel hash)) +
      (mass T.prover Q (unavailable lifted x P.setup (previous P) decode) +
        comparisons lifted x P.setup (previous P) decode C D E M binding single double digest) +
      oracleBudget Q + disturbance A Q T.prover Q forget := by
  intro T lifted
  have receipt := QuadSetup.derive_receipt same.setup
  have main := Pair.pinned_sound pin live valid same progs exec kernel hash old hashes
  have cut := earlier_cost T r.front x (Pair.recover live) rfl same.width same.radius
  have last := priced_gap lifted x P.setup (previous P) decode C D E M binding single double digest
    receipt read left right third first pairs seeds
  rw [same.state,same.queries] at last
  exact settle _ _ _ _ _ _ _ _ _ _ _ _ main cut last (prices Q)

end Cryptix.CertiAkita.Direct.Tail.Sign

import CryptixProofs.CertiAkita.DirectTailCheckLoss

/-!
# Pinned event with one explicit readout check

The failure event uses the original public verifier and its pending
claim. The comparison against a recorded prover leaves one test on
four measured arrays. Its failure is counted once per execution.
The matrix, digest, overlap and measurement terms are still charged.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Check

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

open Sign (one two OneComputed TwoComputed OneLimit TwoLimit oneScore twoRows twoDigest
  comparisons previous oracleBudget)

private theorem settle (a b c d e f i j k m n : ℝ) (old : a ≤ b+c+d+e+f)
    (readout : b ≤ i+j+k) (budget : e+k ≤ n) (cost : c+d+j = m) :
    a ≤ i + m + n + f := by
  linarith only [old,readout,budget,cost]

variable {W U V : Type} [Fintype W] [Fintype U] [Fintype V]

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
      mass T.prover Q (failed T lifted x (Pair.recover live) decode) +
      (kernel (progs.one.cost C) +
        Pair.charge T r.front x (Pair.recover live) (Pair.rates progs C kernel hash) +
        comparisons lifted x P.setup (previous P) decode C D E M binding single double digest) +
      oracleBudget Q + disturbance A Q T.prover Q forget := by
  intro T lifted
  have receipt := QuadSetup.derive_receipt same.setup
  have main := Pair.pinned_sound pin live valid same progs exec kernel hash old hashes
  have last := Sign.priced_cover lifted x P.setup (previous P) decode C D E M
    binding single double digest receipt read left right third first pairs seeds
    (unfinished T r.front x (Pair.recover live))
    (failed T lifted x (Pair.recover live) decode)
    (cover T lifted x (Pair.recover live) decode rfl rfl rfl same.width same.radius same.setup
      (previous P) (fun _ => rfl))
  rw [same.state,same.queries] at last
  exact settle _ _ _ _ _ _ _ _ _ _ _ main last (Sign.prices Q) rfl

end Cryptix.CertiAkita.Direct.Tail.Check

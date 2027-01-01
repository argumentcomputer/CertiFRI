import CryptixProofs.CertiAkita.DirectTailCheckPinned
import CryptixProofs.CertiAkita.DirectTailCheckNative

/-!
# Measuring the labels after all oracle calls

When the extractor only copies labels at the final step, recording
does not change the projected output law. The bound on failed
readouts still applies, and the two measured programs still need
implementations. This specialization does not assert that a final
measurement suffices to recover any particular hidden column.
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


open ExtractRegistry.Observation (record terminal_cost suffix_bound)

variable {W U V : Type} [Fintype W] [Fintype U] [Fintype V]

variable (r : Route W) (pin : Public) {x : Input} {P : Plan W U V}
    {A : Prover Space Digest64 W} {Q : ℕ} (live : U → V → Array F)
    (decode : ((W × U) × V) → Array F) {C : Strategy ((W × U) × V)}

theorem final_disturbance (P : Plan W U V) (A : Prover Space Digest64 W) (Q : ℕ)
    (end₁ : P.first.round = Q) (end₂ : P.second.round = Q) :
    disturbance A Q (record P.second (record P.first A)) Q forget = 0 := by
  have bound := suffix_bound A P.first Q P.second P.order end₂.le
    (fun _ _ => P.first.label) (fun _ _ => P.second.label) (fun _ => rfl) (fun _ => rfl)
  have first := terminal_cost A P.first (fun _ _ => P.first.label)
  have second := terminal_cost (record P.first A) P.second (fun _ _ => P.second.label)
  rw [end₁] at first
  rw [end₂] at second
  rw [first,second,zero_add] at bound
  exact le_antisymm bound (Finset.sum_nonneg fun _ _ => le_max_right ..)

theorem after_queries (end₁ : P.first.round = Q) (end₂ : P.second.round = Q)
    (valid : pin.input = some x)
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
      oracleBudget Q := by
  have result := pinned r pin live decode valid same progs exec D E M read left right
    kernel hash binding single double digest old hashes third first pairs seeds
  have eq : disturbance A Q (recorded r.front r.input r.passed P A Q).prover Q forget = 0 :=
    final_disturbance P A Q end₁ end₂
  dsimp only at result
  rwa [eq,add_zero] at result

end Cryptix.CertiAkita.Direct.Tail.Check

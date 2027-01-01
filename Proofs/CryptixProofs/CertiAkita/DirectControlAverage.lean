import CryptixProofs.CertiAkita.DirectControlTapes
import CryptixProofs.CertiAkita.DirectControlProject

/-!
# Passing a measured event to classical tapes

Averaging over the independent tapes commutes with averaging over
the shared oracle. Each fixed experiment uses the same tape for
all oracles. The final event may itself depend on the oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical
open Fork.Tail (Index width Output Replies Cache Calls Selector Accepted cacheOf cache_lane
  controllerMass pack atSeed chance fresh addr replace)
open Direct.Tail.Replay (Route)
open Fork.Tail.Budget (atom failed accepted)
open QuadField (F)

open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_prod)
open Extract (anchor anchor_ok anchor_sum average_accept)
open Cryptix.CertiAkita.Direct.Sequential (Public)
open Direct.Tail.Sign (atSeed)
open Fork.Tail (missing reportEvent Later recoveryCosts oracleCost oracleFactor scale)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open Product.Physical.Pair (Programs)
open Product.Physical.Pair.Games (KernelLimit DigestLimit)
open Meter (Cost)

variable {W : Type} [Fintype W] {r : Route W} {x : Input} {s : Array F}
    {C : Strategy W} {R L : ℕ}

def flag {Y : Type} (event : Y → Hash → Prop) (H : Hash) (y : Y) : ℝ :=
  if event y H then 1 else 0

theorem event_avg {Z Y : Type} [Fintype Z] (B : Strategy Z)
    (out : Z → Y) (event : Y → Hash → Prop) :
    probability B.prover xor B.calls (fun z H => event (out z) H) =
      avg fun H => expect B H (flag event H ∘ out) := by
  rw [← average_accept]
  refine congrArg avg (funext fun H => ?_)
  rw [← anchor_sum,expect_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Function.comp_apply,flag]
  by_cases ok : event (out z) H
  · rw [ite_eq_left ok,mul_one]
    exact Fork.Tail.observed_anchor _ _ ok
  · rw [ite_eq_right ok,mul_zero]
    by_contra nz
    exact ok (anchor_ok B.prover B.calls (fun y J => event (out y) J) H z nz)

namespace Tapes

variable (M : Tapes r x s C R L)

def total (C : Strategy W) (a : Profile) (v : Option (Output W a)) : Output W a :=
  let w := C.initial.2.2
  v.getD (w,(fun _ => (Digest64.zero,w)),(fun _ => Digest64.zero))

def projection (t : Coins R) (z : M.run.mem) : Output W x.profile :=
  total C x.profile (M.run.read t z)

theorem event (test : Output W x.profile → Hash → Prop) :
    probability M.ref.strategy.prover xor M.ref.strategy.calls
      (fun z H => test (M.ref.projection z) H) =
      avg fun t => probability (M.run.circuit t).prover xor (M.run.circuit t).calls
        (fun z H => test (M.projection t z) H) := by
  rw [event_avg M.ref.strategy M.ref.projection test]
  simp_rw [event_avg (M.run.circuit _) (M.projection _) test]
  rw [swap_avg (fun t H => expect (M.run.circuit t) H (flag test H ∘ M.projection t))]
  exact congrArg avg (funext fun H => (M.same H (flag test H ∘ total C x.profile)).symm)

theorem reports (read cells left : W → Array F) {pin : Public} (valid : pin.input = some x) :
    missing r x s read cells left C R pin ≤
      avg fun t => probability (M.run.circuit t).prover xor (M.run.circuit t).calls
        (fun z H => reportEvent r x s read cells left pin (M.projection t z) H) := by
  rw [← M.event (reportEvent r x s read cells left pin)]
  exact projected_reports r x s C R M.ref.strategy M.ref.projection read cells left
    valid M.ref.covers

end Tapes

end Cryptix.CertiAkita.Direct.Control

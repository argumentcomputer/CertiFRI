import CryptixProofs.CertiAkita.DirectControlController
import CryptixProofs.CertiAkita.DirectControlProject

/-!
# Pinned recovery with a constructed retry controller

The controller uses one admission and R new preparations, each
including admission. Both cost arguments keep the measured
controller's full work register and include decoding inside the
comparison programs. The hypothesis on later covers all inputs,
including those the original prover would never emit.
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

open Direct.Tail.Sign (atSeed)
open Fork.Tail (Later programMass)

open Cryptix.CertiAkita.Direct.Sequential (Public)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open Product.Physical.Pair (Programs)
open Product.Physical.Pair.Games (KernelLimit DigestLimit)
open Meter (Cost)
open Fork.Tail (recoveryCosts oracleCost oracleFactor scale)

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read cells left : W → Array F) (C : Strategy W)
    (D : Decoder x.profile W) (rate : Cost → ℝ)
    (R : ℕ) (later : Later W) (L : ℕ)
    (accept : ∀ w p H, (later w p).run H = true ↔ r.later w H p)
    (bound : ∀ w p, (later w p).QueryBound L)

variable {pin : Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)
    (progs : Programs (compile r x s C R later L accept bound).Z)
    (exec : progs.Implements r.front x s (projectedData r x read cells left
      (compile r x s C R later L accept bound).projection))
    (kernel hash : Cost → ℝ) (rows : KernelLimit s kernel) (hashes : DigestLimit hash)

include valid setup pos cpu limit exec rows hashes

theorem pinned_separate :
    probability C.prover xor C.calls (r.bad pin) ≤
      projectedCosts r x s read cells left (compile r x s C R later L accept bound).strategy
        (compile r x s C R later L accept bound).projection
        (QuadSetup.derive_receipt setup) progs kernel hash +
      recoveryCosts r x s read cells left C D rate R +
      oracleCost x.profile C.calls (reserved C R L) := by
  let M := compile r x s C R later L accept bound
  have result := projected_separate r x s read cells left C D rate R
    M.strategy M.projection valid setup pos cpu limit M.covers
    progs exec kernel hash rows hashes
  rw [M.calls] at result
  exact result

theorem pinned_recovery :
    probability C.prover xor C.calls (r.bad pin) ≤
      projectedCosts r x s read cells left (compile r x s C R later L accept bound).strategy
        (compile r x s C R later L accept bound).projection
        (QuadSetup.derive_receipt setup) progs kernel hash +
      recoveryCosts r x s read cells left C D rate R +
      oracleFactor x.profile * scale ((1+R)*(C.calls+1592+L)) := by
  rw [← reserved_eq C R L]
  let M := compile r x s C R later L accept bound
  exact projected_recovery r x s read cells left C D rate R M.strategy
    M.projection valid setup pos cpu limit M.covers progs exec kernel hash
    rows hashes _ (self_le C R L) M.calls.le

end Cryptix.CertiAkita.Direct.Control

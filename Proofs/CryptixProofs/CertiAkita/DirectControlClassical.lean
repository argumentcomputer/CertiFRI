import CryptixProofs.CertiAkita.DirectControlAverage

/-!
# Pinned recovery with independent classical coins

Every distinct tape is fixed before the oracle experiment.
The computation term is the mean of the actual costs evaluated
through the respective advantage functions, including each
measurement and decoding program. No time bound is inferred
from the number of oracle calls.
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

namespace Tapes

variable (M : Tapes r x s C R L) (read cells left : W → Array F)
    (progs : Coins R → Programs M.run.mem)
    (kernel hash : Cost → ℝ)

def charges (setupCert : QuadSetup.Receipt x.profile.capacity s) :=
  avg fun t => projectedCosts r x s read cells left (M.run.circuit t)
    (M.projection t) setupCert (progs t) kernel hash

def Implements : Prop := ∀ t, (progs t).Implements r.front x s
  (projectedData r x read cells left (M.projection t))

variable {pin : Public} (valid : pin.input = some x)
    (exec : M.Implements read cells left progs)
    (rows : KernelLimit s kernel) (hashes : DigestLimit hash)

include valid exec rows hashes in
theorem price (setupCert : QuadSetup.Receipt x.profile.capacity s) :
    missing r x s read cells left C R pin ≤
      M.charges read cells left progs kernel hash setupCert +
      Product.Physical.allowance (reserved C R L) := by
  refine (M.reports read cells left valid).trans ?_
  have one (t : Coins R) := projected_prefix r x s read cells left (M.run.circuit t)
    (M.projection t) valid setupCert (progs t) (exec t) kernel hash rows hashes
  have eq (t : Coins R) : Product.Physical.allowance (M.run.circuit t).calls =
      Product.Physical.allowance (reserved C R L) := congrArg _ (M.run.calls t)
  have avgBound := avg_mono one
  simp_rw [eq] at avgBound
  rw [avg_add,avg_const] at avgBound
  exact avgBound

variable (D : Decoder x.profile W) (rate : Cost → ℝ)
    (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)

include valid setup pos cpu limit exec rows hashes

theorem separate :
    probability C.prover xor C.calls (r.bad pin) ≤
      M.charges read cells left progs kernel hash (QuadSetup.derive_receipt setup) +
      recoveryCosts r x s read cells left C D rate R +
      oracleCost x.profile C.calls (reserved C R L) :=
  with_report r x s read cells left C D rate R valid setup pos cpu limit _ _
    (M.price read cells left progs kernel hash valid exec rows hashes
      (QuadSetup.derive_receipt setup))

theorem capped :
    probability C.prover xor C.calls (r.bad pin) ≤
      M.charges read cells left progs kernel hash (QuadSetup.derive_receipt setup) +
      recoveryCosts r x s read cells left C D rate R +
      oracleFactor x.profile * scale ((1+R)*(C.calls+1592+L)) := by
  rw [← reserved_eq C R L]
  exact (M.separate read cells left progs kernel hash valid exec rows hashes D rate setup
    pos cpu limit).trans
      (add_le_add le_rfl (Fork.Tail.cap_oracle _ _ _ _ (self_le C R L) le_rfl))

end Tapes

theorem pinned_tapes (r : Route W) (x : Input) (s : Array F) (C : Strategy W)
    (R L : ℕ) (later : Later W)
    (accept : ∀ w p H, (later w p).run H = true ↔ r.later w H p)
    (bound : ∀ w p, (later w p).QueryBound L) :
    ∃ M : Tapes r x s C R L, ∀ (read cells left : W → Array F)
      (progs : Coins R → Programs M.run.mem) (kernel hash : Cost → ℝ)
      (pin : Public), pin.input = some x → M.Implements read cells left progs →
      KernelLimit s kernel → DigestLimit hash →
      ∀ (D : Decoder x.profile W) (rate : Cost → ℝ)
      (setup : QuadSetup.derive? x.profile.capacity = some s),
      0 < R → D.Computed read → RowLimit x.profile s rate →
      probability C.prover xor C.calls (r.bad pin) ≤
        M.charges read cells left progs kernel hash (QuadSetup.derive_receipt setup) +
        recoveryCosts r x s read cells left C D rate R +
        oracleFactor x.profile * scale ((1+R)*(C.calls+1592+L)) := by
  let M := fixCoins C r x s R L later accept bound
  refine ⟨M,?_⟩
  intro read cells left progs kernel hash pin
  exact M.capped read cells left progs kernel hash (pin:=pin)

end Cryptix.CertiAkita.Direct.Control

import CryptixProofs.CertiAkita.DirectControlReport

/-!
# Pinned recovery with the two family comparisons charged

The result retains explicit implementation and game obligations,
readout and decoder rejection terms, and the finite retry loss.
Only the random-oracle terms from this part of the reduction
are combined into the squared allowance.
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

open Direct.Tail.Sign (OneProgram OneScore OneLimit OneComputed oneCost one_bound one_resources)
open Product.Physical
open Fork.Tail (SelectedEvent Conflict Rejected Changed Observed collision)

private theorem group (a b c d e f : ℝ) (le : b ≤ c + d + e) :
    a + b + f ≤ a + c + e + (d + f) := by linarith only [le]

namespace Tapes

variable (M : Tapes r x s C R L) (read cells left : W → Array F)
    (D : Decoder x.profile W) (rate : Cost → ℝ)
    (progs : Coins R → Programs M.run.mem) (kernel hash : Cost → ℝ)
    (E : Coins R → Pair.Solo M.run.mem) (matrix : Cost → ℝ)
    {pin : Public} (valid : pin.input = some x)
    (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)
    (exec : M.Implements read cells left progs)
    (rows : KernelLimit s kernel) (hashes : DigestLimit hash)
    (scan : M.Executes (Rows.program x.profile s read) E)
    (game : OneLimit (Rows.score x.profile s) matrix)

include valid setup pos cpu limit exec rows hashes scan game

theorem priced :
    probability C.prover xor C.calls (r.bad pin) ≤
      M.charges read cells left progs kernel hash (QuadSetup.derive_receipt setup) +
      M.expense E 0 matrix +
      residual r x s read cells left C D rate R +
      (recording (reserved C R L) (Digest.budget x.profile) +
        oracleCost x.profile C.calls (reserved C R L)) := by
  have base := M.separate read cells left progs kernel hash valid exec rows hashes D rate setup
    pos cpu limit
  exact base.trans (group _ _ _ _ _ _ (M.recovery_price read cells left D rate E matrix
    (QuadSetup.derive_receipt setup) scan game))

theorem metered (cap : reserved C R L ≤ 2^128) :
    probability C.prover xor C.calls (r.bad pin) ≤
      M.charges read cells left progs kernel hash (QuadSetup.derive_receipt setup) +
      M.expense E 0 matrix +
      residual r x s read cells left C D rate R +
      slice (reserved C R L) := by
  have base := M.priced read cells left D rate progs kernel hash E matrix valid setup pos cpu
    limit exec rows hashes scan game
  have larger := Fork.Tail.cap_oracle x.profile _ _ _ (self_le C R L) le_rfl
  exact base.trans (add_le_add le_rfl ((add_le_add le_rfl larger).trans
    (recording_price x.profile _ _ (enough C R L) cap (Digest.budget_le x.profile))))

end Tapes

/-- The controller is constructed before the choice of decoders and
comparison programs. No distributional or cost premise on an external
retry controller is required. -/
theorem pinned_metered (r : Route W) (x : Input) (s : Array F) (C : Strategy W)
    (R L : ℕ) (later : Later W)
    (accept : ∀ w p H, (later w p).run H = true ↔ r.later w H p)
    (bound : ∀ w p, (later w p).QueryBound L) :
    ∃ M : Tapes r x s C R L, ∀ (read cells left : W → Array F)
      (D : Decoder x.profile W) (rate : Cost → ℝ)
      (progs : Coins R → Programs M.run.mem) (kernel hash : Cost → ℝ)
      (E : Coins R → Pair.Solo M.run.mem) (matrix : Cost → ℝ)
      (pin : Public), pin.input = some x →
      ∀ setup : QuadSetup.derive? x.profile.capacity = some s,
      0 < R → D.Computed read → RowLimit x.profile s rate →
      M.Implements read cells left progs → KernelLimit s kernel → DigestLimit hash →
      M.Executes (Rows.program x.profile s read) E → OneLimit (Rows.score x.profile s) matrix →
      (1+R)*(C.calls+1592+L) ≤ 2^128 →
      probability C.prover xor C.calls (r.bad pin) ≤
        M.charges read cells left progs kernel hash (QuadSetup.derive_receipt setup) +
        M.expense E 0 matrix +
        residual r x s read cells left C D rate R +
        1/6 * ((((1+R)*(C.calls+1592+L) : ℕ) : ℝ)/2^128)^2 := by
  let M := fixCoins C r x s R L later accept bound
  refine ⟨M,?_⟩
  intro read cells left D rate progs kernel hash E matrix pin valid setup pos cpu limit
    exec rows hashes scan game
  rw [← reserved_eq C R L]
  exact M.metered read cells left D rate progs kernel hash E matrix valid setup pos cpu
    limit exec rows hashes scan game

end Cryptix.CertiAkita.Direct.Control

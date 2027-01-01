import CryptixProofs.CertiAkita.DirectControlRows
import CryptixProofs.CertiAkita.DirectControlAllowance

/-!
# One bounded comparison for all retained matrix rows

The matrix check needs no further oracle calls. A valid CPU
implementation has to decode the full measured word, normalize
the selected row and output it in the comparison wire format.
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

namespace Tapes

variable (M : Tapes r x s C R L) (read : W → Array F)
    (E : Coins R → Pair.Solo M.run.mem) (rate : Cost → ℝ)

theorem row_price (setup : QuadSetup.Receipt x.profile.capacity s)
    (cpu : M.Executes (Rows.program x.profile s read) E)
    (limit : OneLimit (Rows.score x.profile s) rate) :
    Fork.Tail.Transfer.reports r x s C.prover C.calls R (rowIssue x s read) ≤
      M.expense E 0 rate := by
  apply M.charge _ E 0 rate (Rows.bound x.profile s read) cpu _ limit
  intro H w zs hit
  exact Rows.scored setup read _ H hit

theorem matrix_calls (t : Coins R) :
    (oneCost (M.run.circuit t) (E t) 0).calls = reserved C R L :=
  (one_resources _ _ _).1.trans (M.run.calls t)

end Tapes

end Cryptix.CertiAkita.Direct.Control

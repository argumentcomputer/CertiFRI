import CryptixProofs.CertiAkita.DirectControlProjectMass
import CryptixProofs.CertiAkita.DirectForkPrice

/-!
# Pinned recovery priced on the controller's retained work labels

The projection acts inside the observation required of the measured
programs. Both the single program and the paired comparisons run on
the original controller register Z, including its retained history.
No circuit on a smaller projected space is introduced.

The product readout uses the original strategy C. The earlier PCS
terms use the controller B. The final query ceiling covers both.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open QuadField (F)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Strategy)
open Direct.Tail.Replay (Route)
open Cryptix.CertiAkita.Direct.Sequential (Public)
open Direct.Tail.Sign (atSeed)
open Qrom (Prover probability xor)
open Fork.Tail (Output Replies pack Accepted controllerMass selectedMass SelectedEvent
  observed observed_nn observed_anchor by_label)
open scoped Classical

open Fork.Tail (emitted saved carry checkedTrial reportData checked pinned
  recoveryCosts oracleCost oracleFactor scale cap_oracle)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open Product.Physical
open Product.Physical.Pair (Programs)
open Product.Physical.Pair.Games (KernelLimit DigestLimit)
open Meter (Cost)

variable {W Z : Type} [Fintype W] [Fintype Z]
    (r : Route W) (x : Input) (s : Array F) (read cells left : W → Array F)
    (C : Strategy W) (D : Decoder x.profile W) (rate : Cost → ℝ)
    (R : ℕ) (B : Strategy Z) (projection : Z → Output W x.profile)

def projectedData : Z → Pair.Observation :=
  reportData r x read cells left ∘ projection

def projectedCosts (setupCert : QuadSetup.Receipt x.profile.capacity s)
    (progs : Programs Z) (kernel hash : Cost → ℝ) :=
  let live := saved x.profile cells ∘ projection
  let T := checkedTrial x s setupCert r.front (emitted x.profile r.input ∘ projection)
    live (saved x.profile left ∘ projection) (carry x.profile read ∘ projection) B
  kernel (progs.one.cost B) + Pair.charge T r.front x live (Pair.rates progs B kernel hash)

private theorem check_projected {Y : Type} (front : Front) (input : Y → Sequential.Packet)
    (live first second : Y → Array F) (view : Z → Y)
    {pin : Public} (valid : pin.input = some x) (pinSetup : QuadSetup.Receipt x.profile.capacity s)
    (progs : Programs Z)
    (exec : progs.Implements front x s (Fork.Tail.data input live first second ∘ view))
    (kernel hash : Cost → ℝ) (rows : KernelLimit s kernel) (hashes : DigestLimit hash) :
    probability B.prover xor B.calls (fun z H =>
      failed pin front input (Fork.Tail.screen s input live first second) (view z) H) ≤
      Fork.Tail.prefixCost x s pinSetup front (input ∘ view) (live ∘ view)
        (first ∘ view) (second ∘ view) B progs kernel hash := by
  have dataEq : Fork.Tail.data input live first second ∘ view =
      Fork.Tail.data (input ∘ view) (live ∘ view) (first ∘ view) (second ∘ view) := rfl
  rw [dataEq] at exec
  have eventEq : (fun z H =>
      failed pin front input (Fork.Tail.screen s input live first second) (view z) H) =
      failed pin front (input ∘ view) (Fork.Tail.screen s (input ∘ view)
        (live ∘ view) (first ∘ view) (second ∘ view)) := rfl
  rw [eventEq]
  exact checked x s pinSetup front (input ∘ view) (live ∘ view) (first ∘ view) (second ∘ view)
    B pin valid progs exec kernel hash rows hashes

omit [Fintype W] in
theorem projected_prefix {pin : Public} (valid : pin.input = some x)
    (setupCert : QuadSetup.Receipt x.profile.capacity s) (progs : Programs Z)
    (exec : progs.Implements r.front x s (projectedData r x read cells left projection))
    (kernel hash : Cost → ℝ) (rows : KernelLimit s kernel) (hashes : DigestLimit hash) :
    probability B.prover xor B.calls
      (fun z H => Fork.Tail.reportEvent r x s read cells left pin (projection z) H) ≤
      projectedCosts r x s read cells left B projection setupCert progs kernel hash +
      Product.Physical.allowance B.calls := by
  unfold projectedData reportData at exec
  unfold Fork.Tail.reportEvent projectedCosts
  have result := check_projected x s B r.front (emitted x.profile r.input)
    (saved x.profile cells) (saved x.profile left) (carry x.profile read)
    projection valid setupCert progs exec kernel hash rows hashes
  unfold Fork.Tail.prefixCost at result
  exact result

private theorem separate_price (a b c d e f g m : ℝ) (mn : 0 ≤ m) (le : e ≤ 1/512 * f) :
    a + 193/16384*b + (c + (m*(d+e)+g)) ≤
      a + (c + (m*d+g)) + (193/16384*b + m/512*f) := by
  linarith only [mul_le_mul_of_nonneg_left le mn]

/-- Keep the earlier PCS charge abstract until the choice of controller. -/
theorem with_report {pin : Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)
    (price : ℝ) (calls : ℕ)
    (transfer : Fork.Tail.missing r x s read cells left C R pin ≤
      price + Product.Physical.allowance calls) :
    probability C.prover xor C.calls (r.bad pin) ≤
      price + recoveryCosts r x s read cells left C D rate R +
      oracleCost x.profile C.calls calls := by
  have base := pinned r x s read cells left C D rate R valid setup pos cpu limit
  refine (base.trans (add_le_add transfer le_rfl)).trans ?_
  exact separate_price _ _ _ _ _ _ _ _ (by positivity) (Direct.Tail.Replay.price_le C.calls)

theorem projected_separate {pin : Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)
    (law : Covers r x s C R B projection) (progs : Programs Z)
    (exec : progs.Implements r.front x s (projectedData r x read cells left projection))
    (kernel hash : Cost → ℝ) (rows : KernelLimit s kernel) (hashes : DigestLimit hash) :
    probability C.prover xor C.calls (r.bad pin) ≤
      projectedCosts r x s read cells left B projection (QuadSetup.derive_receipt setup)
        progs kernel hash +
      recoveryCosts r x s read cells left C D rate R +
      oracleCost x.profile C.calls B.calls := by
  have live := projected_prefix r x s read cells left B projection valid
    (QuadSetup.derive_receipt setup) progs exec kernel hash rows hashes
  have transfer := projected_reports r x s C R B projection read cells left valid law
  exact with_report r x s read cells left C D rate R valid setup pos cpu limit _ _
    (transfer.trans live)

theorem projected_recovery {pin : Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)
    (law : Covers r x s C R B projection) (progs : Programs Z)
    (exec : progs.Implements r.front x s (projectedData r x read cells left projection))
    (kernel hash : Cost → ℝ) (rows : KernelLimit s kernel) (hashes : DigestLimit hash)
    (N : ℕ) (initial : C.calls ≤ N) (overall : B.calls ≤ N) :
    probability C.prover xor C.calls (r.bad pin) ≤
      projectedCosts r x s read cells left B projection (QuadSetup.derive_receipt setup)
        progs kernel hash +
      recoveryCosts r x s read cells left C D rate R +
      oracleFactor x.profile * scale N :=
  (projected_separate r x s read cells left C D rate R B projection
    valid setup pos cpu limit law progs exec kernel hash rows hashes).trans
    (add_le_add le_rfl (cap_oracle x.profile C.calls B.calls N initial overall))

end Cryptix.CertiAkita.Direct.Control

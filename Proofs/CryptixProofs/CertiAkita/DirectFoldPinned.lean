import CryptixProofs.CertiAkita.DirectFoldShared
import CryptixProofs.CertiAkita.DirectFoldNative
import CryptixProofs.CertiAkita.DirectFoldMeter

/-!
# Public statement and pinned direct PCS reduction

The public relation is the arithmetic request on a single committed
live column vector for the pinned CheckEnv input. At BLAKE2b the
continuation is exactly the native byte reader. The probability law
uses a random oracle and charges the current range, product and line
regions. The front-end relation, lane and setup security, terminal
opening and computational assumptions still require separate proofs.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open Readout (book samples conflicts recordBoth)
open ExtractRegistry.Observation (Plan forget)

structure Statement (v : Sequential.Public) (x : Input) : Prop where
  profile : x.profile = v.pins.profile
  live : x.live = v.dimensions.live
  context : x.context = Native.context v.pins x.binding.statement v.dimensions v.heights
  auth : x.binding.vkAuth = v.pins.vkAuth
  canonical : ∃ c : StrictClaim, c.bytes = v.statement
  size : v.statement.size = 197
  root : x.binding.statement = Cryptix.B2M16.root v.statement
  digest : v.expected = x.binding.statement.toBytes
  wire : v.row = leafWire x.binding.statement
  width : v.row.size = 160
  claims : x.binding.claims = Cryptix.CertiBlake2b.hashWithPersonal claimTag v.row

theorem statement {v : Sequential.Public} {x : Input} (pin : v.input = some x) : Statement v x := by
  obtain ⟨_,_,bound,profile,live,_,context,_⟩ := Native.input_exact pin
  obtain ⟨c,sz,k,digest,expected,wire,width,claims⟩ := leaf_exact bound
  exact ⟨profile,live,context,Digest64.toBytes_injective k,c,sz,digest,expected,wire,width,claims⟩

def Relation (v : Sequential.Public) (front : Front) (b : Packet) :=
  Statement v b.x ∧ ∃ cells, Application front b cells

variable {W : Type} (pin : Sequential.Public) (front : Front) (input : W → Packet)
    (later : W → Hash → TraceLine.Claim → Prop)

section
variable {κ : Type} [ShellTape κ]

def Failure (w : W) (H : Hash) :=
  Readout.continued pin front input later w H ∧ ¬Relation pin front (input w)

theorem failure_eq :
    Failure pin front input later = Unexplained pin front input later := by
  funext w H
  apply propext
  unfold Failure Unexplained Relation
  exact and_congr_right fun cont => by rw [and_iff_right (statement cont.1)]

end

section
open scoped NativeTape

theorem byte_failure (w : W) :
    Failure pin front input later w blake ↔
      (pin.input = some (input w).x ∧ ∃ c, pin.native front (input w) = some c ∧ later w blake c) ∧
        ¬Relation pin front (input w) := by
  rw [Failure,Readout.concrete_event]

theorem byte_count (w : W) (ok : Readout.continued pin front input later w blake) :
    let b := input w
    b.cm.size + b.arithmetic.size + b.first.size + b.second.size + b.x.profile.heights +
      b.line.size = TraceLine.subtotal pin.pins.profile := by
  obtain ⟨fixed,c,hit,_⟩ := (Readout.concrete_event pin front input later w).mp ok
  obtain ⟨r,ran,_⟩ := (Sequential.checkEnv_iff fixed front c).mp hit
  obtain ⟨_,_,_,_,_,_,_,_,_,count⟩ := Sequential.scope fixed ran
  exact count

end

variable {κ : Type} [ShellTape κ]
variable [Fintype W] {U V : Type} [Fintype U] [Fintype V] (P : Plan W U V)
    (live : U → V → Array F) (A : Prover Space Digest64 W) (Q : ℕ)

theorem pinned_reduction {x : Input} (valid : pin.input = some x)
    (room : 2*(2*P.radius) < QuadField.p) :
    let T := recordBoth P A Q front input later
    probability A xor Q (Failure pin front input later) ≤
      mass T.prover Q (PhysicalMiss T pin front (fun w => live w.1.2 w.2)) +
      conflicts T .first + conflicts T .second + budget Q +
      disturbance A Q T.prover Q forget := by
  intro T
  rw [failure_eq,← physical_miss pin (fun w => live w.1.2 w.2) (T:=T) (front:=front) rfl]
  exact native_sound P A Q pin front input later live valid room

def PhysicalResidual (B : Book) (cells : W → Hash → Array F) (w : W) (H : Hash) :=
  pin.input = some (input w).x ∧ ∃ r, Ran (pipeline front) (input w) H r ∧
    later w H r.output ∧
    Remaining front (input w) H r (cells w H) (firstArray B H r) (secondArray B H r)

omit [Fintype W] in
theorem residual_iff (B : Book) (cells : W → Hash → Array F) (w : W) (H : Hash) :
    Residual pin front input later B cells w H ↔ PhysicalResidual pin front input later B cells w H := by
  apply and_congr_right
  intro _
  refine exists_congr fun r => and_congr_right fun run => ?_
  exact and_congr_right fun _ => gap_iff run _ _ _

open ExtractMeter (Strategy Reader Compatible Limit bill loss)
open Meter (Format Script Realization Cost)

theorem pinned_metered {Z : Type} {fmt : Format Space Digest64 W Z} {pack : W → ByteArray}
    {process : Script Space Digest64 Z} {N : ℕ} {x : Input} (valid : pin.input = some x)
    (B : Book) (cells : W → Hash → Array F) (R : Reader W) (prover : Strategy W)
    (M : Realization fmt pack process N) (format : Compatible R fmt)
    (score : Z → Prop) (adv : Cost → ℝ)
    (convert : ∀ w H, PhysicalResidual pin front input later B cells w H →
      score ((process (pack w)).run H))
    (paid : Limit fmt score adv) :
    prover.probability xor (Failure pin front input later) ≤
      loss prover * adv (bill R prover M.plan N) + budget prover.calls := by
  rw [failure_eq]
  exact metered pin valid front B input cells later R prover M format score adv
    (fun w H h => convert w H ((residual_iff pin front input later B cells w H).mp h)) paid

end Cryptix.CertiAkita.Direct.Product.Fold

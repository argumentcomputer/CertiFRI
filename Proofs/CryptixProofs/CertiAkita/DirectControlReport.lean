import CryptixProofs.CertiAkita.DirectControlDigest
import CryptixProofs.CertiAkita.DirectControlRecording
import CryptixProofs.CertiAkita.DirectControlMatrix

/-!
# PFold03 disagreements from the actual comparison trace

The hash queries used to reconstruct the headers and check the seed
messages already include both distinct addresses. The compressed
oracle pays for the entire classical scan, including malformed
records. No computational digest assumption is used for this term.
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

open Direct.Tail.Sign (sameDigest)

namespace Digest

omit [Fintype W] in
theorem price {Z : Type} [Fintype Z] (r : Route W) (a : Profile)
    (B : Strategy Z) (out : Z → Output W a) :
    probability B.prover xor B.calls (fun z H => sameDigest H ((program r a (out z)).run H)) ≤
      recording B.calls (budget a) := by
  refine Recording.traced_bound (program r a ∘ out) _ B.prover B.calls (budget a)
    (fun z => queries r a (out z)) ?_
  intro z H hit
  obtain ⟨l,t,ne,eq,first,second⟩ := trace_witness r a (out z) H hit
  exact ⟨l,t,H l,ne,first,eq.symm ▸ second⟩

end Digest

namespace Tapes

variable (M : Tapes r x s C R L) (read cells left : W → Array F)
    (D : Decoder x.profile W) (rate : Cost → ℝ)
    (E : Coins R → Pair.Solo M.run.mem) (matrix : Cost → ℝ)

include M in
theorem digest_price :
    Fork.Tail.Transfer.reports r x s C.prover C.calls R (digestIssue r x s read) ≤
      recording (reserved C R L) (Digest.budget x.profile) := by
  let event := fun v H => sameDigest H ((Digest.program r x.profile v).run H)
  refine (M.selected (digestIssue r x s read) event (Digest.correct r x s read)).trans ?_
  refine (avg_mono (fun t => ?_)).trans (avg_const _).le
  have hit := Digest.price r x.profile (M.run.circuit t) (M.projection t)
  exact hit.trans_eq (congrArg (fun q => recording q (Digest.budget x.profile))
    (M.run.calls t))

theorem recovery_price (setup : QuadSetup.Receipt x.profile.capacity s)
    (cpu : M.Executes (Rows.program x.profile s read) E)
    (limit : OneLimit (Rows.score x.profile s) matrix) :
    recoveryCosts r x s read cells left C D rate R ≤
      M.expense E 0 matrix + recording (reserved C R L) (Digest.budget x.profile) +
        residual r x s read cells left C D rate R :=
  residual_bound r x s read cells left C D rate R _ _
    (M.row_price read E matrix setup cpu limit) (M.digest_price read)

end Tapes

end Cryptix.CertiAkita.Direct.Control

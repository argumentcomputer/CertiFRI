import CryptixProofs.CertiAkita.DirectForkChecked

/-!
# The pinned PCS experiment with the second carry reconstructed

The augmented work word records the original word, all retained
neighboring words and the cached digests. Its second carry comes
only from deterministic recovery. The simulation requirement is
on joint measured labels for each oracle. It does not mention
truth of the relation or successful witness recovery.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)
open Direct.Tail (Header blocks imageTerms laneValues tape seedFrom)
open Direct.Tail.Rows (pathF pathH decodedT decodedE rawZ)
open Reduction.Projection (eqTable)
open Product.Fold (signedAction responseImage responseImage_base imageConvolution_base)
open TraceLine (Claim Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Direct.Tail.Replay (Route Before Done Explained)
open Direct.Tail.Sign (Prior)
open Qrom (Prover probability xor)
open scoped Classical
open Direct.Tail (seedMessage seedAddress parsed_seed_room header_exact header?)
open Direct.Tail.Rows (path_compare pathH_compare path_capacity loaded_bound PathDisagreement)
open Direct.Tail.Sign (pick_equiv tag)
open Product.Physical (failed)
open Direct.Tail.Check (verify_iff)
open Cryptix.CertiAkita.Direct.Sequential (Public Packet)
open Transfer (reports)
open Product.Physical.Pair (Programs)
open Product.Physical.Pair.Games (KernelLimit DigestLimit)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open ExtractMeter (Strategy)
open Meter (Cost)

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read : W → Array F)

variable (cells left : W → Array F) (C : Strategy W)
    (D : Decoder x.profile W) (rate : Cost → ℝ) (R : ℕ)
    (B : Strategy (Output W x.profile))


def emitted (a : Profile) (input : W → Packet) (out : Output W a) := input out.1

def saved (a : Profile) (decode : W → Array F) (out : Output W a) := decode out.1

def reportData :=
  data (emitted x.profile r.input) (saved x.profile cells) (saved x.profile left)
    (carry x.profile read)

def reportEvent (pin : Public) :=
  failed pin r.front (emitted x.profile r.input)
    (screen s (emitted x.profile r.input) (saved x.profile cells) (saved x.profile left)
      (carry x.profile read))

omit [Fintype W] in
theorem report_hit {pin : Public} (valid : pin.input = some x)
    (d : Digest64) (H : Hash) (w : W) (zs : Replies W x.profile)
    (hit : completed r x s read cells left (disputed r pin) d H w zs) :
    reportEvent r x s read cells left pin (pack x.profile d H w zs) H := by
  obtain ⟨falseApp,h,q,v,issue,runOK,test,truth⟩ := hit
  have pre := (verify_iff ..).mp test
  refine ⟨valid.trans (congrArg some issue.1.symm),⟨h.prev,issue.2.1,?_⟩,falseApp⟩
  rw [screen,carry_eq x.profile read runOK]
  exact ⟨pre.2,truth⟩

def Controller :=
  Implements C.prover C.calls x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) R B

theorem reports_le {pin : Public} (valid : pin.input = some x)
    (law : Controller r x s C R B) :
    missing r x s read cells left C R pin ≤
      probability B.prover xor B.calls (reportEvent r x s read cells left pin) :=
  controlled C.prover C.calls x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) R B law
    (completed r x s read cells left (disputed r pin)) _ (report_hit r x s read cells left valid)

def prefixBill (setupCert : QuadSetup.Receipt x.profile.capacity s)
    (progs : Programs (Output W x.profile)) (kernel hash : Cost → ℝ) :=
  prefixCost x s setupCert r.front (emitted x.profile r.input) (saved x.profile cells)
    (saved x.profile left) (carry x.profile read) B progs kernel hash

theorem pinned_recovery {pin : Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)
    (law : Controller r x s C R B) (progs : Programs (Output W x.profile))
    (exec : progs.Implements r.front x s (reportData r x read cells left))
    (kernel hash : Cost → ℝ) (rows : KernelLimit s kernel) (hashes : DigestLimit hash) :
    probability C.prover xor C.calls (r.bad pin) ≤
      prefixBill r x s read cells left B (QuadSetup.derive_receipt setup) progs kernel hash +
      paid r x s read cells left C D rate R := by
  have live := checked x s (QuadSetup.derive_receipt setup) r.front (emitted x.profile r.input)
    (saved x.profile cells) (saved x.profile left) (carry x.profile read) B
    pin valid progs exec kernel hash rows hashes
  exact (pinned r x s read cells left C D rate R valid setup pos cpu limit).trans
    (add_le_add ((reports_le r x s read cells left C R B valid law).trans live) le_rfl)

end Cryptix.CertiAkita.Direct.Fork.Tail

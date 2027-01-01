import CryptixProofs.CertiAkita.DirectForkReceipt

/-!
# Coverage of the four-array audit by three measured arrays

The retained success term uses the recovered second carry. The
original live column and the first carry are charged on the anchor
alone. A failure of the observed third column can occur on any of
the retained branches. The transfer estimate accounts for the
different stopping distribution on those branches.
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
open Direct.Tail.Replay.Route (fromWork)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open ExtractMeter (Strategy)
open Meter (Cost)

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read : W → Array F)
open Direct.Tail.Check (verify verify_iff initial stored audit?)
open Direct.Tail.Sign (output_cm)

variable (cells left : W → Array F)
open Transfer (reports keptEvent attempts)
variable (C : Strategy W) (D : Decoder x.profile W) (rate : Cost → ℝ)
    (R : ℕ) (B : W → Hash → Prop)

omit [Fintype W] in
theorem issued_bad {pin : Sequential.Public} (valid : pin.input = some x)
    (setup : QuadSetup.derive? x.profile.capacity = some s) :
    r.bad pin = fun w H =>
      Accepted r x s w H ∧ ¬Product.Fold.Relation pin r.front (r.input w) := by
  funext w H
  apply propext
  constructor
  · rintro ⟨input,⟨c,prev,h,t,q,done,last⟩,falseApp⟩
    have eq := Option.some.inj (input.symm.trans valid)
    have table := done.2.2.1
    rw [eq,setup] at table
    obtain rfl := Option.some.inj table
    exact ⟨⟨h,q,(issued_iff prev done).mpr ⟨eq,last⟩⟩,falseApp⟩
  · rintro ⟨⟨h,q,packet⟩,falseApp⟩
    exact ⟨valid.trans (congrArg some packet.1.symm),
      ⟨h.prev,packet.2.1,h,s,q,packet.2.2.1,packet.2.2.2⟩,falseApp⟩

def disputed (pin : Sequential.Public) (w : W) (_ : Hash) :=
  ¬Product.Fold.Relation pin r.front (r.input w)

def missing (pin : Sequential.Public) :=
  reports r x s C.prover C.calls R (completed r x s read cells left (disputed r pin))

theorem pinned {pin : Sequential.Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate) :
    probability C.prover xor C.calls (r.bad pin) ≤
      missing r x s read cells left C R pin + paid r x s read cells left C D rate R := by
  rw [issued_bad r x s valid setup]
  exact audit_cost r x s read cells left C D rate R (disputed r pin)
    pos (QuadSetup.derive_receipt setup) cpu limit

private theorem positive (a b c : ℝ) (hit : a ≤ b+c) (more : c < a) : 0 < b := by
  linarith only [hit,more]

attribute [local irreducible] paid Qrom.probability selectedMass Transfer.reports missing

theorem passing_family {pin : Sequential.Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)
    (excess : paid r x s read cells left C D rate R < probability C.prover xor C.calls (r.bad pin)) :
    width x.profile ≤ R ∧
    ∃ (d : Digest64) (H : Hash) (w : W) (zs : Replies W x.profile),
      Supported x.profile d (Accepted r x s) H w zs ∧
      Matching x.profile (Direct.Tail.Sign.atSeed r) d H w zs ∧
      Measured C.prover C.calls x.profile d H w zs ∧ disputed r pin w H ∧
      Complete r x s read cells left d H w zs := by
  have pass : 0 < missing r x s read cells left C R pin := positive (probability C.prover xor C.calls (r.bad pin))
    (missing r x s read cells left C R pin) (paid r x s read cells left C D rate R)
    (pinned r x s read cells left C D rate R valid setup pos cpu limit) excess
  unfold missing Transfer.reports at pass
  exact (selected_positive C.prover C.calls x.profile (Direct.Tail.Sign.atSeed r)
    (Accepted r x s) R (completed r x s read cells left (disputed r pin))).mp pass

end Cryptix.CertiAkita.Direct.Fork.Tail

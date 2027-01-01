import CryptixProofs.CertiAkita.DirectForkCalls
import CryptixProofs.CertiAkita.DirectTailCheckFinal

/-!
# Actual packet and private observation at the fork

A successful anchor is a continued packet under the fixed public
input and setup. A qualified observation also satisfies the proved
readout and product assertions for its third column. No prior
column or claimed predecessor evaluation is supplied.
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

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (read : W → Array F)

def Issued (w : W) (H : Hash) (h : Header) (q : Reduction.Pending) :=
  (r.input w).x = x ∧ Before r.front (r.input w) H = some h.prev ∧
    Done (r.input w) (r.proof w) H h.prev h s q ∧ r.later w H q

def Accepted (w : W) (H : Hash) := ∃ h q, Issued r x s w H h q

def Observed (w : W) (H : Hash) (h : Header) :=
  ∃ q, Issued r x s w H h q ∧ Explained h s H q (read w)

variable {r x s read} {w : W} {H : Hash} {h : Header} {q : Reduction.Pending}

theorem Issued.header (ok : Issued r x s w H h q) :
    header? x.profile h.prev h.bytes = some h := by
  rw [← ok.1]
  exact (header_exact ok.2.2.1.2.1).1

theorem Issued.picked (ok : Issued r x s w H h q) :
    r.pick H w = some ⟨h,r.proof w⟩ := by
  simp only [Route.pick,Direct.Tail.Replay.choose,ok.2.1,ok.2.2.1.2.1,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def]

theorem Issued.seed (ok : Issued r x s w H h q) :
    Direct.Tail.Sign.atSeed r w H = seedFrom H h := by
  simp only [Direct.Tail.Sign.atSeed,ok.picked,Option.map_some,Option.getD_some]

theorem Issued.shape (ok : Issued r x s w H h q) :
    h.a = x.profile ∧ h.prev.point.length = Direct.Tail.pointSize x.profile :=
  ⟨(header_exact ok.header).2.2.1,(header_exact ok.header).2.2.2.2.2.1⟩

theorem issued_iff {c : Claim} (prev : Before r.front (r.input w) H = some c)
    (done : Done (r.input w) (r.proof w) H c h s q) :
    Issued r x s w H h q ↔ (r.input w).x = x ∧ r.later w H q := by
  constructor
  · exact fun ok => ⟨ok.1,ok.2.2.2⟩
  · rintro ⟨valid,k⟩
    exact ⟨valid,by rwa [(header_exact done.2.1).2.1],
      by rwa [(header_exact done.2.1).2.1],k⟩

theorem accepted_bytes {pin : Sequential.Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s) :
    Accepted r x s w blake ↔ (r.input w).x = x ∧
      ∃ q, Direct.Tail.Replay.native pin r.front (r.input w) (r.proof w) = some q ∧
        r.later w blake q := by
  constructor
  · rintro ⟨h,q,ok⟩
    have pinOk := valid.trans (congrArg some ok.1.symm)
    exact ⟨ok.1,q,(Direct.Tail.Replay.native_iff pinOk ..).mpr
      ⟨h.prev,h,s,ok.2.1,ok.2.2.1⟩,ok.2.2.2⟩
  · rintro ⟨bound,q,raw,cont⟩
    have pinOk := valid.trans (congrArg some bound.symm)
    obtain ⟨c,h,t,prev,done⟩ := (Direct.Tail.Replay.native_iff pinOk ..).mp raw
    have eq := done.2.2.1
    rw [bound,setup] at eq
    obtain rfl := Option.some.inj eq
    exact ⟨h,q,(issued_iff prev done).mpr ⟨bound,cont⟩⟩

theorem Observed.system (ok : Observed r x s read w H h) :
    Direct.Tail.Rows.System h s (tape H h) (read w) := by
  obtain ⟨_,_,exp⟩ := ok
  exact (Direct.Tail.Rows.system_iff ..).mp exp.2.2.1

theorem Observed.boundary (ok : Observed r x s read w H h)
    (canon : normal x.profile (read w) = true) : Boundary x.profile s h.prev (read w) := by
  have eq := ok.system
  obtain ⟨_,issue,_⟩ := ok
  rw [← issue.shape.1] at canon ⊢
  exact ⟨issue.shape.2.trans (congrArg Direct.Tail.pointSize issue.shape.1.symm),
    eq.source,eq.direct,canon⟩

theorem Observed.at_draw (ok : Observed r x s read w H h) {d : Digest64}
    (choice : Direct.Tail.Sign.atSeed r w H = d) :
    Validated x.profile s h.prev (read w) (physical x.profile d H (read w)) := by
  have checks := equations ok.system
  obtain ⟨_,issue,_⟩ := ok
  rw [← choice,issue.seed,← issue.shape.1]
  exact checks

end Cryptix.CertiAkita.Direct.Fork.Tail

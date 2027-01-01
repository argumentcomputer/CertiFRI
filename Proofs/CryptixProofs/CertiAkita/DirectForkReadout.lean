import CryptixProofs.CertiAkita.DirectForkSeedPool
import CryptixProofs.CertiAkita.DirectForkBadDiagnostic

/-!
# Filling the second carry of the private readout

The diagnostic receives the second carried vector only from the
decoder. The remaining inputs are the recorded live cells, first
carry and third carry. The test uses the packet's own encoded
commitments and pending claim.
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

variable {W : Type} (r : Route W) (x : Input) (s : Array F)
    (read : W → Array F)
open Direct.Tail.Check (verify verify_iff initial stored audit?)
open Direct.Tail.Sign (output_cm)

variable (cells left : W → Array F)

def earlier (w : W) :=
  let b := r.input w
  initial b.x s (cells w) b.cm = true ∧
    stored b.x.profile .first s (left w) 8 b.first = true

def Complete : SelectedEvent W x.profile := fun d H w zs =>
  ∃ h q v, Issued r x s w H h q ∧
    run x.profile read d H w zs = some v ∧
    verify (r.input w) s 8 (cells w) (left w) v (read w) q = true ∧
    TraceLine.Correct v h.prev

variable {r x s read cells left} {w : W} {H : Hash} {d : Digest64}
    {h : Header} {q : Reduction.Pending} {v : Array F} {zs : Replies W x.profile}

theorem Issued.checked_carry (ok : Issued r x s w H h q) (prior : Prior x.profile s v h.prev) :
    stored (r.input w).x.profile .second s v 8 (r.input w).second = true := by
  obtain ⟨row,ran,prev⟩ := Sequential.ran_iff.mp ok.2.1
  have cm := (output_cm ran).trans ran.2.2.2.2.2.1
  rw [Prior,← ok.1,← prev,cm] at prior
  exact (Direct.Tail.Check.stored_iff (Direct.Tail.Check.selected ran).2 s v 8).mpr prior

theorem finish (pre : earlier r s cells left w)
    (hit : Delivered r x s read d H w zs) :
    Complete r x s read cells left d H w zs := by
  obtain ⟨hdr,out,y,ok,success,prior,claim,expl⟩ := hit
  have setup := QuadSetup.derive_receipt ok.2.2.1.2.2.1
  refine ⟨hdr,out,y,ok,success,?_,claim⟩
  rw [verify_iff]
  refine ⟨⟨setup.size,?_⟩,?_⟩
  · rw [ok.1]
    exact (ok.third_exact _).mpr ⟨expl.1,expl.2.1⟩
  · rw [Direct.Tail.Check.base,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨pre.2,ok.checked_carry prior⟩,pre.1⟩

theorem complete_blake {pin : Sequential.Public} (valid : pin.input = some x)
    (hit : Complete r x s read cells left d blake w zs) :
    ∃ q v, run x.profile read d blake w zs = some v ∧ r.later w blake q ∧
      audit? pin r.front (r.input w) (r.proof w) 8 (cells w) (left w) v (read w) =
        some (q,true) := by
  obtain ⟨a,q,v,ok,yes,pass,_⟩ := hit
  have pinned := valid.trans (congrArg some ok.1.symm)
  have parsed := (Direct.Tail.Replay.native_iff pinned r.front (r.proof w) q).mpr
    ⟨a.prev,a,s,ok.2.1,ok.2.2.1⟩
  refine ⟨q,v,yes,ok.2.2.2,?_⟩
  rw [Direct.Tail.Check.audit_eq pinned ok.2.2.1.2.2.1,parsed,Option.map_some]
  exact congrArg (fun flag => some (q,flag)) pass

end Cryptix.CertiAkita.Direct.Fork.Tail

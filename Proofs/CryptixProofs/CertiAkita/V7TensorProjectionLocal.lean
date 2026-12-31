import CryptixProofs.CertiAkita.V7TensorLaw
import CryptixProofs.CertiAkita.V7TensorProjection
import CryptixProofs.CertiAkita.V7RecordView

/-!
# Tensor event locality at the sixth physical absorption

After replacing the tensor vector itself by a candidate draw, the event
depends on the verified opening geometry and its first model message.
All later commitments, paths, challenges, work answers and sampled
indices can be discarded. No query-count restriction is needed here.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.TensorProjection

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Fri
open Cryptix.CertiBlake2b.P3Bridge
open Oracle (FractionLE Balanced)
open PcsRbr (TensorChal)
open V7Duplex.Pack (collect)
open V7Sample (Tape)
open RecoverTensor (Row)
open scoped Classical

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO
open Cryptix.CertiFRI.Exec.Stark
open PcsStep (Frame Run)
open DrawPins (Rows)
open RecoverTensor (first1280 stream count T)
open GoldilocksExt5 (starkModel)

def test (s : Schedule) (f : Frame) (ok : f.Shape) (com : Rows) (row : Row) :=
  ∃ r, read f.params f.shape row = some r ∧ TensorLaw.event s (f.actual ok) com r

def erased (p : FriParams) (shape : ClaimShape) (raw : Recovery.Message)
    (arity : 0 < p.maxLogArity)
    (height : logMaxHeight p.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) :
    Run where
  P := modelParamsMulti starkModel.toFieldModel p shape (scheduleOfShape p shape)
    (starkModel.wellFormed _ _ height) (scheduleOfShape_pos arity) (scheduleOfShape_sum_le arity)
  W := maxWidth shape
  M := maxOpeningsPerHeight p.logBlowup shape
  coord := tensorCoordMulti p shape (scheduleOfShape p shape)
  pf := ⟨fun _ _ => #[],fun _ _ => [],fun _ _ => #[],fun _ _ => []⟩
  msg := fun _ => viewMulti starkModel.toFieldModel p shape (scheduleOfShape p shape) raw
  r := (fun _ => 0,fun _ => 0)
  β := fun _ => 0
  idx := fun _ => 0

def early (s : Schedule) (p : FriParams) (shape : ClaimShape) (raw : Recovery.Message)
    (com : Rows) (row : Row) :=
  if h : 0 < p.maxLogArity ∧ logMaxHeight p.logBlowup shape ≤
      TwoAdicOps.twoAdicity (F := Goldilocks) then
    ∃ r, read p shape row = some r ∧ TensorLaw.event s (erased p shape raw h.1 h.2) com r
  else False

theorem early_eq (s : Schedule) (f : Frame) (ok : f.Shape) (com : Rows) :
    test s f ok com = early s f.params f.shape ((Recovery.view f).raw 0) com := by
  funext row
  rw [early,dite_eq_left ⟨(f.geometry ok).1,(f.geometry ok).2.1⟩]
  rfl

theorem test_eq (s : Schedule) {f g : Frame} {com com' : Rows}
    (ok : f.Shape) (ok' : g.Shape) (params : f.params = g.params) (shape : f.shape = g.shape)
    (raw : (Recovery.view f).raw 0 = (Recovery.view g).raw 0) (rows : com = com') :
    test s f ok com = test s g ok' com' := by
  rw [early_eq,early_eq,params,shape,raw,rows]

theorem test_rate {s : Schedule} {f : Frame} {ok : f.Shape} {com : Rows}
    (g : TensorLaw.Geometry (f.actual ok) s) :
    FractionLE (test s f ok com) (RecoverPrice.tensorRate s) :=
  rate f.params f.shape g.width (TensorLaw.rate g)

theorem test_hit {s : Schedule} {f : Frame} {ok : f.Shape} {com : Rows} {d : Digest64}
    (phase : LookupDraw.Phase (T f) f.state 5 d ByteArray.empty)
    (safe : ¬ Physical.Aborted (T f)) (values : 0 < f.values.size) (fit : count f ≤ 32)
    (bad : (f.actual ok).BadClaims com s.physicalTheta)
    (miss : (f.actual ok).TensorMiss com s.physicalTheta) :
    test s f ok com (first1280 (stream f d)) :=
  ⟨f.tensor,actual phase safe values fit,bad,miss⟩

end Cryptix.CertiAkita.V7.TensorProjection

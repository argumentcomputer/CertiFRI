import CryptixProofs.CertiAkita.V7FoldLawStep
import CryptixProofs.CertiAkita.V7RecordView

/-!
# A fold predicate recovered from two PCS messages

The tensor schedule and the opening statement fix the input. The
current commitment fixes the word read against one proposed row
interpretation. This suffices to test every possible new challenge.
The projection contains no paths, indices, final coefficients or fold
challenge array.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.FoldLaw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel curveListCA_fp5)
open Oracle Oracle.MerkleRO PcsRbr
open DrawPins (Rows)
open PcsStep (Run Frame)
open TensorLaw (Geometry)
open scoped Classical

structure Context where
  params : FriParams
  shape : ClaimShape
  initial : Recovery.Message
  current : Recovery.Message
  sched : TensorSchedule GoldilocksExt5

def context (f : Frame) (i : ℕ) : Context :=
  ⟨f.params,f.shape,(Recovery.view f).raw 0,(Recovery.view f).raw (i+1),f.draws.schedule⟩

def Context.Ok (c : Context) :=
  0 < c.params.maxLogArity ∧
  logMaxHeight c.params.logBlowup c.shape ≤ TwoAdicOps.twoAdicity (F := Goldilocks)

def Context.test (c : Context) (s : Schedule) (com : Rows) (i : ℕ) : Fp5Model → Prop :=
  if ok : c.Ok then
    let arities := scheduleOfShape c.params c.shape
    let p := modelParamsMulti starkModel.toFieldModel c.params c.shape arities
      (starkModel.wellFormed _ _ ok.2) (scheduleOfShape_pos ok.1) (scheduleOfShape_sum_le ok.1)
    let read := viewMulti starkModel.toFieldModel c.params c.shape arities
    let r : TensorChal Fp5Model (maxWidth c.shape)
        (maxOpeningsPerHeight c.params.logBlowup c.shape) :=
      (fun j => (c.sched.colChallenges.getD j.val 0).toModel,
       fun j => (c.sched.openChallenges.getD j.val 0).toModel)
    let input := pcsInputTensor p.shift (tensorCoordMulti c.params c.shape arities)
      (p.claims (read c.initial) com) r
    let word := (p.read (i+1) (read c.current) com).word
    fun x => ¬ GoodChallengeArity (2 ^ p.ldt.logArity i) (p.ldt.zeta i)
      (p.ldt.domain i) (p.ldt.domain (i+1)) (p.ldt.degree (i+1))
      s.physicalTheta (input (i+1)) word x
  else fun _ => False

theorem test_eq (s : Schedule) (f : Frame) (ok : f.Shape) (com : Rows) (i : ℕ) :
    (context f i).test s com i = event s (f.actual ok) com i := by
  have valid : (context f i).Ok := ⟨(f.geometry ok).1,(f.geometry ok).2.1⟩
  rw [Context.test,dite_eq_left valid]
  rfl

theorem congr {s : Schedule} {f g : Frame} {ok : f.Shape} {ok' : g.Shape}
    {com com' : Rows} {i : ℕ}
    (params : f.params = g.params) (shape : f.shape = g.shape)
    (initial : (Recovery.view f).raw 0 = (Recovery.view g).raw 0)
    (current : (Recovery.view f).raw (i+1) = (Recovery.view g).raw (i+1))
    (sched : f.draws.schedule = g.draws.schedule) (rows : com = com') :
    event s (f.actual ok) com i = event s (g.actual ok') com' i := by
  have same : context f i = context g i := by
    rw [context,context,params,shape,initial,current,sched]
  rw [← test_eq,← test_eq,same,rows]

end Cryptix.CertiAkita.V7.FoldLaw

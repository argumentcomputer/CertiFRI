import CryptixProofs.CertiAkita.V7TailSampled

/-!
# Terminal query test before any openings or index data

The state used to test a candidate counter row can be built with
empty authentication arrays and dummy indices. All round messages,
fold challenges and tensor vectors must still coincide pointwise.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open Oracle Oracle.MerkleRO

abbrev Message := List (Observation Goldilocks GoldilocksExt5 Digest64)

structure View where
  p : FriParams
  shape : ClaimShape
  raw : ℕ → Message
  cols : Array GoldilocksExt5
  opens : Array GoldilocksExt5
  betas : Array GoldilocksExt5

def view (f : Frame) : View :=
  ⟨f.params,f.shape,messagesMulti f.params f.arities f.roots f.points f.values f.π.openingProof,
    f.draws.schedule.colChallenges,f.draws.schedule.openChallenges,f.draws.betas⟩

def View.Ok (v : View) :=
  0 < v.p.maxLogArity ∧
  logMaxHeight v.p.logBlowup v.shape ≤ TwoAdicOps.twoAdicity (F := Goldilocks) ∧
  v.p.numQueries ≤ 187

def View.model (v : View) (ok : v.Ok) : Run where
  P := modelParamsMulti starkModel.toFieldModel v.p v.shape (scheduleOfShape v.p v.shape)
    (starkModel.wellFormed _ _ ok.2.1) (scheduleOfShape_pos ok.1) (scheduleOfShape_sum_le ok.1)
  W := maxWidth v.shape
  M := maxOpeningsPerHeight v.p.logBlowup v.shape
  coord := tensorCoordMulti v.p v.shape (scheduleOfShape v.p v.shape)
  pf := ⟨fun _ _ => #[],fun _ _ => [],fun _ _ => #[],fun _ _ => []⟩
  msg := fun j => viewMulti starkModel.toFieldModel v.p v.shape (scheduleOfShape v.p v.shape)
    (v.raw j)
  r := (fun i => (v.cols.getD i.val 0).toModel,fun i => (v.opens.getD i.val 0).toModel)
  β := fun j => (v.betas.getD j 0).toModel
  idx := fun _ => 0

def View.test (v : View) (com : Rows) (θ : ℝ) : Row 23 → Prop :=
  if h : v.Ok then TailSet.miss (v.model h) com θ h.2.2 else fun _ => False

theorem test_eq (f : Frame) (ok : f.Shape) (q : f.params.numQueries ≤ 187)
    (com : Rows) (θ : ℝ) :
    (view f).test com θ = TailSet.miss (f.actual ok) com θ q := by
  have h : (view f).Ok := ⟨(f.geometry ok).1,(f.geometry ok).2.1,q⟩
  rw [View.test,dite_eq_left h]
  rfl

end Cryptix.CertiAkita.V7.Recovery

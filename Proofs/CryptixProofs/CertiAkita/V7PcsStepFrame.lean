import CryptixProofs.CertiAkita.V7PcsStepEvents

/-!
# A typed multi-arity run with the sampled v7 transcript

The opening points and values come from the given pinned opening
claims. The tensor vectors, folding challenges, proof of work and
indices all come from the executable challenger after the ζ draw.
Restoring paths leaves this challenger and the opening messages fixed.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PcsStep

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard Rows)
open Oracle Oracle.MerkleRO PcsRbr
open P3.Pruned

abbrev Paths := Array (Array (List Digest64))

structure Frame where
  H : WireHash.Table
  params : FriParams
  state : Physical.State
  claims : Array (CommitmentOpening GoldilocksExt5 Digest64)
  π : Stark.Proof Goldilocks GoldilocksExt5 Digest64 (PrunedPaths Digest64) (PrunedPaths Digest64)

namespace Frame

variable (f : Frame)

def shape := claimShape f.claims
def arities := scheduleOfShape f.params f.shape
def roots := f.claims.map (·.commitment)
def points := claimPoints f.claims
def values := claimValues f.claims
def draws := transcriptFromTensorMulti (Physical.challenger (WireHash.transcriptPart f.H))
  f.state f.params f.shape f.arities f.values f.π.openingProof

def Passed : Prop :=
  verifyClaimsFromTensorMultiArity
    (prunedMmcs (inputHasher starkModel.toFieldModel (WireHash.trees f.H)))
    (prunedMmcs (friHasher starkModel.toFieldModel (WireHash.trees f.H)))
    (Physical.challenger (WireHash.transcriptPart f.H)) f.state f.params f.claims
    f.π.openingProof = true

def Shape : Prop :=
  shapeOkMultiArity (F := Goldilocks) f.arities f.params f.shape f.roots f.points f.values
    f.π.openingProof = true

def Accepted : Prop :=
  verifyWithTensorMulti
    (prunedMmcs (inputHasher starkModel.toFieldModel (WireHash.trees f.H)))
    (prunedMmcs (friHasher starkModel.toFieldModel (WireHash.trees f.H)))
    f.params f.shape f.arities f.roots f.points f.values f.π.openingProof f.draws = true

theorem passed (ok : f.Passed) : f.Shape ∧ f.Accepted := by
  simp only [Passed,verifyClaimsFromTensorMultiArity,verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule,Bool.and_eq_true] at ok
  exact ok.2

theorem sizes :
    f.draws.schedule.colChallenges.size = tensorNumChallenges (maxWidth f.shape) ∧
    f.draws.schedule.openChallenges.size =
      tensorNumChallenges (maxOpeningsPerHeight f.params.logBlowup f.shape) := by
  simp only [draws,transcriptFromTensorMulti,transcriptTailTensorMulti,
    TensorSchedule.sample,List.size_toArray,length_sampleExtMany,and_self]

theorem work (ok : f.Accepted) :
    f.draws.powOk = true ∧ f.draws.indices.size = f.params.numQueries ∧
      ∀ t : Fin f.params.numQueries,
        f.draws.indices.getD t.val 0 < 2 ^ logMaxHeight f.params.logBlowup f.shape := by
  simp only [Accepted,verifyWithTensorMulti,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    List.mem_range,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,fun t => ok.1.1.1.2 _ t.isLt⟩

theorem geometry (ok : f.Shape) :
    0 < f.params.maxLogArity ∧
    logMaxHeight f.params.logBlowup f.shape ≤ TwoAdicOps.twoAdicity (F := Goldilocks) ∧
    scheduleValid f.params f.shape f.arities = true := by
  simp only [Shape,shapeOkMultiArity,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
  have h := ok.1.1.1.1.1.1.1.1.1.1
  exact ⟨Nat.pos_of_ne_zero h.1.1.1.1.2,h.1.2,h.2⟩

def messages (j : ℕ) :=
  viewMulti starkModel.toFieldModel f.params f.shape f.arities
    (messagesMulti f.params f.arities f.roots f.points f.values f.π.openingProof j)

def tensor : TensorChal Fp5Model (maxWidth f.shape)
    (maxOpeningsPerHeight f.params.logBlowup f.shape) :=
  (fun i => (f.draws.schedule.colChallenges.getD i.val 0).toModel,
   fun i => (f.draws.schedule.openChallenges.getD i.val 0).toModel)

def beta (i : ℕ) := (f.draws.betas.getD i 0).toModel

def index (i : Fin f.params.numQueries) := f.draws.indices.getD i.val 0

/-- Agreement with the actual input messages at every supported level.
This does not rely on any model of uniformly drawn challenges. -/
theorem agree (I C : Paths) :
    AgreesTensorMulti starkModel.toFieldModel f.params f.shape f.arities f.roots f.points f.values
      (f.π.withPaths I C).openingProof f.draws f.messages f.tensor f.beta f.index := by
  obtain ⟨col,op⟩ := f.sizes
  refine ⟨fun _ _ => rfl,col,op,rfl,rfl,?_,?_,fun _ _ => rfl,fun _ => rfl⟩
  · intro b
    change (f.draws.schedule.colChallenges.getD b.val 0).toModel =
      f.draws.schedule.colChallenges[b.val].toModel
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (by rw [col]; exact b.isLt),
      Option.getD_some]
  · intro b
    change (f.draws.schedule.openChallenges.getD b.val 0).toModel =
      f.draws.schedule.openChallenges[b.val].toModel
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (by rw [op]; exact b.isLt),
      Option.getD_some]

def paramsM (ok : f.Shape) :=
  modelParamsMulti starkModel.toFieldModel f.params f.shape f.arities
    (starkModel.wellFormed _ _ (f.geometry ok).2.1)
    (scheduleOfShape_pos (f.geometry ok).1) (scheduleOfShape_sum_le (f.geometry ok).1)

def run (ok : f.Shape) (I C : Paths) : Run where
  P := f.paramsM ok
  W := maxWidth f.shape
  M := maxOpeningsPerHeight f.params.logBlowup f.shape
  coord := tensorCoordMulti f.params f.shape f.arities
  pf := modelProofMulti starkModel.toFieldModel f.params f.shape (f.π.withPaths I C).openingProof
  msg := f.messages
  r := f.tensor
  β := f.beta
  idx := f.index

end Frame

end Cryptix.CertiAkita.V7.PcsStep

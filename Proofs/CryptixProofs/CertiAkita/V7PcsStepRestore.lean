import CryptixProofs.CertiAkita.V7PcsStepFrame

/-!
# Restoration of the sampled pruned Merkle paths

The existing CertiFRI unpruning theorem reconstructs paths from
exactly the submitted digests. This file retains the two restoration
equations, actual BLAKE2b table, input and FRI verification results,
and the final polynomial equalities for every sampled index.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PcsStep

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard Rows)
open Oracle Oracle.MerkleRO PcsRbr
open P3.Pruned

/-- Adapter for CertiFRI's path-restoration theorem. Its interface has
a challenge branch that path restoration never calls. All challenges
used below are supplied by `Frame.draws` separately. -/
private def hashes (H : WireHash.Table) :
    ∀ x, STAns Goldilocks GoldilocksExt5 Digest64 Fp5Model 0 0 0 x
  | .chal _ _ => (default : UTensorAns Fp5Model 0 0 0)
  | .other (.rows xs) => (WireHash.trees H).hashRows xs
  | .other (.node x y) => (WireHash.trees H).compress x y

namespace Frame

variable (f : Frame) (ok : f.Shape)

def restoreInputs :=
  let u := f.run ok #[] #[]
  ((List.finRange u.P.batches).map fun b =>
    restorePaths (WireHash.trees f.H) (u.P.dims b)
      (Array.ofFn fun t : Fin u.P.queries =>
        u.idx t >>> (u.P.n - Cryptix.CertiFRI.Merkle.maxLogHeight (u.P.dims b).toList))
      (Array.ofFn (u.pf.inputRows b))
      (match f.π.openingProof.inputOpenings[b.val]? with
        | some o => o.openingProof | none => ⟨#[]⟩)).mapM id

def restoreFri :=
  let u := f.run ok #[] #[]
  ((List.range u.P.rounds).map fun i =>
    restorePaths (WireHash.trees f.H) (u.P.commitDims i)
      (Array.ofFn fun t : Fin u.P.queries => u.idx t >>> u.P.cum (i+1))
      (Array.ofFn fun t : Fin u.P.queries => #[u.P.encRow (u.row i t)])
      (match f.π.openingProof.commitPhaseOpenings[i]? with
        | some o => o.openingProof | none => ⟨#[]⟩)).mapM id

/-- Canonical paths. Both option successes are required in `Restored`. -/
def inputs : Paths := ((f.restoreInputs ok).getD []).toArray
def commits : Paths := ((f.restoreFri ok).getD []).toArray

def actual := f.run ok (f.inputs ok) (f.commits ok)

structure Restored : Prop where
  input : f.restoreInputs ok = some (f.inputs ok).toList
  fri : f.restoreFri ok = some (f.commits ok).toList
  work : f.draws.powOk = true
  length : f.draws.indices.size = f.params.numQueries
  range : ∀ t, (f.actual ok).idx t < 2^(f.actual ok).P.n
  authenticated :
    let u := f.actual ok
    modelChecksTensorMulti u.P u.W u.M u.coord (WireHash.trees f.H) u.pf u.msg u.r u.β u.idx = true

theorem restored (passed : f.Accepted) : f.Restored ok := by
  have geo := f.geometry ok
  obtain ⟨I,C,input,fri,verify⟩ := unprune_verifyWithTensorMulti_pruned starkModel
    (hashes f.H) f.params f.shape f.arities (scheduleOfShape_pos geo.1)
    (scheduleOfShape_sum_le geo.1) geo.2.1 f.roots f.points f.values f.π f.draws
    f.messages f.tensor f.beta f.index ok (f.agree #[] #[]) passed
  have input : f.restoreInputs ok = some I.toList := by
    refine Eq.trans ?_ input
    dsimp only [restoreInputs,run,paramsM]
    congr 2
    funext b
    congr 1
    cases f.π.openingProof.inputOpenings[b.val]? <;> rfl
  have fri : f.restoreFri ok = some C.toList := by
    refine Eq.trans ?_ fri
    dsimp only [restoreFri,Run.row,run,paramsM]
    congr 2
    funext i
    congr 1
    cases f.π.openingProof.commitPhaseOpenings[i]? <;> rfl
  have eI : f.inputs ok = I := by rw [inputs,input,Option.getD_some,Array.toArray_toList]
  have eC : f.commits ok = C := by rw [commits,fri,Option.getD_some,Array.toArray_toList]
  obtain ⟨work,length,range⟩ := f.work passed
  refine ⟨by rw [eI,input],by rw [eC,fri],work,length,range,?_⟩
  rw [actual,eI,eC]
  have shapeI := (withPaths_friShapeOkMultiArity f.arities f.params f.shape
    f.roots f.points f.values f.π I C).trans ok
  exact (modelChecksTensorMulti_of_verifyWithTensorMulti starkModel.toFieldModel f.params f.shape
    f.arities (starkModel.wellFormed _ _ geo.2.1) (scheduleOfShape_pos geo.1)
    (scheduleOfShape_sum_le geo.1) (WireHash.trees f.H) shapeI (f.agree I C) verify).2

end Frame

namespace Frame.Restored

variable {f : Frame} {ok : f.Shape} (h : f.Restored ok)
include h

theorem final : (f.actual ok).Final := by
  have eq := h.authenticated
  simp only [modelChecksTensorMulti,Bool.and_eq_true,decide_eq_true_eq] at eq
  exact eq.1.2

theorem input_open :
    let u := f.actual ok
    ∀ b, Cryptix.CertiFRI.Merkle.verifyOpenings (WireHash.trees f.H)
      ((u.msg 0).inputRoots b) (u.P.dims b)
      (Array.ofFn fun t => u.idx t >>>
        (u.P.n - Cryptix.CertiFRI.Merkle.maxLogHeight (u.P.dims b).toList))
      (Array.ofFn (u.pf.inputRows b)) (Array.ofFn (u.pf.inputPaths b)) = true := by
  have eq := h.authenticated
  simp only [modelChecksTensorMulti,Bool.and_eq_true,List.all_eq_true] at eq
  exact fun b => eq.1.1 b (List.mem_finRange _)

theorem fri_open :
    let u := f.actual ok
    ∀ i < u.P.rounds, Cryptix.CertiFRI.Merkle.verifyOpenings (WireHash.trees f.H)
      (u.msg (i+1)).commitRoot (u.P.commitDims i)
      (Array.ofFn fun t => u.idx t >>> u.P.cum (i+1))
      (Array.ofFn fun t => #[u.P.encRow (u.row i t)])
      (Array.ofFn (u.pf.commitPaths i)) = true := by
  have eq := h.authenticated
  simp only [modelChecksTensorMulti,Bool.and_eq_true,List.all_eq_true,List.mem_range] at eq
  exact eq.2

end Frame.Restored

end Cryptix.CertiAkita.V7.PcsStep

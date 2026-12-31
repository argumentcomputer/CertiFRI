import CryptixProofs.CertiAkita.V7PcsPart
import CryptixProofs.CertiAkita.V7TailWordsProjection
import CryptixProofs.CertiAkita.V7TailSetWords

/-!
# The 24 final digest blocks on the actual opening frame

The commitment loop and tensor schedule here use the given table.
When sampling is live, the proof of work and all actual indices are
read from the same digest stream, even if previous extension draws
left a partially consumed word buffer.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Tail

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open PcsStep (Run Frame)
open DrawPins (Rows Shard)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

variable (f : Frame)

def last :=
  let ch := Physical.challenger (WireHash.transcriptPart f.H)
  let t := ch.observeAll f.state (f.values.toList.map .ext)
  let sched := TensorSchedule.sample ch t (maxWidth f.shape)
    (maxOpeningsPerHeight f.params.logBlowup f.shape)
  let proof := f.π.openingProof
  commitPhase ch f.params.commitPowBits proof.commitPhaseCommits
    proof.commitPowWitnesses f.arities.length sched.2

def height := logMaxHeight f.params.logBlowup f.shape

def tail (n : ℕ) := Words.result (WireHash.transcriptPart f.H) (last f).2.2 f.arities
  f.π.openingProof.finalPoly f.π.openingProof.queryPowWitness (height f) n

def blocks := Words.actualRow (WireHash.transcriptPart f.H) (last f).2.2 f.arities
  f.π.openingProof.finalPoly f.π.openingProof.queryPowWitness

theorem actual (pow : f.params.queryPowBits = 28) :
    f.draws.powOk = ((last f).2.1 && (tail f f.params.numQueries).1) ∧
    f.draws.indices = (tail f f.params.numQueries).2.toArray := by
  simp only [Frame.draws,transcriptFromTensorMulti,transcriptTailTensorMulti,pow]
  exact ⟨rfl,rfl⟩

theorem live_at (sys : System5) (vk : Digest64) (a : Sponge.Attempt)
    (H : WireHash.Table) (i : ℕ) (π : Shard)
    (live : ¬ Physical.Aborted (WireHash.transcriptPart H)) :
    (last (PcsStep.frame sys vk a H i π)).2.2.ok = true := by
  have reached : Physical.Reachable (WireHash.transcriptPart H)
      (last (PcsStep.frame sys vk a H i π)).2.2 := by
    unfold last
    refine Physical.Reachable.commits
      (Physical.Reachable.tensor (Physical.Reachable.observeAll ?_ _) _ _) _ _ _ _
    exact ((Physical.reachable_shared (WireHash.transcriptPart H) sys vk a).observe
      (observeNat i)).main π
  exact Bool.eq_true_of_not_eq_false (fun h => live ⟨_,reached,h⟩)

theorem sample (ok : f.Shape) (live : (last f).2.2.ok = true) :
    let x := projection (height f) (blocks f)
    tail f 187 = (x.1.val == 0,List.ofFn fun j => (x.2 j).val) :=
  Words.projected _ _ _ _ _ live (f.geometry ok).2.1

variable {f} {ok : f.Shape} (restore : f.Restored ok)
  (pow : f.params.queryPowBits = 28) (count : f.params.numQueries = 187)
  (live : (last f).2.2.ok = true)

include restore pow count live

theorem grind : (projection (height f) (blocks f)).1.val = 0 := by
  have h := restore.work
  rw [(actual f pow).1,count,sample f ok live] at h
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2

omit restore in
theorem observed (shape : f.Shape) (i : Fin f.params.numQueries) :
    f.index i = ((projection (height f) (blocks f)).2 (Fin.cast count i)).val := by
  have h := (actual f pow).2
  rw [count,sample f shape live] at h
  change f.draws.indices.getD i.val 0 = _
  rw [h,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (by
    simp only [List.size_toArray,List.length_ofFn]
    exact count ▸ i.isLt),Option.getD_some,List.getElem_toArray,List.getElem_ofFn]
  rfl

theorem query_iff (com : Rows) (θ : ℝ) :
    (f.actual ok).QueryMiss com θ ↔
      TailSet.miss (f.actual ok) com θ count.le (blocks f) :=
  TailSet.word_iff count.le (grind restore pow count live) (observed pow count live ok)

end Cryptix.CertiAkita.V7.Tail

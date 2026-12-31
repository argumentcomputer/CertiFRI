import CryptixProofs.CertiAkita.V7RowLocalFrame
import CryptixProofs.CertiAkita.V7PcsPart

/-!
# Changing the row table in a charged opening

Input authentication uses only the input roots. The first applicable
charge, including the authenticated row checks, remains unchanged if
the two tables agree on all roots of the given frame.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLocal

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open PcsRbr (TensorChal)
open DrawPins (Rows Header Shard)
open scoped Classical

variable {u : Run} {c d : Rows} {n : ℕ}

theorem input_fault (same : Agree c d (roots u n)) :
    u.InputFault c = u.InputFault d := by
  have eq : ∀ b, c ((u.msg 0).inputRoots b) = d ((u.msg 0).inputRoots b) :=
    fun b => same _ (first u b n)
  simp only [Run.InputFault,eq]

theorem fri_fault (same : Agree c d (roots u u.P.rounds)) :
    u.FriFault c = u.FriFault d := by
  apply propext
  constructor
  · rintro ⟨t,i,hi,h⟩
    rw [same _ (later _ hi)] at h
    exact ⟨t,i,hi,h⟩
  · rintro ⟨t,i,hi,h⟩
    rw [←same _ (later _ hi)] at h
    exact ⟨t,i,hi,h⟩

theorem tensor_miss (same : Agree c d (roots u n)) (θ : ℝ) :
    u.TensorMiss c θ = u.TensorMiss d θ := by
  rw [Run.TensorMiss,Run.TensorMiss,input same]

theorem fold_miss (same : Agree c d (roots u u.P.rounds)) (θ : ℝ) :
    u.FoldMiss c θ = u.FoldMiss d θ := by
  simp only [Run.FoldMiss,pending same]

theorem query_miss (same : Agree c d (roots u u.P.rounds)) (θ : ℝ) :
    u.QueryMiss c θ = u.QueryMiss d θ := by
  simp only [Run.QueryMiss,pending same,accepting same]

theorem cause (same : Agree c d (roots u u.P.rounds)) (θ : ℝ) :
    PcsPart.cause u c θ = PcsPart.cause u d θ := by
  simp only [PcsPart.cause,input_fault same,fri_fault same,tensor_miss same,fold_miss same]

theorem evidence (same : Agree c d (roots u u.P.rounds)) (θ : ℝ) (s : PcsPart.Site) :
    PcsPart.evidence u c θ s = PcsPart.evidence u d θ s := by
  cases s <;>
    simp only [PcsPart.evidence,input_fault same,fri_fault same,tensor_miss same,
      fold_miss same,query_miss same]

theorem located {f : Frame} (ok : f.Shape)
    (same : Agree c d (roots (f.actual ok) (f.actual ok).P.rounds)) (θ : ℝ) (s : PcsPart.Site) :
    PcsPart.located f c θ s = PcsPart.located f d θ s := by
  unfold PcsPart.located
  apply congrArg Exists
  funext shape
  have h : Agree c d (roots (f.actual shape) (f.actual shape).P.rounds) := same
  rw [bad_claims h,cause h,evidence h]

end Cryptix.CertiAkita.V7.RowLocal

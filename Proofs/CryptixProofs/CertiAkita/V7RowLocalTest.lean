import CryptixProofs.CertiAkita.V7RowLocalRead
import CryptixProofs.CertiAkita.V7TensorProjectionLocal
import CryptixProofs.CertiAkita.V7FoldLaw
import CryptixProofs.CertiAkita.V7TailSetWords

/-!
# Dependence of the three PCS tests on committed rows

These are equalities of functions on all replacement challenges.
The hypotheses mention only the digests already supplied by the
corresponding stage of this run.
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

variable {u : Run} {c d : Rows} {n : ℕ} {f : Frame}

theorem bad_claims (same : Agree c d (roots u n)) (θ : ℝ) :
    u.BadClaims c θ = u.BadClaims d θ := by
  rw [Run.BadClaims,Run.BadClaims,claims same]

theorem tensor_event (s : Schedule) (same : Agree c d (roots u 0)) :
    TensorLaw.event s u c = TensorLaw.event s u d := by
  funext r
  rw [TensorLaw.event,TensorLaw.event,bad_claims same,Run.TensorMiss,Run.TensorMiss]
  have eq : ({u with r} : Run).input c = ({u with r} : Run).input d :=
    input (u := {u with r}) (n := 0) same
  rw [eq]

theorem tensor (s : Schedule) (ok : f.Shape) (same : Agree c d (roots (f.actual ok) 0)) :
    TensorProjection.test s f ok c = TensorProjection.test s f ok d := by
  funext row
  rw [TensorProjection.test,TensorProjection.test,tensor_event s same]

theorem fold (s : Schedule) {i : ℕ} (same : Agree c d (roots u (i+1))) :
    FoldLaw.event s u c i = FoldLaw.event s u d i := by
  funext x
  rw [FoldLaw.event,FoldLaw.event,input same,word_at same (Nat.lt_succ_self i)]

theorem accepting (same : Agree c d (roots u u.P.rounds)) :
    u.accepting c = u.accepting d := by
  simp only [Run.accepting,input same,word same]

theorem pending (same : Agree c d (roots u u.P.rounds)) (θ : ℝ) (j : ℕ) :
    u.pending c θ j = u.pending d θ j := by
  rw [Run.pending,Run.pending,input same,word same]

theorem terminal (same : Agree c d (roots u u.P.rounds)) (θ : ℝ) (q : u.P.queries ≤ 187) :
    TailSet.miss u c θ q = TailSet.miss u d θ q := by
  funext row
  simp only [TailSet.miss,pending same,TailSet.hits,TailSet.paid,TailSet.hit,accepting same]

theorem terminal_view (ok : f.Shape) (q : f.params.numQueries ≤ 187)
    (same : Agree c d (roots (f.actual ok) (f.actual ok).P.rounds)) (θ : ℝ) :
    (Recovery.view f).test c θ = (Recovery.view f).test d θ := by
  rw [Recovery.test_eq f ok q,Recovery.test_eq f ok q]
  exact terminal same θ q

end Cryptix.CertiAkita.V7.RowLocal

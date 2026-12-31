import CryptixProofs.CertiAkita.V7RowLogOpening

/-!
# Authentication alternatives for the original opening faults

Each fault identifies one checked input slot or one checked folding
round, retaining its sampled row index and restored proof path.
The log is arbitrary. A complete collision-free log at just that
opening rules the fault out.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLog

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Merkle
open Cryptix.CertiFRI.Oracle OracleComp MerkleRO
open Cryptix.CertiBlake2b.P3Bridge
open PcsStep (Frame Run)
open WireHash (Table Label Reply merklePart)
open scoped Classical

variable {l : Log} {f : Frame} {ok : f.Shape}

/-- The commitment's own height may be lower than the global FRI
height. The additional shift inside the matrix gives the cumulative
arity shift used by the executable reduction. -/
theorem input_row (u : Run) (t : Fin u.P.queries) {j : ℕ} (hj : j ≤ u.P.rounds)
    (k : Fin (u.P.numClaims j)) (clear : ¬Collision l)
    (shown : let o := inputPath u t (u.P.slot j k).batch
      Opens (entries l) o.root o.dims o.idx o.rows) :
    let slot := u.P.slot j k
    com l ((u.msg 0).inputRoots slot.batch) (u.P.dims slot.batch) slot.matrix
      (u.idx t >>> u.P.cum j) = (u.pf.inputRows slot.batch t)[slot.matrix]? := by
  have hjn := u.P.cum_le_n j
  obtain ⟨d,hd,hdh,_⟩ := u.P.slot_dims j hj k
  have hdheight : d.logHeight = u.P.n - u.P.cum j := hdh
  have hmem : d ∈ (u.P.dims (u.P.slot j k).batch).toList :=
    List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hd)
  have lower := le_maxLogHeight hmem
  have upper := u.P.height_le (u.P.slot j k).batch
  dsimp only [inputPath] at shown
  have row := committedRow_of_opens (clean clear) shown hd
  rw [←Nat.shiftRight_add,show u.P.n - maxLogHeight (u.P.dims (u.P.slot j k).batch).toList +
    (maxLogHeight (u.P.dims (u.P.slot j k).batch).toList - d.logHeight) = u.P.cum j by omega] at row
  exact row

theorem fri_row (u : Run) (t : Fin u.P.queries) (i : ℕ) (clear : ¬Collision l)
    (shown : let o := friPath u t i
      Opens (entries l) o.root o.dims o.idx o.rows) :
    com l (u.msg (i+1)).commitRoot (u.P.commitDims i) 0 (u.idx t >>> u.P.cum (i+1)) =
      some (u.P.encRow (u.row i t)) := by
  dsimp only [friPath,Compiled.MultiParams.commitDims] at shown
  exact Compiled.committedRow_of_opens_single (clean clear) shown

def InputMiss (l : Log) (H : Table) (u : Run) :=
  ∃ (t : Fin u.P.queries) (j : ℕ) (_ : j ≤ u.P.rounds) (k : Fin (u.P.numClaims j)),
    Missing l H (inputPath u t (u.P.slot j k).batch).program

def FriMiss (l : Log) (H : Table) (u : Run) :=
  ∃ (t : Fin u.P.queries) (i : ℕ) (_ : i < u.P.rounds),
    Missing l H (friPath u t i).program

theorem input (restored : f.Restored ok) (fault : (f.actual ok).InputFault (com l)) :
    Collision l ∨ InputMiss l f.H (f.actual ok) := by
  by_cases clear : Collision l
  · exact .inl clear
  obtain ⟨t,j,hj,k,bad⟩ := fault
  refine .inr ⟨t,j,hj,k,?_⟩
  by_contra seen
  exact bad (input_row _ t hj k clear
    (Opening.shown _ _ (input_valid restored t _) seen))

theorem fri (restored : f.Restored ok) (fault : (f.actual ok).FriFault (com l)) :
    Collision l ∨ FriMiss l f.H (f.actual ok) := by
  by_cases clear : Collision l
  · exact .inl clear
  obtain ⟨t,i,hi,bad⟩ := fault
  refine .inr ⟨t,i,hi,?_⟩
  by_contra seen
  exact bad (fri_row _ t i clear
    (Opening.shown _ _ (fri_valid restored t hi) seen))

end Cryptix.CertiAkita.V7.RowLog

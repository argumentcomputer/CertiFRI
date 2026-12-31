import CryptixProofs.CertiAkita.V7RowLogFault

/-!
# Physical evidence for each possible row charge

For any specified finite set of recorded labels, the actual Merkle
answers give a well-formed log. The failure certificate either names
two distinct recorded addresses with a common reply, or an actual
query of one accepted, restored opening outside that finite set.
No probability bound or coverage assumption is used.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLog

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Merkle
open Cryptix.CertiFRI.Oracle OracleComp MerkleRO
open Cryptix.CertiBlake2b.P3Bridge
open PcsStep (Frame Run)
open WireHash (Table Label Reply merklePart)
open scoped Classical

open OracleReplay (trace)

def snapshot (S : Finset Query) (T : Tree) : Log := S.toList.map fun q => (q,T q)

theorem present {S : Finset Query} {T : Tree} {q : Query} {d : Digest64} :
    (q,d) ∈ snapshot S T ↔ q ∈ S ∧ T q = d := by
  simp [snapshot]

theorem coherent (S : Finset Query) (T : Tree) : Coherent (snapshot S T) T :=
  fun _ _ h => (present.mp h).2

theorem distinct (S : Finset Query) (T : Tree) : Distinct (snapshot S T) := by
  rw [Distinct,snapshot,List.map_map]
  change (S.toList.map id).Nodup
  rw [List.map_id]
  exact Finset.nodup_toList _

def Clash (S : Finset Query) (H : Table) :=
  ∃ q ∈ S, ∃ r ∈ S, key q ≠ key r ∧ H (key q) = H (key r)

theorem clash_iff (S : Finset Query) (H : Table) :
    Collision (snapshot S (merklePart H)) ↔ Clash S H := by
  constructor
  · intro bad
    obtain ⟨q,r,d,hq,hr,ne,eq⟩ := physical_collision (H := H) (coherent S _) bad
    exact ⟨q,(present.mp hq).1,r,(present.mp hr).1,ne,eq⟩
  · rintro ⟨q,hq,r,hr,ne,eq⟩
    refine ⟨q,r,merklePart H q,present.mpr ⟨hq,rfl⟩,present.mpr ⟨hr,?_⟩,
      fun same => ne (congrArg key same)⟩
    exact congrArg toP3Digest eq.symm

def Outside (S : Finset Query) (H : Table) (o : Opening) :=
  o.Valid H ∧ Support.Rows.Plain o.rows.toList ∧
    (wire o.program).QueryBound 97 ∧
    ∃ q, q ∉ S ∧ (key q,H (key q)) ∈ trace H (wire o.program)

theorem outside {S : Finset Query} {H : Table} {o : Opening}
    (valid : o.Valid H) (plain : Support.Rows.Plain o.rows.toList)
    (limit : o.cost ≤ 97) (miss : Missing (snapshot S (merklePart H)) H o.program) :
    Outside S H o := by
  obtain ⟨q,hit,no⟩ := absent H o.program (distinct S _) miss
  exact ⟨valid,plain,o.budget.mono limit,q,fun h => no (present.mpr ⟨h,rfl⟩),hit⟩

def InputOutside (S : Finset Query) (H : Table) (u : Run) :=
  ∃ (t : Fin u.P.queries) (j : ℕ) (_ : j ≤ u.P.rounds) (k : Fin (u.P.numClaims j)),
    Outside S H (inputPath u t (u.P.slot j k).batch)

def FriOutside (S : Finset Query) (H : Table) (u : Run) :=
  ∃ (t : Fin u.P.queries) (i : ℕ) (_ : i < u.P.rounds), Outside S H (friPath u t i)

variable {S : Finset Query} {f : Frame} {ok : f.Shape}

theorem input_physical (restored : f.Restored ok)
    (fault : (f.actual ok).InputFault (com (snapshot S (merklePart f.H)))) :
    Clash S f.H ∨ InputOutside S f.H (f.actual ok) := by
  rcases input restored fault with bad|⟨t,j,hj,k,missing⟩
  · exact .inl ((clash_iff ..).mp bad)
  have ht : (f.actual ok).P.n ≤ 32 := (f.geometry ok).2.1
  refine .inr ⟨t,j,hj,k,outside (input_valid restored t _) (input_plain (f := f) (ok := ok) t _) ?_ missing⟩
  exact (input_cost (f.actual ok) t ((f.actual ok).P.slot j k).batch).trans (by omega)

theorem fri_physical (restored : f.Restored ok)
    (fault : (f.actual ok).FriFault (com (snapshot S (merklePart f.H)))) :
    Clash S f.H ∨ FriOutside S f.H (f.actual ok) := by
  rcases fri restored fault with bad|⟨t,i,hi,missing⟩
  · exact .inl ((clash_iff ..).mp bad)
  have ht : (f.actual ok).P.n ≤ 32 := (f.geometry ok).2.1
  refine .inr ⟨t,i,hi,outside (fri_valid restored t hi) (fri_plain (f := f) (ok := ok) t i) ?_ missing⟩
  exact (fri_cost (f.actual ok) t i).trans (by omega)

end Cryptix.CertiAkita.V7.RowLog

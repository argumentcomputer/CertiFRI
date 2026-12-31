import CryptixProofs.CertiAkita.V7RowLog

/-!
# Physical calls of a hash-only opening check

The trace retains repetitions in execution order. A hit on every
recorded lookup supplies an unchanged-log outcome of the original
dependent verifier. Each trace entry also denotes an actual initialized
BLAKE2b address and its complete 512-bit reply.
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

variable {α : Type}

def answer (T : Tree) : ∀ q, Answer q
  | .chal _ m => Empty.elim m
  | .other q => T q

def calls : Program α → OracleComp (fun _ : Query => Digest64) α
  | .pure a => .pure a
  | .queryBind (.chal _ m) _ => Empty.elim m
  | .queryBind (.other q) k => .queryBind q fun d => calls (k d)

def wire : Program α → OracleComp (fun _ : Label => Reply) α
  | .pure a => .pure a
  | .queryBind (.chal _ m) _ => Empty.elim m
  | .queryBind (.other q) k => .queryBind (key q) fun d => wire (k (toP3Digest d))

def history (T : Tree) (p : Program α) := trace T (calls p)

def encode (e : Query × Digest64) : Label × Reply := (key e.1,ofP3Digest e.2)

def Missing (l : Log) (H : Table) (p : Program α) :=
  ∃ q, (q,merklePart H q) ∈ history (merklePart H) p ∧ lookup l q ≠ some (merklePart H q)

variable (T : Tree) (H : Table) (p : Program α)

theorem calls_result : (calls p).run T = p.run (answer T) := by
  induction p with
  | pure a => rfl
  | queryBind x k ih =>
    cases x with
    | chal _ m => exact Empty.elim m
    | other q => exact ih (T q)

theorem wire_result : (wire p).run H = p.run (answer (merklePart H)) := by
  induction p with
  | pure a => rfl
  | queryBind x k ih =>
    cases x with
    | chal _ m => exact Empty.elim m
    | other q => exact ih (merklePart H q)

theorem wire_trace :
    trace H (wire p) = (history (merklePart H) p).map encode := by
  induction p with
  | pure a => rfl
  | queryBind x k ih =>
    cases x with
    | chal _ m => exact Empty.elim m
    | other q =>
      rw [wire,trace,history,calls,trace,List.map_cons]
      refine congrArg₂ List.cons ?_ (ih (merklePart H q))
      simp only [encode,merklePart,key,ofP3Digest_toP3Digest]

theorem history_coherent : Coherent (history T p) T := by
  intro q d h
  unfold history at h
  generalize calls p = c at h
  induction c with
  | pure => contradiction
  | queryBind x k ih =>
    rw [trace,List.mem_cons] at h
    rcases h with e|h
    · cases e
      rfl
    · exact ih _ h

theorem wire_bound {n : ℕ} (h : p.QueryBound n) : (wire p).QueryBound n := by
  induction p generalizing n with
  | pure a => trivial
  | queryBind x k ih =>
    cases x with
    | chal _ m => exact Empty.elim m
    | other q =>
      cases n with
      | zero => exact False.elim h
      | succ n => exact fun d => ih (toP3Digest d) (h _)

theorem history_bound {n : ℕ} (h : p.QueryBound n) :
    (history (merklePart H) p).length ≤ n := by
  have paid := OracleReplay.trace_length_le H _ (wire_bound p h)
  rwa [wire_trace,List.length_map] at paid

theorem physical_call (q : Query) (inLog : (q,merklePart H q) ∈ history (merklePart H) p) :
    (key q,H (key q)) ∈ trace H (wire p) := by
  rw [wire_trace]
  refine List.mem_map.mpr ⟨_,inLog,?_⟩
  rw [encode,← evaluation,ofP3Digest_toP3Digest]

theorem recorded {l : Log} (seen : ¬Missing l H p) :
    Outcome p (entries l) (p.run (answer (merklePart H))) (entries l) := by
  induction p with
  | pure a => exact ⟨rfl,rfl⟩
  | queryBind x k ih =>
    cases x with
    | chal _ m => exact Empty.elim m
    | other q =>
      have found : (entries l).dlookup (.other q) = some (merklePart H q) := by
        by_contra fail
        exact seen ⟨q,List.mem_cons_self ..,fail⟩
      rw [outcome_queryBind_of_lookup found]
      apply ih (merklePart H q)
      rintro ⟨z,h,fail⟩
      exact seen ⟨z,List.mem_cons_of_mem _ h,fail⟩

theorem absent {l : Log} (unique : Distinct l) (bad : Missing l H p) :
    ∃ q, (key q,H (key q)) ∈ trace H (wire p) ∧ (q,merklePart H q) ∉ l := by
  obtain ⟨q,read,miss⟩ := bad
  exact ⟨q,physical_call H p q read,fun h => miss (lookup_of_mem unique h)⟩

end Cryptix.CertiAkita.V7.RowLog

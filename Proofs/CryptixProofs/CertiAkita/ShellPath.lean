import Cryptix.CertiAkita.ShellPath
import CryptixProofs.CertiAkita.ShellMessageMatrix

/-!
# A scalar program for a path of folded comparisons

One parent request and one query per block at each level suffice.
The replay reads all levels even if an implementation can reject
earlier. The complete trace witnesses a failure at any level where
the input tables differ and their folded results agree.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellPath

open ShellMessageMatrix
open ShellMessageRow (window window_trace window_cost window_run)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open OracleReplay (trace)

variable {M : Type} (p : Plan) (codec : ShellMessage.Codec p M) (tables : Family p codec)
  (edge : Edge p codec tables) (H : ShellLink.Oracle p M)

def read (m : M) : ShellLink.Program p M (Digests p codec tables m) :=
  .queryBind (.inl m,0) fun d =>
    (window (tables m).count (ShellMessageMatrix.address p codec tables m d)).bind fun ds => .pure (Vector.ofFn ds)

attribute [local irreducible] window Bytes.equal Batch.compare

theorem read_run (m : M) : (read p codec tables m).run H = draws p codec tables m H := by
  rw [read,OracleComp.run_queryBind,OracleComp.run_bind,window_run]
  rfl

theorem read_trace (m : M) :
    trace H (read p codec tables m) = trace H (program p codec tables m) := by
  rw [read,trace,OracleReplay.trace_bind,window_trace,trace,List.append_nil,history]

theorem read_cost (m : M) : (read p codec tables m).QueryBound ((tables m).count+1) := by
  rw [read]
  intro d
  exact OracleComp.QueryBound.bind (m := 0) (window_cost _ _) (fun _ => OracleComp.queryBound_pure ..)

def steps : M → List M → ShellLink.Program p M Bool
  | m, [] => (read p codec tables m).bind fun ds => .pure (Bytes.equal (tables m) ds)
  | m, z :: zs => (read p codec tables m).bind fun ds =>
    (steps z zs).bind fun pass => .pure (edge m ds z && pass)

def queries (ms : List M) := (ms.map fun m => (tables m).count + 1).sum

theorem steps_cost (m : M) (ms : List M) :
    (steps p codec tables edge m ms).QueryBound (queries p codec tables (m :: ms)) := by
  induction ms generalizing m with
  | nil =>
    rw [steps,queries,List.map_cons,List.sum_cons]
    exact OracleComp.QueryBound.bind (read_cost p codec tables m) (fun _ => OracleComp.queryBound_pure ..)
  | cons z zs ih =>
    rw [steps,queries,List.map_cons,List.sum_cons]
    exact OracleComp.QueryBound.bind (read_cost p codec tables m) (fun _ =>
      OracleComp.QueryBound.bind (m := 0) (ih z) fun _ => OracleComp.queryBound_pure ..)

theorem steps_run (m : M) (ms : List M) :
    (steps p codec tables edge m ms).run H = loop p codec tables edge H m ms := by
  induction ms generalizing m with
  | nil => rw [steps,OracleComp.run_bind,read_run,OracleComp.run_pure,loop]
  | cons z zs ih =>
    rw [steps,OracleComp.run_bind,read_run,OracleComp.run_bind,ih,OracleComp.run_pure,loop]

theorem steps_trace (m : M) (ms : List M) :
    trace H (steps p codec tables edge m ms) =
      (m :: ms).flatMap fun z => trace H (program p codec tables z) := by
  induction ms generalizing m with
  | nil =>
    rw [steps,OracleReplay.trace_bind,read_trace,trace,List.flatMap_cons,List.flatMap_nil]
  | cons z zs ih =>
    rw [steps,OracleReplay.trace_bind,read_trace,OracleReplay.trace_bind,trace,
      List.append_nil,ih]
    rfl

theorem steps_length (m : M) (ms : List M) :
    (trace H (steps p codec tables edge m ms)).length = queries p codec tables (m :: ms) := by
  rw [steps_trace,queries]
  have exactLength (zs : List M) :
      (zs.flatMap fun z => trace H (program p codec tables z)).length =
        (zs.map fun z => (tables z).count + 1).sum := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons,history,
        List.length_cons,List.length_ofFn]
  exact exactLength _

theorem failure_site (back : Reflects p codec tables edge)
    (m : M) (ms : List M) (ok : loop p codec tables edge H m ms = true)
    (bad : ¬ Same p codec tables m) :
    ∃ z ∈ m :: ms, evaluate p codec tables z H = true := by
  have here (x : M) (ne : ¬ Same p codec tables x)
      (e : Bytes.equal (tables x) (draws p codec tables x H) = true) :
      evaluate p codec tables x H = true := by
    unfold evaluate
    rw [Batch.compare_iff]
    unfold Bytes.equal at e
    exact ⟨ne,beq_iff_eq.mp e⟩
  induction ms generalizing m with
  | nil => exact ⟨m,List.mem_cons_self,here m bad ok⟩
  | cons z zs ih =>
    rw [loop,Bool.and_eq_true] at ok
    by_cases next : Same p codec tables z
    · exact ⟨m,List.mem_cons_self,here m bad (back m _ z ok.1 next)⟩
    · obtain ⟨x,mem,h⟩ := ih z ok.2 next
      exact ⟨x,List.mem_cons_of_mem _ mem,h⟩

theorem witnessed (back : Reflects p codec tables edge) (m : M) (ms : List M)
    (ok : (steps p codec tables edge m ms).run H = true) (bad : ¬ Same p codec tables m) :
    ShellLink.hit p codec.level (test p codec tables) H (steps p codec tables edge m ms) := by
  rw [steps_run] at ok
  obtain ⟨z,mem,yes⟩ := failure_site p codec tables edge H back m ms ok bad
  obtain ⟨parent,j,child⟩ := touched p codec tables z H yes
  have grow (x : ShellLink.Scalar p M) (seen : ShellLink.seen p H (program p codec tables z) x) :
      ShellLink.seen p H (steps p codec tables edge m ms) x := by
    obtain ⟨d,asked⟩ := seen
    exact ⟨d,by rw [steps_trace]; exact List.mem_flatMap.mpr ⟨z,mem,asked⟩⟩
  exact ⟨z,⟨grow _ parent,j,grow _ child⟩,yes⟩

end Cryptix.CertiAkita.Shallow.ShellPath

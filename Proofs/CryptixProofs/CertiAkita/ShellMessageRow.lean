import Cryptix.CertiAkita.ShellMessageRow
import CryptixProofs.CertiAkita.ShellMessageRowWindow
import CryptixProofs.CertiAkita.ShellRowNative
import CryptixProofs.CertiAkita.ShellLinkTrace

/-!
# Joint scalar replay of a message-bound row comparison

One parent request obtains the link. A finite window of child requests
then supplies all challenges used for both packed tables. The replay
reads the full window even if a Boolean implementation could reject
equal inputs earlier. Its Boolean result agrees on every oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellMessageRow

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open OracleReplay (trace)

variable {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : Rows p codec) (m : M)

def test : Stream → Prop :=
  (ShellRow.test (p.levels.get (codec.level m)) (rows m).fits (rows m).x (rows m).y).holds

theorem test_rate : FractionLE (test p codec rows m) (1/(2:ℝ)^265) :=
  Test.rate _

def program : ShellLink.Program p M Bool :=
  .queryBind (.inl m,0) fun link =>
    (window (rows m).n (lane p codec rows m link)).bind fun ds =>
      .pure ((rows m).compare ds)

attribute [local irreducible] window Row.compare ShellMessage.concrete ShellRow.collision

theorem cost : (program p codec rows m).QueryBound ((rows m).n + 1) := by
  rw [program]
  intro link
  exact OracleComp.QueryBound.bind (m := 0) (window_cost _ _) (fun _ => OracleComp.queryBound_pure ..)

variable (H : ShellLink.Oracle p M)

theorem run_eq : (program p codec rows m).run H = evaluate p codec rows m H := by
  rw [program,OracleComp.run_queryBind,OracleComp.run_bind,window_run]
  rfl

theorem run_iff : (program p codec rows m).run H = true ↔
    test p codec rows m (fun j => H (.inr (ShellLink.link p codec.level H m),j)) := by
  rw [run_eq,evaluate]
  dsimp only
  rw [Row.compare_iff]
  exact (ShellRow.holds_iff (p.levels.get (codec.level m)) (rows m).fits (rows m).x
    (rows m).y (fun j => H (.inr (ShellLink.link p codec.level H m),j))).symm

theorem run_native :
    (program p codec rows m).run (ShellMessage.concrete p codec) = native p codec rows m :=
  run_eq ..

theorem run_collision :
    (program p codec rows m).run (ShellMessage.concrete p codec) =
      ShellRow.collision p (codec.level m) (ShellMessage.link p codec m)
        (rows m).fits (rows m).x (rows m).y :=
  (run_native ..).trans (native_eq ..)

def childKey (j : Fin (rows m).n) : ShellLink.Scalar p M :=
  (.inr (ShellLink.link p codec.level H m),Fin.castLE (rows m).fits j)

theorem trace_eq :
    trace H (program p codec rows m) =
      ((.inl m,0),H (.inl m,0)) ::
        List.ofFn (fun j => (childKey p codec rows m H j,H (childKey p codec rows m H j))) := by
  rw [program,trace,OracleReplay.trace_bind,window_trace,trace,List.append_nil]
  rfl

theorem trace_length : (trace H (program p codec rows m)).length = (rows m).n + 1 := by
  rw [trace_eq,List.length_cons,List.length_ofFn]

theorem seen_parent : ShellLink.seen p H (program p codec rows m) (.inl m,0) := by
  exact ⟨_,by rw [trace_eq];exact List.mem_cons_self⟩

theorem seen_child (j : Fin (rows m).n) :
    ShellLink.seen p H (program p codec rows m) (childKey p codec rows m H j) := by
  refine ⟨H (childKey p codec rows m H j),?_⟩
  rw [trace_eq]
  exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

theorem positive (ok : (program p codec rows m).run H = true) : 0 < (rows m).n := by
  rw [run_eq,evaluate] at ok
  exact (rows m).positive ok

theorem witnessed (ok : (program p codec rows m).run H = true) :
    ShellLink.hit p codec.level (test p codec rows) H (program p codec rows m) := by
  let first : Fin (rows m).n := ⟨0,positive p codec rows m H ok⟩
  exact ⟨m,⟨seen_parent ..,Fin.castLE (rows m).fits first,seen_child p codec rows m H first⟩,
    (run_iff p codec rows m H).mp ok⟩

end Cryptix.CertiAkita.Shallow.ShellMessageRow

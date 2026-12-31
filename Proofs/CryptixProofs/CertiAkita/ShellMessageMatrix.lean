import CryptixProofs.CertiAkita.ShellMessageSlice
import CryptixProofs.CertiAkita.ShellMessageRowWindow
import CryptixProofs.CertiAkita.ShellLinkBound

/-!
# QROM bound for a whole-table fold at a hashed message

The output can select the preceding message, statement, level and
tables. The tables and their geometry must be determined by the
complete message before the draw. The trace estimate also applies to
larger verifiers if an event exposes the corresponding parent call
and a lane of the linked child.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellMessageMatrix

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open OracleReplay (trace)
open ShellMessageRow (window window_run window_cost window_trace)

variable {M W α : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (tables : Family p codec) (m : M)

def program : ShellLink.Program p M Bool :=
  .queryBind (.inl m,0) fun d =>
    (window (tables m).count (address p codec tables m d)).bind fun ds =>
      .pure ((tables m).compare (Vector.ofFn ds))

theorem calls : (program p codec tables m).QueryBound ((tables m).count + 1) := by
  rw [program]
  intro d
  exact OracleComp.QueryBound.bind (m := 0) (window_cost _ _) (fun _ => OracleComp.queryBound_pure ..)

variable (H : ShellLink.Oracle p M)

attribute [local irreducible] window Batch.compare ShellMessage.concrete

theorem run_eq : (program p codec tables m).run H = evaluate p codec tables m H := by
  rw [program,OracleComp.run_queryBind,OracleComp.run_bind,window_run]
  rfl

theorem concrete :
    (program p codec tables m).run (ShellMessage.concrete p codec) = native p codec tables m :=
  run_eq ..

theorem history :
    trace H (program p codec tables m) = ((.inl m,0),H (.inl m,0)) ::
      List.ofFn (fun j =>
        let x := address p codec tables m (H (.inl m,0)) j
        (x,H x)) := by
  rw [program,trace,OracleReplay.trace_bind,window_trace,trace,List.append_nil]

theorem touched (ok : evaluate p codec tables m H = true) :
    ShellLink.touched p codec.level H (program p codec tables m) m := by
  let i : Fin (tables m).count := ⟨0,(tables m).live _ ok⟩
  let x := address p codec tables m (H (.inl m,0)) i
  refine ⟨⟨_,by rw [history];exact List.mem_cons_self⟩,
    Fin.castLE (tables m).fits i,H x,?_⟩
  rw [history]
  exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

def test (z : M) := (tables z).mark

theorem test_eq : test p codec tables m
    (fun j => H (.inr (ShellLink.link p codec.level H m),j)) ↔
    evaluate p codec tables m H = true := Iff.rfl

def discrepancy (verify : W → ShellLink.Program p M α) (w : W) (G : ShellLink.Oracle p M) :=
  ∃ z, ShellLink.touched p codec.level G (verify w) z ∧ evaluate p codec tables z G = true

variable [Fintype M] [DecidableEq M] [Fintype W]
  (A : Qrom.Prover (ShellLink.Scalar p M) Digest64 W) (Q Nv : ℕ)

theorem joint (verify : W → ShellLink.Program p M α)
    (budget : ∀ w, (verify w).QueryBound Nv) (range : Q+Nv+1 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (fun w G =>
      ShellLink.repeated p codec.level G (verify w) ∨ discrepancy p codec tables verify w G) ≤
        17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 :=
  ShellLink.covered p codec.level (test p codec tables) verify A Q Nv _
    (fun _ _ h => h) (fun z => (tables z).rate) budget range

def packet (choose : W → Option M) (w : W) : ShellLink.Program p M Bool :=
  match choose w with
  | none => .pure false
  | some z => program p codec tables z

omit [Fintype M] [DecidableEq M] [Fintype W] in
theorem packet_concrete (choose : W → Option M) (w : W) :
    (packet p codec tables choose w).run (ShellMessage.concrete p codec) =
      (choose w).any (native p codec tables) := by
  rw [packet]
  cases choose w with
  | none => rfl
  | some z => exact concrete ..

theorem bound (choose : W → Option M)
    (budget : ∀ w z, choose w = some z → (tables z).count + 1 ≤ Nv)
    (range : Q+Nv+1 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q
      (fun w G => (packet p codec tables choose w).run G = true) ≤
        17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 := by
  refine ShellLink.covered p codec.level (test p codec tables)
    (packet p codec tables choose) A Q Nv _ ?_ (fun z => (tables z).rate) ?_ range
  · intro w G ok
    cases c : choose w with
    | none => simp only [packet,c,OracleComp.run_pure,Bool.false_eq_true] at ok
    | some z =>
      rw [packet,c,run_eq] at ok
      right
      rw [packet,c]
      exact ⟨z,touched p codec tables z G ok,ok⟩
  · intro w
    cases c : choose w with
    | none => rw [packet,c]; exact OracleComp.queryBound_pure ..
    | some z =>
      rw [packet,c]
      exact (calls p codec tables z).mono (budget w z c)

end Cryptix.CertiAkita.Shallow.ShellMessageMatrix

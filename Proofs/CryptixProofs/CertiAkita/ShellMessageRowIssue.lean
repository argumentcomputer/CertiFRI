import CryptixProofs.CertiAkita.ShellMessageRow

/-!
# Exact incidence of the selected message and its child

The output packet chooses the full parent label. The trace contains
only that parent, so the repeated-parent event is impossible in this
replay. A successful row comparison needs at least one child lane.
At width zero the verifier still reads the parent and returns false.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellMessageRow

open Cryptix.CertiFRI.Oracle

variable {M W : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : Rows p codec) (m : M) (H : ShellLink.Oracle p M)

attribute [local irreducible] program ShellMessage.concrete

theorem only_parent {v : M} {k : Fin (2^64)}
    (read : ShellLink.seen p H (program p codec rows m) (.inl v,k)) :
    v = m ∧ k = 0 := by
  obtain ⟨d,h⟩ := read
  rw [trace_eq,List.mem_cons] at h
  rcases h with e | inside
  · exact ⟨Sum.inl.inj (Prod.mk.inj (Prod.mk.inj e).1).1,(Prod.mk.inj (Prod.mk.inj e).1).2⟩
  · obtain ⟨j,eq⟩ := List.mem_ofFn.mp inside
    cases (Prod.mk.inj (Prod.mk.inj eq).1).1

theorem no_repetition :
    ¬ShellLink.repeated p codec.level H (program p codec rows m) := by
  rintro ⟨a,b,ne,x,y,_⟩
  exact ne ((only_parent p codec rows m H x).1.trans (only_parent p codec rows m H y).1.symm)

theorem hit_iff :
    ShellLink.hit p codec.level (test p codec rows) H (program p codec rows m) ↔
      (program p codec rows m).run H = true := by
  refine ⟨?_,witnessed p codec rows m H⟩
  rintro ⟨v,⟨parent,_⟩,yes⟩
  have eq := (only_parent p codec rows m H parent).1
  subst v
  exact (run_iff ..).mpr yes

theorem zero_reject (empty : (rows m).n = 0) :
    (program p codec rows m).run H = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := positive p codec rows m H ok
  omega

variable (choose : W → M)

def replay (w : W) := program p codec rows (choose w)

def event (w : W) (H : ShellLink.Oracle p M) := evaluate p codec rows (choose w) H = true

theorem issue_iff (w : W) :
    ShellLink.issue p codec.level (test p codec rows) (replay p codec rows choose) w H ↔
      event p codec rows choose w H := by
  rw [ShellLink.issue,replay,or_iff_right (no_repetition p codec rows (choose w) H),hit_iff,run_eq]
  rfl

theorem executable (w : W) :
    (replay p codec rows choose w).run (ShellMessage.concrete p codec) =
      verify p codec rows choose w := run_native ..

theorem event_native (w : W) :
    event p codec rows choose w (ShellMessage.concrete p codec) ↔
      verify p codec rows choose w = true := Iff.rfl

theorem budget {Nv : ℕ} (room : ∀ w, (rows (choose w)).n + 1 ≤ Nv) (w : W) :
    (replay p codec rows choose w).QueryBound Nv :=
  OracleComp.QueryBound.mono (cost p codec rows (choose w)) (room w)

end Cryptix.CertiAkita.Shallow.ShellMessageRow

import CryptixProofs.CertiAkita.LinkBookReplay

/-!
# Functional receipt of a linked Akita opening

The selected profile, canonical wire, session-bound history, sparse
draws, per-level computations and terminal check all concern the same
frame. The link transcript is a parameter of this theorem. Its separate
replay must establish the derivation of the point and session. This
receipt makes no extraction or computational soundness assumption.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCheck

open WideAir (Frame)
open LinkWire (Transcript)

attribute [local irreducible] replayAt? Book.resolveAll? BookTerminal.challenges?
  BookTerminal.checked? Book.close Fp128.setup?

theorem checkpoint_iff (f : Frame) (t : Transcript) (c : Book.Checked) :
    checkpoint? f t = some c ↔
      replayAt? f t.point t.session = some c.transcript ∧
      Book.resolveAll? c.transcript.profile c.transcript.equations = some c.pending ∧
      BookTerminal.challenges? c.transcript.profile c.transcript.terminal = some c.terminal ∧
      BookTerminal.checked? c.transcript.terminal c.terminal = some c.recovered := by
  cases c
  simp only [checkpoint?,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Book.Checked.mk.injEq]
  constructor
  · rintro ⟨_,a,_,b,_,d,_,e,rfl,rfl,rfl,rfl⟩
    exact ⟨a,b,d,e⟩
  · rintro ⟨a,b,d,e⟩
    exact ⟨_,a,_,b,_,d,_,e,rfl,rfl,rfl,rfl⟩

theorem verifyAt_iff (f : Frame) (t : Transcript) (c : Book.Checked) :
    verifyAt? f t = some c ↔ checkpoint? f t = some c ∧ Book.close c = true :=
  Option.filter_eq_some_iff

structure Verified (f : Frame) (t : Transcript) (c : Book.Checked) : Prop where
  replay : Full f t.point t.session c.transcript
  paired : c.pending.map Book.Residual.equation = c.transcript.equations
  sparse : ∀ r ∈ c.pending, Book.Sampled c.transcript.profile r
  terminalDraw : BookTerminal.Draw c.transcript.terminal c.terminal
  terminal : BookTerminal.Receipt c.transcript.terminal c.terminal c.recovered
  matrix : ∃ setup prefixKey,
    Book.Closed c.transcript.profile c.transcript.equations setup prefixKey

variable {f : Frame} {t : Transcript} {c : Book.Checked}

theorem verified (ok : verifyAt? f t = some c) : Verified f t c := by
  obtain ⟨checkpoint,final⟩ := (verifyAt_iff ..).mp ok
  obtain ⟨run,sparse,draw,term⟩ := (checkpoint_iff ..).mp checkpoint
  obtain ⟨paired,all⟩ := Book.resolved sparse
  exact ⟨full run,paired,all,BookTerminal.draw_receipt draw,
    BookTerminal.checked_receipt term,Book.close_sound final⟩

theorem Verified.width (h : Verified f t c) :
    t.point.size = f.nv ∧ f.nv = c.transcript.profile.nv ∧ f.group.size = 16 := by
  obtain ⟨_,_,start,_⟩ := h.replay.start
  exact ⟨start.width,h.replay.wire.profile,start.count⟩

/-- The terminal matrix uses the very prefix used in each compression
check. Every pending equation has been closed on its own decoded rows. -/
theorem Verified.shared (h : Verified f t c) :
    ∃ setup key, Book.Closed c.transcript.profile c.transcript.equations setup key ∧
      BookMatrix.IsProduct key ⟨c.transcript.terminal.data.z,h.terminal.zSize⟩
        c.recovered.matrix ∧
      ∀ r ∈ c.pending, ∃ plan w,
        BookScan.Evaluated c.transcript.profile setup key r.equation plan r.challenges w := by
  obtain ⟨setup,key,closed⟩ := h.matrix
  obtain ⟨s,source,product,_⟩ := h.terminal.action
  obtain rfl := Option.some.inj (source.symm.trans closed.prefixSource)
  refine ⟨setup,_,closed,product,?_⟩
  intro r hr
  have seen : r.equation ∈ c.transcript.equations :=
    h.paired ▸ List.mem_map_of_mem (f := Book.Residual.equation) hr
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp seen
  obtain ⟨_,plan,cs,w,eval⟩ := closed.evaluations (r.equation,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  have same : cs = r.challenges :=
    Option.some.inj (eval.inputs.tape.symm.trans (h.sparse r hr).1)
  subst cs
  exact ⟨plan,w,eval⟩

end Cryptix.CertiAkita.LinkCheck

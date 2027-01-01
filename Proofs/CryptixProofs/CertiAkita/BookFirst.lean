import Cryptix.CertiAkita.BookLevel
import CryptixProofs.CertiAkita.BookSumStage1

/-!
# The first-stage replay of an actual nonterminal book level

Recovery uses the cursor at the beginning of this level. The same
tau0, product passes, final image and physical data are used by the
algebraic relation and by the executable transcript.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)


def FirstTrace (p : Profile) (i : ℕ) (c : Cursor) (s : First) : Prop :=
  ∃ fmt level,
    (formats p)[i]? = some fmt ∧
    (BookSum.levels p.nv)[i]? = some level ∧
    setupLevel? fmt level.rounds c = some (s.prepared,s.digest) ∧
    ∃ t u,
      tree? level s.prepared.remaining = some (s.tree,t) ∧
      BookSum.Stage1 p.nv i s.prepared.tau0 s.tree.products s.tree.leaf
        s.tree.image s.tree.direct s.endpoint ∧
      binary? fmt t = some (s.binary,u) ∧
      scalar? 1 u = some (s.mix,s.remaining)

variable {p : Profile} {i : ℕ} {c : Cursor} {s : First}

theorem first_trace (h : first? p i c = some s) : FirstTrace p i c s := by
  obtain ⟨fmt,fmtRead,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨level,levelRead,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨prepared,digest⟩,setupRead,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tree,t⟩,treeRead,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨endpoint,check,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨binary,u⟩,binaryRead,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨mix,remaining⟩,mixRead,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  exact ⟨fmt,level,fmtRead,levelRead,setupRead,t,u,treeRead,BookSum.stage1_iff.mp check,
    binaryRead,mixRead⟩

theorem FirstTrace.stage1 (h : FirstTrace p i c s) :
    BookSum.Stage1 p.nv i s.prepared.tau0 s.tree.products s.tree.leaf
      s.tree.image s.tree.direct s.endpoint := by
  obtain ⟨_,_,_,_,_,_,_,_,stage,_,_⟩ := h
  exact stage

theorem first_stage1 (h : first? p i c = some s) :
    BookSum.Stage1 p.nv i s.prepared.tau0 s.tree.products s.tree.leaf
      s.tree.image s.tree.direct s.endpoint :=
  (first_trace h).stage1

theorem first_shape {level : BookSum.Level} (h : first? p i c = some s)
    (selected : (BookSum.levels p.nv)[i]? = some level) :
    s.prepared.tau0.size = level.rounds ∧ s.tree.leaf.bodies.size = level.rounds ∧
    s.endpoint.point.size = level.rounds ∧ s.endpoint.point = s.tree.leaf.challenges ∧
    s.endpoint.image = s.tree.image ∧ s.endpoint.physical.isSome = level.cap.isSome :=
  (first_stage1 h).shape selected

end Cryptix.CertiAkita.Book

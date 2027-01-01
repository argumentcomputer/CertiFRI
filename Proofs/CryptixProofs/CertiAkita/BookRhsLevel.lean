import CryptixProofs.CertiAkita.BookFirst
import CryptixProofs.CertiAkita.BookRhsReplay

/-!
# Composition of the two replayed stages at one direct level

Both checks refer to the very same prepared first stage, including its
image, norm contribution, batching challenge and outgoing cursor.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)

variable {p : Profile} {i : Nat} {input : Claim} {c out : Cursor} {e : Equation}

theorem level_iff :
    level? p i input c = some (e,out) ↔
      e.index = i ∧ e.input = input ∧
      first? p i (if i = 0 then c else bind c input) = some e.stage ∧
      SecondChecked p e out := by
  constructor
  · intro h
    obtain ⟨s,first,second⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨index,claim,stage,facts⟩ := second_iff.mp second
    exact ⟨index,claim,stage.symm ▸ first,facts⟩
  · rintro ⟨index,claim,first,facts⟩
    exact Option.bind_eq_some_iff.mpr ⟨e.stage,first,second_iff.mpr ⟨index,claim,rfl,facts⟩⟩

theorem level_trace (h : level? p i input c = some (e,out)) :
    e.index = i ∧ e.input = input ∧
    FirstTrace p i (if i = 0 then c else bind c input) e.stage ∧ SecondChecked p e out := by
  obtain ⟨index,claim,first,facts⟩ := level_iff.mp h
  exact ⟨index,claim,first_trace first,facts⟩

theorem level_stage1 (h : level? p i input c = some (e,out)) :
    BookSum.Stage1 p.nv i e.stage.prepared.tau0 e.stage.tree.products e.stage.tree.leaf
      e.stage.tree.image e.stage.tree.direct e.stage.endpoint :=
  (level_trace h).2.2.1.stage1

theorem level_both (h : level? p i input c = some (e,out)) :
    ∃ l : BookSum.Level, (BookSum.levels p.nv)[i]? = some l ∧
      e.stage.endpoint.point.size = l.rounds ∧ e.stage.endpoint.image = e.stage.tree.image ∧
      e.stage.endpoint.physical.isSome = l.cap.isSome ∧ e.next.point.size = l.rounds ∧
      BookSum.Accepted l.rounds 3 (linear e.claims e.stage) none
        e.body.bodies e.body.challenges e.target := by
  obtain ⟨index,_,first,l,g,t,facts⟩ := level_iff.mp h
  have picked := facts.level
  rw [index] at picked
  obtain ⟨_,_,point,_,image,physical⟩ := first_shape first picked
  exact ⟨l,picked,point,image,physical,facts.accepted.2.2.1,facts.accepted⟩

end Cryptix.CertiAkita.Book

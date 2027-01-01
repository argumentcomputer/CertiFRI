import CryptixProofs.CertiAkita.BookFirstSetup
import CryptixProofs.CertiAkita.BookFirstReceipt

/-!
# First-stage transcript and algebraic refinement

The initial cursor fixes the payload and response nonce. The final
cursor follows the Stage 2 batching draw. In between, the selected
schedule determines every work difficulty, received field count,
range-tree shape, physical route and optional digest. This theorem
concerns the executable first stage. It does not assume validity of
a later matrix opening or a probabilistic soundness bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)


def BinaryTrace (level : BookSum.Level) (c : Cursor) (x : F) (t : Cursor) : Prop :=
  if level.cap = none then ScalarTrace 1 c x t else x = 0 ∧ c = t

theorem binary_trace {fmt : Format} {level : BookSum.Level} {c t : Cursor} {x : F}
    (width : fmt.hWidth = 16 ↔ level.cap = none)
    (h : binary? fmt c = some (x,t)) : BinaryTrace level c x t := by
  unfold binary? at h
  unfold BinaryTrace
  split at h
  · rename_i compressed
    rw [ite_eq_left (width.mp compressed)]
    exact scalar_trace h
  · rename_i raw
    rw [ite_eq_right (mt width.mpr raw)]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl,rfl⟩

def FirstReceipt (p : Profile) (i : ℕ) (c : Cursor) (s : First) : Prop :=
  BookSum.Stage1 p.nv i s.prepared.tau0 s.tree.products s.tree.leaf
    s.tree.image s.tree.direct s.endpoint ∧
  ∃ fmt level t u,
    (formats p)[i]? = some fmt ∧
    (BookSum.levels p.nv)[i]? = some level ∧
    (s.digest.isSome = true ↔ i + 1 = (formats p).size) ∧
    (level.packing = true ↔ i < 2) ∧
    setupLevel? fmt level.rounds c = some (s.prepared,s.digest) ∧
    SetupTrace fmt level.rounds c s.prepared s.digest ∧
    tree? level s.prepared.remaining = some (s.tree,t) ∧
    TreeTrace level s.prepared.tau0 s.prepared.remaining s.tree t s.endpoint ∧
    TreeReceipt level s.prepared.tau0 s.prepared.remaining s.tree t s.endpoint ∧
    BinaryTrace level t s.binary u ∧
    ScalarTrace 1 u s.mix s.remaining

theorem first_receipt {p : Profile} {i : ℕ} {c : Cursor} {s : First}
    (h : first? p i c = some s) : FirstReceipt p i c s := by
  obtain ⟨fmt,level,row,selected,setupRead,t,u,treeRead,stage,binary,mix⟩ := first_trace h
  obtain ⟨width,_,atEnd,packing,_⟩ := selected_fit row selected
  have prepared := setup_trace setupRead
  have position := prepared.shape.2.2.2.1.trans atEnd
  have tree := tree_trace treeRead ((BookSum.stage1_at selected).mp stage)
  exact ⟨stage,fmt,level,t,u,row,selected,position,packing,setupRead,prepared,treeRead,
    tree,tree.receipt,binary_trace width binary,scalar_trace mix⟩

end Cryptix.CertiAkita.Book

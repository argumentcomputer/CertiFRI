import CryptixProofs.CertiAkita.BookFirstProducts

/-!
# Actual tree frames and the range endpoint

The normal leaf consumes an image just after the quartic replay.
The raw L2 leaf absorbs the bounded square and an empty subclaim
frame before the merge challenge. Its quintic header uses that same
square. The virtual value and range image precede the eta draw.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)


def LeafTrace (level : BookSum.Level) (st : BookSum.State)
    (c : Cursor) (tree : Tree) (t : Cursor) : Prop :=
  match level.cap with
  | none =>
    ∃ r, receive? level.rounds 4 3 st.claim c = some r ∧
      tree.leaf = r.pass ∧ value? r.remaining = some (tree.image,t) ∧ tree.direct = none
  | some _ =>
    ∃ (square : F), ∃ u subclaims v merge w r vs x y eta,
      value? c = some (square,u) ∧
      fields? 0 u = some (subclaims,v) ∧
      scalar? 1 v = some (merge,w) ∧
      receive? level.rounds 5 3 (st.claim + merge * square) w = some r ∧
      tree.leaf = r.pass ∧
      fields? 1 r.remaining = some (vs,x) ∧
      value? x = some (tree.image,y) ∧ scalar? 1 y = some (eta,t) ∧
      tree.direct = some ⟨square.val,subclaims,vs,merge,eta⟩

def TreeTrace (level : BookSum.Level) (tau0 : Array F) (c : Cursor)
    (tree : Tree) (t : Cursor) (endpoint : BookSum.Endpoint) : Prop :=
  ∃ ar tau st d,
    BookSum.arities? level.basis = some ar ∧
    BookSum.point? level.lowBits tau0 = some tau ∧
    ProductTrace level.rounds ar ⟨tau,0,[1]⟩ c tree.products.toList st d ∧
    BookSum.Prefix level tau0 tree.products st ∧
    LeafTrace level st d tree t ∧
    BookSum.Finish level st tree.leaf tree.image tree.direct endpoint

variable {p : Profile} {i : ℕ} {level : BookSum.Level} {tau0 : Array F} {c t : Cursor}
    {tree : Tree} {endpoint : BookSum.Endpoint} {s : First}

theorem tree_trace
    (read : tree? level c = some (tree,t))
    (ok : ∃ st, BookSum.Prefix level tau0 tree.products st ∧
      BookSum.Finish level st tree.leaf tree.image tree.direct endpoint) :
    TreeTrace level tau0 c tree t endpoint := by
  obtain ⟨ar,plan,h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨nodes,claim,d⟩,products,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,pre,done⟩ := ok
  cases cap : level.cap with
  | none =>
    simp only [cap,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨r,body,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨image,u⟩,imageRead,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨eq,tau,point,path⟩ := products_prefix plan products pre
    refine ⟨ar,tau,st,d,plan,point,path,pre,?_,done⟩
    rw [LeafTrace,cap,← eq]
    exact ⟨r,body,rfl,imageRead,rfl⟩
  | some bound =>
    simp only [cap,Option.isSome_some,↓reduceIte] at h
    obtain ⟨⟨square,u⟩,sqRead,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨subclaims,v⟩,subs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨merge,w⟩,mix,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,body,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨vs,x⟩,virtuals,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨image,y⟩,imageRead,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨eta,z⟩,draw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨eq,tau,point,path⟩ := products_prefix plan products pre
    refine ⟨ar,tau,st,d,plan,point,path,pre,?_,done⟩
    rw [LeafTrace,cap,← eq]
    exact ⟨square,u,subclaims,v,merge,w,r,vs,x,y,eta,sqRead,subs,mix,body,rfl,
      virtuals,imageRead,draw,rfl⟩

theorem FirstTrace.treeTrace (h : FirstTrace p i c s)
    (selected : (BookSum.levels p.nv)[i]? = some level) :
    ∃ t, TreeTrace level s.prepared.tau0 s.prepared.remaining s.tree t s.endpoint ∧
      ∃ fmt u, (formats p)[i]? = some fmt ∧
        binary? fmt t = some (s.binary,u) ∧ scalar? 1 u = some (s.mix,s.remaining) := by
  obtain ⟨fmt,_,row,levelRead,_,t,u,read,ok,binary,mix⟩ := h
  obtain rfl := Option.some.inj (levelRead.symm.trans selected)
  exact ⟨t,tree_trace read ((BookSum.stage1_at levelRead).mp ok),fmt,u,row,binary,mix⟩

end Cryptix.CertiAkita.Book

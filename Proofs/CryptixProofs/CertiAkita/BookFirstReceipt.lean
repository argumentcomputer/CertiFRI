import CryptixProofs.CertiAkita.BookFirstTree
import CryptixProofs.CertiAkita.BookFirstRounds

/-!
# Concrete receipts for the entire product tree

The same arrays that define each algebraic step occur in the body
and child frames of that step. All challenges in the terminal leaf
are drawn from the exact cursor after the preceding operation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)


open BookSum (State Product)

def ProductReceipt (n : ℕ) :
    List ℕ → State → Cursor → List Product → State → Cursor → Prop
  | [], st, c, [], out, t => st = out ∧ c = t
  | a :: ar, st, c, p :: ps, out, t =>
    ∃ r u v next,
      Received n a (if a = 2 then 2 else 3) st.claim c r ∧
      p.pass = r.pass ∧
      FieldsTrace (a * st.weights.length) r.remaining p.children u ∧
      ScalarTrace (if a = 2 then 1 else if st.weights.length = 1 then 2 else 3) u p.gamma v ∧
      BookSum.ProductStep n a st p next ∧
      ProductReceipt n ar next v ps out t
  | _, _, _, _, _, _ => False

theorem ProductTrace.receipt {n : ℕ} {ar : List ℕ} {ps : List Product} {st out : State}
    {c t : Cursor} (h : ProductTrace n ar st c ps out t) :
    ProductReceipt n ar st c ps out t := by
  induction ar generalizing st c ps with
  | nil => cases ps <;> exact h
  | cons a ar ih =>
    cases ps with
    | nil => exact False.elim h
    | cons p ps =>
      obtain ⟨r,u,v,next,body,pass,children,gamma,checked,tail⟩ := h
      exact ⟨r,u,v,next,receive_trace body,pass,fields_trace children,scalar_trace gamma,
        checked,ih tail⟩

def LeafReceipt (level : BookSum.Level) (st : State)
    (c : Cursor) (tree : Tree) (t : Cursor) : Prop :=
  match level.cap with
  | none =>
    ∃ r, Received level.rounds 4 3 st.claim c r ∧
      tree.leaf = r.pass ∧ ValueTrace r.remaining tree.image t ∧ tree.direct = none
  | some _ =>
    ∃ (square : F), ∃ u subclaims v merge w r vs x y eta,
      ValueTrace c square u ∧
      FieldsTrace 0 u subclaims v ∧
      ScalarTrace 1 v merge w ∧
      Received level.rounds 5 3 (st.claim + merge * square) w r ∧
      tree.leaf = r.pass ∧
      FieldsTrace 1 r.remaining vs x ∧
      ValueTrace x tree.image y ∧ ScalarTrace 1 y eta t ∧
      tree.direct = some ⟨square.val,subclaims,vs,merge,eta⟩

variable {level : BookSum.Level} {st : State} {c t : Cursor} {tree : Tree}

theorem LeafTrace.receipt (h : LeafTrace level st c tree t) :
    LeafReceipt level st c tree t := by
  cases cap : level.cap <;> simp only [LeafTrace,LeafReceipt,cap] at h ⊢
  · obtain ⟨r,body,pass,img,absent⟩ := h
    exact ⟨r,receive_trace body,pass,value_trace img,absent⟩
  · obtain ⟨square,u,subclaims,v,merge,w,r,vs,x,y,eta,sqRead,subs,mix,body,pass,
        virtuals,img,draw,present⟩ := h
    exact ⟨square,u,subclaims,v,merge,w,r,vs,x,y,eta,value_trace sqRead,fields_trace subs,
      scalar_trace mix,receive_trace body,pass,fields_trace virtuals,value_trace img,
      scalar_trace draw,present⟩

def TreeReceipt (level : BookSum.Level) (tau0 : Array F) (c : Cursor)
    (tree : Tree) (t : Cursor) (endpoint : BookSum.Endpoint) : Prop :=
  ∃ ar tau st d,
    BookSum.arities? level.basis = some ar ∧
    BookSum.point? level.lowBits tau0 = some tau ∧
    ProductReceipt level.rounds ar ⟨tau,0,[1]⟩ c tree.products.toList st d ∧
    BookSum.Prefix level tau0 tree.products st ∧
    LeafReceipt level st d tree t ∧
    BookSum.Finish level st tree.leaf tree.image tree.direct endpoint

theorem TreeTrace.receipt {tau0 : Array F} {endpoint : BookSum.Endpoint}
    (h : TreeTrace level tau0 c tree t endpoint) :
    TreeReceipt level tau0 c tree t endpoint := by
  obtain ⟨ar,tau,mid,d,plan,point,products,pre,leaf,done⟩ := h
  exact ⟨ar,tau,mid,d,plan,point,products.receipt,pre,leaf.receipt,done⟩

end Cryptix.CertiAkita.Book

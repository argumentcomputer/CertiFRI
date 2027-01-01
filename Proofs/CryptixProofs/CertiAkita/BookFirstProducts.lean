import CryptixProofs.CertiAkita.BookFirst

/-!
# Interleaved product replay and scalar validity

The header absorbed before every product sumcheck is the exact
claim obtained by evaluating the preceding child polynomial at its
interstage challenge. Both the header and the lane count are tied
to the state in the algebraic history.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)


open BookSum (State Product)

def ProductTrace (n : ℕ) :
    List ℕ → State → Cursor → List Product → State → Cursor → Prop
  | [], st, c, [], out, t => st = out ∧ c = t
  | a :: ar, st, c, p :: ps, out, t =>
    ∃ r u v next,
      receive? n a (if a = 2 then 2 else 3) st.claim c = some r ∧
      p.pass = r.pass ∧
      fields? (a * st.weights.length) r.remaining = some (p.children,u) ∧
      scalar? (if a = 2 then 1 else if st.weights.length = 1 then 2 else 3) u =
        some (p.gamma,v) ∧
      BookSum.ProductStep n a st p next ∧
      ProductTrace n ar next v ps out t
  | _, _, _, _, _, _ => False

variable {n : ℕ} {ar : List ℕ} {st out : State} {c t : Cursor}
    {nodes : Array Product} {claim : F}

theorem products_trace
    (read : products? n ar st.claim st.weights.length c = some (nodes,claim,t))
    (ok : BookSum.Walk n ar nodes.toList st out) :
    claim = out.claim ∧ ProductTrace n ar st c nodes.toList out t := by
  induction ar generalizing st c nodes with
  | nil =>
    rw [products?] at read
    obtain ⟨rfl,eq⟩ := Prod.mk.inj (Option.some.inj read)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    change st = out at ok
    subst out
    exact ⟨rfl,rfl,rfl⟩
  | cons a ar ih =>
    rw [products?] at read
    obtain ⟨r,body,h⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨child,u⟩,fields,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨gamma,v⟩,draw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ps,final,done⟩,rest,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,eq⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [Array.toList_append] at ok ⊢
    let node : Product := ⟨r.pass,child,gamma⟩
    change BookSum.Walk n (a :: ar) (node :: ps.toList) st out at ok
    obtain ⟨next,step,path⟩ := ok
    have state : next.claim = BookSum.eval gamma child.toList := by
      apply BookSum.scalar_injective
      rw [BookSum.batch_eval,Array.length_toList]
      exact step.2.2.2.1
    change products? n ar (BookSum.eval gamma child.toList) (a * st.weights.length) v =
      some (ps,_,_) at rest
    rw [← state,← step.shape.2.2] at rest
    obtain ⟨result,trace⟩ := ih rest path
    exact ⟨result,r,u,v,next,body,rfl,fields,draw,step,trace⟩

theorem products_prefix {level : BookSum.Level} {tau0 : Array F}
    (plan : BookSum.arities? level.basis = some ar)
    (read : products? level.rounds ar 0 1 c = some (nodes,claim,t))
    (ok : BookSum.Prefix level tau0 nodes out) :
    claim = out.claim ∧
    ∃ tau, BookSum.point? level.lowBits tau0 = some tau ∧
      ProductTrace level.rounds ar ⟨tau,0,[1]⟩ c nodes.toList out t := by
  obtain ⟨_,_,shape,tau,start,path⟩ := ok
  obtain rfl := Option.some.inj (shape.symm.trans plan)
  obtain ⟨result,trace⟩ := products_trace (st := ⟨tau,0,[1]⟩) read path
  exact ⟨result,tau,start,trace⟩

end Cryptix.CertiAkita.Book

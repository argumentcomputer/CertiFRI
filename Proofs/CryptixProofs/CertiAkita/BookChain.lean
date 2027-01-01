import Cryptix.CertiAkita.BookCheck
import CryptixProofs.CertiAkita.BookRhsLevel
import CryptixProofs.CertiAkita.BookFirstComplete
import CryptixProofs.CertiAkita.BookTerminal

/-!
# Consecutive transcript and claim states across every Akita fold

The unary transition advances the exact proof cursor, commitment,
witness opening and challenge vector. The list invariant fixes the
order and number of transitions to the selected public schedule.
The sparse and terminal receipts are on these same decoded bytes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F)
open BookSparse (Challenge decodeLevel?)

structure Transition (p : Profile) (i : Nat) (x : Carry) (e : Equation) (y : Carry) : Prop where
  index : e.index = i
  source : e.input = x.input
  next : y.input = e.next
  range : FirstReceipt p i (if i = 0 then x.cursor else bind x.cursor x.input) e.stage
  cubic : ∃ l g t, SecondFacts p e y.cursor l g t ∧
    Received l.rounds 3 2 (linear e.claims e.stage) e.stage.remaining
      ⟨e.body.bodies,e.body.challenges,t⟩ ∧ ValueTrace t e.witness y.cursor

theorem transition {p : Profile} {i : Nat} {x y : Carry} {e : Equation}
    (h : advance? p x i = some (e,y)) : Transition p i x e y := by
  obtain ⟨⟨a,c⟩,step,done⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  obtain ⟨index,source,first,l,g,t,facts⟩ := level_iff.mp step
  exact ⟨index,source,rfl,first_receipt first,l,g,t,facts,
    receive_trace facts.transcript,value_trace facts.witness⟩

inductive History (p : Profile) : List Nat → Carry → List Equation → Carry → Prop
  | nil (x) : History p [] x [] x
  | cons {i is x y z e es} : Transition p i x e y → History p is y es z →
      History p (i::is) x (e::es) z

variable {p : Profile} {x y : Carry} {is : List Nat} {es : List Equation}

theorem history (h : loop? p is x = some (es,y)) : History p is x es y := by
  induction is generalizing x es with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .nil _
  | cons i is ih =>
    rw [loop?] at h
    obtain ⟨⟨e,z⟩,step,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tail,last⟩,rest,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .cons (transition step) (ih rest)

theorem History.order (h : History p is x es y) : es.map Equation.index = is := by
  induction h with
  | nil => rfl
  | cons step _ ih => simp only [List.map_cons,step.index,ih]

theorem History.last {e : Equation} (h : History p is x es y) (last : es.getLast? = some e) :
    y.input = e.next := by
  induction h with
  | nil => cases last
  | @cons i is x y z a tail step rest ih =>
    cases tail with
    | nil =>
      cases rest
      obtain rfl : a = e := Option.some.inj last
      exact step.next
    | cons _ _ => exact ih last

def Sample (p : Profile) (e : Equation) (cs : Array Challenge) :=
  ∃ l, BookSparse.layout? p.nv e.index = some l ∧ e.stage.prepared.tape.size = l.bytes ∧
    cs.size = l.count ∧ ∀ c ∈ cs, l.Admissible c

def Sampled (p : Profile) (r : Residual) :=
  decodeLevel? p.nv r.equation.index r.equation.stage.prepared.tape = some r.challenges ∧
  Sample p r.equation r.challenges

theorem resolved {rs : List Residual} (h : resolveAll? p es = some rs) :
    rs.map Residual.equation = es ∧ ∀ r ∈ rs, Sampled p r := by
  induction es generalizing rs with
  | nil =>
    obtain rfl : [] = rs := Option.some.inj h
    simp
  | cons e es ih =>
    rw [resolveAll?] at h
    obtain ⟨r,one,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail,next,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨cs,decode,h⟩ := Option.bind_eq_some_iff.mp one
    obtain rfl := Option.some.inj h
    obtain ⟨order,all⟩ := ih next
    refine ⟨by rw [List.map_cons,order],?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | mem
    · exact ⟨decode,BookSparse.decodeLevel_spec decode⟩
    · exact all r mem

end Cryptix.CertiAkita.Book

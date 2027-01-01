import Cryptix.CertiAkita.BookReplay
import CryptixProofs.CertiAkita.BookRhsField
import CryptixProofs.CertiAkita.BookSum

/-!
# The Stage 2 replay starting equation

The public layout fixes the two relation terms. The claim absorbed at
the start of the cubic sum-check is exactly the linear combination of
those terms, the range image and the physical contribution. This does
not settle the separate terminal matrix evaluation at the final point.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F)
open Fp128.Ext (scalar)

structure SecondFacts (p : Profile) (e : Equation) (out : Cursor)
    (l : BookSum.Level) (g : BookRhs.Layout) (after : Cursor) : Prop where
  level : (BookSum.levels p.nv)[e.index]? = some l
  layout : (BookRhs.layouts p)[e.index]? = some g
  commitment : e.input.cm.size = g.cmRows * g.width
  payload : e.stage.prepared.payload.size = g.width
  rowPoint : e.stage.prepared.tau1.size = g.rowBits
  rhs : BookRhs.Realizes g e.input.cm e.stage.prepared.payload e.input.value
    e.stage.prepared.alpha e.stage.prepared.tau1 e.claims
  transcript : receive? l.rounds 3 2 (linear e.claims e.stage) e.stage.remaining =
    some ⟨e.body.bodies,e.body.challenges,after⟩
  accepted : BookSum.Accepted l.rounds 3 (linear e.claims e.stage) none
    e.body.bodies e.body.challenges e.target
  witness : value? after = some (e.witness,out)

def SecondChecked (p : Profile) (e : Equation) (out : Cursor) : Prop :=
  ∃ l g after, SecondFacts p e out l g after

variable {p : Profile} {i : Nat} {input : Claim} {s : First} {e : Equation} {out : Cursor}
  {l : BookSum.Level} {g : BookRhs.Layout} {after : Cursor}

theorem SecondFacts.start (h : SecondFacts p e out l g after)
    (pad : List (List F)) (count : pad.length = g.first) (zero : ∀ r ∈ pad, ∀ x ∈ r, x = 0) :
    let setup := e.stage.prepared
    let rows := pad ++ g.rows e.input.cm setup.payload
    scalar (linear e.claims e.stage) =
      scalar e.stage.mix * scalar e.stage.endpoint.image +
      BookRhs.interpolate setup.alpha setup.tau1 rows +
      BookRhs.basis setup.tau1 rows.length * scalar e.input.value +
      scalar (e.stage.endpoint.physical.getD 0) := by
  obtain ⟨hr,ho⟩ := h.rhs pad count zero
  dsimp only
  rw [linear,BookSum.scalar_add,BookSum.scalar_add,BookSum.scalar_add,BookSum.scalar_mul,hr,ho]

theorem SecondFacts.addresses (h : SecondFacts p e out l g after) :
    g.scalarRow < 2^e.stage.prepared.tau1.size ∧
    (∀ r ∈ g.rows e.input.cm e.stage.prepared.payload, r.length = g.width) ∧
    (g.rows e.input.cm e.stage.prepared.payload).flatten =
      e.input.cm.toList ++ e.stage.prepared.payload.toList := by
  rw [h.rowPoint]
  exact ⟨(BookRhs.row_bits h.layout).2,g.widths _ _ h.commitment h.payload,g.flatten ..⟩

theorem second_iff :
    second? p i input s = some (e,out) ↔
      e.index = i ∧ e.input = input ∧ e.stage = s ∧ SecondChecked p e out := by
  constructor
  · intro read
    obtain ⟨lv,level,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨claims,found,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨layout,atLevel,cmSize,hSize,rowSize,rhs⟩ :=
      (BookRhs.level_field_iff ..).mp found
    obtain ⟨rs,receive,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨target,replay,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨v,c⟩,last,done⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    exact ⟨rfl,rfl,rfl,lv,layout,rs.remaining,level,atLevel,cmSize,hSize,rowSize,rhs,
      receive,BookSum.replay_iff.mp replay,last⟩
  · rintro ⟨rfl,rfl,rfl,lv,layout,c,h⟩
    have found := (BookRhs.level_field_iff ..).mpr
      ⟨layout,h.layout,h.commitment,h.payload,h.rowPoint,h.rhs⟩
    refine Option.bind_eq_some_iff.mpr ⟨lv,h.level,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨e.claims,found,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨_,h.transcript,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨e.target,BookSum.replay_iff.mpr h.accepted,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,h.witness,rfl⟩

end Cryptix.CertiAkita.Book

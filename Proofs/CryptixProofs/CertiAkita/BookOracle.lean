import CryptixProofs.CertiAkita.BookOracleField
import CryptixProofs.CertiAkita.BookSum
import Cryptix.CertiAkita.BookSparseLevelSpec

/-!
# Stage 2 acceptance at the replayed equations

These equivalences expose the resolver calls. They establish no
independent correctness property of the caller's relation evaluators.
All sparse challenges, public setup values and Stage 2 histories
are linked to the executable inputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookOracle

open Fp128.Ext (scalar)
open BookWire (Profile)

structure Inputs (profile : Profile) (e : Book.Equation) (p : Plan)
    (rows : Array BookSparse.Challenge) : Prop where
  plan : plan? profile e.index = some p
  shape : matchesPlan profile p e = true
  tape : BookSparse.decodeLevel? profile.nv e.index e.stage.prepared.tape = some rows
  count : rows.size = p.shape.blocks

variable {profile : Profile} {e : Book.Equation} {p : Plan}
  {rows : Array BookSparse.Challenge}

private theorem guard_iff (b : Bool) : (guard b : Option Unit) = some () ↔ b = true := by
  cases b <;> decide

theorem context_iff : context? profile e = some (p,rows) ↔ Inputs profile e p rows := by
  constructor
  · intro h
    obtain ⟨a,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟩,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟩,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hp,(guard_iff _).mp hm,hc,beq_iff_eq.mp ((guard_iff _).mp hn)⟩
  · intro h
    refine Option.bind_eq_some_iff.mpr ⟨p,h.plan,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),(guard_iff _).mpr h.shape,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨rows,h.tape,?_⟩
    exact Option.bind_eq_some_iff.mpr
      ⟨(),(guard_iff _).mpr (beq_iff_eq.mpr h.count),rfl⟩

theorem Inputs.history (h : Inputs profile e p rows) :
    BookSum.Accepted p.level.rounds 3 (Book.linear e.claims e.stage) none
      e.body.bodies e.body.challenges e.target := by
  have good := h.shape
  simp only [matchesPlan,Bool.and_eq_true,beq_iff_eq] at good
  exact BookSum.replay_iff.mp good.2

theorem Inputs.challenges (h : Inputs profile e p rows) :
    ∃ l, BookSparse.layout? profile.nv e.index = some l ∧
      e.stage.prepared.tape.size = l.bytes ∧ rows.size = l.count ∧
      ∀ c ∈ rows, l.Admissible c :=
  BookSparse.decodeLevel_spec h.tape

theorem check_iff (w : Weights) :
    check profile e w = true ↔
      ∃ p rows setup, Inputs profile e p rows ∧ Fp128.setup? Fp128.seed = some setup ∧
        w.packing.isSome = p.level.packing ∧ Model.expected p e setup w = scalar e.target := by
  rw [check,beq_iff_eq]
  constructor
  · intro ok
    obtain ⟨⟨a,cs⟩,c,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨s,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨a,cs,s,context_iff.mp c,h,(Model.finish_iff ..).mp ok⟩
  · rintro ⟨a,cs,s,c,h,ok⟩
    refine Option.bind_eq_some_iff.mpr ⟨(a,cs),context_iff.mpr c,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨s,h,(Model.finish_iff ..).mpr ok⟩

def Resolved (profile : Profile) (setup : Setup) (resolve : Resolve) (e : Book.Equation) : Prop :=
  ∃ p rows w, Inputs profile e p rows ∧ resolve e rows = some w ∧
    w.packing.isSome = p.level.packing ∧ Model.expected p e setup w = scalar e.target

theorem resolved_iff (s : Setup) (resolve : Resolve) :
    resolved? profile s resolve e = some e.target ↔ Resolved profile s resolve e := by
  constructor
  · intro ok
    obtain ⟨⟨a,cs⟩,c,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨w,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨a,cs,w,context_iff.mp c,h,(Model.finish_iff ..).mp ok⟩
  · rintro ⟨a,cs,w,c,h,ok⟩
    refine Option.bind_eq_some_iff.mpr ⟨(a,cs),context_iff.mpr c,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨w,h,(Model.finish_iff ..).mpr ok⟩

theorem checkAll_iff (es : List Book.Equation) (resolve : Resolve) :
    checkAll profile es resolve = true ↔
      es.length = (shapes profile).size ∧
      ∃ s, Fp128.setup? Fp128.seed = some s ∧
        ∀ x ∈ es.zipIdx, x.1.index = x.2 ∧ Resolved profile s resolve x.1 := by
  rw [checkAll,Bool.and_eq_true,beq_iff_eq]
  generalize Fp128.setup? Fp128.seed = setup
  cases setup <;> simp [resolved_iff]

end Cryptix.CertiAkita.BookOracle

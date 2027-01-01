import CryptixProofs.CertiAkita.BookFirst

/-!
# Concrete work and challenge traces

A nonzero work width requires an actual matching work frame.
The little-endian nonce is absorbed before checking the low bits of
the next eight bytes. The following challenge uses the state after
that squeeze. Width zero consumes no frame.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)


open Fp128.Wire (Site Frame)
open BookSponge (maxWorkBits absorb squeeze)

theorem frame_guard {A : Type} {cond : Prop} [Decidable cond] {k : Unit → Option A} {x : A}
    (h : ((guard cond : Option Unit) >>= k) = some x) : cond ∧ k () = some x := by
  by_cases yes : cond
  · exact ⟨yes,by simpa [guard,yes] using h⟩
  · simp [guard,yes] at h

def GrindTrace (bits v : ℕ) (s t : BookSponge.State) : Prop :=
  let check := squeeze (absorb s (le 8 v)) 8
  bits ≤ maxWorkBits ∧ v < 2^(bits+7) ∧
    (CertiBlake2b.word64 check.1 0).toNat % 2^bits = 0 ∧ check.2 = t

def WorkTrace (bits : ℕ) (c t : Cursor) : Prop :=
  if bits = 0 then c = t else
    ∃ v start stop, c.frames = Frame.mk (.work bits) start stop (.nonce v) :: t.frames ∧
      GrindTrace bits v c.state t.state

variable {bits n v : ℕ} {s u : BookSponge.State} {c t : Cursor}

theorem grind_trace (pos : bits ≠ 0) (h : BookSponge.checkGrind? s bits v = some u) :
    GrindTrace bits v s u := by
  rw [BookSponge.checkGrind?,ite_eq_right pos] at h
  split at h
  · contradiction
  rename_i allowed
  split at h
  · rename_i bound
    dsimp only at h
    split at h
    · rename_i low
      exact ⟨Nat.le_of_not_gt allowed,bound,low,Option.some.inj h⟩
    · contradiction
  · contradiction

theorem work_trace (h : work? bits c = some t) : WorkTrace bits c t := by
  unfold work? at h
  split at h
  · rename_i zero
    rw [WorkTrace,ite_eq_left zero]
    exact Option.some.inj h
  rename_i pos
  rw [WorkTrace,ite_eq_right pos]
  cases eq : c.frames with
  | nil => simp [eq] at h
  | cons f fs =>
    rcases f with ⟨site,start,stop,msg⟩
    rw [eq] at h
    obtain ⟨matchSite,h⟩ := frame_guard h
    have siteEq : site = Site.work bits := of_decide_eq_true matchSite
    subst site
    cases msg with
    | fields => contradiction
    | digest => contradiction
    | nonce v =>
      obtain ⟨next,checked,h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      exact ⟨v,start,stop,rfl,grind_trace pos checked⟩

def DrawTrace (bits n : ℕ) (c : Cursor) (xs : Array F) (t : Cursor) : Prop :=
  ∃ ready, WorkTrace bits c ready ∧
    BookSponge.draws? ready.state n = some (xs,t.state) ∧ ready.frames = t.frames

theorem draw_trace {xs : Array F} (h : draw? bits n c = some (xs,t)) :
    DrawTrace bits n c xs t := by
  obtain ⟨ready,work,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ys,state⟩,draw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨ready,work_trace work,draw,rfl⟩

def ScalarTrace (bits : ℕ) (c : Cursor) (x : F) (t : Cursor) : Prop :=
  ∃ xs, DrawTrace bits 1 c xs t ∧ xs[0]? = some x

theorem scalar_trace {x : F} (h : scalar? bits c = some (x,t)) :
    ScalarTrace bits c x t := by
  obtain ⟨⟨xs,next⟩,draw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hit,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨xs,draw_trace draw,hit⟩

theorem tape_trace {tape : ByteArray} (h : challengeTape? bits n c = some (tape,t)) :
    ∃ ready, WorkTrace bits c ready ∧
      squeeze ready.state n = (tape,t.state) ∧ ready.frames = t.frames := by
  obtain ⟨ready,work,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨ready,work_trace work,rfl,rfl⟩

end Cryptix.CertiAkita.Book

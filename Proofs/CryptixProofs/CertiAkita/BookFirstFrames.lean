import CryptixProofs.CertiAkita.BookFirstWork

/-!
# Frame consumption and absorbed bytes at a nonterminal level

A present zero-field frame consumes its position without an absorb.
The response nonce and terminal input digest have different encodings.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)


open Fp128.Wire (Site Frame)
open BookSponge (absorb)

def FieldsTrace (n : ℕ) (c : Cursor) (xs : Array F) (t : Cursor) : Prop :=
  ∃ start stop, c.frames = Frame.mk (.fields n) start stop (.fields xs) :: t.frames ∧
    xs.size = n ∧ t.state = if n = 0 then c.state else absorb c.state (encode xs)

variable {c t : Cursor}

theorem fields_trace {n : ℕ} {xs : Array F} (h : fields? n c = some (xs,t)) :
    FieldsTrace n c xs t := by
  unfold fields? at h
  cases eq : c.frames with
  | nil => simp [eq] at h
  | cons f fs =>
    rcases f with ⟨site,start,stop,msg⟩
    rw [eq] at h
    obtain ⟨matchSite,h⟩ := frame_guard h
    have siteEq : site = Site.fields n := of_decide_eq_true matchSite
    subst site
    cases msg with
    | nonce => contradiction
    | digest => contradiction
    | fields values =>
      obtain ⟨count,h⟩ := frame_guard h
      have size : values.size = n := beq_iff_eq.mp count
      obtain ⟨rfl,out⟩ := Prod.mk.inj (Option.some.inj h)
      subst t
      refine ⟨start,stop,?_,size,?_⟩
      · split <;> exact eq
      · split <;> rfl

def ValueTrace (c : Cursor) (x : F) (t : Cursor) : Prop :=
  ∃ xs, FieldsTrace 1 c xs t ∧ xs[0]? = some x

theorem value_trace {x : F} (h : value? c = some (x,t)) :
    ValueTrace c x t := by
  obtain ⟨⟨xs,next⟩,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hit,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨xs,fields_trace read,hit⟩

def FoldTrace (c : Cursor) (v : ℕ) (t : Cursor) : Prop :=
  ∃ start stop, c.frames = Frame.mk .fold start stop (.nonce v) :: t.frames ∧
    v < 2^12 ∧ t.state = absorb c.state (le 8 v)

theorem fold_trace {v : ℕ} (h : fold? c = some (v,t)) : FoldTrace c v t := by
  unfold fold? at h
  cases eq : c.frames with
  | nil => simp [eq] at h
  | cons f fs =>
    rcases f with ⟨site,start,stop,msg⟩
    rw [eq] at h
    obtain ⟨matchSite,h⟩ := frame_guard h
    have siteEq : site = Site.fold := of_decide_eq_true matchSite
    subst site
    cases msg with
    | fields => contradiction
    | digest => contradiction
    | nonce u =>
      obtain ⟨bound,h⟩ := frame_guard h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨start,stop,eq,bound,rfl⟩

def DigestTrace (c : Cursor) (digest : ByteArray) (t : Cursor) : Prop :=
  ∃ start stop, c.frames = Frame.mk .digest start stop (.digest digest) :: t.frames ∧
    digest.size = 32 ∧ t.state = absorb c.state digest

theorem digest_trace {digest : ByteArray} (h : digest? c = some (digest,t)) :
    DigestTrace c digest t := by
  unfold digest? at h
  cases eq : c.frames with
  | nil => simp [eq] at h
  | cons f fs =>
    rcases f with ⟨site,start,stop,msg⟩
    rw [eq] at h
    obtain ⟨matchSite,h⟩ := frame_guard h
    have siteEq : site = Site.digest := of_decide_eq_true matchSite
    subst site
    cases msg with
    | fields => contradiction
    | nonce => contradiction
    | digest d =>
      obtain ⟨count,h⟩ := frame_guard h
      have size : d.size = 32 := beq_iff_eq.mp count
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨start,stop,eq,size,rfl⟩

def LevelDigestTrace (fmt : Format) (c : Cursor) (digest : Option ByteArray) (t : Cursor) :=
  if fmt.nextWidth = 1280 then ∃ d, digest = some d ∧ DigestTrace c d t
  else digest = none ∧ c = t

theorem levelDigest_trace {fmt : Format} {digest : Option ByteArray}
    (h : levelDigest? fmt c = some (digest,t)) : LevelDigestTrace fmt c digest t := by
  unfold levelDigest? at h
  unfold LevelDigestTrace
  split at h
  · rename_i last
    obtain ⟨⟨d,next⟩,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [ite_eq_left last]
    exact ⟨d,rfl,digest_trace read⟩
  · rename_i earlier
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [ite_eq_right earlier]
    exact ⟨rfl,rfl⟩

end Cryptix.CertiAkita.Book

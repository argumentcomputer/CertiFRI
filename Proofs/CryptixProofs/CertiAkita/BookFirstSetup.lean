import CryptixProofs.CertiAkita.BookFirstFrames

/-!
# Public profile selection and the nonterminal setup

The format row and the scalar level are selected at the same index.
The optional digest, direct L2 route and binary compression challenge
are determined by that index. No field of the proof chooses them.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)


theorem formats_fit (p : Profile) :
    ∀ i : Fin (formats p).size,
      let fmt := (formats p)[i.val]
      let level := (BookSum.levels p.nv)[i.val]'(i.isLt.trans_eq (format_count p).1)
      (fmt.hWidth = 16 ↔ level.cap = none) ∧
      (fmt.hWidth = 64 ↔ level.cap.isSome = true) ∧
      (fmt.nextWidth = 1280 ↔ i.val + 1 = (formats p).size) ∧
      (level.packing = true ↔ i.val < 2) ∧
      0 < fmt.foldBits ∧ 0 < fmt.mixBits ∧ 0 < fmt.tau1Bits ∧ 0 < level.rounds := by
  cases p <;> decide +kernel

variable {p : Profile} {i n : ℕ} {fmt : Format} {level : BookSum.Level}
    {c t : Cursor} {s : Setup} {digest : Option ByteArray}

theorem selected_fit (row : (formats p)[i]? = some fmt)
    (selected : (BookSum.levels p.nv)[i]? = some level) :
    (fmt.hWidth = 16 ↔ level.cap = none) ∧
    (fmt.hWidth = 64 ↔ level.cap.isSome = true) ∧
    (fmt.nextWidth = 1280 ↔ i + 1 = (formats p).size) ∧
    (level.packing = true ↔ i < 2) ∧
    0 < fmt.foldBits ∧ 0 < fmt.mixBits ∧ 0 < fmt.tau1Bits ∧ 0 < level.rounds := by
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp row
  obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp selected
  exact formats_fit p ⟨i,bound⟩

theorem DrawTrace.size {bits : ℕ} {xs : Array F} (h : DrawTrace bits n c xs t) :
    xs.size = n := by
  obtain ⟨ready,_,draw,_⟩ := h
  unfold BookSponge.draws? at draw
  split at draw
  · rename_i zero
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj draw)
    exact zero.symm
  · obtain ⟨count,_,draw⟩ := Option.bind_eq_some_iff.mp draw
    obtain ⟨values,read,draw⟩ := Option.bind_eq_some_iff.mp draw
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj draw)
    exact (BookSponge.decodePool_spec read).2

def SetupTrace (fmt : Format) (n : ℕ) (c : Cursor) (s : Setup) (digest : Option ByteArray) :=
  ∃ (a b ready d e f g h : Cursor),
    FieldsTrace fmt.hWidth c s.payload a ∧
    FoldTrace a s.responseNonce b ∧
    WorkTrace fmt.foldBits b ready ∧
    BookSponge.squeeze ready.state fmt.tapeBytes = (s.tape,d.state) ∧
    ready.frames = d.frames ∧
    FieldsTrace fmt.nextWidth d s.nextWitness e ∧
    LevelDigestTrace fmt e digest f ∧
    ScalarTrace fmt.mixBits f s.alpha g ∧
    DrawTrace 5 n g s.tau0 h ∧
    DrawTrace fmt.tau1Bits fmt.rowBits h s.tau1 s.remaining

theorem setup_trace (h : setupLevel? fmt n c = some (s,digest)) :
    SetupTrace fmt n c s digest := by
  obtain ⟨⟨payload,a⟩,p,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨nonce,b⟩,v,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tape,d⟩,t,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨next,e⟩,w,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨cm,f⟩,m,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨alpha,g⟩,x,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tau0,u⟩,y,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tau1,last⟩,z,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨ready,work,draw,frames⟩ := tape_trace t
  exact ⟨a,b,ready,d,e,f,g,u,fields_trace p,fold_trace v,work,draw,frames,fields_trace w,
    levelDigest_trace m,scalar_trace x,draw_trace y,draw_trace z⟩

theorem SetupTrace.shape (h : SetupTrace fmt n c s digest) :
    s.payload.size = fmt.hWidth ∧ s.responseNonce < 2^12 ∧
    s.nextWitness.size = fmt.nextWidth ∧ (digest.isSome = true ↔ fmt.nextWidth = 1280) ∧
    s.tau0.size = n ∧ s.tau1.size = fmt.rowBits := by
  obtain ⟨_,_,_,_,_,_,_,_,payload,fold,_,_,_,next,cm,_,a,b⟩ := h
  obtain ⟨_,_,_,hWidth,_⟩ := payload
  obtain ⟨_,_,_,bound,_⟩ := fold
  obtain ⟨_,_,_,width,_⟩ := next
  refine ⟨hWidth,bound,width,?_,a.size,b.size⟩
  unfold LevelDigestTrace at cm
  split at cm
  · rename_i tail
    obtain ⟨_,rfl,_⟩ := cm
    simp [tail]
  · rename_i earlier
    obtain ⟨rfl,_⟩ := cm
    simp [earlier]

end Cryptix.CertiAkita.Book

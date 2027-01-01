import CryptixProofs.CertiAkita.LinkFrameGroup

/-!
# Canonical public PCS frame for the cross-field link

The live length is one field word per AIR cell. The root hashes the
exact context and the prefix through the last group coefficient. The
value, length and remaining bytes form the opening checked at the
point and session of the linked transcript.
-/

namespace Cryptix.CertiAkita.LinkCheck

open WideAir (Frame Shape)
open Fp128 (F le readScalar?)

structure FrameSpec (s : Shape) (ctx pcs : ByteArray) (f : Frame) : Prop where
  dimension : LinkAxis.nv? s.logN = some f.nv
  size : 576 < pcs.size ∧ pcs.size ≤ 2^20
  catalog : ∃ p, WideAir.profile? f.nv = some p ∧
    pcs.extract 0 300 = header s.logN f.nv p
  count : f.group.size = 16
  windows : Windows pcs f.group
  value : pcs.extract 556 572 = le 16 f.value.val
  length : pcs.extract 572 576 = le 4 (pcs.size-576)
  root : f.root = WideAir.groupRoot ctx (pcs.extract 0 556)
  proof : f.proof = pcs.extract 576 pcs.size

private theorem gate (b : Prop) [Decidable b] : (guard b : Option Unit) = some () ↔ b := by
  by_cases h : b <;> simp [guard,h]

attribute [local irreducible] WideAir.profile? WideAir.groupRoot readScalar? header le

theorem frame_iff (s : Shape) (ctx pcs : ByteArray) (f : Frame) :
    frame? s ctx pcs = some f ↔ FrameSpec s ctx pcs f := by
  constructor
  · intro ok
    obtain ⟨n,dim,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨profile,catalog,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟩,bound,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟩,head,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟩,len,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,loop,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,scalar,done⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj done
    have size := (gate _).mp bound
    simp only [Bool.and_eq_true,decide_eq_true_eq] at size
    obtain ⟨count,windows⟩ := (group_iff pcs 16 xs).mp loop
    exact ⟨dim,size,⟨profile,catalog,of_decide_eq_true ((gate _).mp head)⟩,count,windows,
      (Fp128.readScalar?_iff ..).mp scalar,of_decide_eq_true ((gate _).mp len),rfl,rfl⟩
  · intro h
    obtain ⟨profile,catalog,head⟩ := h.catalog
    refine Option.bind_eq_some_iff.mpr ⟨f.nv,h.dimension,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨profile,catalog,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),(gate _).mpr ?_,?_⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact h.size
    refine Option.bind_eq_some_iff.mpr ⟨(),(gate _).mpr (decide_eq_true head),?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),(gate _).mpr (decide_eq_true h.length),?_⟩
    refine Option.bind_eq_some_iff.mpr
      ⟨f.group,(group_iff pcs 16 f.group).mpr ⟨h.count,h.windows⟩,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨f.value,(Fp128.readScalar?_iff ..).mpr h.value,?_⟩
    change some (Frame.mk f.nv (WideAir.groupRoot ctx (pcs.extract 0 556)) f.group
      f.value (pcs.extract 576 pcs.size)) = some f
    rw [← h.root,← h.proof]

variable {s : Shape} {ctx pcs : ByteArray} {f : Frame}

theorem FrameSpec.modes (h : FrameSpec s ctx pcs f) :
    (s.logN = 24 ∧ f.nv = 30) ∨ (s.logN = 27 ∧ f.nv = 32) := by
  have exactMode (m n : Nat) (ok : LinkAxis.nv? m = some n) :
      (m = 24 ∧ n = 30) ∨ (m = 27 ∧ n = 32) := by
    unfold LinkAxis.nv? at ok
    split at ok <;> cases ok <;> simp
  exact exactMode _ _ h.dimension

attribute [local irreducible] Book.encode

theorem FrameSpec.group (h : FrameSpec s ctx pcs f) :
    pcs.extract 300 556 = Book.encode f.group := by
  have bytes := Windows.bytes (bs := pcs) (xs := f.group) (n := 16) h.windows h.count
  rw [show 300+16*16 = (556 : Nat) by decide] at bytes
  exact bytes

theorem FrameSpec.header_bytes (h : FrameSpec s ctx pcs f) :
    pcs.extract 0 9 = "IxAkPCS1".toUTF8.push f.nv.toUInt8 ∧
    pcs.extract 9 17 = le 8 (20 * 2^s.logN) ∧
    WideAir.profile? f.nv = some (pcs.extract 17 300) := by
  obtain ⟨p,pin,head⟩ := h.catalog
  let tag := "IxAkPCS1".toUTF8.push f.nv.toUInt8
  let n := le 8 (20 * 2^s.logN)
  have lt : tag.size = 9 := by
    simp only [tag,ByteArray.size_push,show "IxAkPCS1".toUTF8.size = 8 by decide]
  have ln : n.size = 8 := Fp128.le_size ..
  have prefixSize : (tag ++ n).size = 17 := by rw [ByteArray.size_append,lt,ln]
  unfold header at head
  have all := congrArg ByteArray.size head
  change (pcs.extract 0 300).size = ((tag ++ n) ++ p).size at all
  rw [ByteArray.size_extract,ByteArray.size_append,prefixSize] at all
  have valid := h.size
  have lp : p.size = 283 := by omega
  have first := congrArg (fun b : ByteArray => b.extract 0 17) head
  change (pcs.extract 0 300).extract 0 17 = ((tag ++ n) ++ p).extract 0 17 at first
  rw [ByteArray.extract_extract,ByteArray.extract_append_eq_left prefixSize.symm] at first
  change pcs.extract 0 17 = tag ++ n at first
  have tagPart := congrArg (fun b : ByteArray => b.extract 0 9) first
  have wordPart := congrArg (fun b : ByteArray => b.extract 9 17) first
  have last := congrArg (fun b : ByteArray => b.extract 17 300) head
  change (pcs.extract 0 17).extract 0 9 = (tag ++ n).extract 0 9 at tagPart
  change (pcs.extract 0 17).extract 9 17 = (tag ++ n).extract 9 17 at wordPart
  change (pcs.extract 0 300).extract 17 300 = ((tag ++ n) ++ p).extract 17 300 at last
  rw [ByteArray.extract_extract,ByteArray.extract_append_eq_left lt.symm] at tagPart
  rw [ByteArray.extract_extract,ByteArray.extract_append_eq_right lt.symm
    (show 17 = tag.size + n.size by omega)] at wordPart
  rw [ByteArray.extract_extract,ByteArray.extract_append_eq_right prefixSize.symm
    (show 300 = (tag ++ n).size + p.size by omega)] at last
  change pcs.extract 17 300 = p at last
  exact ⟨tagPart,wordPart,pin.trans (congrArg some last.symm)⟩

theorem FrameSpec.words (h : FrameSpec s ctx pcs f) :
    (s.logN = 24 ∧ f.nv = 30 ∧ pcs.extract 9 17 = le 8 335544320) ∨
    (s.logN = 27 ∧ f.nv = 32 ∧ pcs.extract 9 17 = le 8 2684354560) := by
  have fields := h.header_bytes.2.1
  rcases h.modes with ⟨m,n⟩ | ⟨m,n⟩
  · rw [m] at fields
    exact Or.inl ⟨m,n,fields⟩
  · rw [m] at fields
    exact Or.inr ⟨m,n,fields⟩

theorem FrameSpec.root_bytes (h : FrameSpec s ctx pcs f) :
    f.root.toBytes.size = 64 ∧ (pcs.extract 0 556).size = 556 ∧
    f.root = WideAir.groupRoot ctx (pcs.extract 0 556) := by
  have enough := h.size
  exact ⟨f.root.toBytes_size,by rw [ByteArray.size_extract]; omega,h.root⟩

theorem FrameSpec.body_size (h : FrameSpec s ctx pcs f) :
    pcs.size = 576 + f.proof.size ∧ 0 < f.proof.size ∧ f.proof.size ≤ 2^20 - 576 ∧
      pcs.extract 572 576 = le 4 f.proof.size := by
  have bound := h.size
  have len : f.proof.size = pcs.size-576 := by
    rw [h.proof,ByteArray.size_extract]
    omega
  exact ⟨by omega,by omega,by omega,by rw [len,h.length]⟩

theorem FrameSpec.prefix_bytes (h : FrameSpec s ctx pcs f) :
    ∃ p, WideAir.profile? f.nv = some p ∧
      pcs.extract 0 556 = header s.logN f.nv p ++ Book.encode f.group := by
  obtain ⟨p,read,head⟩ := h.catalog
  exact ⟨p,read,by
    rw [ByteArray.extract_eq_extract_append_extract 300 (by decide) (by decide),head,h.group]⟩

def encodeFrame (s : Shape) (p : ByteArray) (f : Frame) : ByteArray :=
  header s.logN f.nv p ++ Book.encode f.group ++ le 16 f.value.val ++
    le 4 f.proof.size ++ f.proof

theorem FrameSpec.canonical (h : FrameSpec s ctx pcs f) :
    ∃ p, WideAir.profile? f.nv = some p ∧ pcs = encodeFrame s p f ∧
      f.root = WideAir.groupRoot ctx (header s.logN f.nv p ++ Book.encode f.group) := by
  obtain ⟨p,read,head⟩ := h.prefix_bytes
  refine ⟨p,read,?_,by rw [h.root,head]⟩
  have low : 576 ≤ pcs.size := Nat.le_of_lt h.size.1
  have a := ByteArray.extract_eq_extract_append_extract (a := pcs) (i := 0) (k := 572)
    556 (by decide) (by decide)
  have b := ByteArray.extract_eq_extract_append_extract (a := pcs) (i := 0) (k := 576)
    572 (by decide) (by decide)
  have c := ByteArray.extract_eq_extract_append_extract (a := pcs) (i := 0) (k := pcs.size)
    576 (by decide) low
  rw [encodeFrame,← head,← h.value,← h.body_size.2.2.2,h.proof]
  rw [← a,← b,← c,ByteArray.extract_zero_size]

theorem frame_injective {xs ys : ByteArray}
    (hx : frame? s ctx xs = some f) (hy : frame? s ctx ys = some f) : xs = ys := by
  obtain ⟨p,hp,ex,_⟩ := ((frame_iff ..).mp hx).canonical
  obtain ⟨q,hq,ey,_⟩ := ((frame_iff ..).mp hy).canonical
  obtain rfl := Option.some.inj (hp.symm.trans hq)
  exact ex.trans ey.symm

end Cryptix.CertiAkita.LinkCheck

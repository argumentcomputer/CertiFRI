import Cryptix.CertiAkita.OuterKey

/-! # Injective framing of the V2 GKR oracle keys -/

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp Cryptix.CertiBlake2b

theorem domains :
    [personal,rootDomain,mixDomain,lowDomain,highDomain,OuterRound.personal].Nodup := by
  decide +kernel

private theorem octet_size (x : UInt8) : (octet x).size = 1 := rfl

private theorem layer_size (l : Layer) (tail : ByteArray) :
    (l.frame tail).size = 67 + l.n*32 + tail.size := by
  simp only [Layer.frame, ByteArray.size_append, octet_size, Digest64.toBytes_size,
    Ext.encodeList_size, l.size]
  omega

private theorem children_size (c : Children) (nonce : Nonce) :
    (childrenFrame c nonce).size = 5 + c.fan.words * 32 := by
  rw [childrenFrame, ByteArray.size_append, octet_size, ByteArray.size_append,
    Children.size, nonce.property]
  omega

/-- Exact preimage sizes. The SC branch includes its entire varying
prefix of previously sampled coordinates and its fixed-width packet. -/
def Key.inputSize : Key → Nat
  | .mc l .. => 200 + l.n*32
  | .sc l _ k => 262 + l.n*32 + l.fan.stage.size + k.past.length*32
  | .lo l _ _ c _ => 169 + l.n*32 + c.fan.words*32
  | .hi l _ c _ => 137 + l.n*32 + c.fan.words*32

theorem Key.input_size (k : Key) : k.input.size = k.inputSize := by
  cases k <;>
    simp only [input, inputSize, ByteArray.size_append, layer_size, children_size, octet_size,
      Digest64.toBytes_size, Ext.encode_size, OuterRound.Key.input_size] <;>
    omega

/-- The maximum arises for a four-way SC query with both lists at
their full admitted length of 255 scalars. -/
def Key.maxSize := 16746

theorem Key.input_bound (k : Key) : k.input.size ≤ maxSize := by
  have hw (f : Fan) : f.words ≤ 8 := by cases f <;> decide
  have hs (f : Fan) : f.stage.size ≤ 164 := by cases f <;> decide
  rw [input_size, maxSize]
  cases k with
  | mc l _ _ _ => simp only [inputSize]; have := l.small; omega
  | sc l _ t =>
    simp only [inputSize]
    have := l.small
    have := t.bound
    have := hs l.fan
    omega
  | lo l _ _ c _ | hi l _ c _ =>
    simp only [inputSize]
    have := l.small
    have := hw c.fan
    omega

private theorem split {a b c d : ByteArray} (h : a ++ b = c ++ d) (len : a.size = c.size) :
    a = c ∧ b = d := by
  have he := ByteArray.append_inj_left h len
  rw [he, ByteArray.append_right_inj] at h
  exact ⟨he,h⟩

private theorem octet_append {x y : UInt8} {a b : ByteArray} :
    octet x ++ a = octet y ++ b ↔ x = y ∧ a = b := by
  constructor
  · intro h
    obtain ⟨hx,ha⟩ := split h rfl
    exact ⟨Option.some.inj (congrArg (fun bs => bs[0]?) hx),ha⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem split_digest {x y : Digest64} {a b : ByteArray}
    (h : x.toBytes ++ a = y.toBytes ++ b) : x = y ∧ a = b := by
  have ⟨hd,he⟩ := split h (by rw [Digest64.toBytes_size, Digest64.toBytes_size])
  exact ⟨Digest64.toBytes_injective hd,he⟩

private theorem split_ext {x y : Ext} {a b : ByteArray}
    (h : x.encode ++ a = y.encode ++ b) : x = y ∧ a = b := by
  have ⟨hx,he⟩ := split h (by rw [Ext.encode_size, Ext.encode_size])
  exact ⟨Ext.encode_injective hx,he⟩

private theorem tag_eq {x y : Fan} (h : fanTag x = fanTag y) : x = y := by
  cases x <;> cases y <;> simp_all [fanTag]

private theorem byte_eq {x y : Nat} (hx : x < 256) (hy : y < 256)
    (h : x.toUInt8 = y.toUInt8) : x = y := by
  have he := congrArg UInt8.toNat h
  simp at he
  omega

private theorem split_layer {l r : Layer} {a b : ByteArray}
    (h : l.frame a = r.frame b) : l = r ∧ a = b := by
  simp only [Layer.frame, octet_append] at h
  obtain ⟨hf, hn, hr, hh⟩ := h
  have fan := tag_eq hf
  have n := byte_eq l.small r.small hn
  have rem := byte_eq l.tailOK r.tailOK hr
  have ⟨anchor, suffix⟩ := split_digest hh
  have ⟨points,tail⟩ := split suffix (by rw [Ext.encodeList_size, Ext.encodeList_size,
    l.size, r.size, n])
  have point := Ext.encodeList_injective points
  refine ⟨?_,tail⟩
  cases l; cases r
  rw [Layer.mk.injEq]
  exact ⟨fan,n,rem,anchor,point⟩

private theorem split_children {c d : Children} {x y : Nonce}
    (h : childrenFrame c x = childrenFrame d y) : c = d ∧ x = y := by
  rw [childrenFrame, childrenFrame, octet_append] at h
  have fan := tag_eq h.1
  obtain ⟨hc,hn⟩ := split h.2 (by rw [Children.size, Children.size, fan])
  have vals := Ext.encodeList_injective hc
  have read := (Children.parse_iff c.fan c.values c).mpr ⟨rfl,rfl⟩
  rw [fan, vals] at read
  have same := (Children.parse_iff d.fan d.values d).mpr ⟨rfl,rfl⟩
  exact ⟨Option.some.inj (read.symm.trans same), Subtype.ext hn⟩

private theorem node_eq {x y : Node} (hn : x.num = y.num) (hd : x.den = y.den) : x = y := by
  cases x; cases y
  rw [Node.mk.injEq]
  exact ⟨hn,hd⟩

/-- Injectivity concerns the framed bytes before hashing. In the SC
case recover the layer first, so both nested keys have the same type. -/
theorem Key.input_injective {x y : Key} (h : x.input = y.input) : x = y := by
  cases x <;> cases y <;> simp [input, octet_append] at h
  · obtain ⟨rfl,hl⟩ := split_layer h
    obtain ⟨rfl,ha⟩ := split_digest hl
    obtain ⟨hn,hb⟩ := split_ext ha
    obtain ⟨hd,hc⟩ := split_ext hb
    rw [node_eq hn hd, Subtype.ext hc]
  · obtain ⟨rfl,hl⟩ := split_layer h
    obtain ⟨rfl,ha⟩ := split_ext hl
    rw [OuterRound.Key.input_injective ha]
  · obtain ⟨rfl,hl⟩ := split_layer h
    obtain ⟨rfl,ha⟩ := split_digest hl
    obtain ⟨rfl,hb⟩ := split_ext ha
    obtain ⟨rfl,rfl⟩ := split_children hb
    rfl
  · obtain ⟨rfl,hl⟩ := split_layer h
    obtain ⟨rfl,ha⟩ := split_digest hl
    obtain ⟨rfl,rfl⟩ := split_children ha
    rfl

end Cryptix.CertiAkita.OuterGkr.V2

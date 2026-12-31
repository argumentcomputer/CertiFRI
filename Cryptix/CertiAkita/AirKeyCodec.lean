import Cryptix.CertiAkita.AirKey
import Cryptix.CertiAkita.OuterKeyCodec

/-!
# Injective oracle framing for the outer AIR

Fix the verifier's row arity before comparing keys. The tree branch
keeps its GKR personalization. The other requests use a common new
domain and separate constructor tags. Lengths are fixed by the schedule
except for the draw prefix and the nested sum-check history.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr OuterLogUp Cryptix.CertiBlake2b

variable {n : Nat}

theorem key_domains :
    [personal,V2.personal,rootDomain,mixDomain,lowDomain,highDomain,OuterRound.personal].Nodup := by
  decide +kernel

theorem Key.domain_size (k : Key n) : k.domain.size = 16 := by
  cases k <;> first | exact personal_size | exact V2.personal_size

theorem Key.blake_eq (k : Key n) : k.blake = hashWithPersonal k.domain k.input := by
  cases k <;> rfl

private theorem head_size (h : Head n) (tail : ByteArray) :
    (h.frame tail).size = 353 + n*32 + tail.size := by
  simp only [Head.frame, ByteArray.size_append, le_size, Digest64.toBytes_size,
    Ext.encode_size, Ext.encodeList_size, h.size]
  omega

private theorem octet_size (x : UInt8) : (V2.octet x).size = 1 := rfl

def Key.inputSize : Key n → Nat
  | .tree k => k.inputSize
  | .draw _ _ past _ _ => 422 + n * 32 + past.length * 32
  | .sc _ _ _ _ k => 712 + n * 64 + k.past.length * 32
  | .batch .. => 1446 + n * 64

theorem Key.input_size (k : Key n) : k.input.size = k.inputSize := by
  cases k with
  | tree t => exact t.input_size
  | draw h link past _ nonce =>
    simp only [input, inputSize, ByteArray.size_append, head_size, Digest64.toBytes_size,
      octet_size, Ext.encodeList_size, nonce.property]
    omega
  | sc h ys len lam k =>
    simp only [input, inputSize, ByteArray.size_append, head_size, octet_size, Ext.encodeList_size,
      len, Ext.encode_size, OuterRound.Key.input_size,
      show OuterRound.Stage.air.size = 164 from rfl]
    omega
  | batch h link point len targets width nonce =>
    simp only [input, inputSize, ByteArray.size_append, head_size, Digest64.toBytes_size,
      octet_size, Ext.encodeList_size, len, width, nonce.property]
    omega

def Key.maxSize (n : Nat) := max V2.Key.maxSize (max (712 + 96*n) (1446 + 64*n))

theorem Key.input_bound (k : Key n) : k.input.size ≤ Key.maxSize n := by
  rw [input_size, maxSize]
  cases k with
  | tree t =>
    rw [inputSize, ← t.input_size]
    exact Nat.le_trans t.input_bound (Nat.le_max_left _ _)
  | draw _ _ _ bound _ => rw [inputSize]; omega
  | sc _ _ _ _ t => rw [inputSize]; have := t.bound; omega
  | batch => rw [inputSize]; omega

private theorem split {a b c d : ByteArray} (h : a ++ b = c ++ d) (len : a.size = c.size) :
    a = c ∧ b = d := by
  have he := ByteArray.append_inj_left h len
  rw [he, ByteArray.append_right_inj] at h
  exact ⟨he,h⟩

private theorem split_octet {x y : UInt8} {a b : ByteArray} :
    V2.octet x ++ a = V2.octet y ++ b ↔ x = y ∧ a = b := by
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

private theorem split_list {xs ys : List Ext} {a b : ByteArray}
    (h : Ext.encodeList xs ++ a = Ext.encodeList ys ++ b)
    (len : xs.length = ys.length) : xs = ys ∧ a = b := by
  have ⟨hx,he⟩ := split h (by rw [Ext.encodeList_size, Ext.encodeList_size, len])
  exact ⟨Ext.encodeList_injective hx,he⟩

private theorem split_head {l r : Head n} {a b : ByteArray}
    (h : l.frame a = r.frame b) : l = r ∧ a = b := by
  rw [Head.frame, Head.frame, ByteArray.append_right_inj] at h
  have ⟨anchor,h₀⟩ := split_digest h
  have ⟨link,h₁⟩ := split_digest h₀
  have ⟨num,h₂⟩ := split_ext h₁
  have ⟨den,h₃⟩ := split_ext h₂
  have ⟨point,tail⟩ := split_list h₃ (l.size.trans r.size.symm)
  refine ⟨?_,tail⟩
  rcases l with ⟨_,⟨_,_,⟨_,_⟩⟩,_⟩
  rcases r with ⟨_,⟨_,_,⟨_,_⟩⟩,_⟩
  rw [Head.mk.injEq, OuterGkr.State.mk.injEq, Node.mk.injEq]
  exact ⟨anchor,link,point,num,den⟩

private theorem split_last {xs ys : List Ext} {a b : V2.Nonce}
    (h : Ext.encodeList xs ++ a.val = Ext.encodeList ys ++ b.val) :
    xs = ys ∧ a = b := by
  have sizes := congrArg ByteArray.size h
  rw [ByteArray.size_append, ByteArray.size_append, a.property, b.property] at sizes
  have ⟨hx,hn⟩ := split h (Nat.add_right_cancel sizes)
  exact ⟨Ext.encodeList_injective hx, Subtype.ext hn⟩

/-- No collision of two distinct typed inputs before hashing, for a
fixed verifier arity. The tree case needs the domain as well as the
input, since the original GKR byte format is preserved. -/
theorem Key.input_injective {x y : Key n} (h : (x.domain,x.input) = (y.domain,y.input)) :
    x = y := by
  have d : personal ≠ V2.personal := by decide +kernel
  cases x <;> cases y <;> simp [domain, input, d, Ne.symm d, split_octet] at h
  · exact congrArg Key.tree (V2.Key.input_injective h)
  · obtain ⟨rfl,hh⟩ := split_head h
    obtain ⟨rfl,hl⟩ := split_digest hh
    obtain ⟨rfl,rfl⟩ := split_last hl
    rfl
  · next h₁ ys₁ len₁ lam₁ k₁ h₂ ys₂ len₂ lam₂ k₂ =>
    obtain ⟨rfl,hh⟩ := split_head h
    obtain ⟨rfl,hy⟩ := split_list hh (len₁.trans len₂.symm)
    obtain ⟨rfl,hk⟩ := split_ext hy
    rw [OuterRound.Key.input_injective hk]
  · next h₁ l₁ p₁ len₁ t₁ w₁ nonce₁ h₂ l₂ p₂ len₂ t₂ w₂ nonce₂ =>
    obtain ⟨rfl,hh⟩ := split_head h
    obtain ⟨rfl,hl⟩ := split_digest hh
    obtain ⟨rfl,hp⟩ := split_list hl (len₁.trans len₂.symm)
    obtain ⟨rfl,rfl⟩ := split_last hp
    rfl

theorem Key.framed_injective {x y : Key n}
    (h : x.domain ++ x.input = y.domain ++ y.input) : x = y := by
  obtain ⟨hd,hb⟩ := split h (x.domain_size.trans y.domain_size.symm)
  exact Key.input_injective (Prod.ext hd hb)

end Cryptix.CertiAkita.OuterAir

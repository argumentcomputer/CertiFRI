import Cryptix.CertiAkita.DirectNative
import CryptixProofs.CertiAkita.DirectRangeFrame
import CryptixProofs.CertiAkita.DirectTraceReceipt

/-!
# Full-width package and key binding

The trusted role selects two independent raw 512-bit labels in the
context and a third, segmented release VK label in the preamble.
Uniqueness below concerns unhashed bytes, not collision resistance.
-/

namespace Cryptix.CertiAkita.Direct.Native

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)
open DigitCheck (frame_size frame_nil limit)

theorem label_size (k : Pins) (d : Digest64) (heights : ByteArray) :
    (framed (labels k d heights)).size = 346 + heights.size := by
  simp only [labels,frame_size,frame_nil,Digest64.toBytes_size,leaf_size,
    show entry.size = 18 by rfl]
  omega

theorem dimensions_size (a : Profile) (l : Layout) : (dimensions a l).size = 32 := by
  simp only [dimensions,ByteArray.size_append,le_size]

theorem context_size (k : Pins) (d : Digest64) (l : Layout) (heights : ByteArray) :
    (context k d l heights).size = 396 + heights.size := by
  rw [context,ByteArray.size_append,ByteArray.size_append,label_size,dimensions_size,
    show domain.size = 18 by rfl]
  omega

theorem native_size (k : Pins) (d : Digest64) (l : Layout) {h : ByteArray}
    (len : h.size = k.profile.heights) :
    (context k d l h).size = Budget.context k.profile + 32 := by
  rw [context_size,len]
  cases k.profile <;> decide +kernel

private theorem bounded {l : Layout} {a : Profile} (fits : l.fits a) :
    l.live < 2^32 ∧ l.rank < 2^32 ∧ l.lookups < 2^32 := by
  obtain ⟨_,live,_,rank,_,lookups⟩ := fits
  exact ⟨live.trans_lt (by cases a <;> decide +kernel),
    rank.trans_lt (by cases a <;> decide +kernel),lookups.trans_lt (by cases a <;> decide +kernel)⟩

theorem unique_layout {l r : Layout} {a b : Profile}
    (hl : l.fits a) (hr : r.fits b) (e : dimensions a l = dimensions b r) : l = r ∧ a = b := by
  have cut {x y : ByteArray} {i j : Nat} (same : x ++ le 8 i = y ++ le 8 j) :
      x = y ∧ le 8 i = le 8 j := by
    have sz := congrArg ByteArray.size same
    rw [ByteArray.size_append,ByteArray.size_append,le_size,le_size] at sz
    have left := ByteArray.append_inj_left same (by omega)
    rw [left,ByteArray.append_right_inj] at same
    exact ⟨left,same⟩
  unfold dimensions at e
  obtain ⟨e,_⟩ := cut e
  obtain ⟨e,lookup⟩ := cut e
  obtain ⟨live,rank⟩ := cut e
  obtain ⟨a₀,a₁,a₂⟩ := bounded hl
  obtain ⟨b₀,b₁,b₂⟩ := bounded hr
  have eq : l = r := Layout.mk.injEq .. |>.mpr
    ⟨DigitCheck.layout_word a₀ b₀ live,DigitCheck.layout_word a₁ b₁ rank,
     DigitCheck.layout_word a₂ b₂ lookup⟩
  subst r
  refine ⟨rfl,?_⟩
  have lr := hl.2.2.1
  have lu := hl.2.2.2.1
  have rr := hr.2.2.1
  have ru := hr.2.2.2.1
  cases a <;> cases b <;> first | rfl | (simp only [Profile.rank] at lr lu rr ru;omega)

theorem context_inj {k r : Pins} {d t : Digest64} {l u : Layout} {h g : ByteArray}
    (fit : l.fits k.profile) (other : u.fits r.profile)
    (len : h.size = k.profile.heights)
    (same : context k d l h = context r t u g) :
    k.profile = r.profile ∧ k.packageId = r.packageId ∧ k.standalone = r.standalone ∧
    d = t ∧ h = g ∧ l = u := by
  have sz := congrArg ByteArray.size same
  unfold context at same sz
  simp only [ByteArray.size_append,dimensions_size] at sz
  have head := ByteArray.append_inj_left same (by simp only [ByteArray.size_append];omega)
  rw [head,ByteArray.append_right_inj] at same
  obtain ⟨layout,profile⟩ := unique_layout fit other same
  rw [ByteArray.append_right_inj] at head
  have cap : (framed (labels k d h)).size ≤ limit := by
    rw [label_size,len]
    cases k.profile <;> decide +kernel
  have eq := DigitCheck.frame_inj cap head
  simp only [labels,List.cons.injEq] at eq
  obtain ⟨_,program,key,claim,height,_⟩ := eq
  exact ⟨profile,Digest64.toBytes_injective program,Digest64.toBytes_injective key,
    leaf_injective claim,height,layout⟩

variable {k : Pins} {l : Layout} {h expected stmt row : ByteArray} {x : Input}

theorem input_exact (ok : input? k l h expected stmt row = some x) :
    l.fits k.profile ∧ h.size = k.profile.heights ∧
    leaf? k.vkAuth.toBytes expected stmt row = some x.binding ∧
    x.profile = k.profile ∧ x.live = l.live ∧ x.arithmeticSize = arithmetic k.profile ∧
    x.context = context k x.binding.statement l h ∧ x.allowed := by
  obtain ⟨_,good,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,pass,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj last
  unfold guard at good pass
  split at good
  · next fit =>
    split at pass
    · next allow => exact ⟨fit.1,fit.2,read,rfl,rfl,rfl,rfl,allow⟩
    · cases pass
  · cases good

theorem root_room (ok : input? k l h expected stmt row = some x) (f : Image) :
    (framed [x.profile.descriptor,x.preamble,x.context,QuadProduct.encodeRow f]).size ≤ limit := by
  obtain ⟨_,height,_,profile,_,_,ctx,_⟩ := input_exact ok
  have descriptor (a : Profile) : a.descriptor.size = 144 := by cases a <;> decide +kernel
  simp only [frame_size,frame_nil,descriptor,Direct.header_size,ctx,context_size,height,
    QuadProduct.encodeRow_size]
  cases k.profile <;> decide +kernel

theorem arithmetic_eq (a : Profile) : arithmetic a = Budget.arithmetic a := by cases a <;> rfl

end Cryptix.CertiAkita.Direct.Native
